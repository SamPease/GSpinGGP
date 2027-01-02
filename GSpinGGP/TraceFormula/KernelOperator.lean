/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.PlancherelChi
import GSpinGGP.TraceFormula.KernelConvolution
import GSpinGGP.TraceFormula.WavePacketForm

/-!
# The operators of `f' ∈ 𝒞(G(F))` and of the kernel `K^A_{f,f'}(g₁, ·)`

* `opOfSchwartz π f'`: the operator `π(f') = ∫_{G(F)} f'(g) π(g) dg` of a function on `G(F)`, in the
  sense of coefficients of smooth vectors (`HasWeakOp`).  The analogue for functions on
  `A_G(F)\G(F)` is `opOfChi`.
* `HasWeakOp.conj_inv`: `π(f'^*) = π(f')^*` for `f'^*(g) = conj f'(g⁻¹)`.
* `ChiPlancherel.exists_hasWeakOp`: for `f' ∈ 𝒞(G(F))`, the operators `π(f')` on the
  representations with central character `χ` form a smooth section, which is `0` on almost all
  orbits.
* `HasWeakOpChi.kernelA`: for `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)`, `f' ∈ 𝒞(G(F))` and `π` tempered with
  central character `χ`, the operator of `K^A_{f,f'}(g₁, ·)` is `π(\bar{f'})^* π(g₁) π(f)`.  This is
  the computation of `π(f'^∨ * L(h⁻¹) f)` in the proof of Thesis Lemma 9.2.3(v) (Beuzart-Plessis,
  Astérisque 418, p. 166), where `f'^∨(g) = f'(g⁻¹)` and `π(f'^∨) = π(\bar{f'})^*`.

**Three cases.**  `F` is `p`-adic, as in `HasWeakOp`, `GmodAG` and `ChiPlancherel`.  The statements
about `HasWeakOp` and `HasWeakOpChi` are the same over `ℝ` and `ℂ`, with `C^∞` vectors; there the
section `π ↦ π(f')` does not have compact support in general.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-! ## 1. Operators of functions on `G(F)` -/

/-- **The operator `π(f) = ∫_{G(F)} f(g) π(g) dg`**, `dg = Measure.haar`, in the sense of
`HasWeakOp`; it is `0` if there is no such bounded operator. -/
def opOfSchwartz (π : UnitaryRep ↥d.G) (f : ↥d.G → ℂ) : π.H →L[ℂ] π.H :=
  open scoped Classical in if h : ∃ S, HasWeakOp π f S then h.choose else 0

theorem HasWeakOp.opOfSchwartz_eq {π : UnitaryRep ↥d.G} {f : ↥d.G → ℂ} {S : π.H →L[ℂ] π.H}
    (h : HasWeakOp π f S) : opOfSchwartz π f = S := by
  have h1 : ∃ S, HasWeakOp π f S := ⟨S, h⟩
  rw [opOfSchwartz, dite_eq_left_of_eq_true (eq_true h1)]
  exact h1.choose_spec.unique h

private theorem inner_rho_left (π : UnitaryRep ↥d.G) (g : ↥d.G) (x y : π.H) :
    ⟪π.ρ g x, y⟫_ℂ = ⟪x, π.ρ g⁻¹ y⟫_ℂ :=
  π.isUnitary.inner_map_left g x y

private theorem inner_rho_inv_mul (π : UnitaryRep ↥d.G) (g h : ↥d.G) (x y : π.H) :
    ⟪x, π.ρ (g⁻¹ * h) y⟫_ℂ = ⟪π.ρ g x, π.ρ h y⟫_ℂ := by
  have h1 : π.ρ (g⁻¹ * h) y = π.ρ g⁻¹ (π.ρ h y) := by
    rw [map_mul]
    rfl
  exact (congrArg (fun z => ⟪x, z⟫_ℂ) h1).trans (inner_rho_left π g x _).symm

/-- **`π(f^*) = π(f)^*`** for `f^*(g) = conj f(g⁻¹)`. -/
theorem HasWeakOp.conj_inv {π : UnitaryRep ↥d.G} {f : ↥d.G → ℂ} {S : π.H →L[ℂ] π.H}
    (h : HasWeakOp π f S) :
    HasWeakOp π (fun g => star (f g⁻¹)) (ContinuousLinearMap.adjoint S) := by
  have := d.isMulRightInvariant_haar_G
  have : (haar : Measure ↥d.G).IsInvInvariant := isInvInvariant_of_isMulRightInvariant _
  intro v hv w hw
  obtain ⟨h1, h2⟩ := h w hw v hv
  have e (g : ↥d.G) : star (f g⁻¹) * ⟪w, π.ρ g v⟫_ℂ =
      star ((fun g => f g * ⟪v, π.ρ g w⟫_ℂ) g⁻¹) := by
    have h3 : ⟪π.ρ g⁻¹ w, v⟫_ℂ = ⟪w, π.ρ g v⟫_ℂ :=
      (inner_rho_left π g⁻¹ w v).trans (by rw [inv_inv])
    refine (congrArg (star (f g⁻¹) * ·) (h3.symm.trans (inner_conj_symm _ _).symm)).trans ?_
    exact (star_mul' (f g⁻¹) ⟪v, π.ρ g⁻¹ w⟫_ℂ).symm
  simp only [e]
  refine ⟨(RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integrable_comp h1.comp_inv, ?_⟩
  rw [integral_inv_eq_self (fun g => star ((fun g => f g * ⟪v, π.ρ g w⟫_ℂ) g))]
  refine (integral_conj (f := fun g => f g * ⟪v, π.ρ g w⟫_ℂ)).trans ?_
  rw [h2, inner_conj_symm, ContinuousLinearMap.adjoint_inner_right]

/-- If `f(k g) = f(g)` for `k ∈ K'`, the operator `π(f)` maps into the `K'`-fixed vectors. -/
theorem HasWeakOpChi.rho_comp_eq {χ : CentralCharOn d} {m : Measure d.GmodAG}
    [m.IsMulLeftInvariant] [m.IsMulRightInvariant] {π : UnitaryRep ↥d.G}
    (hπ : HasCentralChar π d.AG fun a => ((χ.toHom a : Circle) : ℂ)) {f : ↥d.G → ℂ}
    (hf : IsChiEquivariant d χ f) {S : π.H →L[ℂ] π.H} (h : HasWeakOpChi m π f S)
    {K' : Subgroup ↥d.G} (hK' : ∀ k ∈ K', ∀ g, f (k * g) = f g) {k : ↥d.G} (hk : k ∈ K') :
    π.ρ k ∘L S = S := by
  have h1 := h.translate hπ hf k 1
  simp only [mul_one, hK' _ (inv_mem hk), inv_one, map_one] at h1
  exact h1.unique h

namespace GGPData

variable {χ : CentralCharOn d} {IW : d.IwasawaDatum}

/-! ## 2. Absolute convergence -/

/-- `∫_{G(F)} f'(g) ⟨w, π(g) v⟩ dg` converges absolutely for `f' ∈ 𝒞(G(F))`, `π` tempered and `v`,
`w` smooth (Beuzart-Plessis, Astérisque 418, §2.2, p. 43). -/
theorem integrable_mul_inner_of_localIsSchwartz {π : UnitaryRep ↥d.G}
    (hπ : WeaklyContainedIn π (leftRegular ↥d.G)) {f' : ↥d.G → ℂ}
    (hf' : LocalIsSchwartz F IW.xiHC d.logNormG f') {v w : π.H} (hv : v ∈ smoothVectors π)
    (hw : w ∈ smoothVectors π) :
    Integrable (fun g => f' g * ⟪w, π.ρ g v⟫_ℂ) (haar : Measure ↥d.G) := by
  have := d.isMulRightInvariant_haar_G
  obtain ⟨⟨K', hK'o, -, hK'⟩, hdec⟩ := localIsSchwartz_iff.1 hf'
  have hfc : Continuous f' :=
    (isLocallyConstant_of_mul_right_invariant hK'o fun g k hk => (hK' k hk g).2).continuous
  obtain ⟨D, hD⟩ := IW.exists_integrable_xiHC_sq_mul_logNormG_inv_pow
  obtain ⟨C₁, hC₁, h1⟩ := HasDecay.exists_norm_le IW.toIwasawaDecomp.xi_pos
    d.isLogNorm_logNormG.pos (hdec D)
  obtain ⟨C₂, hC₂, h2⟩ := IW.toIwasawaDecomp.exists_norm_coeff_le_of_mem_smoothVectors hπ hv hw
  refine (hD.const_mul (C₁ * C₂)).mono'
    (hfc.mul (continuous_const.inner (π.strongCont v))).aestronglyMeasurable
    (.of_forall fun g => ?_)
  rw [norm_mul, norm_inner_symm]
  refine (mul_le_mul (h1 g) (h2 g) (norm_nonneg _) ((norm_nonneg _).trans (h1 g))).trans_eq ?_
  change _ * (IW.xiHC g * _) * (_ * IW.xiHC g) = _
  ring

/-- **`∫_{A_G(F)\G(F)} Ξ(g)² σ_{A_G\G}(g)^{-D} dg < ∞`** for some `D` (the analogue on `G(F)` is
`IwasawaDatum.exists_integrable_xiHC_sq_mul_logNormG_inv_pow`). -/
theorem IwasawaDatum.exists_integrable_xiHC_sq_mul_logNormModAG_inv_pow (IW : d.IwasawaDatum)
    (m : Measure d.GmodAG) [m.IsHaarMeasure] : ∃ D : ℕ, Integrable (fun q : d.GmodAG =>
      IW.xiHC (Quotient.out q) ^ 2 * (d.logNormModAG (Quotient.out q) ^ D)⁻¹) m := by
  have := d.isMulRightInvariant_haar_G
  obtain ⟨D, hD⟩ := IW.exists_integrable_xiHC_sq_mul_logNormG_inv_pow
  have h := integrable_quotient_of_integrable_central d.AG d.isClosed_AG d.AG_le_center
    (ξ := fun g => IW.xiHC g ^ 2) (IW.toIwasawaDecomp.continuous_xi.pow 2) (fun g => sq_nonneg _)
    (fun s hs g => congrArg (· ^ 2) (IW.toIwasawaDecomp.xi_mul_left_of_central (IW.AG_le_P0 hs)
      (Subgroup.mem_center_iff.1 (d.AG_le_center hs)) g))
    d.isLogNorm_logNormG d.continuous_logNormG D hD
  rw [isMulLeftInvariant_eq_smul m haar]
  exact ⟨D, h.smul_measure_nnreal⟩

/-! ## 3. The section `π ↦ π(f')` -/

/-- `𝒞(G(F))` is stable under `f' ↦ f'^∨`, `f'^∨(g) = f'(g⁻¹)`.

Three cases: `F` `p`-adic; over `ℝ` and `ℂ` the same holds, as `g ↦ g⁻¹` exchanges the left and
right derivatives. -/
theorem localIsSchwartz_comp_inv {f' : ↥d.G → ℂ} (hf' : LocalIsSchwartz F IW.xiHC d.logNormG f') :
    LocalIsSchwartz F IW.xiHC d.logNormG fun g => f' g⁻¹ := by
  have := d.isMulRightInvariant_haar_G
  obtain ⟨⟨K', hK'o, hK'c, hK'⟩, hdec⟩ := localIsSchwartz_iff.1 hf'
  refine localIsSchwartz_iff.2 ⟨⟨K', hK'o, hK'c, fun k hk g => ?_⟩, fun n => ?_⟩
  · dsimp only
    rw [mul_inv_rev, mul_inv_rev]
    exact ⟨(hK' _ (inv_mem hk) _).2, (hK' _ (inv_mem hk) _).1⟩
  · have h : HasDecay IW.xiHC d.logNormG n fun g => star (f' g⁻¹) :=
      (hdec n).conj_inv IW.toIwasawaDecomp.xi_inv d.isLogNorm_logNormG.inv_eq
    simpa only [HasDecay, norm_star] using h

/-- **The operators of `f' ∈ 𝒞(G(F))` on the representations with central character `χ`** form a
smooth section: for finitely many orbits `𝒪_i`, `i ∈ S`, `π_ν(f') = T_i(ν)` on the slice of `𝒪_i`,
and `π_ν(f') = 0` on the slices of the other orbits.  They are the operators of `c P_χ f'`, `c > 0`
(`exists_integral_chiProj_mul_eq`). -/
theorem ChiPlancherel.exists_hasWeakOp {m : Measure d.GmodAG} [m.IsHaarMeasure]
    (A : ChiPlancherel χ m) {f' : ↥d.G → ℂ} (hf' : LocalIsSchwartz F IW.xiHC d.logNormG f') :
    ∃ (S : Finset A.ι) (T : ∀ i, (A.orbit i).Section),
      (∀ i ∈ S, (A.orbit i).IsSmoothSectionChi (T i)) ∧
      (∀ i ∈ S, ∀ ν ∈ (A.orbit i).L.chiSlice,
        HasWeakOp ((A.orbit i).rep ν) f' ((A.orbit i).op (T i) ν)) ∧
      ∀ i ∉ S, ∀ ν ∈ (A.orbit i).L.chiSlice, HasWeakOp ((A.orbit i).rep ν) f' 0 := by
  obtain ⟨c, -, hc⟩ := exists_integral_chiProj_mul_eq d χ m
  obtain ⟨S, T, hT, -, h1, h2⟩ := A.exists_eq_sum_opOfChi
    (const_mul_mem_HCSchwartzChi d χ (chiProj_mem_HCSchwartzChi d χ IW hf') c)
  have key (i) (ν) (hν : ν ∈ (A.orbit i).L.chiSlice) (R)
      (hR : HasWeakOpChi m ((A.orbit i).rep ν) (fun g => c * chiProj d χ f' g) R) :
      HasWeakOp ((A.orbit i).rep ν) f' R := fun v hv w hw => by
    have hπ := ParIndData.isTemperedChi_unramTwist (A.orbit i).isSquareIntegrable
      (A.hasCentralChar i) hν
    have hi := integrable_mul_inner_of_localIsSchwartz hπ.weaklyContainedIn hf' hv hw
    rw [← localSmoothVectors_of_isUltrametricDist (F := F)] at hv hw
    refine ⟨hi, (hc _ hπ.hasCentralChar f' v w hi).2.trans ?_⟩
    rw [← integral_const_mul, ← (hR v hv w hw).2]
    simp only [mul_assoc]
  exact ⟨S, T, hT, fun i hi ν hν => key i ν hν _ (h1 i hi ν hν),
    fun i hi ν hν => key i ν hν _ (h2 i hi ν hν)⟩

/-! ## 4. The operator of `K^A_{f,f'}(g₁, ·)` -/

/-- The integrand of `∫_{A_G(F)\G(F)} K^A_{f,f'}(g₁, q) ⟨w, π(q) v⟩ dq`, as a function on
`A_G(F)\G(F) × G(F)`, is continuous. -/
private theorem continuous_kernelA_integrand {π : UnitaryRep ↥d.G}
    (hπ : HasCentralChar π d.AG fun a => ((χ.toHom a : Circle) : ℂ)) {f f' : ↥d.G → ℂ}
    (hχ : IsChiEquivariant d χ f) (hf : Continuous f) (hf' : Continuous f') (g₁ : ↥d.G)
    (v w : π.H) : Continuous fun p : d.GmodAG × ↥d.G =>
      f (g₁⁻¹ * p.2 * Quotient.out p.1) * f' p.2 * ⟪w, π.ρ (Quotient.out p.1) v⟫_ℂ := by
  have h (x g : ↥d.G) (a : ↥d.G) (ha : a ∈ d.AG) :
      f (g₁⁻¹ * g * (x * a)) * f' g * ⟪w, π.ρ (x * a) v⟫_ℂ =
        f (g₁⁻¹ * g * x) * f' g * ⟪w, π.ρ x v⟫_ℂ := by
    have hc := Subgroup.mem_center_iff.1 (d.AG_le_center ha)
    have h1 : π.ρ (a * x) v = ((χ.toHom ⟨a, ha⟩ : Circle) : ℂ) • π.ρ x v := by
      rw [map_mul]
      exact DFunLike.congr_fun (hπ ⟨a, ha⟩) _
    rw [← mul_assoc, hc, hc x, h1, hχ ⟨a, ha⟩, inner_smul_right, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]
  refine ((QuotientGroup.isOpenQuotientMap_mk (N := d.AG)).prodMap
    (.id (X := ↥d.G))).isQuotientMap.continuous_iff.2 ?_
  have h2 : Continuous fun p : ↥d.G × ↥d.G =>
      f (g₁⁻¹ * p.2 * p.1) * f' p.2 * ⟪w, π.ρ p.1 v⟫_ℂ :=
    ((hf.comp (by fun_prop)).mul (hf'.comp _root_.continuous_snd)).mul
      (continuous_const.inner ((π.strongCont v).comp _root_.continuous_fst))
  exact h2.congr fun p => (comp_out_mk_of_invariant d.AG
    (f := fun x => f (g₁⁻¹ * p.2 * x) * f' p.2 * ⟪w, π.ρ x v⟫_ℂ)
    (fun x a ha => h x p.2 a ha) p.1).symm

/-- The double integral of `f(g₁⁻¹ g q) f'(g) ⟨w, π(q) v⟩` over `A_G(F)\G(F) × G(F)` converges
absolutely. -/
private theorem integrable_kernelA_integrand {m : Measure d.GmodAG} [m.IsHaarMeasure]
    {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π) {f f' : ↥d.G → ℂ}
    (hf : f ∈ d.HCSchwartzChi χ IW) (hf' : LocalIsSchwartz F IW.xiHC d.logNormG f') (g₁ : ↥d.G)
    {v w : π.H} (hv : v ∈ smoothVectors π) (hw : w ∈ smoothVectors π) :
    Integrable (fun p : d.GmodAG × ↥d.G =>
      f (g₁⁻¹ * p.2 * Quotient.out p.1) * f' p.2 * ⟪w, π.ρ (Quotient.out p.1) v⟫_ℂ)
      (m.prod (haar : Measure ↥d.G)) := by
  obtain ⟨⟨K, hKo, -, hK⟩, hχ, -⟩ := (d.mem_HCSchwartzChi_iff χ).1 hf
  obtain ⟨⟨K', hK'o, -, hK'⟩, -⟩ := localIsSchwartz_iff.1 hf'
  have hcont := continuous_kernelA_integrand (χ := χ) hπ.hasCentralChar hχ
    (isLocallyConstant_of_mul_right_invariant hKo fun g k hk => (hK k hk g).2).continuous
    (isLocallyConstant_of_mul_right_invariant hK'o fun g k hk => (hK' k hk g).2).continuous g₁ v w
  obtain ⟨D, hD⟩ := IW.exists_integrable_xiHC_sq_mul_logNormModAG_inv_pow m
  obtain ⟨C₁, hC₁, h1⟩ := exists_integral_norm_kernelA_le hf hf' D
  obtain ⟨C₂, hC₂, h2⟩ := IW.toIwasawaDecomp.exists_norm_coeff_le_of_mem_smoothVectors
    hπ.weaklyContainedIn hv hw
  have hfib (q : d.GmodAG) : Integrable (fun g : ↥d.G =>
      f (g₁⁻¹ * g * Quotient.out q) * f' g * ⟪w, π.ρ (Quotient.out q) v⟫_ℂ) haar :=
    (h1 g₁ (Quotient.out q)).1.mul_const _
  rw [integrable_prod_iff hcont.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall hfib, ?_⟩
  refine (hD.const_mul (C₁ * (IW.xiHC g₁ * d.logNormModAG g₁ ^ D) * C₂)).mono'
    hcont.norm.aestronglyMeasurable.integral_prod_right' (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [norm_mul _ ⟪w, _⟫_ℂ]
  rw [integral_mul_const, norm_inner_symm]
  have h4 := (h1 g₁ (Quotient.out q)).2
  refine (mul_le_mul h4 (h2 (Quotient.out q)) (norm_nonneg _)
    ((integral_nonneg fun _ => norm_nonneg _).trans h4)).trans_eq ?_
  change _ * (_ * IW.xiHC (Quotient.out q)) = _
  ring

/-- `∫_{A_G(F)\G(F)} f(g₁⁻¹ g q) c ⟨w, π(q) v⟩ dq` is a coefficient of `π(g⁻¹ g₁) π(f)`. -/
private theorem integral_mul_inner_translate {m : Measure d.GmodAG} [m.IsMulLeftInvariant]
    [m.IsMulRightInvariant] {π : UnitaryRep ↥d.G}
    (hπ : HasCentralChar π d.AG fun a => ((χ.toHom a : Circle) : ℂ)) {f : ↥d.G → ℂ}
    (hf : IsChiEquivariant d χ f) {S : π.H →L[ℂ] π.H} (hS : HasWeakOpChi m π f S) (g₁ g : ↥d.G)
    (c : ℂ) {v w : π.H} (hv : v ∈ localSmoothVectors F π) (hw : w ∈ localSmoothVectors F π) :
    ∫ q, f (g₁⁻¹ * g * Quotient.out q) * c * ⟪w, π.ρ (Quotient.out q) v⟫_ℂ ∂m =
      star (star c * ⟪π.ρ g₁ (S v), π.ρ g w⟫_ℂ) := by
  have h2 := (hS.translate hπ hf (g⁻¹ * g₁) 1 v hv w hw).2
  simp only [mul_one, mul_inv_rev, inv_inv, inv_one, map_one] at h2
  have h4 (a b : ℂ) : star (star a * b) = a * star b := by simp
  refine Eq.trans ?_ ((h4 _ _).trans (congrArg (c * ·) ((inner_conj_symm _ _).trans
    ((inner_rho_inv_mul π g g₁ w (S v)).symm.trans h2.symm)))).symm
  refine Eq.trans ?_ (integral_const_mul _ _)
  exact integral_congr_ae (.of_forall fun q => by ring)

/-- **The operator of `K^A_{f,f'}(g₁, ·)` is `π(\bar{f'})^* π(g₁) π(f)`** (proof of Thesis Lemma
9.2.3(v); Beuzart-Plessis, Astérisque 418, p. 166), for `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)`,
`f' ∈ 𝒞(G(F))` and `π` tempered with central character `χ`.  Here `π(f)` is an integral over
`A_G(F)\G(F)` for the measure `m`, and `π(\bar{f'})` an integral over `G(F)`.

Three cases: `F` `p`-adic; over `ℝ` and `ℂ` the statement and the proof, an exchange of the two
integrals, are the same. -/
theorem _root_.GSpinGGP.HasWeakOpChi.kernelA {m : Measure d.GmodAG} [m.IsHaarMeasure]
    {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π) {f f' : ↥d.G → ℂ}
    (hf : f ∈ d.HCSchwartzChi χ IW) (hf' : LocalIsSchwartz F IW.xiHC d.logNormG f')
    {S S' : π.H →L[ℂ] π.H} (hS : HasWeakOpChi m π f S) (hS' : HasWeakOp π (fun g => star (f' g)) S')
    (g₁ : ↥d.G) : HasWeakOpChi m π (d.kernelA f f' g₁)
      (ContinuousLinearMap.adjoint S' ∘L π.ρ g₁ ∘L S) := by
  have := d.isMulRightInvariant_haar_G
  have := isMulRightInvariant_of_haar m
  obtain ⟨⟨K, hKo, -, hK⟩, hχ, -⟩ := (d.mem_HCSchwartzChi_iff χ).1 hf
  intro v hv w hw
  have hw' := hw
  have hv' := hv
  rw [localSmoothVectors_of_isUltrametricDist] at hv' hw'
  let φ (q : d.GmodAG) (g : ↥d.G) : ℂ :=
    f (g₁⁻¹ * g * Quotient.out q) * f' g * ⟪w, π.ρ (Quotient.out q) v⟫_ℂ
  have hφ (q : d.GmodAG) : ∫ g, φ q g ∂(haar : Measure ↥d.G) =
      d.kernelA f f' g₁ (Quotient.out q) * ⟪w, π.ρ (Quotient.out q) v⟫_ℂ :=
    integral_mul_const _ _
  have hint : Integrable (Function.uncurry φ) (m.prod (haar : Measure ↥d.G)) :=
    integrable_kernelA_integrand hπ hf hf' g₁ hv' hw'
  simp only [← hφ]
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint]
  -- the inner integral is a coefficient of `π(g⁻¹ g₁) π(f)`
  let u : π.H := π.ρ g₁ (S v)
  have hu : u ∈ smoothVectors π := by
    rw [← localSmoothVectors_of_isUltrametricDist (F := F)]
    refine rho_mem_localSmoothVectors π ?_ g₁
    rw [localSmoothVectors_of_isUltrametricDist]
    exact fixedSpace_le_smoothVectors π hKo fun k hk => DFunLike.congr_fun
      (hS.rho_comp_eq hπ.hasCentralChar hχ (fun k hk g => (hK k hk g).1) hk) v
  have h1 (g : ↥d.G) : ∫ q, φ q g ∂m = star (star (f' g) * ⟪u, π.ρ g w⟫_ℂ) :=
    integral_mul_inner_translate hπ.hasCentralChar hχ hS g₁ g (f' g) hv hw
  simp only [h1]
  refine (integral_conj (f := fun g => star (f' g) * ⟪u, π.ρ g w⟫_ℂ)).trans ?_
  rw [(hS' w hw' u hu).2, inner_conj_symm]
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

end GGPData

end GSpinGGP
