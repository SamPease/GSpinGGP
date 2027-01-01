/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.InvariantForm
import GSpinGGP.Foundations.SmoothAverageIntegral
import GSpinGGP.HarmonicAnalysis.TemperedCoefficient
import GSpinGGP.TraceFormula.TruncatedCone
import GSpinGGP.TraceFormula.XiIntegral

/-!
# Growth of tempered forms (Thesis Lemma 9.2.6)

Let `Ξ^{H\G}` and `σ_{H\G}` be the function `xiHG` and the log-norm of `H(F)\G(F)/A_G(F)`.

* `GGPData.exists_norm_form_le` (Thesis Lemma 9.2.6(i)): for `π` tempered and `ℓ ∈ Hom_H(π^∞, ξ)`,
  `|ℓ(π(x)e)| ≤ ν(e) Ξ^{H\G}(x) σ_{H\G}(x)^m` with a continuous seminorm `ν` on `π^∞`.
* `GGPData.exists_norm_xiIntegral_translate_le` (Thesis Lemma 9.2.6(ii)): for `f ∈ 𝒞^w`,
  `|𝒫_{H,ξ}(f(y⁻¹ · x))| ≤ ν(f) Ξ^{H\G}(x) σ_{H\G}(x)^m Ξ^{H\G}(y) σ_{H\G}(y)^m` with a continuous
  seminorm `ν` on `𝒞^w`.

This file treats `F` non-archimedean.  A continuous seminorm on `π^∞` is then given by one constant
for each compact open subgroup `K'`, the bound on `π^{K'}` being linear in `‖e‖`, and likewise on
`𝒞^w`, with the seminorm `‖f‖_n` on the functions bi-invariant under `K'`; the exponent `m` does not
depend on `K'`.

The proof is that of Beuzart-Plessis, Astérisque 418, Lemma 7.3.1, pp. 167-171.  By the weak Cartan
decomposition `x` may be taken in the cone.  Off the truncated cone the value is `0`, because `ξ` is
nontrivial on the elements of `H` that fix `π(x)e`.  On the truncated cone `ℓ` may be replaced by
the inner product with a fixed smooth vector, and matrix coefficients are bounded by `Ξ^G`.  In (ii)
`f` may there be averaged over a compact open subgroup on both sides, and the average is estimated
by the doubling principle `∫_K Ξ(g₁ k g₂) dk = Ξ(g₁) Ξ(g₂)`.

The real counterpart is the case `F = ℝ` of the same lemma, pp. 169-171: `ℓ` is continuous and `ν`
is a continuous seminorm, and vanishing and averaging are replaced by an element `u ∈ 𝒰(𝔫)` with
`dξ(u) = 1` and elliptic regularity.  Only `F = ℝ` is printed; the same argument is expected over
`ℂ`.
-/

noncomputable section

open MeasureTheory Topology Module QuadraticMap
open scoped InnerProductSpace Pointwise

namespace GSpinGGP

namespace GGPData

open WeakCartan

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-! ## 1. Reduction to the cone -/

/-- For `S` compact and `K'` open there is a compact open subgroup contained in all `k K' k⁻¹`,
`k ∈ S`. -/
private theorem exists_compactOpen_conj_mem {S : Set ↥d.G} (hS : IsCompact S) {K' : Subgroup ↥d.G}
    (hK' : IsOpen (K' : Set ↥d.G)) :
    ∃ K₁ : Subgroup ↥d.G, IsOpen (K₁ : Set ↥d.G) ∧ IsCompact (K₁ : Set ↥d.G) ∧
      ∀ κ ∈ K₁, ∀ k ∈ S, k⁻¹ * κ * k ∈ K' := by
  have : T2Space ↥d.G := subgroup_t2Space F d.ambient d.G
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have hc : Continuous fun p : ↥d.G × ↥d.G => p.2⁻¹ * p.1 * p.2 := by fun_prop
  have h : ∀ᶠ κ in 𝓝 (1 : ↥d.G), ∀ k ∈ S, k⁻¹ * κ * k ∈ K' :=
    hS.eventually_forall_of_forall_eventually fun k _ =>
      hc.continuousAt.eventually_mem (hK'.mem_nhds (by simp [K'.one_mem]))
  obtain ⟨K₁, ho, hcpt, hK₁⟩ := exists_compactOpenSubgroup_subset _ h
  exact ⟨K₁, ho, hcpt, fun κ hκ => hK₁ hκ⟩

section Cone

variable {n l : ℕ} {b : Module.Basis (Fin n) F d.V0} (hb : IsOrthoBasis d.Q0 b)
  (hf : IsFrame d.Q0 b (d.Q0 d.z00) l) (h0 : ∀ h, b ⟨0, h⟩ = d.z00)

include h0 in
/-- **Reduction to the cone**: `x = h y k` with `h ∈ H`, `k` in a compact set and `y` in the cone,
and `Ξ^G(y) σ(y)^N ≤ C Ξ^{H\G}(x) σ_{H\G}(x)^m`. -/
private theorem exists_cone_bound (IW : d.IwasawaDatum) {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (N : ℕ) :
    ∃ (S : Set ↥d.G) (C : ℝ) (m : ℕ), IsCompact S ∧ 0 ≤ C ∧ ∀ x : ↥d.G, ∃ h : ↥d.H,
      ∃ y ∈ d.cone hb hf, ∃ k ∈ S, x = h * y * k ∧
        IW.xiHC y * d.logNormModAG y ^ N ≤
          C * (d.xiHG C₀ (d.mkHG x) * d.logNormHG (d.mkHG x) ^ m) := by
  obtain ⟨S, hS, hdec⟩ := d.exists_weakCartan hb hf (fst_eq_zero_of_z00 h0)
  obtain ⟨C₁, D, hC₁, h₁⟩ := exists_xiHC_le_xiHG_of_mem_cone hb hf h0 IW hC₀ hC₀'
  obtain ⟨c, hc, h₂⟩ := d.prop_8_4_1_i_a C₀ hC₀ hC₀' hS
  obtain ⟨C₂, hC₂, h₃⟩ := d.exists_logNormHG_mul_le_add hS
  refine ⟨S, C₁ * c * C₁ ^ N * (1 + C₂) ^ (D + N), D + N, hS, by positivity, fun x => ?_⟩
  obtain ⟨h, hh, y, hy, k, hk, hx⟩ := hdec x
  refine ⟨⟨h, hh⟩, y, hy, k, hk, hx, ?_⟩
  have e : d.mkHG (y * k) = d.mkHG x :=
    (d.mkHG_eq_mkHG_iff _ _).2 ⟨h, hh, 1, one_mem _, by rw [hx, mul_one, mul_assoc]⟩
  have hσ₁ : 1 ≤ d.logNormHG (d.mkHG x) := d.one_le_logNormHG _
  have hσy : 1 ≤ d.logNormHG (d.mkHG y) := d.one_le_logNormHG _
  have hξ := d.xiHG_nonneg C₀ (d.mkHG x)
  have hξy := d.xiHG_nonneg C₀ (d.mkHG y)
  have h₄ : d.logNormHG (d.mkHG y) ≤ (1 + C₂) * d.logNormHG (d.mkHG x) := by
    have := (h₃ y k hk).2
    rw [e] at this
    nlinarith
  have h₅ := (h₂ y k hk).2
  rw [e] at h₅
  obtain ⟨h₆, h₇⟩ := h₁ y hy
  have hσ₀ := d.isLogNorm_logNormModAG.nonneg y
  have hx₀ := IW.toIwasawaDecomp.xi_nonneg y
  calc IW.xiHC y * d.logNormModAG y ^ N
      ≤ C₁ * d.xiHG C₀ (d.mkHG y) * d.logNormHG (d.mkHG y) ^ D *
          (C₁ * d.logNormHG (d.mkHG y)) ^ N := by gcongr
    _ = C₁ * C₁ ^ N * (d.xiHG C₀ (d.mkHG y) * d.logNormHG (d.mkHG y) ^ (D + N)) := by
        rw [mul_pow, pow_add]; ring
    _ ≤ C₁ * C₁ ^ N * (c * d.xiHG C₀ (d.mkHG x) *
          ((1 + C₂) * d.logNormHG (d.mkHG x)) ^ (D + N)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

end Cone

/-! ## 2. The bound for forms on tempered representations -/

/-- **Growth of tempered forms** (Thesis Lemma 9.2.6(i); Beuzart-Plessis, Astérisque 418,
Lemma 7.3.1(i), pp. 167-169): if `π` is admissible and weakly contained in the regular
representation and `ℓ ∈ Hom_H(π^∞, ξ)`, then
`|ℓ(π(x)e)| ≤ C ‖e‖ Ξ^{H\G}(x) σ_{H\G}(x)^m` for `e ∈ π^{K'}`, with `C` depending on `π`, `ℓ` and
`K'` and with `m` depending on none of them.  `π` need not be irreducible. -/
theorem exists_norm_form_le {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (ψ : NontrivialAddChar F) :
    ∃ m : ℕ, ∀ π : UnitaryRep ↥d.G, WeaklyContainedIn π (leftRegular ↥d.G) → IsAdmissible π →
      ∀ ℓ ∈ localEquivariantForms F π d.H (d.xi ψ.toAddChar), ∀ K' : Subgroup ↥d.G,
        IsOpen (K' : Set ↥d.G) → IsCompact (K' : Set ↥d.G) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ↥(localSmoothVectors F π), (e : π.H) ∈ fixedSpace π K' →
          ∀ x : ↥d.G, ‖ℓ (localSmoothAction F π x e)‖ ≤
            C * ‖(e : π.H)‖ * d.xiHG C₀ (d.mkHG x) * d.logNormHG (d.mkHG x) ^ m := by
  obtain ⟨n, l, b, hb, hf, h0⟩ := d.exists_isFrame_z00
  obtain ⟨IW, -, -⟩ := exists_iwasawaDatum_of_isFull (isFull_jointLevi_FW hb hf h0)
    (isFull_jointLevi_FV hb hf h0)
  obtain ⟨S, C₁, m, hS, hC₁, hdec⟩ := exists_cone_bound hb hf h0 IW hC₀ hC₀' 0
  refine ⟨m, fun π hπ hadm ℓ hℓ K' hK'o _ => ?_⟩
  rw [mem_localEquivariantForms_of_isUltrametricDist] at hℓ
  have hsm := localSmoothVectors_of_isUltrametricDist (F := F) π
  have hmul : ∀ (g g' : ↥d.G) (v : ↥(localSmoothVectors F π)),
      localSmoothAction F π g (localSmoothAction F π g' v) = localSmoothAction F π (g * g') v :=
    fun g g' v => Subtype.ext (by
      simp only [localSmoothAction_apply, map_mul]; rfl)
  -- the vectors `π(k)e`, `k ∈ S`, are fixed by one open subgroup `K₁`
  obtain ⟨K₁, hK₁o, -, hK₁⟩ := exists_compactOpen_conj_mem hS hK'o
  obtain ⟨c, -, hoff⟩ := exists_xi_ne_one_of_mem_cone hb hf h0 ψ hK₁o
  obtain ⟨K₂, hK₂o, hK₂c, hon⟩ := exists_subgroup_coneLE hb hf h0 ψ c hK₁o
  obtain ⟨w, hw, hℓw⟩ := exists_inner_eq_of_forall_rho π hadm hK₂o hK₂c
    (ℓ ∘ₗ (LinearEquiv.ofEq _ _ hsm.symm).toLinearMap)
  obtain ⟨C₂, hC₂, hcoeff⟩ := IW.toIwasawaDecomp.exists_norm_coeff_le (K' := K₁ ⊓ K₂)
    (hK₁o.inter hK₂o)
  -- the bound on the cone
  have hcone : ∀ v : ↥(localSmoothVectors F π), (v : π.H) ∈ fixedSpace π K₁ →
      ∀ y ∈ d.cone hb hf,
        ‖ℓ (localSmoothAction F π y v)‖ ≤ C₂ * ‖(v : π.H)‖ * ‖w‖ * IW.xiHC y := by
    intro v hv y hy
    have hfix : ∀ k ∈ K₁, localSmoothAction F π k v = v := fun k hk => Subtype.ext (hv k hk)
    by_cases hyc : y ∈ coneLE hb hf c
    · have h1 : ℓ (localSmoothAction F π y v) = ⟪w, π.ρ y (v : π.H)⟫_ℂ := by
        refine hℓw ⟨π.ρ y v, hsm ▸ (localSmoothAction F π y v).2⟩ fun k hk u hu => ?_
        obtain ⟨h, hh, k', hk', e⟩ := hon y hyc k hk
        have h2 : LinearEquiv.ofEq _ _ hsm.symm u =
            localSmoothAction F π h (localSmoothAction F π y v) := by
          refine Subtype.ext (hu.trans ?_)
          have h3 : localSmoothAction F π k (localSmoothAction F π y v) =
              localSmoothAction F π h (localSmoothAction F π y v) := by
            rw [hmul, e, ← hmul, hfix k' hk', ← hmul]
          exact congrArg Subtype.val h3
        change ℓ (LinearEquiv.ofEq _ _ hsm.symm u) = ℓ (localSmoothAction F π y v)
        rw [h2, hℓ, hh, one_mul]
      rw [h1, norm_inner_symm]
      exact hcoeff π hπ v (fun k hk => hv k hk.1) w (fun k hk => hw k hk.2) y
    · obtain ⟨h, hh, hk⟩ := hoff y hy hyc
      have h1 := hℓ h (localSmoothAction F π y v)
      rw [hmul, show (h : ↥d.G) * y = y * (y⁻¹ * h * y) by group, ← hmul, hfix _ hk] at h1
      have h2 : ℓ (localSmoothAction F π y v) = 0 := by
        by_contra hne
        exact hh (mul_right_cancel₀ hne (h1.symm.trans (one_mul _).symm))
      rw [h2, norm_zero]
      have := IW.toIwasawaDecomp.xi_nonneg y
      exact mul_nonneg (by positivity) this
  refine ⟨C₂ * ‖w‖ * C₁, by positivity, fun e he x => ?_⟩
  obtain ⟨h, y, hy, k, hk, hx, hle⟩ := hdec x
  have h1 := hcone (localSmoothAction F π k e) (fun κ hκ => by
    have h2 := he _ (hK₁ κ hκ k hk)
    have h3 : π.ρ (κ * k) (e : π.H) = π.ρ (k * (k⁻¹ * κ * k)) (e : π.H) := by
      congr 2; group
    rw [map_mul, map_mul π.ρ k] at h3
    exact h3.trans (congrArg (π.ρ k) h2)) y hy
  have h4 : ‖ℓ (localSmoothAction F π x e)‖ =
      ‖ℓ (localSmoothAction F π y (localSmoothAction F π k e))‖ := by
    rw [hx, mul_assoc, ← hmul, ← hmul, hℓ, norm_mul, xi, Circle.norm_coe, one_mul]
  have h5 : ‖((localSmoothAction F π k e : ↥(localSmoothVectors F π)) : π.H)‖ = ‖(e : π.H)‖ :=
    π.isUnitary.norm_map k _
  rw [pow_zero, mul_one] at hle
  rw [h4]
  calc _ ≤ C₂ * ‖(e : π.H)‖ * ‖w‖ * IW.xiHC y := h5 ▸ h1
    _ ≤ C₂ * ‖(e : π.H)‖ * ‖w‖ *
          (C₁ * (d.xiHG C₀ (d.mkHG x) * d.logNormHG (d.mkHG x) ^ m)) := by gcongr
    _ = _ := by ring

/-! ## 3. The bound for the `ξ`-integral of translates -/

section Average

variable {χ : CentralCharOn d} {IW : d.IwasawaDatum}

variable (d) in
/-- **Doubling on a small subgroup**: for `J` open in `K`, the integral of
`(a, b) ↦ Ξ((a y)⁻¹ g b x)` over `J × J` is at most `C Ξ(x) Ξ(y) Ξ(g)`. -/
private theorem exists_integral_xi_translate_le (I : IwasawaDecomp ↥d.G) {J : Subgroup ↥I.K}
    (hJ : IsOpen (J : Set ↥I.K)) :
    let ν := (Measure.haar : Measure ↥I.K).comap (Subtype.val : ↥J → ↥I.K)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y g : ↥d.G,
      ∫ p : ↥J × ↥J, I.xi ((((p.1 : ↥I.K) : ↥d.G) * y)⁻¹ * g * (((p.2 : ↥I.K) : ↥d.G) * x))
        ∂ν.prod ν ≤ C * (I.xi x * I.xi y * I.xi g) := by
  intro ν
  have : T2Space ↥d.G := subgroup_t2Space F d.ambient d.G
  have := d.isMulRightInvariant_haar_G
  have : CompactSpace ↥J := isCompact_iff_compactSpace.1 (J.isClosed_of_isOpen hJ).isCompact
  have hν : ν.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) Measure.haar
    (f := J.subtype) hJ.isOpenEmbedding_subtypeVal
  set M := ((Measure.haar : Measure ↥I.K) Set.univ).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  -- one integration
  have h1 : ∀ g₁ g₂ : ↥d.G, ∫ k : ↥J, I.xi (g₁ * ((k : ↥I.K) : ↥d.G) * g₂) ∂ν ≤
      M * (I.xi g₁ * I.xi g₂) := fun g₁ g₂ => by
    have hc : Continuous fun k : ↥I.K => I.xi (g₁ * (k : ↥d.G) * g₂) :=
      I.continuous_xi.comp (by fun_prop)
    have hi := hc.integrable_of_hasCompactSupport (μ := Measure.haar)
      (HasCompactSupport.of_compactSpace _)
    rw [← (inv_mul_eq_iff_eq_mul₀ I.haar_K_toReal_pos.ne').1 (I.integral_xi_mul_mul g₁ g₂)]
    exact (integral_subtype_comap hJ.measurableSet
      fun k : ↥I.K => I.xi (g₁ * (k : ↥d.G) * g₂)).trans_le
        (setIntegral_le_integral hi (.of_forall fun _ => I.xi_nonneg _))
  refine ⟨M * M, by positivity, fun x y g => ?_⟩
  have hc : Continuous fun p : ↥J × ↥J =>
      I.xi ((((p.1 : ↥I.K) : ↥d.G) * y)⁻¹ * g * (((p.2 : ↥I.K) : ↥d.G) * x)) :=
    I.continuous_xi.comp (by fun_prop)
  have hc' : Continuous fun a : ↥J => I.xi (g⁻¹ * ((a : ↥I.K) : ↥d.G) * y) :=
    I.continuous_xi.comp (by fun_prop)
  have hi := hc.integrable_of_hasCompactSupport (μ := ν.prod ν)
    (HasCompactSupport.of_compactSpace _)
  have hi' := hc'.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  have hx := I.xi_nonneg x
  rw [integral_prod _ hi]
  calc _ ≤ ∫ a : ↥J, M * I.xi x * I.xi (g⁻¹ * ((a : ↥I.K) : ↥d.G) * y) ∂ν := by
        refine integral_mono hi.integral_prod_left (hi'.const_mul _) fun a => ?_
        have h2 := h1 ((((a : ↥I.K) : ↥d.G) * y)⁻¹ * g) x
        rw [← I.xi_inv ((((a : ↥I.K) : ↥d.G) * y)⁻¹ * g),
          show ((((a : ↥I.K) : ↥d.G) * y)⁻¹ * g)⁻¹ = g⁻¹ * ((a : ↥I.K) : ↥d.G) * y by group] at h2
        simp only [mul_assoc] at h2 ⊢
        exact h2.trans_eq (by ring)
    _ = M * I.xi x * ∫ a : ↥J, I.xi (g⁻¹ * ((a : ↥I.K) : ↥d.G) * y) ∂ν := integral_const_mul _ _
    _ ≤ M * I.xi x * (M * (I.xi g⁻¹ * I.xi y)) := by gcongr; exact h1 _ _
    _ = _ := by rw [I.xi_inv]; ring

variable (IW) in
/-- The average over `J × J` of a function bounded by `S Ξ(z) σ(z)ⁿ`, `z = (a y)⁻¹ g b x`, is at
most `C S Ξ(x) σ(x)ⁿ Ξ(y) σ(y)ⁿ Ξ(g) σ(g)ⁿ`. -/
private theorem exists_norm_average_le (I : IwasawaDecomp ↥d.G) (hIP : I.P = IW.P0)
    {J : Subgroup ↥I.K} (hJ : IsOpen (J : Set ↥I.K)) (n : ℕ) :
    let ν := (Measure.haar : Measure ↥I.K).comap (Subtype.val : ↥J → ↥I.K)
    let w : ↥d.G → ℝ := fun z => IW.xiHC z * d.logNormModAG z ^ n
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y g : ↥d.G) (S : ℝ) (φ : ↥J × ↥J → ℂ), 0 ≤ S →
      (∀ p, ‖φ p‖ ≤
        S * w ((((p.1 : ↥I.K) : ↥d.G) * y)⁻¹ * g * (((p.2 : ↥I.K) : ↥d.G) * x))) →
      ‖⨍ p, φ p ∂ν.prod ν‖ ≤ C * S * w x * w y * w g := by
  intro ν w
  have : T2Space ↥d.G := subgroup_t2Space F d.ambient d.G
  have : CompactSpace ↥J := isCompact_iff_compactSpace.1 (J.isClosed_of_isOpen hJ).isCompact
  have hν : ν.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) Measure.haar
    (f := J.subtype) hJ.isOpenEmbedding_subtypeVal
  obtain ⟨c₁, c₂, hc₁, hc₂, hΞ⟩ := IW.toIwasawaDecomp.exists_xi_equiv I hIP.symm
  obtain ⟨D, hD, hdbl⟩ := d.exists_integral_xi_translate_le I hJ
  obtain ⟨c, hc, hσ⟩ := d.isLogNorm_logNormModAG.exists_mul_mul_le_mul I.isCompact_K
  set V := (ν.prod ν).real Set.univ
  have hV : 0 ≤ V := measureReal_nonneg
  set s := d.logNormModAG
  have hs := d.isLogNorm_logNormModAG
  have hI : ∀ g, I.xi g ≤ c₁⁻¹ * IW.xiHC g := fun g => (le_inv_mul_iff₀ hc₁).2 (hΞ g).1
  refine ⟨V⁻¹ * (c₂ * (3 * c) ^ n) * D * c₁⁻¹ ^ 3, by positivity, fun x y g S φ hS hφ => ?_⟩
  let z : ↥J × ↥J → ↥d.G := fun p =>
    (((p.1 : ↥I.K) : ↥d.G) * y)⁻¹ * g * (((p.2 : ↥I.K) : ↥d.G) * x)
  have hzc : Continuous z := by fun_prop
  have hs0 : 0 ≤ s y * s g * s x :=
    mul_nonneg (mul_nonneg (hs.nonneg y) (hs.nonneg g)) (hs.nonneg x)
  -- the log-norm of `z`
  have h3 : ∀ p, s (z p) ≤ 3 * c * (s y * s g * s x) := fun p => by
    have e : z p = y⁻¹ * (((p.1 : ↥I.K) : ↥d.G)⁻¹ * g * ((p.2 : ↥I.K) : ↥d.G)) * x := by
      simp only [z]; group
    have h4 := hσ g _ (I.K.inv_mem p.1.val.property) _ p.2.val.property
    have h5 := hs.mul_le (y⁻¹ * (((p.1 : ↥I.K) : ↥d.G)⁻¹ * g * ((p.2 : ↥I.K) : ↥d.G))) x
    have h6 := hs.mul_le y⁻¹ (((p.1 : ↥I.K) : ↥d.G)⁻¹ * g * ((p.2 : ↥I.K) : ↥d.G))
    rw [hs.inv_eq] at h6
    have hy := hs.one_le y
    have hg := hs.one_le g
    have hx := hs.one_le x
    have a1 : s y ≤ s y * s g * s x := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right (hs.nonneg y) (one_le_mul_of_one_le_of_one_le hg hx)
    have a2 : s g ≤ s y * s g * s x := by
      rw [mul_right_comm]
      exact le_mul_of_one_le_left (hs.nonneg g) (one_le_mul_of_one_le_of_one_le hy hx)
    have a3 : s x ≤ s y * s g * s x :=
      le_mul_of_one_le_left (hs.nonneg x) (one_le_mul_of_one_le_of_one_le hy hg)
    have b1 : s y * s g * s x ≤ c * (s y * s g * s x) := le_mul_of_one_le_left hs0 hc
    have b2 : c * s g ≤ c * (s y * s g * s x) := by gcongr
    rw [e]
    linarith
  -- the pointwise bound in terms of the `Ξ` of `I`
  have hφ' : ∀ p, ‖φ p‖ ≤ S * (c₂ * (3 * c) ^ n) * (s y * s g * s x) ^ n * I.xi (z p) :=
    fun p => by
      have h4 := (hΞ (z p)).2
      have h5 := hs.nonneg (z p)
      have h6 := I.xi_nonneg (z p)
      calc ‖φ p‖ ≤ S * (IW.xiHC (z p) * s (z p) ^ n) := hφ p
        _ ≤ S * (c₂ * I.xi (z p) * (3 * c * (s y * s g * s x)) ^ n) := by
            gcongr
            · exact h4
            · exact h3 p
        _ = _ := by rw [mul_pow (3 * c)]; ring
  have hi : Integrable (fun p => I.xi (z p)) (ν.prod ν) :=
    (I.continuous_xi.comp hzc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hx := I.xi_nonneg x
  have hy := I.xi_nonneg y
  have hg := I.xi_nonneg g
  have hx' := hx.trans (hI x)
  have hy' := hy.trans (hI y)
  -- integration, by the doubling principle
  have hm : I.xi x * I.xi y * I.xi g ≤
      c₁⁻¹ * IW.xiHC x * (c₁⁻¹ * IW.xiHC y) * (c₁⁻¹ * IW.xiHC g) :=
    mul_le_mul (mul_le_mul (hI x) (hI y) hy hx') (hI g) hg (mul_nonneg hx' hy')
  have h7 : ‖∫ p, φ p ∂ν.prod ν‖ ≤ S * (c₂ * (3 * c) ^ n) * (s y * s g * s x) ^ n *
      (D * (c₁⁻¹ * IW.xiHC x * (c₁⁻¹ * IW.xiHC y) * (c₁⁻¹ * IW.xiHC g))) := by
    refine (norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall hφ')).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((hdbl x y g).trans (mul_le_mul_of_nonneg_left hm hD))
      (by positivity)
  rw [average_eq, norm_smul, norm_inv, Real.norm_of_nonneg hV]
  refine (mul_le_mul_of_nonneg_left h7 (inv_nonneg.2 hV)).trans_eq ?_
  simp only [w, mul_pow]
  ring

variable (d χ IW) in
/-- The representation `((a, b) f)(g) = f(a⁻¹ g b)` of `G × G` on `𝒞^w(A_G(F)\G(F), χ⁻¹)`. -/
private def weakRep : Representation ℂ (↥d.G × ↥d.G) ↥(d.WeakSchwartzChi χ IW) where
  toFun p := (LinearMap.funLeft ℂ ℂ fun g : ↥d.G => p.1⁻¹ * g * p.2).restrict
    fun _ hf => translate_mem_weakSchwartzChi hf p.1 p.2
  map_one' := LinearMap.ext fun f => Subtype.ext <| funext fun g =>
    congrArg f.val (by simp)
  map_mul' p q := LinearMap.ext fun f => Subtype.ext <| funext fun g =>
    congrArg f.val (by simp only [Prod.fst_mul, Prod.snd_mul]; group)

private theorem weakRep_apply (p : ↥d.G × ↥d.G) (f : ↥(d.WeakSchwartzChi χ IW)) (g : ↥d.G) :
    (weakRep d χ IW p f).val g = f.val (p.1⁻¹ * g * p.2) := rfl

private theorem isSmooth_weakRep : (weakRep d χ IW).IsSmooth where
  isOpen_stabilizer f := by
    obtain ⟨⟨K', ho, -, hK'⟩, -⟩ := mem_weakSchwartzChi_iff.1 f.property
    refine Subgroup.isOpen_mono (H₁ := K'.prod K') (fun p hp => ?_) (ho.prod ho)
    refine Representation.mem_stabilizer.2 (Subtype.ext (funext fun g => ?_))
    exact isBiInvariant_iff_mul_mul.1 hK' _ (K'.inv_mem hp.1) _ hp.2 g

variable (χ IW) in
/-- **The `ξ`-integral of a translate that is insensitive to small translations**: if
`𝒫_{H,ξ}(f((ay)⁻¹ · bx))` does not depend on `a, b ∈ K₂`, it is bounded by
`‖f‖_n Ξ(x) σ(x)ⁿ Ξ(y) σ(y)ⁿ`.  The function may be averaged over `K₂ × K₂`, and the average is
estimated by the doubling principle. -/
private theorem exists_norm_xiIntegral_le_of_forall_eq (ψ : NontrivialAddChar F)
    {K₂ : Subgroup ↥d.G} (hK₂ : IsOpen (K₂ : Set ↥d.G)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ d.WeakSchwartzChi χ IW, d.HasWeakGrowth IW n f → ∀ x y : ↥d.G,
      (∀ a ∈ K₂, ∀ b ∈ K₂, d.xiIntegral χ ψ IW (fun g => f ((a * y)⁻¹ * g * (b * x))) =
        d.xiIntegral χ ψ IW (fun g => f (y⁻¹ * g * x))) →
      ‖d.xiIntegral χ ψ IW (fun g => f (y⁻¹ * g * x))‖ ≤ C * d.weakSeminorm IW n f *
        (IW.xiHC x * d.logNormModAG x ^ n) * (IW.xiHC y * d.logNormModAG y ^ n) := by
  have : T2Space ↥d.G := subgroup_t2Space F d.ambient d.G
  have := isSmooth_weakRep (χ := χ) (IW := IW)
  obtain ⟨I, hIP, -⟩ := exists_iwasawaPair_xi_le_sqrt_rho d IW.FW IW.FV IW.fullW IW.fullV
  -- the open subgroup `J` of `K` over which to average, and its measure
  let J : Subgroup ↥I.K := K₂.subgroupOf I.K
  have hJ : IsOpen (J : Set ↥I.K) := hK₂.preimage continuous_subtypeVal
  have : CompactSpace ↥J := isCompact_iff_compactSpace.1 (J.isClosed_of_isOpen hJ).isCompact
  let ν := (Measure.haar : Measure ↥I.K).comap (Subtype.val : ↥J → ↥I.K)
  have hν : ν.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) Measure.haar
    (f := J.subtype) hJ.isOpenEmbedding_subtypeVal
  let K₃ : Subgroup ↥d.G := J.map I.K.subtype
  have hK₃o : IsOpen (K₃ : Set ↥d.G) := I.isOpen_K.isOpenMap_subtypeVal _ hJ
  have hK₃c : IsCompact (K₃ : Set ↥d.G) :=
    (isCompact_iff_compactSpace.2 ‹CompactSpace ↥J›).image continuous_subtypeVal
  let ι : ↥J →* ↥d.G := I.K.subtype.comp J.subtype
  have hι : Continuous ι := continuous_subtypeVal.comp continuous_subtypeVal
  let σ : Representation ℂ (↥J × ↥J) ↥(d.WeakSchwartzChi χ IW) :=
    (weakRep d χ IW).comp (ι.prodMap ι)
  have : σ.IsSmooth := ⟨fun f => (Representation.IsSmooth.isOpen_stabilizer
    (ρ := weakRep d χ IW) f).preimage (hι.prodMap hι)⟩
  have hK := TauCeti.hasUnitProOrder_of_algebra (A := ℂ) (U := ↥J × ↥J) ℂ
  have hν' := Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure ν
  have hμ : (ν.prod ν).IsMulRightInvariant := Measure.prod.instIsMulRightInvariant
  obtain ⟨D, hD, havg⟩ := exists_norm_average_le IW I.toIwasawaDecomp hIP hJ n
  obtain ⟨E, hE, hint⟩ := d.exists_norm_xiIntegral_le χ ψ IW K₃ hK₃o hK₃c n
  refine ⟨E * D, by positivity, fun f hf hn x y hxy => ?_⟩
  let v : ↥(d.WeakSchwartzChi χ IW) := ⟨_, translate_mem_weakSchwartzChi hf y x⟩
  let A := σ.smoothAverage hK v
  have hσv : ∀ (p : ↥J × ↥J) (g : ↥d.G), (σ p v).val g = f ((ι p.1 * y)⁻¹ * g * (ι p.2 * x)) :=
    fun p g => congrArg f (show y⁻¹ * ((ι p.1)⁻¹ * g * ι p.2) * x = _ by group)
  have hA : ∀ g, A.val g = ⨍ p, (σ p v).val g ∂ν.prod ν := fun g =>
    Representation.map_smoothAverage_eq_average (ν.prod ν) σ hK
      (LinearMap.proj g ∘ₗ (d.WeakSchwartzChi χ IW).subtype) v
  -- the `ξ`-integral is unchanged by averaging
  have h1 : d.xiIntegral χ ψ IW (fun g => f (y⁻¹ * g * x)) = d.xiIntegral χ ψ IW A.val := by
    rw [xiIntegral_of_mem ψ A.property, xiIntegral_of_mem ψ v.property]
    refine (Representation.map_smoothAverage_of_forall_apply_eq σ hK
      (d.xiExtension χ ψ IW) fun p => ?_).symm
    rw [← xiIntegral_of_mem ψ v.property, ← xiIntegral_of_mem ψ (σ p v).property,
      funext (hσv p)]
    exact hxy _ p.1.property _ p.2.property
  -- the average is bi-`K₃`-invariant
  have h2 : IsBiInvariant K₃ A.val := isBiInvariant_iff_mul_mul.2 fun k hk k' hk' g => by
    obtain ⟨a, ha, rfl⟩ := hk
    obtain ⟨b, hb, rfl⟩ := hk'
    have h := congrFun (congrArg Subtype.val
      (σ.apply_smoothAverage_apply hK (⟨a, ha⟩⁻¹, ⟨b, hb⟩) v)) g
    refine Eq.trans (congrArg A.val ?_) h
    change _ = (ι (⟨a, ha⟩⁻¹))⁻¹ * g * ι ⟨b, hb⟩
    rw [map_inv, inv_inv]
    rfl
  -- growth of the average
  have h3 : ∀ g, ‖A.val g‖ ≤ D * d.weakSeminorm IW n f * (IW.xiHC x * d.logNormModAG x ^ n) *
      (IW.xiHC y * d.logNormModAG y ^ n) * (IW.xiHC g * d.logNormModAG g ^ n) := fun g => by
    rw [hA]
    exact havg x y g _ _ (weakSeminorm_nonneg n f) fun p => by rw [hσv]; exact hn.norm_le _
  rw [h1]
  refine (hint A.val A.property h2 (hasWeakGrowth_iff.2 ⟨_, h3⟩)).trans ?_
  exact (mul_le_mul_of_nonneg_left (weakSeminorm_le h3) hE).trans_eq (by ring)

end Average

/-- **Growth of the `ξ`-integral of translates** (Thesis Lemma 9.2.6(ii); Beuzart-Plessis,
Astérisque 418, Lemma 7.3.1(ii), pp. 167-171): for `f ∈ 𝒞^w(A_G(F)\G(F), χ⁻¹)` bi-invariant under
`K'`,
`|𝒫_{H,ξ}(f(y⁻¹ · x))| ≤ C ‖f‖_n Ξ^{H\G}(x) σ_{H\G}(x)^m Ξ^{H\G}(y) σ_{H\G}(y)^m`,
with `C` depending on `K'` and `m` only on `n`. -/
theorem exists_norm_xiIntegral_translate_le {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (n : ℕ) :
    ∃ m : ℕ, ∀ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) → IsCompact (K' : Set ↥d.G) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ d.WeakSchwartzChi χ IW, IsBiInvariant K' f →
        d.HasWeakGrowth IW n f → ∀ x y : ↥d.G,
          ‖d.xiIntegral χ ψ IW (fun g => f (y⁻¹ * g * x))‖ ≤ C * d.weakSeminorm IW n f *
            (d.xiHG C₀ (d.mkHG x) * d.logNormHG (d.mkHG x) ^ m) *
            (d.xiHG C₀ (d.mkHG y) * d.logNormHG (d.mkHG y) ^ m) := by
  obtain ⟨_, l, b, hb, hf, h0⟩ := d.exists_isFrame_z00
  obtain ⟨S, C₁, m, hS, hC₁, hdec⟩ := exists_cone_bound hb hf h0 IW hC₀ hC₀' n
  refine ⟨m, fun K' hK'o _ => ?_⟩
  obtain ⟨K₁, hK₁o, -, hK₁⟩ := exists_compactOpen_conj_mem hS hK'o
  obtain ⟨c, -, hoff⟩ := exists_xi_ne_one_of_mem_cone hb hf h0 ψ hK₁o
  obtain ⟨K₂, hK₂o, -, hon⟩ := exists_subgroup_coneLE hb hf h0 ψ c hK₁o
  obtain ⟨C₂, hC₂, havg⟩ := exists_norm_xiIntegral_le_of_forall_eq χ IW ψ hK₂o n
  obtain ⟨C₃, hC₃, htr⟩ := exists_weakSeminorm_translate_le (IW := IW) n hS hS
  -- the bound on the cone, for functions bi-invariant under `K₁`
  have hcone : ∀ f ∈ d.WeakSchwartzChi χ IW, IsBiInvariant K₁ f → d.HasWeakGrowth IW n f →
      ∀ x ∈ d.cone hb hf, ∀ y ∈ d.cone hb hf,
        ‖d.xiIntegral χ ψ IW (fun g => f (y⁻¹ * g * x))‖ ≤ C₂ * d.weakSeminorm IW n f *
          (IW.xiHC x * d.logNormModAG x ^ n) * (IW.xiHC y * d.logNormModAG y ^ n) := by
    intro f hfm hfK hfn x hx y hy
    have hT := xiIntegral_translate (ψ := ψ) (translate_mem_weakSchwartzChi hfm y x)
    have hfK' := isBiInvariant_iff_mul_mul.1 hfK
    have hw : ∀ z, 0 ≤ IW.xiHC z * d.logNormModAG z ^ n := fun z =>
      mul_nonneg (IW.toIwasawaDecomp.xi_nonneg z) (pow_nonneg (d.isLogNorm_logNormModAG.nonneg z) n)
    have h00 : 0 ≤ C₂ * d.weakSeminorm IW n f * (IW.xiHC x * d.logNormModAG x ^ n) *
        (IW.xiHC y * d.logNormModAG y ^ n) :=
      mul_nonneg (mul_nonneg (mul_nonneg hC₂ (weakSeminorm_nonneg n f)) (hw x)) (hw y)
    have hzero : ∀ {a : ℂ}, a ≠ 1 → d.xiIntegral χ ψ IW (fun g => f (y⁻¹ * g * x)) =
        a * d.xiIntegral χ ψ IW (fun g => f (y⁻¹ * g * x)) →
        ‖d.xiIntegral χ ψ IW (fun g => f (y⁻¹ * g * x))‖ ≤ C₂ * d.weakSeminorm IW n f *
          (IW.xiHC x * d.logNormModAG x ^ n) * (IW.xiHC y * d.logNormModAG y ^ n) :=
      fun {a} ha h => by
        have h0 : d.xiIntegral χ ψ IW (fun g => f (y⁻¹ * g * x)) = 0 := by
          by_contra hne
          exact ha (mul_right_cancel₀ hne (h.symm.trans (one_mul _).symm))
        rw [h0, norm_zero]
        exact h00
    by_cases hxc : x ∈ coneLE hb hf c
    · by_cases hyc : y ∈ coneLE hb hf c
      · -- both points in the truncated cone: average
        refine havg f hfm hfn x y fun a ha b hb' => ?_
        obtain ⟨h, hh, k, hk, e⟩ := hon y hyc a ha
        obtain ⟨h', hh', k', hk', e'⟩ := hon x hxc b hb'
        have h1 := hT h h'
        rw [hh, hh', inv_one, one_mul, one_mul] at h1
        refine Eq.trans (congrArg _ (funext fun g => ?_)) h1
        exact (congrArg f (by rw [e, e']; group)).trans (hfK' _ (K₁.inv_mem hk) _ hk' _)
      · -- `y` off the truncated cone: the value is `0`
        obtain ⟨h, hh, hk⟩ := hoff y hy hyc
        have h1 := hT h 1
        rw [xi_one, inv_one, mul_one] at h1
        refine hzero hh ((congrArg _ (funext fun g => ?_)).trans h1)
        rw [← hfK' _ (K₁.inv_mem hk) 1 K₁.one_mem]
        exact congrArg f (by rw [Subgroup.coe_one]; group)
    · -- `x` off the truncated cone: the value is `0`
      obtain ⟨h, hh, hk⟩ := hoff x hx hxc
      have h1 := hT 1 h
      rw [xi_one, one_mul] at h1
      refine hzero (fun e => hh (inv_eq_one.1 e))
        ((congrArg _ (funext fun g => ?_)).trans h1)
      rw [← hfK' 1 K₁.one_mem _ hk]
      exact congrArg f (by rw [Subgroup.coe_one]; group)
  -- reduction to the cone: `x = h₁ x₁ k₁`, `y = h₂ y₁ k₂`, and `f` is replaced by `f(k₂⁻¹ · k₁)`
  refine ⟨C₂ * C₃ * C₁ * C₁, by positivity, fun f hfm hfK hfn x y => ?_⟩
  obtain ⟨h₁, x₁, hx₁, k₁, hk₁, hx, hlex⟩ := hdec x
  obtain ⟨h₂, y₁, hy₁, k₂, hk₂, hy, hley⟩ := hdec y
  obtain ⟨hgr, hsem⟩ := htr f hfn k₂ hk₂ k₁ hk₁
  have hmem := translate_mem_weakSchwartzChi hfm k₂ k₁
  have hbi : IsBiInvariant K₁ fun g => f (k₂⁻¹ * g * k₁) :=
    isBiInvariant_iff_mul_mul.2 fun κ hκ κ' hκ' g => by
      rw [← isBiInvariant_iff_mul_mul.1 hfK _ (hK₁ κ hκ k₂ hk₂) _ (hK₁ κ' hκ' k₁ hk₁)
        (k₂⁻¹ * g * k₁)]
      exact congrArg f (by group)
  have h1 := hcone _ hmem hbi hgr x₁ hx₁ y₁ hy₁
  have h2 : ‖d.xiIntegral χ ψ IW (fun g => f (y⁻¹ * g * x))‖ =
      ‖d.xiIntegral χ ψ IW (fun g => f (k₂⁻¹ * (y₁⁻¹ * g * x₁) * k₁))‖ := by
    have h3 := xiIntegral_translate (ψ := ψ) (translate_mem_weakSchwartzChi hmem y₁ x₁) h₂ h₁
    have h4 := congrArg norm h3
    rw [norm_mul, norm_mul, norm_inv, xi, xi, Circle.norm_coe, Circle.norm_coe, inv_one, one_mul,
      one_mul] at h4
    refine Eq.trans (congrArg (fun φ => ‖d.xiIntegral χ ψ IW φ‖) (funext fun g => ?_)) h4
    exact congrArg f (by rw [hx, hy]; group)
  rw [h2]
  have hx0 := (mul_nonneg (IW.toIwasawaDecomp.xi_nonneg x₁)
    (pow_nonneg (d.isLogNorm_logNormModAG.nonneg x₁) n))
  have hy0 := (mul_nonneg (IW.toIwasawaDecomp.xi_nonneg y₁)
    (pow_nonneg (d.isLogNorm_logNormModAG.nonneg y₁) n))
  have hS0 := weakSeminorm_nonneg (IW := IW) n f
  calc _ ≤ C₂ * (C₃ * d.weakSeminorm IW n f) *
        (C₁ * (d.xiHG C₀ (d.mkHG x) * d.logNormHG (d.mkHG x) ^ m)) *
        (C₁ * (d.xiHG C₀ (d.mkHG y) * d.logNormHG (d.mkHG y) ^ m)) := by
        refine h1.trans ?_
        have hx1 := hx0.trans hlex
        gcongr
    _ = _ := by ring

end GGPData

end GSpinGGP
