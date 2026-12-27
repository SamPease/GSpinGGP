/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ExplicitIntertwining
import GSpinGGP.Foundations.GSpinLipschitz
import GSpinGGP.Foundations.RegularRestriction
import GSpinGGP.Sanity.XiIntegral
import GSpinGGP.Sanity.AxiomRedTeam.WholeSystem

/-!
# Sanity checks for the explicit tempered intertwining `𝓛_π`

* `toyD_Lpi_trivialRep`: for the datum `toyD` (`H = A_{G,H}`) and `π = 1`,
  `𝓛_1(a, b) = a conj(b)`. So `𝓛_π` is not identically zero, and it is linear in the first variable
  and conjugate-linear in the second. The value `0` which `xiIntegral` takes outside `𝒞^w` is not
  involved: the coefficient is in `𝒞^w`.
* `toyD_LpiForm_ne_zero`: the forms `𝓛_π(·, e')` are not all zero, so the equivariance they satisfy
  is not a statement about `0` only.
* `Lpi_eq_zero_of_rho_eq`: for every datum, if `e` is fixed by some `h ∈ H(F)` with `ξ(h) ≠ 1`, then
  `𝓛_π(e, ·) = 0`. (On `toyD`, `ξ = 1`, and there is no such `h`.)
* `exists_lam_eq`: `λ : H(F) → F` is surjective if `r ≥ 1`, so `ξ = ψ ∘ λ` is then not trivial.
* `exists_Lpi_rho_eq_xi_mul`: for every datum with `r ≥ 1` and `π = L²(G(F)/A_G(F))`, there are `h`
  and `e` with `ξ(h)` not real, `𝓛_π(e, e) ≠ 0` and `𝓛_π(π(h)e, e) = ξ(h) 𝓛_π(e, e)`. So `𝓛_π` can
  be nonzero when `ξ ≠ 1`, and `ξ` cannot be replaced by `1` or by `ξ⁻¹` in the equivariance.
-/

open MeasureTheory GSpinGGP.AxiomRedTeam
open scoped ComplexConjugate

namespace GSpinGGP.Sanity

open GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝕋" => (toyD (F := F))

/-- Every vector of the trivial representation is smooth. -/
private theorem mem_localSmoothVectors_trivialRep (d : GGPData F) (a : (trivialRep ↥d.G).H) :
    a ∈ localSmoothVectors F (trivialRep ↥d.G) := by
  rw [localSmoothVectors_of_isUltrametricDist]
  exact (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun u _ => trivialRep_ρ_apply _ u a⟩

/-- On the toy datum, `f ↦ f(1)` is the continuous extension of `f ↦ ∫ f ξ` to `𝒞^w`. -/
private theorem toyD_xiIntegral (χ : CentralCharOn (𝕋)) (ψ : NontrivialAddChar F)
    (IW : (𝕋).IwasawaDatum) {f : ↥(𝕋).G → ℂ} (hf : f ∈ (𝕋).WeakSchwartzChi χ IW) :
    (𝕋).xiIntegral χ ψ IW f = f 1 := by
  let ℓ : ↥((𝕋).WeakSchwartzChi χ IW) →ₗ[ℂ] ℂ := (LinearMap.proj 1).comp (Submodule.subtype _)
  have hℓ : (𝕋).IsXiExtension χ ψ IW ℓ :=
    { continuous := localIsWeakContinuous_iff.2 fun _ _ _ n =>
        ⟨IW.xiHC 1 * (𝕋).logNormModAG 1 ^ n, fun _ _ hn =>
          (HasWeakGrowth.norm_le hn 1).trans_eq (mul_comm _ _)⟩
      eq_integral := fun f hf => (toyD_kernelK χ ψ hf.1 1).symm.trans (by
        simp only [kernelK, kernelIntegrand, inv_one, one_mul, mul_one]) }
  rw [xiIntegral_of_mem ψ hf,
    xiExtension_eq_of_isXiExtension (fun _ _ => IsXiExtension.unique) hℓ]
  rfl

/-- **`𝓛_1(a, b) = a conj(b)` on the toy datum**: `H(F)/A_{G,H}(F)` is a point of mass `1` and
`ξ = 1`. -/
theorem toyD_Lpi_trivialRep (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) (a b : ℂ) :
    (𝕋).Lpi (CentralCharOn.one (𝕋)) ψ IW (trivialRep ↥(𝕋).G) a b = a * conj b := by
  have hf := (𝕋).matCoeff_mem_weakSchwartzChi IW toyD_trivialRep_isTempCC.isTemperedChi
    (mem_localSmoothVectors_trivialRep (𝕋) a) (mem_localSmoothVectors_trivialRep (𝕋) b)
  refine (toyD_xiIntegral _ ψ IW hf).trans ?_
  exact congrArg (fun v : ℂ => a * conj v) (trivialRep_ρ_apply _ _ b)

/-- The forms `𝓛_π(·, e') ∈ Hom_H(π^∞, ξ)` are not all zero. -/
theorem toyD_LpiForm_ne_zero (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) :
    (𝕋).LpiForm ψ IW toyD_trivialRep_isTempCC.isTemperedChi ≠ 0 := by
  intro h
  let v : ↥(localSmoothVectors F (trivialRep ↥(𝕋).G)) :=
    ⟨(1 : ℂ), mem_localSmoothVectors_trivialRep (𝕋) _⟩
  have h1 := LinearMap.congr_fun (congrArg Subtype.val (LinearMap.congr_fun h v)) v
  rw [LpiForm_apply, toyD_Lpi_trivialRep ψ IW 1 1, map_one, mul_one] at h1
  exact one_ne_zero h1

/-- If `π(h)e = e` for some `h ∈ H(F)` with `ξ(h) ≠ 1`, then `𝓛_π(e, e') = 0` for all `e'`. -/
theorem Lpi_eq_zero_of_rho_eq {d : GGPData F} {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π) {e e' : π.H}
    (he : e ∈ localSmoothVectors F π) (he' : e' ∈ localSmoothVectors F π) {h : ↥d.H}
    (hh : π.ρ h e = e) (hξ : d.xi ψ.toAddChar h ≠ 1) : d.Lpi χ ψ IW π e e' = 0 := by
  have key := d.Lpi_rho_rho ψ IW hπ he he' h 1
  rw [hh, xi_one, map_one, mul_one, OneMemClass.coe_one, map_one] at key
  exact by_contra fun h0 => hξ ((mul_eq_right₀ h0).1 key.symm)

/-- **`λ : H(F) → F` is surjective if `r ≥ 1`**: `λ` takes every value on the scalar multiples in
`N` of the transvections along `z₁` and a multiple of `z₀`. -/
theorem exists_lam_eq (d : GGPData F) (hr : 0 < d.r) (a : F) : ∃ h : ↥d.H, d.lam h = a := by
  have hb : ∀ k l : ℤ, |k| ≤ d.r → |l| ≤ d.r →
      bform d.QV (d.zV k) (d.zV l) = if k + l = 0 then (d.ν : F) else 0 := fun k l hk hl => by
    rw [d.bform_QV_zV]; exact bform_splitOddForm_zvec _ _ hk hl
  have h0 : |(0 : ℤ)| ≤ d.r := by simp
  have h1 : |(1 : ℤ)| ≤ d.r := by rw [abs_one]; exact_mod_cast hr
  have hu : d.QV (d.zV 1) = 0 := by
    rw [← QuadraticMap.associated_eq_self_apply F, ← bform, hb 1 1 h1 h1,
      ite_eq_right (by norm_num)]
  let v : d.V := (-(a / (2 * (d.ν : F) ^ 2))) • d.zV 0
  have huv : bform d.QV (d.zV 1) v = 0 := by
    rw [map_smul, hb 1 0 h1 h0, ite_eq_right (by norm_num), smul_zero]
  let s := gspinTransvection d.nondeg_QV hu huv
  have hs : ∀ w, bform d.QV (d.zV 1) w = 0 →
      specP d.QV s w = w - (2 * bform d.QV v w) • d.zV 1 := fun w hw => by
    rw [specP_gspinTransvection, hw]
    simp only [mul_zero, zero_smul, add_zero, sub_zero]
  -- `s` fixes the flag pointwise and lies in the unipotent radical, up to a scalar
  have hz : d.zV 1 ∈ d.flag.top :=
    Submodule.subset_span ⟨⟨d.r - 1, Nat.sub_lt hr Nat.one_pos⟩,
      congrArg d.zV (show (d.r : ℤ) - ((d.r - 1 : ℕ) : ℤ) = 1 by omega)⟩
  have htop : ∀ w ∈ d.flag.top, specP d.QV s w = w := fun w hw => by
    refine Submodule.span_induction (p := fun w _ => specP d.QV s w = w) ?_ (map_zero _)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy]) (fun c x _ hx => by rw [map_smul, hx]) hw
    rintro _ ⟨j, rfl⟩
    have hj : (j : ℕ) < d.r := j.isLt
    have hj' : |(d.r : ℤ) - (j : ℕ)| ≤ d.r := by rw [abs_le]; omega
    rw [hs _ (by rw [hb 1 _ h1 hj', ite_eq_right (by omega)])]
    simp only [v, map_smul, LinearMap.smul_apply]
    rw [hb 0 _ h0 hj', ite_eq_right (by omega)]
    simp
  have hSO : s ∈ flagUnipSO d.flag := by
    refine ⟨mem_flagStab_iff.2 fun i w hw => ?_, fun i w hw => ?_, fun w hw => ?_⟩
    · rwa [htop w (d.flag.strictMono.monotone (Fin.le_last i) hw)]
    · rw [htop w (d.flag.strictMono.monotone (Fin.le_last _) hw), sub_self]; exact zero_mem _
    · rw [hs w (hw _ hz), sub_sub_cancel_left]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hz)
  obtain ⟨c, hc⟩ := d.exists_mul_scalarGSpin_mem_N_of_mem_flagUnipSO hSO
  have hn : ∀ y, d.nPart (d.inr y) = y := fun y => by
    simp only [nPart, fst_inr_eq_one, map_one, inv_one, one_mul, snd_inr]
  refine ⟨⟨d.inr (s * scalarGSpin d.QV c), show d.nPart _ ∈ d.N by rwa [hn]⟩, ?_⟩
  -- only the term `i = 0` of `λ` is nonzero
  have hν : (d.ν : F) ≠ 0 := d.ν.ne_zero
  have hm : |(-1 : ℤ)| ≤ d.r := by rwa [abs_neg]
  rw [lam, Finset.sum_eq_single (⟨0, hr⟩ : Fin d.r)]
  · change bform d.QV (d.zV (-1)) (specP d.QV (d.nPart (d.inr _)) (d.zV 0)) = a
    rw [hn, specP_mul_apply, specP_scalarGSpin_eq_one, FunLike.coe_one_eq_id, id, hs _ (by
      rw [hb 1 0 h1 h0]; simp)]
    simp only [v, map_sub, map_smul, LinearMap.smul_apply, hb 0 0 h0 h0, hb (-1) 0 hm h0,
      hb (-1) 1 hm h1]
    simp
    field_simp
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have hi' : |((i : ℕ) : ℤ)| ≤ d.r := by rw [abs_le]; omega
    have hi'' : |-((i : ℕ) : ℤ) - 1| ≤ d.r := by rw [abs_le]; omega
    change bform d.QV _ (specP d.QV (d.nPart (d.inr _)) _) = 0
    rw [hn, specP_mul_apply, specP_scalarGSpin_eq_one, FunLike.coe_one_eq_id, id, hs _ (by
      rw [hb 1 _ h1 hi', ite_eq_right (by omega)])]
    simp only [v, map_sub, map_smul, LinearMap.smul_apply, hb 0 _ h0 hi', hb _ _ hi'' hi']
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  · simp

/-- For `r ≥ 1`, `ξ` takes a non-real value. -/
theorem exists_xi_ne_conj (ψ : NontrivialAddChar F) (d : GGPData F) (hr : 0 < d.r) :
    ∃ h : ↥d.H, d.xi ψ.toAddChar h ≠ conj (d.xi ψ.toAddChar h) := by
  obtain ⟨y, hy⟩ := AddChar.ne_one_iff.1 ψ.ne_one
  obtain ⟨h, hh⟩ := exists_lam_eq d hr (y / 2)
  refine ⟨h, fun hc => hy ?_⟩
  rw [xi, hh, ← Circle.coe_inv_eq_conj] at hc
  rw [← add_halves y, AddChar.map_add_eq_mul, mul_eq_one_iff_eq_inv]
  exact Circle.coe_injective hc
/-- For an open subgroup `E` of finite volume and `φ = 1_E`, `⟨λ(y)φ, φ⟩ = vol(E) 1_E(y)`. -/
private theorem regCoeff_indicator {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {E : Subgroup G} (hE : IsOpen (E : Set G)) (y : G) :
    regCoeff ((E : Set G).indicator 1) y =
      ((Measure.haar : Measure G).real E : ℂ) * (E : Set G).indicator 1 y := by
  have h : ∀ x, star ((E : Set G).indicator (1 : G → ℂ) (y⁻¹ * x)) * (E : Set G).indicator 1 x =
      (E : Set G).indicator (fun _ => (E : Set G).indicator (1 : G → ℂ) y) x := fun x => by
    by_cases hx : x ∈ (E : Set G)
    · have hxy : y⁻¹ * x ∈ (E : Set G) ↔ y ∈ (E : Set G) := by
        simp only [SetLike.mem_coe] at hx ⊢
        rw [E.mul_mem_cancel_right hx, inv_mem_iff]
      by_cases hy : y ∈ (E : Set G)
      · simp [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem (hxy.2 hy)]
      · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hy,
          Set.indicator_of_notMem fun hh => hy (hxy.1 hh)]
    · simp [Set.indicator_of_notMem hx]
  rw [regCoeff, integral_congr_ae (.of_forall h), integral_indicator_const _ hE.measurableSet,
    Complex.real_smul]

/-- The representation of `G(F)` on `L²(G(F)/A_G(F))` by left translations. -/
noncomputable def regModAG (d : GGPData F) : UnitaryRep ↥d.G :=
  (leftRegular d.GmodAG).comap (QuotientGroup.mk' d.AG) QuotientGroup.continuous_mk

/-- **`𝓛_π ≠ 0` for `π = L²(G(F)/A_G(F))`**, for every GGP datum. -/
theorem exists_Lpi_regModAG_ne_zero (d : GGPData F) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) : ∃ e ∈ localSmoothVectors F (regModAG d),
      d.matCoeff (regModAG d) e e ∈ d.WeakSchwartzChi (CentralCharOn.one d) IW ∧
      d.Lpi (CentralCharOn.one d) ψ IW (regModAG d) e e ≠ 0 := by
  obtain ⟨K', hK'o, hK'c, f, hmem, hf, hf0, hne⟩ := 
    exists_subgroup_hcSchwartzChi_integral_ne_zero ψ (CentralCharOn.one d) IW
  let E : Subgroup d.GmodAG := K'.map (QuotientGroup.mk' d.AG)
  have hEo : IsOpen (E : Set d.GmodAG) := QuotientGroup.isOpenMap_coe _ hK'o
  have hEt : (Measure.haar : Measure d.GmodAG) E ≠ ⊤ :=
    (hK'c.image QuotientGroup.continuous_mk).measure_lt_top.ne
  have hE0 : (Measure.haar : Measure d.GmodAG).real E ≠ 0 :=
    (ENNReal.toReal_pos (hEo.measure_pos _ ⟨1, E.one_mem⟩).ne' hEt).ne'
  have hφ : MemLp ((E : Set d.GmodAG).indicator (1 : d.GmodAG → ℂ)) 2 Measure.haar :=
    memLp_indicator_const 2 hEo.measurableSet.nullMeasurableSet 1 (.inr hEt)
  let e : (regModAG d).H := hφ.toLp _
  -- the coefficient is `vol(E) f`
  have hcoeff : d.matCoeff (regModAG d) e e =
      ((Measure.haar : Measure d.GmodAG).real E : ℂ) • f := funext fun g => by
    have hgE : (g : d.GmodAG) ∈ (E : Set d.GmodAG) ↔ ∃ a : ↥d.AG, (a : ↥d.G)⁻¹ * g ∈ K' := by
      constructor
      · rintro ⟨k, hk, hkg⟩
        have hc := Subgroup.mem_center_iff.1 (d.AG_le_center (QuotientGroup.eq.1 hkg)) k
        exact ⟨⟨k⁻¹ * g, QuotientGroup.eq.1 hkg⟩, by
          rw [mul_inv_cancel_left] at hc
          change (k⁻¹ * g)⁻¹ * g ∈ K'
          rwa [inv_mul_eq_iff_eq_mul.2 hc]⟩
      · rintro ⟨a, ha⟩
        refine ⟨_, ha, ?_⟩
        rw [map_mul, map_inv, show QuotientGroup.mk' d.AG (a : ↥d.G) = 1 from
          (QuotientGroup.eq_one_iff _).2 a.property, inv_one, one_mul]
        rfl
    refine (inner_leftRegular_toLp hφ (g : d.GmodAG)).trans ?_
    rw [regCoeff_indicator hEo, Pi.smul_apply, smul_eq_mul]
    congr 1
    by_cases h : ∃ a : ↥d.AG, (a : ↥d.G)⁻¹ * g ∈ K'
    · obtain ⟨a, ha⟩ := h
      rw [Set.indicator_of_mem (hgE.2 ⟨a, ha⟩), hf a g ha]
      simp [CentralCharOn.one]
    · rw [Set.indicator_of_notMem (fun hg => h (hgE.1 hg)), hf0 g h]
  -- `e` is fixed by `K'`
  have he : e ∈ localSmoothVectors F (regModAG d) := by
    rw [localSmoothVectors_of_isUltrametricDist]
    refine (mem_smoothVectors_iff _).2 ⟨K', hK'o, fun k hk => Lp.ext ?_⟩
    filter_upwards [Measure.coeFn_leftRegular (Measure.haar : Measure d.GmodAG) (𝕜 := ℂ) (E := ℂ)
      2 (k : d.GmodAG) e, (measurePreserving_mul_left Measure.haar
      (k : d.GmodAG)⁻¹).quasiMeasurePreserving.ae_eq_comp hφ.coeFn_toLp, hφ.coeFn_toLp]
      with x h1 h2 h3
    refine h1.trans (h2.trans (Eq.trans ?_ h3.symm))
    have hkE : (k : d.GmodAG)⁻¹ ∈ E := E.inv_mem ⟨k, hk, rfl⟩
    have hiff : (k : d.GmodAG)⁻¹ * x ∈ (E : Set d.GmodAG) ↔ x ∈ (E : Set d.GmodAG) :=
      E.mul_mem_cancel_left hkE
    rw [Function.comp_apply]
    by_cases hx : x ∈ (E : Set d.GmodAG)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.2 hx)]; rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.1 hx)]
  have hw := HCSchwartzChi_subset_weakSchwartzChi d _ IW hmem
  refine ⟨e, he, hcoeff ▸ Submodule.smul_mem _ _ hw, ?_⟩
  rw [Lpi, hcoeff, xiIntegral_smul, d.xiIntegral_eq_integral_of_exists
    (d.existsUnique_isXiExtension _ ψ IW).exists hmem]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hE0) hne
/-- **`𝓛_π ≠ 0` and its equivariance under `ξ ≠ 1`**: for every datum with `r ≥ 1` (e.g. the
`GSpin₃ ≅ GL₂` datum) and `π = L²(G(F)/A_G(F))`, there are `h ∈ H(F)` with `ξ(h)` not real and a
smooth `e` with `𝓛_π(e, e) ≠ 0` and `𝓛_π(π(h)e, e) = ξ(h) 𝓛_π(e, e)`. The last value differs from
`𝓛_π(e, e)` and from `conj(ξ(h)) 𝓛_π(e, e)`. -/
theorem exists_Lpi_rho_eq_xi_mul (d : GGPData F) (hr : 0 < d.r) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) :
    ∃ (h : ↥d.H) (e : (regModAG d).H), e ∈ localSmoothVectors F (regModAG d) ∧
      d.xi ψ.toAddChar h ≠ 1 ∧ d.xi ψ.toAddChar h ≠ conj (d.xi ψ.toAddChar h) ∧
      d.Lpi (CentralCharOn.one d) ψ IW (regModAG d) e e ≠ 0 ∧
      d.Lpi (CentralCharOn.one d) ψ IW (regModAG d) ((regModAG d).ρ h e) e =
        d.xi ψ.toAddChar h * d.Lpi (CentralCharOn.one d) ψ IW (regModAG d) e e := by
  obtain ⟨h, hh⟩ := exists_xi_ne_conj ψ d hr
  obtain ⟨e, he, hw, hne⟩ := exists_Lpi_regModAG_ne_zero d ψ IW
  refine ⟨h, e, he, fun h1 => hh (by rw [h1, map_one]), hh, hne, ?_⟩
  have hm : d.matCoeff (regModAG d) ((regModAG d).ρ h e) e =
      fun g => d.matCoeff (regModAG d) e e ((h : ↥d.G)⁻¹ * g * 1) :=
    funext fun g => by simpa using d.matCoeff_rho_rho e e (h : ↥d.G) 1 g
  have key := xiIntegral_translate ψ hw h 1
  simp only [OneMemClass.coe_one] at key
  rw [Lpi, hm, key, xi_one, inv_one, mul_one, Lpi]

end GSpinGGP.Sanity
