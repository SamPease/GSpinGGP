/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CommutantSquarefree
import GSpinGGP.GGP.RegularNilpotentConverse
import GSpinGGP.Foundations.WittIndexBound
import GSpinGGP.TraceFormula.SOLieCThetaSupport

/-!
# Factorization of `c_θ` on pure tensors `θ_W ⊗ θ_V`

For a Luo datum `L` and a semisimple `Y ∈ so(W)` whose moved centralizer `T_Y = torusH Y` is
commutative (in particular, `Y` with `L.IsW1Elt Y` or `Y ∈ 𝔱_♮(F)` for `T : L.W1Torus`;
Waldspurger 2010 §7.3, §7.9, pp. 1213–1214, 1219):

* `LuoDatum.orbitSpec_iff_specH_and_specG`: since `dim range Y` is even
  (`even_finrank_range_of_skew_isSemisimple`), `Even (dim V''(Y)) ↔ Even (dim V)` and
  `Even (dim W''(Y)) ↔ ¬ Even (dim V)`, so Luo's orbit condition `OrbitSpec (ker Y)` matches
  Waldspurger's `SpecH Y ∧ SpecG Y` on components.
* `LuoDatum.orbitH_unique`, `LuoDatum.orbitG_unique`, `LuoDatum.orbitChoice_unique`: at most one
  regular nilpotent orbit of `so(W)_Y`, `so(V)_{Y ⊕ 0}`, resp. `𝔤_{(Y, Y ⊕ 0)}` satisfies the
  recipe (`SpecH`, `SpecG`, `OrbitSpec`).  Nilpotent centralizer elements vanish on `(ker Y)^⊥`
  (`eq_zero_of_isNilpotent_of_commute_torusH`), regular nilpotents have minimal centralizer on
  `ker Y` resp. `V''(Y)`, and `exists_isometry_conj_of_finrank_soCent_eq` conjugates them by an
  element of `SO` fixing the orthogonal complement pointwise.
* `LuoDatum.cTheta_pureTensorLie_of_commute_torusH`, `LuoDatum.cTheta_pureTensorLie`,
  `LuoDatum.cTheta_pureTensorLie_of_isNatW`: for `W` and `V` not hyperbolic planes and
  quasi-characters `θ_W` on `so(W)`, `θ_V` on `so(V)`,
  `L.cTheta ψ (L.pureTensorLie θ_W θ_V) (L.pair Y (L.extLie Y)) =
  L.cThetaW ψ θ_W Y * L.cFW ψ θ_V Y`.
* `LuoDatum.cond4_of_nilReg_nonempty`, `LuoDatum.cTheta_eq_zero_of_not_cond4`: a regular
  nilpotent of `so(W)_Y` (resp. `so(V)_{Y ⊕ 0}`) makes `ker Y` (resp. `V''(Y)`) quasi-split
  (`isQuasiSplitQF_of_finrank_soCent_eq`); with the parity above this is condition (4) of
  Waldspurger 2010 §7.3 (p. 1213, where the forward implication, (4) ⇒ `H''` resp. `G''` split,
  is printed; the converse is proved here).  So where (4) fails, `𝔤_{(Y, Y ⊕ 0)}` has no regular
  nilpotent orbit and `c_θ(Y, Y ⊕ 0) = 0` for every `θ`: `germLie` is `0` off `Nil_reg`, as in
  Beuzart-Plessis (Astérisque 418, Prop. 4.5.1 2.(i), p. 96: if `G_X` is not quasi-split then
  `c_θ(X) = 0`, since `Nil_reg(𝔤_X)` is empty).  This is the case of the tori of Luo's `𝒯`
  (Luo §7.1, pp. 40–41) that are not in Waldspurger's `𝒯`.
-/

noncomputable section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## `extLie` basic properties and parity match -/

section Parity

theorem mem_soW_iff_skew (Y : L.EndW) :
    Y ∈ L.soW ↔ ∀ u w, bform L.QW (L.asW Y u) w = -bform L.QW u (L.asW Y w) := by
  rw [L.mem_soW_iff_isSkewAdjoint, LinearMap.isSkewAdjoint_iff]
  rfl

theorem mem_soV_iff_skew (X : L.EndV) :
    X ∈ L.soV ↔ ∀ u w, bform L.QV (L.asV X u) w = -bform L.QV u (L.asV X w) := by
  rw [L.mem_soV_iff_isSkewAdjoint, LinearMap.isSkewAdjoint_iff]
  rfl

/-- `ker(Y ⊕ 0) = V''(Y) = ker Y ⊕ Z`. -/
theorem ker_extLie (Y : L.EndW) :
    LinearMap.ker (L.asV (L.extLie Y)) = L.V2sub Y := by
  ext ⟨w, z⟩
  change L.extLie (L.asW Y) (w, z) = 0 ↔ _
  rw [L.extLie_apply]
  simp [V2sub]

/-- `Y ⊕ 0` lies in `so(V)` for `Y ∈ so(W)`. -/
theorem extLie_mem_soV {Y : L.EndW} (hY : Y ∈ L.soW) : L.extLie Y ∈ L.soV :=
  L.extLie_mem_skewAdjoint hY

/-- `Y ⊕ 0` is semisimple when `Y` is. -/
theorem isSS_extLie {Y : L.EndW} (hss : IsSS F Y) : IsSS F (L.extLie Y) := by
  have hYss : (L.asW Y).IsSemisimple := isSS_iff_isSemisimple.mp hss
  refine isSS_iff_isSemisimple.mpr ?_
  have hsq : Squarefree (minpoly F (L.asW Y)) := hYss.minpoly_squarefree
  have hpow : ∀ n : ℕ, 1 ≤ n → ∀ w z,
      ((L.extLie (L.asW Y)) ^ n) (w, z) = (((L.asW Y) ^ n) w, 0) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      intro w z
      rcases k with _ | k
      · simp [L.extLie_apply]
      · rw [pow_succ', mul_apply_eq_comp, ih (by omega), L.extLie_apply]
        simp only [pow_succ', mul_apply_eq_comp]
  have haeval : ∀ p : Polynomial F, p.coeff 0 = 0 → ∀ w z,
      Polynomial.aeval (L.extLie (L.asW Y)) p (w, z) =
        (Polynomial.aeval (L.asW Y) p w, 0) := by
    intro p hp0 w z
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply,
      LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', hp0, zero_smul, zero_smul, add_zero,
      add_zero]
    rw [Prod.ext_iff]
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
    constructor
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hpow (k + 1) (Nat.succ_pos k)]
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [hpow (k + 1) (Nat.succ_pos k), smul_zero]
  by_cases hX0 : (minpoly F (L.asW Y)).coeff 0 = 0
  · refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq (LinearMap.ext fun ⟨w, z⟩ => ?_)
    change Polynomial.aeval (L.extLie (L.asW Y)) (minpoly F (L.asW Y)) (w, z) = 0
    rw [haeval _ hX0, minpoly.aeval, LinearMap.zero_apply]
    rfl
  · have hndvd : ¬ (Polynomial.X : Polynomial F) ∣ minpoly F (L.asW Y) := by
      rintro ⟨q, hq⟩
      exact hX0 (by rw [hq, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul])
    have hsqX : Squarefree (Polynomial.X * minpoly F (L.asW Y)) := by
      intro r hr
      by_cases hXr : (Polynomial.X : Polynomial F) ∣ r
      · obtain ⟨s, rfl⟩ := hXr
        have h1 : Polynomial.X * (Polynomial.X * (s * s)) ∣
            Polynomial.X * minpoly F (L.asW Y) := by
          convert hr using 1; ring
        have h2 : Polynomial.X * (s * s) ∣ minpoly F (L.asW Y) :=
          (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp h1
        exact absurd (dvd_trans (dvd_mul_right _ _) h2) hndvd
      · have hcop : IsCoprime (Polynomial.X : Polynomial F) r :=
          Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hXr
        exact hsq r ((hcop.mul_right hcop).symm.dvd_of_dvd_mul_left hr)
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsqX
      (LinearMap.ext fun ⟨w, z⟩ => ?_)
    change Polynomial.aeval (L.extLie (L.asW Y))
      (Polynomial.X * minpoly F (L.asW Y)) (w, z) = 0
    rw [haeval _ (by simp [Polynomial.mul_coeff_zero]), map_mul, minpoly.aeval, mul_zero,
      LinearMap.zero_apply]
    rfl

/-- `dim V''(Y) = dim ker Y + 2r + 1`. -/
theorem finrank_V2sub (Y : L.EndW) :
    finrank F ↥(L.V2sub Y) = finrank F ↥(LinearMap.ker (L.asW Y)) + (2 * L.r + 1) := by
  unfold V2sub
  rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_top]
  simp [LuoDatum.Zs]

/-- `dim V = dim W + 2r + 1`. -/
theorem finrank_V_eq : finrank F L.V = finrank F L.W + (2 * L.r + 1) := by
  change finrank F (L.W × L.Zs) = _
  rw [Module.finrank_prod]
  simp [LuoDatum.Zs]

/-- For `Y ∈ so(W)` semisimple, `dim V''(Y)` and `dim V` have the same parity (`dim range Y` is
even). -/
theorem even_finrank_V2sub_iff {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y) :
    Even (finrank F ↥(L.V2sub Y)) ↔ Even (finrank F L.V) := by
  have hYsk := (L.mem_soW_iff_skew Y).mp hY
  have hYss := isSS_iff_isSemisimple.mp hss
  obtain ⟨k, hk⟩ := even_finrank_range_of_skew_isSemisimple L.nondeg hYsk hYss
  have hW : finrank F ↥(LinearMap.ker (L.asW Y)) + finrank F ↥(LinearMap.range (L.asW Y)) =
      finrank F L.W := Submodule.finrank_add_eq_of_isCompl (isCompl_ker_range_of_isSemisimple hYss)
  rw [L.finrank_V2sub Y, L.finrank_V_eq, ← hW, hk]
  constructor <;> rintro ⟨j, hj⟩
  · exact ⟨j + k, by omega⟩
  · exact ⟨j - k, by omega⟩

/-- For `Y ∈ so(W)` semisimple, `dim ker Y` is even exactly when `dim V` is odd. -/
theorem even_finrank_ker_iff {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y) :
    Even (finrank F ↥(LinearMap.ker (L.asW Y))) ↔ ¬ Even (finrank F L.V) := by
  have h1 := L.even_finrank_V2sub_iff hY hss
  have h2 := L.finrank_V2sub Y
  rw [← h1, h2]
  constructor
  · rintro ⟨j, hj⟩ ⟨i, hi⟩; omega
  · intro hne
    rcases Nat.even_or_odd (finrank F ↥(LinearMap.ker (L.asW Y))) with he | ⟨k, hk⟩
    · exact he
    · exact absurd ⟨k + L.r + 1, by omega⟩ hne

/-- **Orbit recipe match on components**: for semisimple `Y ∈ so(W)`, Luo's `OrbitSpec (ker Y)`
on `N = (N_W, N_V)` is equivalent to Waldspurger's `SpecH Y N_W ∧ SpecG Y N_V`. -/
theorem orbitSpec_iff_specH_and_specG {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y) (N : L.Amb) :
    L.OrbitSpec (LinearMap.ker (L.asW Y)) N ↔
      L.SpecH Y (L.ofW (L.fstA N)) ∧ L.SpecG Y (L.ofV (L.sndA N)) := by
  have hV := L.even_finrank_V2sub_iff hY hss
  have hW := L.even_finrank_ker_iff hY hss
  unfold OrbitSpec SpecH SpecG
  change (if Even (finrank F ↥(L.V2sub Y)) ∧ 4 ≤ finrank F ↥(L.V2sub Y) then
        IsInOrbitNu L.QV (L.V2sub Y) L.nu0 (L.sndA N)
      else if Even (finrank F ↥(LinearMap.ker (L.asW Y))) ∧
          4 ≤ finrank F ↥(LinearMap.ker (L.asW Y)) then
        IsInOrbitNu L.QW (LinearMap.ker (L.asW Y)) (-L.nu0) (L.fstA N)
      else True) ↔
    (if ¬ Even (finrank F L.V) ∧ 4 ≤ finrank F ↥(LinearMap.ker (L.asW Y)) then
      IsInOrbitNu L.QW (LinearMap.ker (L.asW Y)) (-L.nu0) (L.fstA N) else True) ∧
    (if Even (finrank F L.V) ∧ 4 ≤ finrank F ↥(L.V2sub Y) then
      IsInOrbitNu L.QV (L.V2sub Y) L.nu0 (L.sndA N) else True)
  by_cases he : Even (finrank F L.V)
  · have hV' : Even (finrank F ↥(L.V2sub Y)) := hV.mpr he
    have hW' : ¬ Even (finrank F ↥(LinearMap.ker (L.asW Y))) := fun h => (hW.mp h) he
    by_cases h4V : 4 ≤ finrank F ↥(L.V2sub Y) <;>
      simp only [he, hV', hW', h4V, not_true_eq_false, false_and, true_and, and_false,
        ↓reduceIte, and_true]
  · have hV' : ¬ Even (finrank F ↥(L.V2sub Y)) := fun h => he (hV.mp h)
    have hW' : Even (finrank F ↥(LinearMap.ker (L.asW Y))) := hW.mpr he
    by_cases h4W : 4 ≤ finrank F ↥(LinearMap.ker (L.asW Y)) <;>
      simp only [he, hV', hW', h4W, not_false_eq_true, false_and, and_false,
        ↓reduceIte, and_true]

end Parity

/-! ## Uniqueness of regular nilpotent orbits selected by `SpecH`, `SpecG`, `OrbitSpec` -/

section OrbitUnique

/-- A skew endomorphism of `V = W ⊕ Zs` killing `Zs` takes values in `W`. -/
private theorem snd_apply_eq_zero_of_skew_V {M : Module.End F L.V}
    (hMs : ∀ u w, bform L.QV (M u) w = -bform L.QV u (M w))
    (hMz : ∀ z : L.Zs, M (0, z) = 0) (v : L.V) : (M v).2 = 0 := by
  refine (isNondeg_iff L.QZ).mp L.isNondeg_QZ _ fun z => ?_
  have := hMs (0, z) v
  rw [hMz z, map_zero, LinearMap.zero_apply, bform_prod] at this
  simp only [map_zero, LinearMap.zero_apply, zero_add] at this
  rw [bform_comm]; linear_combination this

/-- A skew endomorphism of `V` killing `Zs` has the form `(w, z) ↦ (M_W w, 0)`. -/
private theorem apply_eq_of_skew_V {M : Module.End F L.V}
    (hMs : ∀ u w, bform L.QV (M u) w = -bform L.QV u (M w))
    (hMz : ∀ z : L.Zs, M (0, z) = 0) (v : L.V) : M v = ((M (v.1, 0)).1, 0) := by
  have e : v = (v.1, 0) + (0, v.2) := by simp
  conv_lhs => rw [e, map_add, hMz, add_zero]
  exact Prod.ext rfl (L.snd_apply_eq_zero_of_skew_V hMs hMz _)

/-- The `W`-part of an endomorphism of `V = W ⊕ Zs`. -/
private abbrev wPartV (M : Module.End F L.V) : Module.End F L.W :=
  LinearMap.fst F L.W L.Zs ∘ₗ M ∘ₗ LinearMap.inl F L.W L.Zs

/-- A nilpotent `N ∈ so(W)_Y` kills `(ker Y)^⊥`, when `Y ∈ so(W)` is semisimple and `T_Y` is
commutative. -/
theorem kill_orthogonal_ker_of_isNilpotent_soW {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (hcomm : ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b) {N : L.EndW}
    (hN : N ∈ lieCentralizer L.soW Y) (hNn : IsNilpotent N) :
    ∀ b ∈ (bform L.QW).orthogonal (LinearMap.ker (L.asW Y)), L.asW N b = 0 := by
  obtain ⟨hNso, hNY⟩ := mem_lieCentralizer.mp hN
  have hYsk := (L.mem_soW_iff_skew Y).mp hY
  have hNsk := (L.mem_soW_iff_skew N).mp hNso
  have hc := (orthogonal_ker_eq_range_of_skew_isSemisimple L.nondeg hYsk
    (isSS_iff_isSemisimple.mp hss)).2
  have hmaps := mapsTo_ker_of_skew hYsk hNY.symm
  exact apply_eq_zero_of_mem_orthogonal_of_killPart hc hmaps.1 hmaps.2.1 hNsk hNY.symm hmaps.2.2
    hNn fun M hMs hME hMn hMA =>
      L.eq_zero_of_isNilpotent_of_commute_torusH hY hss hcomm
        ((L.mem_soW_iff_skew (L.ofW M)).mpr hMs) hMn hME hMA

/-- A nilpotent `N ∈ so(V)_{Y ⊕ 0}` kills `(V''(Y))^⊥`, when `Y ∈ so(W)` is semisimple and `T_Y`
is commutative. -/
theorem kill_orthogonal_V2sub_of_isNilpotent_soV {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (hcomm : ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b) {N : L.EndV}
    (hN : N ∈ lieCentralizer L.soV (L.extLie Y)) (hNn : IsNilpotent N) :
    ∀ b ∈ (bform L.QV).orthogonal (L.V2sub Y), L.asV N b = 0 := by
  obtain ⟨hNso, hNY⟩ := mem_lieCentralizer.mp hN
  have hYsk := (L.mem_soV_iff_skew (L.extLie Y)).mp (L.extLie_mem_soV hY)
  have hNsk := (L.mem_soV_iff_skew N).mp hNso
  have hc := (orthogonal_ker_eq_range_of_skew_isSemisimple L.isNondeg_QV hYsk
    (isSS_iff_isSemisimple.mp (L.isSS_extLie hss))).2
  rw [L.ker_extLie Y] at hc
  have hmaps := mapsTo_ker_of_skew hYsk hNY.symm
  rw [L.ker_extLie Y] at hmaps
  refine apply_eq_zero_of_mem_orthogonal_of_killPart hc hmaps.1 hmaps.2.1 hNsk hNY.symm hmaps.2.2
    hNn fun M hMs hME hMn hMA => ?_
  have hMz : ∀ z : L.Zs, M (0, z) = 0 := fun z => hMA (0, z) ⟨zero_mem _, trivial⟩
  have hMw_sk : ∀ a b : L.W, bform L.QW (L.wPartV M a) b = -bform L.QW a (L.wPartV M b) := by
    intro a b
    have h1 := hMs (a, 0) (b, 0)
    rw [L.apply_eq_of_skew_V hMs hMz (a, 0), L.apply_eq_of_skew_V hMs hMz (b, 0), bform_prod,
      bform_prod] at h1
    simpa [wPartV] using h1
  have hMw_comm : Commute (L.wPartV M) (L.asW Y) := by
    refine LinearMap.ext fun w => ?_
    have hYeq : ∀ v : L.V, L.asV (L.extLie Y) v = (L.asW Y v.1, 0) := L.extLie_apply (L.asW Y)
    have := congrArg (fun T : Module.End F L.V => (T (w, 0)).1) hME
    simpa [mul_apply_eq_comp, wPartV, hYeq] using this
  have hMw_pow : ∀ k : ℕ, ∀ w : L.W, (M ^ k) (w, 0) = (((L.wPartV M) ^ k) w, 0) := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [pow_succ', mul_apply_eq_comp, ih, L.apply_eq_of_skew_V hMs hMz, pow_succ',
        mul_apply_eq_comp]
      rfl
  have hMw_nil : IsNilpotent (L.wPartV M) := by
    obtain ⟨k, hk⟩ := hMn
    refine ⟨k, LinearMap.ext fun w => ?_⟩
    have := hMw_pow k w
    rw [hk, LinearMap.zero_apply] at this
    exact (congrArg Prod.fst this).symm
  have hMw_ker : ∀ w ∈ LinearMap.ker (L.asW Y), L.wPartV M w = 0 := fun w hw => by
    change (M (w, 0)).1 = 0
    rw [hMA (w, 0) ⟨hw, trivial⟩, Prod.fst_zero]
  have hMw0 : L.wPartV M = 0 := L.eq_zero_of_isNilpotent_of_commute_torusH hY hss hcomm
    ((L.mem_soW_iff_skew (L.ofW (L.wPartV M))).mpr hMw_sk)
    hMw_nil hMw_comm hMw_ker
  refine LinearMap.ext fun v => ?_
  rw [L.apply_eq_of_skew_V hMs hMz v]
  have := LinearMap.congr_fun hMw0 v.1
  simp only [wPartV, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.fst_apply,
    LinearMap.zero_apply] at this
  rw [this]; rfl

/-- `finrank (lieCentralizer (lieCentralizer L.soW Y) N) =
finrank (soCent L.QW Y ⊓ soCent L.QW N)`. -/
private theorem finrank_lieCentralizer_soW_eq (Y N : L.EndW) :
    finrank F ↥(lieCentralizer (lieCentralizer L.soW Y) N) =
      finrank F ↥(soCent L.QW (L.asW Y) ⊓ soCent L.QW (L.asW N)) := by
  have hmap : (lieCentralizer (lieCentralizer L.soW Y) N).toSubmodule.map
      L.endWAlgEquiv.toLinearEquiv.toLinearMap =
      soCent L.QW (L.asW Y) ⊓ soCent L.QW (L.asW N) := by
    ext M
    simp only [Submodule.mem_map, LieSubalgebra.mem_toSubmodule, mem_lieCentralizer,
      Submodule.mem_inf, mem_soCent, L.mem_soW_iff_skew]
    constructor
    · rintro ⟨M', ⟨⟨hMs, hYM⟩, hNM⟩, rfl⟩
      exact ⟨⟨hMs, hYM.symm⟩, ⟨hMs, hNM.symm⟩⟩
    · rintro ⟨⟨hMs, hMY⟩, ⟨-, hMN⟩⟩
      exact ⟨L.ofW M, ⟨⟨hMs, hMY.symm⟩, hMN.symm⟩, rfl⟩
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq L.endWAlgEquiv.toLinearEquiv
    (lieCentralizer (lieCentralizer L.soW Y) N).toSubmodule).symm

/-- `finrank (lieCentralizer (lieCentralizer L.soV X) N) =
finrank (soCent L.QV X ⊓ soCent L.QV N)`. -/
private theorem finrank_lieCentralizer_soV_eq (X N : L.EndV) :
    finrank F ↥(lieCentralizer (lieCentralizer L.soV X) N) =
      finrank F ↥(soCent L.QV (L.asV X) ⊓ soCent L.QV (L.asV N)) := by
  have hmap : (lieCentralizer (lieCentralizer L.soV X) N).toSubmodule.map
      L.endVAlgEquiv.toLinearEquiv.toLinearMap =
      soCent L.QV (L.asV X) ⊓ soCent L.QV (L.asV N) := by
    ext M
    simp only [Submodule.mem_map, LieSubalgebra.mem_toSubmodule, mem_lieCentralizer,
      Submodule.mem_inf, mem_soCent, L.mem_soV_iff_skew]
    constructor
    · rintro ⟨M', ⟨⟨hMs, hXM⟩, hNM⟩, rfl⟩
      exact ⟨⟨hMs, hXM.symm⟩, ⟨hMs, hNM.symm⟩⟩
    · rintro ⟨⟨hMs, hMX⟩, ⟨-, hMN⟩⟩
      exact ⟨L.ofV M, ⟨⟨hMs, hMX.symm⟩, hMN.symm⟩, rfl⟩
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq L.endVAlgEquiv.toLinearEquiv
    (lieCentralizer (lieCentralizer L.soV X) N).toSubmodule).symm

/-- **At most one regular nilpotent orbit of `so(W)_Y` satisfies `SpecH Y`**, for semisimple
`Y ∈ so(W)` with commutative `T_Y = torusH Y` (Waldspurger 2010 §7.3, §7.9). -/
theorem orbitH_unique {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (hcomm : ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b)
    (O O' : NilOrbit (lieGrpCentralizer L.SOW Y) (lieCentralizer L.soW Y))
    (hO : O ∈ NilReg _ _) (hO' : O' ∈ NilReg _ _)
    (hOs : ∃ N ∈ nilOrbitSet O, L.SpecH Y (N : L.EndW))
    (hO's : ∃ N' ∈ nilOrbitSet O', L.SpecH Y (N' : L.EndW)) : O = O' := by
  obtain ⟨N, ⟨hNn, rfl⟩, hNs⟩ := hOs
  obtain ⟨N', ⟨hN'n, rfl⟩, hN's⟩ := hO's
  have hregN : IsRegularNil (lieCentralizer L.soW Y) (N : L.EndW) :=
    (mk_mem_nilReg_iff (L.conj_mem_soW_centralizer Y) ⟨N.val, N.property, hNn⟩).mp hO
  have hregN' : IsRegularNil (lieCentralizer L.soW Y) (N' : L.EndW) :=
    (mk_mem_nilReg_iff (L.conj_mem_soW_centralizer Y) ⟨N'.val, N'.property, hN'n⟩).mp hO'
  have hYsk := (L.mem_soW_iff_skew Y).mp hY
  have hYss := isSS_iff_isSemisimple.mp hss
  have hc := (orthogonal_ker_eq_range_of_skew_isSemisimple L.nondeg hYsk hYss).2
  obtain ⟨hNso, hNY⟩ := mem_lieCentralizer.mp N.property
  obtain ⟨hN'so, hN'Y⟩ := mem_lieCentralizer.mp N'.property
  have hNsk := (L.mem_soW_iff_skew N.val).mp hNso
  have hN'sk := (L.mem_soW_iff_skew N'.val).mp hN'so
  have hNA : ∀ a ∈ LinearMap.ker (L.asW Y), L.asW N.val a ∈ LinearMap.ker (L.asW Y) :=
    (mapsTo_ker_of_skew hYsk hNY.symm).2.2
  have hN'A : ∀ a ∈ LinearMap.ker (L.asW Y), L.asW N'.val a ∈ LinearMap.ker (L.asW Y) :=
    (mapsTo_ker_of_skew hYsk hN'Y.symm).2.2
  have hNB := L.kill_orthogonal_ker_of_isNilpotent_soW hY hss hcomm N.property hNn
  have hN'B := L.kill_orthogonal_ker_of_isNilpotent_soW hY hss hcomm N'.property hN'n
  have hdimN : finrank F ↥(soCent (L.QW.comp (LinearMap.ker (L.asW Y)).subtype)
      ((L.asW N.val).restrict hNA)) = finrank F ↥(LinearMap.ker (L.asW Y)) / 2 := by
    refine finrank_soCent_ker_eq_of_forall_le_so L.nondeg hYsk hYss hNsk hNY hNB
      (fun M hMs hMY => ?_) hNA
    have hMmem : L.ofW M ∈ lieCentralizer L.soW Y :=
      mem_lieCentralizer.mpr ⟨(L.mem_soW_iff_skew (L.ofW M)).mpr hMs, hMY⟩
    change finrank F ↥(soCent L.QW (L.asW Y) ⊓ soCent L.QW (L.asW N.val)) ≤
      finrank F ↥(soCent L.QW (L.asW Y) ⊓ soCent L.QW (L.asW (L.ofW M)))
    rw [← L.finrank_lieCentralizer_soW_eq Y N.val, ← L.finrank_lieCentralizer_soW_eq Y (L.ofW M),
      hregN.2.2, lieRank]
    exact ciInf_le (OrderBot.bddBelow _) (⟨L.ofW M, hMmem⟩ : ↥(lieCentralizer L.soW Y))
  have hdimN' : finrank F ↥(soCent (L.QW.comp (LinearMap.ker (L.asW Y)).subtype)
      ((L.asW N'.val).restrict hN'A)) = finrank F ↥(LinearMap.ker (L.asW Y)) / 2 := by
    refine finrank_soCent_ker_eq_of_forall_le_so L.nondeg hYsk hYss hN'sk hN'Y hN'B
      (fun M hMs hMY => ?_) hN'A
    have hMmem : L.ofW M ∈ lieCentralizer L.soW Y :=
      mem_lieCentralizer.mpr ⟨(L.mem_soW_iff_skew (L.ofW M)).mpr hMs, hMY⟩
    change finrank F ↥(soCent L.QW (L.asW Y) ⊓ soCent L.QW (L.asW N'.val)) ≤
      finrank F ↥(soCent L.QW (L.asW Y) ⊓ soCent L.QW (L.asW (L.ofW M)))
    rw [← L.finrank_lieCentralizer_soW_eq Y N'.val, ← L.finrank_lieCentralizer_soW_eq Y (L.ofW M),
      hregN'.2.2, lieRank]
    exact ciInf_le (OrderBot.bddBelow _) (⟨L.ofW M, hMmem⟩ : ↥(lieCentralizer L.soW Y))
  have hkerEven := L.even_finrank_ker_iff hY hss
  obtain ⟨g, hgdet, hgB, hgU⟩ := exists_isometry_conj_of_finrank_soCent_eq L.nondeg hc
    (neg_ne_zero.mpr L.aniso) hNsk hN'sk hNn hN'n hNA hN'A hdimN hdimN' fun he h4 => by
      have hodd : ¬ Even (finrank F L.V) := hkerEven.mp he
      unfold SpecH at hNs hN's
      split_ifs at hNs hN's with hcond
      · exact ⟨hNs, hN's⟩
      · exact absurd ⟨hodd, h4⟩ hcond
  have hYB : ∀ b ∈ (bform L.QW).orthogonal (LinearMap.ker (L.asW Y)),
      L.asW Y b ∈ (bform L.QW).orthogonal (LinearMap.ker (L.asW Y)) :=
    (mapsTo_ker_of_skew hYsk rfl).2.1
  have hgY : ∀ w, g (L.asW Y w) = L.asW Y (g w) :=
    isometry_conj_of_fix_orthogonal hc g hgB
      (fun u hu => by
        rw [LinearMap.mem_ker.mp hu, map_zero,
          LinearMap.mem_ker.mp (isometry_mem_of_fix_orthogonal L.nondeg hc g hgB hu)])
      (fun b hb => ⟨hYB b hb, rfl⟩)
  have hgN : ∀ w, g (L.asW N.val w) = L.asW N'.val (g w) :=
    isometry_conj_of_fix_orthogonal hc g hgB hgU fun b hb => by
      rw [hNB b hb, hN'B b hb]; exact ⟨zero_mem _, rfl⟩
  let gu : L.EndWˣ := Units.mk (g.toLinearEquiv : Module.End F L.W)
    (g.symm.toLinearEquiv : Module.End F L.W)
    (LinearMap.ext fun v => g.apply_symm_apply v)
    (LinearMap.ext fun v => g.symm_apply_apply v)
  have hgu : gu ∈ lieGrpCentralizer L.SOW Y := by
    refine ⟨⟨fun x => g.map_app x, hgdet⟩, LinearMap.ext fun w => ?_⟩
    exact hgY w
  refine Quotient.sound ⟨gu, hgu, LinearMap.ext fun w => ?_⟩
  change g (L.asW N.val (g.symm w)) = L.asW N'.val w
  rw [hgN, g.apply_symm_apply]

/-- **At most one regular nilpotent orbit of `so(V)_{Y ⊕ 0}` satisfies `SpecG Y`**, for semisimple
`Y ∈ so(W)` with commutative `T_Y = torusH Y` (Waldspurger 2010 §7.3, §7.9). -/
theorem orbitG_unique {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (hcomm : ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b)
    (O O' : NilOrbit (lieGrpCentralizer L.SOV (L.extLie Y : L.EndV))
      (lieCentralizer L.soV (L.extLie Y)))
    (hO : O ∈ NilReg _ _) (hO' : O' ∈ NilReg _ _)
    (hOs : ∃ N ∈ nilOrbitSet O, L.SpecG Y (N : L.EndV))
    (hO's : ∃ N' ∈ nilOrbitSet O', L.SpecG Y (N' : L.EndV)) : O = O' := by
  set YV : L.EndV := L.extLie Y
  obtain ⟨N, ⟨hNn, rfl⟩, hNs⟩ := hOs
  obtain ⟨N', ⟨hN'n, rfl⟩, hN's⟩ := hO's
  have hYV : YV ∈ L.soV := L.extLie_mem_soV hY
  have hYVss : IsSS F YV := L.isSS_extLie hss
  have hregN : IsRegularNil (lieCentralizer L.soV YV) (N : L.EndV) :=
    (mk_mem_nilReg_iff (L.conj_mem_soV_centralizer YV) ⟨N.val, N.property, hNn⟩).mp hO
  have hregN' : IsRegularNil (lieCentralizer L.soV YV) (N' : L.EndV) :=
    (mk_mem_nilReg_iff (L.conj_mem_soV_centralizer YV) ⟨N'.val, N'.property, hN'n⟩).mp hO'
  have hYsk := (L.mem_soV_iff_skew YV).mp hYV
  have hYss := isSS_iff_isSemisimple.mp hYVss
  have hc := (orthogonal_ker_eq_range_of_skew_isSemisimple L.isNondeg_QV hYsk hYss).2
  have hkerV : LinearMap.ker (L.asV YV) = L.V2sub Y := L.ker_extLie Y
  obtain ⟨hNso, hNY⟩ := mem_lieCentralizer.mp N.property
  obtain ⟨hN'so, hN'Y⟩ := mem_lieCentralizer.mp N'.property
  have hNsk := (L.mem_soV_iff_skew N.val).mp hNso
  have hN'sk := (L.mem_soV_iff_skew N'.val).mp hN'so
  have hNA : ∀ a ∈ LinearMap.ker (L.asV YV), L.asV N.val a ∈ LinearMap.ker (L.asV YV) :=
    (mapsTo_ker_of_skew hYsk hNY.symm).2.2
  have hN'A : ∀ a ∈ LinearMap.ker (L.asV YV), L.asV N'.val a ∈ LinearMap.ker (L.asV YV) :=
    (mapsTo_ker_of_skew hYsk hN'Y.symm).2.2
  have hNB : ∀ b ∈ (bform L.QV).orthogonal (LinearMap.ker (L.asV YV)), L.asV N.val b = 0 := by
    rw [hkerV]; exact L.kill_orthogonal_V2sub_of_isNilpotent_soV hY hss hcomm N.property hNn
  have hN'B : ∀ b ∈ (bform L.QV).orthogonal (LinearMap.ker (L.asV YV)), L.asV N'.val b = 0 := by
    rw [hkerV]; exact L.kill_orthogonal_V2sub_of_isNilpotent_soV hY hss hcomm N'.property hN'n
  have hdimN : finrank F ↥(soCent (L.QV.comp (LinearMap.ker (L.asV YV)).subtype)
      ((L.asV N.val).restrict hNA)) = finrank F ↥(LinearMap.ker (L.asV YV)) / 2 := by
    refine finrank_soCent_ker_eq_of_forall_le_so L.isNondeg_QV hYsk hYss hNsk hNY hNB
      (fun M hMs hMY => ?_) hNA
    have hMmem : L.ofV M ∈ lieCentralizer L.soV YV :=
      mem_lieCentralizer.mpr ⟨(L.mem_soV_iff_skew (L.ofV M)).mpr hMs, hMY⟩
    change finrank F ↥(soCent L.QV (L.asV YV) ⊓ soCent L.QV (L.asV N.val)) ≤
      finrank F ↥(soCent L.QV (L.asV YV) ⊓ soCent L.QV (L.asV (L.ofV M)))
    rw [← L.finrank_lieCentralizer_soV_eq YV N.val, ← L.finrank_lieCentralizer_soV_eq YV (L.ofV M),
      hregN.2.2, lieRank]
    exact ciInf_le (OrderBot.bddBelow _) (⟨L.ofV M, hMmem⟩ : ↥(lieCentralizer L.soV YV))
  have hdimN' : finrank F ↥(soCent (L.QV.comp (LinearMap.ker (L.asV YV)).subtype)
      ((L.asV N'.val).restrict hN'A)) = finrank F ↥(LinearMap.ker (L.asV YV)) / 2 := by
    refine finrank_soCent_ker_eq_of_forall_le_so L.isNondeg_QV hYsk hYss hN'sk hN'Y hN'B
      (fun M hMs hMY => ?_) hN'A
    have hMmem : L.ofV M ∈ lieCentralizer L.soV YV :=
      mem_lieCentralizer.mpr ⟨(L.mem_soV_iff_skew (L.ofV M)).mpr hMs, hMY⟩
    change finrank F ↥(soCent L.QV (L.asV YV) ⊓ soCent L.QV (L.asV N'.val)) ≤
      finrank F ↥(soCent L.QV (L.asV YV) ⊓ soCent L.QV (L.asV (L.ofV M)))
    rw [← L.finrank_lieCentralizer_soV_eq YV N'.val, ← L.finrank_lieCentralizer_soV_eq YV (L.ofV M),
      hregN'.2.2, lieRank]
    exact ciInf_le (OrderBot.bddBelow _) (⟨L.ofV M, hMmem⟩ : ↥(lieCentralizer L.soV YV))
  have hVEven := L.even_finrank_V2sub_iff hY hss
  obtain ⟨g, hgdet, hgB, hgU⟩ := exists_isometry_conj_of_finrank_soCent_eq L.isNondeg_QV hc
    L.aniso hNsk hN'sk hNn hN'n hNA hN'A hdimN hdimN' fun he h4 => by
      rw [hkerV] at he h4 ⊢
      have heV : Even (finrank F L.V) := hVEven.mp he
      unfold SpecG at hNs hN's
      simp only [heV, h4, and_self, ↓reduceIte] at hNs hN's
      exact ⟨hNs, hN's⟩
  have hYB : ∀ b ∈ (bform L.QV).orthogonal (LinearMap.ker (L.asV YV)),
      L.asV YV b ∈ (bform L.QV).orthogonal (LinearMap.ker (L.asV YV)) :=
    (mapsTo_ker_of_skew hYsk rfl).2.1
  have hgY : ∀ v, g (L.asV YV v) = L.asV YV (g v) :=
    isometry_conj_of_fix_orthogonal hc g hgB
      (fun u hu => by
        rw [LinearMap.mem_ker.mp hu, map_zero,
          LinearMap.mem_ker.mp (isometry_mem_of_fix_orthogonal L.isNondeg_QV hc g hgB hu)])
      (fun b hb => ⟨hYB b hb, rfl⟩)
  have hgN : ∀ v, g (L.asV N.val v) = L.asV N'.val (g v) :=
    isometry_conj_of_fix_orthogonal hc g hgB hgU fun b hb => by
      rw [hNB b hb, hN'B b hb]; exact ⟨zero_mem _, rfl⟩
  let gu : L.EndVˣ := Units.mk (g.toLinearEquiv : Module.End F L.V)
    (g.symm.toLinearEquiv : Module.End F L.V)
    (LinearMap.ext fun v => g.apply_symm_apply v)
    (LinearMap.ext fun v => g.symm_apply_apply v)
  have hgu : gu ∈ lieGrpCentralizer L.SOV YV := by
    refine ⟨⟨fun x => g.map_app x, hgdet⟩, LinearMap.ext fun v => ?_⟩
    exact hgY v
  refine Quotient.sound ⟨gu, hgu, LinearMap.ext fun v => ?_⟩
  change g (L.asV N.val (g.symm v)) = L.asV N'.val v
  rw [hgN, g.apply_symm_apply]

private theorem nilOrbitCongr_mk {A : Type*} [Ring A] [Algebra F A]
    {G G' : Subgroup Aˣ} {𝔤 𝔤' : LieSubalgebra F A} (hG : G = G') (h𝔤 : 𝔤 = 𝔤')
    (x : {X : A // X ∈ 𝔤 ∧ IsNilpotent X}) :
    nilOrbitCongr hG h𝔤 (Quotient.mk _ x : NilOrbit G 𝔤) =
      (Quotient.mk _ ⟨x.val, h𝔤 ▸ x.property.1, x.property.2⟩ : NilOrbit G' 𝔤') := by
  subst hG h𝔤; rfl

private theorem nilOrbitW_mk (X : L.Amb) (x : {Y : L.Amb // Y ∈ L.centW X ∧ IsNilpotent Y}) :
    L.nilOrbitW X (Quotient.mk _ x : NilOrbit _ _) =
      (Quotient.mk _ ⟨L.ofW (L.fstA x.val), mem_lieCentralizer.mpr
        ⟨(mem_lieCentralizer.mp x.property.1.1).1.1,
          congrArg L.fstA (mem_lieCentralizer.mp x.property.1.1).2⟩,
        x.property.2.map L.fstA⟩ : NilOrbit _ _) := by
  change nilOrbitCongr _ _ (((L.centralizerIsoW X).nilOrbitEquiv _)
      (nilOrbitCongr _ _ (Quotient.mk _ x))) = _
  rw [nilOrbitCongr_mk]
  change nilOrbitCongr _ _ ((L.centralizerIsoW X).nilOrbitMap (Quotient.mk _ _)) = _
  rw [CentralizerIso.nilOrbitMap_mk, nilOrbitCongr_mk]
  rfl

private theorem nilOrbitV_mk (X : L.Amb) (x : {Y : L.Amb // Y ∈ L.centV X ∧ IsNilpotent Y}) :
    L.nilOrbitV X (Quotient.mk _ x : NilOrbit _ _) =
      (Quotient.mk _ ⟨L.ofV (L.sndA x.val), mem_lieCentralizer.mpr
        ⟨(mem_lieCentralizer.mp x.property.1.1).1.2,
          congrArg L.sndA (mem_lieCentralizer.mp x.property.1.1).2⟩,
        x.property.2.map L.sndA⟩ : NilOrbit _ _) := by
  change nilOrbitCongr _ _ (((L.centralizerIsoV X).nilOrbitEquiv _)
      (nilOrbitCongr _ _ (Quotient.mk _ x))) = _
  rw [nilOrbitCongr_mk]
  change nilOrbitCongr _ _ ((L.centralizerIsoV X).nilOrbitMap (Quotient.mk _ _)) = _
  rw [CentralizerIso.nilOrbitMap_mk, nilOrbitCongr_mk]
  rfl

/-- An element of `nilOrbitSet (L.nilOrbitSum X (O_W, O_V))` corresponds to a pair of elements
of `nilOrbitSet O_W` and `nilOrbitSet O_V`. -/
theorem mem_nilOrbitSet_nilOrbitSum_iff (X : L.Amb)
    (O : NilOrbit (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)) ×
      NilOrbit (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)))
    (N : ↥(lieCentralizer L.lie X)) :
    N ∈ nilOrbitSet (L.nilOrbitSum X O) ↔
      (⟨L.ofW (L.fstA N.val), mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp N.property).1.1,
          congrArg L.fstA (mem_lieCentralizer.mp N.property).2⟩⟩ :
          ↥(lieCentralizer L.soW (L.compW X))) ∈ nilOrbitSet O.1 ∧
      (⟨L.ofV (L.sndA N.val), mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp N.property).1.2,
          congrArg L.sndA (mem_lieCentralizer.mp N.property).2⟩⟩ :
          ↥(lieCentralizer L.soV (L.compV X))) ∈ nilOrbitSet O.2 := by
  obtain ⟨O₁, O₂⟩ := O
  induction O₁ using Quotient.inductionOn with | h N₁ =>
  induction O₂ using Quotient.inductionOn with | h N₂ =>
  -- Compute `L.nilOrbitSum X (⟦N₁⟧, ⟦N₂⟧)` explicitly as `⟦L.pair N₁.val N₂.val⟧`.
  have hpair_mem : L.pair (L.asW N₁.val) (L.asV N₂.val) ∈ lieCentralizer L.lie X := by
    refine mem_lieCentralizer.mpr ⟨⟨(mem_lieCentralizer.mp N₁.property.1).1,
      (mem_lieCentralizer.mp N₂.property.1).1⟩, amb_ext L ?_ ?_⟩
    · rw [map_mul, map_mul, L.fstA_pair]; exact (mem_lieCentralizer.mp N₁.property.1).2
    · rw [map_mul, map_mul, L.sndA_pair]; exact (mem_lieCentralizer.mp N₂.property.1).2
  have hpair_nil : IsNilpotent (L.pair (L.asW N₁.val) (L.asV N₂.val)) := by
    obtain ⟨k₁, hk₁⟩ := N₁.property.2
    obtain ⟨k₂, hk₂⟩ := N₂.property.2
    refine ⟨k₁ + k₂, amb_ext L ?_ ?_⟩
    · rw [map_pow, L.fstA_pair, pow_add]
      change (N₁.val ^ k₁) * (N₁.val ^ k₂) = 0
      rw [hk₁, zero_mul]
    · rw [map_pow, L.sndA_pair, pow_add]
      change (N₂.val ^ k₁) * (N₂.val ^ k₂) = 0
      rw [hk₂, mul_zero]
  have hsum_eq : L.nilOrbitSum X (Quotient.mk _ N₁, Quotient.mk _ N₂) =
      Quotient.mk (nilSetoid (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X))
        ⟨L.pair (L.asW N₁.val) (L.asV N₂.val), hpair_mem, hpair_nil⟩ := by
    have h1mem : L.pair (L.asW N₁.val) 0 ∈ L.centW X := by
      refine ⟨mem_lieCentralizer.mpr ⟨⟨(mem_lieCentralizer.mp N₁.property.1).1, zero_mem _⟩,
        amb_ext L ?_ ?_⟩, L.sndA_pair _ _⟩
      · rw [map_mul, map_mul, L.fstA_pair]; exact (mem_lieCentralizer.mp N₁.property.1).2
      · rw [map_mul, map_mul, L.sndA_pair, mul_zero, zero_mul]
    have h1nil : IsNilpotent (L.pair (L.asW N₁.val) 0) := by
      obtain ⟨k, hk⟩ := N₁.property.2
      refine ⟨k + 1, amb_ext L ?_ ?_⟩
      · rw [map_pow, L.fstA_pair]
        change N₁.val ^ (k + 1) = 0
        rw [pow_succ, hk, zero_mul]
      · rw [map_pow, L.sndA_pair, map_zero, zero_pow (Nat.succ_ne_zero k)]
    have h2mem : L.pair 0 (L.asV N₂.val) ∈ L.centV X := by
      refine ⟨mem_lieCentralizer.mpr ⟨⟨zero_mem _, (mem_lieCentralizer.mp N₂.property.1).1⟩,
        amb_ext L ?_ ?_⟩, L.fstA_pair _ _⟩
      · rw [map_mul, map_mul, L.fstA_pair, mul_zero, zero_mul]
      · rw [map_mul, map_mul, L.sndA_pair]; exact (mem_lieCentralizer.mp N₂.property.1).2
    have h2nil : IsNilpotent (L.pair 0 (L.asV N₂.val)) := by
      obtain ⟨k, hk⟩ := N₂.property.2
      refine ⟨k + 1, amb_ext L ?_ ?_⟩
      · rw [map_pow, L.fstA_pair, map_zero, zero_pow (Nat.succ_ne_zero k)]
      · rw [map_pow, L.sndA_pair]
        change N₂.val ^ (k + 1) = 0
        rw [pow_succ, hk, zero_mul]
    have h1 : (L.nilOrbitW X).symm (Quotient.mk _ N₁ : NilOrbit _ _) =
        (Quotient.mk _ ⟨L.pair (L.asW N₁.val) 0, h1mem, h1nil⟩ : NilOrbit _ _) := by
      apply (L.nilOrbitW X).injective
      refine ((L.nilOrbitW X).apply_symm_apply _).trans ?_
      rw [L.nilOrbitW_mk X ⟨L.pair (L.asW N₁.val) 0, h1mem, h1nil⟩]
      exact congrArg (Quotient.mk _) (Subtype.ext (L.fstA_pair _ _).symm)
    have h2 : (L.nilOrbitV X).symm (Quotient.mk _ N₂ : NilOrbit _ _) =
        (Quotient.mk _ ⟨L.pair 0 (L.asV N₂.val), h2mem, h2nil⟩ : NilOrbit _ _) := by
      apply (L.nilOrbitV X).injective
      refine ((L.nilOrbitV X).apply_symm_apply _).trans ?_
      rw [L.nilOrbitV_mk X ⟨L.pair 0 (L.asV N₂.val), h2mem, h2nil⟩]
      exact congrArg (Quotient.mk _) (Subtype.ext (L.sndA_pair _ _).symm)
    change (L.isIdealSum_lieCentralizer X).nilOrbitEquiv
      ((L.nilOrbitW X).symm (Quotient.mk _ N₁ : NilOrbit _ _),
        (L.nilOrbitV X).symm (Quotient.mk _ N₂ : NilOrbit _ _)) = _
    rw [h1, h2]
    change Quotient.mk (nilSetoid (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X)) _ =
      Quotient.mk (nilSetoid (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X)) _
    refine congrArg (Quotient.mk _) (Subtype.ext ?_)
    refine amb_ext L ?_ ?_
    · change L.fstA (L.pair (L.asW N₁.val) 0 + L.pair 0 (L.asV N₂.val)) = _
      rw [map_add, L.fstA_pair, L.fstA_pair, L.fstA_pair, add_zero]
    · change L.sndA (L.pair (L.asW N₁.val) 0 + L.pair 0 (L.asV N₂.val)) = _
      rw [map_add, L.sndA_pair, L.sndA_pair, L.sndA_pair, zero_add]
  rw [hsum_eq]
  change (∃ hN : IsNilpotent N.val,
      Quotient.mk (nilSetoid (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X))
        ⟨N.val, N.property, hN⟩ =
      Quotient.mk (nilSetoid (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X))
        ⟨L.pair (L.asW N₁.val) (L.asV N₂.val), hpair_mem, hpair_nil⟩) ↔
    (∃ h1 : IsNilpotent (L.ofW (L.fstA N.val)),
      Quotient.mk (nilSetoid (lieGrpCentralizer L.SOW (L.compW X))
        (lieCentralizer L.soW (L.compW X)))
        ⟨L.ofW (L.fstA N.val), mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp N.property).1.1,
          congrArg L.fstA (mem_lieCentralizer.mp N.property).2⟩, h1⟩ = Quotient.mk _ N₁) ∧
    (∃ h2 : IsNilpotent (L.ofV (L.sndA N.val)),
      Quotient.mk (nilSetoid (lieGrpCentralizer L.SOV (L.compV X))
        (lieCentralizer L.soV (L.compV X)))
        ⟨L.ofV (L.sndA N.val), mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp N.property).1.2,
          congrArg L.sndA (mem_lieCentralizer.mp N.property).2⟩, h2⟩ = Quotient.mk _ N₂)
  simp only [Quotient.eq]
  constructor
  · rintro ⟨hN, g, hg, hgeq⟩
    refine ⟨⟨hN.map L.fstA, L.unitFst g, ⟨hg.1.1, by
        have := congrArg L.fstA hg.2; simp only [map_mul] at this; exact this⟩, ?_⟩,
      ⟨hN.map L.sndA, L.unitSnd g, ⟨hg.1.2, by
        have := congrArg L.sndA hg.2; simp only [map_mul] at this; exact this⟩, ?_⟩⟩
    · have := congrArg L.fstA hgeq; rw [map_mul, map_mul, L.fstA_pair] at this; exact this
    · have := congrArg L.sndA hgeq; rw [map_mul, map_mul, L.sndA_pair] at this; exact this
  · rintro ⟨⟨h1, g₁, hg₁, heq₁⟩, ⟨h2, g₂, hg₂, heq₂⟩⟩
    have hNnil : IsNilpotent N.val := by
      obtain ⟨k₁, hk₁⟩ := h1
      obtain ⟨k₂, hk₂⟩ := h2
      refine ⟨k₁ + k₂, amb_ext L ?_ ?_⟩
      · rw [map_pow, pow_add, map_zero]
        change L.ofW (L.fstA N.val) ^ k₁ * L.ofW (L.fstA N.val) ^ k₂ = 0
        rw [hk₁, zero_mul]
      · rw [map_pow, pow_add, map_zero]
        change L.ofV (L.sndA N.val) ^ k₁ * L.ofV (L.sndA N.val) ^ k₂ = 0
        rw [hk₂, mul_zero]
    refine ⟨hNnil, L.unitPair g₁ g₂, ⟨L.unitPair_mem_Gbar hg₁.1 hg₂.1, amb_ext L ?_ ?_⟩,
      amb_ext L ?_ ?_⟩
    · simp only [map_mul]; exact hg₁.2
    · simp only [map_mul]; exact hg₂.2
    · simp only [map_mul, L.fstA_pair]; exact heq₁
    · simp only [map_mul, L.sndA_pair]; exact heq₂

/-- Matching `OrbitSpec` on `L.nilOrbitSum X (O_W, O_V)` with `SpecH` on `O_W` and `SpecG` on
`O_V`. -/
theorem exists_mem_nilOrbitSet_orbitSpec_iff {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (O : NilOrbit (lieGrpCentralizer L.SOW Y) (lieCentralizer L.soW Y) ×
      NilOrbit (lieGrpCentralizer L.SOV (L.extLie Y)) (lieCentralizer L.soV (L.extLie Y))) :
    (∃ N ∈ nilOrbitSet (L.nilOrbitSum (L.pair (L.asW Y) (L.extLie (L.asW Y))) O),
        L.OrbitSpec (LinearMap.ker (L.asW Y)) (N : L.Amb)) ↔
      (∃ N₁ ∈ nilOrbitSet O.1, L.SpecH Y (N₁ : L.EndW)) ∧
      (∃ N₂ ∈ nilOrbitSet O.2, L.SpecG Y (N₂ : L.EndV)) := by
  set X := L.pair (L.asW Y) (L.extLie (L.asW Y))
  constructor
  · rintro ⟨N, hN, hNs⟩
    rw [L.mem_nilOrbitSet_nilOrbitSum_iff X O N] at hN
    rw [L.orbitSpec_iff_specH_and_specG hY hss N.val] at hNs
    exact ⟨⟨_, hN.1, hNs.1⟩, ⟨_, hN.2, hNs.2⟩⟩
  · rintro ⟨⟨N₁, hN₁, hN₁s⟩, ⟨N₂, hN₂, hN₂s⟩⟩
    have hmem : L.pair (L.asW N₁.val) (L.asV N₂.val) ∈ lieCentralizer L.lie X := by
      refine mem_lieCentralizer.mpr ⟨⟨(mem_lieCentralizer.mp N₁.property).1,
        (mem_lieCentralizer.mp N₂.property).1⟩, amb_ext L ?_ ?_⟩
      · rw [map_mul, map_mul, L.fstA_pair, L.fstA_pair]; exact (mem_lieCentralizer.mp N₁.property).2
      · rw [map_mul, map_mul, L.sndA_pair, L.sndA_pair]; exact (mem_lieCentralizer.mp N₂.property).2
    refine ⟨⟨L.pair (L.asW N₁.val) (L.asV N₂.val), hmem⟩, ?_, ?_⟩
    · rw [L.mem_nilOrbitSet_nilOrbitSum_iff X O]
      exact ⟨hN₁, hN₂⟩
    · rw [L.orbitSpec_iff_specH_and_specG hY hss]
      exact ⟨hN₁s, hN₂s⟩

/-- **At most one regular nilpotent orbit of `𝔤_{(Y, Y ⊕ 0)}` satisfies `OrbitSpec (ker Y)`**,
for semisimple `Y ∈ so(W)` with commutative `T_Y = torusH Y`. -/
theorem orbitChoice_unique {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (hcomm : ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b)
    (O O' : NilOrbit (lieGrpCentralizer L.Gbar (L.pair (L.asW Y) (L.extLie (L.asW Y))))
      (lieCentralizer L.lie (L.pair (L.asW Y) (L.extLie (L.asW Y)))))
    (hO : O ∈ NilReg _ _) (hO' : O' ∈ NilReg _ _)
    (hOs : ∃ N ∈ nilOrbitSet O, L.OrbitSpec (LinearMap.ker (L.asW Y)) (N : L.Amb))
    (hO's : ∃ N' ∈ nilOrbitSet O', L.OrbitSpec (LinearMap.ker (L.asW Y)) (N' : L.Amb)) :
    O = O' := by
  obtain ⟨P, rfl⟩ := (L.nilOrbitSum (L.pair (L.asW Y) (L.extLie (L.asW Y)))).surjective O
  obtain ⟨P', rfl⟩ := (L.nilOrbitSum (L.pair (L.asW Y) (L.extLie (L.asW Y)))).surjective O'
  rw [L.nilOrbitSum_mem_nilReg_iff] at hO hO'
  have hOs' := (L.exists_mem_nilOrbitSet_orbitSpec_iff hY hss P).mp hOs
  have hO's' := (L.exists_mem_nilOrbitSet_orbitSpec_iff hY hss P').mp hO's
  congr 1
  exact Prod.ext (L.orbitH_unique hY hss hcomm P.1 P'.1 hO.1 hO'.1 hOs'.1 hO's'.1)
    (L.orbitG_unique hY hss hcomm P.2 P'.2 hO.2 hO'.2 hOs'.2 hO's'.2)

end OrbitUnique


/-! ## Condition (4) and regular nilpotent orbits -/

section Cond4

/-- `W''(Y) = ker Y` is nondegenerate for semisimple `Y ∈ so(W)`. -/
theorem isNondeg_ker_soW {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y) :
    IsNondeg (L.QW.comp (LinearMap.ker (L.asW Y)).subtype) :=
  isNondeg_comp_subtype_of_isCompl (orthogonal_ker_eq_range_of_skew_isSemisimple L.nondeg
    ((L.mem_soW_iff_skew Y).mp hY) (isSS_iff_isSemisimple.mp hss)).2

/-- `V''(Y) = ker (Y ⊕ 0)` is nondegenerate for semisimple `Y ∈ so(W)`. -/
theorem isNondeg_V2sub {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y) :
    IsNondeg (L.QV.comp (L.V2sub Y).subtype) := by
  have h := isNondeg_comp_subtype_of_isCompl
    (orthogonal_ker_eq_range_of_skew_isSemisimple L.isNondeg_QV
      ((L.mem_soV_iff_skew _).mp (L.extLie_mem_soV hY))
      (isSS_iff_isSemisimple.mp (L.isSS_extLie hss))).2
  rwa [L.ker_extLie Y] at h

/-- **A regular nilpotent orbit of `so(W)_Y` forces `ker Y` quasi-split**, for semisimple
`Y ∈ so(W)` with commutative `T_Y`: a regular nilpotent `N` kills `(ker Y)^⊥`
(`kill_orthogonal_ker_of_isNilpotent_soW`) and has minimal centralizer on `ker Y`
(`finrank_soCent_ker_eq_of_forall_le_so`), so `isQuasiSplitQF_of_finrank_soCent_eq` applies. -/
theorem isQuasiSplitQF_ker_of_mem_nilReg_soW {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (hcomm : ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b)
    {O : NilOrbit (lieGrpCentralizer L.SOW Y) (lieCentralizer L.soW Y)} (hO : O ∈ NilReg _ _) :
    IsQuasiSplitQF (L.QW.comp (LinearMap.ker (L.asW Y)).subtype) := by
  obtain ⟨⟨N, hNmem, hNn⟩, rfl⟩ := Quotient.exists_rep O
  have hregN : IsRegularNil (lieCentralizer L.soW Y) N :=
    (mk_mem_nilReg_iff (L.conj_mem_soW_centralizer Y) ⟨N, hNmem, hNn⟩).mp hO
  have hYsk := (L.mem_soW_iff_skew Y).mp hY
  have hYss := isSS_iff_isSemisimple.mp hss
  have hc := (orthogonal_ker_eq_range_of_skew_isSemisimple L.nondeg hYsk hYss).2
  obtain ⟨hNso, hNY⟩ := mem_lieCentralizer.mp hNmem
  have hNsk := (L.mem_soW_iff_skew N).mp hNso
  have hNA : ∀ a ∈ LinearMap.ker (L.asW Y), L.asW N a ∈ LinearMap.ker (L.asW Y) :=
    (mapsTo_ker_of_skew hYsk hNY.symm).2.2
  have hNB := L.kill_orthogonal_ker_of_isNilpotent_soW hY hss hcomm hNmem hNn
  have hdimN : finrank F ↥(soCent (L.QW.comp (LinearMap.ker (L.asW Y)).subtype)
      ((L.asW N).restrict hNA)) = finrank F ↥(LinearMap.ker (L.asW Y)) / 2 := by
    refine finrank_soCent_ker_eq_of_forall_le_so L.nondeg hYsk hYss hNsk hNY hNB
      (fun M hMs hMY => ?_) hNA
    have hMmem : L.ofW M ∈ lieCentralizer L.soW Y :=
      mem_lieCentralizer.mpr ⟨(L.mem_soW_iff_skew (L.ofW M)).mpr hMs, hMY⟩
    change finrank F ↥(soCent L.QW (L.asW Y) ⊓ soCent L.QW (L.asW N)) ≤
      finrank F ↥(soCent L.QW (L.asW Y) ⊓ soCent L.QW (L.asW (L.ofW M)))
    rw [← L.finrank_lieCentralizer_soW_eq Y N, ← L.finrank_lieCentralizer_soW_eq Y (L.ofW M),
      hregN.2.2, lieRank]
    exact ciInf_le (OrderBot.bddBelow _) (⟨L.ofW M, hMmem⟩ : ↥(lieCentralizer L.soW Y))
  have hskew : ∀ u w, bform (L.QW.comp (LinearMap.ker (L.asW Y)).subtype)
      ((L.asW N).restrict hNA u) w =
      -bform (L.QW.comp (LinearMap.ker (L.asW Y)).subtype) u ((L.asW N).restrict hNA w) :=
    fun u w => by
      simp only [bform_comp_subtype, LinearMap.coe_restrict_apply]
      exact hNsk _ _
  exact isQuasiSplitQF_of_finrank_soCent_eq (isNondeg_comp_subtype_of_isCompl hc) hskew
    (Module.End.isNilpotent.restrict hNA hNn) hdimN

/-- **A regular nilpotent orbit of `so(V)_{Y ⊕ 0}` forces `V''(Y)` quasi-split**, for
semisimple `Y ∈ so(W)` with commutative `T_Y` (as `isQuasiSplitQF_ker_of_mem_nilReg_soW`). -/
theorem isQuasiSplitQF_V2sub_of_mem_nilReg_soV {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (hcomm : ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b)
    {O : NilOrbit (lieGrpCentralizer L.SOV (L.extLie Y)) (lieCentralizer L.soV (L.extLie Y))}
    (hO : O ∈ NilReg _ _) :
    IsQuasiSplitQF (L.QV.comp (L.V2sub Y).subtype) := by
  obtain ⟨⟨N, hNmem, hNn⟩, rfl⟩ := Quotient.exists_rep O
  have hregN : IsRegularNil (lieCentralizer L.soV (L.extLie Y)) N :=
    (mk_mem_nilReg_iff (L.conj_mem_soV_centralizer (L.extLie Y)) ⟨N, hNmem, hNn⟩).mp hO
  have hYsk := (L.mem_soV_iff_skew (L.extLie Y)).mp (L.extLie_mem_soV hY)
  have hYss := isSS_iff_isSemisimple.mp (L.isSS_extLie hss)
  have hc := (orthogonal_ker_eq_range_of_skew_isSemisimple L.isNondeg_QV hYsk hYss).2
  have hkerV : LinearMap.ker (L.asV (L.extLie Y)) = L.V2sub Y := L.ker_extLie Y
  obtain ⟨hNso, hNY⟩ := mem_lieCentralizer.mp hNmem
  have hNsk := (L.mem_soV_iff_skew N).mp hNso
  have hNA : ∀ a ∈ LinearMap.ker (L.asV (L.extLie Y)),
      L.asV N a ∈ LinearMap.ker (L.asV (L.extLie Y)) :=
    (mapsTo_ker_of_skew hYsk hNY.symm).2.2
  have hNB : ∀ b ∈ (bform L.QV).orthogonal (LinearMap.ker (L.asV (L.extLie Y))),
      L.asV N b = 0 := by
    rw [hkerV]; exact L.kill_orthogonal_V2sub_of_isNilpotent_soV hY hss hcomm hNmem hNn
  have hdimN : finrank F ↥(soCent (L.QV.comp (LinearMap.ker (L.asV (L.extLie Y))).subtype)
      ((L.asV N).restrict hNA)) = finrank F ↥(LinearMap.ker (L.asV (L.extLie Y))) / 2 := by
    refine finrank_soCent_ker_eq_of_forall_le_so L.isNondeg_QV hYsk hYss hNsk hNY hNB
      (fun M hMs hMY => ?_) hNA
    have hMmem : L.ofV M ∈ lieCentralizer L.soV (L.extLie Y) :=
      mem_lieCentralizer.mpr ⟨(L.mem_soV_iff_skew (L.ofV M)).mpr hMs, hMY⟩
    change finrank F ↥(soCent L.QV (L.asV (L.extLie Y)) ⊓ soCent L.QV (L.asV N)) ≤
      finrank F ↥(soCent L.QV (L.asV (L.extLie Y)) ⊓ soCent L.QV (L.asV (L.ofV M)))
    rw [← L.finrank_lieCentralizer_soV_eq (L.extLie Y) N,
      ← L.finrank_lieCentralizer_soV_eq (L.extLie Y) (L.ofV M), hregN.2.2, lieRank]
    exact ciInf_le (OrderBot.bddBelow _) (⟨L.ofV M, hMmem⟩ : ↥(lieCentralizer L.soV (L.extLie Y)))
  have hskew : ∀ u w, bform (L.QV.comp (LinearMap.ker (L.asV (L.extLie Y))).subtype)
      ((L.asV N).restrict hNA u) w =
      -bform (L.QV.comp (LinearMap.ker (L.asV (L.extLie Y))).subtype) u
        ((L.asV N).restrict hNA w) :=
    fun u w => by
      simp only [bform_comp_subtype, LinearMap.coe_restrict_apply]
      exact hNsk _ _
  have h := isQuasiSplitQF_of_finrank_soCent_eq (isNondeg_comp_subtype_of_isCompl hc) hskew
    (Module.End.isNilpotent.restrict hNA hNn) hdimN
  rwa [hkerV] at h

/-- `d_an(U) = 1` for an odd-dimensional quasi-split subspace. -/
private theorem anisoDim_eq_one_of {n w : ℕ} (hodd : ¬ Even n) (hle : n ≤ 2 * w + 2)
    (hw : 2 * w ≤ n) : n - 2 * w = 1 := by
  rcases Nat.even_or_odd n with he | ⟨k, hk⟩
  · exact absurd he hodd
  · omega

/-- **Condition (4) holds wherever the regular nilpotent orbits exist** (condition (4) of
Waldspurger 2010 §7.3, p. 1213, where the forward implication is printed; this converse is proved
here): for semisimple `Y ∈ so(W)` with commutative `T_Y`, if `so(W)_Y` and `so(V)_{Y ⊕ 0}` both
have a regular nilpotent orbit, then `d_an(W''(Y)) = 1` (`d` even) resp. `d_an(V''(Y)) = 1`
(`d` odd): the relevant space is quasi-split
(`isQuasiSplitQF_ker_of_mem_nilReg_soW`, `isQuasiSplitQF_V2sub_of_mem_nilReg_soV`) and of odd
dimension (`even_finrank_ker_iff`, `even_finrank_V2sub_iff`). -/
theorem cond4_of_nilReg_nonempty {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (hcomm : ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b)
    (hW : (NilReg (lieGrpCentralizer L.SOW Y) (lieCentralizer L.soW Y)).Nonempty)
    (hV : (NilReg (lieGrpCentralizer L.SOV (L.extLie Y))
      (lieCentralizer L.soV (L.extLie Y))).Nonempty) :
    L.Cond4 Y := by
  unfold Cond4
  split_ifs with he
  · obtain ⟨O, hO⟩ := hW
    have hq := L.isQuasiSplitQF_ker_of_mem_nilReg_soW hY hss hcomm hO
    have hodd : ¬ Even (finrank F ↥(LinearMap.ker (L.asW Y))) :=
      fun h => (L.even_finrank_ker_iff hY hss).mp h he
    exact anisoDim_eq_one_of hodd hq (two_mul_wittIndex_le_finrank (L.isNondeg_ker_soW hY hss))
  · obtain ⟨O, hO⟩ := hV
    have hq := L.isQuasiSplitQF_V2sub_of_mem_nilReg_soV hY hss hcomm hO
    have hodd : ¬ Even (finrank F ↥(L.V2sub Y)) :=
      fun h => he ((L.even_finrank_V2sub_iff hY hss).mp h)
    exact anisoDim_eq_one_of hodd hq (two_mul_wittIndex_le_finrank (L.isNondeg_V2sub hY hss))

end Cond4

/-! ## `cTheta` of a pure tensor `θ_W ⊗ θ_V` -/

section TensorCTheta

variable (ψ : NontrivialAddChar F)

private theorem germLie_eq_zero_of_not_mem_nilReg {A : Type*} [Ring A] [Algebra F A]
    [TopologicalSpace A] [IsTopologicalRing A] [FiniteDimensional F A] [IsModuleTopology F A]
    {G : Subgroup Aˣ} {g : LieSubalgebra F A} {B : LinearMap.BilinForm F A}
    {θ : ↥g → ℂ} {X : A}
    {O : NilOrbit (lieGrpCentralizer G X) (lieCentralizer g X)}
    (hO : O ∉ NilReg (lieGrpCentralizer G X) (lieCentralizer g X)) :
    germLie G g B ψ θ X O = 0 := by
  unfold germLie
  simp only [hO, ↓reduceIte]

/-- If the zero orbit is regular in `so(W)_Y`, then `dim ker Y ≤ 2`, so `SpecH Y 0` holds. -/
private theorem specH_zero_of_zero_mem_nilReg {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (h0 : (Quotient.mk (nilSetoid (lieGrpCentralizer L.SOW Y) (lieCentralizer L.soW Y))
        ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩ :
        NilOrbit (lieGrpCentralizer L.SOW Y) (lieCentralizer L.soW Y)) ∈ NilReg _ _) :
    L.SpecH Y 0 := by
  have hYsk := (L.mem_soW_iff_skew Y).mp hY
  have hYss := isSS_iff_isSemisimple.mp hss
  have hc := (orthogonal_ker_eq_range_of_skew_isSemisimple L.nondeg hYsk hYss).2
  have hreg := (mk_mem_nilReg_iff (L.conj_mem_soW_centralizer Y)
    ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩).mp h0
  have hdim := finrank_soCent_ker_eq_of_forall_le_so (N := (0 : Module.End F L.W))
    L.nondeg hYsk hYss (fun _ _ => by simp) (by simp) (fun _ _ => rfl)
    (fun M hMs hMY => by
      have hMmem : L.ofW M ∈ lieCentralizer L.soW Y :=
        mem_lieCentralizer.mpr ⟨(L.mem_soW_iff_skew (L.ofW M)).mpr hMs, hMY⟩
      change finrank F ↥(soCent L.QW (L.asW Y) ⊓ soCent L.QW (L.asW 0)) ≤
        finrank F ↥(soCent L.QW (L.asW Y) ⊓ soCent L.QW (L.asW (L.ofW M)))
      rw [← L.finrank_lieCentralizer_soW_eq Y 0, ← L.finrank_lieCentralizer_soW_eq Y (L.ofW M),
        hreg.2.2, lieRank]
      exact ciInf_le (OrderBot.bddBelow _) (⟨L.ofW M, hMmem⟩ : ↥(lieCentralizer L.soW Y)))
    (fun _ _ => zero_mem _)
  have hlow := le_finrank_soCent_one (isNondeg_comp_subtype_of_isCompl hc)
  have h0eq : soCent (L.QW.comp (LinearMap.ker (L.asW Y)).subtype)
      ((0 : Module.End F L.W).restrict (fun _ _ => zero_mem _)) =
      soCent (L.QW.comp (LinearMap.ker (L.asW Y)).subtype) 1 :=
    soCent_of_scalar (c := 0) fun _ => Subtype.ext (by simp)
  rw [h0eq] at hdim
  set d := finrank F ↥(LinearMap.ker (L.asW Y))
  change d - 1 ≤ _ at hlow
  change _ = d / 2 at hdim
  have hle2 : ¬ (4 ≤ d) := by omega
  unfold SpecH
  split_ifs with h
  exact absurd h.2 hle2

/-- If the zero orbit is regular in `so(V)_{Y ⊕ 0}`, then `dim V''(Y) ≤ 2`, so `SpecG Y 0` holds. -/
private theorem specG_zero_of_zero_mem_nilReg {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (h0 : (Quotient.mk (nilSetoid (lieGrpCentralizer L.SOV (L.extLie Y))
          (lieCentralizer L.soV (L.extLie Y)))
        ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩ :
        NilOrbit (lieGrpCentralizer L.SOV (L.extLie Y)) (lieCentralizer L.soV (L.extLie Y))) ∈
        NilReg _ _) :
    L.SpecG Y 0 := by
  set YV : L.EndV := L.extLie Y
  have hYV := L.extLie_mem_soV hY
  have hYsk := (L.mem_soV_iff_skew YV).mp hYV
  have hYss := isSS_iff_isSemisimple.mp (L.isSS_extLie hss)
  have hc := (orthogonal_ker_eq_range_of_skew_isSemisimple L.isNondeg_QV hYsk hYss).2
  have hreg := (mk_mem_nilReg_iff (L.conj_mem_soV_centralizer YV)
    ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩).mp h0
  have hdim := finrank_soCent_ker_eq_of_forall_le_so (N := (0 : Module.End F L.V))
    L.isNondeg_QV hYsk hYss (fun _ _ => by simp) (by simp) (fun _ _ => rfl)
    (fun M hMs hMY => by
      have hMmem : L.ofV M ∈ lieCentralizer L.soV YV :=
        mem_lieCentralizer.mpr ⟨(L.mem_soV_iff_skew (L.ofV M)).mpr hMs, hMY⟩
      change finrank F ↥(soCent L.QV (L.asV YV) ⊓ soCent L.QV (L.asV 0)) ≤
        finrank F ↥(soCent L.QV (L.asV YV) ⊓ soCent L.QV (L.asV (L.ofV M)))
      rw [← L.finrank_lieCentralizer_soV_eq YV 0, ← L.finrank_lieCentralizer_soV_eq YV (L.ofV M),
        hreg.2.2, lieRank]
      exact ciInf_le (OrderBot.bddBelow _) (⟨L.ofV M, hMmem⟩ : ↥(lieCentralizer L.soV YV)))
    (fun _ _ => zero_mem _)
  have hlow := le_finrank_soCent_one (isNondeg_comp_subtype_of_isCompl hc)
  have h0eq : soCent (L.QV.comp (LinearMap.ker (L.asV YV)).subtype)
      ((0 : Module.End F L.V).restrict (fun _ _ => zero_mem _)) =
      soCent (L.QV.comp (LinearMap.ker (L.asV YV)).subtype) 1 :=
    soCent_of_scalar (c := 0) fun _ => Subtype.ext (by simp)
  rw [h0eq] at hdim
  set d := finrank F ↥(LinearMap.ker (L.asV YV))
  change d - 1 ≤ _ at hlow
  change _ = d / 2 at hdim
  have hle2 : ¬ (4 ≤ finrank F ↥(L.V2sub Y)) := by
    rw [← L.ker_extLie Y]
    change ¬ (4 ≤ d)
    omega
  unfold SpecG
  split_ifs with h
  exact absurd h.2 hle2

private theorem zeroOrbit_not_mem_nilReg_of_left {X : L.Amb}
    (h : (Quotient.mk (nilSetoid (lieGrpCentralizer L.SOW (L.compW X))
          (lieCentralizer L.soW (L.compW X)))
        ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩ :
        NilOrbit _ _) ∉ NilReg _ _) :
    (Quotient.mk (nilSetoid (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X))
        ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩ :
        NilOrbit _ _) ∉ NilReg _ _ := by
  intro h0
  have h0eq : (Quotient.mk (nilSetoid (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X))
        ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩ : NilOrbit _ _) =
      L.nilOrbitSum X (Quotient.mk _ ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩,
        Quotient.mk _ ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩) := by
    obtain ⟨_, hq⟩ := (L.mem_nilOrbitSet_nilOrbitSum_iff X
      (Quotient.mk _ ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩,
       Quotient.mk _ ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩)
      ⟨0, LieSubalgebra.zero_mem _⟩).mpr ⟨⟨IsNilpotent.zero, rfl⟩, ⟨IsNilpotent.zero, rfl⟩⟩
    exact hq
  rw [h0eq] at h0
  exact h ((L.nilOrbitSum_mem_nilReg_iff X _).mp h0).1

private theorem zeroOrbit_not_mem_nilReg_of_right {X : L.Amb}
    (h : (Quotient.mk (nilSetoid (lieGrpCentralizer L.SOV (L.compV X))
          (lieCentralizer L.soV (L.compV X)))
        ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩ :
        NilOrbit _ _) ∉ NilReg _ _) :
    (Quotient.mk (nilSetoid (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X))
        ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩ :
        NilOrbit _ _) ∉ NilReg _ _ := by
  intro h0
  have h0eq : (Quotient.mk (nilSetoid (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X))
        ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩ : NilOrbit _ _) =
      L.nilOrbitSum X (Quotient.mk _ ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩,
        Quotient.mk _ ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩) := by
    obtain ⟨_, hq⟩ := (L.mem_nilOrbitSet_nilOrbitSum_iff X
      (Quotient.mk _ ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩,
       Quotient.mk _ ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩)
      ⟨0, LieSubalgebra.zero_mem _⟩).mpr ⟨⟨IsNilpotent.zero, rfl⟩, ⟨IsNilpotent.zero, rfl⟩⟩
    exact hq
  rw [h0eq] at h0
  exact h ((L.nilOrbitSum_mem_nilReg_iff X _).mp h0).2

/-- **`cTheta` of a pure tensor `θ_W ⊗ θ_V`** at `X = (Y, Y ⊕ 0)` for any semisimple `Y ∈ so(W)`
whose moved centralizer `T_Y = torusH Y` is commutative (neither `W` nor `V` a hyperbolic plane),
assuming `θ_W` and `θ_V` have local germ expansions at `Y` and `Y ⊕ 0`.  If no regular nilpotent
orbit satisfies the orbit recipe on one factor, both sides are `0` (the selected orbit is the
non-regular zero orbit on both sides).  Under condition (4) of Waldspurger 2010 §7.3
(pp. 1213–1214) the orbits exist, so this does not happen for `IsW1Elt` or `IsNatW`. -/
theorem cTheta_pureTensorLie_of_commute_torusH (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    (θW : ↥L.soW → ℂ) (θV : ↥L.soV → ℂ) {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (hcomm : ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b)
    (hexW : ∃ c, HasGermExpansionLie L.SOW L.soW L.bW ψ θW Y c)
    (hexV : ∃ c, HasGermExpansionLie L.SOV L.soV L.bV ψ θV (L.extLie Y) c) :
    L.cTheta ψ (L.pureTensorLie θW θV) (L.pair (L.asW Y) (L.extLie (L.asW Y))) =
      L.cThetaW ψ θW Y * L.cFW ψ θV Y := by
  set X : L.Amb := L.pair (L.asW Y) (L.extLie (L.asW Y))
  have hX : X ∈ L.lie := ⟨hY, L.extLie_mem_soV hY⟩
  have hssX : IsSS F X := isSS_prod hss (L.isSS_extLie hss)
  have hfstX : L.fstA X = L.asW Y := L.fstA_pair _ _
  have hPH_iff : (∃ O ∈ NilReg (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X),
        ∃ N ∈ nilOrbitSet O, L.OrbitSpec (LinearMap.ker (L.fstA X)) (N : L.Amb)) ↔
      (∃ O ∈ NilReg (lieGrpCentralizer L.SOW Y) (lieCentralizer L.soW Y),
        ∃ N ∈ nilOrbitSet O, L.SpecH Y (N : L.EndW)) ∧
      (∃ O ∈ NilReg (lieGrpCentralizer L.SOV (L.extLie Y)) (lieCentralizer L.soV (L.extLie Y)),
        ∃ N ∈ nilOrbitSet O, L.SpecG Y (N : L.EndV)) := by
    rw [hfstX]
    constructor
    · rintro ⟨O, hO, hOs⟩
      obtain ⟨P, rfl⟩ := (L.nilOrbitSum X).surjective O
      rw [L.nilOrbitSum_mem_nilReg_iff X] at hO
      have hOs' : (∃ N₁ ∈ nilOrbitSet P.1, L.SpecH Y (N₁ : L.EndW)) ∧
          (∃ N₂ ∈ nilOrbitSet P.2, L.SpecG Y (N₂ : L.EndV)) :=
        (L.exists_mem_nilOrbitSet_orbitSpec_iff hY hss P).mp hOs
      exact ⟨⟨P.1, hO.1, hOs'.1⟩, ⟨P.2, hO.2, hOs'.2⟩⟩
    · rintro ⟨⟨O₁, hO₁, hO₁s⟩, ⟨O₂, hO₂, hO₂s⟩⟩
      refine ⟨L.nilOrbitSum X (O₁, O₂), (L.nilOrbitSum_mem_nilReg_iff X (O₁, O₂)).mpr ⟨hO₁, hO₂⟩,
        ?_⟩
      exact (L.exists_mem_nilOrbitSet_orbitSpec_iff hY hss (O₁, O₂)).mpr ⟨hO₁s, hO₂s⟩
  by_cases hH : ∃ O ∈ NilReg (lieGrpCentralizer L.SOW Y) (lieCentralizer L.soW Y),
      ∃ N ∈ nilOrbitSet O, L.SpecH Y (N : L.EndW)
  · by_cases hG : ∃ O ∈ NilReg (lieGrpCentralizer L.SOV (L.extLie Y))
        (lieCentralizer L.soV (L.extLie Y)), ∃ N ∈ nilOrbitSet O, L.SpecG Y (N : L.EndV)
    · have hXex : ∃ O ∈ NilReg (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X),
          ∃ N ∈ nilOrbitSet O, L.OrbitSpec (LinearMap.ker (L.fstA X)) (N : L.Amb) :=
        hPH_iff.mpr ⟨hH, hG⟩
      have hOWspec : L.orbitH Y ∈ NilReg _ _ ∧
          ∃ N ∈ nilOrbitSet (L.orbitH Y), L.SpecH Y (N : L.EndW) := by
        unfold orbitH; simp only [hH, ↓reduceDIte]; exact hH.choose_spec
      have hOVspec : L.orbitG Y ∈ NilReg _ _ ∧
          ∃ N ∈ nilOrbitSet (L.orbitG Y), L.SpecG Y (N : L.EndV) := by
        unfold orbitG; simp only [hG, ↓reduceDIte]; exact hG.choose_spec
      have hOXspec : L.orbitChoice X ∈ NilReg _ _ ∧
          ∃ N ∈ nilOrbitSet (L.orbitChoice X),
            L.OrbitSpec (LinearMap.ker (L.asW Y)) (N : L.Amb) := by
        have h : L.orbitChoice X ∈ NilReg _ _ ∧
            ∃ N ∈ nilOrbitSet (L.orbitChoice X),
              L.OrbitSpec (LinearMap.ker (L.fstA X)) (N : L.Amb) := by
          unfold orbitChoice; simp only [hXex, ↓reduceDIte]; exact hXex.choose_spec
        rwa [hfstX] at h
      have horb_eq : L.orbitChoice X = L.nilOrbitSum X (L.orbitH Y, L.orbitG Y) :=
        L.orbitChoice_unique hY hss hcomm _ _ hOXspec.1
          ((L.nilOrbitSum_mem_nilReg_iff X _).mpr ⟨hOWspec.1, hOVspec.1⟩) hOXspec.2
          ((L.exists_mem_nilOrbitSet_orbitSpec_iff hY hss _).mpr ⟨hOWspec.2, hOVspec.2⟩)
      unfold cTheta cThetaW cFW
      rw [horb_eq]
      exact L.germLie_pureTensorLie_of_not_isHypPlane ψ hW hV θW θV hX hssX hexW hexV
        (L.orbitH Y, L.orbitG Y) ⟨hOWspec.1, hOVspec.1⟩
    · -- No regular orbit on `V`: both `orbitChoice X` and `orbitG Y` are non-regular zero orbits.
      have hXnex : ¬ ∃ O ∈ NilReg (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X),
          ∃ N ∈ nilOrbitSet O, L.OrbitSpec (LinearMap.ker (L.fstA X)) (N : L.Amb) :=
        fun h => hG (hPH_iff.mp h).2
      have h0G : (Quotient.mk (nilSetoid (lieGrpCentralizer L.SOV (L.extLie Y))
            (lieCentralizer L.soV (L.extLie Y)))
          ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩ :
          NilOrbit (lieGrpCentralizer L.SOV (L.extLie Y)) (lieCentralizer L.soV (L.extLie Y))) ∉
          NilReg _ _ := fun h0 =>
        hG ⟨_, h0, ⟨0, LieSubalgebra.zero_mem _⟩, ⟨IsNilpotent.zero, rfl⟩,
          L.specG_zero_of_zero_mem_nilReg hY hss h0⟩
      have h0X := L.zeroOrbit_not_mem_nilReg_of_right (X := X) h0G
      have horbX : L.orbitChoice X ∉ NilReg _ _ := by
        unfold orbitChoice; simp only [hXnex, ↓reduceDIte]; exact h0X
      have horbG : L.orbitG Y ∉ NilReg _ _ := by
        unfold orbitG; simp only [hG, ↓reduceDIte]; exact h0G
      unfold cTheta cFW
      rw [germLie_eq_zero_of_not_mem_nilReg ψ horbX,
        germLie_eq_zero_of_not_mem_nilReg ψ horbG, mul_zero]
  · -- No regular orbit on `W`: both `orbitChoice X` and `orbitH Y` are non-regular zero orbits.
    have hXnex : ¬ ∃ O ∈ NilReg (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X),
        ∃ N ∈ nilOrbitSet O, L.OrbitSpec (LinearMap.ker (L.fstA X)) (N : L.Amb) :=
      fun h => hH (hPH_iff.mp h).1
    have h0H : (Quotient.mk (nilSetoid (lieGrpCentralizer L.SOW Y) (lieCentralizer L.soW Y))
        ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩ :
        NilOrbit (lieGrpCentralizer L.SOW Y) (lieCentralizer L.soW Y)) ∉ NilReg _ _ := fun h0 =>
      hH ⟨_, h0, ⟨0, LieSubalgebra.zero_mem _⟩, ⟨IsNilpotent.zero, rfl⟩,
        L.specH_zero_of_zero_mem_nilReg hY hss h0⟩
    have h0X := L.zeroOrbit_not_mem_nilReg_of_left (X := X) h0H
    have horbX : L.orbitChoice X ∉ NilReg _ _ := by
      unfold orbitChoice; simp only [hXnex, ↓reduceDIte]; exact h0X
    have horbH : L.orbitH Y ∉ NilReg _ _ := by
      unfold orbitH; simp only [hH, ↓reduceDIte]; exact h0H
    unfold cTheta cThetaW
    rw [germLie_eq_zero_of_not_mem_nilReg ψ horbX,
      germLie_eq_zero_of_not_mem_nilReg ψ horbH, zero_mul]

/-- **`cTheta` of a pure tensor `θ_W ⊗ θ_V` at `Y` with `L.IsW1Elt Y`** for
quasi-characters `θ_W` on `so(W)` and `θ_V` on `so(V)` (neither `W` nor `V` a hyperbolic plane),
`c_{θ_W ⊗ θ_V}(Y, Y ⊕ 0) = c_{θ_W}(Y) c_{θ_V}(Y)`.  The orbit choices are those of Luo §7.1
(pp. 41–42) for `c_θ` and of Waldspurger 2010 §7.3 (pp. 1213–1214, descended to the Lie algebra in
§7.9, p. 1219) for `c_{θ_W}` and `c_{θ_V}`; the identity itself is not printed there: it follows
from the product formula for germs and the matching of the two recipes (`orbitChoice_unique`). -/
theorem cTheta_pureTensorLie (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    {θW : ↥L.soW → ℂ} {θV : ↥L.soV → ℂ}
    (hθW : IsLieQuasiCharacter L.SOW L.soW L.bW ψ θW)
    (hθV : IsLieQuasiCharacter L.SOV L.soV L.bV ψ θV)
    {Y : L.EndW} (hY : L.IsW1Elt Y) :
    L.cTheta ψ (L.pureTensorLie θW θV) (L.pair (L.asW Y) (L.extLie (L.asW Y))) =
      L.cThetaW ψ θW Y * L.cFW ψ θV Y :=
  L.cTheta_pureTensorLie_of_commute_torusH ψ hW hV θW θV hY.1 hY.2.1 hY.2.2.1
    (hθW.2 ⟨Y, hY.1⟩ hY.2.1) (hθV.2 ⟨L.extLie Y, L.extLie_mem_soV hY.1⟩ (L.isSS_extLie hY.2.1))

/-- **`T_Y = torusH Y` is commutative for semisimple `Y ∈ 𝔱_♮(F)`**: `W = ker Y ⊕ range Y`,
elements of `T_Y` act as `1` on `ker Y`, and on `range Y` the characteristic polynomial of `Y` is
squarefree (`commute_of_squarefree_charpoly`). -/
theorem commute_torusH_of_isSS_of_isNatW {T : Subgroup L.EndWˣ} {Y : L.EndW} (hss : IsSS F Y)
    (hY : L.IsNatW T Y) : ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b := by
  have hYss : (L.asW Y).IsSemisimple := isSS_iff_isSemisimple.mp hss
  have hc := isCompl_ker_range_of_isSemisimple hYss
  intro a ha b hb
  apply Units.ext
  refine LinearMap.ext fun w => ?_
  obtain ⟨k, hk, r, hr, rfl⟩ := Submodule.mem_sup.mp
    (hc.sup_eq_top ▸ Submodule.mem_top : w ∈ LinearMap.ker (L.asW Y) ⊔ LinearMap.range (L.asW Y))
  have hmaps : ∀ u ∈ L.torusH Y, ∀ v ∈ LinearMap.range (L.asW Y),
      L.asW (u : L.EndW) v ∈ LinearMap.range (L.asW Y) := by
    rintro u hu _ ⟨z, rfl⟩
    refine ⟨L.asW (u : L.EndW) z, ?_⟩
    exact (congrArg (fun f : L.EndW => L.asW f z) hu.2.1).symm
  have hcommR : Commute ((L.asW (a : L.EndW)).restrict (hmaps a ha))
      ((L.asW (b : L.EndW)).restrict (hmaps b hb)) := by
    refine commute_of_squarefree_charpoly hY.2.2 ?_ ?_
    · refine LinearMap.ext fun v => Subtype.ext ?_
      exact (congrArg (fun f : L.EndW => L.asW f v.val) ha.2.1).symm
    · refine LinearMap.ext fun v => Subtype.ext ?_
      exact (congrArg (fun f : L.EndW => L.asW f v.val) hb.2.1).symm
  have hcommr : L.asW (a : L.EndW) (L.asW (b : L.EndW) r) =
      L.asW (b : L.EndW) (L.asW (a : L.EndW) r) := by
    have := congrArg (fun T : Module.End F (LinearMap.range (L.asW Y)) => (T ⟨r, hr⟩).val)
      hcommR.eq
    simpa [mul_apply_eq_comp] using this
  have hak : L.asW (a : L.EndW) k = k := ha.2.2 k hk
  have hbk : L.asW (b : L.EndW) k = k := hb.2.2 k hk
  change L.asW (a : L.EndW) (L.asW (b : L.EndW) (k + r)) =
    L.asW (b : L.EndW) (L.asW (a : L.EndW) (k + r))
  simp only [map_add, hak, hbk, hcommr]

/-- `commute_torusH_of_isSS_of_isNatW` for a torus of `𝒯`. -/
theorem commute_torusH_of_isNatW (T : L.W1Torus) {Y : L.EndW} (hY : L.IsNatW T.val Y) :
    ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b :=
  L.commute_torusH_of_isSS_of_isNatW (L.isSS_of_mem_lieTorusW T hY.1) hY

/-- **`cTheta` of a pure tensor `θ_W ⊗ θ_V` at `Y ∈ 𝔱_♮(F)`** (`T : L.W1Torus`), for
quasi-characters `θ_W` on `so(W)` and `θ_V` on `so(V)` (neither `W` nor `V` a hyperbolic plane);
see `cTheta_pureTensorLie` for the sources of the orbit choices. -/
theorem cTheta_pureTensorLie_of_isNatW (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    {θW : ↥L.soW → ℂ} {θV : ↥L.soV → ℂ}
    (hθW : IsLieQuasiCharacter L.SOW L.soW L.bW ψ θW)
    (hθV : IsLieQuasiCharacter L.SOV L.soV L.bV ψ θV)
    (T : L.W1Torus) {Y : L.EndW} (hY : L.IsNatW T.val Y) :
    L.cTheta ψ (L.pureTensorLie θW θV) (L.pair (L.asW Y) (L.extLie (L.asW Y))) =
      L.cThetaW ψ θW Y * L.cFW ψ θV Y :=
  L.cTheta_pureTensorLie_of_commute_torusH ψ hW hV θW θV hY.1.1
    (L.isSS_of_mem_lieTorusW T hY.1) (L.commute_torusH_of_isNatW T hY)
    (hθW.2 ⟨Y, hY.1.1⟩ (L.isSS_of_mem_lieTorusW T hY.1))
    (hθV.2 ⟨L.extLie Y, L.extLie_mem_soV hY.1.1⟩ (L.isSS_extLie (L.isSS_of_mem_lieTorusW T hY.1)))

/-- **`c_θ` vanishes where condition (4) fails**: for semisimple `Y ∈ so(W)` with commutative
`T_Y` failing condition (4) of Waldspurger 2010 §7.3 (p. 1213), `𝔤_X`, `X = (Y, Y ⊕ 0)`, has no
regular nilpotent orbit (`cond4_of_nilReg_nonempty`, `nilOrbitSum_mem_nilReg_iff`), so the germ at
the orbit chosen by `orbitChoice` is `0`, for every `θ`: `germLie` is `0` off `Nil_reg`
(Beuzart-Plessis, Astérisque 418, Prop. 4.5.1 2.(i), p. 96: "if `G_X` is not quasi-split then
`c_θ(X) = 0`", proved there by `Nil_reg(𝔤_X) = ∅`).  This is the case of the tori of Luo's `𝒯`
(Luo §7.1, pp. 40–41) that are not in Waldspurger's `𝒯`. -/
theorem cTheta_eq_zero_of_not_cond4 (θ : ↥L.lie → ℂ) {Y : L.EndW} (hY : Y ∈ L.soW)
    (hss : IsSS F Y) (hcomm : ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b)
    (h4 : ¬ L.Cond4 Y) :
    L.cTheta ψ θ (L.pair (L.asW Y) (L.extLie (L.asW Y))) = 0 := by
  have hreg : ∀ O : NilOrbit (lieGrpCentralizer L.Gbar (L.pair (L.asW Y) (L.extLie (L.asW Y))))
      (lieCentralizer L.lie (L.pair (L.asW Y) (L.extLie (L.asW Y)))), O ∉ NilReg _ _ := by
    intro O hO
    obtain ⟨P, rfl⟩ := (L.nilOrbitSum _).surjective O
    have h := (L.nilOrbitSum_mem_nilReg_iff _ P).mp hO
    exact h4 (L.cond4_of_nilReg_nonempty hY hss hcomm ⟨P.1, h.1⟩ ⟨P.2, h.2⟩)
  exact germLie_eq_zero_of_not_mem_nilReg ψ (hreg _)

end TensorCTheta

end LuoDatum

end GSpinGGP
