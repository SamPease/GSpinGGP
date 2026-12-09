/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviLie
import GSpinGGP.Foundations.WtFilLie

/-!
# The Lie algebras of a parabolic subgroup and of its unipotent radical

For an isotropic flag `F` of a quadratic space `V`, with weight filtration `V_{≥w}` (`flagWt`),
`P_F = flagStab F` is the parabolic subgroup of `GSpin(V)` and `N_F = flagUnip F` its unipotent
radical (Thesis §5.1.2, §5.2).  This file defines their Lie algebras inside `gspin(V)`, and the
products `𝔭 = 𝔭_{F_W} × 𝔭_{F_V}`, `𝔲 = 𝔲_{F_W} × 𝔲_{F_V}` inside `𝔤 = d.lie` (the Lie algebras of
`whittB` and `whittU`).  `𝔲` is the Lie algebra of the unipotent radical of `P`, the `𝔲` of
Waldspurger (arXiv 0904.0314, §2.3, p. 14), whose section is used in the proof of Thesis
Lemma 7.3.1.

## Main definitions

* `flagStabLie Q F`: the `X ∈ gspin(V)` whose image `adV X ∈ so(V)` preserves every `V_{≥w}`.
* `flagUnipLie Q F`: the `X ∈ so(V) = soSub Q` (trace `0` on `C(V)`) with `adV X` raising the
  filtration (`V_{≥w} → V_{≥w+1}`); working in `so(V)` removes the central line `K · 1` of
  `gspin(V)`, which `adV` does not see.
* `GGPData.parabolicLie FW FV`, `GGPData.unipLie FW FV`: the products inside `𝔤`.

## Main results

* `mem_wtFil_one_of_mem_flagUnipLie`, `isNilpotent_of_mem_flagUnipLie`,
  `mem_flagUnipLie_iff_isNilpotent`: the elements of `𝔲_F` are the `X ∈ gspin(V)` with `adV X`
  raising the filtration that are nilpotent in `C(V)` (the Lie algebra form of `flagUnip`);
  they have weight `≥ 1` for the weight filtration of `C(V)`.
* `mem_flagStabLie_iff_sub`, `mem_flagUnipLie_iff_sub`: the same Lie algebras described by the
  steps `Z_i` of the flag (`adV X Z_i ⊆ Z_i`; `adV X Z_{i+1} ⊆ Z_i` and `adV X Z_topᗮ ⊆ Z_top`).
* `flagUnipLie_le_flagStabLie`, `lie_mem_flagUnipLie`: `𝔲_F` is an ideal of `𝔭_F`.
* `conj_mem_flagStabLie`, `conj_mem_flagUnipLie`: both are stable under conjugation by `P_F`;
  `conj_sub_mem_flagUnipLie`: `Ad n` is trivial on `𝔭_F / 𝔲_F` for `n ∈ N_F`.
* `IsFlagSplitting.flagLeviLie_le_flagStabLie`, `IsFlagSplitting.flagLeviLie_inf_flagUnipLie`:
  `𝔩 ⊆ 𝔭` and `𝔩 ∩ 𝔲 = 0` for the Levi Lie algebra of a splitting.
* `flagStabLie_of_len_eq_zero`, `flagUnipLie_of_len_eq_zero`: for the empty flag, `𝔭 = gspin(V)`
  and `𝔲 = 0`; `commutator_ι_mem_flagUnipLie`: `[ι z, ι u] ∈ 𝔲` for `z ∈ Z_top`, `u ∈ Z_topᗮ`.
* The same statements for `GGPData.parabolicLie`, `GGPData.unipLie` and a flag Levi datum, and,
  for a Levi datum whose weight-zero spaces are the images of the embeddings of a Levi embedding,
  `GGPData.FlagLeviDatum.pairMap_mem_lie`, `GGPData.FlagLeviDatum.pairMap_mem_unipLie_iff`: the
  image of `𝔤̃` lies in `𝔩` and meets `𝔲` only in `0`.
-/

open Module CliffordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GSpinGGP

section FlagParabolicLie

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V] {Q : QuadraticForm K V}

variable (Q) in
/-- **The Lie algebra of the parabolic subgroup `P_F = flagStab F`**: the `X ∈ gspin(V)` whose
image `adV X ∈ so(V)` preserves every step `V_{≥w}` of the weight filtration of the flag
(equivalently every `Z_i` and every `Z_iᗮ`; the differential of the condition defining
`flagStab`, Thesis §5.1.2, §5.2). -/
def flagStabLie (F : IsotropicFlag Q) : LieSubalgebra K (CliffordAlgebra Q) where
  carrier := {X | X ∈ gspin Q ∧ PresFil (flagWt F) (adV Q X)}
  add_mem' := fun {X Y} hX hY => ⟨(gspin Q).add_mem hX.1 hY.1, fun w v hv => by
    rw [map_add, LinearMap.add_apply]; exact add_mem (hX.2 w v hv) (hY.2 w v hv)⟩
  zero_mem' := ⟨(gspin Q).zero_mem, fun w v _ => by simp⟩
  smul_mem' := fun c {X} hX => ⟨(gspin Q).smul_mem c hX.1, fun w v hv => by
    rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hX.2 w v hv)⟩
  lie_mem' := fun {X Y} hX hY => by
    refine ⟨(gspin Q).lie_mem hX.1 hY.1, ?_⟩
    rw [Ring.lie_def, adV_commutator hX.1 hY.1]
    intro w v hv
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    exact sub_mem (hX.2 w _ (hY.2 w v hv)) (hY.2 w _ (hX.2 w v hv))

variable (Q) in
/-- **The Lie algebra of the unipotent radical `N_F = flagUnip F`**: the `X ∈ so(V) = soSub Q`
(the elements of `gspin(V)` of trace `0` on `C(V)`, Thesis Prop. 5.1.3.1) whose image
`adV X ∈ so(V)` raises the weight filtration of the flag (`V_{≥w} → V_{≥w+1}`: trivial on the
graded pieces `Z_i/Z_{i−1}` and `Z_lenᗮ/Z_len`; the differential of the condition defining
`flagUnip`, Thesis §5.2).  Taking `X` in `so(V)` rather than `gspin(V)` removes the central line
`K · 1` (killed by `adV`); it plays the role of the nilpotency of `g − 1` in `flagUnip`, and is
equivalent to the nilpotency of `X` (`mem_flagUnipLie_iff_isNilpotent`). -/
def flagUnipLie (F : IsotropicFlag Q) : LieSubalgebra K (CliffordAlgebra Q) where
  carrier := {X | X ∈ soSub Q ∧ RaisesFil (flagWt F) (adV Q X)}
  add_mem' := fun {X Y} hX hY => ⟨(soSub Q).add_mem hX.1 hY.1, by
    rw [map_add]; exact hX.2.add hY.2⟩
  zero_mem' := ⟨(soSub Q).zero_mem, fun w v _ => by simp⟩
  smul_mem' := fun c {X} hX => ⟨(soSub Q).smul_mem c hX.1, fun w v hv => by
    rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hX.2 w v hv)⟩
  lie_mem' := fun {X Y} hX hY => by
    refine ⟨(soSub Q).lie_mem hX.1 hY.1, ?_⟩
    rw [Ring.lie_def, adV_commutator hX.1.1 hY.1.1]
    intro w v hv
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    exact sub_mem (F.flagWt_anti (by omega : w + 1 ≤ w + 1 + 1) (hX.2 (w + 1) _ (hY.2 w v hv)))
      (F.flagWt_anti (by omega : w + 1 ≤ w + 1 + 1) (hY.2 (w + 1) _ (hX.2 w v hv)))

omit [Module.Finite K V] in
theorem mem_flagStabLie {F : IsotropicFlag Q} {X : CliffordAlgebra Q} :
    X ∈ flagStabLie Q F ↔ X ∈ gspin Q ∧ PresFil (flagWt F) (adV Q X) :=
  Iff.rfl

theorem mem_flagUnipLie {F : IsotropicFlag Q} {X : CliffordAlgebra Q} :
    X ∈ flagUnipLie Q F ↔
      X ∈ gspin Q ∧ RaisesFil (flagWt F) (adV Q X) ∧ cliffTrace Q X = 0 :=
  ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

variable {F : IsotropicFlag Q} {X : CliffordAlgebra Q}

omit [Module.Finite K V] in
/-- **`𝔭_F` in terms of the steps of the flag**: `X ∈ gspin(V)` with `adV X Z_i ⊆ Z_i` for every
`i` (the conditions on the orthogonals `Z_iᗮ` follow, `adV X` being skew, `bform_adV`). -/
theorem mem_flagStabLie_iff_sub :
    X ∈ flagStabLie Q F ↔ X ∈ gspin Q ∧ ∀ i, ∀ v ∈ F.sub i, adV Q X v ∈ F.sub i := by
  refine ⟨fun h => ⟨h.1, fun i v hv => ?_⟩, fun h => ⟨h.1, fun w v hv => ?_⟩⟩
  · rw [F.sub_eq_flagWt] at hv ⊢
    exact h.2 _ v hv
  · by_cases hw : 1 ≤ w
    · rw [F.flagWt_of_pos hw] at hv ⊢
      exact h.2 _ v hv
    · rw [F.flagWt_of_nonpos (by omega)] at hv ⊢
      intro t ht
      have h1 := hv _ (h.2 _ t ht)
      change bform Q t (adV Q X v) = 0
      change bform Q (adV Q X t) v = 0 at h1
      rw [← neg_eq_zero, ← bform_adV h.1]
      exact h1

/-- **`𝔲_F` in terms of the steps of the flag**: `X ∈ so(V)` with `adV X Z_{i+1} ⊆ Z_i` and
`adV X Z_topᗮ ⊆ Z_top` (the conditions on the negative weights `V_{≥w} = V_{≥1−w}ᗮ`, `w < 0`,
follow, `adV X` being skew, `bform_adV`). -/
theorem mem_flagUnipLie_iff_sub :
    X ∈ flagUnipLie Q F ↔ X ∈ soSub Q ∧
      (∀ i : Fin F.len, ∀ v ∈ F.sub i.succ, adV Q X v ∈ F.sub i.castSucc) ∧
      ∀ v ∈ (bform Q).orthogonal F.top, adV Q X v ∈ F.top := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun i v hv => ?_, fun v hv => ?_⟩
    · rw [F.sub_eq_flagWt] at hv ⊢
      convert h _ v hv using 2
      simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    · rw [← F.flagWt_zero] at hv
      rw [← F.flagWt_one]
      simpa using h _ v hv
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, ?_⟩
    have hpos : ∀ w : ℤ, 1 ≤ w → ∀ v ∈ flagWt F w, adV Q X v ∈ flagWt F (w + 1) := by
      intro w hw v hv
      by_cases hwl : (F.len : ℤ) < w
      · rw [F.flagWt_eq_bot hwl, Submodule.mem_bot] at hv
        subst hv
        simp
      · let i : Fin F.len := ⟨(F.len - w).toNat, by omega⟩
        have e1 : flagWt F w = F.sub i.succ := by
          rw [F.sub_eq_flagWt]; congr 1; simp only [i, Fin.val_succ]; omega
        have e2 : flagWt F (w + 1) = F.sub i.castSucc := by
          rw [F.sub_eq_flagWt]; congr 1; simp only [i, Fin.val_castSucc]; omega
        rw [e1] at hv
        rw [e2]
        exact h1 i v hv
    intro w v hv
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · have hv' : v ∈ flagWt F (-(-w)) := by rwa [neg_neg]
      rw [F.flagWt_neg_eq_orthogonal (by omega)] at hv'
      rw [F.flagWt_succ_eq_orthogonal hw]
      intro u hu
      have h3 := hv' _ (hpos (-w) (by omega) u hu)
      change bform Q u (adV Q X v) = 0
      change bform Q (adV Q X u) v = 0 at h3
      rw [← neg_eq_zero, ← bform_adV h0.1]
      exact h3
    · rw [F.flagWt_zero] at hv
      rw [zero_add, F.flagWt_one]
      exact h2 v hv
    · exact hpos w hw v hv

/-- `𝔲_F ⊆ 𝔭_F`. -/
theorem flagUnipLie_le_flagStabLie (F : IsotropicFlag Q) : flagUnipLie Q F ≤ flagStabLie Q F :=
  fun _ hX => ⟨hX.1.1, fun w _ hv => F.flagWt_anti (by omega : w ≤ w + 1) (hX.2 w _ hv)⟩

/-- **`𝔲_F` is an ideal of `𝔭_F`**: `[𝔭_F, 𝔲_F] ⊆ 𝔲_F`. -/
theorem lie_mem_flagUnipLie {Y : CliffordAlgebra Q} (hX : X ∈ flagStabLie Q F)
    (hY : Y ∈ flagUnipLie Q F) : ⁅X, Y⁆ ∈ flagUnipLie Q F := by
  refine ⟨⟨(gspin Q).lie_mem hX.1 hY.1.1, by
    rw [Ring.lie_def]; exact cliffTrace_commutator Q X Y⟩, ?_⟩
  rw [Ring.lie_def, adV_commutator hX.1 hY.1.1]
  intro w v hv
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  exact sub_mem (hX.2 (w + 1) _ (hY.2 w v hv)) (hY.2 w _ (hX.2 w v hv))

/-- The image in `so(V)` of an element of `𝔲_F` is nilpotent. -/
theorem isNilpotent_adV_of_mem_flagUnipLie (hX : X ∈ flagUnipLie Q F) : IsNilpotent (adV Q X) :=
  hX.2.isNilpotent_flagWt

/-- An element of `gspin(V)` with `adV X = 0` and trace `0` is `0` (`gspin(V) ∩ ker adV = K · 1`,
and `tr_{C(V)} 1 = 2^{dim V} ≠ 0`). -/
theorem eq_zero_of_adV_eq_zero_of_cliffTrace (hQ : IsNondeg Q) (hX : X ∈ gspin Q)
    (hA : adV Q X = 0) (ht : cliffTrace Q X = 0) : X = 0 := by
  obtain ⟨r, rfl⟩ := eq_algebraMap_of_adV_eq_zero hQ hX hA
  rw [cliffTrace_algebraMap] at ht
  rw [(mul_eq_zero.mp ht).resolve_right (cast_finrank_cliffordAlgebra_ne_zero Q), map_zero]

/-- **Elements of `𝔲_F` have weight `≥ 1`** for the weight filtration of `C(V)` attached to the
flag (`V` nondegenerate).  For `v ∈ V_{≥w}` the contraction `polar(v, ·) ⌋ X = −ι(adV X v)` has
weight `≥ w + 1`, so `X = c + (weight ≥ 1)` (`exists_sub_algebraMap_mem_wtFil_of_contractLeft`
with `m = 0`); the positive-weight part is nilpotent, hence of trace `0`, so `c = 0`. -/
theorem mem_wtFil_one_of_mem_flagUnipLie (hQ : IsNondeg Q) (hX : X ∈ flagUnipLie Q F) :
    X ∈ wtFil Q (flagWt F) 1 := by
  have hX0 : X ∈ evenOdd Q 0 := by rw [← even_toSubmodule]; exact hX.1.1.1
  have hcon : ∀ w, ∀ v ∈ flagWt F w,
      contractLeft (QuadraticMap.polarBilin Q v) X ∈ wtFil Q (flagWt F) (0 + w + 1) := by
    intro w v hv
    rw [zero_add, ← ι_mul_sub_involute_mul, involute_eq_of_mem_even hX0,
      show ι Q v * X - X * ι Q v = -(X * ι Q v - ι Q v * X) by abel, ← ι_adV hX.1.1]
    exact neg_mem (ι_mem_wtFil (hX.2 w v hv))
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_wtFil_of_contractLeft hQ F.isWtFil
    (F.orthogonal_flagWt_le hQ) hcon
  rw [zero_add] at hc
  have ht := cliffTrace_eq_zero_of_isNilpotent Q (isNilpotent_of_mem_wtFil_one F.isWtFil hc)
  rw [sub_eq_add_neg, cliffTrace_add, hX.1.2, zero_add, ← map_neg, cliffTrace_algebraMap] at ht
  have hc0 : c = 0 :=
    neg_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (cast_finrank_cliffordAlgebra_ne_zero Q))
  simpa [hc0] using hc

/-- **Elements of `𝔲_F` are nilpotent in `C(V)`** (`V` nondegenerate). -/
theorem isNilpotent_of_mem_flagUnipLie (hQ : IsNondeg Q) (hX : X ∈ flagUnipLie Q F) :
    IsNilpotent X :=
  isNilpotent_of_mem_wtFil_one F.isWtFil (mem_wtFil_one_of_mem_flagUnipLie hQ hX)

/-- **`𝔲_F` is the Lie algebra form of `flagUnip`**: the `X ∈ gspin(V)` with `adV X` raising the
weight filtration and `X` nilpotent in `C(V)` (`V` nondegenerate). -/
theorem mem_flagUnipLie_iff_isNilpotent (hQ : IsNondeg Q) :
    X ∈ flagUnipLie Q F ↔ X ∈ gspin Q ∧ RaisesFil (flagWt F) (adV Q X) ∧ IsNilpotent X :=
  ⟨fun h => ⟨h.1.1, h.2, isNilpotent_of_mem_flagUnipLie hQ h⟩,
    fun h => ⟨⟨h.1, cliffTrace_eq_zero_of_isNilpotent Q h.2.2⟩, h.2.1⟩⟩

omit [Module.Finite K V] in
/-- **`𝔭_F` is stable under conjugation by `P_F`.** -/
theorem conj_mem_flagStabLie {g : GSpin Q} (hg : g ∈ flagStab F) (hX : X ∈ flagStabLie Q F) :
    ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * X *
      (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
        flagStabLie Q F := by
  refine ⟨conj_mem_gspin Q g hX.1, fun w v hv => ?_⟩
  rw [adV_conj g hX.1]
  exact flagStab_mapsTo_flagWt hg w
    (hX.2 w _ (flagStab_mapsTo_flagWt ((flagStab F).inv_mem hg) w hv))

/-- **`𝔲_F` is stable under conjugation by `P_F`.** -/
theorem conj_mem_flagUnipLie {g : GSpin Q} (hg : g ∈ flagStab F) (hX : X ∈ flagUnipLie Q F) :
    ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * X *
      (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
        flagUnipLie Q F := by
  refine ⟨⟨conj_mem_gspin Q g hX.1.1, ?_⟩, fun w v hv => ?_⟩
  · rw [cliffTrace_mul_mul_of_mul_eq_one Q X (Units.inv_mul _)]
    exact hX.1.2
  · rw [adV_conj g hX.1.1]
    exact flagStab_mapsTo_flagWt hg (w + 1)
      (hX.2 w _ (flagStab_mapsTo_flagWt ((flagStab F).inv_mem hg) w hv))

/-- **`Ad n` is trivial on `𝔭_F / 𝔲_F`** for `n ∈ N_F`: `n Y n⁻¹ − Y ∈ 𝔲_F` for `Y ∈ 𝔭_F ∩ so(V)`.
On `V_{≥w}`, `ad(n Y n⁻¹) = P(n) ad(Y) P(n)⁻¹` and `P(n)^{±1} − 1` raise the weight. -/
theorem conj_sub_mem_flagUnipLie {n : GSpin Q} (hn : n ∈ flagUnip F)
    {Y : CliffordAlgebra Q} (hY : Y ∈ flagStabLie Q F) (hY0 : Y ∈ soSub Q) :
    ((n : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * Y *
      (((n : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - Y ∈
        flagUnipLie Q F := by
  refine ⟨(soSub Q).sub_mem (conj_mem_soSub n hY0) hY0, fun w v hv => ?_⟩
  have hnSO : n ∈ flagUnipSO F := ⟨hn.1, hn.2.1, hn.2.2.1⟩
  have hniSO : n⁻¹ ∈ flagUnipSO F := (flagUnipSO F).inv_mem hnSO
  rw [map_sub, LinearMap.sub_apply, adV_conj n hY.1]
  -- `P(n⁻¹) v = v + r` and `P(n) u = u + r'` with `r, r'` of weight `w + 1`
  set r := specP Q n⁻¹ v - v with hr
  have hr1 : r ∈ flagWt F (w + 1) := F.specP_sub_mem_flagWt hniSO w v hv
  have hAv : adV Q Y v ∈ flagWt F w := hY.2 w v hv
  have hAr : adV Q Y r ∈ flagWt F (w + 1) := hY.2 (w + 1) r hr1
  have e1 : specP Q n⁻¹ v = v + r := by rw [hr]; abel
  rw [e1, map_add, map_add]
  have h1 : specP Q n (adV Q Y v) - adV Q Y v ∈ flagWt F (w + 1) :=
    F.specP_sub_mem_flagWt hnSO w _ hAv
  have h2 : specP Q n (adV Q Y r) ∈ flagWt F (w + 1) :=
    flagStab_mapsTo_flagWt hn.1 (w + 1) hAr
  have e2 : specP Q n (adV Q Y v) + specP Q n (adV Q Y r) - adV Q Y v =
      (specP Q n (adV Q Y v) - adV Q Y v) + specP Q n (adV Q Y r) := by abel
  rw [e2]
  exact add_mem h1 h2

omit [Module.Finite K V] in
/-- **`𝔩 ⊆ 𝔭`**: the Lie algebra of the Levi subgroup of a splitting of the weight filtration
preserves the filtration (as `flagLevi ≤ flagStab`, `IsFlagSplitting.flagLevi_le_flagStab`). -/
theorem IsFlagSplitting.flagLeviLie_le_flagStabLie {ι : Type*} [Fintype ι] {b : Basis ι K V}
    {wt : ι → ℤ} (hs : IsFlagSplitting F b wt) : flagLeviLie Q b wt ≤ flagStabLie Q F := by
  intro X hX
  refine ⟨hX.1, fun w v hv => ?_⟩
  rw [hs.mem_flagWt_iff] at hv ⊢
  intro i hi
  have h0 : wtProj b wt (wt i) v = 0 := by
    refine b.repr.injective (Finsupp.ext fun j => ?_)
    rw [repr_wtProj, map_zero, Finsupp.zero_apply]
    split_ifs with hj
    · exact hv j (by omega)
    · rfl
  have h := congr($(hX.2 (wt i)) v)
  simp only [LinearMap.comp_apply, h0, map_zero] at h
  have := congr(b.repr $h i)
  rw [repr_wtProj, ite_eq_left rfl, map_zero, Finsupp.zero_apply] at this
  exact this.symm

/-- **`𝔩 ∩ 𝔲 = 0`** (`V` nondegenerate): an `X` with `adV X` homogeneous of weight `0` and
raising the filtration has `adV X = 0`, so `X` is a scalar of trace `0`. -/
theorem IsFlagSplitting.flagLeviLie_inf_flagUnipLie (hQ : IsNondeg Q) {ι : Type*} [Fintype ι]
    {b : Basis ι K V} {wt : ι → ℤ} (hs : IsFlagSplitting F b wt) :
    flagLeviLie Q b wt ⊓ flagUnipLie Q F = ⊥ := by
  rw [eq_bot_iff]
  rintro X ⟨hL, hU⟩
  rw [LieSubalgebra.mem_bot]
  refine eq_zero_of_adV_eq_zero_of_cliffTrace hQ hU.1.1 (b.ext fun i => ?_) hU.1.2
  rw [LinearMap.zero_apply]
  have hy1 : wtProj b wt (wt i) (adV Q X (b i)) = adV Q X (b i) := by
    have h := congr($(hL.2 (wt i)) (b i))
    simp only [LinearMap.comp_apply, wtProj_basis] at h
    exact h.symm
  have hy2 := hU.2 _ _ (hs.mem i)
  rw [hs.mem_flagWt_iff] at hy2
  refine b.repr.injective (Finsupp.ext fun j => ?_)
  rw [map_zero, Finsupp.zero_apply, ← hy1, repr_wtProj]
  split_ifs with hj
  · exact hy2 j (by omega)
  · rfl

omit [Module.Finite K V] in
/-- For the empty flag, `𝔭 = gspin(V)`. -/
theorem flagStabLie_of_len_eq_zero (h : F.len = 0) : flagStabLie Q F = gspin Q := by
  ext X
  refine ⟨fun hX => hX.1, fun hX => ⟨hX, fun w v hv => ?_⟩⟩
  by_cases hw : w ≤ 0
  · rw [F.flagWt_eq_top (by omega)]; trivial
  · rw [F.flagWt_eq_bot (by omega)] at hv
    rw [(Submodule.mem_bot K).1 hv, map_zero]
    exact zero_mem _

/-- **Elements of `𝔲_F`** (a nonvanishing check): for `z ∈ V_{≥1} = Z_top` and
`u ∈ V_{≥0} = Z_topᗮ`, the commutator `[ι z, ι u]` lies in `𝔲_F`; its image is
`v ↦ 2(polar(u,v) z − polar(z,v) u)` (`adV_ι_mul_ι`).  E.g. for `V = H ⊕ ⟨a⟩` of dimension `3`,
the flag `0 ⊂ K e` with `e` isotropic and `u` spanning `⟨a⟩`, this element is nonzero: its image
sends the second isotropic vector `f` of `H` to `−2 polar(e, f) u ≠ 0`. -/
theorem commutator_ι_mem_flagUnipLie {z u : V} (hz : z ∈ flagWt F 1) (hu : u ∈ flagWt F 0) :
    ι Q z * ι Q u - ι Q u * ι Q z ∈ flagUnipLie Q F := by
  refine ⟨commutator_ι_mem_soSub Q z u, fun w v hv => ?_⟩
  have hpol : ∀ {a b : ℤ} {x y : V}, 1 ≤ a + b → x ∈ flagWt F a → y ∈ flagWt F b →
      QuadraticMap.polar Q x y = 0 := fun hab hx hy => by
    rw [polar_eq_two_mul_bform, F.bform_flagWt hab hx hy, mul_zero]
  rw [map_sub, LinearMap.sub_apply, adV_ι_mul_ι, adV_ι_mul_ι]
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have hz' : z ∈ flagWt F (w + 1) := F.flagWt_anti (by omega) hz
    have hu' : u ∈ flagWt F (w + 1) := F.flagWt_anti (by omega) hu
    exact sub_mem (sub_mem (Submodule.smul_mem _ _ hz') (Submodule.smul_mem _ _ hu'))
      (sub_mem (Submodule.smul_mem _ _ hu') (Submodule.smul_mem _ _ hz'))
  · rw [hpol (by omega) hz hv, zero_smul, zero_add]
    exact sub_mem (sub_mem (Submodule.smul_mem _ _ hz) (zero_mem _))
      (sub_mem (zero_mem _) (Submodule.smul_mem _ _ hz))
  · rw [hpol (by omega) hz hv, hpol (by omega) hu hv, zero_smul, zero_smul, sub_zero, sub_zero]
    exact zero_mem _

/-- For the empty flag, `𝔲 = 0` (`V` nondegenerate). -/
theorem flagUnipLie_of_len_eq_zero (hQ : IsNondeg Q) (h : F.len = 0) : flagUnipLie Q F = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  rw [LieSubalgebra.mem_bot]
  refine eq_zero_of_adV_eq_zero_of_cliffTrace hQ hX.1.1 (LinearMap.ext fun v => ?_) hX.1.2
  have := hX.2 0 v (by rw [F.flagWt_eq_top (by omega)]; trivial)
  rw [F.flagWt_eq_bot (by omega)] at this
  exact (Submodule.mem_bot K).1 this

end FlagParabolicLie


namespace GGPData

section ParabolicLie

variable {K : Type*} [Field K] [Invertible (2 : K)] (d : GGPData K)

/-- **The Lie algebra `𝔭` of the parabolic subgroup `P = P_{F_W} × P_{F_V}`** (`whittB`) inside
`𝔤 = gspin(W) × gspin(V)` (Thesis §5.1.2). -/
def parabolicLie (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    LieSubalgebra K d.ambient where
  carrier := {X | X.1 ∈ flagStabLie d.QW FW ∧ X.2 ∈ flagStabLie d.QV FV}
  add_mem' := fun hX hY => ⟨add_mem hX.1 hY.1, add_mem hX.2 hY.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  smul_mem' := fun c _ hX => ⟨(flagStabLie _ _).smul_mem c hX.1, (flagStabLie _ _).smul_mem c hX.2⟩
  lie_mem' := fun {X Y} hX hY => by
    refine ⟨?_, ?_⟩
    · have := (flagStabLie d.QW FW).lie_mem hX.1 hY.1
      simpa [Ring.lie_def] using this
    · have := (flagStabLie d.QV FV).lie_mem hX.2 hY.2
      simpa [Ring.lie_def] using this

/-- **The Lie algebra `𝔲` of the unipotent radical `U = N_{F_W} × N_{F_V}`** (`whittU`) of `P`
inside `𝔤` (Thesis §5.2): the Lie algebra of the unipotent radical of `P`, the `𝔲` of Waldspurger
(arXiv 0904.0314, §2.3, p. 14) for `P = MU`. -/
def unipLie (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) : LieSubalgebra K d.ambient where
  carrier := {X | X.1 ∈ flagUnipLie d.QW FW ∧ X.2 ∈ flagUnipLie d.QV FV}
  add_mem' := fun hX hY => ⟨add_mem hX.1 hY.1, add_mem hX.2 hY.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  smul_mem' := fun c _ hX => ⟨(flagUnipLie _ _).smul_mem c hX.1, (flagUnipLie _ _).smul_mem c hX.2⟩
  lie_mem' := fun {X Y} hX hY => by
    refine ⟨?_, ?_⟩
    · have := (flagUnipLie d.QW FW).lie_mem hX.1 hY.1
      simpa [Ring.lie_def] using this
    · have := (flagUnipLie d.QV FV).lie_mem hX.2 hY.2
      simpa [Ring.lie_def] using this

variable {d} {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV} {X : d.ambient}

theorem mem_parabolicLie :
    X ∈ d.parabolicLie FW FV ↔ X.1 ∈ flagStabLie d.QW FW ∧ X.2 ∈ flagStabLie d.QV FV :=
  Iff.rfl

theorem mem_unipLie :
    X ∈ d.unipLie FW FV ↔ X.1 ∈ flagUnipLie d.QW FW ∧ X.2 ∈ flagUnipLie d.QV FV :=
  Iff.rfl

/-- `𝔭 ⊆ 𝔤`. -/
theorem parabolicLie_le_lie : d.parabolicLie FW FV ≤ d.lie := fun _ hX => ⟨hX.1.1, hX.2.1⟩

/-- `𝔲 ⊆ 𝔭`. -/
theorem unipLie_le_parabolicLie : d.unipLie FW FV ≤ d.parabolicLie FW FV :=
  fun _ hX => ⟨flagUnipLie_le_flagStabLie FW hX.1, flagUnipLie_le_flagStabLie FV hX.2⟩

/-- **`𝔲` is an ideal of `𝔭`.** -/
theorem lie_mem_unipLie {Y : d.ambient} (hX : X ∈ d.parabolicLie FW FV)
    (hY : Y ∈ d.unipLie FW FV) : ⁅X, Y⁆ ∈ d.unipLie FW FV := by
  have h1 := lie_mem_flagUnipLie hX.1 hY.1
  have h2 := lie_mem_flagUnipLie hX.2 hY.2
  rw [Ring.lie_def] at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- **Elements of `𝔲` are nilpotent** in `C(W) × C(V)`. -/
theorem isNilpotent_of_mem_unipLie (hX : X ∈ d.unipLie FW FV) : IsNilpotent X := by
  obtain ⟨n₁, h₁⟩ := isNilpotent_of_mem_flagUnipLie d.nondeg hX.1
  obtain ⟨n₂, h₂⟩ := isNilpotent_of_mem_flagUnipLie d.nondeg_QV hX.2
  refine ⟨max n₁ n₂, Prod.ext ?_ ?_⟩
  · rw [Prod.pow_fst, Prod.fst_zero, pow_eq_zero_of_le (le_max_left _ _) h₁]
  · rw [Prod.pow_snd, Prod.snd_zero, pow_eq_zero_of_le (le_max_right _ _) h₂]

/-- **`𝔭` is stable under conjugation by `P`.** -/
theorem conj_mem_parabolicLie {g : ↥d.G} (hg : g ∈ d.whittB FW FV)
    (hX : X ∈ d.parabolicLie FW FV) :
    ((g : d.ambientˣ) : d.ambient) * X * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈
      d.parabolicLie FW FV :=
  ⟨conj_mem_flagStabLie hg.1 hX.1, conj_mem_flagStabLie hg.2 hX.2⟩

/-- **`𝔲` is stable under conjugation by `P`.** -/
theorem conj_mem_unipLie {g : ↥d.G} (hg : g ∈ d.whittB FW FV) (hX : X ∈ d.unipLie FW FV) :
    ((g : d.ambientˣ) : d.ambient) * X * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈ d.unipLie FW FV :=
  ⟨conj_mem_flagUnipLie hg.1 hX.1, conj_mem_flagUnipLie hg.2 hX.2⟩

/-- For empty flags, `𝔭 = 𝔤`. -/
theorem parabolicLie_of_len_eq_zero (hW : FW.len = 0) (hV : FV.len = 0) :
    d.parabolicLie FW FV = d.lie := by
  ext X
  change X.1 ∈ flagStabLie d.QW FW ∧ X.2 ∈ flagStabLie d.QV FV ↔ X.1 ∈ gspin d.QW ∧ X.2 ∈ gspin d.QV
  rw [flagStabLie_of_len_eq_zero hW, flagStabLie_of_len_eq_zero hV]

/-- For empty flags, `𝔲 = 0`. -/
theorem unipLie_of_len_eq_zero (hW : FW.len = 0) (hV : FV.len = 0) : d.unipLie FW FV = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  rw [LieSubalgebra.mem_bot]
  have h1 : X.1 ∈ (⊥ : LieSubalgebra K _) := flagUnipLie_of_len_eq_zero d.nondeg hW ▸ hX.1
  have h2 : X.2 ∈ (⊥ : LieSubalgebra K _) := flagUnipLie_of_len_eq_zero d.nondeg_QV hV ▸ hX.2
  rw [LieSubalgebra.mem_bot] at h1 h2
  exact Prod.ext h1 h2

/-- `φ(X) ∈ 𝔭_V` for `X ∈ gspin(W)` (`φ : C(W) → C(V)`): `ad φ(X)` kills `Z = Wᗮ`, which contains
the flag `Z_•` (`map_even_commute_ι`). -/
theorem map_inl_mem_flagStabLie {X : CliffordAlgebra d.QW} (hX : X ∈ gspin d.QW) :
    CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X ∈ flagStabLie d.QV d.flag := by
  have hφ := map_mem_gspin_of_isNondeg (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg hX
  refine mem_flagStabLie_iff_sub.2 ⟨hφ, fun i v hv => ?_⟩
  have hv1 : v.1 = 0 := (d.span_flag_le _ hv).1
  have hu : ∀ w, QuadraticMap.polar d.QV (QuadraticMap.Isometry.inl d.QW d.QZ w) v = 0 := by
    intro w
    obtain ⟨v₁, v₂⟩ := v
    obtain rfl : v₁ = 0 := hv1
    simp
  have hz := map_even_commute_ι (QuadraticMap.Isometry.inl d.QW d.QZ)
    (by rw [← even_toSubmodule]; exact hX.1) hu
  have h0 : adV d.QV (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X) v = 0 := by
    apply ι_injective d.QV
    rw [ι_adV hφ, hz, sub_self, map_zero]
  rw [h0]
  exact zero_mem _

end ParabolicLie

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace FlagLeviDatum

variable (L : d.FlagLeviDatum)

/-- **`𝔩 ⊆ 𝔭`.** -/
theorem lie_le_parabolicLie : L.lie ≤ d.parabolicLie L.FW L.FV :=
  fun _ hX => ⟨L.hsW.flagLeviLie_le_flagStabLie hX.1, L.hsV.flagLeviLie_le_flagStabLie hX.2⟩

/-- **`𝔩 ∩ 𝔲 = 0`.** -/
theorem lie_inf_unipLie : L.lie ⊓ d.unipLie L.FW L.FV = ⊥ := by
  rw [eq_bot_iff]
  rintro X ⟨hL, hU⟩
  rw [LieSubalgebra.mem_bot]
  have h1 : X.1 ∈ flagLeviLie d.QW L.bW L.wtW ⊓ flagUnipLie d.QW L.FW := ⟨hL.1, hU.1⟩
  have h2 : X.2 ∈ flagLeviLie d.QV L.bV L.wtV ⊓ flagUnipLie d.QV L.FV := ⟨hL.2, hU.2⟩
  rw [L.hsW.flagLeviLie_inf_flagUnipLie d.nondeg, LieSubalgebra.mem_bot] at h1
  rw [L.hsV.flagLeviLie_inf_flagUnipLie d.nondeg_QV, LieSubalgebra.mem_bot] at h2
  exact Prod.ext h1 h2

/-- `𝔲` is stable under conjugation by `M`. -/
theorem conj_mem_unipLie {g : ↥d.G} (hg : g ∈ L.M) {X : d.ambient}
    (hX : X ∈ d.unipLie L.FW L.FV) :
    ((g : d.ambientˣ) : d.ambient) * X * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈
      d.unipLie L.FW L.FV :=
  GGPData.conj_mem_unipLie (L.isLevi.le hg) hX

/-- **The image of `𝔤̃` lies in `𝔩`**, direct Levi embedding: for isometric embeddings
`jW : d'.W → W`, `jV : d'.V → V` and a flag Levi datum whose weight-zero spaces are `im jW`,
`im jV` (`exists_flagLeviDatum_wtSpan_zero`), `(C(jW) Y_W, C(jV) Y_V) ∈ 𝔩` for `Y ∈ 𝔤̃`. -/
theorem pairMap_mem_lie {d' : GGPData F} (jW : d'.QW →qᵢ d.QW) (jV : d'.QV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap) {Y : d'.ambient}
    (hY : Y ∈ d'.lie) :
    ((CliffordAlgebra.map jW Y.1, CliffordAlgebra.map jV Y.2) : d.ambient) ∈ L.lie :=
  ⟨map_mem_flagLeviLie jW d'.nondeg L.bW L.wtW L.hsW.orth hW0 hY.1,
    map_mem_flagLeviLie jV d'.nondeg_QV L.bV L.wtV L.hsV.orth hV0 hY.2⟩

/-- **The image of `𝔤̃` lies in `𝔩`**, swapped Levi embedding (`jW : d'.V → W`, `jV : d'.W → V`). -/
theorem pairMap_mem_lie_swap {d' : GGPData F} (jW : d'.QV →qᵢ d.QW) (jV : d'.QW →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap) {Y : d'.ambient}
    (hY : Y ∈ d'.lie) :
    ((CliffordAlgebra.map jW Y.2, CliffordAlgebra.map jV Y.1) : d.ambient) ∈ L.lie :=
  ⟨map_mem_flagLeviLie jW d'.nondeg_QV L.bW L.wtW L.hsW.orth hW0 hY.2,
    map_mem_flagLeviLie jV d'.nondeg L.bV L.wtV L.hsV.orth hV0 hY.1⟩

/-- **The image of `𝔤̃` meets `𝔲` only in `0`**, direct Levi embedding (`𝔩 ∩ 𝔲 = 0` and the
injectivity of `C(jW) × C(jV)`). -/
theorem pairMap_mem_unipLie_iff {d' : GGPData F} (jW : d'.QW →qᵢ d.QW) (jV : d'.QV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap) {Y : d'.ambient}
    (hY : Y ∈ d'.lie) :
    ((CliffordAlgebra.map jW Y.1, CliffordAlgebra.map jV Y.2) : d.ambient) ∈
      d.unipLie L.FW L.FV ↔ Y = 0 := by
  refine ⟨fun h => ?_, fun h => by
    subst h
    rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]
    exact (d.unipLie L.FW L.FV).zero_mem⟩
  have h0 : ((CliffordAlgebra.map jW Y.1, CliffordAlgebra.map jV Y.2) : d.ambient) ∈
      L.lie ⊓ d.unipLie L.FW L.FV := ⟨L.pairMap_mem_lie jW jV hW0 hV0 hY, h⟩
  rw [L.lie_inf_unipLie, LieSubalgebra.mem_bot, Prod.mk_eq_zero] at h0
  refine Prod.ext ?_ ?_
  · exact map_injective_of_injective jW (injective_of_isNondeg jW d'.nondeg)
      (by rw [h0.1, Prod.fst_zero, map_zero])
  · exact map_injective_of_injective jV (injective_of_isNondeg jV d'.nondeg_QV)
      (by rw [h0.2, Prod.snd_zero, map_zero])

end FlagLeviDatum

end GGPData

end GSpinGGP
