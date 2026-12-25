/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.EquivWittCancel
import GSpinGGP.GGP.LeviGammaConj
import TauCeti.LinearAlgebra.Charpoly.Semisimple

/-!
# Finiteness of flag-Levi conjugacy classes in a single `GSpin(V)` factor

For a nondegenerate quadratic space `(V, Q)` over a field `K` of characteristic `0`, a flag
splitting `(b, wt)` with Levi subgroup `M = flagLevi b wt ≤ GSpin(V)`, and a semisimple element
`x ∈ GSpin(V)`, the set `X^M(x) = relConjClasses M ⊤ x` of `M`-conjugacy classes of elements of
`M` conjugate to `x` in `GSpin(V)` is finite (`finite_relConjClasses_flagLevi`).

This is used implicitly in the induced-character sums of Beuzart-Plessis (Astérisque 418, §3.4
(3.4.2), p. 70) and Waldspurger (arXiv:0904.0314, §2.3 (1), p. 14).  Over an arbitrary field of
characteristic `0`, finiteness follows from partitioning by the characteristic polynomials on the
positive weight spaces, applying contragredient duality on negative weight spaces and equivariant
Witt cancellation (`exists_isometryEquiv_intertwine_of_prod`) on the weight-zero space, and then
passing from `O(V)` to `M ≤ GSpin(V)` via `finite_conjClasses_of_isometry_conj`.
-/

noncomputable section

open Module CliffordAlgebra Polynomial

namespace GSpinGGP

section OneFactorFinite

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V}

omit [CharZero K] in
private theorem finite_monic_dvd {P : K[X]} (hP : P ≠ 0) :
    {d : K[X] | d.Monic ∧ d ∣ P}.Finite := by
  classical
  set S : Finset (Multiset K[X]) :=
    (UniqueFactorizationMonoid.normalizedFactors P).powerset.toFinset
  refine (S.finite_toSet.image Multiset.prod).subset ?_
  rintro d ⟨hd_mon, q, hq⟩
  have hd0 : d ≠ 0 := hd_mon.ne_zero
  have hq0 : q ≠ 0 := fun h => hP (by rw [hq, h, mul_zero])
  have hle : UniqueFactorizationMonoid.normalizedFactors d ≤
      UniqueFactorizationMonoid.normalizedFactors P := by
    rw [hq, UniqueFactorizationMonoid.normalizedFactors_mul hd0 hq0]
    exact Multiset.le_add_right _ _
  refine ⟨UniqueFactorizationMonoid.normalizedFactors d, ?_, ?_⟩
  · exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 (Multiset.mem_powerset.2 hle))
  · rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hd0, hd_mon.normalize_eq_self]

omit [CharZero K] [FiniteDimensional K V] in
private theorem wtProj_mem_wtSpan {ι : Type*} (b : Basis ι K V) (wt : ι → ℤ)
    (w : ℤ) (v : V) : wtProj b wt w v ∈ wtSpan b wt w :=
  isHomog_iff_mem_wtSpan.1 fun i hi => by rw [repr_wtProj, ite_eq_right hi]

omit [CharZero K] [FiniteDimensional K V] in
private theorem wtProj_idem {ι : Type*} (b : Basis ι K V) (wt : ι → ℤ)
    (w : ℤ) (v : V) : wtProj b wt w (wtProj b wt w v) = wtProj b wt w v := by
  rw [wtProj_apply_of_mem_wtSpan (wtProj_mem_wtSpan b wt w v), ite_eq_left rfl]

omit [FiniteDimensional K V] in
private theorem polarBilin_wtSpan_eq_zero {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι]
    {b : Basis ι K V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt) {w₁ w₂ : ℤ} (h : w₁ + w₂ ≠ 0)
    {u v : V} (hu : u ∈ wtSpan b wt w₁) (hv : v ∈ wtSpan b wt w₂) : Q.polarBilin u v = 0 := by
  rw [QuadraticMap.polarBilin_apply_apply, polar_eq_two_mul_bform,
    bform_eq_zero_of_mem_wtSpan hs.orth hu hv h, mul_zero]

omit [FiniteDimensional K V] in
private theorem mapsTo_wtSpan_of_mem_flagLevi {ι : Type*} {b : Basis ι K V}
    {wt : ι → ℤ} {m : GSpin Q} (hm : m ∈ flagLevi (Q := Q) b wt) (w : ℤ) :
    ∀ v ∈ wtSpan b wt w, (specP Q m : Module.End K V) v ∈ wtSpan b wt w := by
  intro v hv
  rw [← isHomog_iff_mem_wtSpan, isHomog_iff_wtProj]
  have h := LinearMap.congr_fun (hm w) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
  change wtProj b wt w (specP Q m v) = specP Q m v
  rw [← h, wtProj_apply_of_mem_wtSpan hv, ite_eq_left rfl]

omit [FiniteDimensional K V] in
private theorem mapsTo_ker_wtProj_of_mem_flagLevi {ι : Type*} {b : Basis ι K V}
    {wt : ι → ℤ} {m : GSpin Q} (hm : m ∈ flagLevi (Q := Q) b wt) (w : ℤ) :
    ∀ v ∈ LinearMap.ker (wtProj b wt w),
      (specP Q m : Module.End K V) v ∈ LinearMap.ker (wtProj b wt w) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  have h := LinearMap.congr_fun (hm w) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hv, map_zero] at h
  exact h.symm

omit [FiniteDimensional K V] in
private def specPRestrictIsom {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (m : ↥(flagLevi (Q := Q) b wt)) (U : Submodule K V)
    (hU : ∀ k ∈ flagLevi (Q := Q) b wt, ∀ v ∈ U, (specP Q k : Module.End K V) v ∈ U) :
    (Q.restrict U).IsometryEquiv (Q.restrict U) :=
  let mIsom : Q.IsometryEquiv Q := { toLinearEquiv := specP Q m.val, map_app' := specP_isometry _ }
  restrictIsometryEquiv mIsom (hU m.val m.property) fun v hv => by
    have hinv : mIsom.symm v = specP Q m.val⁻¹ v :=
      (specP Q m.val).injective (by
        change mIsom (mIsom.symm v) = specP Q m.val (specP Q m.val⁻¹ v)
        rw [mIsom.apply_symm_apply, specP_inv_apply_apply])
    rw [hinv]
    exact hU m.val⁻¹ ((flagLevi (Q := Q) b wt).inv_mem m.property) v hv

omit [FiniteDimensional K V] in
private lemma isSemisimple_specPRestrictIsom {ι : Type*} [Fintype ι] {b : Basis ι K V}
    {wt : ι → ℤ} (m : ↥(flagLevi (Q := Q) b wt)) (U : Submodule K V)
    (hU : ∀ k ∈ flagLevi (Q := Q) b wt, ∀ v ∈ U, (specP Q k : Module.End K V) v ∈ U)
    (hm_ss : Module.End.IsSemisimple (specP Q m.val : Module.End K V)) :
    Module.End.IsSemisimple (specPRestrictIsom m U hU).toLinearEquiv.toLinearMap := by
  have h : (specPRestrictIsom m U hU).toLinearEquiv.toLinearMap =
      (specP Q m.val : Module.End K V).restrict (hU m.val m.property) :=
    LinearMap.ext fun _ => rfl
  rw [h]
  exact hm_ss.restrict (hU m.val m.property)

omit [CharZero K] [FiniteDimensional K V] in
private theorem isCompl_ker_wtProj_wtSpan_zero {ι : Type*} (b : Basis ι K V) (wt : ι → ℤ) :
    IsCompl (LinearMap.ker (wtProj b wt 0)) (wtSpan b wt 0) := by
  refine ⟨Submodule.disjoint_def.2 fun v hvH hv0 => ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · have h1 : wtProj b wt 0 v = 0 := hvH
    have h2 : wtProj b wt 0 v = v := by rw [wtProj_apply_of_mem_wtSpan hv0, ite_eq_left rfl]
    exact h2.symm.trans h1
  · refine Submodule.mem_sup.2 ⟨v - wtProj b wt 0 v, ?_, wtProj b wt 0 v,
      wtProj_mem_wtSpan b wt 0 v, sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, wtProj_idem, sub_self]

omit [FiniteDimensional K V] in
private theorem polar_ker_wtProj_wtSpan_zero {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι]
    {b : Basis ι K V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt) :
    ∀ a ∈ LinearMap.ker (wtProj b wt 0), ∀ c ∈ wtSpan b wt 0, QuadraticMap.polar Q a c = 0 := by
  classical
  intro a ha c hc
  change Q.polarBilin a c = 0
  rw [← sum_wtProj_eq_self (b := b) (wt := wt) a, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases hw : w = 0
  · subst hw; rw [show wtProj b wt 0 a = 0 from ha, map_zero, LinearMap.zero_apply]
  · exact polarBilin_wtSpan_eq_zero hs (by omega) (wtProj_mem_wtSpan b wt w a) hc

omit [FiniteDimensional K V] in
private def splitZeroIsom {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι]
    {b : Basis ι K V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt) :
    Q.IsometryEquiv
      ((Q.restrict (LinearMap.ker (wtProj b wt 0))).prod (Q.restrict (wtSpan b wt 0))) :=
  (QuadraticMap.IsometryEquiv.prodRestrictOfIsCompl Q
    (isCompl_ker_wtProj_wtSpan_zero b wt) (polar_ker_wtProj_wtSpan_zero hs)).symm

omit [FiniteDimensional K V] in
private theorem polarBilin_wtSpan_nondeg (hQ : IsNondeg Q) {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt)
    (w : ℤ) (u : wtSpan b wt w) (hu : ∀ v : wtSpan b wt (-w), Q.polarBilin u.val v.val = 0) :
    u = 0 := by
  apply Subtype.ext
  have hall : ∀ j : ι, Q.polarBilin u.val (b j) = 0 := fun j => by
    by_cases hj : wt j = -w
    · exact hu ⟨b j, hj ▸ basis_mem_wtSpan j⟩
    · exact polarBilin_wtSpan_eq_zero hs (by omega) u.property (basis_mem_wtSpan j)
  refine (isNondeg_iff Q).1 hQ u.val fun y => ?_
  have hpol : Q.polarBilin u.val y = 0 := by
    rw [← b.sum_repr y, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hall j, smul_zero]
  have h2 : (2 : K) * bform Q u.val y = 0 := by
    rw [← polar_eq_two_mul_bform]; exact hpol
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

omit [FiniteDimensional K V] in
private lemma polarBilin_specP_field (g : GSpin Q) (u v : V) :
    Q.polarBilin (specP Q g u) (specP Q g v) = Q.polarBilin u v := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply]
  simp only [QuadraticMap.polar, ← map_add, specP_isometry]

omit [FiniteDimensional K V] in
/-- Assemble a family of weight-space equivalences `ew` for `w ≠ 0` into an isometry of
`H = ker (wtProj 0)`. -/
private theorem exists_offZero_isometry_of_family
    {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    {m₀ m : ↥(flagLevi (Q := Q) b wt)}
    (ew : ∀ w : ℤ, wtSpan b wt w ≃ₗ[K] wtSpan b wt w)
    (hew_int : ∀ (w : ℤ) (u : wtSpan b wt w), w ≠ 0 →
      (ew w ⟨specP Q m₀.val u.val,
          mapsTo_wtSpan_of_mem_flagLevi m₀.property w u.val u.property⟩).val =
        specP Q m.val (ew w u).val)
    (hew_pair : ∀ (w₁ w₂ : ℤ) (u : wtSpan b wt w₁) (v : wtSpan b wt w₂),
      w₁ ≠ 0 → w₂ ≠ 0 → Q.polarBilin (ew w₁ u).val (ew w₂ v).val = Q.polarBilin u.val v.val) :
    ∃ eH : (Q.restrict (LinearMap.ker (wtProj b wt 0))).IsometryEquiv
        (Q.restrict (LinearMap.ker (wtProj b wt 0))),
      (∀ (w : ℤ), w ≠ 0 → ∀ h : LinearMap.ker (wtProj b wt 0),
        h.val ∈ wtSpan b wt w → (eH h).val ∈ wtSpan b wt w) ∧
      ∀ h : LinearMap.ker (wtProj b wt 0),
        (eH (specPRestrictIsom m₀ _ (fun _ hk => mapsTo_ker_wtProj_of_mem_flagLevi hk 0) h)).val =
          specP Q m.val (eH h).val := by
  classical
  -- Step 1: Decompose `H = ⨁_{w ≠ 0} wtSpan b wt w` and assemble block-diagonal maps `mkSum`.
  set H : Submodule K V := LinearMap.ker (wtProj b wt 0)
  set W : Finset ℤ := (Finset.univ.image wt).erase 0
  have hsumH : ∀ h : H, ∑ w ∈ W, wtProj b wt w h.val = h.val := fun h => by
    have h0 : wtProj b wt 0 h.val = 0 := h.property
    have hall := sum_wtProj_eq_self (b := b) (wt := wt) h.val
    by_cases hmem : (0 : ℤ) ∈ Finset.univ.image wt
    · rw [← Finset.add_sum_erase _ _ hmem, h0, zero_add] at hall; exact hall
    · dsimp only [W]; rwa [Finset.erase_eq_of_notMem hmem]
  have hmemH : ∀ (f : ∀ w : ℤ, wtSpan b wt w →ₗ[K] wtSpan b wt w) (h : H),
      ∑ w ∈ W, (f w ⟨wtProj b wt w h.val, wtProj_mem_wtSpan b wt w h.val⟩).val ∈ H := by
    intro f h
    rw [LinearMap.mem_ker, map_sum]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [wtProj_apply_of_mem_wtSpan (f w _).property, ite_eq_right (Finset.mem_erase.1 hw).1]
  have hwtProj_sum : ∀ (f : ∀ w : ℤ, wtSpan b wt w →ₗ[K] wtSpan b wt w) (h : H) (u : ℤ),
      u ∈ W → wtProj b wt u
        (∑ w ∈ W, (f w ⟨wtProj b wt w h.val, wtProj_mem_wtSpan b wt w h.val⟩).val) =
        (f u ⟨wtProj b wt u h.val, wtProj_mem_wtSpan b wt u h.val⟩).val := by
    intro f h u hu
    rw [map_sum, Finset.sum_eq_single u]
    · rw [wtProj_apply_of_mem_wtSpan (f u _).property, ite_eq_left rfl]
    · intro w _ hwu; rw [wtProj_apply_of_mem_wtSpan (f w _).property, ite_eq_right hwu]
    · intro hnu; exact absurd hu hnu
  let wtCodProj (w : ℤ) : V →ₗ[K] wtSpan b wt w :=
    (wtProj b wt w).codRestrict (wtSpan b wt w) (wtProj_mem_wtSpan b wt w)
  let mkSum (f : ∀ w : ℤ, wtSpan b wt w →ₗ[K] wtSpan b wt w) : H →ₗ[K] H :=
    ((∑ w ∈ W, (wtSpan b wt w).subtype ∘ₗ f w ∘ₗ wtCodProj w).comp H.subtype).codRestrict H
      fun h => by
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, Submodule.coe_subtype, wtCodProj]
        exact hmemH f h
  have hmkSum_val : ∀ (f : ∀ w : ℤ, wtSpan b wt w →ₗ[K] wtSpan b wt w) (h : H),
      (mkSum f h).val =
        ∑ w ∈ W, (f w ⟨wtProj b wt w h.val, wtProj_mem_wtSpan b wt w h.val⟩).val :=
    fun f h => by simp [mkSum, wtCodProj]; rfl
  -- Step 2: Check `fH` and `fH_inv` are inverse linear maps preserving `Q`.
  let fH := mkSum fun w => (ew w).toLinearMap
  let fH_inv := mkSum fun w => (ew w).symm.toLinearMap
  let eH : (Q.restrict H).IsometryEquiv (Q.restrict H) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap fH fH_inv
        (LinearMap.ext fun h => Subtype.ext (by
          change (fH (fH_inv h)).val = h.val
          rw [hmkSum_val]
          conv_rhs => rw [← hsumH h]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hp : wtProj b wt w (fH_inv h).val =
              ((ew w).symm ⟨wtProj b wt w h.val, wtProj_mem_wtSpan b wt w h.val⟩).val := by
            rw [hmkSum_val]
            exact hwtProj_sum (fun u => (ew u).symm.toLinearMap) h w hw
          have heq : (⟨wtProj b wt w (fH_inv h).val, wtProj_mem_wtSpan b wt w (fH_inv h).val⟩ :
              wtSpan b wt w) = (ew w).symm ⟨wtProj b wt w h.val, wtProj_mem_wtSpan b wt w h.val⟩ :=
            Subtype.ext hp
          simp only [LinearEquiv.coe_toLinearMap]
          rw [heq, LinearEquiv.apply_symm_apply]))
        (LinearMap.ext fun h => Subtype.ext (by
          change (fH_inv (fH h)).val = h.val
          rw [hmkSum_val]
          conv_rhs => rw [← hsumH h]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hp : wtProj b wt w (fH h).val =
              (ew w ⟨wtProj b wt w h.val, wtProj_mem_wtSpan b wt w h.val⟩).val := by
            rw [hmkSum_val]
            exact hwtProj_sum (fun u => (ew u).toLinearMap) h w hw
          have heq : (⟨wtProj b wt w (fH h).val, wtProj_mem_wtSpan b wt w (fH h).val⟩ :
              wtSpan b wt w) = ew w ⟨wtProj b wt w h.val, wtProj_mem_wtSpan b wt w h.val⟩ :=
            Subtype.ext hp
          simp only [LinearEquiv.coe_toLinearMap]
          rw [heq, LinearEquiv.symm_apply_apply]))
      map_app' := fun h => by
        have hpol : Q.polarBilin (fH h).val (fH h).val = Q.polarBilin h.val h.val := by
          rw [hmkSum_val]
          conv_rhs => rw [← hsumH h]
          simp only [map_sum, LinearMap.sum_apply, LinearEquiv.coe_toLinearMap]
          refine Finset.sum_congr rfl fun w₁ hw₁ => Finset.sum_congr rfl fun w₂ hw₂ => ?_
          exact hew_pair w₂ w₁ _ _ (Finset.mem_erase.1 hw₂).1 (Finset.mem_erase.1 hw₁).1
        have h2 : (2 : K) * Q (fH h).val = (2 : K) * Q h.val := by
          have hq : ∀ v : V, Q.polarBilin v v = (2 : K) * Q v := fun v => by
            change QuadraticMap.polar Q v v = (2 : K) * Q v
            rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
          rw [← hq, ← hq, hpol]
        exact mul_left_cancel₀ two_ne_zero h2 }
  -- Step 3: Verify weight-space preservation and intertwining with `specP Q m₀`, `specP Q m`.
  refine ⟨eH, fun w _ h hh => ?_, fun h => ?_⟩
  · change (fH h).val ∈ wtSpan b wt w
    rw [hmkSum_val]
    refine Submodule.sum_mem _ fun u _ => ?_
    by_cases huw : u = w
    · subst huw; exact (ew u _).property
    · have h0 : (⟨wtProj b wt u h.val, wtProj_mem_wtSpan b wt u h.val⟩ : wtSpan b wt u) = 0 :=
        Subtype.ext (by
          change wtProj b wt u h.val = 0
          rw [wtProj_apply_of_mem_wtSpan hh, ite_eq_right (Ne.symm huw)])
      rw [h0, map_zero, Submodule.coe_zero]
      exact Submodule.zero_mem _
  · change (fH (specPRestrictIsom m₀ _
        (fun _ hk => mapsTo_ker_wtProj_of_mem_flagLevi hk 0) h)).val =
      specP Q m.val (fH h).val
    rw [hmkSum_val, hmkSum_val, map_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hcomm := LinearMap.congr_fun (m₀.property w) h.val
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcomm
    have hsub : (⟨wtProj b wt w (specP Q m₀.val h.val),
        wtProj_mem_wtSpan b wt w (specP Q m₀.val h.val)⟩ : wtSpan b wt w) =
        ⟨specP Q m₀.val (wtProj b wt w h.val),
          mapsTo_wtSpan_of_mem_flagLevi m₀.property w _ (wtProj_mem_wtSpan b wt w h.val)⟩ :=
      Subtype.ext hcomm.symm
    change (ew w ⟨wtProj b wt w (specP Q m₀.val h.val), _⟩).val =
      specP Q m.val (ew w ⟨wtProj b wt w h.val, _⟩).val
    rw [hsub]
    exact hew_int w ⟨wtProj b wt w h.val, wtProj_mem_wtSpan b wt w h.val⟩ (Finset.mem_erase.1 hw).1

/-- Build the intertwining isometry on `H = ker (wtProj 0)` from equal characteristic polynomials
on positive weight spaces. -/
private theorem exists_offZero_isometry (hQ : IsNondeg Q) {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt)
    {m₀ m : ↥(flagLevi (Q := Q) b wt)}
    (hm₀_ss : Module.End.IsSemisimple (specP Q m₀.val : Module.End K V))
    (hm_ss : Module.End.IsSemisimple (specP Q m.val : Module.End K V))
    (hcp : ∀ w : ℤ, 0 < w →
      ((specP Q m₀.val : Module.End K V).restrict
        (mapsTo_wtSpan_of_mem_flagLevi m₀.property w)).charpoly =
      ((specP Q m.val : Module.End K V).restrict
        (mapsTo_wtSpan_of_mem_flagLevi m.property w)).charpoly) :
    ∃ eH : (Q.restrict (LinearMap.ker (wtProj b wt 0))).IsometryEquiv
        (Q.restrict (LinearMap.ker (wtProj b wt 0))),
      (∀ (w : ℤ), w ≠ 0 → ∀ h : LinearMap.ker (wtProj b wt 0),
        h.val ∈ wtSpan b wt w → (eH h).val ∈ wtSpan b wt w) ∧
      ∀ h : LinearMap.ker (wtProj b wt 0),
        (eH (specPRestrictIsom m₀ _ (fun _ hk => mapsTo_ker_wtProj_of_mem_flagLevi hk 0) h)).val =
          specP Q m.val (eH h).val := by
  classical
  -- Step 1: Conjugate `P(m₀)|_{V_w}` to `P(m)|_{V_w}` on positive weights `w > 0`.
  have hpos : ∀ (w : ℤ), 0 < w → ∃ φ : wtSpan b wt w ≃ₗ[K] wtSpan b wt w,
      ∀ u : wtSpan b wt w,
        (φ ⟨specP Q m₀.val u.val, mapsTo_wtSpan_of_mem_flagLevi m₀.property w u.val u.property⟩).val
          = specP Q m.val (φ u).val := by
    intro w hw
    have hs₀ := hm₀_ss.restrict (mapsTo_wtSpan_of_mem_flagLevi m₀.property w)
    have hs₁ := hm_ss.restrict (mapsTo_wtSpan_of_mem_flagLevi m.property w)
    obtain ⟨φ, hφ⟩ := (hs₀.exists_linearEquiv_comp_eq_iff_charpoly_eq hs₁).2 (hcp w hw)
    exact ⟨φ, fun u => congrArg Subtype.val (LinearMap.congr_fun hφ u)⟩
  choose φ hφ using hpos
  -- Step 2: Extend to negative weights `w < 0` via the contragredient pairing.
  have hneg : ∀ (w : ℤ) (hw : w < 0), ∃ ψ : wtSpan b wt w ≃ₗ[K] wtSpan b wt w,
      (∀ u : wtSpan b wt (-w), ∀ v : wtSpan b wt w,
        Q.polarBilin (φ (-w) (by omega) u).val (ψ v).val = Q.polarBilin u.val v.val) ∧
      (∀ v : wtSpan b wt w,
        (ψ ⟨specP Q m₀.val v.val, mapsTo_wtSpan_of_mem_flagLevi m₀.property w v.val v.property⟩).val
          = specP Q m.val (ψ v).val) := by
    intro w hw
    let B : wtSpan b wt (-w) →ₗ[K] wtSpan b wt w →ₗ[K] K :=
      Q.polarBilin.compl₁₂ (wtSpan b wt (-w)).subtype (wtSpan b wt w).subtype
    have hBl : ∀ u : wtSpan b wt (-w), (∀ v : wtSpan b wt w, B u v = 0) → u = 0 := fun u hu =>
      polarBilin_wtSpan_nondeg hQ hs (-w) u fun v =>
        hu ⟨v.val, by simpa [neg_neg] using v.property⟩
    have hBr : ∀ v : wtSpan b wt w, (∀ u : wtSpan b wt (-w), B u v = 0) → v = 0 := fun v hv =>
      polarBilin_wtSpan_nondeg hQ hs w v fun u => by
        rw [Q.isSymm_polarBilin.eq]; exact hv u
    let T₁ := (specPRestrictIsom m₀ (wtSpan b wt (-w))
      (fun _ hk => mapsTo_wtSpan_of_mem_flagLevi hk (-w))).toLinearEquiv
    let T₂ := (specPRestrictIsom m₀ (wtSpan b wt w)
      (fun _ hk => mapsTo_wtSpan_of_mem_flagLevi hk w)).toLinearEquiv
    let S₁ := (specPRestrictIsom m (wtSpan b wt (-w))
      (fun _ hk => mapsTo_wtSpan_of_mem_flagLevi hk (-w))).toLinearEquiv
    let S₂ := (specPRestrictIsom m (wtSpan b wt w)
      (fun _ hk => mapsTo_wtSpan_of_mem_flagLevi hk w)).toLinearEquiv
    obtain ⟨ψ, hBψ, hTψ⟩ := exists_dual_intertwine_of_nondegenerate_pairing (B := B) (B' := B)
      hBl hBr hBl hBr (φ (-w) (by omega)) T₁ T₂ S₁ S₂
      (fun u v => polarBilin_specP_field m₀.val u.val v.val)
      (fun u v => polarBilin_specP_field m.val u.val v.val)
      (fun u => Subtype.ext (hφ (-w) (by omega) u))
    exact ⟨ψ, hBψ, fun v => congrArg Subtype.val (hTψ v)⟩
  choose ψ hψ_pair hψ_int using hneg
  -- Step 3: Assemble `ew` across all nonzero weights via `exists_offZero_isometry_of_family`.
  let ew (w : ℤ) : wtSpan b wt w ≃ₗ[K] wtSpan b wt w :=
    if hw : 0 < w then φ w hw else if hw' : w < 0 then ψ w hw' else LinearEquiv.refl K _
  have hφ_congr : ∀ {a c : ℤ} (ha : 0 < a) (hc : 0 < c) (heq : a = c) (z : wtSpan b wt a),
      (φ a ha z).val = (φ c hc ⟨z.val, heq ▸ z.property⟩).val := by
    rintro a _ ha hc rfl z; rfl
  refine exists_offZero_isometry_of_family ew (fun w u hw => ?_) (fun w₁ w₂ u v hw₁ hw₂ => ?_)
  · dsimp only [ew]
    split_ifs with h1 h2
    · exact hφ w h1 u
    · exact hψ_int w h2 u
    · omega
  · by_cases hsum : w₁ + w₂ = 0
    · have hw₂eq : w₂ = -w₁ := by omega
      subst hw₂eq
      rcases lt_or_gt_of_ne hw₁ with hlt | hgt
      · have hpos' : 0 < -w₁ := by omega
        have he1 : ew w₁ u = ψ w₁ hlt u := by
          dsimp only [ew]; rw [dite_eq_right (by omega), dite_eq_left hlt]
        have he2 : ew (-w₁) v = φ (-w₁) hpos' v := by
          dsimp only [ew]; rw [dite_eq_left hpos']
        rw [he1, he2, Q.isSymm_polarBilin.eq, hψ_pair w₁ hlt v u, Q.isSymm_polarBilin.eq]
      · have hneg' : -w₁ < 0 := by omega
        have he1 : ew w₁ u = φ w₁ hgt u := by
          dsimp only [ew]; rw [dite_eq_left hgt]
        have he2 : ew (-w₁) v = ψ (-w₁) hneg' v := by
          dsimp only [ew]; rw [dite_eq_right (by omega), dite_eq_left hneg']
        rw [he1, he2]
        have := hψ_pair (-w₁) hneg' ⟨u.val, by rw [neg_neg]; exact u.property⟩ v
        rw [hφ_congr (by omega) hgt (neg_neg w₁)] at this
        exact this
    · rw [polarBilin_wtSpan_eq_zero hs hsum (ew w₁ u).property (ew w₂ v).property,
        polarBilin_wtSpan_eq_zero hs hsum u.property v.property]

/-- Given an orthogonal splitting `V ≃ H × V₀` preserved by `T₀, T ∈ O(V)` that are conjugate
on `V` and intertwined on `H` by `eH`, equivariant Witt cancellation yields `e₀` intertwining
`T₀|_{V₀}` and `T|_{V₀}`. -/
private theorem exists_zero_isometry_of_split
    {H V₀ : Submodule K V} (hQ_H : (Q.restrict H).Nondegenerate)
    (hQ_V₀ : (Q.restrict V₀).Nondegenerate)
    (ιHV : Q.IsometryEquiv ((Q.restrict H).prod (Q.restrict V₀)))
    (hι_symm : ∀ p : H × V₀, ιHV.symm p = p.1.val + p.2.val)
    {T₀ T : Q.IsometryEquiv Q}
    (TH₀ TH₁ : (Q.restrict H).IsometryEquiv (Q.restrict H))
    (T₁ T₂ : (Q.restrict V₀).IsometryEquiv (Q.restrict V₀))
    (hTH₀ : ∀ h : H, (TH₀ h).val = T₀ h.val)
    (hTH₁ : ∀ h : H, (TH₁ h).val = T h.val)
    (hT₁ : ∀ v : V₀, (T₁ v).val = T₀ v.val)
    (hT₂ : ∀ v : V₀, (T₂ v).val = T v.val)
    (hTH₀_ss : Module.End.IsSemisimple (TH₀.toLinearEquiv : Module.End K H))
    (hT₁_ss : Module.End.IsSemisimple (T₁.toLinearEquiv : Module.End K V₀))
    (hT₂_ss : Module.End.IsSemisimple (T₂.toLinearEquiv : Module.End K V₀))
    (E_conj : Q.IsometryEquiv Q) (hE_conj : ∀ v, E_conj (T₀ v) = T (E_conj v))
    (eH : (Q.restrict H).IsometryEquiv (Q.restrict H))
    (heH : ∀ h : H, eH (TH₀ h) = TH₁ (eH h)) :
    ∃ e₀ : (Q.restrict V₀).IsometryEquiv (Q.restrict V₀), ∀ v : V₀, e₀ (T₁ v) = T₂ (e₀ v) := by
  let E_prod : ((Q.restrict H).prod (Q.restrict V₀)).IsometryEquiv
      ((Q.restrict H).prod (Q.restrict V₀)) :=
    ιHV.symm.trans (E_conj.trans ιHV)
  have hE_prod_int : ∀ p : H × V₀,
      E_prod (TH₀ p.1, T₁ p.2) = (TH₁ (E_prod p).1, T₂ (E_prod p).2) := fun p => by
    apply ιHV.symm.injective
    change ιHV.symm (ιHV (E_conj (ιHV.symm (TH₀ p.1, T₁ p.2)))) =
      ιHV.symm (TH₁ (E_prod p).1, T₂ (E_prod p).2)
    rw [ιHV.symm_apply_apply, hι_symm, hι_symm, hTH₀, hT₁, hTH₁, hT₂, ← map_add, hE_conj,
      ← map_add]
    congr 1
    rw [← hι_symm, ← hι_symm]
    exact (ιHV.symm_apply_apply (E_conj (ιHV.symm p))).symm
  let E := E_prod.trans (eH.symm.prod (QuadraticMap.IsometryEquiv.refl (Q.restrict V₀)))
  have hE_int : ∀ p : H × V₀, E (TH₀ p.1, T₁ p.2) = (TH₀ (E p).1, T₂ (E p).2) := fun p => by
    have heH_symm : ∀ h : H, eH.symm (TH₁ h) = TH₀ (eH.symm h) := fun h => by
      apply eH.injective
      change eH (eH.symm (TH₁ h)) = eH (TH₀ (eH.symm h))
      rw [eH.apply_symm_apply, heH, eH.apply_symm_apply]
    have hEa : ∀ q : H × V₀, E q = (eH.symm (E_prod q).1, (E_prod q).2) := fun _ => rfl
    rw [hEa, hEa, hE_prod_int p, heH_symm]
  exact exists_isometryEquiv_intertwine_of_prod hQ_H hQ_V₀ hQ_V₀
    TH₀ T₁ T₂ hTH₀_ss hT₁_ss hT₂_ss E hE_int

/-- Given two elements `m₀, m ∈ flagLevi b wt` conjugate to the same semisimple `x ∈ GSpin(V)`
whose restrictions to every positive weight space have equal characteristic polynomials, there is
a weight-preserving isometry `e ∈ O(V)` conjugating `P(m₀)` to `P(m)`. -/
private theorem exists_weight_preserving_isometry_of_charpoly_eq (hQ : IsNondeg Q)
    {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (hs : IsFlagSplitting Fl b wt) {x : GSpin Q}
    (hx : Module.End.IsSemisimple (specP Q x : Module.End K V))
    {m₀ m : ↥(flagLevi (Q := Q) b wt)} {g₀ g : GSpin Q}
    (hg₀ : g₀ * x * g₀⁻¹ = m₀.val) (hg : g * x * g⁻¹ = m.val)
    (hcp : ∀ w : ℤ, 0 < w →
      ((specP Q m₀.val : Module.End K V).restrict
        (mapsTo_wtSpan_of_mem_flagLevi m₀.property w)).charpoly =
      ((specP Q m.val : Module.End K V).restrict
        (mapsTo_wtSpan_of_mem_flagLevi m.property w)).charpoly) :
    ∃ e : Q.IsometryEquiv Q,
      (∀ w : ℤ, (e.toLinearEquiv : Module.End K V) ∘ₗ wtProj b wt w =
        wtProj b wt w ∘ₗ (e.toLinearEquiv : Module.End K V)) ∧
      ∀ v, e (specP Q m₀.val v) = specP Q m.val (e v) := by
  -- Step 1: Obtain `eH` on `H = ker (wtProj 0)` and verify nondegeneracy of `H` and `V₀`.
  have hss_conj : ∀ {k y : GSpin Q}, k * x * k⁻¹ = y →
      Module.End.IsSemisimple (specP Q y : Module.End K V) := by
    intro k y hky
    refine (LinearEquiv.isSemisimple_iff (specP Q x : Module.End K V)
      (specP Q y : Module.End K V) (specP Q k) ?_).1 hx
    ext v
    change specP Q k (specP Q x v) = specP Q y (specP Q k v)
    rw [← hky, specP_mul_apply, specP_mul_apply, ← specP_mul_apply k⁻¹, inv_mul_cancel, map_one]
    rfl
  have hm₀_ss := hss_conj hg₀
  have hm_ss := hss_conj hg
  obtain ⟨eH, heH_wt, heH_int_val⟩ := exists_offZero_isometry hQ hs hm₀_ss hm_ss hcp
  let ιHV := splitZeroIsom hs
  have hQ_H : (Q.restrict (LinearMap.ker (wtProj b wt 0))).Nondegenerate :=
    (isNondeg_iff_nondegenerate _).1 <| isNondeg_comp_of_sup (U := ⊤)
      (fun u _ hu => (isNondeg_iff Q).1 hQ u fun y => hu y trivial)
      (isCompl_ker_wtProj_wtSpan_zero b wt).sup_eq_top
      fun a ha c hc =>
        (mul_eq_zero.1 (by
          rw [← polar_eq_two_mul_bform]
          exact polar_ker_wtProj_wtSpan_zero hs a ha c hc)).resolve_left two_ne_zero
  have hQ_V₀ : (Q.restrict (wtSpan b wt 0)).Nondegenerate :=
    (isNondeg_iff_nondegenerate _).1 (isNondeg_comp_wtSpan_zero hQ hs.orth)
  -- Step 2: Apply equivariant Witt cancellation on `V ≃ H × V₀` to obtain `e₀` on `V₀`.
  let T₀ : Q.IsometryEquiv Q :=
    { toLinearEquiv := specP Q m₀.val, map_app' := specP_isometry m₀.val }
  let T : Q.IsometryEquiv Q :=
    { toLinearEquiv := specP Q m.val, map_app' := specP_isometry m.val }
  let E_conj : Q.IsometryEquiv Q :=
    { toLinearEquiv := specP Q (g * g₀⁻¹), map_app' := specP_isometry (g * g₀⁻¹) }
  have hE_conj_int : ∀ v : V, E_conj (T₀ v) = T (E_conj v) := fun v => by
    change specP Q (g * g₀⁻¹) (specP Q m₀.val v) = specP Q m.val (specP Q (g * g₀⁻¹) v)
    rw [← specP_mul_apply, ← specP_mul_apply, ← hg₀, ← hg]
    have hgrp : g * g₀⁻¹ * (g₀ * x * g₀⁻¹) = g * x * g⁻¹ * (g * g₀⁻¹) := by group
    rw [hgrp]
  let TH₀ := specPRestrictIsom m₀ (LinearMap.ker (wtProj b wt 0))
    (fun _ hk => mapsTo_ker_wtProj_of_mem_flagLevi hk 0)
  let TH₁ := specPRestrictIsom m (LinearMap.ker (wtProj b wt 0))
    (fun _ hk => mapsTo_ker_wtProj_of_mem_flagLevi hk 0)
  let T₁ := specPRestrictIsom m₀ (wtSpan b wt 0)
    (fun _ hk => mapsTo_wtSpan_of_mem_flagLevi hk 0)
  let T₂ := specPRestrictIsom m (wtSpan b wt 0)
    (fun _ hk => mapsTo_wtSpan_of_mem_flagLevi hk 0)
  obtain ⟨e₀, he₀⟩ := exists_zero_isometry_of_split hQ_H hQ_V₀ ιHV (fun _ => rfl)
    TH₀ TH₁ T₁ T₂ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (isSemisimple_specPRestrictIsom m₀ _ _ hm₀_ss)
    (isSemisimple_specPRestrictIsom m₀ _ _ hm₀_ss)
    (isSemisimple_specPRestrictIsom m _ _ hm_ss)
    E_conj hE_conj_int eH (fun h => Subtype.ext (heH_int_val h))
  -- Step 3: Glue `eH` and `e₀` into a weight-preserving intertwining isometry `e ∈ O(V)`.
  let e : Q.IsometryEquiv Q := ιHV.trans ((eH.prod e₀).trans ιHV.symm)
  have he_app : ∀ v : V, e v = (eH (ιHV v).1).val + (e₀ (ιHV v).2).val := fun _ => rfl
  refine ⟨e, wtProj_comp_of_isHomog fun j => ?_, fun v => ?_⟩
  · rw [isHomog_iff_mem_wtSpan]
    by_cases hj : wt j = 0
    · have hbj : b j ∈ wtSpan b wt 0 := hj ▸ basis_mem_wtSpan j
      have hι : ιHV (b j) = (0, ⟨b j, hbj⟩) := ιHV.symm.injective (by
        change ιHV.symm (ιHV (b j)) = (0 : V) + b j
        rw [ιHV.symm_apply_apply, zero_add])
      change e (b j) ∈ wtSpan b wt (wt j)
      rw [he_app, hι, map_zero, Submodule.coe_zero, zero_add, hj]
      exact (e₀ ⟨b j, hbj⟩).property
    · have hbjH : b j ∈ LinearMap.ker (wtProj b wt 0) := by
        rw [LinearMap.mem_ker, wtProj_apply_of_mem_wtSpan (basis_mem_wtSpan j), ite_eq_right hj]
      have hι : ιHV (b j) = (⟨b j, hbjH⟩, 0) := ιHV.symm.injective (by
        change ιHV.symm (ιHV (b j)) = b j + (0 : V)
        rw [ιHV.symm_apply_apply, add_zero])
      change e (b j) ∈ wtSpan b wt (wt j)
      rw [he_app, hι, map_zero, Submodule.coe_zero, add_zero]
      exact heH_wt (wt j) hj ⟨b j, hbjH⟩ (basis_mem_wtSpan j)
  · have hι1 : ιHV (specP Q m₀.val v) = (TH₀ (ιHV v).1, T₁ (ιHV v).2) := by
      apply ιHV.symm.injective
      change ιHV.symm (ιHV (specP Q m₀.val v)) =
        specP Q m₀.val (ιHV v).1.val + specP Q m₀.val (ιHV v).2.val
      rw [ιHV.symm_apply_apply, ← map_add]
      congr 1
      exact (ιHV.symm_apply_apply v).symm
    rw [he_app, hι1, heH_int_val, congrArg Subtype.val (he₀ (ιHV v).2), he_app, map_add]
    rfl

/-- **Finiteness of `X^M(x)` in a single `GSpin(V)` factor**: for a semisimple `x ∈ GSpin(V)`
over a field of characteristic `0` and a flag splitting `(b, wt)`, there are only finitely many
`M`-conjugacy classes in `M ∩ GSpin(V)·x`, where `M = flagLevi b wt`.

Proof: for `m ∈ M` conjugate to `x`, the characteristic polynomial of `P(m)` on each positive
weight space `V_w` (`1 ≤ w ≤ len`) divides the fixed polynomial `charpoly(P(x))`, so only finitely
many tuples of characteristic polynomials occur.  Within one fibre, two elements have `GL(V_w)`-
conjugate restrictions on each `V_w` (`w > 0`, by semisimplicity and equal characteristic
polynomial), extending via contragredients to an isometry on `⨁_{w ≠ 0} V_w`, and then equivariant
Witt cancellation (`exists_isometryEquiv_intertwine_of_prod`) conjugates their restrictions on
`V_0` as well.  Conclude by `finite_conjClasses_of_isometry_conj` with `detMulLeft Q`. -/
theorem finite_relConjClasses_flagLevi (hQ : IsNondeg Q) {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (hs : IsFlagSplitting Fl b wt) {x : GSpin Q}
    (hx : Module.End.IsSemisimple (specP Q x : Module.End K V)) :
    (relConjClasses (flagLevi (Q := Q) b wt) ⊤ x).Finite := by
  classical
  set M := flagLevi (Q := Q) b wt
  set P : K[X] := (specP Q x : Module.End K V).charpoly
  set Wpos : Finset ℤ := (Finset.univ.image wt).filter (0 < ·)
  let resCP (m : ↥M) (w : ↥Wpos) : K[X] :=
    ((specP Q m.val : Module.End K V).restrict
      (mapsTo_wtSpan_of_mem_flagLevi m.property w.val)).charpoly
  -- Step 1: partition by the tuple of characteristic polynomials on positive weight spaces
  set DivSet : Set K[X] := {d : K[X] | d.Monic ∧ d ∣ P}
  have hDivFin : DivSet.Finite := finite_monic_dvd (LinearMap.charpoly_monic _).ne_zero
  set Φ : Set (↥Wpos → K[X]) := Set.pi Set.univ fun _ => DivSet
  have hΦFin : Φ.Finite := Set.Finite.pi fun _ => hDivFin
  let fibre (φ : ↥Wpos → K[X]) : Set (ConjClasses ↥M) :=
    {c | ∃ m : ↥M, ConjClasses.mk m = c ∧ (∀ w : ↥Wpos, resCP m w = φ w) ∧
      ∃ g : GSpin Q, g * x * g⁻¹ = m.val}
  have hsub : relConjClasses M ⊤ x ⊆ ⋃ φ ∈ Φ, fibre φ := by
    rintro c ⟨m, rfl, g, -, hgm⟩
    refine Set.mem_biUnion ?_ ⟨m, rfl, fun _ => rfl, g, hgm⟩
    intro w _
    refine ⟨LinearMap.charpoly_monic _, ?_⟩
    have hPeq : (specP Q m.val : Module.End K V).charpoly = P := by
      have hconj : (specP Q g).conj (specP Q x : Module.End K V) =
          (specP Q m.val : Module.End K V) := by
        ext v
        change specP Q g (specP Q x ((specP Q g).symm v)) = specP Q m.val v
        have hsymm : (specP Q g).symm v = specP Q g⁻¹ v := by
          apply (specP Q g).injective
          rw [LinearEquiv.apply_symm_apply, specP_inv_apply_apply]
        rw [hsymm, ← specP_mul_apply, ← specP_mul_apply, hgm]
      rw [← hconj, LinearEquiv.charpoly_conj]
    rw [← hPeq]
    exact ⟨_, LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (wtSpan b wt w.val)
      (specP Q m.val : Module.End K V) (mapsTo_wtSpan_of_mem_flagLevi m.property w.val)⟩
  refine (hΦFin.biUnion fun φ _ => ?_).subset hsub
  -- Step 2: finiteness of each fibre via equivariant Witt cancellation + lifting + scalar bound
  rcases (fibre φ).eq_empty_or_nonempty with hemp | ⟨_, m₀, rfl, hm₀_cp, g₀, hg₀⟩
  · rw [hemp]; exact Set.finite_empty
  have hcp_all : ∀ {m : ↥M}, (∀ w : ↥Wpos, resCP m w = φ w) → ∀ w : ℤ, 0 < w →
      ((specP Q m₀.val : Module.End K V).restrict
        (mapsTo_wtSpan_of_mem_flagLevi m₀.property w)).charpoly =
      ((specP Q m.val : Module.End K V).restrict
        (mapsTo_wtSpan_of_mem_flagLevi m.property w)).charpoly := by
    intro m hm_cp w hw
    by_cases hwmem : w ∈ Wpos
    · exact (hm₀_cp ⟨w, hwmem⟩).trans (hm_cp ⟨w, hwmem⟩).symm
    · have hbot : wtSpan b wt w = ⊥ := by
        by_contra hne
        obtain ⟨j, hj⟩ := exists_wt_eq_of_wtSpan_ne_bot hne
        exact hwmem (Finset.mem_filter.2 ⟨hj ▸ Finset.mem_image_of_mem wt (Finset.mem_univ j), hw⟩)
      have : Subsingleton (wtSpan b wt w) := by
        refine ⟨fun u v => Subtype.ext ?_⟩
        have hu : u.val = 0 := by rw [← Submodule.mem_bot (R := K), ← hbot]; exact u.property
        have hv : v.val = 0 := by rw [← Submodule.mem_bot (R := K), ← hbot]; exact v.property
        rw [hu, hv]
      congr 1; exact Subsingleton.elim _ _
  -- Step 3: conclude via `finite_conjClasses_of_isometry_conj` with `detMulLeft Q`.
  let Γ : Subgroup (V ≃ₗ[K] V) :=
    { carrier := {r | ∀ w, (r : Module.End K V) ∘ₗ wtProj b wt w = wtProj b wt w ∘ₗ r}
      mul_mem' := fun {r s} hr hs w => LinearMap.ext fun v => by
        have h1 := LinearMap.congr_fun (hr w) (s v)
        have h2 := LinearMap.congr_fun (hs w) v
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2 ⊢
        rw [mul_apply_eq_comp, mul_apply_eq_comp, h2, h1]
      one_mem' := fun w => by ext; simp
      inv_mem' := fun {r} hr w => LinearMap.ext fun v => by
        apply r.injective
        have h := LinearMap.congr_fun (hr w) (r⁻¹ v)
        have hr' : ∀ u, r (r⁻¹ u) = u := fun u => by rw [← mul_apply_eq_comp, mul_inv_cancel]; rfl
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h ⊢
        rw [hr']
        exact (h.trans (congrArg _ (hr' v))).symm }
  have hχx : ∀ {g y : GSpin Q}, g * x * g⁻¹ = y → detMulLeft Q y = detMulLeft Q x :=
    fun {g y} h => by rw [← h, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
  refine (finite_conjClasses_of_isometry_conj hQ (Γ := Γ) (M := M) (fun _ => Iff.rfl)
    (detMulLeft Q) (N := finrank K (CliffordAlgebra Q)) Module.finrank_pos
    (fun c => Units.ext (by simpa [detMulLeft] using det_mulLeft_mul_scalar (1 : GSpin Q) c))
    m₀ {m | (∀ w, resCP m w = φ w) ∧ ∃ g : GSpin Q, g * x * g⁻¹ = m.val}
    fun m ⟨hm_cp, g, hg⟩ => ?_).subset fun _ ⟨m, hm, hcp, g, hg⟩ => ⟨m, ⟨hcp, g, hg⟩, hm⟩
  obtain ⟨e, he_wt, he_int⟩ := exists_weight_preserving_isometry_of_charpoly_eq hQ hs hx hg₀ hg
    (hcp_all hm_cp)
  exact ⟨(hχx hg).trans (hχx hg₀).symm, e.toLinearEquiv, e.map_app, he_wt,
    LinearEquiv.ext fun v => he_int v⟩

end OneFactorFinite

end GSpinGGP
