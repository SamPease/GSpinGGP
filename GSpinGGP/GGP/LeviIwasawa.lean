/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.SpecialK
import GSpinGGP.GGP.WtSpan
import GSpinGGP.HarmonicAnalysis.HarishChandraXi

/-!
# Iwasawa pairs for Levi subgroups of flag stabilizers

For a flag Levi datum `L : d.FlagLeviDatum` and full isotropic flags `FW0, FV0` with
`d.whittB FW0 FV0 ≤ L.P`, this file constructs an `IwasawaPair ↥L.M` with minimal parabolic
`IM.P = (d.whittB FW0 FV0).subgroupOf L.M` and compact open subgroup
`IM.K = (d.specialStab SW SV).subgroupOf L.M` for special lattices `SW, SV` adapted to `L`
(`GGPData.FlagLeviDatum.exists_iwasawaPair_of_le`).

## Outline of the proof

1. **Siegel transvections in `GSpin(V)`** (`siegelGSpin`): for `u, v ∈ V` with `Q u = 0` and
   `bform Q u v = 0`, `1 + ι(u) ι(v)` lies in `GSpin(V)` with inverse `1 - ι(u) ι(v)` and acts by
   `w ↦ w + 2 b(v, w) u - 2 b(u, w) v - 2 Q(v) b(u, w) u`.  When `u` and `v` lie in weight spaces
   of a flag splitting with `w₁ ≥ 1` and `w₁ + w₂ ≥ 1`, this element lies in `flagStab F₀`.
2. **Flag containment from `flagStab F₀ ≤ flagStab F`** (`exists_isFull_flagStab_eq_sub_mem`):
   for a full flag `F₀` with splitting `(b₀, wt₀)`, a regular cocharacter in `flagStab F₀`
   splits every `flagStab F₀`-invariant subspace `Z` into weight spaces of `(b₀, wt₀)`.  The
   weight-`0` space of `F₀` is anisotropic, all nonzero weight spaces are lines, and the Siegel
   transvections force `Z` to be either a step of `F₀` or (when the weight-`0` space is `0`)
   the maximal isotropic subspace obtained from `F₀.top` by swapping the weight-`±1` lines.
   In the latter case swapping the weight-`±1` lines produces a full flag `F₀'` with
   `flagStab F₀' = flagStab F₀` (using `det_wtBlock_zero_eq_one` on the hyperbolic plane
   `span {e₁, f₁}`) such that every member of `F` is a member of `F₀'`.
3. **Unipotent inclusion and refined splitting**:
   * `flagUnip_le_flagStab_of_flagStab_le`: `flagUnip F ≤ flagStab F₀`.
   * `exists_flagSplitting_refining`: a splitting `(b', wt')` of `F₀'` whose basis vectors lie in
     weight spaces of `(b, wt)` and whose weight-`0` vectors lie in `wtSpan b wt 0`.
4. **Lattice compatibility and Levi Iwasawa decomposition**:
   * `SpecialLattice.mem_latticeStab_levi`: for `S` adapted to `(b, wt)`, `S.R` is preserved by
     `wtProj b wt w` (`SpecialLattice.exists_basis_R_eq`), so `p = m u ∈ P ∩ Stab(S.R)` forces
     `m, u ∈ Stab(S.R)`.
   * Combining `tits_iwasawa_specialStab` for `(b', wt')` with `L.U ≤ P₀` and
     `L.P ∩ K = (L.M ∩ K)(L.U ∩ K)` yields `L.M = (P₀ ∩ L.M)(K ∩ L.M)`.
-/

noncomputable section

open CliffordAlgebra Module

namespace GSpinGGP

/-! ## 1. Siegel transvections in `GSpin(V)` -/

section SiegelTransvection

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V}

/-- `ι(u) ι(v) + ι(v) ι(u) = 2 bform Q u v`. -/
theorem ι_mul_add_ι_mul_eq_two_bform (u v : V) :
    ι Q u * ι Q v + ι Q v * ι Q u = algebraMap K (CliffordAlgebra Q) (2 * bform Q u v) := by
  rw [ι_mul_ι_add_swap, polar_eq_two_mul_bform]

/-- If `bform Q u v = 0`, then `ι(u)` and `ι(v)` anticommute. -/
theorem ι_mul_eq_neg_ι_mul {u v : V} (huv : bform Q u v = 0) :
    ι Q u * ι Q v = -(ι Q v * ι Q u) := by
  have h := ι_mul_add_ι_mul_eq_two_bform (Q := Q) u v
  rw [huv, mul_zero, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- If `Q u = 0` and `bform Q u v = 0`, then `(ι(u) ι(v))² = 0`. -/
theorem ι_mul_ι_sq_eq_zero {u v : V} (hu : Q u = 0) (huv : bform Q u v = 0) :
    (ι Q u * ι Q v) * (ι Q u * ι Q v) = 0 := by
  have hanti := ι_mul_eq_neg_ι_mul (Q := Q) (bform_comm Q u v ▸ huv)
  calc (ι Q u * ι Q v) * (ι Q u * ι Q v)
      = ι Q u * (ι Q v * ι Q u) * ι Q v := by simp only [mul_assoc]
    _ = ι Q u * (-(ι Q u * ι Q v)) * ι Q v := by rw [hanti]
    _ = -((ι Q u * ι Q u) * ι Q v * ι Q v) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = 0 := by rw [ι_sq_scalar, hu, map_zero, zero_mul, zero_mul, neg_zero]

/-- Conjugation formula for `1 + ι(u) ι(v)` on `ι(w)` when `Q u = 0` and `bform Q u v = 0`. -/
theorem siegel_conj_ι {u v : V} (hu : Q u = 0) (huv : bform Q u v = 0) (w : V) :
    (1 + ι Q u * ι Q v) * ι Q w * (1 - ι Q u * ι Q v) =
      ι Q (w + (2 * bform Q v w) • u - (2 * bform Q u w) • v -
        (2 * Q v * bform Q u w) • u) := by
  have hu2 : ι Q u * ι Q u = 0 := by rw [ι_sq_scalar, hu, map_zero]
  have hvu : ι Q v * ι Q u = -(ι Q u * ι Q v) :=
    ι_mul_eq_neg_ι_mul (bform_comm Q u v ▸ huv)
  have hvw : ι Q v * ι Q w = algebraMap K _ (2 * bform Q v w) - ι Q w * ι Q v :=
    eq_sub_of_add_eq (ι_mul_add_ι_mul_eq_two_bform v w)
  have hwu : ι Q w * ι Q u = algebraMap K _ (2 * bform Q u w) - ι Q u * ι Q w := by
    rw [bform_comm Q u w]
    exact eq_sub_of_add_eq (ι_mul_add_ι_mul_eq_two_bform w u)
  have hcomm : ι Q u * ι Q v * ι Q w - ι Q w * (ι Q u * ι Q v) =
      (2 * bform Q v w) • ι Q u - (2 * bform Q u w) • ι Q v := by
    calc ι Q u * ι Q v * ι Q w - ι Q w * (ι Q u * ι Q v)
        = ι Q u * (ι Q v * ι Q w) - (ι Q w * ι Q u) * ι Q v := by simp only [mul_assoc]
      _ = ι Q u * (algebraMap K _ (2 * bform Q v w) - ι Q w * ι Q v) -
            (algebraMap K _ (2 * bform Q u w) - ι Q u * ι Q w) * ι Q v := by rw [hvw, hwu]
      _ = ι Q u * algebraMap K _ (2 * bform Q v w) - algebraMap K _ (2 * bform Q u w) * ι Q v := by
            noncomm_ring
      _ = (2 * bform Q v w) • ι Q u - (2 * bform Q u w) • ι Q v := by
            rw [← Algebra.commutes, Algebra.smul_def, Algebra.smul_def]
  have hquad : ι Q u * ι Q v * ι Q w * (ι Q u * ι Q v) =
      (2 * Q v * bform Q u w) • ι Q u := by
    have huwu : ι Q u * ι Q w * ι Q u = (2 * bform Q u w) • ι Q u := by
      calc ι Q u * ι Q w * ι Q u
          = ι Q u * (ι Q w * ι Q u) := by simp only [mul_assoc]
        _ = ι Q u * (algebraMap K _ (2 * bform Q u w) - ι Q u * ι Q w) := by rw [hwu]
        _ = ι Q u * algebraMap K _ (2 * bform Q u w) - (ι Q u * ι Q u) * ι Q w := by
              noncomm_ring
        _ = (2 * bform Q u w) • ι Q u := by
              rw [hu2, zero_mul, sub_zero, ← Algebra.commutes, Algebra.smul_def]
    calc ι Q u * ι Q v * ι Q w * (ι Q u * ι Q v)
        = ι Q u * (ι Q v * ι Q w) * ι Q u * ι Q v := by simp only [mul_assoc]
      _ = ι Q u * (algebraMap K _ (2 * bform Q v w) - ι Q w * ι Q v) * ι Q u * ι Q v := by
            rw [hvw]
      _ = algebraMap K _ (2 * bform Q v w) * (ι Q u * ι Q u) * ι Q v -
            ι Q u * ι Q w * (ι Q v * ι Q u) * ι Q v := by
            rw [mul_sub, sub_mul, sub_mul, ← Algebra.commutes]
            simp only [mul_assoc]
      _ = ι Q u * ι Q w * ι Q u * (ι Q v * ι Q v) := by
            rw [hu2, mul_zero, zero_mul, zero_sub, hvu]
            simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = (2 * bform Q u w) • ι Q u * algebraMap K _ (Q v) := by
            rw [huwu, ι_sq_scalar]
      _ = (2 * Q v * bform Q u w) • ι Q u := by
            rw [smul_mul_assoc, ← Algebra.commutes, ← Algebra.smul_def, smul_smul]
            congr 1; ring
  have hexp : (1 + ι Q u * ι Q v) * ι Q w * (1 - ι Q u * ι Q v) =
      ι Q w + (ι Q u * ι Q v * ι Q w - ι Q w * (ι Q u * ι Q v)) -
        ι Q u * ι Q v * ι Q w * (ι Q u * ι Q v) := by
    noncomm_ring
  rw [hexp, hcomm, hquad]
  simp only [map_sub, map_add, map_smul]
  abel

/-- **Siegel transvection `1 + ι(u) ι(v)` as an element of `GSpin(V)`**, when `Q u = 0` and
`bform Q u v = 0`. -/
def siegelGSpin (Q : QuadraticForm K V) {u v : V} (hu : Q u = 0) (huv : bform Q u v = 0) :
    GSpin Q :=
  let a : (CliffordAlgebra Q)ˣ :=
    { val := 1 + ι Q u * ι Q v
      inv := 1 - ι Q u * ι Q v
      val_inv := by
        have hsq := ι_mul_ι_sq_eq_zero (Q := Q) hu huv
        calc (1 + ι Q u * ι Q v) * (1 - ι Q u * ι Q v)
            = 1 - (ι Q u * ι Q v) * (ι Q u * ι Q v) := by noncomm_ring
          _ = 1 := by rw [hsq, sub_zero]
      inv_val := by
        have hsq := ι_mul_ι_sq_eq_zero (Q := Q) hu huv
        calc (1 - ι Q u * ι Q v) * (1 + ι Q u * ι Q v)
            = 1 - (ι Q u * ι Q v) * (ι Q u * ι Q v) := by noncomm_ring
          _ = 1 := by rw [hsq, sub_zero] }
  ⟨a, by
    refine ⟨?_, fun w => ?_, fun w => ?_⟩
    · change 1 + ι Q u * ι Q v ∈ even Q
      rw [← Subalgebra.mem_toSubmodule, even_toSubmodule]
      refine Submodule.add_mem _ (SetLike.one_mem_graded (evenOdd Q)) ?_
      have h1 : ι Q u ∈ evenOdd Q 1 := ι_mem_evenOdd_one Q u
      have h2 : ι Q v ∈ evenOdd Q 1 := ι_mem_evenOdd_one Q v
      have h12 := SetLike.mul_mem_graded h1 h2
      have h0 : (1 + 1 : ZMod 2) = 0 := by decide
      rwa [h0] at h12
    · exact ⟨_, (siegel_conj_ι hu huv w).symm⟩
    · have huv' : bform Q u (-v) = 0 := by rw [map_neg, huv, neg_zero]
      have h := siegel_conj_ι (Q := Q) hu huv' w
      refine ⟨w + (2 * bform Q (-v) w) • u - (2 * bform Q u w) • (-v) -
          (2 * Q (-v) * bform Q u w) • u, ?_⟩
      change _ = (1 - ι Q u * ι Q v) * ι Q w * (1 + ι Q u * ι Q v)
      simpa [map_neg, mul_neg, sub_eq_add_neg] using h.symm⟩

/-- Action of `siegelGSpin` on vectors via `specP`. -/
theorem specP_siegelGSpin {u v : V} (hu : Q u = 0) (huv : bform Q u v = 0) (w : V) :
    specP Q (siegelGSpin Q hu huv) w =
      w + (2 * bform Q v w) • u - (2 * bform Q u w) • v -
        (2 * Q v * bform Q u w) • u := by
  apply ι_injective Q
  rw [ι_specP]
  exact siegel_conj_ι hu huv w

/-- The inverse of `siegelGSpin Q hu huv` is `siegelGSpin Q hu (v := -v)`. -/
theorem siegelGSpin_inv {u v : V} (hu : Q u = 0) (huv : bform Q u v = 0) :
    (siegelGSpin Q hu huv)⁻¹ =
      siegelGSpin Q hu (show bform Q u (-v) = 0 by rw [map_neg, huv, neg_zero]) := by
  apply Subtype.ext
  apply Units.ext
  change 1 - ι Q u * ι Q v = 1 + ι Q u * ι Q (-v)
  rw [map_neg, mul_neg, sub_eq_add_neg]

/-- A Siegel transvection with `u ∈ wtSpan w₁` (`w₁ ≥ 1`) and `v ∈ wtSpan w₂` (`w₁ + w₂ ≥ 1`)
lies in `flagStab F₀`. -/
theorem siegelGSpin_mem_flagStab [FiniteDimensional K V] {F₀ : IsotropicFlag Q} {ι : Type*} [Fintype ι]
    {b₀ : Basis ι K V} {wt₀ : ι → ℤ} (hs₀ : IsFlagSplitting F₀ b₀ wt₀)
    {w₁ w₂ : ℤ} {u v : V} (hu_wt : u ∈ wtSpan b₀ wt₀ w₁) (hv_wt : v ∈ wtSpan b₀ wt₀ w₂)
    (hw₁ : 1 ≤ w₁) (hw₁₂ : 1 ≤ w₁ + w₂) (hu : Q u = 0) (huv : bform Q u v = 0) :
    siegelGSpin Q hu huv ∈ flagStab F₀ := by
  have hmaps : ∀ {v' : V} (hv'_wt : v' ∈ wtSpan b₀ wt₀ w₂) (huv' : bform Q u v' = 0),
      ∀ k : Fin (F₀.len + 1), ∀ x ∈ F₀.sub k,
        specP Q (siegelGSpin Q hu huv') x ∈ F₀.sub k := by
    intro v' hv'_wt huv' k x hx
    rw [specP_siegelGSpin]
    by_cases hk : (k : ℕ) = 0
    · rw [show k = 0 from Fin.ext hk, F₀.sub_zero, Submodule.mem_bot] at hx ⊢
      subst hx; simp
    · rw [F₀.sub_eq_flagWt] at hx ⊢
      set w : ℤ := (F₀.len : ℤ) + 1 - k
      have hw1 : 1 ≤ w := by have := k.isLt; omega
      have hux : bform Q u x = 0 := by
        rw [← b₀.sum_repr x, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, smul_eq_mul]
        by_cases hj : wt₀ j < w
        · rw [hs₀.repr_eq_zero w x hx j hj, zero_mul]
        · rw [bform_eq_zero_of_mem_wtSpan hs₀.orth hu_wt (basis_mem_wtSpan j) (by omega), mul_zero]
      rw [hux, mul_zero, zero_smul, sub_zero, mul_zero, zero_smul, sub_zero]
      by_cases hvx : bform Q v' x = 0
      · rw [hvx, mul_zero, zero_smul, add_zero]; exact hx
      · have hle : w ≤ w₁ := by
          by_contra hlt
          push Not at hlt
          apply hvx
          rw [← b₀.sum_repr x, map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_smul, smul_eq_mul]
          by_cases hj : wt₀ j < w
          · rw [hs₀.repr_eq_zero w x hx j hj, zero_mul]
          · rw [bform_eq_zero_of_mem_wtSpan hs₀.orth hv'_wt (basis_mem_wtSpan j) (by omega),
              mul_zero]
        have hu_mem : u ∈ flagWt F₀ w := by
          refine F₀.flagWt_anti hle ?_
          rw [hs₀.mem_flagWt_iff]
          intro j hj
          exact isHomog_of_mem_wtSpan hu_wt j (by omega)
        exact Submodule.add_mem _ hx (Submodule.smul_mem _ _ hu_mem)
  rw [mem_flagStab_iff]
  intro k x hx
  exact hmaps hv_wt huv k x hx

end SiegelTransvection

/-! ## 2. Weight-space splitting of invariant subspaces and full-flag containment -/

section FullFlagContainment

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V}

omit [Invertible (2 : K)] [FiniteDimensional K V] in
/-- If `A` acts on `b i` by `c (wt i)` with `c` injective, then any `A`-invariant submodule `Z`
is closed under every weight projection `wtProj b wt w`. -/
theorem wtProj_mem_of_mapsTo {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    {A : V →ₗ[K] V} {c : ℤ → K} (hc : Function.Injective c)
    (hA : ∀ i, A (b i) = c (wt i) • b i) {Z : Submodule K V}
    (hZ : ∀ z ∈ Z, A z ∈ Z) {z : V} (hz : z ∈ Z) (w : ℤ) :
    wtProj b wt w z ∈ Z := by
  classical
  have hAproj : ∀ x : V, A x = ∑ u ∈ Finset.univ.image wt, c u • wtProj b wt u x := by
    intro x
    apply b.repr.injective
    ext i
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply]
    simp only [map_smul, hA, smul_smul, Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single (wt i)]
    · rw [repr_wtProj, ite_eq_left rfl, mul_comm]
    · intro u _ hu; rw [repr_wtProj, ite_eq_right hu.symm, mul_zero]
    · intro hi; exact (hi (Finset.mem_image_of_mem wt (Finset.mem_univ i))).elim
  have hsum : ∀ x : V, x = ∑ u ∈ Finset.univ.image wt, wtProj b wt u x := by
    intro x
    apply b.repr.injective
    ext i
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_eq_single (wt i)]
    · rw [repr_wtProj, ite_eq_left rfl]
    · intro u _ hu; rw [repr_wtProj, ite_eq_right hu.symm]
    · intro hi; exact (hi (Finset.mem_image_of_mem wt (Finset.mem_univ i))).elim
  -- Induction on the cardinality of `{u ∈ image wt | wtProj u z ≠ 0}`.
  suffices ∀ (n : ℕ) (x : V), x ∈ Z →
      ((Finset.univ.image wt).filter fun u => wtProj b wt u x ≠ 0).card ≤ n →
      wtProj b wt w x ∈ Z by
    exact this _ z hz le_rfl
  intro n
  induction n with
  | zero =>
    intro x _ hcard
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    by_cases hw : w ∈ Finset.univ.image wt
    · have h0 : wtProj b wt w x = 0 := not_not.mp (hcard hw)
      rw [h0]; exact Z.zero_mem
    · have h0 : wtProj b wt w = 0 := wtProj_eq_zero_of_forall_ne fun j hj =>
        hw (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)
      rw [h0, LinearMap.zero_apply]; exact Z.zero_mem
  | succ n ih =>
    intro x hx hcard
    set S := (Finset.univ.image wt).filter fun u => wtProj b wt u x ≠ 0
    by_cases hwS : w ∉ S
    · by_cases hw : w ∈ Finset.univ.image wt
      · have h0 : wtProj b wt w x = 0 := by
          simp only [S, Finset.mem_filter, not_and, not_not] at hwS
          exact hwS hw
        rw [h0]; exact Z.zero_mem
      · have h0 : wtProj b wt w = 0 := wtProj_eq_zero_of_forall_ne fun j hj =>
          hw (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)
        rw [h0, LinearMap.zero_apply]; exact Z.zero_mem
    · push Not at hwS
      by_cases hother : ∃ u ∈ S, u ≠ w
      · obtain ⟨u, huS, huw⟩ := hother
        set y : V := A x - c u • x
        have hyZ : y ∈ Z := Z.sub_mem (hZ x hx) (Z.smul_mem (c u) hx)
        have hproj_y : ∀ v : ℤ, wtProj b wt v y = (c v - c u) • wtProj b wt v x := by
          intro v
          apply b.repr.injective
          ext i
          simp only [y, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, repr_wtProj,
            smul_eq_mul]
          by_cases hv : wt i = v
          · rw [ite_eq_left hv, ite_eq_left hv, hAproj x, map_sum, Finsupp.coe_finsetSum,
              Finset.sum_apply, Finset.sum_eq_single v]
            · simp only [map_smul, Finsupp.smul_apply, repr_wtProj, ite_eq_left hv, smul_eq_mul]
              ring
            · intro v' _ hv'
              simp only [map_smul, Finsupp.smul_apply, repr_wtProj]
              rw [ite_eq_right (show wt i ≠ v' by omega), smul_zero]
            · intro hv'
              exact (hv' (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hv⟩)).elim
          · rw [ite_eq_right hv, ite_eq_right hv, mul_zero]
            ring
        have hsub : ((Finset.univ.image wt).filter fun v => wtProj b wt v y ≠ 0) ⊆ S.erase u := by
          intro v hv
          rw [Finset.mem_filter] at hv
          rw [hproj_y] at hv
          have hvne : v ≠ u := fun h => hv.2 (by rw [h, sub_self, zero_smul])
          have hpx : wtProj b wt v x ≠ 0 := fun h => hv.2 (by rw [h, smul_zero])
          exact Finset.mem_erase.2 ⟨hvne, Finset.mem_filter.2 ⟨hv.1, hpx⟩⟩
        have hcard_y : ((Finset.univ.image wt).filter fun v => wtProj b wt v y ≠ 0).card ≤ n := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem huS] at h1
          omega
        have hwy : wtProj b wt w y ∈ Z := ih y hyZ hcard_y
        rw [hproj_y w] at hwy
        have hne : c w - c u ≠ 0 := sub_ne_zero.2 fun h => huw (hc h).symm
        have := Z.smul_mem (c w - c u)⁻¹ hwy
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
      · push Not at hother
        have hxeq : x = wtProj b wt w x := by
          conv_lhs => rw [hsum x]
          rw [Finset.sum_eq_single w]
          · intro u hu huw
            by_contra hne
            exact huw (hother u (Finset.mem_filter.2 ⟨hu, hne⟩))
          · intro hw; exact (hw (Finset.mem_filter.1 hwS).1).elim
        rwa [← hxeq]

/-- For a full isotropic flag `F₀` with splitting `(b₀, wt₀)`, `wtSpan b₀ wt₀ 0` is anisotropic. -/
theorem IsFlagSplitting.wtSpan_zero_anisotropic {F₀ : IsotropicFlag Q} {ι : Type*} [Fintype ι]
    {b₀ : Basis ι K V} {wt₀ : ι → ℤ} (h₀ : F₀.IsFull) (hs₀ : IsFlagSplitting F₀ b₀ wt₀)
    {x : V} (hx : x ∈ wtSpan b₀ wt₀ 0) (hQx : Q x = 0) : x = 0 := by
  by_contra hx0
  have hdisj : x ∉ F₀.top := by
    intro htop
    rw [← F₀.flagWt_one, hs₀.mem_flagWt_iff] at htop
    apply hx0
    apply b₀.repr.injective
    ext i
    rw [map_zero, Finsupp.zero_apply]
    by_cases hi : wt₀ i = 0
    · exact htop i (by omega)
    · exact isHomog_of_mem_wtSpan hx i hi
  set U := F₀.top ⊔ Submodule.span K {x}
  have hiso : IsTotallyIsotropic Q U := by
    intro u hu
    rw [Submodule.mem_sup] at hu
    obtain ⟨z, hz, y, hy, rfl⟩ := hu
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    have hzx : bform Q z x = 0 := by
      rw [← F₀.flagWt_one] at hz
      rw [← b₀.sum_repr z, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      by_cases hj : wt₀ j < 1
      · rw [hs₀.repr_eq_zero 1 z hz j hj, zero_mul]
      · rw [bform_eq_zero_of_mem_wtSpan hs₀.orth (basis_mem_wtSpan j) hx (by omega), mul_zero]
    rw [QuadraticMap.map_add (⇑Q), F₀.isotropic _ z hz, QuadraticMap.map_smul, hQx, smul_zero,
      zero_add, zero_add, QuadraticMap.polar_smul_right, polar_eq_two_mul_bform, hzx, mul_zero,
      smul_zero]
  have hle : finrank K U ≤ wittIndex Q := le_csSup (wittIndex_bdd Q) ⟨U, hiso, rfl⟩
  have htop_dim : finrank K F₀.top = wittIndex Q := by
    rw [IsotropicFlag.top, h₀.2, Fin.val_last, h₀.1]
  have hlt : finrank K F₀.top < finrank K U :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun h => hdisj (by
      rw [h]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))))
  omega

omit [FiniteDimensional K V] in
/-- For a full isotropic flag `F₀` with splitting `(b₀, wt₀)`, each positive weight `w ∈ [1, len]`
has a unique basis vector `i` with `wt₀ i = w`. -/
theorem IsFlagSplitting.card_wt_eq_one_of_isFull (_ : IsNondeg Q) {F₀ : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b₀ : Basis ι K V} {wt₀ : ι → ℤ} (h₀ : F₀.IsFull)
    (hs₀ : IsFlagSplitting F₀ b₀ wt₀) {w : ℤ} (hw1 : 1 ≤ w) (hw2 : w ≤ F₀.len) :
    Fintype.card {i // wt₀ i = w} = 1 := by
  classical
  have h1 : ∀ k : ℕ, k ≤ F₀.len →
      finrank K (flagWt F₀ ((F₀.len : ℤ) + 1 - k)) = k := by
    intro k hk
    rw [← F₀.sub_eq_flagWt ⟨k, Nat.lt_succ_of_le hk⟩]
    exact h₀.2 ⟨k, Nat.lt_succ_of_le hk⟩
  have hfin_flagWt : ∀ u : ℤ, 1 ≤ u →
      finrank K (flagWt F₀ u) = Fintype.card {i // u ≤ wt₀ i} := by
    intro u _
    have heq : flagWt F₀ u = Submodule.span K (Set.range (b₀ ∘ (Subtype.val : {i // u ≤ wt₀ i} → ι))) := by
      ext v
      rw [hs₀.mem_flagWt_iff, Submodule.mem_span_range_iff_exists_fun]
      constructor
      · intro hv
        refine ⟨fun j => b₀.repr v j.1, ?_⟩
        conv_rhs => rw [← b₀.sum_repr v]
        change ∑ a : {i // u ≤ wt₀ i}, b₀.repr v a.1 • b₀ a.1 = _
        rw [← Finset.sum_subtype (Finset.univ.filter fun i => u ≤ wt₀ i)
          (by intro i; simp) (fun i => b₀.repr v i • b₀ i)]
        refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
        rw [hv i hi, zero_smul]
      · rintro ⟨c, rfl⟩ i hi
        rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Function.comp_apply, map_smul, Finsupp.smul_apply, Basis.repr_self,
          Finsupp.single_apply, smul_eq_mul]
        have hne : j.1 ≠ i := fun h => by have := j.2; subst h; omega
        rw [ite_eq_right hne, mul_zero]
    rw [heq, finrank_span_eq_card (b₀.linearIndependent.comp _ Subtype.val_injective)]
  have hcard_ge := hfin_flagWt w hw1
  have hcard_gt := hfin_flagWt (w + 1) (by omega)
  have hdim_w : finrank K (flagWt F₀ w) = (F₀.len + 1 - w.toNat : ℕ) := by
    have hk : F₀.len + 1 - w.toNat ≤ F₀.len := by omega
    have hw_eq : ((F₀.len : ℤ) + 1 - (F₀.len + 1 - w.toNat : ℕ)) = w := by omega
    have := h1 (F₀.len + 1 - w.toNat) hk
    rwa [hw_eq] at this
  have hdim_w1 : finrank K (flagWt F₀ (w + 1)) = (F₀.len - w.toNat : ℕ) := by
    have hk : F₀.len - w.toNat ≤ F₀.len := by omega
    have hw_eq : ((F₀.len : ℤ) + 1 - (F₀.len - w.toNat : ℕ)) = w + 1 := by omega
    have := h1 (F₀.len - w.toNat) hk
    rwa [hw_eq] at this
  have hsplit : Fintype.card {i // w ≤ wt₀ i} =
      Fintype.card {i // wt₀ i = w} + Fintype.card {i // w + 1 ≤ wt₀ i} := by
    rw [← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun ⟨i, hi⟩ => if h : wt₀ i = w then Sum.inl ⟨i, h⟩
          else Sum.inr ⟨i, by omega⟩
        invFun := Sum.elim (fun x => ⟨x.1, le_of_eq x.2.symm⟩)
          (fun x => ⟨x.1, le_trans (Int.le_add_one le_rfl) x.2⟩)
        left_inv := fun ⟨i, hi⟩ => by
          dsimp only
          split_ifs <;> rfl
        right_inv := fun s => by
          rcases s with ⟨i, h⟩ | ⟨i, h⟩
          · simp [h]
          · simp [show wt₀ i ≠ w by omega] }
  omega

omit [FiniteDimensional K V] in
/-- For a full isotropic flag `F₀` with splitting `(b₀, wt₀)`, every nonzero weight `w`
has at most one basis vector (`wt₀ i = w → wt₀ j = w → i = j`). -/
theorem IsFlagSplitting.eq_of_wt_eq_of_isFull (hQ : IsNondeg Q) {F₀ : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b₀ : Basis ι K V} {wt₀ : ι → ℤ} (h₀ : F₀.IsFull)
    (hs₀ : IsFlagSplitting F₀ b₀ wt₀) {w : ℤ} (hw : w ≠ 0) {i j : ι}
    (hi : wt₀ i = w) (hj : wt₀ j = w) : i = j := by
  have hcard : Fintype.card {k // wt₀ k = w} = 1 := by
    by_cases hpos : 1 ≤ w
    · exact hs₀.card_wt_eq_one_of_isFull hQ h₀ hpos (hi ▸ hs₀.wt_le i)
    · have hneg : 1 ≤ -w := by omega
      have hneg_le : -w ≤ F₀.len := by have := hs₀.neg_len_le i; omega
      have hcn := hs₀.card_wt_neg hQ (-w)
      simp only [neg_neg] at hcn
      exact hcn.trans (hs₀.card_wt_eq_one_of_isFull hQ h₀ hneg hneg_le)
  have : Subsingleton {k // wt₀ k = w} := Fintype.card_le_one_iff_subsingleton.1 hcard.le
  exact congrArg Subtype.val (Subsingleton.elim (⟨i, hi⟩ : {k // wt₀ k = w}) ⟨j, hj⟩)

omit [FiniteDimensional K V] in
/-- A non-zero weight space of a full flag splitting is contained in `Z` as soon as `Z` contains
some nonzero vector in it. -/
theorem wtSpan_le_of_mem_of_isFull (hQ : IsNondeg Q) {F₀ : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b₀ : Basis ι K V} {wt₀ : ι → ℤ} (h₀ : F₀.IsFull)
    (hs₀ : IsFlagSplitting F₀ b₀ wt₀) {w : ℤ} (hw : w ≠ 0) {Z : Submodule K V}
    {x : V} (hxZ : x ∈ Z) (hxw : x ∈ wtSpan b₀ wt₀ w) (hx0 : x ≠ 0) :
    wtSpan b₀ wt₀ w ≤ Z := by
  have hex : ∃ i, wt₀ i = w := by
    by_contra h
    push Not at h
    apply hx0
    have hwp : wtProj b₀ wt₀ w x = x := (isHomog_iff_wtProj x w).1 (isHomog_of_mem_wtSpan hxw)
    rw [← hwp, wtProj_eq_zero_of_forall_ne h, LinearMap.zero_apply]
  obtain ⟨i, hi⟩ := hex
  set c : K := b₀.repr x i
  have hx_eq : x = c • b₀ i := by
    conv_lhs => rw [← b₀.sum_repr x]
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      have hne : wt₀ j ≠ w := fun hj => hji (hs₀.eq_of_wt_eq_of_isFull hQ h₀ hw hj hi)
      rw [isHomog_of_mem_wtSpan hxw j hne, zero_smul]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hc0 : c ≠ 0 := fun hc => hx0 (by rw [hx_eq, hc, zero_smul])
  have hbi : b₀ i ∈ Z := by
    have := Z.smul_mem c⁻¹ hxZ
    rwa [hx_eq, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  rw [wtSpan, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  rw [hs₀.eq_of_wt_eq_of_isFull hQ h₀ hw hj hi]
  exact hbi

/-- **Classification of a `flagStab F₀`-invariant totally isotropic subspace** (for full `F₀`,
over a field with an element `τ` of infinite multiplicative order, e.g. `1 < ‖τ‖` in a
`NontriviallyNormedField`). -/
theorem mem_isFull_or_swap_of_flagStab_mapsTo (hQ : IsNondeg Q) {F₀ : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b₀ : Basis ι K V} {wt₀ : ι → ℤ} (h₀ : F₀.IsFull)
    (hs₀ : IsFlagSplitting F₀ b₀ wt₀) {τ : K} (hτ : τ ≠ 0)
    (hτ_inj : Function.Injective fun a : ℤ => τ ^ a)
    {Z : Submodule K V} (hZiso : IsTotallyIsotropic Q Z)
    (hZstab : ∀ g ∈ flagStab F₀, ∀ z ∈ Z, specP Q g z ∈ Z) :
    (∃ k : Fin (F₀.len + 1), Z = F₀.sub k) ∨
      (wtSpan b₀ wt₀ 0 = ⊥ ∧ 1 ≤ F₀.len ∧
        Z = Submodule.span K (b₀ '' {i | 2 ≤ wt₀ i ∨ wt₀ i = -1})) := by
  classical
  -- Step 1: regular cocharacter `T ∈ flagStab F₀` splits `Z` into weight spaces.
  obtain ⟨T, hT⟩ := exists_cochar_lift_of_orth (Q := Q) (b := b₀) (wt := wt₀) hQ hs₀.orth
    hs₀.sum_wt hτ
  have hT_levi : T ∈ flagLevi (Q := Q) b₀ wt₀ :=
    wtScalar_le_flagLevi ⟨fun w => τ ^ w, zpow_zero τ, hT⟩
  have hT_stab : T ∈ flagStab F₀ := hs₀.flagLevi_le_flagStab hT_levi
  have hZproj : ∀ z ∈ Z, ∀ w : ℤ, wtProj b₀ wt₀ w z ∈ Z := fun z hz w =>
    wtProj_mem_of_mapsTo hτ_inj (fun i => hT i) (fun x hx => hZstab T hT_stab x hx) hz w
  -- Step 2: `Z ∩ wtSpan 0 = ⊥`.
  have hZ0 : ∀ z ∈ Z, wtProj b₀ wt₀ 0 z = 0 := fun z hz =>
    hs₀.wtSpan_zero_anisotropic h₀ (isHomog_iff_mem_wtSpan.1 fun i hi => by
      rw [repr_wtProj, ite_eq_right hi]) (hZiso _ (hZproj z hz 0))
  -- Define `S : Set ℤ := {w | ∃ i, wt₀ i = w ∧ b₀ i ∈ Z}`.
  have hZ_eq_span : Z = Submodule.span K (b₀ '' {i | b₀ i ∈ Z}) := by
    refine le_antisymm ?_ (Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact hi))
    intro z hz
    rw [← b₀.sum_repr z]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hci : b₀.repr z i = 0
    · rw [hci, zero_smul]; exact Submodule.zero_mem _
    · have hwi0 : wt₀ i ≠ 0 := by
        intro h0
        have := congrArg (fun v => b₀.repr v i) (hZ0 z hz)
        rw [repr_wtProj, ite_eq_left h0, map_zero, Finsupp.zero_apply] at this
        exact hci this
      have hne : wtProj b₀ wt₀ (wt₀ i) z ≠ 0 := by
        intro h0
        have := congrArg (fun v => b₀.repr v i) h0
        rw [repr_wtProj, ite_eq_left rfl, map_zero, Finsupp.zero_apply] at this
        exact hci this
      have hle := wtSpan_le_of_mem_of_isFull hQ h₀ hs₀ hwi0 (hZproj z hz (wt₀ i))
        (isHomog_iff_mem_wtSpan.1 fun j hj => by rw [repr_wtProj, ite_eq_right hj]) hne
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hle (basis_mem_wtSpan i), rfl⟩)
  -- Helper: opposite weights cannot both be in `Z`.
  have hnot_opp : ∀ {i j : ι}, wt₀ i + wt₀ j = 0 → b₀ i ∈ Z → b₀ j ∉ Z := by
    intro i j hij hi hj
    obtain ⟨k, hk, hbk⟩ := exists_bform_ne_of_orth hQ hs₀.orth i
    have hjk : j = k := by
      have hwi0 : wt₀ i ≠ 0 := fun h0 => b₀.ne_zero i
        (hs₀.wtSpan_zero_anisotropic h₀ (h0 ▸ basis_mem_wtSpan i) (hZiso _ hi))
      exact hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by omega) (by omega) hk
    subst hjk
    exact hbk (bform_eq_zero_of_isTotallyIsotropic hZiso hi hj)
  -- Helper: no weight-0 basis vector in `Z`.
  have hne0 : ∀ {i : ι}, b₀ i ∈ Z → wt₀ i ≠ 0 := fun {i} hi h0 =>
    b₀.ne_zero i (hs₀.wtSpan_zero_anisotropic h₀ (h0 ▸ basis_mem_wtSpan i) (hZiso _ hi))
  -- Siegel Case 1a: if `1 ≤ wt₀ j < wt₀ i` and `b₀ j ∈ Z`, then `b₀ i ∈ Z`.
  have hup_pos : ∀ {i j : ι}, 1 ≤ wt₀ j → wt₀ j < wt₀ i → b₀ j ∈ Z → b₀ i ∈ Z := by
    intro i j hj1 hji hjZ
    obtain ⟨k, hk, hjk⟩ := exists_bform_ne_of_orth hQ hs₀.orth j
    have huQ : Q (b₀ i) = 0 := by
      rw [← QuadraticMap.associated_eq_self_apply K Q]
      exact hs₀.orth i i (by omega)
    have huv : bform Q (b₀ i) (b₀ k) = 0 := hs₀.orth i k (by omega)
    have hg := siegelGSpin_mem_flagStab hs₀ (basis_mem_wtSpan i) (basis_mem_wtSpan k)
      (by omega) (by omega) huQ huv
    have hact := hZstab _ hg _ hjZ
    rw [specP_siegelGSpin] at hact
    have hij0 : bform Q (b₀ i) (b₀ j) = 0 := hs₀.orth i j (by omega)
    rw [hij0, mul_zero, zero_smul, sub_zero, mul_zero, zero_smul, sub_zero] at hact
    have hsmul : (2 * bform Q (b₀ k) (b₀ j)) • b₀ i ∈ Z := by
      have := Z.sub_mem hact hjZ
      simpa using this
    have hc0 : 2 * bform Q (b₀ k) (b₀ j) ≠ 0 :=
      mul_ne_zero (two_ne_zero' K) (by rw [bform_comm]; exact hjk)
    have := Z.smul_mem (2 * bform Q (b₀ k) (b₀ j))⁻¹ hsmul
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  -- Siegel Case 1b: if `wt₀ i < wt₀ j ≤ -1` and `b₀ i ∈ Z`, then `b₀ j ∈ Z`.
  have hup_neg : ∀ {i j : ι}, wt₀ i < wt₀ j → wt₀ j ≤ -1 → b₀ i ∈ Z → b₀ j ∈ Z := by
    intro i j hij hj1 hiZ
    obtain ⟨k, hk, hik⟩ := exists_bform_ne_of_orth hQ hs₀.orth i
    have huQ : Q (b₀ k) = 0 := by
      rw [← QuadraticMap.associated_eq_self_apply K Q]
      exact hs₀.orth k k (by omega)
    have huv : bform Q (b₀ k) (b₀ j) = 0 := hs₀.orth k j (by omega)
    have hg := siegelGSpin_mem_flagStab hs₀ (basis_mem_wtSpan k) (basis_mem_wtSpan j)
      (by omega) (by omega) huQ huv
    have hact := hZstab _ hg _ hiZ
    rw [specP_siegelGSpin] at hact
    have hji0 : bform Q (b₀ j) (b₀ i) = 0 := hs₀.orth j i (by omega)
    have hQbj : Q (b₀ j) = 0 := by
      rw [← QuadraticMap.associated_eq_self_apply K Q]; exact hs₀.orth j j (by omega)
    rw [hji0, mul_zero, zero_smul, add_zero, hQbj, mul_zero, zero_mul, zero_smul, sub_zero] at hact
    have hsmul : (2 * bform Q (b₀ k) (b₀ i)) • b₀ j ∈ Z := by
      have := Z.sub_mem hiZ hact
      simpa using this
    have hc0 : 2 * bform Q (b₀ k) (b₀ i) ≠ 0 :=
      mul_ne_zero (two_ne_zero' K) (by rw [bform_comm]; exact hik)
    have := Z.smul_mem (2 * bform Q (b₀ k) (b₀ i))⁻¹ hsmul
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  -- Siegel Case 2: if `wt₀ j ≤ -1`, `1 ≤ wt₀ i`, `wt₀ i + wt₀ j ≠ 0`, `b₀ j ∈ Z`, then `b₀ i ∈ Z`.
  have hneg_to_pos : ∀ {i j : ι}, wt₀ j ≤ -1 → 1 ≤ wt₀ i → wt₀ i + wt₀ j ≠ 0 →
      b₀ j ∈ Z → b₀ i ∈ Z := by
    intro i j hj1 hi1 hij hjZ
    obtain ⟨k, hk, hjk⟩ := exists_bform_ne_of_orth hQ hs₀.orth j
    have huQ : Q (b₀ i) = 0 := by
      rw [← QuadraticMap.associated_eq_self_apply K Q]; exact hs₀.orth i i (by omega)
    have huv : bform Q (b₀ i) (b₀ k) = 0 := hs₀.orth i k (by omega)
    have hg := siegelGSpin_mem_flagStab hs₀ (basis_mem_wtSpan i) (basis_mem_wtSpan k)
      hi1 (by omega) huQ huv
    have hact := hZstab _ hg _ hjZ
    rw [specP_siegelGSpin] at hact
    have hij0 : bform Q (b₀ i) (b₀ j) = 0 := hs₀.orth i j hij
    rw [hij0, mul_zero, zero_smul, sub_zero, mul_zero, zero_smul, sub_zero] at hact
    have hsmul : (2 * bform Q (b₀ k) (b₀ j)) • b₀ i ∈ Z := by
      have := Z.sub_mem hact hjZ
      simpa using this
    have hc0 : 2 * bform Q (b₀ k) (b₀ j) ≠ 0 :=
      mul_ne_zero (two_ne_zero' K) (by rw [bform_comm]; exact hjk)
    have := Z.smul_mem (2 * bform Q (b₀ k) (b₀ j))⁻¹ hsmul
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  -- Siegel Case 3: if `wt₀ j ≤ -1` and `b₀ j ∈ Z`, then `wtSpan b₀ wt₀ 0 = ⊥`.
  have hneg_forces_wt0_bot : ∀ {j : ι}, wt₀ j ≤ -1 → b₀ j ∈ Z → wtSpan b₀ wt₀ 0 = ⊥ := by
    intro j hj1 hjZ
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    obtain ⟨k, hk, hjk⟩ := exists_bform_ne_of_orth hQ hs₀.orth j
    have huQ : Q (b₀ k) = 0 := by
      rw [← QuadraticMap.associated_eq_self_apply K Q]; exact hs₀.orth k k (by omega)
    have huv : bform Q (b₀ k) v = 0 :=
      bform_eq_zero_of_mem_wtSpan hs₀.orth (basis_mem_wtSpan k) hv (by omega)
    have hg := siegelGSpin_mem_flagStab hs₀ (basis_mem_wtSpan k) hv (by omega) (by omega) huQ huv
    have hact := hZstab _ hg _ hjZ
    have hp0 := hZ0 _ hact
    rw [specP_siegelGSpin] at hp0
    have hvj : bform Q v (b₀ j) = 0 :=
      bform_eq_zero_of_mem_wtSpan hs₀.orth hv (basis_mem_wtSpan j) (by omega)
    rw [hvj, mul_zero, zero_smul, add_zero, map_sub, map_sub, map_smul, map_smul,
      wtProj_apply_of_mem_wtSpan (basis_mem_wtSpan j) 0, ite_eq_right (by omega),
      wtProj_apply_of_mem_wtSpan hv 0, ite_eq_left rfl,
      wtProj_apply_of_mem_wtSpan (basis_mem_wtSpan k) 0, ite_eq_right (by omega),
      smul_zero, sub_zero, zero_sub, neg_eq_zero, smul_eq_zero] at hp0
    have hc0 : 2 * bform Q (b₀ k) (b₀ j) ≠ 0 :=
      mul_ne_zero (two_ne_zero' K) (by rw [bform_comm]; exact hjk)
    exact hp0.resolve_left hc0
  -- Split by whether any `j` with `wt₀ j ≤ -1` has `b₀ j ∈ Z`.
  by_cases hneg : ∃ j, wt₀ j ≤ -1 ∧ b₀ j ∈ Z
  · right
    obtain ⟨j₀, hj₀1, hj₀Z⟩ := hneg
    have hbot := hneg_forces_wt0_bot hj₀1 hj₀Z
    have hlen : 1 ≤ F₀.len := by have := hs₀.neg_len_le j₀; omega
    -- `wt₀ j₀` MUST be `-1` (if `wt₀ j₀ < -1`, then `wt = -1` is in `Z`, so `wt = -wt₀ j₀` is in `Z`,
    -- contradicting `hnot_opp`).
    have hneg_only_m1 : ∀ j, wt₀ j ≤ -1 → b₀ j ∈ Z → wt₀ j = -1 := by
      intro j hj1 hjZ
      by_contra hne
      have hjlt : wt₀ j < -1 := by omega
      obtain ⟨j1, hj1_eq⟩ := hs₀.exists_wt_eq_neg hQ (w := 1) le_rfl (by omega)
      have hj1Z : b₀ j1 ∈ Z := hup_neg (by omega) (by omega) hjZ
      obtain ⟨k, hk, -⟩ := exists_bform_ne_of_orth hQ hs₀.orth j
      have hkZ : b₀ k ∈ Z := hneg_to_pos (by omega) (by omega) (by omega) hj1Z
      exact hnot_opp (by omega) hkZ hjZ
    have hj₀_eq : wt₀ j₀ = -1 := hneg_only_m1 j₀ hj₀1 hj₀Z
    refine ⟨hbot, hlen, ?_⟩
    rw [hZ_eq_span]
    congr 1
    ext i
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hjZ, rfl⟩
      refine ⟨j, ?_, rfl⟩
      have hj0 := hne0 hjZ
      by_cases hjpos : 1 ≤ wt₀ j
      · by_cases hj1 : wt₀ j = 1
        · exact (hnot_opp (by omega) hjZ hj₀Z).elim
        · left; omega
      · right; exact hneg_only_m1 j (by omega) hjZ
    · rintro ⟨j, hj2 | hjm1, rfl⟩
      · exact ⟨j, hneg_to_pos (by omega) (by omega) (by omega) hj₀Z, rfl⟩
      · exact ⟨j, by rw [hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by omega) hjm1 hj₀_eq]; exact hj₀Z, rfl⟩
  · left
    push Not at hneg
    -- Every `i` with `b₀ i ∈ Z` has `wt₀ i ≥ 1`, and `{wt₀ i | b₀ i ∈ Z}` is upward closed.
    set s := Finset.univ.filter fun i : ι => b₀ i ∈ Z
    have hs_pos : ∀ i ∈ s, 1 ≤ wt₀ i := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have h0' := hne0 hi.2
      by_contra hlt
      exact hneg i (by omega) hi.2
    have hcard_le : s.card ≤ F₀.len := by
      have hinj : Set.InjOn wt₀ (s : Set ι) := fun i hi j hj hij =>
        hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by have := hs_pos i hi; omega) hij rfl
      have himg_sub : s.image wt₀ ⊆ Finset.Icc (1 : ℤ) F₀.len := by
        intro w hw
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
        exact Finset.mem_Icc.2 ⟨hs_pos i hi, hs₀.wt_le i⟩
      have h1 := Finset.card_image_of_injOn hinj
      have h2 := Finset.card_le_card himg_sub
      rw [Int.card_Icc] at h2
      omega
    refine ⟨⟨s.card, Nat.lt_succ_of_le hcard_le⟩, ?_⟩
    rw [F₀.sub_eq_flagWt]
    -- Show `b₀ i ∈ Z ↔ F₀.len + 1 - s.card ≤ wt₀ i`.
    have hiff : ∀ i : ι, b₀ i ∈ Z ↔ (F₀.len : ℤ) + 1 - s.card ≤ wt₀ i := by
      by_cases hse : s.card = 0
      · intro i
        have hnone : b₀ i ∉ Z := fun hi => by
          have : i ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
          have := Finset.card_pos.2 ⟨i, this⟩
          omega
        simp only [hnone, hse, Nat.cast_zero, sub_zero, false_iff, not_le]
        have := hs₀.wt_le i; omega
      · have hsne : s.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hse)
        set m := (s.image wt₀).min' (hsne.image wt₀)
        have hm_mem : m ∈ s.image wt₀ := Finset.min'_mem _ _
        obtain ⟨i_min, hi_min_s, hi_min_wt⟩ := Finset.mem_image.1 hm_mem
        have hm1 : 1 ≤ m := hi_min_wt ▸ hs_pos i_min hi_min_s
        have hm_le : m ≤ F₀.len := hi_min_wt ▸ hs₀.wt_le i_min
        have himg_eq : s.image wt₀ = Finset.Icc m F₀.len := by
          refine Finset.Subset.antisymm ?_ ?_
          · intro w hw
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
            exact Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hw, hs₀.wt_le i⟩
          · intro w hw
            rw [Finset.mem_Icc] at hw
            obtain ⟨j, hj⟩ := hs₀.exists_wt_eq (by omega) hw.2
            refine Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hj⟩
            by_cases hmw : w = m
            · rw [hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by omega) (hj.trans hmw) hi_min_wt]
              exact (Finset.mem_filter.1 hi_min_s).2
            · exact hup_pos (by omega) (by omega) (Finset.mem_filter.1 hi_min_s).2
        have hm_eq : m = (F₀.len : ℤ) + 1 - s.card := by
          have hinj : Set.InjOn wt₀ (s : Set ι) := fun i hi j hj hij =>
            hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by have := hs_pos i hi; omega) hij rfl
          have hc := Finset.card_image_of_injOn hinj
          rw [himg_eq, Int.card_Icc] at hc
          omega
        intro i
        constructor
        · intro hi
          have hmem : wt₀ i ∈ s.image wt₀ :=
            Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
          rw [himg_eq, Finset.mem_Icc] at hmem
          omega
        · intro hi
          have hmem : wt₀ i ∈ s.image wt₀ := by
            rw [himg_eq, Finset.mem_Icc]; exact ⟨by omega, hs₀.wt_le i⟩
          obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hmem
          rw [hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by omega) rfl hji]
          exact (Finset.mem_filter.1 hj).2
    rw [hZ_eq_span]
    ext v
    rw [hs₀.mem_flagWt_iff]
    constructor
    · intro hv
      refine Submodule.span_induction (p := fun v _ =>
        ∀ i, wt₀ i < (F₀.len : ℤ) + 1 - ↑s.card → b₀.repr v i = 0) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, hj, rfl⟩ i hi
        have hj' := (hiff j).1 hj
        have hji : j ≠ i := fun h => by subst h; omega
        simp [b₀.repr_self, hji]
      · intro i _; simp
      · intro x y _ _ hx hy i hi; simp [hx i hi, hy i hi]
      · intro c x _ hx i hi; simp [hx i hi]
    · intro hv
      rw [← b₀.sum_repr v]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : wt₀ i < (F₀.len : ℤ) + 1 - s.card
      · rw [hv i hi, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (hiff i).2 (by omega), rfl⟩)

/-- **Hyperbolic-plane swap preserves `flagStab`**: when `F₀` is full with `wtSpan 0 = ⊥` and
`1 ≤ F₀.len`, swapping weights `1 ↔ -1` produces a full flag `F₀'` with `flagStab F₀' = flagStab F₀`. -/
theorem exists_swap_flagStab_eq (hQ : IsNondeg Q) {F₀ : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b₀ : Basis ι K V} {wt₀ : ι → ℤ} (h₀ : F₀.IsFull)
    (hs₀ : IsFlagSplitting F₀ b₀ wt₀) (hbot : wtSpan b₀ wt₀ 0 = ⊥) (hlen : 1 ≤ F₀.len) :
    ∃ (F₀' : IsotropicFlag Q) (hF' : F₀'.IsFull), flagStab F₀' = flagStab F₀ ∧
      (∀ k : Fin (F₀.len + 1), (k : ℕ) < F₀.len →
        F₀'.sub ⟨k, by have := hF'.1; have := h₀.1; have := k.isLt; omega⟩ = F₀.sub k) ∧
      F₀'.top = Submodule.span K (b₀ '' {i | 2 ≤ wt₀ i ∨ wt₀ i = -1}) := by
  classical
  let wt' : ι → ℤ := fun i => if wt₀ i = 1 then -1 else if wt₀ i = -1 then 1 else wt₀ i
  have hwt'_ne0 : ∀ i, wt₀ i ≠ 0 := fun i h0 =>
    b₀.ne_zero i ((Submodule.mem_bot K).1 (hbot ▸ (h0 ▸ basis_mem_wtSpan i)))
  have hwt'_neg : ∀ i j, wt' i + wt' j = 0 ↔ wt₀ i + wt₀ j = 0 := by
    intro i j
    simp only [wt']
    split_ifs <;> omega
  have hg' : IsWtGrading Q b₀ wt' F₀.len :=
    { orth := fun i j h => hs₀.orth i j (fun h0 => h ((hwt'_neg i j).2 h0))
      sum_wt := by
        obtain ⟨i1, hi1⟩ := hs₀.exists_wt_eq le_rfl (by omega)
        obtain ⟨im1, him1⟩ := hs₀.exists_wt_eq_neg hQ le_rfl (by omega)
        have hne : im1 ≠ i1 := fun heq => by rw [heq, hi1] at him1; omega
        have hsum_diff : ∑ i, (wt' i - wt₀ i) = 0 := by
          have h1 : ∀ i, wt' i - wt₀ i =
              (if i = i1 then (-2 : ℤ) else 0) + (if i = im1 then (2 : ℤ) else 0) := by
            intro i
            simp only [wt']
            by_cases h : wt₀ i = 1
            · have hii1 := hs₀.eq_of_wt_eq_of_isFull hQ h₀ one_ne_zero h hi1
              subst hii1; simp [h, hne.symm]
            · by_cases hm : wt₀ i = -1
              · have hiim1 := hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by norm_num) hm him1
                subst hiim1; simp [hm, hne]
              · have hne1 : i ≠ i1 := fun heq => h (heq ▸ hi1)
                have hnem1 : i ≠ im1 := fun heq => hm (heq ▸ him1)
                simp [h, hm, hne1, hnem1]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          omega
        rw [Finset.sum_sub_distrib, hs₀.sum_wt, sub_zero] at hsum_diff
        exact hsum_diff
      wt_le := fun j => by
        simp only [wt']
        have := hs₀.wt_le j
        split_ifs <;> omega
      exists_wt_eq := fun w hw1 hw2 => by
        by_cases h1 : w = 1
        · obtain ⟨j, hj⟩ := hs₀.exists_wt_eq_neg hQ le_rfl (by omega)
          exact ⟨j, by simp [wt', hj, h1]⟩
        · obtain ⟨j, hj⟩ := hs₀.exists_wt_eq hw1 hw2
          exact ⟨j, by simp [wt', hj, h1, show w ≠ -1 by omega]⟩ }
  set F₀' := hg'.flag hQ
  have hsub_lt : ∀ k : Fin (F₀.len + 1), (k : ℕ) < F₀.len → F₀'.sub k = F₀.sub k := by
    intro k hk
    have h2 : (2 : ℤ) ≤ (F₀.len : ℤ) + 1 - k := by omega
    rw [F₀.sub_eq_flagWt]
    change Submodule.span K (b₀ '' {i | (F₀.len : ℤ) + 1 - k ≤ wt' i}) = _
    have hset : {i | (F₀.len : ℤ) + 1 - k ≤ wt' i} = {i | (F₀.len : ℤ) + 1 - k ≤ wt₀ i} := by
      ext i; simp only [Set.mem_ofPred_eq, wt']; split_ifs <;> omega
    rw [hset]
    ext v
    rw [hs₀.mem_flagWt_iff]
    constructor
    · intro hv
      refine Submodule.span_induction (p := fun v _ =>
        ∀ i, wt₀ i < (F₀.len : ℤ) + 1 - k → b₀.repr v i = 0) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, hj, rfl⟩ i hi
        have hji : j ≠ i := fun h => by subst h; simp only [Set.mem_ofPred_eq] at hj; omega
        simp [b₀.repr_self, hji]
      · intro i _; simp
      · intro x y _ _ hx hy i hi; simp [hx i hi, hy i hi]
      · intro c x _ hx i hi; simp [hx i hi]
    · intro hv
      rw [← b₀.sum_repr v]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : wt₀ i < (F₀.len : ℤ) + 1 - k
      · rw [hv i hi, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by show (F₀.len : ℤ) + 1 - k ≤ wt₀ i; omega, rfl⟩)
  have htop' : F₀'.top = Submodule.span K (b₀ '' {i | 2 ≤ wt₀ i ∨ wt₀ i = -1}) := by
    change Submodule.span K (b₀ '' {i | (F₀.len : ℤ) + 1 - F₀.len ≤ wt' i}) = _
    congr 2; ext i; simp only [Set.mem_ofPred_eq, wt']; split_ifs <;> omega
  have hfull' : F₀'.IsFull := by
    refine ⟨h₀.1, fun k => ?_⟩
    by_cases hk : (k : ℕ) < F₀.len
    · rw [hsub_lt k hk]; exact h₀.2 k
    · have hkl : k = Fin.last F₀.len :=
        Fin.ext (by have : (k : ℕ) < F₀.len + 1 := k.isLt; simp only [Fin.val_last]; omega)
      subst hkl
      change finrank K F₀'.top = F₀.len
      rw [htop']
      have heq : Submodule.span K (b₀ '' {i | 2 ≤ wt₀ i ∨ wt₀ i = -1}) =
          Submodule.span K (Set.range (b₀ ∘ (Subtype.val : {i // 2 ≤ wt₀ i ∨ wt₀ i = -1} → ι))) := by
        congr 1; ext v; simp
      rw [heq, finrank_span_eq_card (b₀.linearIndependent.comp _ Subtype.val_injective)]
      -- Compare card with `{i // 1 ≤ wt₀ i}` via swapping `i1 ↔ im1`.
      obtain ⟨i1, hi1⟩ := hs₀.exists_wt_eq le_rfl (by omega)
      obtain ⟨im1, him1⟩ := hs₀.exists_wt_eq_neg hQ le_rfl (by omega)
      have hcard_top : Fintype.card {i // 1 ≤ wt₀ i} = F₀.len := by
        have htop0 : F₀.top = Submodule.span K (Set.range (b₀ ∘ (Subtype.val : {i // 1 ≤ wt₀ i} → ι))) := by
          ext v; rw [← F₀.flagWt_one, hs₀.mem_flagWt_iff, Submodule.mem_span_range_iff_exists_fun]
          constructor
          · intro hv
            refine ⟨fun j => b₀.repr v j.1, ?_⟩
            conv_rhs => rw [← b₀.sum_repr v]
            change ∑ a : {i // 1 ≤ wt₀ i}, b₀.repr v a.1 • b₀ a.1 = _
            rw [← Finset.sum_subtype (Finset.univ.filter fun i => 1 ≤ wt₀ i)
              (by intro i; simp) (fun i => b₀.repr v i • b₀ i)]
            refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
            rw [hv i hi, zero_smul]
          · rintro ⟨c, rfl⟩ i hi
            rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [Function.comp_apply, map_smul, Finsupp.smul_apply, Basis.repr_self,
              Finsupp.single_apply, smul_eq_mul]
            have hne : j.1 ≠ i := fun h => by have := j.2; subst h; omega
            rw [ite_eq_right hne, mul_zero]
        have := h₀.2 (Fin.last F₀.len)
        change finrank K F₀.top = F₀.len at this
        rw [htop0, finrank_span_eq_card (b₀.linearIndependent.comp _ Subtype.val_injective)] at this
        exact this
      rw [← hcard_top]
      refine Fintype.card_congr
        { toFun := fun ⟨i, hi⟩ => if h : wt₀ i = -1 then ⟨i1, by omega⟩
            else ⟨i, by rcases hi with h2 | hm; omega; exact (h hm).elim⟩
          invFun := fun ⟨i, hi⟩ => if h : wt₀ i = 1 then ⟨im1, Or.inr him1⟩
            else ⟨i, Or.inl (by omega)⟩
          left_inv := fun ⟨i, hi⟩ => by
            dsimp only
            by_cases h : wt₀ i = -1
            · rw [dite_eq_left h, dite_eq_left hi1]
              exact Subtype.ext (hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by norm_num) him1 h)
            · have h2 : 2 ≤ wt₀ i := hi.resolve_right h
              rw [dite_eq_right h, dite_eq_right (show wt₀ i ≠ 1 by omega)]
          right_inv := fun ⟨i, hi⟩ => by
            dsimp only
            by_cases h : wt₀ i = 1
            · rw [dite_eq_left h, dite_eq_left him1]
              exact Subtype.ext (hs₀.eq_of_wt_eq_of_isFull hQ h₀ one_ne_zero hi1 h)
            · have h2 : 2 ≤ wt₀ i := by omega
              rw [dite_eq_right h, dite_eq_right (show wt₀ i ≠ -1 by omega)] }
  -- Prove `flagStab F₀' = flagStab F₀` using the truncated flag `F_tr` of length `F₀.len - 1`.
  let wt_tr : ι → ℤ := fun i =>
    if wt₀ i = 1 ∨ wt₀ i = -1 then 0 else if 2 ≤ wt₀ i then wt₀ i - 1 else wt₀ i + 1
  have hg_tr : IsWtGrading Q b₀ wt_tr (F₀.len - 1) :=
    { orth := fun i j h => hs₀.orth i j (by
        intro h0; apply h; have hne0i := hwt'_ne0 i; have hne0j := hwt'_ne0 j
        simp only [wt_tr]; split_ifs <;> omega)
      sum_wt := by
        have : ∀ i : ι, wt_tr i = wt₀ i - if 1 ≤ wt₀ i then 1 else -1 := by
          intro i
          have h0' := hwt'_ne0 i
          simp only [wt_tr]
          split_ifs <;> omega
        simp_rw [this, Finset.sum_sub_distrib, hs₀.sum_wt, zero_sub, neg_eq_zero]
        have hpos_neg : ∑ i : ι, (if 1 ≤ wt₀ i then (1 : ℤ) else -1) =
            ((Finset.univ.filter fun i => 1 ≤ wt₀ i).card : ℤ) -
              ((Finset.univ.filter fun i => ¬ 1 ≤ wt₀ i).card : ℤ) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
          simp [sub_eq_add_neg]
        rw [hpos_neg, sub_eq_zero]
        have hcard_eq : (Finset.univ.filter fun i => 1 ≤ wt₀ i).card =
            (Finset.univ.filter fun i => ¬ 1 ≤ wt₀ i).card := by
          have hp : (Finset.univ.filter fun i => 1 ≤ wt₀ i).card =
              ∑ w ∈ Finset.Icc (1 : ℤ) F₀.len, Fintype.card {i // wt₀ i = w} := by
            simp_rw [Fintype.card_subtype]
            rw [← Finset.card_biUnion]
            · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_biUnion, Finset.mem_Icc]
              exact ⟨fun h => ⟨wt₀ i, ⟨h, hs₀.wt_le i⟩, rfl⟩, fun ⟨_, hw, heq⟩ => heq ▸ hw.1⟩
            · intro a _ b _ hab; exact Finset.disjoint_filter.2 fun i _ ha hb => hab (ha.symm.trans hb)
          have hn : (Finset.univ.filter fun i => ¬ 1 ≤ wt₀ i).card =
              ∑ w ∈ Finset.Icc (1 : ℤ) F₀.len, Fintype.card {i // wt₀ i = -w} := by
            simp_rw [Fintype.card_subtype]
            rw [← Finset.card_biUnion]
            · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_biUnion, Finset.mem_Icc]
              have h0' := hwt'_ne0 i
              have hnl := hs₀.neg_len_le i
              exact ⟨fun h => ⟨-wt₀ i, ⟨by omega, by omega⟩, by omega⟩,
                fun ⟨w, hw, heq⟩ => by omega⟩
            · intro a _ b _ hab
              exact Finset.disjoint_filter.2 fun i _ ha hb => hab (by omega)
          rw [hp, hn]
          refine Finset.sum_congr rfl fun w _ => (hs₀.card_wt_neg hQ w).symm
        exact_mod_cast hcard_eq
      wt_le := fun j => by
        simp only [wt_tr]; have := hs₀.wt_le j; have := hwt'_ne0 j; split_ifs <;> omega
      exists_wt_eq := fun w hw1 hw2 => by
        obtain ⟨i, hi⟩ := hs₀.exists_wt_eq (w := w + 1) (by omega) (by omega)
        refine ⟨i, ?_⟩
        simp only [wt_tr, hi, show ¬ (w + 1 = 1 ∨ w + 1 = -1) by omega, show 2 ≤ w + 1 by omega,
          ite_false, ite_true]
        omega }
  set F_tr := hg_tr.flag hQ
  have hs_tr : IsFlagSplitting F_tr b₀ wt_tr := hg_tr.isFlagSplitting_flag hQ
  have htr_sub : ∀ k : Fin (F_tr.len + 1),
      F_tr.sub k = F₀.sub ⟨k, by have := k.isLt; change (k : ℕ) < F₀.len - 1 + 1 at this; omega⟩ := by
    intro k
    rw [F₀.sub_eq_flagWt]
    change Submodule.span K (b₀ '' {i | ((F₀.len - 1 : ℕ) : ℤ) + 1 - k ≤ wt_tr i}) = _
    have hset : {i | ((F₀.len - 1 : ℕ) : ℤ) + 1 - k ≤ wt_tr i} =
        {i | (F₀.len : ℤ) + 1 - k ≤ wt₀ i} := by
      ext i; simp only [Set.mem_ofPred_eq, wt_tr]
      have hk := k.isLt; change (k : ℕ) < F₀.len - 1 + 1 at hk
      have h0' := hwt'_ne0 i
      split_ifs <;> omega
    rw [hset]
    ext v; rw [hs₀.mem_flagWt_iff]
    constructor
    · intro hv
      refine Submodule.span_induction (p := fun v _ =>
        ∀ i, wt₀ i < (F₀.len : ℤ) + 1 - k → b₀.repr v i = 0) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, hj, rfl⟩ i hi
        have hji : j ≠ i := fun h => by subst h; simp only [Set.mem_ofPred_eq] at hj; omega
        simp [b₀.repr_self, hji]
      · intro i _; simp
      · intro x y _ _ hx hy i hi; simp [hx i hi, hy i hi]
      · intro c x _ hx i hi; simp [hx i hi]
    · intro hv
      rw [← b₀.sum_repr v]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : wt₀ i < (F₀.len : ℤ) + 1 - k
      · rw [hv i hi, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by show (F₀.len : ℤ) + 1 - k ≤ wt₀ i; omega, rfl⟩)
  -- Every `g ∈ flagStab F_tr` fixes BOTH `F₀.top` and `F₀'.top`!
  have htr_fixes_both : ∀ g ∈ flagStab F_tr,
      (∀ v ∈ F₀.top, specP Q g v ∈ F₀.top) ∧ (∀ v ∈ F₀'.top, specP Q g v ∈ F₀'.top) := by
    intro g hg
    obtain ⟨m, hm, u, hu, rfl⟩ := hs_tr.exists_mem_flagLevi_mul hQ hg
    obtain ⟨i1, hi1⟩ := hs₀.exists_wt_eq le_rfl (by omega)
    obtain ⟨im1, him1⟩ := hs₀.exists_wt_eq_neg hQ le_rfl (by omega)
    have hwt_tr_0 : ∀ i, wt_tr i = 0 ↔ i = i1 ∨ i = im1 := fun i => by
      simp only [wt_tr]
      constructor
      · intro h
        split_ifs at h with h1 h2
        · rcases h1 with h1 | h1
          · exact Or.inl (hs₀.eq_of_wt_eq_of_isFull hQ h₀ one_ne_zero h1 hi1)
          · exact Or.inr (hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by norm_num) h1 him1)
        · omega
        · have := hwt'_ne0 i; omega
      · rintro (rfl | rfl) <;> simp [hi1, him1]
    -- `m` acts on `span {b₀ i1, b₀ im1}` as an isometry of det `1`, so it preserves each line!
    have hm_lines : (∃ a : K, specP Q m (b₀ i1) = a • b₀ i1) ∧
        (∃ d : K, specP Q m (b₀ im1) = d • b₀ im1) := by
      have hdet := det_wtBlock_zero_eq_one hQ hs_tr hm
      have hne1 : i1 ≠ im1 := fun h => by rw [h, him1] at hi1; omega
      -- Write `P(m)(b₀ i1) = a b₀ i1 + b b₀ im1` and `P(m)(b₀ im1) = c b₀ i1 + d b₀ im1`.
      have hdecomp : ∀ x ∈ wtSpan b₀ wt_tr 0,
          x = b₀.repr x i1 • b₀ i1 + b₀.repr x im1 • b₀ im1 := by
        intro x hx
        conv_lhs => rw [← b₀.sum_repr x]
        rw [← Finset.sum_subset (show ({i1, im1} : Finset ι) ⊆ Finset.univ from Finset.subset_univ _)]
        · rw [Finset.sum_pair hne1]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          have hwtne : wt_tr i ≠ 0 := fun h0 => (hwt_tr_0 i).1 h0 |>.elim hi.1 hi.2
          rw [isHomog_of_mem_wtSpan hx i hwtne, zero_smul]
      have hm1 : specP Q m (b₀ i1) ∈ wtSpan b₀ wt_tr 0 := by
        have := mem_flagLevi_iff.1 hm i1
        rw [(hwt_tr_0 i1).2 (Or.inl rfl)] at this
        exact isHomog_iff_mem_wtSpan.1 this
      have hmm1 : specP Q m (b₀ im1) ∈ wtSpan b₀ wt_tr 0 := by
        have := mem_flagLevi_iff.1 hm im1
        rw [(hwt_tr_0 im1).2 (Or.inr rfl)] at this
        exact isHomog_iff_mem_wtSpan.1 this
      set a := b₀.repr (specP Q m (b₀ i1)) i1
      set b := b₀.repr (specP Q m (b₀ i1)) im1
      set c := b₀.repr (specP Q m (b₀ im1)) i1
      set d := b₀.repr (specP Q m (b₀ im1)) im1
      have he1 : specP Q m (b₀ i1) = a • b₀ i1 + b • b₀ im1 := hdecomp _ hm1
      have hf1 : specP Q m (b₀ im1) = c • b₀ i1 + d • b₀ im1 := hdecomp _ hmm1
      have hQ1 : Q (b₀ i1) = 0 := by
        rw [← QuadraticMap.associated_eq_self_apply K Q]; exact hs₀.orth i1 i1 (by omega)
      have hQm1 : Q (b₀ im1) = 0 := by
        rw [← QuadraticMap.associated_eq_self_apply K Q]; exact hs₀.orth im1 im1 (by omega)
      have hB1 : bform Q (b₀ i1) (b₀ im1) ≠ 0 := by
        obtain ⟨k, hk, hbk⟩ := exists_bform_ne_of_orth hQ hs₀.orth i1
        have hkeq : im1 = k := hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by norm_num) him1 (by omega)
        rwa [hkeq]
      have hab : a * b = 0 := by
        have h := specP_isometry m (b₀ i1)
        rw [hQ1, he1, QuadraticMap.map_add (⇑Q), QuadraticMap.map_smul, QuadraticMap.map_smul,
          hQ1, hQm1, smul_zero, smul_zero, zero_add, zero_add, QuadraticMap.polar_smul_left,
          QuadraticMap.polar_smul_right, polar_eq_two_mul_bform, smul_eq_mul, smul_eq_mul] at h
        have h' : a * b * (2 * bform Q (b₀ i1) (b₀ im1)) = 0 := by linear_combination h
        exact (mul_eq_zero.1 h').resolve_right (mul_ne_zero (two_ne_zero' K) hB1)
      have hcd : c * d = 0 := by
        have h := specP_isometry m (b₀ im1)
        rw [hQm1, hf1, QuadraticMap.map_add (⇑Q), QuadraticMap.map_smul, QuadraticMap.map_smul,
          hQ1, hQm1, smul_zero, smul_zero, zero_add, zero_add, QuadraticMap.polar_smul_left,
          QuadraticMap.polar_smul_right, polar_eq_two_mul_bform, smul_eq_mul, smul_eq_mul] at h
        have h' : c * d * (2 * bform Q (b₀ i1) (b₀ im1)) = 0 := by linear_combination h
        exact (mul_eq_zero.1 h').resolve_right (mul_ne_zero (two_ne_zero' K) hB1)
      have had_bc : a * d + b * c = 1 := by
        have h := bform_specP m (b₀ i1) (b₀ im1)
        simp only [he1, hf1, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          hs₀.orth i1 i1 (by omega), hs₀.orth im1 im1 (by omega), bform_comm Q (b₀ im1) (b₀ i1),
          smul_eq_mul, mul_zero, add_zero, zero_add] at h
        have h' : (a * d + b * c - 1) * bform Q (b₀ i1) (b₀ im1) = 0 := by linear_combination h
        exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right hB1)
      -- Compute `det (wtBlock b₀ wt_tr 0 (specP Q m)) = a * d - b * c` via `det_wtBlock_eq_det_toSquareBlockProp`.
      have hdet_eq : a * d - b * c = 1 := by
        rw [det_wtBlock_eq_det_toSquareBlockProp hm 0] at hdet
        rw [← hdet]
        -- Reindex `{i // wt_tr i = 0} ≃ Fin 2` via `0 ↦ i1, 1 ↦ im1`
        let e2 : Fin 2 ≃ {i // wt_tr i = 0} :=
          { toFun := fun k => if k = 0 then ⟨i1, (hwt_tr_0 i1).2 (Or.inl rfl)⟩
              else ⟨im1, (hwt_tr_0 im1).2 (Or.inr rfl)⟩
            invFun := fun ⟨i, hi⟩ => if i = i1 then 0 else 1
            left_inv := fun k => by fin_cases k <;> simp [hne1.symm]
            right_inv := fun ⟨i, hi⟩ => by
              rcases (hwt_tr_0 i).1 hi with rfl | rfl <;> simp [hne1.symm] }
        rw [← Matrix.det_reindex_self e2.symm, Matrix.det_fin_two]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.toSquareBlockProp, Matrix.toBlock_apply, Equiv.coe_fn_mk,
          LinearMap.toMatrix_apply, LinearEquiv.coe_coe, e2,
          Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
        change a * d - b * c = a * d - c * b
        ring
      have hbc : b * c = 0 := by
        have h2 : 2 * (b * c) = 0 := by linear_combination had_bc - hdet_eq
        exact (mul_eq_zero.1 h2).resolve_left (two_ne_zero' K)
      have had : a * d = 1 := by linear_combination had_bc - hbc
      have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one had
      have hd0 : d ≠ 0 := right_ne_zero_of_mul_eq_one had
      have hb0 : b = 0 := (mul_eq_zero.1 hab).resolve_left ha0
      have hc0 : c = 0 := (mul_eq_zero.1 hcd).resolve_right hd0
      exact ⟨⟨a, by rw [he1, hb0, zero_smul, add_zero]⟩,
        ⟨d, by rw [hf1, hc0, zero_smul, zero_add]⟩⟩
    -- Now combine `m` (preserves `F_tr.top`, `F·b₀ i1`, `F·b₀ im1`) and `u ∈ flagUnip F_tr`
    -- (acts trivially mod `F_tr.top` on `F_tr.topᗮ ⊇ F₀.top, F₀'.top`).
    have hstep : ∀ (T : Submodule K V), F_tr.top ≤ T → T ≤ (bform Q).orthogonal F_tr.top →
        (∀ v ∈ T, specP Q m v ∈ T) → ∀ v ∈ T, specP Q (m * u) v ∈ T := by
      intro T hT1 hT2 hmT v hv
      rw [specP_mul_apply]
      have huT : specP Q u v ∈ T := by
        have hdiff := hu.2.2.1 v (hT2 hv)
        have : specP Q u v = (specP Q u v - v) + v := by abel
        rw [this]
        exact T.add_mem (hT1 hdiff) hv
      exact hmT _ huT
    have hFtr_le0 : F_tr.top ≤ F₀.top := by
      rw [IsotropicFlag.top, htr_sub (Fin.last F_tr.len), IsotropicFlag.top]
      exact F₀.strictMono.monotone (Fin.le_last _)
    have hFtr_le0' : F_tr.top ≤ F₀'.top := by
      rw [IsotropicFlag.top, htr_sub (Fin.last F_tr.len),
        ← hsub_lt _ (by simp only [Fin.val_last]; change F₀.len - 1 < F₀.len; omega), IsotropicFlag.top]
      exact F₀'.strictMono.monotone (Fin.le_last _)
    have h0_orth : F₀.top ≤ (bform Q).orthogonal F_tr.top := fun v hv z hz =>
      bform_eq_zero_of_isTotallyIsotropic (F₀.isotropic _) (hFtr_le0 hz) hv
    have h0'_orth : F₀'.top ≤ (bform Q).orthogonal F_tr.top := fun v hv z hz =>
      bform_eq_zero_of_isTotallyIsotropic (F₀'.isotropic _) (hFtr_le0' hz) hv
    have hm_span : ∀ (S : Set ι), (∀ i ∈ S, specP Q m (b₀ i) ∈ Submodule.span K (b₀ '' S)) →
        ∀ v ∈ Submodule.span K (b₀ '' S), specP Q m v ∈ Submodule.span K (b₀ '' S) := by
      intro S hS v hv
      refine Submodule.span_induction (p := fun v _ => specP Q m v ∈ Submodule.span K (b₀ '' S))
        (by rintro _ ⟨i, hi, rfl⟩; exact hS i hi) (by simp)
        (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
    have hm_top : ∀ v ∈ F₀.top, specP Q m v ∈ F₀.top := by
      have htop_eq : F₀.top = Submodule.span K (b₀ '' {i | 1 ≤ wt₀ i}) := by
        ext v; rw [← F₀.flagWt_one, hs₀.mem_flagWt_iff]
        constructor
        · intro hv; rw [← b₀.sum_repr v]
          refine Submodule.sum_mem _ fun i _ => ?_
          by_cases hi : wt₀ i < 1
          · rw [hv i hi, zero_smul]; exact Submodule.zero_mem _
          · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by show 1 ≤ wt₀ i; omega, rfl⟩)
        · intro hv
          refine Submodule.span_induction (p := fun v _ => ∀ i, wt₀ i < 1 → b₀.repr v i = 0)
            (by rintro _ ⟨j, hj, rfl⟩ i hi; simp [b₀.repr_self, show j ≠ i by rintro rfl; simp at hj; omega])
            (by simp) (fun x y _ _ hx hy i hi => by simp [hx i hi, hy i hi])
            (fun c x _ hx i hi => by simp [hx i hi]) hv
      rw [htop_eq]
      refine hm_span _ fun i hi => ?_
      by_cases hi1' : wt₀ i = 1
      · rw [hs₀.eq_of_wt_eq_of_isFull hQ h₀ one_ne_zero hi1' hi1]
        obtain ⟨a, ha⟩ := hm_lines.1
        rw [ha]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i1, by simp [hi1], rfl⟩)
      · have hi2 : 2 ≤ wt₀ i := by simp only [Set.mem_ofPred_eq] at hi; omega
        have hmem : specP Q m (b₀ i) ∈ F_tr.top := by
          have := hs_tr.flagLevi_le_flagStab hm
          refine flagStab_mapsTo this (Fin.last F_tr.len) ?_
          refine Submodule.subset_span ⟨i, ?_, rfl⟩
          change ((F₀.len - 1 : ℕ) : ℤ) + 1 - (F₀.len - 1 : ℕ) ≤ wt_tr i
          simp only [wt_tr, show ¬ (wt₀ i = 1 ∨ wt₀ i = -1) by omega, hi2, ite_false, ite_true]
          omega
        exact htop_eq ▸ hFtr_le0 hmem
    have hm_top' : ∀ v ∈ F₀'.top, specP Q m v ∈ F₀'.top := by
      rw [htop']
      refine hm_span _ fun i hi => ?_
      rcases hi with hi2 | him1'
      · have hmem : specP Q m (b₀ i) ∈ F_tr.top := by
          have := hs_tr.flagLevi_le_flagStab hm
          refine flagStab_mapsTo this (Fin.last F_tr.len) ?_
          refine Submodule.subset_span ⟨i, ?_, rfl⟩
          change ((F₀.len - 1 : ℕ) : ℤ) + 1 - (F₀.len - 1 : ℕ) ≤ wt_tr i
          simp only [wt_tr, show ¬ (wt₀ i = 1 ∨ wt₀ i = -1) by omega, hi2, ite_false, ite_true]
          omega
        exact htop' ▸ hFtr_le0' hmem
      · rw [hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by norm_num) him1' him1]
        obtain ⟨d, hd⟩ := hm_lines.2
        rw [hd]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨im1, Or.inr him1, rfl⟩)
    exact ⟨hstep _ hFtr_le0 h0_orth hm_top, hstep _ hFtr_le0' h0'_orth hm_top'⟩
  have hstab_eq : flagStab F₀' = flagStab F₀ := by
    ext g
    simp only [mem_flagStab_iff]
    constructor
    · intro hg k v hv
      by_cases hk : (k : ℕ) < F₀.len
      · rw [← hsub_lt k hk]; exact hg k v (hsub_lt k hk ▸ hv)
      · have hkl : k = Fin.last F₀.len := Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
        subst hkl
        have hgtr : g ∈ flagStab F_tr := mem_flagStab_iff.2 fun j x hx => by
          have hjlt : (j : ℕ) < F₀.len := by
            have := j.isLt; change (j : ℕ) < F₀.len - 1 + 1 at this; omega
          rw [htr_sub j, ← hsub_lt ⟨j, by omega⟩ hjlt] at hx ⊢
          exact hg _ x hx
        exact (htr_fixes_both g hgtr).1 v hv
    · intro hg k v hv
      by_cases hk : (k : ℕ) < F₀.len
      · rw [hsub_lt k hk]; exact hg k v (hsub_lt k hk ▸ hv)
      · have hkl : k = Fin.last F₀.len :=
          Fin.ext (by have : (k : ℕ) < F₀.len + 1 := k.isLt; simp only [Fin.val_last]; omega)
        subst hkl
        have hgtr : g ∈ flagStab F_tr := mem_flagStab_iff.2 fun j x hx => by
          rw [htr_sub j] at hx ⊢
          exact hg _ x hx
        exact (htr_fixes_both g hgtr).2 v hv
  exact ⟨F₀', hfull', hstab_eq, hsub_lt, htop'⟩

/-- **Every member of `F` is a member of a full flag `F₀'` with `flagStab F₀' = flagStab F₀`**
whenever `flagStab F₀ ≤ flagStab F` and `F₀` is full. -/
theorem exists_isFull_flagStab_eq_sub_mem (hQ : IsNondeg Q) {F₀ F : IsotropicFlag Q}
    (h₀ : F₀.IsFull) (hsub : flagStab F₀ ≤ flagStab F) {τ : K} (hτ : τ ≠ 0)
    (hτ_inj : Function.Injective fun a : ℤ => τ ^ a) :
    ∃ F₀' : IsotropicFlag Q, F₀'.IsFull ∧ flagStab F₀' = flagStab F₀ ∧
      ∀ k : Fin (F.len + 1), ∃ j : Fin (F₀'.len + 1), F.sub k = F₀'.sub j := by
  obtain ⟨ι, _, _, b₀, wt₀, hs₀⟩ := exists_flagSplitting hQ F₀
  have hcl : ∀ k : Fin (F.len + 1),
      (∃ j : Fin (F₀.len + 1), F.sub k = F₀.sub j) ∨
        (wtSpan b₀ wt₀ 0 = ⊥ ∧ 1 ≤ F₀.len ∧
          F.sub k = Submodule.span K (b₀ '' {i | 2 ≤ wt₀ i ∨ wt₀ i = -1})) := fun k =>
    mem_isFull_or_swap_of_flagStab_mapsTo hQ h₀ hs₀ hτ hτ_inj (F.isotropic k)
      (fun g hg z hz => flagStab_mapsTo (hsub hg) k hz)
  by_cases hswap : ∃ k : Fin (F.len + 1), ¬ ∃ j : Fin (F₀.len + 1), F.sub k = F₀.sub j
  · obtain ⟨k₀, hk₀⟩ := hswap
    obtain ⟨hbot, hlen, hk₀_eq⟩ := (hcl k₀).resolve_left hk₀
    obtain ⟨F₀', hfull', hstab', hlt', htop'⟩ := exists_swap_flagStab_eq hQ h₀ hs₀ hbot hlen
    refine ⟨F₀', hfull', hstab', fun k => ?_⟩
    rcases hcl k with ⟨j, hj⟩ | ⟨_, _, hkeq⟩
    · by_cases hjl : (j : ℕ) < F₀.len
      · exact ⟨⟨j, by have := hfull'.1; have := h₀.1; omega⟩, hj.trans (hlt' j hjl).symm⟩
      · -- `F.sub k = F₀.top` has finrank `wittIndex Q`, impossible alongside `F.sub k₀ = F₀'.top`
        -- since `F` is a chain and `F₀.top ≠ F₀'.top` (both of maximal finrank).
        have hjlast : j = Fin.last F₀.len := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
        subst hjlast
        have hdim_k : finrank K (F.sub k) = F₀.len := by rw [hj]; exact h₀.2 (Fin.last F₀.len)
        have hdim_k0 : finrank K (F.sub k₀) = F₀.len := by
          rw [hk₀_eq, ← htop', IsotropicFlag.top, hfull'.2 (Fin.last F₀'.len), Fin.val_last,
            hfull'.1, h₀.1]
        have hkeqk0 : k = k₀ := by
          rcases lt_trichotomy k k₀ with h | h | h
          · exact absurd (Submodule.finrank_lt_finrank_of_lt (F.strictMono h)) (by omega)
          · exact h
          · exact absurd (Submodule.finrank_lt_finrank_of_lt (F.strictMono h)) (by omega)
        exact (hk₀ ⟨Fin.last F₀.len, hkeqk0 ▸ hj⟩).elim
    · exact ⟨Fin.last F₀'.len, hkeq.trans htop'.symm⟩
  · push Not at hswap
    exact ⟨F₀, h₀, rfl, hswap⟩

end FullFlagContainment

/-! ## 3. Unipotent inclusion and refined splitting -/

section RefinedSplitting

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V}

/-- If every member of `F` is a member of `F₀'`, then `flagUnip F ≤ flagStab F₀'`. -/
theorem flagUnip_le_flagStab_of_sub_mem {F F₀' : IsotropicFlag Q}
    (href : ∀ k : Fin (F.len + 1), ∃ j : Fin (F₀'.len + 1), F.sub k = F₀'.sub j) :
    flagUnip F ≤ flagStab F₀' := by
  classical
  intro u hu
  rw [mem_flagStab_iff]
  intro j v hv
  -- Find the largest `k` with `F.sub k ≤ F₀'.sub j`.
  have h0 : F.sub 0 ≤ F₀'.sub j := by rw [F.sub_zero]; exact bot_le
  set S := Finset.univ.filter fun k : Fin (F.len + 1) => F.sub k ≤ F₀'.sub j
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  set k := S.max' hSne
  have hk_le : F.sub k ≤ F₀'.sub j := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
  by_cases hkl : (k : ℕ) = F.len
  · -- `F.top ≤ F₀'.sub j`; since `F₀'.sub j` is isotropic, `F₀'.sub j ≤ (bform Q).orthogonal F.top`.
    have htop_le : F.top ≤ F₀'.sub j := by
      have : k = Fin.last F.len := Fin.ext hkl
      rw [IsotropicFlag.top, ← this]
      exact hk_le
    have hv_orth : v ∈ (bform Q).orthogonal F.top := fun z hz =>
      bform_eq_zero_of_isTotallyIsotropic (F₀'.isotropic j) (htop_le hz) hv
    have hdiff := hu.2.2.1 v hv_orth
    have : specP Q u v = (specP Q u v - v) + v := by abel
    rw [this]; exact (F₀'.sub j).add_mem (htop_le hdiff) hv
  · -- `k < F.len`, so `k' := ⟨k, ...⟩ : Fin F.len` has `F.sub k'.castSucc ≤ F₀'.sub j < F.sub k'.succ`.
    let k' : Fin F.len := ⟨k, by have := k.isLt; omega⟩
    have hnot : ¬ F.sub k'.succ ≤ F₀'.sub j := fun hle => by
      have hmem : k'.succ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩
      have := Finset.le_max' S k'.succ hmem
      change (k'.succ : ℕ) ≤ (k : ℕ) at this
      simp [k'] at this
    obtain ⟨j', hj'⟩ := href k'.succ
    have hjj' : j ≤ j' := by
      by_contra hlt; push Not at hlt
      exact hnot (hj'.symm ▸ F₀'.strictMono.monotone hlt.le)
    have hsub_succ : F₀'.sub j ≤ F.sub k'.succ := hj'.symm ▸ F₀'.strictMono.monotone hjj'
    have hdiff := hu.2.1 k' v (hsub_succ hv)
    have : specP Q u v = (specP Q u v - v) + v := by abel
    rw [this]; exact (F₀'.sub j).add_mem (hk_le hdiff) hv

/-- **Refined flag splitting**: given a flag splitting `(b, wt)` of `F` and a full flag `F₀'` whose
steps include every step of `F`, there is a splitting `(b', wt')` of `F₀'` whose every basis vector
lies in a single weight space of `(b, wt)` and whose weight-`0` vectors lie in `wtSpan b wt 0`. -/
theorem exists_flagSplitting_refining (hQ : IsNondeg Q) {F F₀' : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (hs : IsFlagSplitting F b wt) (h₀' : F₀'.IsFull)
    (href : ∀ k : Fin (F.len + 1), ∃ j : Fin (F₀'.len + 1), F.sub k = F₀'.sub j) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (b' : Basis κ K V) (wt' : κ → ℤ),
      IsFlagSplitting F₀' b' wt' ∧
      (∀ i, ∃ w, b' i ∈ wtSpan b wt w) ∧
      (∀ i, wt' i = 0 → b' i ∈ wtSpan b wt 0) := by
  classical
  -- Step 1: for each `k : Fin (F.len + 1)`, pick the unique `idxF k : Fin (F₀'.len + 1)` with
  -- `F.sub k = F₀'.sub (idxF k)`.
  choose idxF hidxF using href
  have hidxF_zero : idxF 0 = 0 := by
    have h := hidxF 0
    rw [F.sub_zero] at h
    exact Fin.ext (by have := h₀'.2 (idxF 0); rw [← h, finrank_bot] at this; exact this.symm)
  have hidxF_strictMono : StrictMono idxF := by
    intro a b hab
    by_contra hle; push Not at hle
    exact (F.strictMono hab).not_ge (by rw [hidxF a, hidxF b]; exact F₀'.strictMono.monotone hle)
  -- Step 2: for each positive weight `w = F.len - k` (`k : Fin F.len`), build an adapted basis
  -- of `V_w = wtSpan b wt (F.len - k)` indexed by `{j : Fin F₀'.len // idxF k.castSucc ≤ j ∧ j < idxF k.succ}`.
  -- Actually, even cleaner: for EACH `j : Fin F₀'.len` with `j < idxF (Fin.last F.len)`,
  -- there is a unique `k : Fin F.len` with `idxF k.castSucc ≤ j < idxF k.succ`!
  -- And `F₀'.sub j.succ ⊓ V_w` strictly exceeds `F₀'.sub j.castSucc ⊓ V_w` by dimension 1!
  have hstep_pos : ∀ k : Fin F.len,
      F.sub k.succ = F.sub k.castSucc ⊔ wtSpan b wt ((F.len : ℤ) - k) := by
    intro k
    rw [F.sub_eq_flagWt, F.sub_eq_flagWt]
    ext v
    rw [hs.mem_flagWt_iff, Submodule.mem_sup]
    constructor
    · intro hv
      refine ⟨v - wtProj b wt ((F.len : ℤ) - k) v, ?_, wtProj b wt ((F.len : ℤ) - k) v,
        isHomog_iff_mem_wtSpan.1 (fun i hi => by rw [repr_wtProj, ite_eq_right hi]), by abel⟩
      rw [hs.mem_flagWt_iff]
      intro i hi
      simp only [map_sub, Finsupp.sub_apply, repr_wtProj]
      by_cases heq : wt i = (F.len : ℤ) - k
      · rw [ite_eq_left heq, sub_self]
      · rw [ite_eq_right heq, sub_zero]
        exact hv i (by simp only [Fin.val_succ, Fin.val_castSucc] at hi ⊢; push_cast at hi ⊢; omega)
    · rintro ⟨x, hx, y, hy, rfl⟩ i hi
      rw [hs.mem_flagWt_iff] at hx
      simp only [map_add, Finsupp.add_apply]
      rw [hx i (by simp only [Fin.val_succ, Fin.val_castSucc] at hi ⊢; push_cast at hi ⊢; omega),
        isHomog_of_mem_wtSpan hy i (by simp only [Fin.val_succ] at hi; push_cast at hi; omega),
        add_zero]
  have hdisj_pos : ∀ k : Fin F.len,
      Disjoint (F.sub k.castSucc) (wtSpan b wt ((F.len : ℤ) - k)) := by
    intro k
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    rw [F.sub_eq_flagWt, hs.mem_flagWt_iff] at hv1
    apply b.repr.injective
    ext i
    rw [map_zero, Finsupp.zero_apply]
    by_cases hi : wt i = (F.len : ℤ) - k
    · exact hv1 i (by simp only [Fin.val_castSucc]; omega)
    · exact isHomog_of_mem_wtSpan hv2 i hi
  -- For each `j < idxF (Fin.last F.len)`, pick `e_j ∈ F₀'.sub j.succ ⊓ wtSpan b wt w_j \ F₀'.sub j.castSucc`.
  set jTop : Fin (F₀'.len + 1) := idxF (Fin.last F.len)
  have hj_block : ∀ j : Fin F₀'.len, (j : ℕ) < jTop →
      ∃ k : Fin F.len, (idxF k.castSucc : ℕ) ≤ j ∧ (j : ℕ) < idxF k.succ := by
    intro j hj
    set S := Finset.univ.filter fun k : Fin (F.len + 1) => (idxF k : ℕ) ≤ j
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hidxF_zero]; simp⟩⟩
    set k := S.max' hSne
    have hk_le : (idxF k : ℕ) ≤ j := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
    have hk_lt : (k : ℕ) < F.len := by
      by_contra hge
      have hkl : k = Fin.last F.len := Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
      rw [hkl] at hk_le; change (jTop : ℕ) ≤ j at hk_le; omega
    refine ⟨⟨k, hk_lt⟩, hk_le, ?_⟩
    by_contra hge; push Not at hge
    have hmem : (⟨k, hk_lt⟩ : Fin F.len).succ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩
    have := Finset.le_max' S _ hmem
    change (k : ℕ) + 1 ≤ (k : ℕ) at this
    omega
  choose blockK hblock_lo hblock_hi using hj_block
  have hex_e : ∀ j : {j : Fin F₀'.len // (j : ℕ) < jTop},
      ∃ v : V, v ∈ F₀'.sub j.1.succ ∧ v ∉ F₀'.sub j.1.castSucc ∧
        v ∈ wtSpan b wt ((F.len : ℤ) - blockK j.1 j.2) := by
    intro ⟨j, hj⟩
    set k := blockK j hj
    have hle1 : F.sub k.castSucc ≤ F₀'.sub j.castSucc := by
      rw [hidxF k.castSucc]; exact F₀'.strictMono.monotone (hblock_lo j hj)
    have hle2 : F₀'.sub j.succ ≤ F.sub k.succ := by
      rw [hidxF k.succ]; exact F₀'.strictMono.monotone (hblock_hi j hj)
    have hlt : F₀'.sub j.castSucc < F₀'.sub j.succ := F₀'.strictMono (Fin.castSucc_lt_succ)
    obtain ⟨x, hx1, hx2⟩ := IsConcreteLE.exists_of_lt hlt
    have hx_sup : x ∈ F.sub k.castSucc ⊔ wtSpan b wt ((F.len : ℤ) - k) :=
      hstep_pos k ▸ hle2 hx1
    rw [Submodule.mem_sup] at hx_sup
    obtain ⟨y, hy, z, hz, rfl⟩ := hx_sup
    refine ⟨z, ?_, ?_, hz⟩
    · have hy' : y ∈ F₀'.sub j.succ := hlt.le (hle1 hy)
      have := (F₀'.sub j.succ).sub_mem hx1 hy'
      rwa [add_sub_cancel_left] at this
    · intro hz'
      exact hx2 ((F₀'.sub j.castSucc).add_mem (hle1 hy) hz')
  choose ePos hePos_mem hePos_notMem hePos_wt using hex_e
  -- Check that `ePos` is a basis of `F.top` (hence linearly independent with cardinality `finrank F.top`).
  have hePos_li : LinearIndependent K ePos := by
    rw [linearIndependent_iff']
    intro s c hc
    by_contra hne
    push Not at hne
    set t := s.filter fun j => c j ≠ 0
    have htne : t.Nonempty := by
      obtain ⟨j, hj, hcj⟩ := hne
      exact ⟨j, Finset.mem_filter.2 ⟨hj, hcj⟩⟩
    -- Pick `j_max` maximizing `j.1.val` in `t`.
    let jMax := t.max' htne
    have hjMax_t : jMax ∈ t := Finset.max'_mem t htne
    have hcMax : c jMax ≠ 0 := (Finset.mem_filter.1 hjMax_t).2
    have hsum_mem : ∑ j ∈ s.erase jMax, c j • ePos j ∈ F₀'.sub jMax.1.castSucc := by
      refine Submodule.sum_mem _ fun j hj => ?_
      by_cases hcj : c j = 0
      · rw [hcj, zero_smul]; exact Submodule.zero_mem _
      · have hjt : j ∈ t := Finset.mem_filter.2 ⟨(Finset.mem_erase.1 hj).2, hcj⟩
        have hle : j ≤ jMax := Finset.le_max' t j hjt
        have hlt : (j.1 : ℕ) < (jMax.1 : ℕ) :=
          lt_of_le_of_ne hle (fun h => (Finset.mem_erase.1 hj).1 (Subtype.ext (Fin.ext h)))
        exact Submodule.smul_mem _ _ (F₀'.strictMono.monotone (show j.1.succ ≤ jMax.1.castSucc by
          exact hlt) (hePos_mem j))
    have hceq : c jMax • ePos jMax = -(∑ j ∈ s.erase jMax, c j • ePos j) := by
      have := Finset.add_sum_erase s (fun j => c j • ePos j) (Finset.mem_filter.1 hjMax_t).1
      rw [hc] at this
      exact eq_neg_of_add_eq_zero_left this
    have he_mem : ePos jMax ∈ F₀'.sub jMax.1.castSucc := by
      have := (F₀'.sub jMax.1.castSucc).smul_mem (c jMax)⁻¹ ((F₀'.sub jMax.1.castSucc).neg_mem hsum_mem)
      rwa [← hceq, smul_smul, inv_mul_cancel₀ hcMax, one_smul] at this
    exact hePos_notMem jMax he_mem
  have hePos_span_top : Submodule.span K (Set.range ePos) = F.top := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [IsotropicFlag.top, hidxF (Fin.last F.len)]
      exact F₀'.strictMono.monotone (show j.1.succ ≤ jTop from j.2) (hePos_mem j)
    · rw [finrank_span_eq_card hePos_li, IsotropicFlag.top, hidxF (Fin.last F.len), h₀'.2 jTop]
      have hcard : Fintype.card {j : Fin F₀'.len // (j : ℕ) < jTop} = (jTop : ℕ) := by
        refine Fintype.card_congr
          { toFun := fun ⟨j, hj⟩ => ⟨j, hj⟩
            invFun := fun ⟨n, hn⟩ => ⟨⟨n, lt_of_lt_of_le hn (Nat.le_of_lt_succ jTop.isLt)⟩, hn⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl } |>.trans (Fintype.card_fin _)
      exact hcard
  -- Step 3: build `bform`-dual basis `fNeg` in `⨁_{w < 0} wtSpan b wt w`, with each `fNeg j`
  -- lying in `wtSpan b wt (-((F.len : ℤ) - blockK j))`!
  -- For each `j`, extend `ePos`-coord `j` by `0` on `wtSpan b wt 0` and on all `wtSpan b wt w` with `w < 0`
  -- and project the `bform`-dual vector onto `wtSpan b wt (-w_j)`.
  have hex_f : ∀ j : {j : Fin F₀'.len // (j : ℕ) < jTop},
      ∃ v : V, v ∈ wtSpan b wt (-((F.len : ℤ) - blockK j.1 j.2)) ∧
        ∀ j' : {j : Fin F₀'.len // (j : ℕ) < jTop}, bform Q v (ePos j') = if j' = j then 1 else 0 := by
    intro j
    let bTop : Basis {j : Fin F₀'.len // (j : ℕ) < jTop} K F.top :=
      Basis.span hePos_li |>.map (LinearEquiv.ofEq _ _ hePos_span_top)
    have hbTop : ∀ j', (bTop j' : V) = ePos j' := fun j' => by
      simp [bTop, Basis.span_apply]
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (bTop.coord j)
    set v₀ : V := ((bform Q).toDual hQ).symm φ
    set v : V := wtProj b wt (-((F.len : ℤ) - blockK j.1 j.2)) v₀
    refine ⟨v, isHomog_iff_mem_wtSpan.1 fun i hi => by rw [repr_wtProj, ite_eq_right hi], fun j' => ?_⟩
    have hpair : bform Q v₀ (ePos j') = if j' = j then 1 else 0 := by
      have h1 := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hQ) φ (ePos j')
      have h2 := congr($hφ (⟨ePos j', hePos_span_top ▸ Submodule.subset_span ⟨j', rfl⟩⟩ : F.top))
      have h3 : (⟨ePos j', hePos_span_top ▸ Submodule.subset_span ⟨j', rfl⟩⟩ : F.top) = bTop j' :=
        Subtype.ext (hbTop j').symm
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h2
      rw [h3, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply] at h2
      exact h1.trans h2
    -- Split `v₀ = ∑_w wtProj b wt w v₀`; only `w = -((F.len : ℤ) - blockK j')` pairs non-trivially with `ePos j'`.
    have hsplit_v₀ : v₀ = ∑ w ∈ Finset.univ.image wt, wtProj b wt w v₀ := by
      apply b.repr.injective; ext i
      rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single (wt i)]
      · rw [repr_wtProj, ite_eq_left rfl]
      · intro u _ hu; rw [repr_wtProj, ite_eq_right hu.symm]
      · intro hi; exact (hi (Finset.mem_image_of_mem wt (Finset.mem_univ i))).elim
    by_cases hwk : blockK j'.1 j'.2 = blockK j.1 j.2
    · rw [← hpair]
      conv_rhs => rw [hsplit_v₀]
      rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single (-((F.len : ℤ) - blockK j.1 j.2))]
      · intro u _ hu
        exact bform_eq_zero_of_mem_wtSpan hs.orth
          (isHomog_iff_mem_wtSpan.1 fun i hi => by rw [repr_wtProj, ite_eq_right hi])
          (hePos_wt j') (by rw [hwk]; omega)
      · intro hnot
        have hv0 : wtProj b wt (-((F.len : ℤ) - ↑(blockK j.1 j.2))) v₀ = 0 := by
          rw [wtProj_eq_zero_of_forall_ne (fun i hi => hnot (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)),
            LinearMap.zero_apply]
        change bform Q (wtProj b wt (-((F.len : ℤ) - ↑(blockK j.1 j.2))) v₀) (ePos j') = 0
        rw [hv0, map_zero, LinearMap.zero_apply]
    · have hne : j' ≠ j := fun h => hwk (congrArg (fun x : {j : Fin F₀'.len // (j : ℕ) < jTop} =>
        blockK x.1 x.2) h)
      rw [ite_eq_right hne]
      exact bform_eq_zero_of_mem_wtSpan hs.orth
        (isHomog_iff_mem_wtSpan.1 fun i hi => by rw [repr_wtProj, ite_eq_right hi])
        (hePos_wt j') (by intro h0; apply hwk; exact Fin.ext (by omega))
  choose fNeg hfNeg_wt hfNeg_bform using hex_f
  -- Step 4: on `V₀ := wtSpan b wt 0`, induce the full isotropic flag `F_res` from `F₀'` above `jTop`.
  set V₀ := wtSpan b wt 0
  have hQ₀ : IsNondeg (Q.comp V₀.subtype) := isNondeg_comp_wtSpan_zero hQ hs.orth
  set mRes := F₀'.len - jTop
  have hmRes : (jTop : ℕ) + mRes = F₀'.len := Nat.add_sub_of_le (Nat.le_of_lt_succ jTop.isLt)
  -- `F₀'.sub (jTop + r) = F.top ⊔ (F₀'.sub (jTop + r) ⊓ V₀)` since `F₀'.sub (jTop + r) ≤ F.topᗮ = F.top ⊔ V₀`.
  have hFtop_orth : (bform Q).orthogonal F.top = F.top ⊔ V₀ := by
    rw [← F.flagWt_zero, ← F.flagWt_one]
    ext v
    rw [hs.mem_flagWt_iff, Submodule.mem_sup]
    constructor
    · intro hv
      refine ⟨v - wtProj b wt 0 v, ?_, wtProj b wt 0 v,
        isHomog_iff_mem_wtSpan.1 (fun i hi => by rw [repr_wtProj, ite_eq_right hi]), by abel⟩
      rw [hs.mem_flagWt_iff]
      intro i hi
      simp only [map_sub, Finsupp.sub_apply, repr_wtProj]
      by_cases h0 : wt i = 0
      · rw [ite_eq_left h0, sub_self]
      · rw [ite_eq_right h0, sub_zero]; exact hv i (by omega)
    · rintro ⟨x, hx, y, hy, rfl⟩ i hi
      rw [hs.mem_flagWt_iff] at hx
      simp only [map_add, Finsupp.add_apply]
      rw [hx i (by omega), isHomog_of_mem_wtSpan hy i (by omega), add_zero]
  have hdisj_top_V0 : Disjoint F.top V₀ := by
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    rw [← F.flagWt_one, hs.mem_flagWt_iff] at hv1
    apply b.repr.injective; ext i
    rw [map_zero, Finsupp.zero_apply]
    by_cases h0 : wt i = 0
    · exact hv1 i (by omega)
    · exact isHomog_of_mem_wtSpan hv2 i h0
  have hsub_res_eq : ∀ r : Fin (mRes + 1),
      F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩ =
        F.top ⊔ (F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩ ⊓ V₀) := by
    intro r
    have hle1 : F.top ≤ F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩ := by
      rw [IsotropicFlag.top, hidxF (Fin.last F.len)]
      exact F₀'.strictMono.monotone (show jTop ≤ ⟨(jTop : ℕ) + r, by omega⟩ from Nat.le_add_right _ _)
    have hle2 : F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩ ≤ F.top ⊔ V₀ := by
      rw [← hFtop_orth]
      intro v hv z hz
      exact bform_eq_zero_of_isTotallyIsotropic (F₀'.isotropic _) (hle1 hz) hv
    exact le_antisymm (fun v hv => by
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (hle2 hv)
      refine Submodule.mem_sup.2 ⟨x, hx, y, ⟨?_, hy⟩, rfl⟩
      have := (F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩).sub_mem hv (hle1 hx)
      rwa [add_sub_cancel_left] at this)
      (sup_le hle1 inf_le_left)
  let F_res : IsotropicFlag (Q.comp V₀.subtype) :=
    { len := mRes
      sub := fun r => (F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩).comap V₀.subtype
      sub_zero := by
        rw [eq_bot_iff]; rintro ⟨v, hv0⟩ hv
        rw [Submodule.mem_comap, Submodule.subtype_apply, show (⟨(jTop : ℕ) + (0 : Fin (mRes + 1)), _⟩ : Fin (F₀'.len + 1)) = jTop by ext; simp,
          ← hidxF (Fin.last F.len)] at hv
        exact (Submodule.mem_bot K).2 (Subtype.ext (Submodule.disjoint_def.1 hdisj_top_V0 v hv hv0))
      strictMono := by
        intro r₁ r₂ hr
        refine lt_of_le_of_ne (Submodule.comap_mono (F₀'.strictMono.monotone (by
          change (jTop : ℕ) + r₁ ≤ (jTop : ℕ) + r₂; omega))) fun heq => ?_
        have hinf : F₀'.sub ⟨(jTop : ℕ) + r₁, by omega⟩ ⊓ V₀ =
            F₀'.sub ⟨(jTop : ℕ) + r₂, by omega⟩ ⊓ V₀ := by
          have := congrArg (Submodule.map V₀.subtype) heq
          simpa [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm] using this
        have heq' : F₀'.sub ⟨(jTop : ℕ) + r₁, by omega⟩ = F₀'.sub ⟨(jTop : ℕ) + r₂, by omega⟩ := by
          rw [hsub_res_eq r₁, hsub_res_eq r₂, hinf]
        exact (F₀'.strictMono (show (⟨(jTop : ℕ) + r₁, by omega⟩ : Fin (F₀'.len + 1)) <
          ⟨(jTop : ℕ) + r₂, by omega⟩ by change (jTop : ℕ) + r₁ < (jTop : ℕ) + r₂; omega)).ne heq'
      isotropic := fun r ⟨v, _⟩ hv => F₀'.isotropic _ v hv }
  obtain ⟨ι₀, _, _, b_res, wt_res, hs_res⟩ := exists_flagSplitting hQ₀ F_res
  -- Step 5: stack `ePos`, `b_res`, `fNeg` into a single basis `b'` on `Fin (finrank K V)` (in `Type`)!
  let PIdx := {j : Fin F₀'.len // (j : ℕ) < jTop}
  let rawIdx := (PIdx ⊕ PIdx) ⊕ ι₀
  let rawVec : rawIdx → V := fun x =>
    match x with
    | Sum.inl (Sum.inl j) => ePos j
    | Sum.inl (Sum.inr j) => fNeg j
    | Sum.inr i => (b_res i : V)
  let rawWt : rawIdx → ℤ := fun x =>
    match x with
    | Sum.inl (Sum.inl j) => (F₀'.len : ℤ) - (j.1 : ℕ)
    | Sum.inl (Sum.inr j) => -((F₀'.len : ℤ) - (j.1 : ℕ))
    | Sum.inr i => wt_res i
  -- Check `rawVec` is a basis of `V` (`rawVec` is linearly independent and spans `V`).
  have hraw_orth : ∀ x y : rawIdx, rawWt x + rawWt y ≠ 0 →
      bform Q (rawVec x) (rawVec y) = 0 := by
    intro x y hne
    rcases x with (j₁ | j₁) | i₁ <;> rcases y with (j₂ | j₂) | i₂
    · change bform Q (ePos j₁) (ePos j₂) = 0
      exact bform_eq_zero_of_isTotallyIsotropic (F.isotropic (Fin.last F.len))
        (show ePos j₁ ∈ F.top from hePos_span_top ▸ Submodule.subset_span (Set.mem_range_self j₁))
        (show ePos j₂ ∈ F.top from hePos_span_top ▸ Submodule.subset_span (Set.mem_range_self j₂))
    · change bform Q (ePos j₁) (fNeg j₂) = 0
      rw [bform_comm, hfNeg_bform]
      have hne' : j₁ ≠ j₂ := fun h => hne (by subst h; simp [rawWt])
      rw [ite_eq_right hne']
    · exact bform_eq_zero_of_mem_wtSpan hs.orth (hePos_wt j₁) (b_res i₂).2 (by
        have := (blockK j₁.1 j₁.2).isLt; omega)
    · change bform Q (fNeg j₁) (ePos j₂) = 0
      rw [hfNeg_bform]
      have hne' : j₂ ≠ j₁ := fun h => hne (by subst h; simp [rawWt])
      rw [ite_eq_right hne']
    · exact bform_eq_zero_of_mem_wtSpan hs.orth (hfNeg_wt j₁) (hfNeg_wt j₂) (by
        have h1 := (blockK j₁.1 j₁.2).isLt; have h2 := (blockK j₂.1 j₂.2).isLt; omega)
    · exact bform_eq_zero_of_mem_wtSpan hs.orth (hfNeg_wt j₁) (b_res i₂).2 (by
        have := (blockK j₁.1 j₁.2).isLt; omega)
    · exact bform_eq_zero_of_mem_wtSpan hs.orth (b_res i₁).2 (hePos_wt j₂) (by
        have := (blockK j₂.1 j₂.2).isLt; omega)
    · exact bform_eq_zero_of_mem_wtSpan hs.orth (b_res i₁).2 (hfNeg_wt j₂) (by
        have := (blockK j₂.1 j₂.2).isLt; omega)
    · exact hs_res.orth i₁ i₂ hne
  have hraw_li : LinearIndependent K rawVec := by
    rw [linearIndependent_iff']
    intro s c hc x hx
    -- Pair `hc` against the dual vector of `rawVec x`!
    rcases x with (j | j) | i
    · have h0 := congrArg (bform Q (fNeg j)) hc
      rw [map_zero, map_sum] at h0
      rw [Finset.sum_eq_single (Sum.inl (Sum.inl j))] at h0
      · rw [map_smul, smul_eq_mul] at h0
        change c (Sum.inl (Sum.inl j)) * bform Q (fNeg j) (ePos j) = 0 at h0
        rw [hfNeg_bform, ite_eq_left rfl, mul_one] at h0
        exact h0
      · intro y _ hy
        rw [map_smul, smul_eq_mul]
        have hne : rawWt (Sum.inl (Sum.inr j)) + rawWt y ≠ 0 := by
          rcases y with (j' | j') | i'
          · intro h0'; apply hy; congr 2; exact Subtype.ext (Fin.ext (by simp [rawWt] at h0'; omega))
          · simp only [rawWt]; have h1 := j.1.isLt; have h2 := j'.1.isLt; omega
          · simp only [rawWt]; have h1 := j.2; have h2 : wt_res i' ≤ mRes := hs_res.wt_le i'; omega
        rw [hraw_orth (Sum.inl (Sum.inr j)) y hne, mul_zero]
      · intro hnot; exact (hnot hx).elim
    · have h0 := congrArg (bform Q (ePos j)) hc
      rw [map_zero, map_sum] at h0
      rw [Finset.sum_eq_single (Sum.inl (Sum.inr j))] at h0
      · rw [map_smul, smul_eq_mul] at h0
        change c (Sum.inl (Sum.inr j)) * bform Q (ePos j) (fNeg j) = 0 at h0
        rw [bform_comm, hfNeg_bform, ite_eq_left rfl, mul_one] at h0
        exact h0
      · intro y _ hy
        rw [map_smul, smul_eq_mul]
        have hne : rawWt (Sum.inl (Sum.inl j)) + rawWt y ≠ 0 := by
          rcases y with (j' | j') | i'
          · simp only [rawWt]; have h1 := j.1.isLt; have h2 := j'.1.isLt; omega
          · intro h0'; apply hy; congr 2; exact Subtype.ext (Fin.ext (by simp [rawWt] at h0'; omega))
          · simp only [rawWt]; have h1 := j.2; have h2 : -(mRes : ℤ) ≤ wt_res i' := hs_res.neg_len_le i'; omega
        rw [hraw_orth (Sum.inl (Sum.inl j)) y hne, mul_zero]
      · intro hnot; exact (hnot hx).elim
    · -- Project `hc` onto `V₀` via `wtProj b wt 0`, then use `b_res.linearIndependent`!
      have hproj := congrArg (wtProj b wt 0) hc
      rw [map_zero, map_sum] at hproj
      have hterm : ∀ y : rawIdx, wtProj b wt 0 (c y • rawVec y) =
          match y with
          | Sum.inl _ => 0
          | Sum.inr i' => c (Sum.inr i') • (b_res i' : V) := fun y => by
        rw [map_smul]
        rcases y with (j | j) | i'
        · rw [wtProj_apply_of_mem_wtSpan (hePos_wt j) 0,
            ite_eq_right (by have := (blockK j.1 j.2).isLt; omega), smul_zero]
        · rw [wtProj_apply_of_mem_wtSpan (hfNeg_wt j) 0,
            ite_eq_right (by have := (blockK j.1 j.2).isLt; omega), smul_zero]
        · rw [wtProj_apply_of_mem_wtSpan (b_res i').2 0, ite_eq_left rfl]
      simp_rw [hterm] at hproj
      set s₀ : Finset ι₀ := s.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
      have hsum0 : ∑ i' ∈ s₀, c (Sum.inr i') • (b_res i' : V) = 0 := by
        rw [← hproj]
        symm
        rw [← Finset.sum_filter_add_sum_filter_not s (fun y : rawIdx => y.isRight)]
        have hleft0 : ∑ y ∈ s.filter (fun y : rawIdx => ¬ y.isRight),
            (match y with | Sum.inl _ => (0 : V) | Sum.inr i' => c (Sum.inr i') • (b_res i' : V)) =
            0 :=
          Finset.sum_eq_zero fun y hy => by
            rcases y with _ | i'
            · rfl
            · simp at hy
        rw [hleft0, add_zero]
        refine Finset.sum_bij (fun y _ => match y with | Sum.inr i' => i' | Sum.inl _ => i)
          ?_ ?_ ?_ ?_
        · intro y hy
          rcases y with _ | i'
          · simp at hy
          · exact Finset.mem_preimage.2 (Finset.mem_filter.1 hy).1
        · intro y₁ hy₁ y₂ hy₂ heq
          rcases y₁ with _ | i₁ <;> rcases y₂ with _ | i₂
          · simp at hy₁
          · simp at hy₁
          · simp at hy₂
          · exact congrArg Sum.inr heq
        · intro i' hi'
          exact ⟨Sum.inr i', Finset.mem_filter.2 ⟨Finset.mem_preimage.1 hi', rfl⟩, rfl⟩
        · intro y hy; rcases y with _ | i' <;> simp at hy ⊢
      have hsum0' : ∑ i' ∈ s₀, c (Sum.inr i') • b_res i' = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        simpa only [Submodule.coe_smul] using hsum0
      exact linearIndependent_iff'.1 b_res.linearIndependent s₀ (fun i' => c (Sum.inr i'))
        hsum0' i (Finset.mem_preimage.2 hx)
  -- Card of `rawIdx` equals `finrank K V`.
  have hcard_raw : Fintype.card rawIdx = finrank K V := by
    have hcard_p : Fintype.card PIdx = finrank K F.top := by
      rw [← hePos_span_top, finrank_span_eq_card hePos_li]
    have hcard_0 : Fintype.card ι₀ = finrank K V₀ := (Module.finrank_eq_card_basis b_res).symm
    have hcard_b : finrank K V = Fintype.card ι := Module.finrank_eq_card_basis b
    have hcard_top_wt : finrank K F.top = Fintype.card {i : ι // 1 ≤ wt i} := by
      have htop_eq : F.top = Submodule.span K (Set.range (b ∘ (Subtype.val : {i : ι // 1 ≤ wt i} → ι))) := by
        ext v; rw [← F.flagWt_one, hs.mem_flagWt_iff, Submodule.mem_span_range_iff_exists_fun]
        constructor
        · intro hv
          refine ⟨fun j => b.repr v j.1, ?_⟩
          conv_rhs => rw [← b.sum_repr v]
          change ∑ a : {i : ι // 1 ≤ wt i}, b.repr v a.1 • b a.1 = _
          rw [← Finset.sum_subtype (Finset.univ.filter fun i => 1 ≤ wt i)
            (by intro i; simp) (fun i => b.repr v i • b i)]
          refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
          rw [hv i hi, zero_smul]
        · rintro ⟨c, rfl⟩ i hi
          rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Function.comp_apply, map_smul, Finsupp.smul_apply, Basis.repr_self,
            Finsupp.single_apply, smul_eq_mul]
          have hne : j.1 ≠ i := fun h => by have := j.2; subst h; omega
          rw [ite_eq_right hne, mul_zero]
      rw [htop_eq, finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)]
    have hcard_V0_wt : finrank K V₀ = Fintype.card {i : ι // wt i = 0} := by
      have hV0_eq : V₀ = Submodule.span K (Set.range (b ∘ (Subtype.val : {i : ι // wt i = 0} → ι))) := by
        simp only [V₀, wtSpan]; congr 1; ext v; simp
      rw [hV0_eq, finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)]
    have hcard_pos_eq_neg : Fintype.card {i : ι // 1 ≤ wt i} = Fintype.card {i : ι // wt i ≤ -1} := by
      have hp : Fintype.card {i : ι // 1 ≤ wt i} =
          ∑ w ∈ Finset.Icc (1 : ℤ) F.len, Fintype.card {i : ι // wt i = w} := by
        simp_rw [Fintype.card_subtype]
        rw [← Finset.card_biUnion]
        · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_Icc]
          exact ⟨fun h => ⟨wt i, ⟨h, hs.wt_le i⟩, rfl⟩, fun ⟨_, hw, heq⟩ => heq ▸ hw.1⟩
        · intro a _ b _ hab
          exact Finset.disjoint_filter.2 fun i _ ha hb => hab (ha.symm.trans hb)
      have hn : Fintype.card {i : ι // wt i ≤ -1} =
          ∑ w ∈ Finset.Icc (1 : ℤ) F.len, Fintype.card {i : ι // wt i = -w} := by
        simp_rw [Fintype.card_subtype]
        rw [← Finset.card_biUnion]
        · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_Icc]
          exact ⟨fun h => ⟨-wt i, ⟨by omega, by have := hs.neg_len_le i; omega⟩, by omega⟩,
            fun ⟨w, hw, heq⟩ => by omega⟩
        · intro a _ b _ hab
          exact Finset.disjoint_filter.2 fun i _ ha hb => hab (by omega)
      rw [hp, hn]
      exact Finset.sum_congr rfl fun w _ => (hs.card_wt_neg hQ w).symm
    have hpart : Fintype.card ι =
        Fintype.card {i : ι // 1 ≤ wt i} + Fintype.card {i : ι // wt i ≤ -1} +
          Fintype.card {i : ι // wt i = 0} := by
      rw [← Fintype.card_sum, ← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun i => if h : 1 ≤ wt i then Sum.inl (Sum.inl ⟨i, h⟩)
            else if h' : wt i ≤ -1 then Sum.inl (Sum.inr ⟨i, h'⟩)
            else Sum.inr ⟨i, by omega⟩
          invFun := fun s => s.elim (fun s' => s'.elim Subtype.val Subtype.val) Subtype.val
          left_inv := fun i => by
            dsimp only
            split_ifs <;> rfl
          right_inv := fun s => by
            rcases s with (⟨i, h⟩ | ⟨i, h⟩) | ⟨i, h⟩
            · simp [h]
            · simp [show ¬ 1 ≤ wt i by omega, h]
            · simp [show ¬ 1 ≤ wt i by omega, show ¬ wt i ≤ -1 by omega] }
    change Fintype.card ((PIdx ⊕ PIdx) ⊕ ι₀) = finrank K V
    rw [Fintype.card_sum, Fintype.card_sum, hcard_p, hcard_0, hcard_b, hpart, ← hcard_pos_eq_neg,
      hcard_top_wt, hcard_V0_wt]
  have hraw_span : ⊤ ≤ Submodule.span K (Set.range rawVec) :=
    le_of_eq (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hraw_li).trans hcard_raw)).symm
  let bRaw : Basis rawIdx K V := Basis.mk hraw_li hraw_span
  have hbRaw_apply : ∀ x, bRaw x = rawVec x := fun x => Basis.mk_apply hraw_li hraw_span x
  have hgRaw : IsWtGrading Q bRaw rawWt F₀'.len :=
    { orth := fun x y h => by rw [hbRaw_apply, hbRaw_apply]; exact hraw_orth x y h
      sum_wt := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        change (∑ j : PIdx, ((F₀'.len : ℤ) - (j.1 : ℕ))) +
            (∑ j : PIdx, -((F₀'.len : ℤ) - (j.1 : ℕ))) + ∑ i : ι₀, wt_res i = 0
        rw [Finset.sum_neg_distrib, add_neg_cancel, zero_add, hs_res.sum_wt]
      wt_le := fun x => by
        rcases x with (j | j) | i
        · simp only [rawWt]; omega
        · simp only [rawWt]; have := j.1.isLt; omega
        · simp only [rawWt]; have : wt_res i ≤ mRes := hs_res.wt_le i; omega
      exists_wt_eq := fun w hw1 hw2 => by
        by_cases hwm : w ≤ mRes
        · obtain ⟨i, hi⟩ := hs_res.exists_wt_eq hw1 hwm
          exact ⟨Sum.inr i, hi⟩
        · have hjlt : F₀'.len - w.toNat < F₀'.len := by omega
          have hjtop : F₀'.len - w.toNat < (jTop : ℕ) := by omega
          exact ⟨Sum.inl (Sum.inl ⟨⟨F₀'.len - w.toNat, hjlt⟩, hjtop⟩), by simp only [rawWt]; omega⟩ }
  -- Show `(hgRaw.flag hQ).sub s = F₀'.sub s` for every `s`, hence `IsFlagSplitting F₀' bRaw rawWt`!
  have hsub_eq : ∀ s : Fin (F₀'.len + 1), (hgRaw.flag hQ).sub s = F₀'.sub s := by
    intro s
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · change Submodule.span K (bRaw '' {x | (F₀'.len : ℤ) + 1 - s ≤ rawWt x}) ≤ F₀'.sub s
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [hbRaw_apply]
      simp only [Set.mem_ofPred_eq] at hx
      rcases x with (j | j) | i
      · simp only [rawWt] at hx
        exact F₀'.strictMono.monotone (show j.1.succ ≤ s by
          change (j.1 : ℕ) + 1 ≤ (s : ℕ); omega) (hePos_mem j)
      · simp only [rawWt] at hx
        have h1 := j.1.isLt; have h2 := s.isLt; omega
      · simp only [rawWt] at hx
        have hres_mem := hs_res.mem i
        have hwi : 1 ≤ wt_res i := by have := s.isLt; omega
        have hwi_le : wt_res i ≤ mRes := hs_res.wt_le i
        rw [F_res.flagWt_of_pos hwi] at hres_mem
        change (b_res i : V) ∈ F₀'.sub _ at hres_mem
        refine F₀'.strictMono.monotone ?_ hres_mem
        change (jTop : ℕ) + (F_res.idx (mRes + 1 - wt_res i) : ℕ) ≤ (s : ℕ)
        simp only [IsotropicFlag.idx]
        omega
    · rw [h₀'.2 s]
      have hsp : (hgRaw.flag hQ).sub s =
          Submodule.span K (Set.range (bRaw ∘
            (Subtype.val : {x : rawIdx // (F₀'.len : ℤ) + 1 - s ≤ rawWt x} → rawIdx))) := by
        change Submodule.span K (bRaw '' _) = _; congr 1; ext v; simp
      rw [hsp, finrank_span_eq_card (bRaw.linearIndependent.comp _ Subtype.val_injective)]
      have hres_full : F_res.IsFull := by
        have hres_dim : ∀ r : Fin (mRes + 1), finrank K (F_res.sub r) = (r : ℕ) := by
          intro r
          have h1 := hsub_res_eq r
          have hdisj : Disjoint F.top (F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩ ⊓ V₀) :=
            hdisj_top_V0.mono_right inf_le_right
          have hfr := Submodule.finrank_sup_add_finrank_inf_eq F.top
            (F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩ ⊓ V₀)
          rw [← h1, hdisj.eq_bot, finrank_bot, add_zero, h₀'.2, IsotropicFlag.top,
            hidxF (Fin.last F.len), h₀'.2 jTop] at hfr
          dsimp only at hfr
          have hmap : finrank K (F_res.sub r) =
              finrank K ↥(F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩ ⊓ V₀) := by
            rw [← Submodule.finrank_map_subtype_eq V₀ (F_res.sub r)]
            change finrank K ↥(Submodule.map V₀.subtype
              ((F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩).comap V₀.subtype)) = _
            rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
          omega
        have hres_len : mRes = wittIndex (Q.comp V₀.subtype) := by
          refine le_antisymm ?_ ?_
          · have : finrank K (F_res.sub (Fin.last mRes)) ≤ wittIndex (Q.comp V₀.subtype) :=
              le_csSup (wittIndex_bdd _) ⟨_, F_res.isotropic (Fin.last mRes), rfl⟩
            rw [hres_dim (Fin.last mRes), Fin.val_last] at this
            exact this
          · obtain ⟨U, hUiso, hUdim⟩ := exists_wittIndex (Q.comp V₀.subtype)
            set U' : Submodule K V := F.top ⊔ U.map V₀.subtype
            have hU'iso : IsTotallyIsotropic Q U' := by
              intro u hu
              obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
              obtain ⟨⟨v, hv0⟩, hvU, rfl⟩ := Submodule.mem_map.1 hy
              have hzv : bform Q z v = 0 :=
                (hFtop_orth ▸ Submodule.mem_sup_right hv0 : v ∈ (bform Q).orthogonal F.top) z hz
              have hQv : Q (V₀.subtype ⟨v, hv0⟩) = 0 := hUiso _ hvU
              rw [QuadraticMap.map_add (⇑Q), F.isotropic _ z hz, zero_add, hQv, zero_add,
                polar_eq_two_mul_bform, Submodule.subtype_apply, hzv, mul_zero]
            have hle : finrank K ↥(F.top ⊔ U.map V₀.subtype) ≤ wittIndex Q :=
              le_csSup (wittIndex_bdd Q) ⟨U', hU'iso, rfl⟩
            have hdisj : Disjoint F.top (U.map V₀.subtype) :=
              hdisj_top_V0.mono_right (fun x hx => by obtain ⟨⟨v, hv0⟩, _, rfl⟩ := hx; exact hv0)
            have hfr := Submodule.finrank_sup_add_finrank_inf_eq F.top (U.map V₀.subtype)
            rw [hdisj.eq_bot, finrank_bot, add_zero, IsotropicFlag.top, hidxF (Fin.last F.len),
              h₀'.2 jTop, Submodule.finrank_map_subtype_eq V₀ U, hUdim] at hfr
            rw [IsotropicFlag.top, hidxF (Fin.last F.len)] at hle
            have := h₀'.1
            have hm : mRes = F₀'.len - (jTop : ℕ) := rfl
            omega
        exact ⟨hres_len, hres_dim⟩
      have hraw_card_pos : ∀ w : ℤ, 1 ≤ w → w ≤ F₀'.len →
          Fintype.card {x : rawIdx // rawWt x = w} = 1 := by
        intro w hw1 hw2
        by_cases hwm : w ≤ mRes
        · have h1 := hs_res.card_wt_eq_one_of_isFull hQ₀ hres_full hw1 hwm
          refine (Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => match x with
                | Sum.inl (Sum.inl j) => absurd hx (by simp only [rawWt]; have := j.2; omega)
                | Sum.inl (Sum.inr j) => absurd hx (by simp only [rawWt]; have := j.1.isLt; omega)
                | Sum.inr i => ⟨i, hx⟩
              invFun := fun ⟨i, hi⟩ => ⟨Sum.inr i, hi⟩
              left_inv := fun ⟨x, hx⟩ => by
                rcases x with (j | j) | i
                · exfalso; simp only [rawWt] at hx; have := j.2; omega
                · exfalso; simp only [rawWt] at hx; have := j.1.isLt; omega
                · rfl
              right_inv := fun ⟨_, _⟩ => rfl }).trans h1
        · have hjlt : F₀'.len - w.toNat < F₀'.len := by omega
          have hjtop : F₀'.len - w.toNat < (jTop : ℕ) := by omega
          let j₀ : PIdx := ⟨⟨F₀'.len - w.toNat, hjlt⟩, hjtop⟩
          have hj₀ : rawWt (Sum.inl (Sum.inl j₀)) = w := by simp only [rawWt, j₀]; omega
          have : Unique {x : rawIdx // rawWt x = w} :=
            { default := ⟨Sum.inl (Sum.inl j₀), hj₀⟩
              uniq := fun ⟨x, hx⟩ => by
                apply Subtype.ext
                rcases x with (j | j) | i
                · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (Fin.ext (by
                    simp only [rawWt] at hx; change (j.1 : ℕ) = F₀'.len - w.toNat; omega)))
                · exfalso; simp only [rawWt] at hx; have := j.1.isLt; omega
                · exfalso; simp only [rawWt] at hx; have : wt_res i ≤ mRes := hs_res.wt_le i; omega }
          exact Fintype.card_unique
      have hpart_s : Fintype.card {x : rawIdx // (F₀'.len : ℤ) + 1 - s ≤ rawWt x} =
          ∑ w ∈ Finset.Icc ((F₀'.len : ℤ) + 1 - s) F₀'.len,
            Fintype.card {x : rawIdx // rawWt x = w} := by
        simp_rw [Fintype.card_subtype]
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_Icc]
          exact ⟨fun h => ⟨rawWt x, ⟨h, hgRaw.wt_le x⟩, rfl⟩, fun ⟨_, hw, heq⟩ => heq ▸ hw.1⟩
        · intro a _ b _ hab
          exact Finset.disjoint_filter.2 fun x _ ha hb => hab (ha.symm.trans hb)
      rw [hpart_s, Finset.sum_congr rfl fun w hw => hraw_card_pos w (by
        rw [Finset.mem_Icc] at hw; have := s.isLt; omega) (Finset.mem_Icc.1 hw).2,
        Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc]
      have := s.isLt; omega
  have hflagWt_eq : ∀ w : ℤ, flagWt (hgRaw.flag hQ) w = flagWt F₀' w := by
    intro w
    by_cases hw : 1 ≤ w
    · rw [(hgRaw.flag hQ).flagWt_of_pos hw, F₀'.flagWt_of_pos hw]; exact hsub_eq _
    · rw [(hgRaw.flag hQ).flagWt_of_nonpos (by omega), F₀'.flagWt_of_nonpos (by omega)]
      congr 1; exact hsub_eq _
  have hsRaw0 := hgRaw.isFlagSplitting_flag hQ
  have hsRaw : IsFlagSplitting F₀' bRaw rawWt :=
    { mem := fun i => hflagWt_eq _ ▸ hsRaw0.mem i
      repr_eq_zero := fun w v hv i hi => hsRaw0.repr_eq_zero w v (hflagWt_eq w ▸ hv) i hi
      orth := hsRaw0.orth
      sum_wt := hsRaw0.sum_wt }
  -- Reindex `rawIdx ≃ Fin (Fintype.card rawIdx)` so `κ : Type`.
  let eFin : rawIdx ≃ Fin (Fintype.card rawIdx) := Fintype.equivFin rawIdx
  have hre : (bRaw.reindex eFin).unitsSMul (fun _ => (1 : Kˣ)) = bRaw.reindex eFin := by
    ext i; simp [Basis.unitsSMul_apply]
  refine ⟨Fin (Fintype.card rawIdx), inferInstance, inferInstance, bRaw.reindex eFin,
    rawWt ∘ eFin.symm, hre ▸ hsRaw.reindexUnits eFin (fun _ => 1), ?_, ?_⟩
  · intro i
    rw [Basis.reindex_apply, hbRaw_apply]
    rcases eFin.symm i with (j | j) | l
    · exact ⟨_, hePos_wt j⟩
    · exact ⟨_, hfNeg_wt j⟩
    · exact ⟨0, (b_res l).2⟩
  · intro i hi
    rw [Basis.reindex_apply, hbRaw_apply]
    simp only [Function.comp_apply] at hi
    rcases hx : eFin.symm i with (j | j) | l
    · exfalso; rw [hx] at hi; simp only [rawWt] at hi; have := j.1.isLt; omega
    · exfalso; rw [hx] at hi; simp only [rawWt] at hi; have := j.1.isLt; omega
    · exact (b_res l).2

end RefinedSplitting

/-! ## 4. Lattice compatibility and Levi `IwasawaPair` -/

section LeviIwasawa

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- If `S : SpecialLattice Q` is adapted to `(b, wt)`, then `S.R` is closed under every weight
projection `wtProj b wt w`, and under addition. -/
theorem SpecialLattice.wtProj_mem_R {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {Q : QuadraticForm F V} {ι : Type*} [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ}
    {S : SpecialLattice Q} (hS : S.IsAdapted b wt) {x : V} (hx : x ∈ S.R) (w : ℤ) :
    wtProj b wt w x ∈ S.R := by
  obtain ⟨k, e, he, hR⟩ := S.exists_basis_R_eq hS
  choose we hwe using he
  rw [hR] at hx ⊢
  intro i
  -- `e.repr (wtProj b wt w x) i = if we i = w then e.repr x i else 0`.
  have hproj_repr : e.repr (wtProj b wt w x) i = if we i = w then e.repr x i else 0 := by
    conv_lhs => rw [← e.sum_repr x]
    rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    simp_rw [map_smul, wtProj_apply_of_mem_wtSpan (hwe _) w]
    by_cases hw : we i = w
    · rw [ite_eq_left hw, Finset.sum_eq_single i]
      · rw [ite_eq_left hw, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · intro j _ hji
        split_ifs
        · rw [Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_right hji,
            smul_zero]
        · rw [map_zero, smul_zero, Finsupp.zero_apply]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · rw [ite_eq_right hw]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · have hji : j ≠ i := fun h => hw (h ▸ hj)
        rw [Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_right hji,
          smul_zero]
      · rw [map_zero, smul_zero, Finsupp.zero_apply]
  rw [hproj_repr]
  split_ifs
  · exact hx i
  · simp

/-- If `S : SpecialLattice Q` is adapted to `(b, wt)`, then `S.R` is closed under finite sums. -/
theorem SpecialLattice.finset_sum_mem_R {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] {Q : QuadraticForm F V} {ι : Type*} [Fintype ι] {b : Basis ι F V}
    {wt : ι → ℤ} {S : SpecialLattice Q} (hS : S.IsAdapted b wt) {α : Type*} (s : Finset α)
    (f : α → V) (hf : ∀ a ∈ s, f a ∈ S.R) : ∑ a ∈ s, f a ∈ S.R := by
  obtain ⟨k, e, _, hR⟩ := S.exists_basis_R_eq hS
  rw [hR] at hf ⊢
  intro i
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a ha => hf a ha i

/-- **Lattice compatibility for a single factor**: if `S` is adapted to `(b, wt)` (splitting `Fl`),
`k = m * u` with `m ∈ flagLevi b wt`, `u ∈ flagUnip Fl`, and `k ∈ latticeStab Q S.R`, then
`m ∈ latticeStab Q S.R`. -/
theorem SpecialLattice.mem_latticeStab_levi_of_mul {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] {Q : QuadraticForm F V} {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι]
    {b : Basis ι F V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt) {S : SpecialLattice Q}
    (hS : S.IsAdapted b wt) {m u : GSpin Q} (hm : m ∈ flagLevi (Q := Q) b wt)
    (hu : u ∈ flagUnip Fl) (hk : m * u ∈ latticeStab Q S.R) :
    m ∈ latticeStab Q S.R := by
  classical
  have hmaps : ∀ {m' u' : GSpin Q}, m' ∈ flagLevi (Q := Q) b wt → u' ∈ flagUnip Fl →
      (∀ x ∈ S.R, specP Q (m' * u') x ∈ S.R) → ∀ x ∈ S.R, specP Q m' x ∈ S.R := by
    intro m' u' hm' hu' hk' x hx
    have hsum_x : x = ∑ w ∈ Finset.univ.image wt, wtProj b wt w x := by
      apply b.repr.injective; ext i
      rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single (wt i)]
      · rw [repr_wtProj, ite_eq_left rfl]
      · intro w _ hw; rw [repr_wtProj, ite_eq_right hw.symm]
      · intro hi; exact (hi (Finset.mem_image_of_mem wt (Finset.mem_univ i))).elim
    rw [hsum_x, map_sum]
    refine S.finset_sum_mem_R hS _ _ fun w _ => ?_
    set xw := wtProj b wt w x
    have hxw_R : xw ∈ S.R := S.wtProj_mem_R hS hx w
    have hxw_wt : xw ∈ wtSpan b wt w :=
      isHomog_iff_mem_wtSpan.1 fun i hi => by rw [repr_wtProj, ite_eq_right hi]
    have hkxw_R : specP Q (m' * u') xw ∈ S.R := hk' xw hxw_R
    -- `wtProj b wt w (P(m' u') xw) = P(m') xw` because `P(m')(P(u') xw - xw) ∈ flagWt Fl (w + 1)`.
    have hproj_eq : wtProj b wt w (specP Q (m' * u') xw) = specP Q m' xw := by
      have hdecomp : specP Q (m' * u') xw =
          specP Q m' xw + specP Q m' (specP Q u' xw - xw) := by
        rw [specP_mul_apply, map_sub]; abel
      rw [hdecomp, map_add]
      have hm_homog : specP Q m' xw ∈ wtSpan b wt w := by
        have hcomm := congr($(hm' w) xw)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
          wtProj_apply_of_mem_wtSpan hxw_wt w] at hcomm
        exact isHomog_iff_mem_wtSpan.1 ((isHomog_iff_wtProj _ w).2 hcomm.symm)
      have hhigh : specP Q m' (specP Q u' xw - xw) ∈ flagWt Fl (w + 1) := by
        have hxw_fil : xw ∈ flagWt Fl w := by
          rw [hs.mem_flagWt_iff]; intro i hi; exact isHomog_of_mem_wtSpan hxw_wt i (by omega)
        have hdiff := Fl.specP_sub_mem_flagWt (flagUnip_le_flagUnipSO Fl hu') w xw hxw_fil
        exact flagStab_mapsTo_flagWt (hs.flagLevi_le_flagStab hm') (w + 1) hdiff
      have hproj_high : wtProj b wt w (specP Q m' (specP Q u' xw - xw)) = 0 := by
        apply b.repr.injective; ext i
        rw [repr_wtProj, map_zero, Finsupp.zero_apply]
        split_ifs with hi
        · exact hs.repr_eq_zero (w + 1) _ hhigh i (by omega)
        · rfl
      rw [wtProj_apply_of_mem_wtSpan hm_homog w, ite_eq_left rfl, hproj_high, add_zero]
    rw [← hproj_eq]
    exact S.wtProj_mem_R hS hkxw_R w
  refine ⟨fun {x} hx => hmaps hm hu (fun y hy => hk.1 hy) x hx, ?_⟩
  -- For `m⁻¹`: `(m * u)⁻¹ = m⁻¹ * (m * u⁻¹ * m⁻¹)` with `m * u⁻¹ * m⁻¹ ∈ flagUnip Fl`.
  have hconj : m * u⁻¹ * m⁻¹ ∈ flagUnip Fl :=
    flagUnip_conj (hs.flagLevi_le_flagStab hm) ((flagUnip Fl).inv_mem hu)
  have hinv_eq : (m * u)⁻¹ = m⁻¹ * (m * u⁻¹ * m⁻¹) := by group
  intro x hx
  refine hmaps ((flagLevi (Q := Q) b wt).inv_mem hm) hconj ?_ x hx
  intro y hy
  rw [← hinv_eq]
  exact hk.2 hy

namespace GGPData

variable {d : GGPData F}

/-- **Lattice compatibility in `G`**: for `SW, SV` adapted to `L`, if `k ∈ L.P ⊓ d.specialStab SW SV`
is written as `k = m * u` (`m ∈ L.M`, `u ∈ L.U`), then `m ∈ d.specialStab SW SV` and
`u ∈ d.specialStab SW SV`. -/
theorem FlagLeviDatum.mem_specialStab_of_mul (L : d.FlagLeviDatum)
    {SW : SpecialLattice d.QW} {SV : SpecialLattice d.QV}
    (hW : SW.IsAdapted L.bW L.wtW) (hV : SV.IsAdapted L.bV L.wtV)
    {m u : ↥d.G} (hm : m ∈ L.M) (hu : u ∈ L.U) (hk : m * u ∈ d.specialStab SW SV) :
    m ∈ d.specialStab SW SV ∧ u ∈ d.specialStab SW SV := by
  have hk' := d.mem_specialStab.1 hk
  have hcm : d.hcG m = 1 := by
    have := hk'.1
    rw [map_mul, d.hcG_eq_one_of_mem_whittU hu, mul_one] at this
    exact this
  have hmW : d.fst m ∈ latticeStab d.QW SW.R :=
    SW.mem_latticeStab_levi_of_mul L.hsW hW hm.1 hu.1 (by simpa [map_mul] using hk'.2.1)
  have hmV : d.snd m ∈ latticeStab d.QV SV.R :=
    SV.mem_latticeStab_levi_of_mul L.hsV hV hm.2 hu.2 (by simpa [map_mul] using hk'.2.2)
  have hmK : m ∈ d.specialStab SW SV := d.mem_specialStab.2 ⟨hcm, hmW, hmV⟩
  have huK : u ∈ d.specialStab SW SV := by
    have := (d.specialStab SW SV).mul_mem ((d.specialStab SW SV).inv_mem hmK) hk
    rwa [inv_mul_cancel_left] at this
  exact ⟨hmK, huK⟩

/-- **`L.U ≤ d.whittB FW0 FV0`** whenever `FW0, FV0` are full isotropic flags with
`d.whittB FW0 FV0 ≤ L.P`. -/
theorem FlagLeviDatum.U_le_whittB_of_le (L : d.FlagLeviDatum)
    {FW0 : IsotropicFlag d.QW} {FV0 : IsotropicFlag d.QV}
    (hW0 : FW0.IsFull) (hV0 : FV0.IsFull) (hP0 : d.whittB FW0 FV0 ≤ L.P) :
    L.U ≤ d.whittB FW0 FV0 := by
  obtain ⟨τ, hτ1⟩ := NormedField.exists_one_lt_norm F
  have hτ0 : τ ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hτ1)
  have hτ_inj : Function.Injective fun a : ℤ => τ ^ a := by
    intro a b hab
    change τ ^ a = τ ^ b at hab
    have hnorm : ‖τ‖ ^ a = ‖τ‖ ^ b := by rw [← norm_zpow, ← norm_zpow, hab]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (zpow_lt_zpow_right₀ hτ1 hlt).ne hnorm
    · exact (zpow_lt_zpow_right₀ hτ1 hgt).ne' hnorm
  have hWsub : flagStab FW0 ≤ flagStab L.FW := fun g hg => by
    have hmem : d.pair (g, 1) ∈ d.whittB FW0 FV0 :=
      ⟨show d.fst (d.pair (g, 1)) ∈ flagStab FW0 by rw [d.fst_pair]; exact hg,
        show d.snd (d.pair (g, 1)) ∈ flagStab FV0 by rw [d.snd_pair]; exact (flagStab FV0).one_mem⟩
    have h1 : d.fst (d.pair (g, 1)) ∈ flagStab L.FW := (hP0 hmem).1
    rwa [d.fst_pair] at h1
  have hVsub : flagStab FV0 ≤ flagStab L.FV := fun g hg => by
    have hmem : d.pair (1, g) ∈ d.whittB FW0 FV0 :=
      ⟨show d.fst (d.pair (1, g)) ∈ flagStab FW0 by rw [d.fst_pair]; exact (flagStab FW0).one_mem,
        show d.snd (d.pair (1, g)) ∈ flagStab FV0 by rw [d.snd_pair]; exact hg⟩
    have h2 : d.snd (d.pair (1, g)) ∈ flagStab L.FV := (hP0 hmem).2
    rwa [d.snd_pair] at h2
  obtain ⟨FW0', _, hWstab, hWref⟩ :=
    exists_isFull_flagStab_eq_sub_mem d.nondeg hW0 hWsub hτ0 hτ_inj
  obtain ⟨FV0', _, hVstab, hVref⟩ :=
    exists_isFull_flagStab_eq_sub_mem d.nondeg_QV hV0 hVsub hτ0 hτ_inj
  intro u hu
  exact ⟨hWstab ▸ flagUnip_le_flagStab_of_sub_mem hWref hu.1,
    hVstab ▸ flagUnip_le_flagStab_of_sub_mem hVref hu.2⟩

/-- **Existence of an `IwasawaPair` for a flag Levi subgroup `L.M`** (Waldspurger 2003, §I.1,
p. 240: `M = (P₀ ∩ M)(M ∩ K_s)`): given full isotropic flags `FW0, FV0` with
`d.whittB FW0 FV0 ≤ L.P`, there exist special lattices `SW, SV` adapted to `L` and an
`IwasawaPair ↥L.M` with `IM.P = (d.whittB FW0 FV0).subgroupOf L.M` and
`IM.K = (d.specialStab SW SV).subgroupOf L.M`.

Proved from `tits_iwasawa_specialStab` via refined flag splittings
(`exists_flagSplitting_refining`), unipotent inclusion (`U_le_whittB_of_le`), and special-lattice
Levi compatibility (`mem_specialStab_of_mul`). -/
theorem FlagLeviDatum.exists_iwasawaPair_of_le (L : d.FlagLeviDatum)
    (FW0 : IsotropicFlag d.QW) (FV0 : IsotropicFlag d.QV)
    (hW0 : FW0.IsFull) (hV0 : FV0.IsFull) (hP0 : d.whittB FW0 FV0 ≤ L.P) :
    ∃ (SW : SpecialLattice d.QW) (SV : SpecialLattice d.QV)
      (_ : SW.IsAdapted L.bW L.wtW) (_ : SV.IsAdapted L.bV L.wtV)
      (IM : IwasawaPair ↥L.M),
      IM.P = (d.whittB FW0 FV0).subgroupOf L.M ∧
      IM.K = (d.specialStab SW SV).subgroupOf L.M := by
  obtain ⟨τ, hτ1⟩ := NormedField.exists_one_lt_norm F
  have hτ0 : τ ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hτ1)
  have hτ_inj : Function.Injective fun a : ℤ => τ ^ a := by
    intro a b hab
    change τ ^ a = τ ^ b at hab
    have hnorm : ‖τ‖ ^ a = ‖τ‖ ^ b := by rw [← norm_zpow, ← norm_zpow, hab]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (zpow_lt_zpow_right₀ hτ1 hlt).ne hnorm
    · exact (zpow_lt_zpow_right₀ hτ1 hgt).ne' hnorm
  have hWsub : flagStab FW0 ≤ flagStab L.FW := fun g hg => by
    have hmem : d.pair (g, 1) ∈ d.whittB FW0 FV0 :=
      ⟨show d.fst (d.pair (g, 1)) ∈ flagStab FW0 by rw [d.fst_pair]; exact hg,
        show d.snd (d.pair (g, 1)) ∈ flagStab FV0 by rw [d.snd_pair]; exact (flagStab FV0).one_mem⟩
    have h1 : d.fst (d.pair (g, 1)) ∈ flagStab L.FW := (hP0 hmem).1
    rwa [d.fst_pair] at h1
  have hVsub : flagStab FV0 ≤ flagStab L.FV := fun g hg => by
    have hmem : d.pair (1, g) ∈ d.whittB FW0 FV0 :=
      ⟨show d.fst (d.pair (1, g)) ∈ flagStab FW0 by rw [d.fst_pair]; exact (flagStab FW0).one_mem,
        show d.snd (d.pair (1, g)) ∈ flagStab FV0 by rw [d.snd_pair]; exact hg⟩
    have h2 : d.snd (d.pair (1, g)) ∈ flagStab L.FV := (hP0 hmem).2
    rwa [d.snd_pair] at h2
  obtain ⟨FW0', hW0', hWstab, hWref⟩ :=
    exists_isFull_flagStab_eq_sub_mem d.nondeg hW0 hWsub hτ0 hτ_inj
  obtain ⟨FV0', hV0', hVstab, hVref⟩ :=
    exists_isFull_flagStab_eq_sub_mem d.nondeg_QV hV0 hVsub hτ0 hτ_inj
  obtain ⟨κW, _, _, bW', wtW', hsW', hbW'_wt, hbW'_0⟩ :=
    exists_flagSplitting_refining d.nondeg L.hsW hW0' hWref
  obtain ⟨κV, _, _, bV', wtV', hsV', hbV'_wt, hbV'_0⟩ :=
    exists_flagSplitting_refining d.nondeg_QV L.hsV hV0' hVref
  let L0 : d.FlagLeviDatum :=
    { FW := FW0', FV := FV0', ιW := κW, ιV := κV,
      bW := bW', wtW := wtW', bV := bV', wtV := wtV', hsW := hsW', hsV := hsV' }
  obtain ⟨SW, hSW0⟩ := SpecialLattice.exists_isAdapted d.nondeg bW' wtW' hsW'.orth
  obtain ⟨SV, hSV0⟩ := SpecialLattice.exists_isAdapted d.nondeg_QV bV' wtV' hsV'.orth
  -- Transfer `IsAdapted` from `(bW', wtW')` to `(L.bW, L.wtW)` (and likewise for `V`).
  have hSW : SW.IsAdapted L.bW L.wtW := by
    have htrans : ∀ {w' : ℤ} {x : Fin d.m → F}, x ∈ wtSpan bW' wtW' w' →
        (∃ w, ∀ i, wtW' i = w' → bW' i ∈ wtSpan L.bW L.wtW w) →
        ∃ w, x ∈ wtSpan L.bW L.wtW w := by
      intro w' x hx ⟨w, hw⟩
      refine ⟨w, ?_⟩
      refine Submodule.span_induction (p := fun y _ => y ∈ wtSpan L.bW L.wtW w)
        (by rintro _ ⟨i, hi, rfl⟩; exact hw i hi) (Submodule.zero_mem _)
        (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
        (fun c _ _ ha => Submodule.smul_mem _ c ha) hx
    -- Each `SW.v i` lies in `wtSpan bW' wtW' w'` for some `w'`:
    -- if `w' ≠ 0`, `wtSpan bW' wtW' w'` is 1-dimensional (since `FW0'` is full);
    -- if `w' = 0`, `wtSpan bW' wtW' 0 ≤ wtSpan L.bW L.wtW 0` by `hbW'_0`.
    have hwtSpan_le : ∀ w' : ℤ, ∃ w : ℤ, wtSpan bW' wtW' w' ≤ wtSpan L.bW L.wtW w := by
      intro w'
      by_cases hw0 : w' = 0
      · subst hw0
        refine ⟨0, Submodule.span_le.2 ?_⟩
        rintro _ ⟨i, hi, rfl⟩; exact hbW'_0 i hi
      · by_cases hex : ∃ i, wtW' i = w'
        · obtain ⟨i₀, hi₀⟩ := hex
          obtain ⟨w, hw⟩ := hbW'_wt i₀
          refine ⟨w, Submodule.span_le.2 ?_⟩
          rintro _ ⟨i, hi, rfl⟩
          rw [hsW'.eq_of_wt_eq_of_isFull d.nondeg hW0' hw0 hi hi₀]
          exact hw
        · push Not at hex
          refine ⟨0, Submodule.span_le.2 ?_⟩
          rintro _ ⟨i, hi, rfl⟩; exact (hex i hi).elim
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · obtain ⟨w', hw'⟩ := hSW0.1 i
      obtain ⟨w, hle⟩ := hwtSpan_le w'
      exact ⟨w, hle hw'⟩
    · obtain ⟨w', hw'⟩ := hSW0.2.1 i
      obtain ⟨w, hle⟩ := hwtSpan_le w'
      exact ⟨w, hle hw'⟩
    · refine hSW0.2.2.trans (Submodule.span_le.2 ?_)
      rintro _ ⟨i, hi, rfl⟩; exact hbW'_0 i hi
  have hSV : SV.IsAdapted L.bV L.wtV := by
    have hwtSpan_le : ∀ w' : ℤ, ∃ w : ℤ, wtSpan bV' wtV' w' ≤ wtSpan L.bV L.wtV w := by
      intro w'
      by_cases hw0 : w' = 0
      · subst hw0
        refine ⟨0, Submodule.span_le.2 ?_⟩
        rintro _ ⟨i, hi, rfl⟩; exact hbV'_0 i hi
      · by_cases hex : ∃ i, wtV' i = w'
        · obtain ⟨i₀, hi₀⟩ := hex
          obtain ⟨w, hw⟩ := hbV'_wt i₀
          refine ⟨w, Submodule.span_le.2 ?_⟩
          rintro _ ⟨i, hi, rfl⟩
          rw [hsV'.eq_of_wt_eq_of_isFull d.nondeg_QV hV0' hw0 hi hi₀]
          exact hw
        · push Not at hex
          refine ⟨0, Submodule.span_le.2 ?_⟩
          rintro _ ⟨i, hi, rfl⟩; exact (hex i hi).elim
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · obtain ⟨w', hw'⟩ := hSV0.1 i
      obtain ⟨w, hle⟩ := hwtSpan_le w'
      exact ⟨w, hle hw'⟩
    · obtain ⟨w', hw'⟩ := hSV0.2.1 i
      obtain ⟨w, hle⟩ := hwtSpan_le w'
      exact ⟨w, hle hw'⟩
    · refine hSV0.2.2.trans (Submodule.span_le.2 ?_)
      rintro _ ⟨i, hi, rfl⟩; exact hbV'_0 i hi
  have hP0_eq : L0.P = d.whittB FW0 FV0 := by
    ext g; simp only [FlagLeviDatum.P, L0, GGPData.whittB, Subgroup.mem_inf, Subgroup.mem_comap,
      hWstab, hVstab]
  obtain ⟨K_good, hK_eq⟩ := d.exists_goodK_eq_specialStab L0 SW SV hSW0 hSV0
  have hU_le : L.U ≤ d.whittB FW0 FV0 := L.U_le_whittB_of_le hW0 hV0 hP0
  -- Build `IM : IwasawaPair ↥L.M` with `P = P₀ ∩ M` and `K = specialStab SW SV ∩ M`.
  let IM : IwasawaPair ↥L.M :=
    { P := (d.whittB FW0 FV0).subgroupOf L.M
      K := (d.specialStab SW SV).subgroupOf L.M
      isClosed_P := (d.isClosed_whittB FW0 FV0).preimage continuous_subtypeVal
      isOpen_K := (hK_eq ▸ K_good.isOpen).preimage continuous_subtypeVal
      isCompact_K := L.isLevi.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage
        (hK_eq ▸ K_good.isCompact)
      mul_eq := fun m => by
        obtain ⟨p0, hp0, k, hk, hmk⟩ :=
          tits_iwasawa_specialStab d L0 SW SV hSW0 hSV0 L0.P L0.mem_parabolics (m : ↥d.G)
        rw [hP0_eq] at hp0
        -- `k = p0⁻¹ * m ∈ L.P ∩ specialStab SW SV`, so `k⁻¹ = mk' * uk'` with `mk' ∈ M ∩ K`.
        have hkP : k ∈ L.P := by
          have := L.P.mul_mem (L.P.inv_mem (hP0 hp0)) (L.isLevi.le m.property)
          rwa [hmk, inv_mul_cancel_left] at this
        obtain ⟨mk', hmk'M, uk', huk'U, hkinv⟩ :=
          L.isLevi.exists_mul (L.P.inv_mem hkP)
        have ⟨hmk'K, huk'K⟩ := L.mem_specialStab_of_mul hSW hSV hmk'M huk'U
          (hkinv ▸ (d.specialStab SW SV).inv_mem hk)
        -- `k = uk'⁻¹ * mk'⁻¹`, so `m = (p0 * uk'⁻¹) * mk'⁻¹`.
        have hku : k = uk'⁻¹ * mk'⁻¹ := by
          calc k = (k⁻¹)⁻¹ := (inv_inv k).symm
            _ = (mk' * uk')⁻¹ := by rw [hkinv]
            _ = uk'⁻¹ * mk'⁻¹ := mul_inv_rev mk' uk'
        have hpM_mem_M : p0 * uk'⁻¹ ∈ L.M := by
          have : p0 * uk'⁻¹ = (m : ↥d.G) * mk' := by
            rw [hmk, hku, ← mul_assoc, mul_assoc (p0 * uk'⁻¹), inv_mul_cancel, mul_one]
          rw [this]
          exact L.M.mul_mem m.property hmk'M
        have hpM_mem_P0 : p0 * uk'⁻¹ ∈ d.whittB FW0 FV0 :=
          (d.whittB FW0 FV0).mul_mem hp0 (hU_le (L.U.inv_mem huk'U))
        refine ⟨⟨p0 * uk'⁻¹, hpM_mem_M⟩, hpM_mem_P0, ⟨mk'⁻¹, L.M.inv_mem hmk'M⟩,
          (d.specialStab SW SV).inv_mem hmk'K, Subtype.ext ?_⟩
        change (m : ↥d.G) = p0 * uk'⁻¹ * mk'⁻¹
        rw [hmk, hku, mul_assoc] }
  exact ⟨SW, SV, hSW, hSV, IM, rfl, rfl⟩

end GGPData

end LeviIwasawa

end GSpinGGP
