/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Algebra.Module.Lattice.Full
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# The integral vectors of an anisotropic form over a `p`-adic field form a lattice

Let `Q` be an anisotropic quadratic form on a finite-dimensional vector space `U` over a complete
ultrametric field `F`.  Then `‖polar Q x y‖² ≤ ‖Q x‖ ‖Q y‖`
(`QuadraticMap.Anisotropic.norm_polar_sq_le`),
hence `x ↦ ‖Q x‖` satisfies the ultrametric inequality
(`QuadraticMap.Anisotropic.norm_apply_add_le_max`), and for `F` locally compact and `r > 0` the set
`{x : ‖Q x‖ ≤ r}` is the coordinate lattice `{x : ‖f.repr x j‖ ≤ 1 ∀ j}` of a basis `f` of `U`
(`QuadraticMap.Anisotropic.exists_basis_setOf_norm_apply_le`).  This is O'Meara,
*Introduction to Quadratic Forms*, 91:1, and the statement "c'est un `𝒪_F`-réseau" of
Waldspurger 2010, §7.1, in every residue characteristic.

The inequality for `polar` comes from a root of a quadratic polynomial: if
`‖b‖² > ‖a c‖` then `a t² + b t + c` has a root
(`IsUltrametricDist.exists_mul_sq_add_mul_add_eq_zero`, from the
root of `u² + u + ε` for `‖ε‖ < 1` given by the contraction `u ↦ -(u² + ε)` of the ball of
radius `‖ε‖`); applied to `Q (t x + y) = t² Q x + t polar Q x y + Q y` it gives an isotropic
vector unless `y` is a multiple of `x`, where the inequality holds because `‖4‖ ≤ 1`.

The lattice is then bounded through the dual basis of `polar` (its coordinates are values of
`polar`), spans `U` because `‖Q (s x)‖ = ‖s‖² ‖Q x‖`, and is free over the principal ideal domain
`𝒪_F` (Mathlib's `Submodule.IsLattice.free`).
-/

noncomputable section

open Module

namespace QuadraticMap

section Root

variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]

/-- **`u² + u + ε` has a root when `‖ε‖ < 1`** over a complete ultrametric field (in every
residue characteristic): the map `u ↦ -(u² + ε)` is a contraction of the closed ball of radius
`‖ε‖` with constant `‖ε‖`.  When `𝒪_F` is a discrete valuation ring the root also follows from
Tau Ceti's Hensel lemma `TauCeti.HenselianRing.exists_sq_add_eq_of_mem` (through
`Valued.integer.isAdicComplete_maximalIdeal`); the contraction needs no discreteness. -/
theorem IsUltrametricDist.exists_sq_add_self_add_eq_zero {ε : F} (hε : ‖ε‖ < 1) :
    ∃ u : F, u ^ 2 + u + ε = 0 := by
  set ρ := ‖ε‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg ε
  let s := Metric.closedBall (0 : F) ρ
  have hsq : ∀ u ∈ s, ‖u ^ 2‖ ≤ ρ := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [norm_pow]
    nlinarith [norm_nonneg u]
  have hmaps : Set.MapsTo (fun u : F => -(u ^ 2 + ε)) s s := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hsq u hu) le_rfl)
  have : CompleteSpace s := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty s := ⟨⟨0, Metric.mem_closedBall_self hρ0⟩⟩
  let f : s → s := hmaps.restrict _ _ _
  have hf : ContractingWith ‖ε‖₊ f := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; exact hε, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hx := x.prop
    have hy := y.prop
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    change dist (-((x : F) ^ 2 + ε)) (-((y : F) ^ 2 + ε)) ≤ ρ * dist (x : F) y
    rw [dist_eq_norm, dist_eq_norm, show -((x : F) ^ 2 + ε) - -((y : F) ^ 2 + ε) =
      -(((x : F) + y) * ((x : F) - y)) by ring, norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)) (norm_nonneg _)
  let u₀ : s := ContractingWith.fixedPoint f hf
  have hfix : f u₀ = u₀ := ContractingWith.fixedPoint_isFixedPt (f := f) hf
  refine ⟨(u₀ : F), ?_⟩
  have h : -((u₀ : F) ^ 2 + ε) = u₀ := congrArg Subtype.val hfix
  linear_combination -h

/-- **A quadratic `a t² + b t + c` with `‖a c‖ < ‖b‖²` has a root** over a complete ultrametric
field: `t = (b / a) u` with `u² + u + a c / b² = 0`. -/
theorem IsUltrametricDist.exists_mul_sq_add_mul_add_eq_zero {a b c : F} (ha : a ≠ 0)
    (h : ‖a * c‖ < ‖b‖ ^ 2) : ∃ t : F, a * t ^ 2 + b * t + c = 0 := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    exact (norm_nonneg _).not_gt h
  have hε : ‖a * c / b ^ 2‖ < 1 := by
    rw [norm_div, norm_pow, div_lt_one (by positivity)]
    exact h
  obtain ⟨u, hu⟩ := IsUltrametricDist.exists_sq_add_self_add_eq_zero hε
  refine ⟨b / a * u, ?_⟩
  have : a * (b / a * u) ^ 2 + b * (b / a * u) + c = b ^ 2 / a * (u ^ 2 + u + a * c / b ^ 2) := by
    field_simp
  rw [this, hu, mul_zero]

end Root

section Anisotropic

variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
  {U : Type*} [AddCommGroup U] [Module F U] {Q : QuadraticForm F U}

/-- **Cauchy–Schwarz for an anisotropic form over a complete ultrametric field**:
`‖polar Q x y‖² ≤ ‖Q x‖ ‖Q y‖`.  Otherwise `Q (t • x + y) = t² Q x + t polar Q x y + Q y` has a
root `t` (`IsUltrametricDist.exists_mul_sq_add_mul_add_eq_zero`), so `y = -t • x`, and then
`polar Q x y ^ 2 = 4 Q x Q y`, which is impossible as `‖4‖ ≤ 1`. -/
theorem Anisotropic.norm_polar_sq_le (hQ : Q.Anisotropic) (x y : U) :
    ‖polar Q x y‖ ^ 2 ≤ ‖Q x‖ * ‖Q y‖ := by
  by_contra hlt
  push Not at hlt
  have hx : Q x ≠ 0 := by
    intro h0
    simp [hQ x h0] at hlt
  obtain ⟨t, ht⟩ := IsUltrametricDist.exists_mul_sq_add_mul_add_eq_zero (b := polar Q x y)
    (c := Q y) hx
    (by rw [norm_mul]; exact hlt)
  have h0 : Q (t • x + y) = 0 := by
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_smul_left, smul_eq_mul, smul_eq_mul]
    linear_combination ht
  have hy : y = -t • x := by
    have := hQ _ h0
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_right this
  have hpol : polar Q x y = -(2 * t * Q x) := by
    rw [hy, polar_smul_right, polar_self, smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have hQy : Q y = t ^ 2 * Q x := by
    rw [hy, QuadraticMap.map_smul, smul_eq_mul]; ring
  rw [hpol, hQy, norm_neg, norm_mul, norm_mul, norm_mul, norm_pow] at hlt
  have h2 : ‖(2 : F)‖ ≤ 1 := by exact_mod_cast IsUltrametricDist.norm_natCast_le_one F 2
  have : (‖(2 : F)‖ * ‖t‖ * ‖Q x‖) ^ 2 ≤ ‖Q x‖ * (‖t‖ ^ 2 * ‖Q x‖) := by
    have h22 : ‖(2 : F)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
    nlinarith [sq_nonneg (‖t‖ * ‖Q x‖), norm_nonneg t, norm_nonneg (Q x)]
  exact (not_lt.2 this) hlt

/-- **The ultrametric inequality for an anisotropic form**: `‖Q (x + y)‖ ≤ max ‖Q x‖ ‖Q y‖`
(O'Meara 91:1), from `norm_polar_sq_le`. -/
theorem Anisotropic.norm_apply_add_le_max (hQ : Q.Anisotropic) (x y : U) :
    ‖Q (x + y)‖ ≤ max ‖Q x‖ ‖Q y‖ := by
  rw [QuadraticMap.map_add Q]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    (IsUltrametricDist.norm_add_le_max _ _) ?_)
  have hp := hQ.norm_polar_sq_le x y
  have hm : ‖Q x‖ * ‖Q y‖ ≤ max ‖Q x‖ ‖Q y‖ ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (le_max_left _ _))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ((norm_nonneg _).trans (le_max_left _ _))
    two_ne_zero).1 (hp.trans hm)

end Anisotropic

section Lattice

open scoped NormedField Valued

variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] [LocallyCompactSpace F]
  [IsUltrametricDist F] [Invertible (2 : F)]
  {U : Type*} [AddCommGroup U] [Module F U] {Q : QuadraticForm F U}

omit [CompleteSpace F] [Invertible (2 : F)] in
/-- The valuation ring of a locally compact ultrametric field is compact (it is the closed unit
ball, and the field is proper). -/
private theorem compactSpace_valuedInteger : CompactSpace 𝒪[F] := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have h : IsCompact (𝒪[F] : Set F) := by
    convert isCompact_closedBall (0 : F) 1
    ext x
    simp [Valued.integer.mem_iff]
  exact isCompact_iff_compactSpace.mp h

omit [CompleteSpace F] [LocallyCompactSpace F] [IsUltrametricDist F] [Invertible (2 : F)] in
/-- Small nonzero scalars: for `r > 0` some `s ≠ 0` has `‖s‖² C ≤ r`. -/
private theorem exists_ne_zero_norm_sq_mul_le (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ s : F, s ≠ 0 ∧ ‖s‖ ^ 2 * C ≤ r := by
  have hpos : 0 < min 1 (r / (|C| + 1)) := lt_min one_pos (by positivity)
  obtain ⟨s, hs0, hs⟩ := NormedField.exists_norm_lt F hpos
  refine ⟨s, norm_pos_iff.1 hs0, ?_⟩
  have h1 : ‖s‖ ≤ 1 := hs.le.trans (min_le_left _ _)
  have h2 : ‖s‖ ≤ r / (|C| + 1) := hs.le.trans (min_le_right _ _)
  have h3 : ‖s‖ * (|C| + 1) ≤ r := (le_div_iff₀ (by positivity)).1 h2
  calc ‖s‖ ^ 2 * C ≤ ‖s‖ ^ 2 * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (by positivity)
    _ ≤ ‖s‖ * (|C| + 1) := by
        rw [pow_two, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left (abs_nonneg C) h1).trans (by linarith)) hs0.le
    _ ≤ r := h3

omit [CompleteSpace F] [LocallyCompactSpace F] [IsUltrametricDist F] [Invertible (2 : F)] in
/-- Large scalars: some `t ≠ 0` has `C ≤ ‖t‖²`. -/
private theorem exists_ne_zero_le_norm_sq (C : ℝ) : ∃ t : F, t ≠ 0 ∧ C ≤ ‖t‖ ^ 2 := by
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm F (max C 1)
  have h1 : 1 < ‖t‖ := (le_max_right C 1).trans_lt ht
  refine ⟨t, norm_pos_iff.1 (one_pos.trans h1), ?_⟩
  nlinarith [le_max_left C 1]

omit [LocallyCompactSpace F] [Invertible (2 : F)] in
/-- **`{x : ‖Q x‖ ≤ r}` as an `𝒪_F`-submodule**, for `Q` anisotropic: closed under addition by
the ultrametric inequality `Anisotropic.norm_apply_add_le_max`. -/
def Anisotropic.normLeSubmodule (hQ : Q.Anisotropic) {r : ℝ} (hr : 0 ≤ r) :
    Submodule 𝒪[F] U where
  carrier := {x | ‖Q x‖ ≤ r}
  add_mem' {x y} hx hy := (hQ.norm_apply_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by simpa using hr
  smul_mem' c x hx := by
    change ‖Q ((c : F) • x)‖ ≤ r
    rw [QuadraticMap.map_smul, smul_eq_mul, norm_mul, norm_mul]
    have hc : ‖(c : F)‖ ≤ 1 := Valued.integer.mem_iff.1 c.prop
    have hx' : ‖Q x‖ ≤ r := hx
    calc ‖(c : F)‖ * ‖(c : F)‖ * ‖Q x‖ ≤ 1 * 1 * ‖Q x‖ := by gcongr
      _ ≤ r := by simpa using hx'

omit [LocallyCompactSpace F] [Invertible (2 : F)] in
theorem Anisotropic.mem_normLeSubmodule (hQ : Q.Anisotropic) {r : ℝ} (hr : 0 ≤ r) {x : U} :
    x ∈ hQ.normLeSubmodule hr ↔ ‖Q x‖ ≤ r := Iff.rfl

/-- **The integral vectors of an anisotropic form form a lattice** (O'Meara, *Introduction to
Quadratic Forms*, 91:1; Waldspurger 2010, §7.1): over a `p`-adic field, for `Q` anisotropic on a
finite-dimensional `U` and `r > 0`, the set `{x : ‖Q x‖ ≤ r}` is the coordinate lattice
`{x : ‖f.repr x j‖ ≤ 1 ∀ j}` of a basis `f` of `U`.

It is an `𝒪_F`-submodule (`normLeSubmodule`); it spans `U` (`‖Q (s x)‖ = ‖s‖² ‖Q x‖`); it is
finitely generated, since in the dual basis `h` of a basis `g` for `polar Q` the coordinates
`h.repr x i = polar Q x (g i)` satisfy `‖h.repr x i‖² ≤ ‖Q x‖ ‖Q (g i)‖`
(`Anisotropic.norm_polar_sq_le`); hence it is a full lattice over the principal ideal domain
`𝒪_F`, free (`Submodule.IsLattice.free`), and an `𝒪_F`-basis is an `F`-basis `f` whose
`𝒪_F`-span it is. -/
theorem Anisotropic.exists_basis_setOf_norm_apply_le [FiniteDimensional F U]
    (hQ : Q.Anisotropic) {r : ℝ} (hr : 0 < r) :
    ∃ (m : ℕ) (f : Basis (Fin m) F U), {x | ‖Q x‖ ≤ r} = {x | ∀ j, ‖f.repr x j‖ ≤ 1} := by
  classical
  have := compactSpace_valuedInteger (F := F)
  have : IsPrincipalIdealRing 𝒪[F] := Valued.integer.isPrincipalIdealRing_of_compactSpace
  set N := hQ.normLeSubmodule hr.le
  -- `N` spans `U`.
  have hspan : Submodule.span F (N : Set U) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨s, hs0, hs⟩ := exists_ne_zero_norm_sq_mul_le (F := F) ‖Q x‖ hr
    have hsx : s • x ∈ N := by
      change ‖Q (s • x)‖ ≤ r
      rw [QuadraticMap.map_smul, smul_eq_mul, norm_mul, norm_mul, ← pow_two]
      exact hs
    have := Submodule.smul_mem _ s⁻¹ (Submodule.subset_span (R := F) hsx)
    rwa [smul_smul, inv_mul_cancel₀ hs0, one_smul] at this
  -- `N` is finitely generated.
  have hnd : (polarBilin Q).Nondegenerate :=
    QuadraticMap.nondegenerate_polar_iff.2 hQ.nondegenerate
  let g := Module.finBasis F U
  let h := LinearMap.BilinForm.dualBasis (polarBilin Q) hnd g
  obtain ⟨t, ht0, ht⟩ := exists_ne_zero_le_norm_sq (F := F) (∑ i, r * ‖Q (g i)‖)
  let h' := h.unitsSMul fun _ => Units.mk0 t ht0
  have hle : N ≤ Submodule.span 𝒪[F] (Set.range h') := by
    intro x hx
    have hx' : ‖Q x‖ ≤ r := hx
    rw [h'.mem_span_iff_repr_mem 𝒪[F]]
    intro i
    have hc : ‖h'.repr x i‖ ≤ 1 := by
      rw [Basis.repr_unitsSMul, LinearMap.BilinForm.dualBasis_repr_apply, polarBilin_apply_apply,
        Units.smul_def, smul_eq_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, Units.val_mk0]
      have hp := hQ.norm_polar_sq_le x (g i)
      have hti : r * ‖Q (g i)‖ ≤ ‖t‖ ^ 2 :=
        (Finset.single_le_sum (f := fun i => r * ‖Q (g i)‖)
          (fun j _ => by positivity) (Finset.mem_univ i)).trans ht
      have htpos : 0 < ‖t‖ := norm_pos_iff.2 ht0
      have hpt : ‖polar Q x (g i)‖ ^ 2 ≤ ‖t‖ ^ 2 :=
        hp.trans ((mul_le_mul_of_nonneg_right hx' (norm_nonneg _)).trans hti)
      have hpt' : ‖polar Q x (g i)‖ ≤ ‖t‖ :=
        (pow_le_pow_iff_left₀ (norm_nonneg _) htpos.le two_ne_zero).1 hpt
      rw [inv_mul_le_iff₀ htpos, mul_one]
      exact hpt'
    exact ⟨⟨_, Valued.integer.mem_iff.2 hc⟩, rfl⟩
  have hfg : N.FG := (Submodule.fg_span (Set.finite_range _)).of_le hle
  have : N.IsFullLattice F :=
    { toIsLattice := Submodule.IsLattice.of_fg F hfg, span_eq_top := hspan }
  have := Submodule.IsLattice.free F N
  have := Submodule.IsLattice.finite F N
  let b := Module.finBasis 𝒪[F] N
  let f := b.extendOfIsFullLattice F
  refine ⟨_, f, ?_⟩
  ext x
  have hN : x ∈ N ↔ x ∈ Submodule.span 𝒪[F] (Set.range f) := by
    rw [b.span_range_extendOfIsFullLattice (K := F)]
  change x ∈ N ↔ _
  rw [hN, f.mem_span_iff_repr_mem 𝒪[F]]
  refine forall_congr' fun j => ⟨?_, fun hj => ⟨⟨_, Valued.integer.mem_iff.2 hj⟩, rfl⟩⟩
  rintro ⟨c, hc⟩
  rw [← hc]
  exact Valued.integer.mem_iff.1 c.prop

end Lattice

end QuadraticMap
