/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.RankSemicontinuity
import GSpinGGP.Foundations.Determinant
import GSpinGGP.Foundations.JordanAlgebra
import GSpinGGP.Foundations.LocalGroups

/-!
# Conjugacy near a semisimple element

Let `A` be a finite-dimensional algebra over a complete nontrivially normed perfect field, with
its module topology, and `s ∈ A` semisimple (left multiplication by `s` is semisimple).

**Main results.** `exists_isOpen_centralizer_le`: an explicit open set `S ∋ s`, stable under
conjugation by invertible elements commuting with `s` and under nonzero scalars, such that the
centralizer of every `y ∈ S ∩ Z(s)` lies in `Z(s)` (`S` is the set of `y` with `ad y` injective on
`range (ad s)`).  `exists_nhds_commute_of_mul_eq_mul`: there is a neighbourhood `U` of `s` such
that whenever `y, z ∈ U` commute with `s` and `g y = z g` for some `g ∈ A`, then `g` commutes
with `s`.  In particular (`y = z`) the centralizer of `y ∈ Z(s)` near `s` lies in that of `s`,
and an element conjugating `y` to `z` (both in `Z(s)` near `s`) centralizes `s`.

Proof (a Sylvester operator): `ad s = L_s − R_s` is semisimple, so `A = ker (ad s) ⊕ R` with
`R = range (ad s)`.  For `y, z` the operator `T_{y,z} X = z X − X y` depends continuously on
`(y, z)` and is injective on `R` at `(s, s)` (where it is `ad s`), hence injective on `R` near
`(s, s)` by upper semicontinuity of the kernel dimension (`eventually_finrank_ker_le`).  If `y`
and `z` commute with `s`, `T_{y,z}` commutes with `ad s`, so it preserves both summands; then
`T_{y,z} g = 0` forces the `R`-component of `g` to vanish.

**Unipotent factors.** `commute_of_commute_of_mul_unipotent`: if `p u` lies in `Z(s)` with `p`, `u`
commuting units of `Z(s)`, `u` unipotent, and `Z(p u) ⊆ Z(s)`, then `Z(p) ⊆ Z(s)`.  It follows from
two statements on commuting endomorphisms `P`, `U` with `U` unipotent:
`ker_sub_one_eq_bot_of_mul_unipotent` and `ker_sub_one_le_ker_of_mul_unipotent`.
-/

open Filter Topology Module

namespace GSpinGGP

/-- `X ↦ z X − X y` commutes with `ad s` when `y` and `z` commute with `s`. -/
theorem ad_sylvester_comm {A : Type*} [Ring A] {s y z : A} (hy : Commute y s)
    (hz : Commute z s) (X : A) :
    s * (z * X - X * y) - (z * X - X * y) * s = z * (s * X - X * s) - (s * X - X * s) * y := by
  have h1 : s * z = z * s := hz.eq.symm
  have h2 : y * s = s * y := hy.eq
  simp only [mul_sub, sub_mul, ← mul_assoc, h1]
  rw [mul_assoc X y s, h2, ← mul_assoc]
  abel

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [PerfectField 𝕜]
  {A : Type*} [Ring A] [Algebra 𝕜 A] [FiniteDimensional 𝕜 A] [TopologicalSpace A]
  [IsModuleTopology 𝕜 A]

/-- **Conjugacy near a semisimple element.** For `s` semisimple in a finite-dimensional algebra
`A`, there is a neighbourhood `U` of `s` such that if `y, z ∈ U` commute with `s` and
`g y = z g`, then `g` commutes with `s`. -/
theorem exists_nhds_commute_of_mul_eq_mul {s : A}
    (hs : Module.End.IsSemisimple (LinearMap.mulLeft 𝕜 s)) :
    ∃ U ∈ 𝓝 s, ∀ y ∈ U, ∀ z ∈ U, Commute y s → Commute z s →
      ∀ g : A, g * y = z * g → Commute g s := by
  have : IsTopologicalRing A := IsModuleTopology.isTopologicalRing 𝕜 A
  set D : Module.End 𝕜 A := LinearMap.mulLeft 𝕜 s - LinearMap.mulRight 𝕜 s with hD
  have hDss : D.IsSemisimple :=
    Module.End.IsSemisimple.sub_of_commute (LinearMap.commute_mulLeft_right s s) hs
      (isSemisimple_mulRight_of_mulLeft hs)
  have hcompl : IsCompl (LinearMap.ker D) (LinearMap.range D) :=
    isCompl_ker_range_of_isSemisimple hDss
  set R := LinearMap.range D
  -- the Sylvester family on `R`
  let f : A × A → R →ₗ[𝕜] A := fun p =>
    (LinearMap.mulLeft 𝕜 p.2 - LinearMap.mulRight 𝕜 p.1) ∘ₗ R.subtype
  have hf : ∀ v, Continuous fun p : A × A => f p v := fun v =>
    (continuous_snd.mul continuous_const).sub (continuous_const.mul continuous_fst)
  have hker0 : LinearMap.ker (f (s, s)) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨X, hXR⟩ hX
    have hXD : D X = 0 := by
      simpa [f, D] using hX
    have : X ∈ LinearMap.ker D ⊓ R := ⟨hXD, hXR⟩
    rw [hcompl.inf_eq_bot] at this
    exact (Submodule.mem_bot 𝕜).mpr (Subtype.ext ((Submodule.mem_bot 𝕜).mp this))
  have hev := eventually_finrank_ker_le f hf (s, s)
  rw [nhds_prod_eq] at hev
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hev
  refine ⟨U ∩ V, inter_mem hU hV, fun y hy z hz hys hzs g hg => ?_⟩
  have hk : finrank 𝕜 (LinearMap.ker (f (y, z))) ≤ finrank 𝕜 (LinearMap.ker (f (s, s))) :=
    hUV (Set.mk_mem_prod hy.1 hz.2)
  rw [hker0, finrank_bot, Nat.le_zero, Submodule.finrank_eq_zero] at hk
  -- split `g = g₀ + g₁` with `g₀ ∈ ker D`, `g₁ ∈ R`
  obtain ⟨g₀, hg₀, g₁, hg₁, rfl⟩ :=
    Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : g ∈ LinearMap.ker D ⊔ R)
  have hg₀' : s * g₀ - g₀ * s = 0 := by simpa [D] using hg₀
  -- `T g₀ ∈ ker D` and `T g₁ ∈ R`
  have hT0 : z * g₀ - g₀ * y ∈ LinearMap.ker D := by
    show D (z * g₀ - g₀ * y) = 0
    simp only [D, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [ad_sylvester_comm hys hzs, hg₀', mul_zero, zero_mul, sub_zero]
  have hT1 : z * g₁ - g₁ * y ∈ R := by
    obtain ⟨X, rfl⟩ := hg₁
    refine ⟨z * X - X * y, ?_⟩
    simp only [D, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    exact ad_sylvester_comm hys hzs X
  have hsum : (z * g₀ - g₀ * y) + (z * g₁ - g₁ * y) = 0 := by
    have : (g₀ + g₁) * y - z * (g₀ + g₁) = 0 := sub_eq_zero.mpr hg
    rw [← neg_eq_zero, ← this]
    noncomm_ring
  have h1 : z * g₁ - g₁ * y = 0 := by
    have hmem : z * g₁ - g₁ * y ∈ LinearMap.ker D ⊓ R := by
      refine ⟨?_, hT1⟩
      have : z * g₁ - g₁ * y = -(z * g₀ - g₀ * y) := eq_neg_of_add_eq_zero_right hsum
      rw [this]
      exact Submodule.neg_mem _ hT0
    rw [hcompl.inf_eq_bot] at hmem
    exact (Submodule.mem_bot 𝕜).mp hmem
  have hg1 : g₁ = 0 := by
    have : (⟨g₁, hg₁⟩ : R) ∈ LinearMap.ker (f (y, z)) := by
      simpa [f] using h1
    rw [hk] at this
    exact congrArg Subtype.val ((Submodule.mem_bot 𝕜).mp this)
  subst hg1
  rw [add_zero]
  exact (sub_eq_zero.mp hg₀').symm

/-- **An explicit domain for `Z(y) ⊆ Z(s)`.** For `s` semisimple in a finite-dimensional algebra
`A`, the set `S` of `y` with `ad y` injective on `range (ad s)` is open, contains `s`, is stable
under conjugation by invertible elements commuting with `s` and under nonzero scalars, and
every `y ∈ S` commuting with `s` has `Z(y) ⊆ Z(s)`.  Openness is the semicontinuity of the
kernel dimension; the last clause is the proof of `exists_nhds_commute_of_mul_eq_mul` with
`y = z`. -/
theorem exists_isOpen_centralizer_le {s : A}
    (hs : Module.End.IsSemisimple (LinearMap.mulLeft 𝕜 s)) :
    ∃ S : Set A, IsOpen S ∧ s ∈ S ∧
      (∀ y ∈ S, ∀ g gi : A, gi * g = 1 → g * gi = 1 → Commute g s → g * y * gi ∈ S) ∧
      (∀ y ∈ S, ∀ c : 𝕜, c ≠ 0 → c • y ∈ S) ∧
      ∀ y ∈ S, Commute y s → ∀ g : A, g * y = y * g → Commute g s := by
  have : IsTopologicalRing A := IsModuleTopology.isTopologicalRing 𝕜 A
  set D : Module.End 𝕜 A := LinearMap.mulLeft 𝕜 s - LinearMap.mulRight 𝕜 s with hD
  have hDss : D.IsSemisimple :=
    Module.End.IsSemisimple.sub_of_commute (LinearMap.commute_mulLeft_right s s) hs
      (isSemisimple_mulRight_of_mulLeft hs)
  have hcompl : IsCompl (LinearMap.ker D) (LinearMap.range D) :=
    isCompl_ker_range_of_isSemisimple hDss
  set R := LinearMap.range D
  let f : A → R →ₗ[𝕜] A := fun y =>
    (LinearMap.mulLeft 𝕜 y - LinearMap.mulRight 𝕜 y) ∘ₗ R.subtype
  have hf : ∀ v, Continuous fun y : A => f y v := fun v =>
    (continuous_id.mul continuous_const).sub (continuous_const.mul continuous_id)
  have hfapp : ∀ y (X : R), f y X = y * X - X * y := fun _ _ => rfl
  -- `X ∈ R` with `y X = X y` vanishes
  have hS : ∀ y, LinearMap.ker (f y) = ⊥ ↔ ∀ X ∈ R, y * X = X * y → X = 0 := by
    intro y
    constructor
    · intro h X hX hXy
      have : (⟨X, hX⟩ : R) ∈ LinearMap.ker (f y) := by
        rw [LinearMap.mem_ker, hfapp]; exact sub_eq_zero.mpr hXy
      rw [h] at this
      exact congrArg Subtype.val ((Submodule.mem_bot 𝕜).mp this)
    · intro h
      rw [eq_bot_iff]
      rintro ⟨X, hX⟩ hk
      rw [LinearMap.mem_ker, hfapp] at hk
      exact (Submodule.mem_bot 𝕜).mpr (Subtype.ext (h X hX (sub_eq_zero.mp hk)))
  refine ⟨{y | LinearMap.ker (f y) = ⊥}, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [eventually_finrank_ker_le f hf y] with z hz
    change LinearMap.ker (f y) = ⊥ at hy
    rw [hy, finrank_bot, Nat.le_zero, Submodule.finrank_eq_zero] at hz
    exact hz
  · show LinearMap.ker (f s) = ⊥
    rw [hS]
    intro X hX hXs
    have : X ∈ LinearMap.ker D ⊓ R := ⟨by simp [D, hXs], hX⟩
    rw [hcompl.inf_eq_bot] at this
    exact (Submodule.mem_bot 𝕜).mp this
  · intro y hy g gi hgi hig hg
    change LinearMap.ker (f y) = ⊥ at hy
    show LinearMap.ker (f _) = ⊥
    rw [hS] at hy ⊢
    intro X hX hXy
    -- `g⁻¹ X g ∈ R`
    have hR : gi * X * g ∈ R := by
      obtain ⟨Y, rfl⟩ := hX
      refine ⟨gi * Y * g, ?_⟩
      have hgs : g * s = s * g := hg.eq
      have hgis : gi * s = s * gi := by
        calc gi * s = gi * s * (g * gi) := by rw [hig, mul_one]
          _ = gi * (s * g) * gi := by noncomm_ring
          _ = gi * (g * s) * gi := by rw [hgs]
          _ = s * gi := by rw [← mul_assoc, hgi, one_mul]
      simp only [D, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      have e1 : s * (gi * Y * g) = gi * (s * Y) * g := by
        rw [← mul_assoc, ← mul_assoc, ← hgis]; noncomm_ring
      have e2 : gi * Y * g * s = gi * (Y * s) * g := by
        rw [mul_assoc (gi * Y) g s, hgs]; noncomm_ring
      rw [e1, e2]; noncomm_ring
    have hcomm : y * (gi * X * g) = gi * X * g * y := by
      have e3 : y * (gi * X * g) = gi * ((g * y * gi) * X) * g := by
        have : gi * (g * y * gi * X) * g = (gi * g) * y * (gi * X * g) := by noncomm_ring
        rw [this, hgi, one_mul]
      have e4 : gi * (X * (g * y * gi)) * g = gi * X * g * y * (gi * g) := by noncomm_ring
      rw [e3, hXy, e4, hgi, mul_one]
    have h0 := hy _ hR hcomm
    have e5 : g * (gi * X * g) * gi = (g * gi) * X * (g * gi) := by noncomm_ring
    rw [hig, one_mul, mul_one, h0, mul_zero, zero_mul] at e5
    exact e5.symm
  · intro y hy c hc
    change LinearMap.ker (f y) = ⊥ at hy
    show LinearMap.ker (f _) = ⊥
    rw [hS] at hy ⊢
    intro X hX hXy
    refine hy X hX ?_
    rw [smul_mul_assoc, mul_smul_comm] at hXy
    exact smul_right_injective A hc hXy
  · intro y hy hys g hg
    change LinearMap.ker (f y) = ⊥ at hy
    rw [hS] at hy
    obtain ⟨g₀, hg₀, g₁, hg₁, rfl⟩ :=
      Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : g ∈ LinearMap.ker D ⊔ R)
    have hg₀' : s * g₀ - g₀ * s = 0 := by simpa [D] using hg₀
    have hT0 : y * g₀ - g₀ * y ∈ LinearMap.ker D := by
      show D (y * g₀ - g₀ * y) = 0
      simp only [D, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      rw [ad_sylvester_comm hys hys, hg₀', mul_zero, zero_mul, sub_zero]
    have hT1 : y * g₁ - g₁ * y ∈ R := by
      obtain ⟨X, rfl⟩ := hg₁
      refine ⟨y * X - X * y, ?_⟩
      simp only [D, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      exact ad_sylvester_comm hys hys X
    have hsum : (y * g₀ - g₀ * y) + (y * g₁ - g₁ * y) = 0 := by
      have : (g₀ + g₁) * y - y * (g₀ + g₁) = 0 := sub_eq_zero.mpr hg
      rw [← neg_eq_zero, ← this]
      noncomm_ring
    have h1 : y * g₁ - g₁ * y = 0 := by
      have hmem : y * g₁ - g₁ * y ∈ LinearMap.ker D ⊓ R := by
        refine ⟨?_, hT1⟩
        rw [eq_neg_of_add_eq_zero_right hsum]
        exact Submodule.neg_mem _ hT0
      rw [hcompl.inf_eq_bot] at hmem
      exact (Submodule.mem_bot 𝕜).mp hmem
    rw [hy g₁ hg₁ (sub_eq_zero.mp h1), add_zero]
    exact (sub_eq_zero.mp hg₀').symm

/-! ## Unipotent factors -/

section Unipotent

/-- **A commuting unipotent factor does not change `ker (P - 1) = 0`**: if `P` and `U` commute,
`U - 1` is nilpotent and `ker (P U - 1) = 0`, then `ker (P - 1) = 0`.  If `P v = v` and
`(U - 1)ⁿ v = 0`, then `v = 0` by induction on `n`: `(U - 1) v` is fixed by `P` and killed by
`(U - 1)ⁿ⁻¹`, so it is `0`, and `P U v = v`.  Any module over any ring. -/
theorem ker_sub_one_eq_bot_of_mul_unipotent {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {P U : Module.End R V} (hcomm : Commute P U)
    (hU : IsNilpotent (U - 1)) (hPU : LinearMap.ker (P * U - 1) = ⊥) :
    LinearMap.ker (P - 1) = ⊥ := by
  obtain ⟨n, hn⟩ := hU
  have key : ∀ (n : ℕ) (v : V), P v = v → ((U - 1) ^ n) v = 0 → v = 0 := by
    intro n
    induction n with
    | zero => exact fun v _ hv => hv
    | succ k ih =>
      intro v hPv hv
      have hw : P ((U - 1) v) = (U - 1) v :=
        (LinearMap.congr_fun (hcomm.sub_right (Commute.one_right P)).eq v).trans
          (congrArg (⇑(U - 1)) hPv)
      have hUv : U v = v := sub_eq_zero.1 (ih _ hw (by rw [pow_succ] at hv; exact hv))
      refine (Submodule.mem_bot R).1 (hPU ▸ LinearMap.mem_ker.2 (sub_eq_zero.2 ?_))
      exact (congrArg (⇑P) hUv).trans hPv
  exact (Submodule.eq_bot_iff _).2 fun v hv =>
    key n v (sub_eq_zero.1 (LinearMap.mem_ker.1 hv)) (by rw [hn]; rfl)

/-- For commuting endomorphisms `P`, `U`, `D` with `U` unipotent and `ker D ∩ range D = 0` (for
example `D` semisimple): if the fixed vectors of `P U` lie in `ker D`, so do those of `P`
(`ker_sub_one_eq_bot_of_mul_unipotent` on `range D`).  Any module over any ring. -/
theorem ker_sub_one_le_ker_of_mul_unipotent {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {P U D : Module.End R V} (hPU : Commute P U) (hPD : Commute P D)
    (hUD : Commute U D) (hU : IsNilpotent (U - 1))
    (hD : Disjoint (LinearMap.ker D) (LinearMap.range D))
    (h : LinearMap.ker (P * U - 1) ≤ LinearMap.ker D) :
    LinearMap.ker (P - 1) ≤ LinearMap.ker D := by
  have hst : ∀ {T : Module.End R V}, Commute T D → ∀ v ∈ LinearMap.range D,
      T v ∈ LinearMap.range D := by
    rintro T hT _ ⟨w, rfl⟩
    exact ⟨T w, (LinearMap.congr_fun hT.eq w).symm⟩
  have hbot := ker_sub_one_eq_bot_of_mul_unipotent (P := P.restrict (hst hPD))
    (U := U.restrict (hst hUD))
    (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hPU.eq v)) (by
      obtain ⟨n, hn⟩ := hU
      refine ⟨n, ?_⟩
      have hst1 := hst (hUD.sub_left (Commute.one_left D))
      rw [show U.restrict (hst hUD) - 1 = (U - 1).restrict hst1 from rfl,
        Module.End.pow_restrict n]
      exact LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hn v))
    (by
      refine (Submodule.eq_bot_iff _).2 fun v hv => Subtype.ext ?_
      exact Submodule.disjoint_def.1 hD v
        (h (LinearMap.mem_ker.2 (congrArg Subtype.val (LinearMap.mem_ker.1 hv)))) v.2)
  intro v hv
  have hv' : P v = v := sub_eq_zero.1 (LinearMap.mem_ker.1 hv)
  have hmem : (⟨D v, v, rfl⟩ : LinearMap.range D) ∈ LinearMap.ker (P.restrict (hst hPD) - 1) := by
    refine LinearMap.mem_ker.2 (Subtype.ext (sub_eq_zero.2 ?_))
    exact (LinearMap.congr_fun hPD.eq v).trans (congrArg D hv')
  rw [hbot] at hmem
  exact LinearMap.mem_ker.2 (congrArg Subtype.val ((Submodule.mem_bot R).1 hmem))

/-- **The centralizer of the semisimple part.** Let `s` be semisimple in a finite-dimensional
algebra, and `p`, `u` commuting units which commute with `s`, `u` unipotent.  If `Z(p u) ⊆ Z(s)`,
then `Z(p) ⊆ Z(s)` (`ker_sub_one_le_ker_of_mul_unipotent` for `Ad p`, `Ad u` and `ad s`).  Over any
perfect field. -/
theorem commute_of_commute_of_mul_unipotent {F A : Type*} [Field F] [PerfectField F] [Ring A]
    [Algebra F A] [FiniteDimensional F A] {s : A}
    (hs : Module.End.IsSemisimple (LinearMap.mulLeft F s)) {p u : Aˣ}
    (hpu : Commute (p : A) u) (hps : Commute (p : A) s) (hus : Commute (u : A) s)
    (hu : IsNilpotent ((u : A) - 1))
    (h : ∀ Z : A, Commute Z ((p : A) * u) → Commute Z s) {Z : A} (hZ : Commute Z p) :
    Commute Z s := by
  let c : Aˣ → Module.End F A := fun g => LinearMap.mulLeft F (g : A) *
    LinearMap.mulRight F ((g⁻¹ : Aˣ) : A)
  have hc : ∀ (g : Aˣ) (W : A), c g W = (g : A) * W * ((g⁻¹ : Aˣ) : A) := fun g W => by
    simp [c, mul_assoc]
  have hcfix : ∀ (g : Aˣ) (W : A), W ∈ LinearMap.ker (c g - 1) ↔ Commute W g := fun g W => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, hc, sub_eq_zero, one_apply_eq_self,
      Units.mul_inv_eq_iff_eq_mul]
    exact eq_comm
  let D : Module.End F A := LinearMap.mulLeft F s - LinearMap.mulRight F s
  have hDker : ∀ W, W ∈ LinearMap.ker D ↔ Commute W s := fun W => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact eq_comm
  have hcD : ∀ {g : Aˣ}, Commute (g : A) s → Commute (c g) D := fun {g} hg => by
    have hgi : ((g⁻¹ : Aˣ) : A) * s = s * ((g⁻¹ : Aˣ) : A) := hg.units_inv_left.eq
    refine LinearMap.ext fun W => ?_
    change c g (s * W - W * s) = s * c g W - c g W * s
    rw [hc, hc, mul_sub, sub_mul]
    congr 1
    · rw [← mul_assoc, hg.eq]; simp only [mul_assoc]
    · simp only [mul_assoc, hgi]
  have hmul : c p * c u = c (p * u) := LinearMap.ext fun W => by
    rw [mul_apply_eq_comp, hc, hc, hc]; simp [mul_assoc]
  have hmul' : c u * c p = c (u * p) := LinearMap.ext fun W => by
    rw [mul_apply_eq_comp, hc, hc, hc]; simp [mul_assoc]
  have hDss : D.IsSemisimple :=
    Module.End.IsSemisimple.sub_of_commute (LinearMap.commute_mulLeft_right s s) hs
      (isSemisimple_mulRight_of_mulLeft hs)
  have huc : IsNilpotent (c u - 1) := by
    have h1 := (isNilpotent_conj_sub_conj (F := F) (x := u) (s := 1)
      (by rw [Units.val_one]; exact Subalgebra.one_mem _) (by rwa [Units.val_one])).1
    rwa [inv_one, Units.val_one, LinearMap.mulLeft_one, LinearMap.mulRight_one,
      ← Module.End.one_eq_id, mul_one] at h1
  refine (hDker Z).1 (ker_sub_one_le_ker_of_mul_unipotent (P := c p) (U := c u) ?_ (hcD hps)
    (hcD hus) huc (isCompl_ker_range_of_isSemisimple hDss).disjoint (fun W hW => ?_)
    ((hcfix p Z).2 hZ))
  · exact hmul.trans ((congrArg c (Units.ext hpu.eq)).trans hmul'.symm)
  · rw [hmul, hcfix, Units.val_mul] at hW
    exact (hDker W).2 (h W hW)

end Unipotent

end GSpinGGP
