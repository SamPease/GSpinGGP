/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import TauCeti.RingTheory.Adjoin.Unit
import GSpinGGP.Foundations.Determinant
import GSpinGGP.HarmonicAnalysis.LogNorm
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Units

/-!
# Local fields and unbundled linear groups

Foundations over a local field of characteristic zero (`LocalField`; `p`-adic where a section
says so) for the formalization of the dissertation
*The Local Gan–Gross–Prasad Conjecture for General Spin Groups* (henceforth "Thesis").

Everything here is **unbundled**: a "reductive group" is a plain `G : Subgroup Aˣ` and its
Lie algebra a plain `𝔤 : LieSubalgebra F A` inside an ambient finite-dimensional `F`-algebra `A`
carrying the module topology. Other files apply these notions directly to Mathlib objects
(e.g. `GSpin Q ⊆ (CliffordAlgebra Q)ˣ`).

Contents.
* `LocalField`, `PAdicField`, `absF`, `NontrivialAddChar` (Thesis §2.1, §2.4).
* Topology plumbing for the ambient algebra (as *theorems*, see the note below).
* `conjAd`, `IsSS`, `lieCentralizer`, `grpCentralizer`, `IsRegularSS`, `regularSet`,
  `regularSetLie`, `weylDisc`, `weylDiscLie` (Thesis §2.1).
* `ellipticRegularSet` (Thesis §2.5).
* `totallyDisconnectedSpace_subgroup`: `G(F)` is totally disconnected.
* `expA` (the exponential series); `exists_nhds_isRegularSS_mul_expA` (`x e^X` is regular for
  `X ∈ 𝔤_x` small and regular, Harish-Chandra).
* `logNorm` `σ`, with `logNorm_mul_le`, `logNorm_inv`, `one_le_logNorm` (BP §1.2).
* `NilOrbit`, `lieRank`, `IsRegularNil`, `NilReg` (Thesis §4.2, §4.4; BP §1.6).
* `selfDual` measures, `selfDualHaar`, `fourierLie`, `orbitMeasure`, `jHat` (Thesis §2.4,
  BP Astérisque 418 §1.6, §1.8, §4.1).
* `IsQuasiCharacter`, `germ`, `germAvg` (Thesis §4.1.1, §4.2; BP §4.1, §4.5).

**Instance note.** `IsTopologicalRing A`, `T2Space A`, `LocallyCompactSpace A` cannot be global
instances: their conclusions do not mention `F`, so instance search could not find `F`.
They are the theorems `isTopologicalRing_of_moduleTopology F A`, `t2Space_of_moduleTopology F A`,
`locallyCompactSpace_of_moduleTopology F A` (plus `units_t2Space`, `units_locallyCompactSpace`,
`subgroup_t2Space`, `subgroup_locallyCompactSpace_of_isClosed`); use them via `haveI`.

**Binder rule for the field.** Statements that hold for every local field take `[LocalField F]`.
Statements that need ultrametric facts take `[LocalField F] [IsUltrametricDist F]`, not
`[PAdicField F]`: with the bundled class, a declaration that uses `LocalField` definitions sees its
own instance only through the proof `PAdicField.toLocalField`, and elaboration (which compares
proofs by proof irrelevance before unifying their arguments) then leaves that instance unassigned
until the end, which made some unifications several times slower. Existing `[PAdicField F]`
declarations, including the literature axioms, are left as they are; a file is migrated only
with a heartbeat measurement, since migration is not mechanically faster.
-/

open MeasureTheory Topology Filter
open scoped NNReal ENNReal Pointwise Classical

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GSpinGGP

/-! ## 1. The field -/

/-- A *local field of characteristic zero*: a nontrivially normed field that is complete,
locally compact and of characteristic zero. Thesis §2.1 takes `F` `p`-adic or `ℝ`; we also allow
`ℂ`. Classically these fields are exactly the finite extensions of some `ℚ_p`, `ℝ` and `ℂ`; the
non-archimedean ones are the `PAdicField`s. That the non-ultrametric ones are `ℝ` and `ℂ` is proved
in `GSpinGGP/Foundations/RealEmbeddingClassification.lean`; that the ultrametric ones are finite
extensions of some `ℚ_p` remains classical and is not proved here. Fields of positive characteristic are excluded, as in the Thesis.
(`CompleteSpace` follows from local compactness, a locally compact normed field being proper,
`ProperSpace.of_locallyCompactSpace`; it is kept as a field so that it is a direct instance.) -/
class LocalField (F : Type*) [NontriviallyNormedField F] : Prop
    extends CompleteSpace F, LocallyCompactSpace F, CharZero F

/-- `2` is invertible in a local field. This is the `Invertible (2 : F)` carried by `GGPData F`.
It is one named instance taking the `LocalField` instance as its argument, so that the same term
arises over a `LocalField` and over a `PAdicField` (where the argument is
`PAdicField.toLocalField`), instead of Mathlib's `invertibleTwo` applied to a `CharZero F` proof
that differs between the two and is abstracted into auxiliary lemmas inside definitions. It has
default priority: declared after Mathlib's `invertibleTwo`, it is still preferred for `F`, while a
raised priority would put it before every other instance on all `Invertible (2 : X)` goals, where
it fails slowly when `X` is not a local field. -/
instance LocalField.invertibleTwo (F : Type*) [NontriviallyNormedField F]
    [LocalField F] : Invertible (2 : F) :=
  _root_.invertibleTwo

/-- `ℝ` is a local field. -/
instance : LocalField ℝ where

/-- `ℂ` is a local field. -/
instance : LocalField ℂ where

/-- `ℝ` is not ultrametric: `|0 - 2| > max(|0 - 1|, |1 - 2|)`. -/
theorem not_isUltrametricDist_real : ¬ IsUltrametricDist ℝ := by
  intro h
  have := h.dist_triangle_max (0 : ℝ) 1 2
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq] at this
  norm_num at this

/-- `ℂ` is not ultrametric: `|0 - 2| > max(|0 - 1|, |1 - 2|)`. -/
theorem not_isUltrametricDist_complex : ¬ IsUltrametricDist ℂ := by
  intro h
  have := h.dist_triangle_max (0 : ℂ) 1 2
  rw [Complex.dist_eq, Complex.dist_eq, Complex.dist_eq] at this
  norm_num at this

/-- A *`p`-adic field* (Thesis §2.1): an ultrametric `LocalField`, i.e. a nontrivially normed
field that is complete, locally compact, ultrametric and of characteristic zero. (Classically,
not proved here: these are the finite extensions of some `ℚ_p`.) New code uses the binders
`[LocalField F] [IsUltrametricDist F]` instead; see the binder rule in the module docstring. -/
class PAdicField (F : Type*) [NontriviallyNormedField F] : Prop
    extends LocalField F, IsUltrametricDist F

/-- An ultrametric local field is a `p`-adic field, so that `[PAdicField F]` and
`[LocalField F] [IsUltrametricDist F]` are interchangeable binders. This is a back-edge instance
(it closes a cycle with `PAdicField.toLocalField`), hence its low priority. New `p`-adic code uses
the unbundled binders: there the `LocalField` instance is a variable of its own, which elaboration
assigns directly, rather than the proof `PAdicField.toLocalField`. -/
instance (priority := 50) PAdicField.ofUltrametric (F : Type*) [NontriviallyNormedField F]
    [LocalField F] [IsUltrametricDist F] : PAdicField F where

/-- `ℚ_p` is a `p`-adic field. -/
instance (p : ℕ) [Fact p.Prime] : PAdicField ℚ_[p] where

variable {F : Type*} [NontriviallyNormedField F]

/-- The normalized absolute value `|a|_F` of Thesis §2.1: the unique positive real such that
`d(ax) = |a| dx` for any Haar measure `dx` on `F`, i.e. the distributive Haar character of `Fˣ`
acting on `F` (Mathlib's `MeasureTheory.distribHaarChar`), extended by `|0| = 0`. -/
def absF [LocallyCompactSpace F] (a : F) : ℝ :=
  if h : a = 0 then 0 else (distribHaarChar F (Units.mk0 a h) : ℝ)

@[simp] lemma absF_zero [LocallyCompactSpace F] : absF (0 : F) = 0 := by unfold absF; simp

lemma absF_of_ne_zero [LocallyCompactSpace F] {a : F} (h : a ≠ 0) :
    absF a = (distribHaarChar F (Units.mk0 a h) : ℝ) := by unfold absF; simp [h]

lemma absF_pos [LocallyCompactSpace F] {a : F} (h : a ≠ 0) : 0 < absF a := by
  rw [absF_of_ne_zero h]; exact_mod_cast distribHaarChar_pos

lemma absF_nonneg [LocallyCompactSpace F] (a : F) : 0 ≤ absF a := by
  by_cases h : a = 0
  · simp [h]
  · exact (absF_pos h).le

/-- The normalized absolute value is multiplicative (Thesis §2.1). -/
lemma absF_mul [LocallyCompactSpace F] (a b : F) : absF (a * b) = absF a * absF b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [absF_of_ne_zero hab, absF_of_ne_zero ha, absF_of_ne_zero hb]
  have : Units.mk0 (a * b) hab = Units.mk0 a ha * Units.mk0 b hb := by ext; simp
  rw [this, map_mul]; push_cast; ring

/-- `d(ax) = |a| dx` for every additive Haar measure on `F` (Thesis §2.1). -/
lemma absF_haar [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] {a : F} (ha : a ≠ 0) (s : Set F) :
    μ (a • s) = ENNReal.ofReal (absF a) * μ s := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  rw [absF_of_ne_zero ha, ENNReal.ofReal_coe_nnreal, distribHaarChar_mul]
  rfl

/-- `|1|_F = 1`. -/
lemma absF_one [LocallyCompactSpace F] : absF (1 : F) = 1 := by
  rw [absF_of_ne_zero one_ne_zero]
  have : Units.mk0 (1 : F) one_ne_zero = 1 := Units.ext rfl
  rw [this, map_one]
  rfl

/-- `|a^n|_F = |a|_F^n`. -/
lemma absF_pow [LocallyCompactSpace F] (a : F) (n : ℕ) : absF (a ^ n) = absF a ^ n := by
  induction n with
  | zero => simp [absF_one]
  | succ n ih => rw [pow_succ, absF_mul, ih, pow_succ]

/-- `|a⁻¹|_F = |a|_F⁻¹` (both sides `0` at `a = 0`). -/
lemma absF_inv [LocallyCompactSpace F] (a : F) : absF a⁻¹ = (absF a)⁻¹ := by
  by_cases ha : a = 0
  · simp [ha]
  exact eq_inv_of_mul_eq_one_left (by rw [← absF_mul, inv_mul_cancel₀ ha, absF_one])

/-- `|a^c|_F = |a|_F^c` for `c ∈ ℤ`. -/
lemma absF_zpow [LocallyCompactSpace F] (a : F) (c : ℤ) : absF (a ^ c) = absF a ^ c := by
  rcases c with c | c
  · simp [absF_pow]
  · rw [zpow_negSucc, zpow_negSucc, absF_inv, absF_pow]

open scoped Pointwise in
/-- `|u|_F = 1` for `‖u‖ = 1`: multiplication by `u` preserves the closed unit ball. -/
theorem absF_eq_one_of_norm_eq_one [LocallyCompactSpace F] {u : F} (hu : ‖u‖ = 1) :
    absF u = 1 := by
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  set μ : Measure F := Measure.addHaar
  have hs : u • Metric.closedBall (0 : F) 1 = Metric.closedBall 0 1 := by
    rw [smul_closedBall u (0 : F) zero_le_one, smul_zero, hu, mul_one]
  have h := absF_haar μ hu0 (Metric.closedBall 0 1)
  rw [hs] at h
  have hpos := Metric.measure_closedBall_pos μ (0 : F) zero_lt_one
  have hfin := (isCompact_closedBall (0 : F) 1).measure_lt_top (μ := μ)
  have h1 : ENNReal.ofReal (absF u) = 1 := (ENNReal.mul_eq_right hpos.ne' hfin.ne).mp h.symm
  rwa [ENNReal.ofReal_eq_one] at h1

/-- The compact set `{c ∈ F^× : ‖c‖ = 1}`. -/
theorem isCompact_unitSphere [LocallyCompactSpace F] : IsCompact {c : Fˣ | ‖(c : F)‖ = 1} := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  rw [Units.isEmbedding_val₀.isCompact_iff]
  convert isCompact_sphere (0 : F) 1 using 1
  ext x
  refine ⟨?_, fun hx => ⟨Units.mk0 x (norm_ne_zero_iff.mp ?_), by simpa using hx, rfl⟩⟩
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · simp_all

/-- `|a|_F` only depends on `‖a‖`. -/
theorem absF_eq_of_norm_eq [LocallyCompactSpace F] {a b : F} (ha : a ≠ 0) (h : ‖b‖ = ‖a‖) :
    absF b = absF a := by
  have hb : b = a * (b / a) := by field_simp
  rw [hb, absF_mul, absF_eq_one_of_norm_eq_one (u := b / a) ?_, mul_one]
  rw [norm_div, h, div_self (norm_ne_zero_iff.mpr ha)]

/-- Over an ultrametric local field, `|·|_F` is locally constant on `F^×`: `|b|_F = |a|_F` for `b`
near `a ≠ 0`. -/
theorem eventually_absF_eq [LocallyCompactSpace F] [IsUltrametricDist F] {a : F} (ha : a ≠ 0) :
    ∀ᶠ b in 𝓝 a, absF b = absF a := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  filter_upwards [Metric.ball_mem_nhds a hpos] with b hb
  rw [Metric.mem_ball, dist_eq_norm] at hb
  refine absF_eq_of_norm_eq ha ?_
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hb)
  rwa [add_sub_cancel, max_eq_left hb.le] at this

/-- Over an ultrametric local field, `|·|_F` is continuous on `F^×`. -/
theorem continuousAt_absF [LocallyCompactSpace F] [IsUltrametricDist F] {a : F} (ha : a ≠ 0) :
    ContinuousAt absF a :=
  (continuousAt_const (y := absF a)).congr ((eventually_absF_eq ha).mono fun _ h => h.symm)

/-- A function that is eventually `|D|_F` for `D` continuous and nonzero at `x₀` is continuous at
`x₀` (ultrametric `F`). -/
theorem continuousAt_of_eventually_eq_absF [LocallyCompactSpace F] [IsUltrametricDist F]
    {X : Type*} [TopologicalSpace X] {x₀ : X} {f : X → ℝ} {D : X → F} (hD : ContinuousAt D x₀)
    (h0 : D x₀ ≠ 0) (hev : ∀ᶠ x in 𝓝 x₀, absF (D x) = f x) : ContinuousAt f x₀ :=
  ((continuousAt_absF h0).comp hD).congr hev

/-- A continuous nontrivial additive character `ψ : F → 𝕊¹` (Thesis §2.4). -/
structure NontrivialAddChar (F : Type*) [NontriviallyNormedField F] where
  /-- the underlying additive character -/
  toAddChar : AddChar F Circle
  continuous : Continuous toAddChar
  ne_one : toAddChar ≠ 1

namespace NontrivialAddChar

/-- `ψ` as a complex-valued function. -/
def toFun (ψ : NontrivialAddChar F) (t : F) : ℂ := ((ψ.toAddChar t : Circle) : ℂ)

instance : CoeFun (NontrivialAddChar F) (fun _ ↦ F → ℂ) := ⟨toFun⟩

/-- `ψ(a + b) = ψ(a) ψ(b)`. -/
theorem map_add (ψ : NontrivialAddChar F) (a c : F) : ψ (a + c) = ψ a * ψ c := by
  change ((ψ.toAddChar (a + c) : Circle) : ℂ) =
    ((ψ.toAddChar a : Circle) : ℂ) * (ψ.toAddChar c : Circle)
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

/-- `ψ(0) = 1`. -/
theorem map_zero (ψ : NontrivialAddChar F) : ψ 0 = 1 := by
  change ((ψ.toAddChar 0 : Circle) : ℂ) = 1
  rw [AddChar.map_zero_eq_one, Circle.coe_one]

/-- The scaled additive character `t ↦ ψ(c * t)` for `c ∈ Fˣ`. -/
def scale (ψ : NontrivialAddChar F) (c : Fˣ) : NontrivialAddChar F where
  toAddChar :=
    { toFun := fun t => ψ.toAddChar ((c : F) * t)
      map_zero_eq_one' := by rw [mul_zero, AddChar.map_zero_eq_one]
      map_add_eq_mul' := fun x y => by rw [mul_add, AddChar.map_add_eq_mul] }
  continuous := ψ.continuous.comp (continuous_const_mul (c : F))
  ne_one := by
    intro h
    apply ψ.ne_one
    ext t
    have ht := congrFun (congrArg DFunLike.coe h) ((c⁻¹ : Fˣ) * t)
    change ψ.toAddChar ((c : F) * ((c⁻¹ : Fˣ) * t)) = 1 at ht
    have ht' : ψ.toAddChar t = 1 := by simpa [← mul_assoc] using ht
    exact congrArg Subtype.val ht'

@[simp] theorem scale_apply (ψ : NontrivialAddChar F) (c : Fˣ) (t : F) :
    ψ.scale c t = ψ ((c : F) * t) := rfl

end NontrivialAddChar

/-! ## 2. Topology of the ambient algebra -/

section Topology

variable (F) [LocalField F]
variable (A : Type*) [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A]
  [IsModuleTopology F A]

include F

/-- The ambient algebra is a topological ring: Mathlib's `IsModuleTopology.isTopologicalRing`,
packaged as a theorem with the instance arguments fixed. `haveI`/`letI` inline their argument, and inlining
the Mathlib term (with its synthesized `Module.Finite` argument) makes later unification markedly
slower, so the `haveI`/`letI` uses go through this constant. -/
theorem isTopologicalRing_of_moduleTopology : IsTopologicalRing A :=
  IsModuleTopology.isTopologicalRing F A

/-- The canonical continuous linear equivalence `A ≃L[F] (Fin n → F)` coming from
`Module.finBasis`. -/
def toPiCLE : A ≃L[F] (Fin (Module.finrank F A) → F) :=
  haveI := isTopologicalRing_of_moduleTopology F A
  { (Module.finBasis F A).equivFun with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap
      (Module.finBasis F A).equivFun.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap
      (Module.finBasis F A).equivFun.symm.toLinearMap }

/-- The ambient algebra is Hausdorff. -/
theorem t2Space_of_moduleTopology : T2Space A :=
  (toPiCLE F A).toHomeomorph.symm.t2Space

/-- The ambient algebra is locally compact. -/
theorem locallyCompactSpace_of_moduleTopology : LocallyCompactSpace A :=
  haveI : LocallyCompactSpace (Fin (Module.finrank F A) → F) := Pi.locallyCompactSpace_of_finite
  (toPiCLE F A).toHomeomorph.isClosedEmbedding.locallyCompactSpace

/-- `Aˣ` is Hausdorff. -/
theorem units_t2Space : T2Space Aˣ := by
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalRing_of_moduleTopology F A
  exact Units.isEmbedding_embedProduct.t2Space

/-- `Aˣ` is locally compact. -/
theorem units_locallyCompactSpace : LocallyCompactSpace Aˣ := by
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalRing_of_moduleTopology F A
  haveI := locallyCompactSpace_of_moduleTopology F A
  infer_instance

/-- Every subgroup of `Aˣ` is a topological group. -/
theorem subgroup_isTopologicalGroup (G : Subgroup Aˣ) : IsTopologicalGroup ↥G := by
  haveI := isTopologicalRing_of_moduleTopology F A
  infer_instance

/-- Every subgroup of `Aˣ` is Hausdorff. -/
theorem subgroup_t2Space (G : Subgroup Aˣ) : T2Space ↥G := by
  haveI := units_t2Space F A
  infer_instance

/-- A closed subgroup of `Aˣ` is locally compact (e.g. the `F`-points of an algebraic group). -/
theorem subgroup_locallyCompactSpace_of_isClosed (G : Subgroup Aˣ) (hG : IsClosed (G : Set Aˣ)) :
    LocallyCompactSpace ↥G := by
  haveI := units_locallyCompactSpace F A
  exact hG.locallyCompactSpace

/-- Every subgroup of `Aˣ` is second countable: `A ≃ F^n` with `F` proper, and
`Aˣ ⊆ A × Aᵐᵒᵖ`. -/
theorem subgroup_secondCountableTopology (G : Subgroup Aˣ) : SecondCountableTopology ↥G := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : SecondCountableTopology A := (toPiCLE F A).toHomeomorph.secondCountableTopology
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- A closed subgroup of `Aˣ` is σ-compact (locally compact and second countable). -/
theorem subgroup_sigmaCompactSpace_of_isClosed (G : Subgroup Aˣ) (hG : IsClosed (G : Set Aˣ)) :
    SigmaCompactSpace ↥G := by
  have := subgroup_locallyCompactSpace_of_isClosed F A G hG
  have := subgroup_secondCountableTopology F A G
  infer_instance

end Topology

section TotallyDisconnected

variable (F) [PAdicField F]
variable (A : Type*) [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A]
  [IsModuleTopology F A]

include F

/-- The ambient algebra is totally disconnected (`F` is ultrametric, `A ≃ F^n`). -/
theorem totallyDisconnectedSpace_of_moduleTopology : TotallyDisconnectedSpace A :=
  (toPiCLE F A).toHomeomorph.symm.totallyDisconnectedSpace

/-- `Aˣ` is totally disconnected (it embeds in `A × Aᵐᵒᵖ`). -/
theorem units_totallyDisconnectedSpace : TotallyDisconnectedSpace Aˣ := by
  haveI := totallyDisconnectedSpace_of_moduleTopology F A
  haveI := isTopologicalRing_of_moduleTopology F A
  haveI : TotallyDisconnectedSpace Aᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := A)).totallyDisconnectedSpace
  exact (Units.isEmbedding_embedProduct (M := A)).isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- For `p`-adic `F`, every group of points `G(F) ⊆ Aˣ` is totally disconnected (Thesis §2.1: `G(F)`
is a totally disconnected locally compact group, an `ℓ`-group). Combined with
`subgroup_locallyCompactSpace_of_isClosed` and `subgroup_t2Space`, compact open subsets form a
basis of the topology, which is what the separation of distributions by test functions uses. -/
theorem totallyDisconnectedSpace_subgroup (G : Subgroup Aˣ) : TotallyDisconnectedSpace ↥G := by
  haveI := units_totallyDisconnectedSpace F A
  infer_instance

end TotallyDisconnected

section SubmoduleTopology

variable [LocalField F]

/-- A subspace of a finite-dimensional module with the module topology is a topological additive
group. -/
theorem submodule_isTopologicalAddGroup {E : Type*} [AddCommGroup E] [Module F E]
    [TopologicalSpace E] [IsModuleTopology F E] (p : Submodule F E) :
    IsTopologicalAddGroup ↥p :=
  haveI := IsModuleTopology.isTopologicalAddGroup F E
  IsInducing.subtypeVal.isTopologicalAddGroup p.subtype

/-- A subspace `p ≅ F^n` of a finite-dimensional module with the module topology carries the module
topology. -/
theorem submodule_isModuleTopology {E : Type*} [AddCommGroup E] [Module F E] [Module.Finite F E]
    [TopologicalSpace E] [IsModuleTopology F E] (p : Submodule F E) : IsModuleTopology F ↥p := by
  haveI : IsTopologicalAddGroup E := IsModuleTopology.isTopologicalAddGroup F E
  haveI : ContinuousSMul F E := IsModuleTopology.toContinuousSMul F E
  let e : E ≃L[F] (Fin (Module.finrank F E) → F) :=
    { (Module.finBasis F E).equivFun with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap
        (Module.finBasis F E).equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap
        (Module.finBasis F E).equivFun.symm.toLinearMap }
  haveI : T2Space E := e.toHomeomorph.symm.t2Space
  have hind : IsInducing (p.subtype : ↥p → E) := IsInducing.subtypeVal
  haveI : IsTopologicalAddGroup ↥p := hind.isTopologicalAddGroup p.subtype
  haveI : ContinuousSMul F ↥p :=
    hind.continuousSMul continuous_id (fun {c x} => p.subtype.map_smul c x)
  haveI : T2Space ↥p := (IsEmbedding.mk hind Subtype.val_injective).t2Space
  exact isModuleTopologyOfFiniteDimensional (𝕜 := F) (E := ↥p)

variable {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
  [TopologicalSpace A] [IsModuleTopology F A]

/-- A Lie subalgebra of the ambient algebra is a topological additive group. -/
theorem isTopologicalAddGroup_lieSubalgebra (𝔤 : LieSubalgebra F A) : IsTopologicalAddGroup ↥𝔤 :=
  submodule_isTopologicalAddGroup 𝔤.toSubmodule

/-- `𝔤 ≅ F^n` gives `𝔤` the instances needed for self-dual measures and for
`eqOn_of_isJHat` (`submodule_isModuleTopology`). -/
theorem isModuleTopology_lieSubalgebra (𝔤 : LieSubalgebra F A) : IsModuleTopology F ↥𝔤 :=
  submodule_isModuleTopology 𝔤.toSubmodule

/-- A subspace of a Lie subalgebra carries the module topology. -/
theorem isModuleTopology_submodule_lieSubalgebra (𝔤 : LieSubalgebra F A) (C : Submodule F ↥𝔤) :
    IsModuleTopology F ↥C := by
  haveI := isModuleTopology_lieSubalgebra 𝔤
  exact submodule_isModuleTopology C

end SubmoduleTopology

section SubmoduleTopologyPAdic

variable [PAdicField F] {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
  [TopologicalSpace A] [IsModuleTopology F A]

/-- The topological properties of a subspace `p ≅ F^n` of the ambient algebra used for Haar
measures. -/
theorem submodule_topology (p : Submodule F A) :
    LocallyCompactSpace ↥p ∧ TotallyDisconnectedSpace ↥p ∧ SigmaCompactSpace ↥p ∧
      SecondCountableTopology ↥p ∧ TopologicalSpace.PseudoMetrizableSpace ↥p := by
  haveI := submodule_isTopologicalAddGroup p
  haveI := submodule_isModuleTopology p
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI := t2Space_of_moduleTopology F A
  let e : ↥p ≃L[F] (Fin (Module.finrank F ↥p) → F) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨e.toHomeomorph.isClosedEmbedding.locallyCompactSpace,
    e.toHomeomorph.symm.totallyDisconnectedSpace,
    e.toHomeomorph.isClosedEmbedding.sigmaCompactSpace,
    e.toHomeomorph.isEmbedding.secondCountableTopology,
    e.toHomeomorph.isEmbedding.pseudoMetrizableSpace⟩

/-- The topological properties of a Lie subalgebra `𝔤 ≅ F^n` used for Haar measures and
`eqOn_of_isJHat` (`submodule_topology`). -/
theorem lieSubalgebra_topology (𝔤 : LieSubalgebra F A) :
    LocallyCompactSpace ↥𝔤 ∧ TotallyDisconnectedSpace ↥𝔤 ∧ SigmaCompactSpace ↥𝔤 ∧
      SecondCountableTopology ↥𝔤 ∧ TopologicalSpace.PseudoMetrizableSpace ↥𝔤 :=
  submodule_topology 𝔤.toSubmodule

end SubmoduleTopologyPAdic

/-- Elements of a group of points coerce directly to the ambient algebra, so that e.g.
`lieCentralizer 𝔤 x` typechecks for `x : ↥G`. -/
instance subgroupCoeAmbient {A : Type*} [Monoid A] (G : Subgroup Aˣ) : CoeOut ↥G A :=
  ⟨fun g ↦ ((g : Aˣ) : A)⟩

/-- Groups of points carry their Borel σ-algebra. -/
instance subgroupMeasurableSpace {A : Type*} [Monoid A] [TopologicalSpace A] (G : Subgroup Aˣ) :
    MeasurableSpace ↥G := borel ↥G

instance subgroupBorelSpace {A : Type*} [Monoid A] [TopologicalSpace A] (G : Subgroup Aˣ) :
    BorelSpace ↥G := ⟨rfl⟩

/-- Lie algebras carry their Borel σ-algebra. -/
instance lieSubalgebraMeasurableSpace {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [TopologicalSpace A] (𝔤 : LieSubalgebra R A) : MeasurableSpace ↥𝔤 := borel ↥𝔤

instance lieSubalgebraBorelSpace {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [TopologicalSpace A] (𝔤 : LieSubalgebra R A) : BorelSpace ↥𝔤 := ⟨rfl⟩


/-! ## 3. Algebraic notions (Thesis §2.1) -/

section MulRight

variable {K : Type*} [Field K]

/-- `p(R_x) = R_{p(x)}` for right multiplication. -/
theorem aeval_mulRight {A : Type*} [Ring A] [Algebra K A] (x : A) (p : Polynomial K) :
    Polynomial.aeval (LinearMap.mulRight K x) p = LinearMap.mulRight K (Polynomial.aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    ext z; simp [mul_add]
  | monomial n a =>
    ext z
    simp only [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
      LinearMap.pow_mulRight, LinearMap.mulRight_apply]
    rw [Algebra.smul_def, ← mul_assoc, ← mul_assoc, Algebra.commutes]

open Polynomial in
/-- If left multiplication by `a` is semisimple, so is right multiplication by `a` (both are
annihilated by the squarefree minimal polynomial of `L_a`). -/
theorem isSemisimple_mulRight_of_mulLeft {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]
    {a : A} (ha : Module.End.IsSemisimple (LinearMap.mulLeft K a)) :
    Module.End.IsSemisimple (LinearMap.mulRight K a) := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero ha.minpoly_squarefree ?_
  have hpa : aeval a (minpoly K (LinearMap.mulLeft K a)) = 0 := by
    have h1 : aeval (Algebra.lmul K A a) (minpoly K (LinearMap.mulLeft K a)) =
        Algebra.lmul K A (aeval a (minpoly K (LinearMap.mulLeft K a))) :=
      aeval_algHom_apply (Algebra.lmul K A) a _
    have h2 : aeval (LinearMap.mulLeft K a) (minpoly K (LinearMap.mulLeft K a)) = 0 :=
      minpoly.aeval K _
    have h3 := congrArg (fun f : Module.End K A => f 1) (h1.symm.trans h2)
    simpa using h3
  rw [aeval_mulRight, hpa, LinearMap.mulRight_zero_eq_zero]

/-- `L_a R_b` and `L_{a'} R_{b'}` commute when `a, a'` and `b, b'` do. -/
theorem commute_mulLeft_mul_mulRight {A : Type*} [Ring A] [Algebra K A] {a a' b b' : A}
    (ha : Commute a a') (hb : Commute b b') :
    Commute (LinearMap.mulLeft K a * LinearMap.mulRight K b)
      (LinearMap.mulLeft K a' * LinearMap.mulRight K b') := by
  refine LinearMap.ext fun z => ?_
  simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  simp only [mul_assoc]
  rw [show b' * b = b * b' from hb.eq.symm, ← mul_assoc a, ← mul_assoc a', ha.eq]

/-- If `L_u` is semisimple for a unit `u`, so is `L_{u⁻¹}` (`u⁻¹ ∈ K[u]`). -/
theorem isSemisimple_mulLeft_inv [PerfectField K] {A : Type*} [Ring A] [Algebra K A]
    [FiniteDimensional K A] {u : Aˣ} (hu : Module.End.IsSemisimple (LinearMap.mulLeft K (u : A))) :
    Module.End.IsSemisimple (LinearMap.mulLeft K ((u⁻¹ : Aˣ) : A)) := by
  have hmem : Algebra.lmul K A ((u⁻¹ : Aˣ) : A) ∈ Algebra.adjoin K {Algebra.lmul K A (u : A)} := by
    rw [← AlgHom.map_adjoin_singleton]
    exact Subalgebra.mem_map.mpr
      ⟨_, Units.inv_mem_adjoin u (IsIntegral.of_finite K (u : A)), rfl⟩
  exact Module.End.IsSemisimple.of_mem_adjoin_singleton hu hmem

/-- **`Ad(u) = L_u R_{u⁻¹}` is semisimple** for a unit `u` with `L_u` semisimple (`u⁻¹ ∈ K[u]`). -/
theorem isSemisimple_conj_of_mulLeft [PerfectField K] {A : Type*} [Ring A] [Algebra K A]
    [FiniteDimensional K A] {u : Aˣ} (hu : Module.End.IsSemisimple (LinearMap.mulLeft K (u : A))) :
    Module.End.IsSemisimple
      (LinearMap.mulLeft K (u : A) * LinearMap.mulRight K ((u⁻¹ : Aˣ) : A)) :=
  Module.End.IsSemisimple.mul_of_commute (LinearMap.commute_mulLeft_right _ _) hu
    (isSemisimple_mulRight_of_mulLeft (isSemisimple_mulLeft_inv hu))

end MulRight

/-- In a product of algebras, nilpotency is componentwise. -/
theorem isNilpotent_prod_iff {A₁ A₂ : Type*} [Ring A₁] [Ring A₂] {Y : A₁ × A₂} :
    IsNilpotent Y ↔ IsNilpotent Y.1 ∧ IsNilpotent Y.2 := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨⟨n, by rw [← Prod.pow_fst, hn]; rfl⟩, ⟨n, by rw [← Prod.pow_snd, hn]; rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨a + b, Prod.ext ?_ ?_⟩
    · rw [Prod.pow_fst, pow_add, ha, zero_mul]; rfl
    · rw [Prod.pow_snd, pow_add, hb, mul_zero]; rfl

section Algebraic

variable (F) {A : Type*} [Ring A] [Algebra F A]

/-- Conjugation `Ad g : a ↦ g a g⁻¹` on the ambient algebra (Thesis §2.1, `Ad`). -/
def conjAd (g : Aˣ) : A ≃ₐ[F] A where
  toFun a := (g : A) * a * (↑g⁻¹ : A)
  invFun a := (↑g⁻¹ : A) * a * (g : A)
  left_inv a := by simp [mul_assoc]
  right_inv a := by simp [mul_assoc]
  map_mul' a b := by simp [mul_assoc]
  map_add' a b := by simp [mul_add, add_mul]
  map_smul' r a := by simp [mul_smul_comm, smul_mul_assoc]

@[simp] lemma conjAd_apply (g : Aˣ) (a : A) : conjAd F g a = (g : A) * a * (↑g⁻¹ : A) := rfl

/-- `x` is semisimple: left multiplication by `x` on `A` is a semisimple endomorphism
(minimal polynomial squarefree; over a field of characteristic `0` this is diagonalizability over
`F̄`). For `A` containing a faithful representation this is the usual notion for both group and
Lie algebra elements (Thesis §2.1, `G_ss`, `𝔤_ss`). -/
def IsSS (x : A) : Prop := Module.End.IsSemisimple (LinearMap.mulLeft F x)

/-- `0` is semisimple. -/
theorem isSS_zero : IsSS F (0 : A) := by
  unfold IsSS
  rw [LinearMap.mulLeft_zero_eq_zero]
  exact Module.End.isSemisimple_zero

/-- `1` is semisimple. -/
theorem isSS_one : IsSS F (1 : A) := by
  unfold IsSS
  rw [LinearMap.mulLeft_one]
  exact Module.End.isSemisimple_id

variable {F}

/-- An element annihilated by a squarefree polynomial is semisimple. -/
theorem isSS_of_aeval_eq_zero {x : A} {p : Polynomial F} (hp : Squarefree p)
    (h : Polynomial.aeval x p = 0) : IsSS F x := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp ?_
  have := Polynomial.aeval_algHom_apply (Algebra.lmul F A) x p
  rw [h, map_zero] at this
  rw [← this]
  rfl

/-- `p(x) = 0` for `p` the minimal polynomial of left multiplication by `x`. -/
theorem aeval_minpoly_mulLeft (X : A) :
    Polynomial.aeval X (minpoly F (LinearMap.mulLeft F X)) = 0 :=
  (minpoly.algHom_eq (Algebra.lmul F A) Algebra.lmul_injective X).symm ▸ minpoly.aeval F X

/-- The centralizer `𝔤_x = {X ∈ 𝔤 | xX = Xx}`. For a unit `x` this is the Lie algebra
`Lie(G_x)` of the centralizer (fixed points of `Ad x`); for `x = X ∈ 𝔤` it is `Z_𝔤(X)`
(Thesis §2.1). -/
def lieCentralizer {K : Type*} [Field K] [Algebra K A] (𝔤 : LieSubalgebra K A) (x : A) :
    LieSubalgebra K A :=
  𝔤 ⊓ lieSubalgebraOfSubalgebra K A (Subalgebra.centralizer K {x})

lemma mem_lieCentralizer {K : Type*} [Field K] [Algebra K A] {𝔤 : LieSubalgebra K A} {x X : A} :
    X ∈ lieCentralizer 𝔤 x ↔ X ∈ 𝔤 ∧ x * X = X * x := by
  change X ∈ 𝔤 ∧ X ∈ Subalgebra.centralizer K {x} ↔ _
  simp [Subalgebra.mem_centralizer_iff, eq_comm]

omit [Algebra F A] in
/-- Centralizers in a product `𝔤 = 𝔤₁ × 𝔤₂ ⊆ A × B` are products of centralizers. -/
theorem mem_lieCentralizer_prod {K B : Type*} [Field K] [Algebra K A] [Ring B] [Algebra K B]
    {𝔤 : LieSubalgebra K (A × B)} {𝔤₁ : LieSubalgebra K A} {𝔤₂ : LieSubalgebra K B}
    (h : ∀ Z, Z ∈ 𝔤 ↔ Z.1 ∈ 𝔤₁ ∧ Z.2 ∈ 𝔤₂) (a Z : A × B) :
    Z ∈ lieCentralizer 𝔤 a ↔ Z.1 ∈ lieCentralizer 𝔤₁ a.1 ∧ Z.2 ∈ lieCentralizer 𝔤₂ a.2 := by
  simp only [mem_lieCentralizer, h, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul]
  tauto

omit [Algebra F A] in
/-- `dim 𝔤 = dim 𝔤₁ + dim 𝔤₂` for `𝔤 = 𝔤₁ × 𝔤₂ ⊆ A × B`. -/
theorem finrank_prod_of_mem_iff {K B : Type*} [Field K] [Algebra K A] [Ring B] [Algebra K B]
    [FiniteDimensional K A] [FiniteDimensional K B]
    {𝔤 : LieSubalgebra K (A × B)} {𝔤₁ : LieSubalgebra K A} {𝔤₂ : LieSubalgebra K B}
    (h : ∀ Z, Z ∈ 𝔤 ↔ Z.1 ∈ 𝔤₁ ∧ Z.2 ∈ 𝔤₂) :
    Module.finrank K 𝔤 = Module.finrank K 𝔤₁ + Module.finrank K 𝔤₂ := by
  have e : 𝔤.toSubmodule = 𝔤₁.toSubmodule.prod 𝔤₂.toSubmodule := by ext Z; exact h Z
  change Module.finrank K 𝔤.toSubmodule =
    Module.finrank K 𝔤₁.toSubmodule + Module.finrank K 𝔤₂.toSubmodule
  rw [e, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

/-- `𝔤_0 = 𝔤`. -/
@[simp] theorem lieCentralizer_zero {K : Type*} [Field K] [Algebra K A] (𝔤 : LieSubalgebra K A) :
    lieCentralizer 𝔤 0 = 𝔤 := by
  ext X
  simp [mem_lieCentralizer]

omit [Algebra F A] in
/-- `𝔤_1 = 𝔤`. -/
theorem lieCentralizer_one {K : Type*} [Field K] [Algebra K A] (𝔤 : LieSubalgebra K A) :
    lieCentralizer 𝔤 (1 : A) = 𝔤 := by
  ext X
  simp [mem_lieCentralizer]

omit [Algebra F A] in
/-- `(𝔤_x)_X = 𝔤_y` when the commutant of `y` is the intersection of those of `x` and `X`
(for `y = x e^X`: `exists_nhds_commute_mul_expA_conj_iff`). -/
theorem lieCentralizer_lieCentralizer_eq {K : Type*} [Field K] [Algebra K A]
    {𝔤 : LieSubalgebra K A} {x X y : A}
    (h : ∀ W : A, Commute W y ↔ Commute W x ∧ Commute W X) :
    lieCentralizer (lieCentralizer 𝔤 x) X = lieCentralizer 𝔤 y := by
  ext W
  simp only [mem_lieCentralizer]
  constructor
  · rintro ⟨⟨hW, hWx⟩, hWX⟩
    exact ⟨hW, ((h W).mpr ⟨Commute.symm hWx, Commute.symm hWX⟩).symm.eq⟩
  · rintro ⟨hW, hWy⟩
    obtain ⟨hWx, hWX⟩ := (h W).mp (Commute.symm hWy)
    exact ⟨⟨hW, hWx.symm.eq⟩, hWX.symm.eq⟩

/-- `𝔤_Y = 𝔤 ∩ ker (ad Y)`. -/
theorem lieCentralizer_toSubmodule_eq {K : Type*} [Field K] [Algebra K A]
    (𝔤 : LieSubalgebra K A) (Y : A) :
    (lieCentralizer 𝔤 Y).toSubmodule = 𝔤.toSubmodule ⊓ LinearMap.ker (LieAlgebra.ad K A Y) := by
  letI := LieRing.ofAssociativeRing (A := A)
  ext X
  rw [LieSubalgebra.mem_toSubmodule, mem_lieCentralizer, Submodule.mem_inf, LinearMap.mem_ker,
    LieAlgebra.ad_apply, Ring.lie_def, sub_eq_zero, LieSubalgebra.mem_toSubmodule]

/-- `dim ker(ad X)|_𝔤 = dim 𝔤_X` for `X ∈ 𝔤`. -/
theorem finrank_ker_ad_eq_finrank_lieCentralizer {K : Type*} [Field K] [Algebra K A]
    {𝔤 : LieSubalgebra K A} (X : ↥𝔤) :
    Module.finrank K ↥(LinearMap.ker (LieAlgebra.ad K ↥𝔤 X)) =
      Module.finrank K ↥(lieCentralizer 𝔤 (X : A)) := by
  letI := LieRing.ofAssociativeRing (A := A)
  have hle : (lieCentralizer 𝔤 (X : A)).toSubmodule ≤ 𝔤.toSubmodule :=
    fun Z hZ => (mem_lieCentralizer.mp hZ).1
  have key : ∀ Z : ↥𝔤, ((⁅X, Z⁆ : ↥𝔤) : A) = (X : A) * Z - Z * X := fun Z => by
    simp [Ring.lie_def]
  have heq : LinearMap.ker (LieAlgebra.ad K ↥𝔤 X) =
      (lieCentralizer 𝔤 (X : A)).toSubmodule.comap 𝔤.toSubmodule.subtype := by
    ext Z
    rw [LinearMap.mem_ker, Submodule.mem_comap, LieSubalgebra.mem_toSubmodule,
      mem_lieCentralizer, LieAlgebra.ad_apply]
    constructor
    · intro h
      exact ⟨Z.property, sub_eq_zero.mp ((key Z).symm.trans (congrArg Subtype.val h))⟩
    · rintro ⟨-, h⟩
      exact Subtype.ext (by rw [key]; exact sub_eq_zero.mpr h)
  rw [heq]
  exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq

/-- **`ker (1 − Ad a)^k = ker (ad a)^k`** for a unit `a`: `1 − Ad a = −R_{a⁻¹} ∘ ad a`, where
`R_{a⁻¹}` is invertible and commutes with `ad a`. -/
theorem ker_one_sub_conjAd_pow (a : Aˣ) (k : ℕ) :
    LinearMap.ker ((1 - (conjAd F a).toLinearEquiv.toLinearMap) ^ k) =
      LinearMap.ker (LieAlgebra.ad F A (a : A) ^ k) := by
  set R : Module.End F A := -LinearMap.mulRight F ((a⁻¹ : Aˣ) : A)
  have he : 1 - (conjAd F a).toLinearEquiv.toLinearMap = R * LieAlgebra.ad F A (a : A) := by
    refine LinearMap.ext fun y => ?_
    simp only [R, LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp,
      LinearMap.neg_apply, LinearMap.mulRight_apply, LieAlgebra.ad_apply, Ring.lie_def, sub_mul,
      mul_assoc, Units.mul_inv, mul_one]
    change y - (a : A) * y * ((a⁻¹ : Aˣ) : A) = _
    rw [mul_assoc]
    abel
  have hc : Commute R (LieAlgebra.ad F A (a : A)) := by
    refine Commute.neg_left (LinearMap.ext fun y => ?_)
    simp only [mul_apply_eq_comp, LinearMap.mulRight_apply, LieAlgebra.ad_apply, Ring.lie_def,
      sub_mul, mul_assoc, Units.mul_inv, Units.inv_mul, mul_one]
  have hu : IsUnit R := ⟨⟨R, -LinearMap.mulRight F (a : A),
    LinearMap.ext fun y => by simp [R, mul_assoc],
    LinearMap.ext fun y => by simp [R, mul_assoc]⟩, rfl⟩
  rw [he, hc.mul_pow, Module.End.mul_eq_comp, LinearMap.ker_comp_of_ker_eq_bot]
  exact LinearMap.ker_eq_bot.mpr ((Module.End.isUnit_iff _).mp (hu.pow k)).1

/-- A Lie subalgebra of an associative algebra is abelian iff its elements commute. -/
theorem isLieAbelian_iff_forall_commute {K : Type*} [Field K] [Algebra K A]
    {𝔤 : LieSubalgebra K A} : IsLieAbelian 𝔤 ↔ ∀ X₁ ∈ 𝔤, ∀ X₂ ∈ 𝔤, X₁ * X₂ = X₂ * X₁ :=
  ⟨fun h X₁ h₁ X₂ h₂ => by
    have := congrArg Subtype.val (h.trivial ⟨X₁, h₁⟩ ⟨X₂, h₂⟩)
    rwa [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero, sub_eq_zero] at this,
   fun h => ⟨fun X₁ X₂ => Subtype.ext (by
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero, sub_eq_zero]
    exact h _ X₁.2 _ X₂.2)⟩⟩

/-- The centralizer `G_x = Z_G(x)` of `x` in `G` (Thesis §2.1). -/
def grpCentralizer (G : Subgroup Aˣ) (x : Aˣ) : Subgroup Aˣ :=
  G ⊓ Subgroup.centralizer {x}

omit [Algebra F A] in
/-- `G_1 = G`. -/
theorem grpCentralizer_one (G : Subgroup Aˣ) : grpCentralizer G 1 = G := by
  ext g
  simp [grpCentralizer, Subgroup.mem_centralizer_iff]

/-- `x` is regular semisimple for `𝔤`: semisimple, and `𝔤_x` is abelian. In characteristic `0`
with connected reductive centralizers (true for `GSpin`, Steinberg), `G_x^0` is then a maximal
torus (Thesis §2.1, `G_reg`, `𝔤_reg`). -/
def IsRegularSS (𝔤 : LieSubalgebra F A) (x : A) : Prop :=
  IsSS F x ∧ IsLieAbelian ↥(lieCentralizer 𝔤 x)

/-- The regular semisimple set `G_reg(F)` (Thesis §2.1). -/
def regularSet (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) : Set ↥G :=
  {g | IsRegularSS 𝔤 ((g : Aˣ) : A)}

/-- The regular semisimple set `𝔤_reg(F)` of the Lie algebra (Thesis §2.1). -/
def regularSetLie (𝔤 : LieSubalgebra F A) : Set A :=
  {X | X ∈ 𝔤 ∧ IsRegularSS 𝔤 X}

/-- `c X` is regular semisimple iff `X` is, for `c ≠ 0`. -/
theorem isRegularSS_smul_iff {𝔤 : LieSubalgebra F A} {c : F} (hc : c ≠ 0) (X : A) :
    IsRegularSS 𝔤 (c • X) ↔ IsRegularSS 𝔤 X := by
  have hml : LinearMap.mulLeft F (c • X) = c • LinearMap.mulLeft F X :=
    LinearMap.ext fun Y => by simp
  have hcent : lieCentralizer 𝔤 (c • X) = lieCentralizer 𝔤 X := by
    ext Z
    rw [mem_lieCentralizer, mem_lieCentralizer, smul_mul_assoc, mul_smul_comm]
    exact and_congr_right fun _ => ⟨fun h => smul_right_injective A hc h, fun h => by rw [h]⟩
  unfold IsRegularSS IsSS
  rw [hml, Module.End.IsSemisimple_smul_iff hc, hcent]

/-- `Ad(u x) = Ad(x)` for a central unit `u`. -/
theorem conjAd_central_mul (u x : Aˣ) (hu : ∀ a : A, (u : A) * a = a * u) :
    conjAd F (u * x) = conjAd F x := by
  refine AlgEquiv.ext fun X => ?_
  show ((u * x : Aˣ) : A) * X * (((u * x)⁻¹ : Aˣ) : A) = (x : A) * X * ((x⁻¹ : Aˣ) : A)
  rw [mul_inv_rev, Units.val_mul, Units.val_mul]
  calc (u : A) * x * X * (↑x⁻¹ * ↑u⁻¹) = (u : A) * (x * X * ↑x⁻¹) * ↑u⁻¹ := by
        simp only [mul_assoc]
    _ = (x * X * ↑x⁻¹) * u * ↑u⁻¹ := by rw [hu]
    _ = (x : A) * X * ↑x⁻¹ := by rw [mul_assoc _ (u : A), Units.mul_inv, mul_one]

variable [LocalField F] [Module.Finite F A]

/-- The Weyl discriminant `D^G(x) = |det(1 - Ad x)|_{𝔤/𝔤_x}|_F` (Thesis §2.1), computed as the
absolute value of the trailing coefficient of the characteristic polynomial of `1 - Ad x` on `𝔤`.
This agrees with the thesis for semisimple `x` (then `1 - Ad x` is semisimple, so its kernel
`𝔤_x` equals its generalized kernel); `0` if `𝔤` is not `Ad x`-stable. -/
def weylDisc (𝔤 : LieSubalgebra F A) (x : Aˣ) : ℝ :=
  if h : ∀ X ∈ 𝔤.toSubmodule, conjAd F x X ∈ 𝔤.toSubmodule then
    absF (LinearMap.charpoly
      (1 - (conjAd F x).toLinearEquiv.toLinearMap.restrict h)).trailingCoeff
  else 0

/-- `D^G ≥ 0`. -/
theorem weylDisc_nonneg (𝔤 : LieSubalgebra F A) (x : Aˣ) : 0 ≤ weylDisc 𝔤 x := by
  unfold weylDisc; split_ifs <;> simp [absF_nonneg]

/-- The Lie algebra Weyl discriminant `D^G(X) = |det(ad X)|_{𝔤/𝔤_X}|_F` (Thesis §2.1), via the
trailing coefficient of the characteristic polynomial of `ad X` on `𝔤`; `0` if `X ∉ 𝔤`. -/
def weylDiscLie (𝔤 : LieSubalgebra F A) (X : A) : ℝ :=
  if h : ∀ Y ∈ 𝔤.toSubmodule, (LinearMap.mulLeft F X - LinearMap.mulRight F X) Y ∈ 𝔤.toSubmodule
  then absF (LinearMap.charpoly
      ((LinearMap.mulLeft F X - LinearMap.mulRight F X).restrict h)).trailingCoeff
  else 0

/-- **`D^G` is invariant under conjugation** by a unit `u` normalizing `𝔤`: `ad (u X u⁻¹)` on `𝔤`
is conjugate to `ad X` by `Ad u` (`LinearEquiv.charpoly_conj`). -/
theorem weylDiscLie_units_conj (𝔤 : LieSubalgebra F A) (u : Aˣ)
    (hu : 𝔤.toSubmodule.map (conjAd F u).toLinearMap = 𝔤.toSubmodule) {X : A} (hX : X ∈ 𝔤) :
    weylDiscLie 𝔤 ((u : A) * X * ((u⁻¹ : Aˣ) : A)) = weylDiscLie 𝔤 X := by
  have h1 : ∀ Z ∈ 𝔤, ∀ Y ∈ 𝔤.toSubmodule,
      (LinearMap.mulLeft F Z - LinearMap.mulRight F Z) Y ∈ 𝔤.toSubmodule := by
    intro Z hZ Y hY
    have := 𝔤.lie_mem hZ hY
    rwa [Ring.lie_def] at this
  have hX' : (u : A) * X * ((u⁻¹ : Aˣ) : A) ∈ 𝔤 := by
    have : conjAd F u X ∈ 𝔤.toSubmodule.map (conjAd F u).toLinearMap := ⟨X, hX, rfl⟩
    rw [hu] at this
    exact this
  let c : ↥𝔤.toSubmodule ≃ₗ[F] ↥𝔤.toSubmodule :=
    (conjAd F u).toLinearEquiv.ofSubmodules _ _ hu
  unfold weylDiscLie
  rw [dite_eq_left (h1 _ hX'), dite_eq_left (h1 _ hX)]
  congr 2
  rw [← LinearEquiv.charpoly_conj c.symm]
  congr 1
  refine LinearMap.ext fun Y => Subtype.ext ?_
  change ((u⁻¹ : Aˣ) : A) * ((u : A) * X * ((u⁻¹ : Aˣ) : A) * ((u : A) * Y * ((u⁻¹ : Aˣ) : A)) -
      (u : A) * Y * ((u⁻¹ : Aˣ) : A) * ((u : A) * X * ((u⁻¹ : Aˣ) : A))) * ((u⁻¹⁻¹ : Aˣ) : A) =
    X * Y - Y * X
  simp only [inv_inv, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul,
    mul_one]

/-- **`D^G` is invariant under conjugation** by a unit `u` normalizing `𝔤`: `1 − Ad(u x u⁻¹)` on
`𝔤` is conjugate to `1 − Ad x` by `Ad u` (`LinearEquiv.charpoly_conj`).  The group analogue of
`weylDiscLie_units_conj`. -/
theorem weylDisc_units_conj (𝔤 : LieSubalgebra F A) (u : Aˣ)
    (hmap : 𝔤.toSubmodule.map (conjAd F u).toLinearMap = 𝔤.toSubmodule) (x : Aˣ) :
    weylDisc 𝔤 (u * x * u⁻¹) = weylDisc 𝔤 x := by
  have hu : ∀ X ∈ 𝔤.toSubmodule, conjAd F u X ∈ 𝔤.toSubmodule := fun X hX => by
    rw [← hmap]; exact ⟨X, hX, rfl⟩
  have hu' : ∀ X ∈ 𝔤.toSubmodule, conjAd F u⁻¹ X ∈ 𝔤.toSubmodule := fun X hX => by
    rw [← hmap] at hX
    obtain ⟨Y, hY, rfl⟩ := hX
    simpa [mul_assoc] using hY
  have hc : ∀ X, conjAd F (u * x * u⁻¹) X = conjAd F u (conjAd F x (conjAd F u⁻¹ X)) := by
    intro X; simp [mul_assoc]
  have hc' : ∀ X, conjAd F x X = conjAd F u⁻¹ (conjAd F (u * x * u⁻¹) (conjAd F u X)) := by
    intro X; simp [mul_assoc]
  unfold weylDisc
  by_cases hx : ∀ X ∈ 𝔤.toSubmodule, conjAd F x X ∈ 𝔤.toSubmodule
  · have hx' : ∀ X ∈ 𝔤.toSubmodule, conjAd F (u * x * u⁻¹) X ∈ 𝔤.toSubmodule := fun X hX => by
      rw [hc]; exact hu _ (hx _ (hu' _ hX))
    rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hx')]
    let c : ↥𝔤.toSubmodule ≃ₗ[F] ↥𝔤.toSubmodule :=
      { toFun := fun X => ⟨conjAd F u X, hu _ X.2⟩
        invFun := fun X => ⟨conjAd F u⁻¹ X, hu' _ X.2⟩
        map_add' := fun X Y => Subtype.ext (map_add _ _ _)
        map_smul' := fun r X => Subtype.ext (map_smul _ _ _)
        left_inv := fun X => Subtype.ext (by simp [mul_assoc])
        right_inv := fun X => Subtype.ext (by simp [mul_assoc]) }
    congr 2
    rw [← LinearEquiv.charpoly_conj c.symm]
    congr 1
    refine LinearMap.ext fun Y => Subtype.ext ?_
    simp [LinearEquiv.conj_apply, c, mul_sub, sub_mul, mul_assoc]
    exact (mul_assoc _ _ _).symm
  · have hx' : ¬ ∀ X ∈ 𝔤.toSubmodule, conjAd F (u * x * u⁻¹) X ∈ 𝔤.toSubmodule := fun h =>
      hx fun X hX => by rw [hc']; exact hu' _ (h _ (hu _ hX))
    rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hx')]

/-- `weylDisc_units_conj` with two inclusions as hypothesis: `Ad u` and `Ad u⁻¹` preserve `𝔤`. -/
theorem weylDisc_units_conj_of_mem (𝔤 : LieSubalgebra F A) (u : Aˣ)
    (hu : ∀ X ∈ 𝔤, conjAd F u X ∈ 𝔤) (hu' : ∀ X ∈ 𝔤, conjAd F u⁻¹ X ∈ 𝔤) (x : Aˣ) :
    weylDisc 𝔤 (u * x * u⁻¹) = weylDisc 𝔤 x :=
  weylDisc_units_conj 𝔤 u (le_antisymm (Submodule.map_le_iff_le_comap.2 hu)
    fun X hX => ⟨_, hu' X hX, by simp [mul_assoc]⟩) x

/-- `D^G(u x) = D^G(x)` for a unit `u` central in the ambient algebra (`Ad(u x) = Ad x`). -/
theorem weylDisc_units_central_mul (𝔤 : LieSubalgebra F A) (u x : Aˣ)
    (hu : ∀ a : A, (u : A) * a = a * u) :
    weylDisc 𝔤 (u * x) = weylDisc 𝔤 x := by
  unfold weylDisc
  rw [conjAd_central_mul u x hu]

end Algebraic

section LinearDecomp

/-- `𝔥 = 𝔷 ⊕ 𝔪` (internal direct sum) as a linear isomorphism `𝔷 × 𝔪 ≃ 𝔥`, `(z, m) ↦ z + m`. -/
theorem exists_linearEquiv_prod_of_isCompl {F : Type*} [Field F] {A : Type*} [Ring A]
    [Algebra F A] {𝔥 𝔪 : LieSubalgebra F A} {𝔷 : Submodule F A}
    (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule) (hdisj : Disjoint 𝔷 𝔪.toSubmodule) :
    ∃ Φ : (↥𝔷 × ↥𝔪) ≃ₗ[F] ↥𝔥, ∀ p, (Φ p : A) = (p.1 : A) + (p.2 : A) := by
  have h𝔷 : ∀ z ∈ 𝔷, z ∈ 𝔥.toSubmodule := fun z hz => by rw [hsum]; exact Submodule.mem_sup_left hz
  have h𝔪 : ∀ m ∈ 𝔪, m ∈ 𝔥.toSubmodule := fun m hm => by
    rw [hsum]; exact Submodule.mem_sup_right hm
  let f : (↥𝔷 × ↥𝔪) →ₗ[F] ↥𝔥 :=
    { toFun := fun p => ⟨(p.1 : A) + (p.2 : A), 𝔥.add_mem (h𝔷 _ p.1.2) (h𝔪 _ p.2.2)⟩
      map_add' := fun p q => Subtype.ext (by
        change (p.1 : A) + q.1 + (p.2 + q.2) = (p.1 + p.2) + (q.1 + q.2)
        abel)
      map_smul' := fun c p => Subtype.ext (by simp [smul_add]) }
  have hinj : Function.Injective f := by
    intro p q hpq
    have h : (p.1 : A) - (q.1 : A) = (q.2 : A) - (p.2 : A) := by
      have := congrArg Subtype.val hpq
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
    have h0 : (p.1 : A) - (q.1 : A) = 0 :=
      Submodule.disjoint_def.mp hdisj _ (sub_mem p.1.2 q.1.2) (h ▸ sub_mem q.2.2 p.2.2)
    have h1 : p.1 = q.1 := Subtype.ext (sub_eq_zero.mp h0)
    have h2 : p.2 = q.2 := Subtype.ext (by rw [h0] at h; exact (sub_eq_zero.mp h.symm).symm)
    exact Prod.ext h1 h2
  have hsurj : Function.Surjective f := by
    intro Y
    have hY : (Y : A) ∈ 𝔷 ⊔ 𝔪.toSubmodule := by rw [← hsum]; exact Y.2
    obtain ⟨z, hz, m, hm, hzm⟩ := Submodule.mem_sup.mp hY
    exact ⟨(⟨z, hz⟩, ⟨m, hm⟩), Subtype.ext hzm⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun p => rfl⟩

/-- **Nilpotent elements avoid a central orthogonal summand**: let `b` be a symmetric form on `A`
with `b(X, N) = 0` whenever `X` commutes with the nilpotent element `N` (true for a trace form),
and let `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` commuting with `𝔥`, `b(𝔷, 𝔪) = 0` and `b` nondegenerate on `𝔥`.
Then every nilpotent `N ∈ 𝔥` lies in `𝔪`: writing `N = Z + M`, `b(Z, Z') = b(Z', N) = 0` for
`Z' ∈ 𝔷` and `b(Z, 𝔪) = 0`, so `Z = 0`. -/
theorem mem_of_isNilpotent_of_central_sup {F : Type*} [CommRing F] {A : Type*} [Ring A]
    [Algebra F A] {b : LinearMap.BilinForm F A}
    (hb : ∀ X Y : A, b X Y = b Y X)
    (hnil : ∀ X Y : A, Commute X Y → IsNilpotent Y → b X Y = 0)
    {𝔥 𝔷 𝔪 : Submodule F A} (hsum : 𝔥 = 𝔷 ⊔ 𝔪) (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a)
    (horth : ∀ Z ∈ 𝔷, ∀ Y ∈ 𝔪, b Z Y = 0)
    (hnd : ∀ Z ∈ 𝔥, (∀ X ∈ 𝔥, b Z X = 0) → Z = 0)
    {N : A} (hN : N ∈ 𝔥) (hn : IsNilpotent N) : N ∈ 𝔪 := by
  have hN' := hN
  rw [hsum] at hN'
  obtain ⟨Z, hZ, M, hM, rfl⟩ := Submodule.mem_sup.mp hN'
  have hZ𝔥 : Z ∈ 𝔥 := hsum ▸ Submodule.mem_sup_left hZ
  have hZ0 : Z = 0 := by
    refine hnd Z hZ𝔥 fun X hX => ?_
    rw [hsum] at hX
    obtain ⟨Z', hZ', M', hM', rfl⟩ := Submodule.mem_sup.mp hX
    have h1 : b Z' (Z + M) = 0 := hnil _ _ (hcen Z' hZ' _ hN) hn
    rw [map_add, horth Z' hZ' M hM, add_zero] at h1
    rw [map_add, horth Z hZ M' hM', add_zero, hb, h1]
  rw [hZ0, zero_add]
  exact hM

end LinearDecomp

/-! ### Semisimplicity of inverses, products and sums -/

section Semisimple

variable {A : Type*} [Ring A] [Algebra F A]

/-- Semisimplicity is invariant under conjugation by a unit (`a ↦ u a` intertwines left
multiplication by `a` and by `u a u⁻¹`). -/
theorem isSS_units_conj (u : Aˣ) (a : A) : IsSS F ((u : A) * a * ((u⁻¹ : Aˣ) : A)) ↔ IsSS F a := by
  let e : A ≃ₗ[F] A := LinearEquiv.ofLinearMap (LinearMap.mulLeft F (u : A))
    (LinearMap.mulLeft F ((u⁻¹ : Aˣ) : A)) (by ext b; simp [← mul_assoc])
    (by ext b; simp [← mul_assoc])
  refine (LinearEquiv.isSemisimple_iff _ _ e ?_).symm
  ext b
  simp [e, mul_assoc]

/-- Semisimplicity is preserved by algebra homomorphisms: `p(a) = 0` with `p` squarefree gives
`p(φ a) = 0`.  Used for `x ↦ incl x`, `C(W) → C(V)`. -/
theorem isSS_algHom {A B : Type*} [Ring A] [Algebra F A] [FiniteDimensional F A] [Ring B]
    [Algebra F B] (φ : A →ₐ[F] B) {a : A} (ha : IsSS F a) : IsSS F (φ a) := by
  set p := minpoly F (LinearMap.mulLeft F a)
  have hsq : Squarefree p := Module.End.IsSemisimple.minpoly_squarefree ha
  have h0 : Polynomial.aeval (Algebra.lmul F A a) p = 0 := minpoly.aeval F _
  rw [Polynomial.aeval_algHom_apply] at h0
  have h1 : Polynomial.aeval a p = 0 :=
    Algebra.lmul_injective (R := F) (h0.trans (map_zero _).symm)
  have h3 : Polynomial.aeval (Algebra.lmul F B (φ a)) p = 0 := by
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, h1, map_zero, map_zero]
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq h3

/-- In a finite-dimensional algebra, `x` is semisimple (`L_x` semisimple) iff its minimal
polynomial is squarefree (`L : A → End A` is an injective algebra map). -/
theorem isSS_iff_squarefree_minpoly {A : Type*} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (a : A) : IsSS F a ↔ Squarefree (minpoly F a) := by
  have hm : minpoly F (LinearMap.mulLeft F a) = minpoly F a :=
    minpoly.algHom_eq (Algebra.lmul F A) (Algebra.lmul_injective (R := F) (A := A)) a
  constructor
  · intro h; rw [← hm]; exact h.minpoly_squarefree
  · intro h
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero h ?_
    rw [← hm]; exact minpoly.aeval F _

/-- An element of `F[u]` is semisimple if `u` is. -/
theorem isSS_of_mem_adjoin [PerfectField F] [FiniteDimensional F A] {u Y : A} (hu : IsSS F u)
    (hY : Y ∈ Algebra.adjoin F {u}) : IsSS F Y := by
  have hmem : Algebra.lmul F A Y ∈ Algebra.adjoin F {Algebra.lmul F A u} := by
    rw [← AlgHom.map_adjoin_singleton]
    exact Subalgebra.mem_map.mpr ⟨_, hY, rfl⟩
  exact Module.End.IsSemisimple.of_mem_adjoin_singleton hu hmem

/-- The inverse of a semisimple unit is semisimple (it lies in `F[u]`). -/
theorem isSS_coe_inv [PerfectField F] [FiniteDimensional F A] {u : Aˣ} (hu : IsSS F (u : A)) :
    IsSS F ((u⁻¹ : Aˣ) : A) :=
  isSS_of_mem_adjoin hu (Units.inv_mem_adjoin u (IsIntegral.of_finite F (u : A)))

/-- The product of commuting semisimple elements is semisimple. -/
theorem isSS_mul_of_commute [PerfectField F] [FiniteDimensional F A] {a c : A} (h : Commute a c)
    (ha : IsSS F a) (hc : IsSS F c) : IsSS F (a * c) := by
  unfold IsSS at *
  rw [LinearMap.mulLeft_mul]
  exact Module.End.IsSemisimple.mul_of_commute (h.map (Algebra.lmul F A)) ha hc

/-- A power of a semisimple element is semisimple. -/
theorem isSS_pow [FiniteDimensional F A] {a : A} (ha : IsSS F a) (n : ℕ) : IsSS F (a ^ n) := by
  change Module.End.IsSemisimple (Algebra.lmul F A (a ^ n))
  rw [map_pow]
  exact ha.pow n

/-- The sum of commuting semisimple elements is semisimple. -/
theorem isSS_add_of_commute [PerfectField F] [FiniteDimensional F A] {a c : A} (h : Commute a c)
    (ha : IsSS F a) (hc : IsSS F c) : IsSS F (a + c) := by
  unfold IsSS at *
  rw [show LinearMap.mulLeft F (a + c) = LinearMap.mulLeft F a + LinearMap.mulLeft F c from
    LinearMap.ext fun w => add_mul a c w]
  exact Module.End.IsSemisimple.add_of_commute (h.map (Algebra.lmul F A)) ha hc

/-- **Translation by a central semisimple element preserves regularity**: if `Y` is semisimple and
commutes with every element of `𝔥`, then `Z + Y` is regular semisimple in `𝔥` iff `Z` is, for
`Z ∈ 𝔥` (same centralizer in `𝔥`; sums of commuting semisimple elements are semisimple). -/
theorem isRegularSS_add_iff_of_central [PerfectField F] [FiniteDimensional F A]
    {𝔥 : LieSubalgebra F A} {Y : A} (hY : IsSS F Y) (hc : ∀ W ∈ 𝔥, Commute W Y) {Z : A}
    (hZ : Z ∈ 𝔥) : IsRegularSS 𝔥 (Z + Y) ↔ IsRegularSS 𝔥 Z := by
  have hC : lieCentralizer 𝔥 (Z + Y) = lieCentralizer 𝔥 Z := by
    ext W
    rw [mem_lieCentralizer, mem_lieCentralizer]
    refine and_congr_right fun hW => ?_
    rw [add_mul, mul_add, (hc W hW).eq]
    exact add_left_inj _
  have hnY : IsSS F (-Y) := by
    unfold IsSS at *
    rw [show LinearMap.mulLeft F (-Y) = (-1 : F) • LinearMap.mulLeft F Y from
      LinearMap.ext fun w => by simp]
    exact Module.End.IsSemisimple_smul _ hY
  have hZY : Commute Z Y := hc Z hZ
  unfold IsRegularSS
  rw [hC]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => isSS_add_of_commute hZY h hY⟩
  have := isSS_add_of_commute ((hZY.add_left (Commute.refl Y)).neg_right) h hnY
  rwa [add_neg_cancel_right] at this


/-- A semisimple endomorphism is semisimple as an element of the algebra of endomorphisms. -/
theorem isSS_of_isSemisimple {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {X : Module.End F U} (hX : X.IsSemisimple) : IsSS F X := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hX.minpoly_squarefree ?_
  have := Polynomial.aeval_algHom_apply (Algebra.lmul F (Module.End F U)) X (minpoly F X)
  rw [minpoly.aeval, map_zero] at this
  rw [← this]
  rfl


/-- An endomorphism is semisimple as an element of the algebra of endomorphisms iff it is a
semisimple endomorphism: `L_X` and `X` have the same minimal polynomial (`Algebra.lmul` is
injective). -/
theorem isSS_iff_isSemisimple {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {X : Module.End F U} : IsSS F X ↔ X.IsSemisimple := by
  refine ⟨fun hX => ?_, isSS_of_isSemisimple⟩
  have h : minpoly F (Algebra.lmul F (Module.End F U) X) = minpoly F X :=
    minpoly.algHom_eq _ (Algebra.lmul_injective (R := F)) X
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero ?_ (minpoly.aeval F X)
  rw [← h]
  exact Module.End.IsSemisimple.minpoly_squarefree hX

/-- A scalar multiple of a semisimple element is semisimple. -/
theorem isSS_smul {x : A} (c : F) (hx : IsSS F x) : IsSS F (c • x) := by
  have e : LinearMap.mulLeft F (c • x) = c • LinearMap.mulLeft F x := by
    ext; simp
  unfold IsSS at hx ⊢
  rw [e]
  exact Module.End.IsSemisimple_smul c hx

end Semisimple


/-! ### The elliptic regular set (Thesis §2.5) -/

section Elliptic

variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A]

/-- The elliptic regular set `G(F)_ell ∩ G_reg(F)` (Thesis §2.5, `Γ_ell(G) ∩ Γ_reg(G)`; the thesis
uses "elliptic" without defining it, following BP §1.1, p. 13: `x` is elliptic if it lies in a
maximal torus `T` with `A_T = A_G`): the regular
semisimple `x` whose centralizer is compact modulo the split centre `A_G(F)`, given here as the
subgroup `Az ⊆ G(F)` (for the GGP group, `ellRegSet d := ellipticRegularSet d.G d.lie d.AG`).
For regular `x` the centralizer `G_x(F)` contains the maximal torus `T(F) = G_x^0(F)` with finite
index (and equals it for `GSpin`, whose derived group is simply connected, Steinberg), so
compactness of `G_x(F)/A_G(F)` is the same as `T/A_G` being anisotropic, i.e. `T` elliptic.
The quotient `G(F)/Az` is the left coset space with the quotient topology (`Az` need not be
normal for the definition). -/
def ellipticRegularSet (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) (Az : Subgroup ↥G) : Set ↥G :=
  {x | x ∈ regularSet G 𝔤 ∧
    IsCompact ((QuotientGroup.mk (s := Az) '' (Subgroup.centralizer ({x} : Set ↥G) : Set ↥G)) :
      Set (↥G ⧸ Az))}

lemma mem_ellipticRegularSet {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} {Az : Subgroup ↥G}
    {x : ↥G} : x ∈ ellipticRegularSet G 𝔤 Az ↔ x ∈ regularSet G 𝔤 ∧
      IsCompact ((QuotientGroup.mk (s := Az) '' (Subgroup.centralizer ({x} : Set ↥G) : Set ↥G)) :
        Set (↥G ⧸ Az)) := Iff.rfl

/-- Elliptic regular elements are regular semisimple. -/
lemma ellipticRegularSet_subset_regularSet (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A)
    (Az : Subgroup ↥G) : ellipticRegularSet G 𝔤 Az ⊆ regularSet G 𝔤 := fun _ hx => hx.1

end Elliptic

/-! ## 4. The exponential -/

section PAdicBound

variable (F) [PAdicField F]

/-- The restriction of the norm of `F` to `ℚ ⊆ F`, as an absolute value on `ℚ`. -/
def ratAbsF : AbsoluteValue ℚ ℝ where
  toFun q := ‖(q : F)‖
  map_mul' a b := by simp
  nonneg' _ := norm_nonneg _
  eq_zero' a := by simp
  add_le' a b := by simpa using norm_add_le (a : F) b

/-- The norm of `F` is nontrivial on `ℚ`: otherwise `ℤ ⊆ F` would be an infinite `1`-separated
subset of the compact unit ball. -/
lemma ratAbsF_isNontrivial : (ratAbsF F).IsNontrivial := by
  by_contra h
  simp only [AbsoluteValue.IsNontrivial, not_exists, not_and, not_not] at h
  have hint : ∀ k : ℤ, k ≠ 0 → ‖(k : F)‖ = 1 := fun k hk => by
    have := h k (by exact_mod_cast hk)
    simpa [ratAbsF] using this
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hmem : ∀ n : ℕ, ((n : ℤ) : F) ∈ Metric.closedBall (0 : F) 1 := by
    intro n
    rcases eq_or_ne (n : ℤ) 0 with h0 | h0
    · simp [h0]
    · exact mem_closedBall_zero_iff.mpr (hint _ h0).le
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : F) 1).tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq (1 / 2) (by norm_num)
  have h1 := hN (N + 1) (by omega)
  have hne : ((φ (N + 1) : ℤ) - (φ N : ℤ)) ≠ 0 := by
    have := hφ (Nat.lt_add_one N); omega
  simp only [Function.comp, dist_eq_norm, ← Int.cast_sub, hint _ hne] at h1
  norm_num at h1

/-- `p`-adic content of the exponential: `|1/n!|_F ≤ R^n`. By Ostrowski (Mathlib
`Rat.AbsoluteValue.equiv_padic_of_bounded`) `‖·‖_F` restricted to `ℚ` is a power of `|·|_p`, and
`v_p(n!) ≤ n`. -/
lemma exists_norm_factorial_inv_le :
    ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, ‖((n.factorial : F))⁻¹‖ ≤ R ^ n := by
  have bdd : ∀ n : ℕ, ratAbsF F n ≤ 1 := fun n => by
    simpa [ratAbsF] using (isUltrametricDist_iff_forall_norm_natCast_le_one.mp inferInstance n)
  obtain ⟨p, ⟨hp, hequiv⟩, -⟩ :=
    Rat.AbsoluteValue.equiv_padic_of_bounded (ratAbsF_isNontrivial F) bdd
  obtain ⟨c, hc, hcn⟩ := Rat.AbsoluteValue.exists_nat_rpow_iff_isEquiv.mpr hequiv
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  set r : ℝ := ((p : ℝ)⁻¹) ^ (1 / c) with hr
  have hr0 : 0 < r := by positivity
  refine ⟨r⁻¹, inv_pos.mpr hr0, fun n => ?_⟩
  set a : ℝ := ‖(n.factorial : F)‖ with ha
  have ha0 : 0 < a := by simp [ha, Nat.factorial_ne_zero]
  have h1 : a ^ c = (p : ℝ) ^ (-(multiplicity p n.factorial : ℤ)) := by
    have := hcn n.factorial
    simp only [ratAbsF, AbsoluteValue.coe_mk, MulHom.coe_mk, Rat.cast_natCast,
      Rat.AbsoluteValue.padic_eq_padicNorm] at this
    rw [this, padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n),
      padicValRat.of_nat]
    push_cast; rfl
  have h2 : ((p : ℝ)⁻¹) ^ n ≤ a ^ c := by
    rw [h1, zpow_neg, ← inv_zpow, ← zpow_natCast]
    apply zpow_le_zpow_right_of_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp1.le)
    exact_mod_cast multiplicity_factorial_le (p := p) n
  have h3 : r ^ n ≤ a := by
    rw [hr, Real.rpow_pow_comm (by positivity)]
    calc (((p : ℝ)⁻¹) ^ n) ^ (1 / c) ≤ (a ^ c) ^ (1 / c) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ = a := by rw [← Real.rpow_mul ha0.le, mul_one_div_cancel hc.ne', Real.rpow_one]
  rw [norm_inv, inv_pow]
  exact inv_anti₀ (by positivity) h3

/-- Over a `p`-adic field the exponential series of any normed `F`-algebra has positive radius. -/
lemma expSeries_radius_pos_of_pAdic (E : Type*) [NormedRing E] [NormedAlgebra F E] :
    0 < (NormedSpace.expSeries F E).radius := by
  obtain ⟨R, hR, hRn⟩ := exists_norm_factorial_inv_le F
  let r : ℝ≥0 := ⟨R⁻¹, (inv_pos.mpr hR).le⟩
  have hle : (r : ℝ≥0∞) ≤ (NormedSpace.expSeries F E).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ (max 1 ‖(1 : E)‖) fun n => ?_
    have hm : ‖ContinuousMultilinearMap.mkPiAlgebraFin F n E‖ ≤ max 1 ‖(1 : E)‖ :=
      ContinuousMultilinearMap.norm_mkPiAlgebraFin_le
    simp only [r, NormedSpace.expSeries]
    calc ‖((n.factorial : F)⁻¹) • ContinuousMultilinearMap.mkPiAlgebraFin F n E‖ * R⁻¹ ^ n
        ≤ (R ^ n * max 1 ‖(1 : E)‖) * R⁻¹ ^ n := by
          gcongr
          have := norm_smul_le ((n.factorial : F)⁻¹) (ContinuousMultilinearMap.mkPiAlgebraFin F n E)
          refine le_trans this ?_
          exact mul_le_mul (hRn n) hm (norm_nonneg _) (by positivity)
      _ = max 1 ‖(1 : E)‖ := by
          rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hR.ne', one_pow, one_mul]
  exact lt_of_lt_of_le (ENNReal.coe_pos.mpr (show (0 : ℝ) < R⁻¹ from inv_pos.mpr hR)) hle

end PAdicBound

section Exp

variable (F) [PAdicField F] {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
  [TopologicalSpace A] [IsModuleTopology F A]

/-- The exponential `e^X = ∑ Xⁿ/n!` in the ambient algebra (Mathlib `NormedSpace.exp`, which only
needs a topological ring). Used in the local expansions `θ(x e^X)` (Thesis §4.1.1, §4.2). -/
def expA (X : A) : A :=
  letI := isTopologicalRing_of_moduleTopology F A
  NormedSpace.exp X

/-! The proofs embed `A` into the Banach algebra `End(F^d)` by left multiplication. -/

local notation "V" => (Fin (Module.finrank F A) → F)

/-- Left multiplication by `a`, transported to a continuous endomorphism of `F^d`. -/
def lmulPi (a : A) : V →L[F] V :=
  LinearMap.toContinuousLinearMap
    ((toPiCLE F A).toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft F a ∘ₗ
      (toPiCLE F A).symm.toLinearEquiv.toLinearMap)

lemma lmulPi_apply (a : A) (v : V) :
    lmulPi F a v = toPiCLE F A (a * (toPiCLE F A).symm v) := rfl

lemma lmulPi_mul (a b : A) : lmulPi F (a * b) = lmulPi F a * lmulPi F b :=
  ContinuousLinearMap.ext fun v => by simp [lmulPi_apply, mul_assoc]

lemma lmulPi_one : lmulPi F (1 : A) = 1 :=
  ContinuousLinearMap.ext fun v => by simp [lmulPi_apply]

lemma lmulPi_pow (a : A) (n : ℕ) : lmulPi F (a ^ n) = lmulPi F a ^ n := by
  induction n with
  | zero => simp [lmulPi_one]
  | succ n ih => rw [pow_succ, lmulPi_mul, ih, pow_succ]

/-- `a ↦ lmulPi a` as a linear map. -/
def lmulPiₗ : A →ₗ[F] (V →L[F] V) where
  toFun := lmulPi F
  map_add' a b := ContinuousLinearMap.ext fun v => by simp [lmulPi_apply, add_mul]
  map_smul' c a := ContinuousLinearMap.ext fun v => by simp [lmulPi_apply]

lemma continuous_lmulPi : Continuous (lmulPi F : A → V →L[F] V) :=
  IsModuleTopology.continuous_of_linearMap (lmulPiₗ F)

lemma lmulPi_leftInv (a : A) : (toPiCLE F A).symm (lmulPi F a (toPiCLE F A 1)) = a := by
  simp [lmulPi_apply]

/-- The continuous left inverse of `lmulPi`. -/
def lmulPiInv : (V →L[F] V) →L[F] A :=
  (toPiCLE F A).symm.toContinuousLinearMap.comp (ContinuousLinearMap.apply F V (toPiCLE F A 1))

lemma lmulPiInv_lmulPi (a : A) : lmulPiInv F (lmulPi F a) = a := lmulPi_leftInv F a

lemma expA_aux :
    letI := isTopologicalRing_of_moduleTopology F A
    ∃ U ∈ 𝓝 (0 : A), (∀ X ∈ U, -X ∈ U) ∧ ∀ X ∈ U,
      lmulPi F X ∈ Metric.eball (0 : V →L[F] V) (NormedSpace.expSeries F (V →L[F] V)).radius ∧
      HasSum (fun n ↦ ((n.factorial : F)⁻¹) • X ^ n) (expA F X) ∧
      lmulPi F (expA F X) = NormedSpace.exp (lmulPi F X) := by
  letI := isTopologicalRing_of_moduleTopology F A
  haveI := t2Space_of_moduleTopology F A
  set B := Metric.eball (0 : V →L[F] V) (NormedSpace.expSeries F (V →L[F] V)).radius
  refine ⟨lmulPi F ⁻¹' B, ?_, ?_, ?_⟩
  · refine (Metric.isOpen_eball.preimage (continuous_lmulPi F)).mem_nhds ?_
    rw [Set.mem_preimage, show lmulPi F (0 : A) = 0 from map_zero (lmulPiₗ F), Metric.mem_eball]
    convert expSeries_radius_pos_of_pAdic F (V →L[F] V)
    exact edist_self (0 : V →L[F] V)
  · intro X hX
    have : lmulPi F (-X) = -lmulPi F X := map_neg (lmulPiₗ F) X
    simpa [B, this] using hX
  · intro X hX
    have hE := NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := F) (lmulPi F X) hX
    have hterm : (fun n : ℕ ↦ ((n.factorial : F)⁻¹) • lmulPi F X ^ n) =
        fun n ↦ lmulPi F (((n.factorial : F)⁻¹) • X ^ n) := by
      funext n; rw [← lmulPi_pow]; exact ((lmulPiₗ F).map_smul _ _).symm
    rw [hterm] at hE
    have hA : HasSum (fun n ↦ ((n.factorial : F)⁻¹) • X ^ n)
        (lmulPiInv F (NormedSpace.exp (lmulPi F X))) := by
      simpa [Function.comp_def, lmulPiInv_lmulPi] using hE.map (lmulPiInv F) (lmulPiInv F).continuous
    have hexp : expA F X = lmulPiInv F (NormedSpace.exp (lmulPi F X)) := by
      rw [expA, NormedSpace.exp_eq_tsum F]
      exact hA.tsum_eq
    refine ⟨hX, hexp ▸ hA, ?_⟩
    have h2 := hA.map (lmulPiₗ F) (continuous_lmulPi F)
    rw [hexp]
    exact h2.unique hE

/-- `e^X` is continuous on an open neighbourhood of `0` (it is `exp` of `End(F^d)`, continuous on
the ball of convergence, transported along `lmulPi`). -/
lemma exists_nhds_continuousOn_expA :
    ∃ U ∈ 𝓝 (0 : A), IsOpen U ∧ ContinuousOn (expA F : A → A) U := by
  letI := isTopologicalRing_of_moduleTopology F A
  obtain ⟨U, hU, -, h⟩ := expA_aux F (A := A)
  refine ⟨interior U, interior_mem_nhds.mpr hU, isOpen_interior, ?_⟩
  have hc : ContinuousOn (fun X : A => lmulPiInv F (NormedSpace.exp (lmulPi F X)))
      (interior U) := by
    refine (lmulPiInv F).continuous.comp_continuousOn ?_
    refine (NormedSpace.continuousOn_exp (𝕂 := F)).comp (continuous_lmulPi F).continuousOn ?_
    intro X hX
    exact (h X (interior_subset hX)).1
  refine hc.congr fun X hX => ?_
  obtain ⟨-, -, he⟩ := h X (interior_subset hX)
  show expA F X = lmulPiInv F (NormedSpace.exp (lmulPi F X))
  rw [← he, lmulPiInv_lmulPi]

/-- Over a `p`-adic field the exponential series converges on a neighbourhood of `0`
(classically the ball `|X| < p^{-1/(p-1)}`; here `U = lmulPi⁻¹(ball of convergence of expSeries)`,
see `expA_aux`). -/
lemma expA_hasSum :
    letI := isTopologicalRing_of_moduleTopology F A
    ∃ U ∈ 𝓝 (0 : A), ∀ X ∈ U,
      HasSum (fun n : ℕ ↦ ((n.factorial : F)⁻¹) • X ^ n) (expA F X) := by
  obtain ⟨U, hU, -, h⟩ := expA_aux F (A := A)
  exact ⟨U, hU, fun X hX => (h X hX).2.1⟩

/-- Near `0`, `e^X` is a unit with inverse `e^{-X}`. -/
lemma expA_mul_expA_neg : ∃ U ∈ 𝓝 (0 : A), ∀ X ∈ U, expA F X * expA F (-X) = 1 := by
  obtain ⟨U, hU, hneg, h⟩ := expA_aux F (A := A)
  refine ⟨U, hU, fun X hX => ?_⟩
  obtain ⟨hb, -, he⟩ := h X hX
  obtain ⟨hb', -, he'⟩ := h (-X) (hneg X hX)
  have hL : lmulPi F (-X) = -lmulPi F X := map_neg (lmulPiₗ F) X
  rw [hL] at hb' he'
  have key : lmulPi F (expA F X * expA F (-X)) = lmulPi F 1 := by
    have hadd := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := F) (x := lmulPi F X)
      (y := -lmulPi F X) (by exact (Commute.refl (lmulPi F X)).neg_right) hb hb'
    rw [add_neg_cancel, NormedSpace.exp_zero] at hadd
    rw [lmulPi_mul, he, he', lmulPi_one, hadd]
  calc expA F X * expA F (-X) = lmulPiInv F (lmulPi F (expA F X * expA F (-X))) :=
        (lmulPiInv_lmulPi F _).symm
    _ = 1 := by rw [key, lmulPiInv_lmulPi]

/-- `a` commutes with `u b u⁻¹` iff `u⁻¹ a u` commutes with `b`. -/
theorem commute_units_conj_iff {M : Type*} [Monoid M] (u : Mˣ) (a b : M) :
    Commute a ((u : M) * b * ((u⁻¹ : Mˣ) : M)) ↔ Commute (((u⁻¹ : Mˣ) : M) * a * u) b := by
  constructor
  · intro h
    have e := congrArg (fun z => ((u⁻¹ : Mˣ) : M) * z * u) h.eq
    simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] at e
    change _ = _
    simpa only [mul_assoc] using e
  · intro h
    have e := congrArg (fun z => (u : M) * z * ((u⁻¹ : Mˣ) : M)) h.eq
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] at e
    change _ = _
    simpa only [mul_assoc] using e

/-- `expA` intertwines conjugation by a unit: `e^{u X u⁻¹} = u e^X u⁻¹` (conjugation is a continuous
linear automorphism, which commutes with the exponential series term by term). -/
theorem expA_units_conj (u : Aˣ) (X : A) :
    expA F ((u : A) * X * ((u⁻¹ : Aˣ) : A)) = (u : A) * expA F X * ((u⁻¹ : Aˣ) : A) := by
  let _ := isTopologicalRing_of_moduleTopology F A
  have := t2Space_of_moduleTopology F A
  let c : A ≃L[F] A :=
    { toLinearEquiv := LinearEquiv.ofLinearMap
        (LinearMap.mulRight F ((u⁻¹ : Aˣ) : A) ∘ₗ LinearMap.mulLeft F (u : A))
        (LinearMap.mulRight F (u : A) ∘ₗ LinearMap.mulLeft F ((u⁻¹ : Aˣ) : A))
        (by ext a; simp [mul_assoc]) (by ext a; simp [mul_assoc])
      continuous_toFun := IsModuleTopology.continuous_of_linearMap _
      continuous_invFun := IsModuleTopology.continuous_of_linearMap _ }
  have hc : ∀ a, c a = (u : A) * a * ((u⁻¹ : Aˣ) : A) := fun a => rfl
  unfold expA
  rw [NormedSpace.exp_eq_tsum F, ← hc, ← hc]
  simp only
  rw [c.map_tsum]
  congr 1; ext n
  rw [map_smul, hc, hc, Units.conj_pow]

/-- **The logarithm of a unipotent element**: if `x` is nilpotent, `N = log (1 + x)` (Tau Ceti
`IsNilpotent.log`) is nilpotent, lies in `F[x]`, and `e^{kN} = (1 + x)ᵏ` for every `k ∈ ℕ`
(`IsNilpotent.exp_log`; on nilpotents `expA` is the finite exponential,
`IsNilpotent.normedSpace_exp_eq_exp`). -/
theorem exists_expA_nsmul_eq_one_add_pow {x : A} {n : ℕ} (hx : x ^ n = 0) :
    ∃ N : A, N ∈ Algebra.adjoin F {x} ∧ N ^ n = 0 ∧
      ∀ k : ℕ, expA F ((k : F) • N) = (1 + x) ^ k := by
  letI : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ F)
  let _ := isTopologicalRing_of_moduleTopology F A
  have hsmul : ∀ (q : ℚ) (a : A), q • a = (algebraMap ℚ F q) • a := fun _ _ => rfl
  have h1 : (1 + x) - 1 = x := add_sub_cancel_left 1 x
  have hx' : ((1 + x) - 1) ^ n = 0 := by rw [h1]; exact hx
  set N := IsNilpotent.log (1 + x)
  have hN : N ^ n = 0 := IsNilpotent.pow_log_eq_zero hx'
  refine ⟨N, ?_, hN, fun k => ?_⟩
  · rw [show N = _ from IsNilpotent.log_eq_sum hx', h1]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [hsmul]
    exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton F x) _) _
  · have hkN : IsNilpotent ((k : F) • N) := ⟨n, by rw [smul_pow, hN, smul_zero]⟩
    have he : expA F ((k : F) • N) = IsNilpotent.exp ((k : F) • N) :=
      IsNilpotent.normedSpace_exp_eq_exp hkN
    rw [he, Nat.cast_smul_eq_nsmul, ← IsNilpotent.exp_log (a := 1 + x) ⟨n, hx'⟩]
    clear he hkN
    induction k with
    | zero => rw [zero_nsmul, IsNilpotent.exp_zero, pow_zero]
    | succ k ih =>
      rw [succ_nsmul, IsNilpotent.exp_add_of_commute ((Commute.refl N).smul_left k)
        (IsNilpotent.smul ⟨n, hN⟩ k) ⟨n, hN⟩, ih, pow_succ]

end Exp

/-! ## 4a. The log-norm (Thesis §2.2; BP §1.2) -/

section LogNorm

variable (F) [PAdicField F] {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
  [TopologicalSpace A] [IsModuleTopology F A]

/-- `max(1, ‖g‖, ‖g⁻¹‖)`, with `‖a‖` the operator norm of left multiplication by `a` on
`A ≅ F^n` (sup norm), i.e. the norm of `g` in the faithful algebraic representation of `G` on `A`
(BP §1.2, Thesis §2.2). Its log is a log-norm in the sense of Thesis §2.2 (Kottwitz): the matrix
entries of `g` and `g⁻¹` generate the coordinate ring of `G ⊆ GL(A)`. -/
def maxNorm (G : Subgroup Aˣ) (g : ↥G) : ℝ :=
  max 1 (max ‖lmulPi F ((g : Aˣ) : A)‖ ‖lmulPi F (((g⁻¹ : ↥G) : Aˣ) : A)‖)

/-- The log-norm `σ(g) = 1 + log max(1, ‖g‖, ‖g⁻¹‖)` on `G(F)` (BP §1.2; Thesis §2.2, used in the
Harish-Chandra Schwartz space and the estimates of Thesis Ch. 8 and 10). With the
operator norm on `End(F^n)` the norm is submultiplicative, so `σ` is exactly subadditive
(`logNorm_mul_le`), which is stronger than Thesis §2.2's `σ(xy) ≪ σ(x) + σ(y)`. -/
def logNorm (G : Subgroup Aˣ) (g : ↥G) : ℝ := 1 + Real.log (maxNorm F G g)

variable {F}

lemma one_le_maxNorm (G : Subgroup Aˣ) (g : ↥G) : 1 ≤ maxNorm F G g := le_max_left _ _

/-- `σ ≥ 1` (BP §1.2). -/
lemma one_le_logNorm (G : Subgroup Aˣ) (g : ↥G) : 1 ≤ logNorm F G g := by
  unfold logNorm; linarith [Real.log_nonneg (one_le_maxNorm (F := F) G g)]

lemma maxNorm_inv (G : Subgroup Aˣ) (g : ↥G) : maxNorm F G g⁻¹ = maxNorm F G g := by
  unfold maxNorm; rw [inv_inv, max_comm ‖lmulPi F (((g⁻¹ : ↥G) : Aˣ) : A)‖]

/-- `σ(g⁻¹) = σ(g)` (BP §1.2). -/
lemma logNorm_inv (G : Subgroup Aˣ) (g : ↥G) : logNorm F G g⁻¹ = logNorm F G g := by
  simp only [logNorm, maxNorm_inv]

lemma maxNorm_mul_le (G : Subgroup Aˣ) (g h : ↥G) :
    maxNorm F G (g * h) ≤ maxNorm F G g * maxNorm F G h := by
  have hg := one_le_maxNorm (F := F) G g
  have hh := one_le_maxNorm (F := F) G h
  have h1 : ‖lmulPi F ((g : Aˣ) : A)‖ ≤ maxNorm F G g := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : ‖lmulPi F (((g⁻¹ : ↥G) : Aˣ) : A)‖ ≤ maxNorm F G g :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h3 : ‖lmulPi F ((h : Aˣ) : A)‖ ≤ maxNorm F G h := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : ‖lmulPi F (((h⁻¹ : ↥G) : Aˣ) : A)‖ ≤ maxNorm F G h :=
    (le_max_right _ _).trans (le_max_right _ _)
  change max 1 (max ‖lmulPi F (((g * h : ↥G) : Aˣ) : A)‖
    ‖lmulPi F ((((g * h)⁻¹ : ↥G) : Aˣ) : A)‖) ≤ _
  refine max_le (by nlinarith) (max_le ?_ ?_)
  · have : (((g * h : ↥G) : Aˣ) : A) = ((g : Aˣ) : A) * ((h : Aˣ) : A) := by simp
    rw [this, lmulPi_mul]
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul h1 h3 (norm_nonneg _) (by linarith)
  · have : ((((g * h)⁻¹ : ↥G) : Aˣ) : A) =
        (((h⁻¹ : ↥G) : Aˣ) : A) * (((g⁻¹ : ↥G) : Aˣ) : A) := by simp
    rw [this, lmulPi_mul, mul_comm (maxNorm F G g)]
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul h4 h2 (norm_nonneg _) (by linarith)

/-- Subadditivity `σ(gh) ≤ σ(g) + σ(h)` (Thesis §2.2 has `σ(xy) ≪ σ(x) + σ(y)`; exact here). -/
lemma logNorm_mul_le (G : Subgroup Aˣ) (g h : ↥G) :
    logNorm F G (g * h) ≤ logNorm F G g + logNorm F G h := by
  have hg := one_le_maxNorm (F := F) G g
  have hh := one_le_maxNorm (F := F) G h
  have := Real.log_le_log (by linarith [one_le_maxNorm (F := F) G (g * h)]) (maxNorm_mul_le G g h)
  rw [Real.log_mul (by linarith) (by linarith)] at this
  unfold logNorm; linarith

/-- `σ` is continuous. -/
theorem continuous_logNorm (G : Subgroup Aˣ) [IsTopologicalGroup ↥G] :
    Continuous (logNorm F G) := by
  have hv : Continuous fun g : ↥G => ((g : Aˣ) : A) :=
    Units.continuous_val.comp continuous_subtypeVal
  exact continuous_const.add ((continuous_const.max (((continuous_lmulPi F).comp hv).norm.max
    ((continuous_lmulPi F).comp (hv.comp continuous_inv)).norm)).log fun g =>
      (zero_lt_one.trans_le (one_le_maxNorm (F := F) G g)).ne')

/-- `σ` is a log-norm in the sense of `IsLogNorm`. -/
theorem isLogNorm_logNorm (G : Subgroup Aˣ) [IsTopologicalGroup ↥G] :
    IsLogNorm (logNorm F G) where
  one_le := one_le_logNorm G
  mul_le := logNorm_mul_le G
  inv_eq := logNorm_inv G
  bddAbove_image _ hK := hK.bddAbove_image (continuous_logNorm G).continuousOn

end LogNorm

/-! ## 4b. Regularity of `x e^X` (Harish-Chandra; Thesis §4.1.1, BP §4.1)

For `x` semisimple and `X ∈ 𝔤_x` small and regular semisimple in `𝔤_x`, `x e^X` is regular
semisimple (`exists_nhds_isRegularSS_mul_expA`; the case `x = 1` is `exists_nhds_isRegularSS_expA`).
The proof is over `F` only: `e^X ∈ F[X]` (semisimplicity), the derivative of `s ↦ e^{sX}` at `0`
along `s = m^k → 0` (`𝔤_{e^X} ⊆ 𝔤_X`), and a norm estimate for `ad x` on its range
(`𝔤_{x e^X} ⊆ 𝔤_x`). -/

section ExpRegular

/-- Linear algebra: a semisimple `N` on a finite-dimensional normed space is invertible on its
range with a bounded inverse, so `N z = K z` for `z ∈ range N` and `‖K‖` small forces `z = 0`. -/
lemma exists_pos_eq_zero_of_isSemisimple {𝕜 W : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    {N : W →ₗ[𝕜] W} (hN : Module.End.IsSemisimple N) :
    ∃ ε > 0, ∀ K : W →L[𝕜] W, ‖K‖ < ε → ∀ y, N (N y) = K (N y) → N y = 0 := by
  obtain ⟨q, hq, hcompl⟩ := Module.End.isSemisimple_iff.mp hN (LinearMap.ker N)
    (by
      rw [Module.End.mem_invtSubmodule]
      intro v hv
      simp only [Submodule.mem_comap, LinearMap.mem_ker] at hv ⊢
      rw [hv, map_zero])
  have hinj : Function.Injective (N ∘ₗ q.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : (w : W) ∈ LinearMap.ker N := hw
    have := hcompl.disjoint.le_bot ⟨h1, w.2⟩
    exact Subtype.ext this
  obtain ⟨C, hC, hanti⟩ := (N ∘ₗ q.subtype).injective_iff_antilipschitz.mp hinj
  refine ⟨(C : ℝ)⁻¹, inv_pos.mpr hC, fun K hK y hy => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top (x := y))
  have hNa : N a = 0 := LinearMap.mem_ker.mp ha
  rw [map_add, hNa, zero_add] at hy ⊢
  have hz : N b ∈ q := hq hb
  have hbound := ZeroHomClass.bound_of_antilipschitz (N ∘ₗ q.subtype) hanti ⟨N b, hz⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at hbound
  rw [hy] at hbound
  have h2 : ‖K (N b)‖ ≤ ‖K‖ * ‖N b‖ := K.le_opNorm _
  by_contra hne
  have hpos : 0 < ‖N b‖ := norm_pos_iff.mpr hne
  have : ‖N b‖ ≤ (C : ℝ) * ‖K‖ * ‖N b‖ := by
    calc ‖N b‖ ≤ C * ‖K (N b)‖ := hbound
      _ ≤ C * (‖K‖ * ‖N b‖) := by gcongr
      _ = _ := by ring
  have hCK : (C : ℝ) * ‖K‖ < 1 := by
    calc (C : ℝ) * ‖K‖ < C * (C : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hC)
  nlinarith

variable (F) [PAdicField F] {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
  [TopologicalSpace A] [IsModuleTopology F A]

/-- `e^0 = 1`. -/
lemma expA_zero_eq_one : expA F (0 : A) = 1 := by
  letI := isTopologicalRing_of_moduleTopology F A
  exact NormedSpace.exp_zero

variable {F}

/-- `e^X` commutes with everything that commutes with `X`. -/
lemma commute_expA_of_commute {X Y : A} (h : Commute Y X) : Commute Y (expA F X) := by
  letI := isTopologicalRing_of_moduleTopology F A
  haveI := t2Space_of_moduleTopology F A
  exact h.exp_right

/-- **`exp` commutes with a linear map preserving the powers of `X`** and admitting a linear left
inverse on them: `f(e^X) = e^{f X}`, also where the exponential series of `X` diverges (both sides
are `0`: the series of `f X` diverges too, since `r` maps it back to that of `X`). -/
theorem map_expA_of_leftInverse {A' : Type*} [Ring A'] [Algebra F A'] [Module.Finite F A']
    [TopologicalSpace A'] [IsModuleTopology F A'] (f : A →ₗ[F] A') (r : A' →ₗ[F] A) {X : A}
    (hpow : ∀ n : ℕ, f (X ^ n) = f X ^ n) (hr : ∀ n : ℕ, r (f (X ^ n)) = X ^ n) :
    f (expA F X) = expA F (f X) := by
  have := isTopologicalRing_of_moduleTopology F A
  have := isTopologicalRing_of_moduleTopology F A'
  have := t2Space_of_moduleTopology F A
  have := t2Space_of_moduleTopology F A'
  have hfc : Continuous f := IsModuleTopology.continuous_of_linearMap f
  have hrc : Continuous r := IsModuleTopology.continuous_of_linearMap r
  rw [expA, expA, NormedSpace.exp_eq_tsum F, NormedSpace.exp_eq_tsum F]
  beta_reduce
  have hterm : ∀ n : ℕ, f (((n.factorial : F)⁻¹) • X ^ n) = ((n.factorial : F)⁻¹) • f X ^ n :=
    fun n => by rw [map_smul, hpow]
  by_cases hs : Summable fun n : ℕ => ((n.factorial : F)⁻¹) • X ^ n
  · have h := hs.hasSum.map f hfc
    simp only [Function.comp_def, hterm] at h
    exact h.tsum_eq.symm
  · have hs' : ¬ Summable fun n : ℕ => ((n.factorial : F)⁻¹) • f X ^ n := fun h' => by
      refine hs ?_
      have h2 := h'.map r hrc
      convert h2 using 2 with n
      simp only [Function.comp_apply, map_smul, ← hpow, hr]
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs', map_zero]

/-- A subalgebra of `A` is stable under `expA` (it is closed; `NormedSpace.exp_mem`). -/
theorem expA_mem_subalgebra (S : Subalgebra F A) {X : A} (hX : X ∈ S) : expA F X ∈ S := by
  have := isTopologicalRing_of_moduleTopology F A
  have := t2Space_of_moduleTopology F A
  letI : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ F)
  haveI : IsScalarTower ℚ F A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact NormedSpace.exp_mem (R := F) (s := S)
    ((Subalgebra.toSubmodule S).isClosed_of_finiteDimensional) hX

variable (F)

/-- Over a `p`-adic field some positive integer `m` has `0 < ‖m‖ < 1` (the residue characteristic). -/
lemma exists_natCast_norm_lt_one : ∃ m : ℕ, 0 < ‖(m : F)‖ ∧ ‖(m : F)‖ < 1 := by
  by_contra H
  push Not at H
  have hle : ∀ n : ℕ, ‖(n : F)‖ ≤ 1 := fun n =>
    isUltrametricDist_iff_forall_norm_natCast_le_one.mp inferInstance n
  have hone : ∀ n : ℕ, n ≠ 0 → ‖(n : F)‖ = 1 := fun n hn =>
    le_antisymm (hle n) (H n (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn)))
  obtain ⟨q, hq0, hq1⟩ := ratAbsF_isNontrivial F
  apply hq1
  simp only [ratAbsF, AbsoluteValue.coe_mk, MulHom.coe_mk]
  have hnum : ‖((q.num : ℤ) : F)‖ = 1 := by
    have hn : q.num.natAbs ≠ 0 := by simpa using hq0
    rw [← norm_natAbs]
    exact hone _ hn
  rw [← Rat.num_div_den q]
  push_cast
  rw [norm_div, hnum, hone _ q.den_nz]
  norm_num

local notation "VA" => (Fin (Module.finrank F A) → F)

set_option backward.isDefEq.respectTransparency false in
/-- **Subalgebras are detected by `exp` near `0`**: there is a neighbourhood `U` of `0` such that
for `X ∈ U` and every subalgebra `P` of `A`, `e^X ∈ P` implies `X ∈ P`.  Proof: `e^{nX} = (e^X)^n`
lies in `P`, and for `|m| < 1` the difference quotients `(e^{m^k X} − 1)/m^k ∈ P` tend to `X`;
`P` is closed (finite-dimensional).  Computed in `End(F^d)` via `lmulPi`. -/
lemma exists_nhds_mem_of_expA_mem :
    ∃ U ∈ 𝓝 (0 : A), ∀ X ∈ U, ∀ P : Subalgebra F A, expA F X ∈ P → X ∈ P := by
  letI := isTopologicalRing_of_moduleTopology F A
  haveI := t2Space_of_moduleTopology F A
  obtain ⟨U, hU, -, h⟩ := expA_aux F (A := A)
  refine ⟨U, hU, fun X hX P hP => ?_⟩
  obtain ⟨hb, -, he⟩ := h X hX
  set L := lmulPi F X
  set r := (NormedSpace.expSeries F (VA →L[F] VA)).radius
  have hball : ∀ c : F, ‖c‖ ≤ 1 → c • L ∈ Metric.eball (0 : VA →L[F] VA) r := by
    intro c hc
    rw [Metric.mem_eball, edist_zero_right] at hb ⊢
    refine lt_of_le_of_lt ?_ hb
    rw [eNorm_smul]
    calc ‖c‖ₑ * ‖L‖ₑ ≤ 1 * ‖L‖ₑ := by
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.mpr hc
      _ = ‖L‖ₑ := one_mul _
  have hle : ∀ n : ℕ, ‖(n : F)‖ ≤ 1 := fun n =>
    isUltrametricDist_iff_forall_norm_natCast_le_one.mp inferInstance n
  have hballn : ∀ n : ℕ, n • L ∈ Metric.eball (0 : VA →L[F] VA) r := fun n => by
    rw [← Nat.cast_smul_eq_nsmul F]; exact hball _ (hle n)
  have hpow : ∀ n : ℕ, NormedSpace.exp (n • L) = NormedSpace.exp L ^ n := by
    intro n
    induction n with
    | zero => rw [zero_nsmul, NormedSpace.exp_zero, pow_zero]
    | succ n ih =>
      rw [succ_nsmul, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := F)
          (by rw [nsmul_eq_mul]; exact (Nat.cast_commute n L).mul_left (Commute.refl L))
          (hballn n) hb, ih, pow_succ]
  -- the derivative of `s ↦ e^{sL}` at `0` is `L`
  have hd : HasDerivAt (fun u : F => NormedSpace.exp (u • L)) L 0 := by
    have h1 : HasDerivAt (fun u : F => u • L) L 0 := by
      simpa using (hasDerivAt_id (0 : F)).smul_const L
    have h2 := hasFDerivAt_exp_zero_of_radius_pos (expSeries_radius_pos_of_pAdic F (VA →L[F] VA))
    have h3 := h2.comp_hasDerivAt_of_eq (0 : F) h1 (zero_smul F L).symm
    rw [one_apply_eq_self] at h3
    exact h3
  have hf0 : NormedSpace.exp ((0 : F) • L) = 1 := by
    rw [show (0 : F) • L = 0 from zero_smul F L]; exact NormedSpace.exp_zero
  have hderiv := hd.tendsto_slope_zero
  simp only [zero_add, hf0] at hderiv
  obtain ⟨m, hm0, hm1⟩ := exists_natCast_norm_lt_one F
  set s : ℕ → F := fun k => ((m ^ k : ℕ) : F)
  have hs : Tendsto s atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [s, Nat.cast_pow, norm_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hm1
    · simp only [s, Nat.cast_pow, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact pow_ne_zero _ (norm_pos_iff.mp hm0)
  have hlim := hderiv.comp hs
  have hclosedP : IsClosed (P : Set A) := (Subalgebra.toSubmodule P).isClosed_of_finiteDimensional
  have hclosed : IsClosed {Z : VA →L[F] VA | lmulPiInv F Z ∈ P} :=
    hclosedP.preimage (lmulPiInv F).continuous
  have hexpn : ∀ n : ℕ, lmulPiInv F (NormedSpace.exp L ^ n) = expA F X ^ n := by
    intro n
    rw [← he, ← lmulPi_pow, lmulPiInv_lmulPi]
  have hL : lmulPiInv F L ∈ P := by
    refine hclosed.mem_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply, Set.mem_ofPred_eq, s]
    have hk : ((m ^ k : ℕ) : F) • L = (m ^ k) • L := by
      rw [← Nat.cast_smul_eq_nsmul F]
    rw [hk, hpow, map_smul, map_sub, hexpn, show lmulPiInv F (1 : VA →L[F] VA) = (1 : A) by
      rw [← lmulPi_one F (A := A), lmulPiInv_lmulPi]]
    exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ hP _)
      (Subalgebra.one_mem _)) _
  rwa [lmulPiInv_lmulPi] at hL

set_option backward.isDefEq.respectTransparency false in
/-- **The centralizer of `e^X` is that of `X`** for `X` near `0` (one inclusion; the other is
`commute_expA_of_commute`): the case `P = Z(Y)` of `exists_nhds_mem_of_expA_mem`. -/
lemma exists_nhds_commute_of_commute_expA :
    ∃ U ∈ 𝓝 (0 : A), ∀ X ∈ U, ∀ Y : A, Commute Y (expA F X) → Commute Y X := by
  obtain ⟨U, hU, h⟩ := exists_nhds_mem_of_expA_mem F (A := A)
  refine ⟨U, hU, fun X hX Y hY => ?_⟩
  have hmem := h X hX (Subalgebra.centralizer F {Y}) (by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact hY.eq)
  rw [Subalgebra.mem_centralizer_iff] at hmem
  exact hmem Y rfl

/-- Near `0`, `e^X` lies in the subalgebra `F[X]` (a closed subspace; the exponential series
converges there, `expA_hasSum`). -/
lemma exists_nhds_expA_mem_adjoin :
    ∃ U ∈ 𝓝 (0 : A), ∀ X ∈ U, expA F X ∈ Algebra.adjoin F {X} := by
  letI := isTopologicalRing_of_moduleTopology F A
  haveI := t2Space_of_moduleTopology F A
  obtain ⟨U, hU, h⟩ := expA_hasSum F (A := A)
  refine ⟨U, hU, fun X hX => ?_⟩
  have hclosed : IsClosed ((Algebra.adjoin F {X} : Subalgebra F A) : Set A) :=
    (Subalgebra.toSubmodule (Algebra.adjoin F {X})).isClosed_of_finiteDimensional
  exact hclosed.mem_of_tendsto (h X hX) (Eventually.of_forall fun s =>
    Subalgebra.sum_mem _ fun n _ => Subalgebra.smul_mem _
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton F X) n) _)

/-- Near `0`, the exponential of a semisimple element is semisimple (`e^X` is a polynomial in
`X`). -/
lemma exists_nhds_isSS_expA : ∃ U ∈ 𝓝 (0 : A), ∀ X ∈ U, IsSS F X → IsSS F (expA F X) := by
  obtain ⟨U, hU, h⟩ := exists_nhds_expA_mem_adjoin F (A := A)
  exact ⟨U, hU, fun X hX hss => isSS_of_mem_adjoin hss (h X hX)⟩

variable {F}

/-- An abelian Lie subalgebra has abelian Lie subalgebras. -/
lemma isLieAbelian_of_le {K K' : LieSubalgebra F A} (h : K ≤ K') (hK' : IsLieAbelian ↥K') :
    IsLieAbelian ↥K := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  have := congrArg Subtype.val (hK'.trivial (⟨a, h a.2⟩ : ↥K') ⟨b, h b.2⟩)
  simpa using this

lemma lieCentralizer_le_of_commute {𝔤 : LieSubalgebra F A} {a b : A}
    (h : ∀ Y ∈ 𝔤, Commute Y a → Commute Y b) : lieCentralizer 𝔤 a ≤ lieCentralizer 𝔤 b := by
  intro Y hY
  rw [mem_lieCentralizer] at hY ⊢
  exact ⟨hY.1, (h Y hY.1 hY.2.symm).eq.symm⟩

variable (F)

/-- **Regularity of `e^X`** (Harish-Chandra; the case `x = 1` of
`exists_nhds_isRegularSS_mul_expA`): for `X` near `0` and regular semisimple in `𝔤`, `e^X` is
regular semisimple: it is semisimple, and `𝔤_{e^X} ⊆ 𝔤_X` is abelian. -/
theorem exists_nhds_isRegularSS_expA (𝔤 : LieSubalgebra F A) :
    ∃ U ∈ 𝓝 (0 : A), ∀ X ∈ U, IsRegularSS 𝔤 X → IsRegularSS 𝔤 (expA F X) := by
  obtain ⟨U₁, hU₁, h₁⟩ := exists_nhds_isSS_expA F (A := A)
  obtain ⟨U₂, hU₂, h₂⟩ := exists_nhds_commute_of_commute_expA F (A := A)
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, fun X hX hreg => ⟨h₁ X hX.1 hreg.1, ?_⟩⟩
  exact isLieAbelian_of_le (lieCentralizer_le_of_commute fun Y _ hY => h₂ X hX.2 Y hY) hreg.2

/-- `e^X` is continuous at `0`. -/
lemma continuousAt_expA_at_zero : ContinuousAt (expA F : A → A) 0 := by
  obtain ⟨U, hU, hUo, hc⟩ := exists_nhds_continuousOn_expA F (A := A)
  exact hc.continuousAt (hUo.mem_nhds (mem_of_mem_nhds hU))

/-- **Points `x e^X`, `X → 0`, eventually lie in a given neighbourhood of `x`** in a subgroup
`G ≤ Aˣ` (the topology of `G` is induced by `g ↦ (g, g⁻¹)` into `A × Aᵐᵒᵖ`, and `e^{-X} x⁻¹` is
the inverse of `x e^X` for `X` near `0`). -/
theorem eventually_mul_expA_mem {G : Subgroup Aˣ} {x : ↥G} {U : Set ↥G} (hU : U ∈ 𝓝 x) :
    ∀ᶠ X in 𝓝 (0 : A), ∀ y : ↥G,
      ((y : Aˣ) : A) = ((x : Aˣ) : A) * expA F X → y ∈ U := by
  letI := isTopologicalRing_of_moduleTopology F A
  have hind : Topology.IsInducing fun g : ↥G => Units.embedProduct A (g : Aˣ) :=
    Units.isInducing_embedProduct.comp Topology.IsInducing.subtypeVal
  rw [hind.nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  set a : A := ((x : Aˣ) : A)
  set ai : A := (((x : Aˣ)⁻¹ : Aˣ) : A)
  have hc : ContinuousAt (fun X : A =>
      ((a * expA F X, MulOpposite.op (expA F (-X) * ai)) : A × Aᵐᵒᵖ)) 0 := by
    refine ContinuousAt.prodMk (continuousAt_const.mul (continuousAt_expA_at_zero F)) ?_
    refine MulOpposite.continuous_op.continuousAt.comp (ContinuousAt.mul ?_ continuousAt_const)
    exact ContinuousAt.comp_of_eq (g := expA F) (f := fun X : A => -X)
      (continuousAt_expA_at_zero F) continuous_neg.continuousAt neg_zero
  have h0 : ((a * expA F 0, MulOpposite.op (expA F (-0) * ai)) : A × Aᵐᵒᵖ) =
      Units.embedProduct A (x : Aˣ) := by
    simp [expA_zero_eq_one, a, ai, Units.embedProduct]
  have hc' : Tendsto (fun X : A =>
      ((a * expA F X, MulOpposite.op (expA F (-X) * ai)) : A × Aᵐᵒᵖ)) (𝓝 0)
      (𝓝 (Units.embedProduct A (x : Aˣ))) := by
    rw [← h0]; exact hc
  obtain ⟨U₁, hU₁, hinv⟩ := expA_mul_expA_neg F (A := A)
  filter_upwards [hc' hW, hU₁] with X hX hX₁ y hy
  refine hWU ?_
  have hyi : (((y : Aˣ)⁻¹ : Aˣ) : A) = expA F (-X) * ai := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hy, mul_assoc, ← mul_assoc (expA F X), hinv X hX₁, one_mul]
    exact Units.mul_inv _
  change Units.embedProduct A (y : Aˣ) ∈ W
  have : Units.embedProduct A (y : Aˣ) =
      ((a * expA F X, MulOpposite.op (expA F (-X) * ai)) : A × Aᵐᵒᵖ) := by
    simp [Units.embedProduct, hy, hyi, a]
  rw [this]
  exact hX

/-- Right multiplication by `a`, transported to a continuous endomorphism of `F^d`. -/
def rmulPi (a : A) : VA →L[F] VA :=
  LinearMap.toContinuousLinearMap
    ((toPiCLE F A).toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulRight F a ∘ₗ
      (toPiCLE F A).symm.toLinearEquiv.toLinearMap)

lemma rmulPi_apply (a : A) (v : VA) :
    rmulPi F a v = toPiCLE F A ((toPiCLE F A).symm v * a) := rfl

/-- `a ↦ rmulPi a` as a linear map. -/
def rmulPiₗ : A →ₗ[F] (VA →L[F] VA) where
  toFun := rmulPi F
  map_add' a b := ContinuousLinearMap.ext fun v => by simp [rmulPi_apply, mul_add]
  map_smul' c a := ContinuousLinearMap.ext fun v => by simp [rmulPi_apply]

lemma continuous_rmulPi : Continuous (rmulPi F : A → VA →L[F] VA) :=
  IsModuleTopology.continuous_of_linearMap (rmulPiₗ F)

variable {F}

/-- `ad x = L_x - R_x` is semisimple for semisimple `x`. -/
lemma isSemisimple_ad {x : A} (hx : IsSS F x) :
    Module.End.IsSemisimple (LinearMap.mulLeft F x - LinearMap.mulRight F x) :=
  Module.End.IsSemisimple.sub_of_commute (LinearMap.commute_mulLeft_right x x) hx
    (isSemisimple_mulRight_of_mulLeft hx)

/-- Semisimplicity is invariant under conjugation by a linear equivalence. -/
lemma isSemisimple_conj {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂]
    [Module F M₂] [FiniteDimensional F M₁] (e : M₁ ≃ₗ[F] M₂) {f : Module.End F M₁} (hf : f.IsSemisimple) :
    (e.conjAlgEquiv F f).IsSemisimple := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hf.minpoly_squarefree ?_
  rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]

variable (F) in
/-- **Commuting with `x e^X` forces commuting with `x`**, for `x` semisimple and `X ∈ 𝔤_x` near `0`
(the heart of Harish-Chandra's regularity statement near a semisimple element).

Proof.  Put `N = ad x = L_x - R_x` (semisimple), `u = e^X`, `v = e^{-X} = u⁻¹`.  If `Y` commutes with
`xu`, then `Z = N Y` satisfies `N Z = K Z` with `K W = v W u x - W x`, an operator that tends to
`0` as `X → 0` (`K = 0` at `X = 0`).  Since `N` is invertible on its range with bounded inverse
(`exists_pos_eq_zero_of_isSemisimple`), `Z = 0` once `‖K‖` is small.  No eigenvalues over `F̄`
are needed. -/
lemma exists_nhds_commute_of_commute_mul_expA {x : A} (hx : IsSS F x) :
    ∃ U ∈ 𝓝 (0 : A), ∀ X ∈ U, Commute x X → ∀ Y : A, Commute Y (x * expA F X) →
      Commute Y x := by
  letI := isTopologicalRing_of_moduleTopology F A
  set e := (toPiCLE F A).toLinearEquiv
  set NA : Module.End F A := LinearMap.mulLeft F x - LinearMap.mulRight F x
  set NV := e.conjAlgEquiv F NA
  have hNV : NV.IsSemisimple := isSemisimple_conj e (isSemisimple_ad hx)
  obtain ⟨ε, hε, hkey⟩ := exists_pos_eq_zero_of_isSemisimple hNV
  set K : A → (VA →L[F] VA) := fun X =>
    lmulPi F (expA F (-X)) * rmulPi F (expA F X * x) - rmulPi F x
  have hK0 : K 0 = 0 := by
    simp only [K, neg_zero, expA_zero_eq_one F, one_mul, lmulPi_one F, sub_self]
  have hKc : ContinuousAt K 0 := by
    have h1 : ContinuousAt (fun X : A => expA F (-X)) 0 :=
      ContinuousAt.comp (g := expA F) (by simpa using continuousAt_expA_at_zero F)
        continuous_neg.continuousAt
    have h2 : ContinuousAt (fun X : A => expA F X * x) 0 :=
      (continuousAt_expA_at_zero F).mul continuousAt_const
    exact (((continuous_lmulPi F).continuousAt.comp h1).mul
      ((continuous_rmulPi F).continuousAt.comp h2)).sub continuousAt_const
  obtain ⟨U₁, hU₁, h₁⟩ := expA_mul_expA_neg F (A := A)
  have hU₁' : {X : A | -X ∈ U₁} ∈ 𝓝 (0 : A) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hU₁)
  have hU₂ : K ⁻¹' Metric.ball 0 ε ∈ 𝓝 (0 : A) :=
    hKc.preimage_mem_nhds (by rw [hK0]; exact Metric.ball_mem_nhds 0 hε)
  refine ⟨_, inter_mem hU₁' hU₂, fun X hX hxX Y hY => ?_⟩
  set u := expA F X
  set v := expA F (-X)
  have hvu : v * u = 1 := by
    have := h₁ (-X) hX.1
    rwa [neg_neg] at this
  have hxu : Commute x u := commute_expA_of_commute hxX
  have hxv : Commute x v := commute_expA_of_commute hxX.neg_right
  have e1 : v * (x * Y) * (u * x) = x * (x * Y) := by
    calc v * (x * Y) * (u * x) = v * (x * (Y * (x * u))) := by
          rw [← hxu.eq]; simp only [mul_assoc]
      _ = v * (x * (x * (u * Y))) := by rw [hY.eq, mul_assoc]
      _ = x * (x * ((v * u) * Y)) := by
          rw [hxv.symm.left_comm, hxv.symm.left_comm, mul_assoc]
      _ = x * (x * Y) := by rw [hvu, one_mul]
  have e2 : v * (Y * x) * (u * x) = x * (Y * x) := by
    calc v * (Y * x) * (u * x) = v * ((Y * (x * u)) * x) := by simp only [mul_assoc]
      _ = v * ((x * u * Y) * x) := by rw [hY.eq]
      _ = x * ((v * u) * (Y * x)) := by
          simp only [mul_assoc]; rw [hxv.symm.left_comm]
      _ = x * (Y * x) := by rw [hvu, one_mul]
  have hid : x * (x * Y - Y * x) = v * (x * Y - Y * x) * (u * x) := by
    rw [mul_sub v, sub_mul, e1, e2, mul_sub]
  have hNVy : ∀ W : A, NV (toPiCLE F A W) = toPiCLE F A (x * W - W * x) := fun W => by
    simp [NV, NA, LinearEquiv.conjAlgEquiv_apply, e]
  have hKy : ∀ W : A, K X (toPiCLE F A W) = toPiCLE F A (v * W * (u * x) - W * x) := fun W => by
    simp [K, lmulPi_apply, rmulPi_apply, mul_assoc, u, v]
  have hKX : ‖K X‖ < ε := by simpa using hX.2
  have h0 := hkey (K X) hKX (toPiCLE F A Y) (by rw [hNVy, hNVy, hKy, ← hid])
  rw [hNVy, map_eq_zero_iff _ (toPiCLE F A).injective, sub_eq_zero] at h0
  exact h0.symm

variable (F) in
/-- **Harish-Chandra's regularity near a semisimple element** (Thesis §4.1.1, BP §4.1: the setting
of the local expansion `θ(x e^X)`): if `x` is a semisimple unit, then for `X ∈ 𝔤_x` close to `0`
and regular semisimple in `𝔤_x`, the element `x e^X` is regular semisimple in `𝔤`.  Indeed `x e^X`
is a product of commuting semisimple elements, and `𝔤_{x e^X} ⊆ (𝔤_x)_X`
(`exists_nhds_commute_of_commute_mul_expA`, `exists_nhds_commute_of_commute_expA`), which is
abelian. -/
theorem exists_nhds_isRegularSS_mul_expA (𝔤 : LieSubalgebra F A) {x : A} (hx : IsSS F x)
    (hxu : IsUnit x) :
    ∃ U ∈ 𝓝 (0 : A), ∀ X ∈ U, X ∈ lieCentralizer 𝔤 x →
      IsRegularSS (lieCentralizer 𝔤 x) X → IsRegularSS 𝔤 (x * expA F X) := by
  obtain ⟨U₁, hU₁, h₁⟩ := exists_nhds_isSS_expA F (A := A)
  obtain ⟨U₂, hU₂, h₂⟩ := exists_nhds_commute_of_commute_expA F (A := A)
  obtain ⟨U₃, hU₃, h₃⟩ := exists_nhds_commute_of_commute_mul_expA F hx
  refine ⟨U₁ ∩ U₂ ∩ U₃, inter_mem (inter_mem hU₁ hU₂) hU₃, fun X hX hXc hreg => ⟨?_, ?_⟩⟩
  · have hxX : Commute x X := (mem_lieCentralizer.mp hXc).2
    have hxe : Commute x (expA F X) := commute_expA_of_commute hxX
    exact isSS_mul_of_commute hxe hx (h₁ X hX.1.1 hreg.1)
  · refine isLieAbelian_of_le ?_ hreg.2
    intro Y hY
    rw [mem_lieCentralizer] at hY
    have hxX : Commute x X := (mem_lieCentralizer.mp hXc).2
    have hYg : Commute Y (x * expA F X) := hY.2.symm
    have hYx : Commute Y x := h₃ X hX.2 hxX Y hYg
    have hYe : Commute Y (expA F X) := by
      have h : x * (expA F X * Y) = x * (Y * expA F X) := by
        rw [← mul_assoc, ← hYg.eq, ← mul_assoc, hYx.eq, mul_assoc]
      exact (hxu.mul_left_cancel h).symm
    have hYX : Commute Y X := h₂ X hX.1.2 Y hYe
    rw [mem_lieCentralizer, mem_lieCentralizer]
    exact ⟨⟨hY.1, hYx.eq.symm⟩, hYX.eq.symm⟩

variable (F) in
/-- **Commuting with `x + Y` forces commuting with `x`**, for `x` semisimple and `Y` near `0`
commuting with `x` (the Lie-algebra form of `exists_nhds_commute_of_commute_mul_expA`).

Proof.  Put `N = ad x = L_x - R_x` (semisimple).  If `W` commutes with `x + Y`, then `Z = N W`
satisfies `N Z = K Z` with `K Z = Z Y - Y Z`, an operator that tends to `0` as `Y → 0`.  Since `N`
is invertible on its range with bounded inverse (`exists_pos_eq_zero_of_isSemisimple`), `Z = 0`
once `‖K‖` is small. -/
lemma exists_nhds_commute_of_commute_add {x : A} (hx : IsSS F x) :
    ∃ U ∈ 𝓝 (0 : A), ∀ Y ∈ U, Commute x Y → ∀ W : A, Commute W (x + Y) → Commute W x := by
  letI := isTopologicalRing_of_moduleTopology F A
  set e := (toPiCLE F A).toLinearEquiv
  set NA : Module.End F A := LinearMap.mulLeft F x - LinearMap.mulRight F x
  set NV := e.conjAlgEquiv F NA
  have hNV : NV.IsSemisimple := isSemisimple_conj e (isSemisimple_ad hx)
  obtain ⟨ε, hε, hkey⟩ := exists_pos_eq_zero_of_isSemisimple hNV
  set K : A → (VA →L[F] VA) := fun Y => rmulPi F Y - lmulPi F Y
  have hK0 : K 0 = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [K, lmulPi_apply, rmulPi_apply]
  have hKc : ContinuousAt K 0 :=
    ((continuous_rmulPi F (A := A)).sub (continuous_lmulPi F (A := A))).continuousAt
  have hU : K ⁻¹' Metric.ball 0 ε ∈ 𝓝 (0 : A) :=
    hKc.preimage_mem_nhds (by rw [hK0]; exact Metric.ball_mem_nhds 0 hε)
  refine ⟨_, hU, fun Y hY hxY W hW => ?_⟩
  -- `x W - W x = W Y - Y W`
  have hZ : x * W - W * x = W * Y - Y * W := by
    have := hW.eq
    rw [mul_add, add_mul] at this
    rw [sub_eq_sub_iff_add_eq_add, add_comm (W * Y)]
    exact this.symm
  have hid : x * (x * W - W * x) - (x * W - W * x) * x =
      (x * W - W * x) * Y - Y * (x * W - W * x) := by
    have e1 : x * (W * Y - Y * W) - (W * Y - Y * W) * x =
        (x * W - W * x) * Y - Y * (x * W - W * x) := by
      have h1 : x * (Y * W) = Y * (x * W) := by rw [← mul_assoc, hxY.eq, mul_assoc]
      have h2 : W * Y * x = W * x * Y := by rw [mul_assoc, ← hxY.eq, ← mul_assoc]
      rw [mul_sub, sub_mul, sub_mul, mul_sub, h1, h2]
      simp only [mul_assoc]
      abel
    rw [← e1, ← hZ]
  have hNVy : ∀ W' : A, NV (toPiCLE F A W') = toPiCLE F A (x * W' - W' * x) := fun W' => by
    simp [NV, NA, LinearEquiv.conjAlgEquiv_apply, e]
  have hKy : ∀ W' : A, K Y (toPiCLE F A W') = toPiCLE F A (W' * Y - Y * W') := fun W' => by
    simp [K, lmulPi_apply, rmulPi_apply]
  have hKY : ‖K Y‖ < ε := by simpa using hY
  have h0 := hkey (K Y) hKY (toPiCLE F A W) (by rw [hNVy, hNVy, hKy, ← hid])
  rw [hNVy, map_eq_zero_iff _ (toPiCLE F A).injective, sub_eq_zero] at h0
  exact h0.symm

variable (F) in
/-- **Regularity near a semisimple element of the Lie algebra** (Thesis §4.1.1, BP §4.1, the
setting of the local expansion `θ(X + Y)`): if `x` is semisimple, then for `Y ∈ 𝔤_x` close to `0`
and regular semisimple in `𝔤_x`, the element `x + Y` is regular semisimple in `𝔤`.  Indeed `x + Y`
is a sum of commuting semisimple elements, and `𝔤_{x + Y} ⊆ (𝔤_x)_Y`
(`exists_nhds_commute_of_commute_add`), which is abelian. -/
theorem exists_nhds_isRegularSS_add [PerfectField F] (𝔤 : LieSubalgebra F A) {x : A}
    (hx : IsSS F x) :
    ∃ U ∈ 𝓝 (0 : A), ∀ Y ∈ U, Y ∈ lieCentralizer 𝔤 x →
      IsRegularSS (lieCentralizer 𝔤 x) Y → IsRegularSS 𝔤 (x + Y) := by
  obtain ⟨U, hU, h⟩ := exists_nhds_commute_of_commute_add F hx
  refine ⟨U, hU, fun Y hY hYc hreg => ⟨?_, ?_⟩⟩
  · exact isSS_add_of_commute (mem_lieCentralizer.mp hYc).2 hx hreg.1
  · refine isLieAbelian_of_le ?_ hreg.2
    intro W hW
    rw [mem_lieCentralizer] at hW
    have hxY : Commute x Y := (mem_lieCentralizer.mp hYc).2
    have hWx : Commute W x := h Y hY hxY W hW.2.symm
    have hWY : Y * W = W * Y := by
      have := hW.2
      rw [add_mul, mul_add, hWx.eq] at this
      exact add_left_cancel this
    rw [mem_lieCentralizer, mem_lieCentralizer]
    exact ⟨⟨hW.1, hWx.eq.symm⟩, hWY⟩

end ExpRegular

/-! ## 5. Nilpotent orbits (Thesis §2.4, §4.2, §4.4) -/

section Nilpotent

variable {A : Type*} [Ring A] [Algebra F A]

/-- `G`-conjugacy on the nilpotent elements of `𝔤`. -/
def nilSetoid (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) :
    Setoid {X : A // X ∈ 𝔤 ∧ IsNilpotent X} where
  r X Y := ∃ g ∈ G, (g : A) * X.1 * (↑g⁻¹ : A) = Y.1
  iseqv := by
    refine ⟨fun X ↦ ⟨1, G.one_mem, by simp⟩, ?_, ?_⟩
    · rintro X Y ⟨g, hg, h⟩
      refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
      rw [← h]; simp [mul_assoc]
    · rintro X Y Z ⟨g, hg, h⟩ ⟨g', hg', h'⟩
      refine ⟨g' * g, G.mul_mem hg' hg, ?_⟩
      rw [← h', ← h]; simp [mul_assoc]

/-- `Nil(𝔤)`: the set of `G`-orbits of nilpotent elements of `𝔤` (Thesis §2.4). -/
def NilOrbit (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) : Type _ :=
  Quotient (nilSetoid G 𝔤)

/-- The elements of `𝔤` lying in the orbit `O`. -/
def nilOrbitSet {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} (O : NilOrbit G 𝔤) : Set ↥𝔤 :=
  {X | ∃ h : IsNilpotent (X : A), Quotient.mk (nilSetoid G 𝔤) ⟨X, X.2, h⟩ = O}

/-- The (absolute) rank of `𝔤`: the minimal dimension of a centralizer `𝔤_X`, `X ∈ 𝔤`
(attained on the dense set of regular elements; `F` is infinite). -/
def lieRank (𝔤 : LieSubalgebra F A) : ℕ :=
  ⨅ X : ↥𝔤, Module.finrank F ↥(lieCentralizer 𝔤 (X : A))

/-- `X` is a regular nilpotent element of `𝔤`: nilpotent with `dim 𝔤_X = rank 𝔤`. -/
def IsRegularNil (𝔤 : LieSubalgebra F A) (X : A) : Prop :=
  X ∈ 𝔤 ∧ IsNilpotent X ∧ Module.finrank F ↥(lieCentralizer 𝔤 X) = lieRank 𝔤

/-- `Nil_reg(𝔤)`: the regular nilpotent orbits (Thesis §4.2, §4.4). Empty iff `G` is not
quasi-split. -/
def NilReg (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) : Set (NilOrbit G 𝔤) :=
  {O | IsRegularNil 𝔤 (Quotient.out O).1}

/-- `dim 𝔤_{gXg⁻¹} = dim 𝔤_X` when conjugation by `g` and `g⁻¹` preserves `𝔤`. -/
theorem finrank_lieCentralizer_conj (𝔤 : LieSubalgebra F A)
    (g : Aˣ) (hg : ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤)
    (hg' : ∀ Y ∈ 𝔤, (↑g⁻¹ : A) * Y * (g : A) ∈ 𝔤) (X : A) :
    Module.finrank F ↥(lieCentralizer 𝔤 ((g : A) * X * (↑g⁻¹ : A))) =
      Module.finrank F ↥(lieCentralizer 𝔤 X) := by
  set φ := conjAd F g
  have hmap : (lieCentralizer 𝔤 X).toSubmodule.map φ.toLinearEquiv.toLinearMap =
      (lieCentralizer 𝔤 ((g : A) * X * (↑g⁻¹ : A))).toSubmodule := by
    ext Z
    rw [Submodule.mem_map_equiv, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_toSubmodule,
      mem_lieCentralizer, mem_lieCentralizer]
    have hs : φ.toLinearEquiv.symm Z = (↑g⁻¹ : A) * Z * (g : A) := rfl
    rw [hs]
    constructor
    · rintro ⟨hZ, hc⟩
      refine ⟨by simpa [mul_assoc] using hg _ hZ, ?_⟩
      have := congrArg (fun T => (g : A) * T * (↑g⁻¹ : A)) hc
      simpa [mul_assoc] using this
    · rintro ⟨hZ, hc⟩
      refine ⟨hg' _ hZ, ?_⟩
      have := congrArg (fun T => (↑g⁻¹ : A) * T * (g : A)) hc
      simpa [mul_assoc] using this
  show Module.finrank F ↥(lieCentralizer 𝔤 ((g : A) * X * (↑g⁻¹ : A))).toSubmodule =
    Module.finrank F ↥(lieCentralizer 𝔤 X).toSubmodule
  rw [← hmap]
  exact ((φ.toLinearEquiv.submoduleMap (lieCentralizer 𝔤 X).toSubmodule).finrank_eq).symm

/-- `dim 𝔤_X` is constant on a nilpotent orbit, when `G` normalizes `𝔤`. -/
theorem finrank_lieCentralizer_eq_of_mem_nilOrbitSet {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) {O : NilOrbit G 𝔤} {X Y : ↥𝔤}
    (hX : X ∈ nilOrbitSet O) (hY : Y ∈ nilOrbitSet O) :
    Module.finrank F ↥(lieCentralizer 𝔤 (X : A)) =
      Module.finrank F ↥(lieCentralizer 𝔤 (Y : A)) := by
  obtain ⟨hXn, hXO⟩ := hX
  obtain ⟨hYn, hYO⟩ := hY
  obtain ⟨g, hg, h⟩ := Quotient.exact (hYO.trans hXO.symm)
  have h' : (Y : A) = (g⁻¹ : Aˣ) * X * ((g⁻¹)⁻¹ : Aˣ) := by
    rw [inv_inv, ← h]
    simp [mul_assoc]
  rw [h', finrank_lieCentralizer_conj 𝔤 g⁻¹ (hG _ (G.inv_mem hg))
    (fun Z hZ => by simpa using hG g hg Z hZ)]

/-- The orbit of a regular nilpotent element is a regular orbit (regularity is invariant under
conjugation by `G`, when `G` preserves `𝔤`). -/
theorem mk_mem_nilReg_of_isRegularNil (G : Subgroup Aˣ)
    (𝔤 : LieSubalgebra F A) (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤)
    (X : {X : A // X ∈ 𝔤 ∧ IsNilpotent X}) (hX : IsRegularNil 𝔤 X.1) :
    Quotient.mk (nilSetoid G 𝔤) X ∈ NilReg G 𝔤 := by
  show IsRegularNil 𝔤 (Quotient.out (Quotient.mk (nilSetoid G 𝔤) X)).1
  obtain ⟨g, hgG, hgX⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (nilSetoid G 𝔤) X))
  obtain ⟨hmem, hnil⟩ := (Quotient.out (Quotient.mk (nilSetoid G 𝔤) X)).2
  refine ⟨hmem, hnil, ?_⟩
  have hg' : ∀ Y ∈ 𝔤, (↑g⁻¹ : A) * Y * (g : A) ∈ 𝔤 := fun Y hY => by
    simpa using hG g⁻¹ (G.inv_mem hgG) Y hY
  rw [← finrank_lieCentralizer_conj 𝔤 g (hG g hgG) hg', hgX]
  exact hX.2.2

/-- Conjugation by `G_x(F)` preserves `𝔤_x` when conjugation by `G(F)` preserves `𝔤`. -/
theorem conj_mem_lieCentralizer {H : Subgroup Aˣ} {𝔥 : LieSubalgebra F A} {z : Aˣ}
    (hH : ∀ g ∈ H, ∀ Y ∈ 𝔥, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔥) {g : Aˣ} (hg : g ∈ grpCentralizer H z)
    {X : A} (hX : X ∈ lieCentralizer 𝔥 (z : A)) :
    (g : A) * X * (↑g⁻¹ : A) ∈ lieCentralizer 𝔥 (z : A) := by
  obtain ⟨hgH, hgz⟩ := hg
  have hc1 : Commute (z : A) (g : A) := by
    have h := congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp hgz)
    rw [Units.val_mul, Units.val_mul] at h
    exact h.symm
  obtain ⟨hX𝔥, hXz⟩ := mem_lieCentralizer.mp hX
  exact mem_lieCentralizer.mpr ⟨hH g hgH X hX𝔥,
    (hc1.mul_right hXz).mul_right hc1.units_inv_right⟩

/-- The orbit of a nilpotent `X` is regular iff `X` is regular nilpotent (when conjugation by `H`
preserves `𝔥`). -/
theorem mk_mem_nilReg_iff {H : Subgroup Aˣ} {𝔥 : LieSubalgebra F A}
    (hH : ∀ g ∈ H, ∀ Y ∈ 𝔥, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔥)
    (X : {X : A // X ∈ 𝔥 ∧ IsNilpotent X}) :
    Quotient.mk (nilSetoid H 𝔥) X ∈ NilReg H 𝔥 ↔ IsRegularNil 𝔥 X.1 := by
  refine ⟨fun h => ?_, mk_mem_nilReg_of_isRegularNil H 𝔥 hH X⟩
  obtain ⟨g, hgH, hgX⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (nilSetoid H 𝔥) X))
  refine ⟨X.2.1, X.2.2, ?_⟩
  have hg' : ∀ Y ∈ 𝔥, (↑g⁻¹ : A) * Y * (g : A) ∈ 𝔥 := fun Y hY => by
    simpa using hH g⁻¹ (H.inv_mem hgH) Y hY
  rw [← hgX, finrank_lieCentralizer_conj 𝔥 g (hH g hgH) hg']
  exact h.2.2

end Nilpotent

/-! ## 6. Harmonic analysis on `𝔤` (Thesis §2.4; BP §1.6, §1.8) -/

section Fourier

variable {V : Type*} [AddCommGroup V] [Module F V] [TopologicalSpace V] [MeasurableSpace V]

/-- Test functions in the `p`-adic case: locally constant, compactly supported (Schwartz–Bruhat
functions, Thesis §2.3). -/
def IsTestFn {X : Type*} [TopologicalSpace X] (f : X → ℂ) : Prop :=
  IsLocallyConstant f ∧ HasCompactSupport f

/-- Fourier transform w.r.t. a measure `μ` and pairing `ψ(B(X,Y))`:
`f̂(Y) = ∫ f(X) ψ(B(X,Y)) dμ(X)` (Thesis §2.4, no sign). -/
def fourierWRT (μ : Measure V) (B : LinearMap.BilinForm F V) (ψ : NontrivialAddChar F)
    (f : V → ℂ) (Y : V) : ℂ :=
  ∫ X, f X * ψ (B X Y) ∂μ

/-- `μ` is the Haar measure self-dual for `ψ ∘ B`: Fourier inversion
`f(Z) = ∫ f̂(Y) ψ(-B(Z,Y)) dμ(Y)` holds for all test functions. (For symmetric `B` this is
`f̂̂(Z) = f(-Z)`; the form with `-B(Z,Y)` is also correct for alternating `B`, which is needed for
the Kirillov form.) Equivalently `μ(L) μ(L^⊥) = 1` for every lattice `L`. (Thesis §2.4.) -/
def IsSelfDual (μ : Measure V) (B : LinearMap.BilinForm F V) (ψ : NontrivialAddChar F) : Prop :=
  μ.IsAddHaarMeasure ∧
    ∀ f : V → ℂ, IsTestFn f → ∀ Z, ∫ Y, fourierWRT μ B ψ f Y * ψ (-(B Z Y)) ∂μ = f Z

/-- The self-dual Haar measure for `B` and `ψ` (epsilon; `0` if `B` is degenerate). -/
def selfDualMeasure (B : LinearMap.BilinForm F V) (ψ : NontrivialAddChar F) : Measure V :=
  if h : ∃ μ, IsSelfDual μ B ψ then h.choose else 0

variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A]

/-- The restriction of `b` to `𝔤`. -/
def restrictForm (𝔤 : LieSubalgebra F A) (b : LinearMap.BilinForm F A) :
    LinearMap.BilinForm F ↥𝔤 :=
  b.compl₁₂ 𝔤.incl.toLinearMap 𝔤.incl.toLinearMap

/-- **An invariant form stays nondegenerate on the centralizer of a semisimple element**: if `b`
is nondegenerate on `𝔤` and invariant (`b([X, Y], Z) = b(X, [Y, Z])`) and `ad X` is semisimple
(on `A`, hence on `𝔤`), then `b` is nondegenerate on `𝔤_X`: `𝔤 = ker(ad X) ⊕ im(ad X)`
(`isCompl_ker_range_of_isSemisimple`), and `b(Y, [X, W]) = b([Y, X], W) = 0` for `Y ∈ 𝔤_X`. -/
theorem restrictForm_lieCentralizer_nondegenerate_of_isSS {A : Type*} [Ring A] [Algebra F A]
    [Module.Finite F A] {𝔤 : LieSubalgebra F A} {b : LinearMap.BilinForm F A}
    (hnd : (restrictForm 𝔤 b).Nondegenerate)
    (hinv : ∀ X Y Z : A, b (X * Y - Y * X) Z = b X (Y * Z - Z * Y))
    {X : A} (hX𝔤 : X ∈ 𝔤) (hAd : (LieAlgebra.ad F A X).IsSemisimple) :
    (restrictForm (lieCentralizer 𝔤 X) b).Nondegenerate := by
  set f : Module.End F ↥𝔤 := LieAlgebra.ad F ↥𝔤 ⟨X, hX𝔤⟩
  have hinvt : 𝔤.toSubmodule ∈ Module.End.invtSubmodule (LieAlgebra.ad F A X) := by
    rw [Module.End.mem_invtSubmodule]
    intro Y hY
    have := 𝔤.lie_mem hX𝔤 hY
    exact this
  have hf : f.IsSemisimple := hAd.restrict hinvt
  have hdec : ∀ W : ↥𝔤, ∃ k r : ↥𝔤, W = k + f r ∧ f k = 0 := by
    have hc := isCompl_ker_range_of_isSemisimple hf
    intro W
    obtain ⟨k, hk, r, hr, hkr⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top (x := W))
    obtain ⟨w, rfl⟩ := hr
    exact ⟨k, w, hkr.symm, hk⟩
  have hcomm : ∀ {k : ↥𝔤}, f k = 0 → (k : A) ∈ lieCentralizer 𝔤 X := fun {k} hk => by
    have h := congrArg Subtype.val hk
    simp only [f, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, Ring.lie_def,
      ZeroMemClass.coe_zero, sub_eq_zero] at h
    exact mem_lieCentralizer.mpr ⟨k.2, h⟩
  have hfr : ∀ r : ↥𝔤, ((f r : ↥𝔤) : A) = X * r - r * X := fun r => by
    simp [f, Ring.lie_def]
  refine ⟨fun Y hY => ?_, fun Z hZ => ?_⟩
  · obtain ⟨hY𝔤, hYX⟩ := mem_lieCentralizer.mp Y.2
    have h0 : (⟨Y, hY𝔤⟩ : ↥𝔤) = 0 := hnd.1 _ fun W => by
      obtain ⟨k, r, rfl, hk⟩ := hdec W
      have h1 : b (Y : A) (k : A) = 0 := hY ⟨k, hcomm hk⟩
      change b (Y : A) ((k : A) + ((f r : ↥𝔤) : A)) = 0
      rw [map_add, hfr, ← hinv, hYX, sub_self, map_zero, LinearMap.zero_apply, add_zero]
      exact h1
    exact Subtype.ext (show (Y : A) = 0 from congrArg Subtype.val h0)
  · obtain ⟨hZ𝔤, hZX⟩ := mem_lieCentralizer.mp Z.2
    have h0 : (⟨Z, hZ𝔤⟩ : ↥𝔤) = 0 := hnd.2 _ fun W => by
      obtain ⟨k, r, rfl, hk⟩ := hdec W
      have h1 : b (k : A) (Z : A) = 0 := hZ ⟨k, hcomm hk⟩
      change b ((k : A) + ((f r : ↥𝔤) : A)) (Z : A) = 0
      have h2 : b (X * r - r * X) Z = 0 := by
        rw [← neg_sub, map_neg, LinearMap.neg_apply, hinv, hZX, sub_self, map_zero, neg_zero]
      rw [map_add, LinearMap.add_apply, hfr, h2, add_zero]
      exact h1
    exact Subtype.ext (show (Z : A) = 0 from congrArg Subtype.val h0)

/-- The Haar measure on `𝔤(F)` self-dual for `b` and `ψ` (Thesis §2.4). -/
def selfDualHaar (𝔤 : LieSubalgebra F A) (b : LinearMap.BilinForm F A) (ψ : NontrivialAddChar F) :
    Measure ↥𝔤 :=
  selfDualMeasure (restrictForm 𝔤 b) ψ

/-- The Fourier transform on `𝔤(F)`: `f̂(Y) = ∫_𝔤 f(X) ψ(b(X,Y)) dX`, `dX` self-dual
(Thesis §2.4). -/
def fourierLie (𝔤 : LieSubalgebra F A) (b : LinearMap.BilinForm F A) (ψ : NontrivialAddChar F)
    (f : ↥𝔤 → ℂ) (Y : ↥𝔤) : ℂ :=
  fourierWRT (selfDualHaar 𝔤 b ψ) (restrictForm 𝔤 b) ψ f Y

/-- The Kirillov form at `X ∈ 𝔤`: `ω_X(Y,Z) = b(Y,[X,Z])` (Thesis §2.4). Its radical is `𝔤_X`. -/
def kirillovForm (𝔤 : LieSubalgebra F A) (b : LinearMap.BilinForm F A) (X : ↥𝔤) :
    LinearMap.BilinForm F ↥𝔤 :=
  (restrictForm 𝔤 b).compl₂ (LieAlgebra.ad F ↥𝔤 X)

variable [PAdicField F] [Module.Finite F A] [IsModuleTopology F A]

variable (F) in
/-- `Y ↦ Ad(e^Y) X = e^Y X e^{-Y}`, the orbit map near the identity. -/
def orbitMap (X Y : A) : A := expA F Y * X * expA F (-Y)

/-- `μ` is the Kirillov (autodual symplectic) measure on the nilpotent orbit `O`
(Thesis §2.4, BP §1.6): it is carried by `O`, is `G`-invariant, and in the chart
`Y ↦ Ad(e^Y) X` on a complement `C` of `𝔤_X` it agrees *exactly*, on a neighbourhood of `0`,
with the Haar measure on `C ≅ 𝔤/𝔤_X` self-dual for `ψ ∘ ω_X`. (The chart has Jacobian `1` at
`0`; over a `p`-adic field its Jacobian has absolute value in `q^ℤ` and is continuous, hence is
identically `1` near `0`.) -/
def IsOrbitMeasure (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) (b : LinearMap.BilinForm F A)
    (ψ : NontrivialAddChar F) (O : NilOrbit G 𝔤) (μ : Measure ↥𝔤) : Prop :=
  μ (nilOrbitSet O)ᶜ = 0 ∧
  (∀ g ∈ G, ∀ S : Set ↥𝔤, MeasurableSet S →
    μ (Subtype.val ⁻¹' (conjAd F g ⁻¹' (Subtype.val '' S))) = μ S) ∧
  ∀ X ∈ nilOrbitSet O, ∀ C : Submodule F ↥𝔤,
    IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔤 X)) →
    ∃ U ∈ 𝓝 (0 : A), ∀ S : Set ↥C, MeasurableSet S → (∀ Y ∈ S, ((Y : ↥𝔤) : A) ∈ U) →
      μ (Subtype.val ⁻¹' ((fun Y : ↥C ↦ orbitMap F (X : A) ((Y : ↥𝔤) : A)) '' S)) =
        selfDualMeasure ((kirillovForm 𝔤 b X).compl₁₂ C.subtype C.subtype) ψ S

/-- The Kirillov-normalized invariant measure `μ_O` on a nilpotent orbit (epsilon). -/
def orbitMeasure (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) (b : LinearMap.BilinForm F A)
    (ψ : NontrivialAddChar F) (O : NilOrbit G 𝔤) : Measure ↥𝔤 :=
  if h : ∃ μ, IsOrbitMeasure G 𝔤 b ψ O μ then h.choose else 0

/-- The chosen orbit measure is an orbit measure when one exists. -/
theorem isOrbitMeasure_orbitMeasure_of_exists {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {O : NilOrbit G 𝔤}
    (hμ : ∃ μ, IsOrbitMeasure G 𝔤 b ψ O μ) :
    IsOrbitMeasure G 𝔤 b ψ O (orbitMeasure G 𝔤 b ψ O) := by
  unfold orbitMeasure; rw [dite_eq_left hμ]; exact hμ.choose_spec

/-- `j` represents the Fourier transform of `μ_O`: `μ_O(f̂) = ∫_𝔤 f(X) j(X) dX` for all test
functions, `j` locally integrable and continuous on `𝔤_reg` (BP §1.8, §4.1; Thesis §4.1.1). -/
def IsJHat (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) (b : LinearMap.BilinForm F A)
    (ψ : NontrivialAddChar F) (O : NilOrbit G 𝔤) (j : ↥𝔤 → ℂ) : Prop :=
  ContinuousOn j {X | IsRegularSS 𝔤 (X : A)} ∧
  LocallyIntegrable j (selfDualHaar 𝔤 b ψ) ∧
  ∀ f : ↥𝔤 → ℂ, IsTestFn f →
    ∫ X, fourierLie 𝔤 b ψ f X ∂(orbitMeasure G 𝔤 b ψ O) = ∫ X, f X * j X ∂(selfDualHaar 𝔤 b ψ)

/-- `ĵ(O, X)`: the function representing `f ↦ μ_O(f̂)` (BP §1.8, §4.1; Thesis §4.1.1).
Unique on `𝔤_reg` (an open set of full measure); extended by `0` off `𝔤`. -/
def jHat (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) (b : LinearMap.BilinForm F A)
    (ψ : NontrivialAddChar F) (O : NilOrbit G 𝔤) (X : A) : ℂ :=
  if h : ∃ j, IsJHat G 𝔤 b ψ O j then
    (if hX : X ∈ 𝔤 then h.choose ⟨X, hX⟩ else 0)
  else 0

/-- The chosen representative of `f ↦ μ_O(f̂)` represents it when one exists. -/
theorem isJHat_choose_of_exists {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {O : NilOrbit G 𝔤}
    (hj : ∃ j, IsJHat G 𝔤 b ψ O j) :
    IsJHat G 𝔤 b ψ O (fun X : ↥𝔤 => jHat G 𝔤 b ψ O (X : A)) := by
  have e : (fun X : ↥𝔤 => jHat G 𝔤 b ψ O (X : A)) = hj.choose := funext fun X => by
    simp only [jHat, dite_eq_left hj, X.2, ↓reduceDIte]
  rw [e]; exact hj.choose_spec

end Fourier

/-! ## 7. Quasi-characters and germs (Thesis §4.1.1, §4.2; BP §4.1, §4.5) -/

section QuasiCharacter

variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A]
  [PAdicField F] [Module.Finite F A] [IsModuleTopology F A]

/-- `c` gives the local expansion of `θ` at `x`:
`θ(x e^X) = ∑_{O ∈ Nil(𝔤_x)} c_O ĵ(O, X)` for all `X` in a neighbourhood of `0` in `𝔤_x` that are
regular in `𝔤_x` (BP §4.1; Thesis §4.1.1). Here `ĵ` is taken for `(G_x, 𝔤_x)` and `b|_{𝔤_x}`. -/
def HasGermExpansion (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) (b : LinearMap.BilinForm F A)
    (ψ : NontrivialAddChar F) (θ : ↥G → ℂ) (x : ↥G)
    (c : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 ((x : Aˣ) : A)) → ℂ) : Prop :=
  (Function.support c).Finite ∧
  ∃ ω ∈ 𝓝 (0 : A), ∀ X ∈ ω, X ∈ lieCentralizer 𝔤 ((x : Aˣ) : A) →
    IsRegularSS (lieCentralizer 𝔤 ((x : Aˣ) : A)) X →
    ∀ y : ↥G, ((y : Aˣ) : A) = ((x : Aˣ) : A) * expA F X →
      θ y = ∑ᶠ O, c O * jHat (grpCentralizer G x) (lieCentralizer 𝔤 ((x : Aˣ) : A)) b ψ O X

/-- `θ : G(F) → ℂ` is a quasi-character (`p`-adic definition, BP §4.1, Thesis §4.1.1): it is
conjugation invariant on `G_reg(F)`, and at every semisimple `x` it has a local expansion in the
`ĵ(O, ·)`, `O ∈ Nil(𝔤_x)`. Values of `θ` off `G_reg(F)` are irrelevant. (Local constancy on
`G_reg(F)` follows: at regular `x` only `O = 0` occurs.) -/
def IsQuasiCharacter (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) (b : LinearMap.BilinForm F A)
    (ψ : NontrivialAddChar F) (θ : ↥G → ℂ) : Prop :=
  (∀ g y : ↥G, y ∈ regularSet G 𝔤 → θ (g * y * g⁻¹) = θ y) ∧
  ∀ x : ↥G, IsSS F ((x : Aˣ) : A) → ∃ c, HasGermExpansion G 𝔤 b ψ θ x c

/-- The germ `c_{θ,O}(x)`, `O ∈ Nil_reg(𝔤_x)` (Thesis §4.2, BP §4.5): the coefficient of `ĵ(O,·)`
in the local expansion of `θ` at `x`. Defined to be `0` if `O ∉ Nil_reg(𝔤_x)` or if there is no
expansion. -/
def germ (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) (b : LinearMap.BilinForm F A)
    (ψ : NontrivialAddChar F) (θ : ↥G → ℂ) (x : ↥G)
    (O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 ((x : Aˣ) : A))) : ℂ :=
  if O ∈ NilReg _ _ then
    (if h : ∃ c, HasGermExpansion G 𝔤 b ψ θ x c then h.choose O else 0)
  else 0

/-- `c_θ(x) = |Nil_reg(𝔤_x)|⁻¹ ∑_{O ∈ Nil_reg(𝔤_x)} c_{θ,O}(x)` (Thesis §4.2); `0` when
`Nil_reg(𝔤_x)` is empty (i.e. `G_x` not quasi-split, consistent with Thesis Prop 4.2.1(i)). -/
def germAvg (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) (b : LinearMap.BilinForm F A)
    (ψ : NontrivialAddChar F) (θ : ↥G → ℂ) (x : ↥G) : ℂ :=
  (∑ᶠ O ∈ NilReg (grpCentralizer G x) (lieCentralizer 𝔤 ((x : Aˣ) : A)), germ G 𝔤 b ψ θ x O) /
    ((NilReg (grpCentralizer G x) (lieCentralizer 𝔤 ((x : Aˣ) : A))).ncard : ℂ)

/-- If the local expansion at `x` is unique (true when `b|_{𝔤_x}` is nondegenerate, by the linear
independence of the `ĵ(O,·)`, BP §4.5), the germ is its coefficient. -/
lemma germ_eq_of_unique {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} {b : LinearMap.BilinForm F A}
    {ψ : NontrivialAddChar F} {θ : ↥G → ℂ} {x : ↥G}
    {c : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 ((x : Aˣ) : A)) → ℂ}
    (hc : HasGermExpansion G 𝔤 b ψ θ x c)
    (huniq : ∀ c', HasGermExpansion G 𝔤 b ψ θ x c' → c' = c)
    {O} (hO : O ∈ NilReg _ _) : germ G 𝔤 b ψ θ x O = c O := by
  have h : ∃ c, HasGermExpansion G 𝔤 b ψ θ x c := ⟨c, hc⟩
  have := huniq _ h.choose_spec
  simp [germ, hO, h, this]

lemma germ_of_not_mem {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} {b : LinearMap.BilinForm F A}
    {ψ : NontrivialAddChar F} {θ : ↥G → ℂ} {x : ↥G} {O} (hO : O ∉ NilReg _ _) :
    germ G 𝔤 b ψ θ x O = 0 := by
  simp [germ, hO]

/-- The average germ is any one germ when all regular germs agree: if `Nil_reg(𝔤_x)` is finite,
`O ∈ Nil_reg(𝔤_x)` and `c_{θ,O'}(x) = c_{θ,O}(x)` for every `O' ∈ Nil_reg(𝔤_x)`, then
`c_θ(x) = c_{θ,O}(x)`. -/
theorem germAvg_eq_germ_of_forall_eq {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {θ : ↥G → ℂ} {x : ↥G}
    (hfin : (NilReg (grpCentralizer G x) (lieCentralizer 𝔤 ((x : Aˣ) : A))).Finite)
    {O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 ((x : Aˣ) : A))}
    (hO : O ∈ NilReg (grpCentralizer G x) (lieCentralizer 𝔤 ((x : Aˣ) : A)))
    (h : ∀ O' ∈ NilReg (grpCentralizer G x) (lieCentralizer 𝔤 ((x : Aˣ) : A)),
      germ G 𝔤 b ψ θ x O' = germ G 𝔤 b ψ θ x O) :
    germAvg G 𝔤 b ψ θ x = germ G 𝔤 b ψ θ x O := by
  unfold germAvg
  rw [finsum_mem_congr rfl h, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Set.ncard_eq_toFinset_card _ hfin, ← Finset.expect_eq_sum_div_card,
    Finset.expect_const ⟨O, hfin.mem_toFinset.mpr hO⟩]

end QuasiCharacter

/-- A function on `G'` invariant under right multiplication by `N'` takes the same value at the
chosen representative of `E q` and at `e (Quotient.out q)`, for `E : G ⧸ N ≃ G' ⧸ N'` induced by
`e : G ≃ₜ* G'`. -/
theorem apply_out_quotientCongr_eq {G G' α : Type*} [Group G] [TopologicalSpace G]
    [Group G'] [TopologicalSpace G'] {N : Subgroup G} {N' : Subgroup G'} [N.Normal] [N'.Normal]
    (e : G ≃ₜ* G') (he : N.map e.toMulEquiv.toMonoidHom = N') {f : G' → α}
    (hinv : ∀ g a, a ∈ N' → f (g * a) = f g) (q : G ⧸ N) :
    f (Quotient.out (e.quotientCongr N N' he q)) = f (e (Quotient.out q)) := by
  have hq : QuotientGroup.mk (e (Quotient.out q)) = e.quotientCongr N N' he q := by
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [← hq]
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul N' (e (Quotient.out q))
  exact (congrArg f ha).trans (hinv _ _ a.2)

end GSpinGGP
