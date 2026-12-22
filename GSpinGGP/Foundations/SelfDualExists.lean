/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalFieldBridge
import TauCeti.NumberTheory.LocalField.AddChar.PairingSelfDual

/-!
# Self-dual Haar measures on a finite-dimensional `p`-adic vector space

Thesis §2.4 (and BP Astérisque 418 §1.6) equips `𝔤(F)`, and the tangent spaces `𝔤/𝔤_X` of
nilpotent orbits, with the Haar measure that is self-dual for `ψ ∘ B`. That such a measure exists
is standard and is used without comment. In this project `selfDualMeasure` is defined by
"if a self-dual measure exists then choose one, else `0`", so the existence has to be supplied:
it is proved here from Tau Ceti's Fourier inversion for the self-dual measure of a pairing over a
nonarchimedean local field.

## Contents
* `fourierWRT_eq_fourierIntegral`: `fourierWRT μ B ψ f` is Mathlib's
  `VectorFourier.fourierIntegral ψ.toAddChar μ (-B) f`.
* `exists_isSelfDual`: for a finite-dimensional `F`-vector space `V` with its natural
  (module) topology and Borel σ-algebra, a nondegenerate bilinear form `B` and a nontrivial
  continuous character `ψ`, some Haar measure on `V` is self-dual for `ψ ∘ B`.
* `exists_isSelfDual_of_t2`: the same for any Hausdorff topological-vector-space topology on `V`
  (it is then the module topology, `F` being complete).
* `exists_isSelfDual_of_isInducing`: the same for the topology induced by an injective linear
  map into a Hausdorff topological vector space (e.g. a subspace of a Lie algebra with the
  subspace topology). This is the form used by `Sanity/Witnesses` and `Sanity/NilpotentOrbit`.
-/

noncomputable section

open MeasureTheory Topology

set_option linter.style.haveILetI false

/-- The negative of a nondegenerate bilinear form is nondegenerate. -/
theorem LinearMap.BilinForm.Nondegenerate.neg {R M : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] {B : LinearMap.BilinForm R M} (hB : B.Nondegenerate) : (-B).Nondegenerate :=
  ⟨fun x hx => hB.1 x fun y => by simpa using hx y,
    fun y hy => hB.2 y fun x => by simpa using hy x⟩

namespace GSpinGGP

/-- Bridge between `fourierWRT` and Mathlib's `VectorFourier.fourierIntegral`:
`fourierWRT μ B ψ f = VectorFourier.fourierIntegral ψ.toAddChar μ (-B) f`. -/
theorem fourierWRT_eq_fourierIntegral {F : Type*} [NontriviallyNormedField F]
    {V : Type*} [AddCommGroup V] [Module F V]
    [MeasurableSpace V] (μ : Measure V) (B : LinearMap.BilinForm F V)
    (ψ : NontrivialAddChar F) (f : V → ℂ) :
    fourierWRT μ B ψ f = VectorFourier.fourierIntegral ψ.toAddChar μ (-B) f := by
  ext Y
  simp only [fourierWRT, VectorFourier.fourierIntegral, LinearMap.neg_apply, neg_neg,
    Circle.smul_def, smul_eq_mul, mul_comm]
  rfl

/-- **Existence of self-dual Haar measures** (Weil, *Basic Number Theory*, 3rd ed., Ch. VII §2,
pp. 104–105 (dual measure, Fourier inversion `Φ(g) = ∫ Φ*(g*) ⟨−g, g*⟩ dα*`, and the unique
self-dual Haar measure for a given identification of `G` with `G*`) with Def. 1, Prop. 2 and
Cor. 2, pp. 106–108; Ch. II §5, Thm 3, p. 40; also Tate's thesis (Cassels–Fröhlich, *Algebraic
Number Theory* (1967), Ch. XV, §2.2). Thesis §2.4; BP Astérisque 418 §1.6.)

Statement: let `F` be a `p`-adic field, `V` a finite-dimensional `F`-vector space with its
natural topology (`IsModuleTopology`) and the Borel σ-algebra, `B` a nondegenerate bilinear form
on `V` (left and right separating; it need not be symmetric — the Kirillov form is alternating)
and `ψ` a nontrivial continuous additive character. Then there is a Haar measure `μ` on `V` with
`f(Z) = ∫ f̂(Y) ψ(-B(Z,Y)) dμ(Y)`, `f̂(Y) = ∫ f(X) ψ(B(X,Y)) dμ(X)`, for every locally constant
compactly supported `f` (`IsSelfDual`).

Proved from Tau Ceti: `μ` is `AddChar.pairingSelfDualMeasure ψ (-B)`, i.e. `|det G|^(1/2)` times
the product of the self-dual measures of `F` in the coordinates of a basis with Gram matrix `G`, and
the formula is `AddChar.fourierIntegral_flip_fourierIntegral_pairingSelfDualMeasure` at `-Z`. The
sign of `B` accounts for Mathlib's transform being `∫ ψ(-B(X,Y)) f(X) dX`. -/
theorem exists_isSelfDual {F : Type*} [NontriviallyNormedField F] [PAdicField F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]
    (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) (ψ : NontrivialAddChar F) :
    ∃ μ : Measure V, IsSelfDual μ B ψ := by
  letI := normValuativeRel F
  haveI := NormValuativeRel.isNonarchimedeanLocalField F
  borelize F
  refine ⟨ψ.toAddChar.pairingSelfDualMeasure (-B),
    AddChar.isAddHaarMeasure_pairingSelfDualMeasure _ hB.neg, fun f hf Z => ?_⟩
  have h := AddChar.fourierIntegral_flip_fourierIntegral_pairingSelfDualMeasure
    ψ.continuous ψ.ne_one hB.neg hf.1 hf.2 (-Z)
  rw [neg_neg, ← fourierWRT_eq_fourierIntegral] at h
  rw [← h, VectorFourier.fourierIntegral]
  refine integral_congr_ae (.of_forall fun Y => ?_)
  simp only [LinearMap.BilinForm.flip_apply, LinearMap.neg_apply, map_neg, neg_neg,
    Circle.smul_def, smul_eq_mul]
  exact mul_comm _ _

section Corollaries

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]

/-- `exists_isSelfDual` for any Hausdorff topological-vector-space topology on `V`: over the
complete field `F` such a topology is the module topology (Mathlib
`isModuleTopologyOfFiniteDimensional`). -/
theorem exists_isSelfDual_of_t2 [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul F V]
    (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) (ψ : NontrivialAddChar F) :
    ∃ μ : Measure V, IsSelfDual μ B ψ := by
  haveI : IsModuleTopology F V := isModuleTopologyOfFiniteDimensional (𝕜 := F) (E := V)
  exact exists_isSelfDual B hB ψ

/-- `exists_isSelfDual` for the topology on `V` induced by an injective linear map `j : V → W`
into a Hausdorff topological vector space `W`, e.g. a subspace (or a subspace of a subspace) of
a finite-dimensional algebra with the subspace topology. -/
theorem exists_isSelfDual_of_isInducing {W : Type*} [AddCommGroup W] [Module F W]
    [TopologicalSpace W] [T2Space W] [IsTopologicalAddGroup W] [ContinuousSMul F W]
    (j : V →ₗ[F] W) (hj : IsInducing j) (hinj : Function.Injective j)
    (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) (ψ : NontrivialAddChar F) :
    ∃ μ : Measure V, IsSelfDual μ B ψ := by
  haveI : T2Space V := (IsEmbedding.mk hj hinj).t2Space
  haveI : IsTopologicalAddGroup V := hj.isTopologicalAddGroup j
  haveI : ContinuousSMul F V := hj.continuousSMul continuous_id (fun {c x} => j.map_smul c x)
  exact exists_isSelfDual_of_t2 B hB ψ

end Corollaries

end GSpinGGP
