/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Cancellation
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Basic

/-!
# Equivariant Witt cancellation for semisimple isometries

Over a field `K` of characteristic `0`, let `(V₀, Q₀, T₀)`, `(V₁, Q₁, T₁)`, and `(V₂, Q₂, T₂)`
be finite-dimensional nondegenerate quadratic spaces equipped with semisimple isometries.  If
`T₀ ⊕ T₁` on `Q₀ ⊥ Q₁` and `T₀ ⊕ T₂` on `Q₀ ⊥ Q₂` are conjugate by an isometry, then `T₁` and
`T₂` are conjugate by an isometry `Q₁ ≃qᵢ Q₂` (`exists_isometryEquiv_intertwine_of_prod`;
Milnor, *On isometries of inner product spaces*, Invent. Math. 8 (1969), 83–97, §3; Wall,
*On the axiomatic foundations of the theory of Hermitian forms*, Proc. Cambridge Philos. Soc. 67
(1970)).

The proof decomposes each space into primary components `ker p(T)` for the monic irreducible
factors `p` of the common squarefree minimal polynomial `μ`, using
`Module.End.iSup_ker_aeval_eq_ker_aeval_prod` and `Module.End.iSupIndep_ker_aeval`:
* conjugate pairs `{p, p*}` (`p ≠ p*`) are paired nondegenerately by `polarBilin` and matched by
  dimension plus the contragredient equivalence (`exists_dual_intertwine_of_nondegenerate_pairing`);
* self-reciprocal `p = X ± 1` act by scalars `±1` and cancel by ordinary Witt cancellation
  (`TauCeti.equivalent_of_equivalent_prod`);
* self-reciprocal `p` of degree `≥ 2` give a finite field extension `E = K[X]/(p)` with
  nontrivial involution `X ↦ X⁻¹`, carry a trace-lifted hermitian form, and cancel by hermitian
  Witt cancellation (`TauCeti.SignedHermitianSpace.equivalent_of_equivalent_prod`).
-/

noncomputable section

open Module Polynomial

namespace GSpinGGP

variable {K : Type*} [Field K]

/-- **Contragredient of an equivalence between paired spaces.**  Given nondegenerate pairings
`B : V₁ × V₂ → K` and `B' : W₁ × W₂ → K` of finite-dimensional spaces and a linear equivalence
`φ : V₁ ≃ W₁`, there is a linear equivalence `ψ : V₂ ≃ W₂` satisfying `B' (φ u) (ψ v) = B u v`.
If `(T₁, T₂)` preserves `B`, `(S₁, S₂)` preserves `B'`, and `φ` intertwines `T₁` and `S₁`, then
`ψ` intertwines `T₂` and `S₂`. -/
theorem exists_dual_intertwine_of_nondegenerate_pairing
    {V₁ V₂ W₁ W₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup W₁] [Module K W₁] [FiniteDimensional K W₁]
    [AddCommGroup W₂] [Module K W₂] [FiniteDimensional K W₂]
    {B : V₁ →ₗ[K] V₂ →ₗ[K] K} {B' : W₁ →ₗ[K] W₂ →ₗ[K] K}
    (hB₁ : ∀ u, (∀ v, B u v = 0) → u = 0) (hB₂ : ∀ v, (∀ u, B u v = 0) → v = 0)
    (hB'₁ : ∀ u, (∀ v, B' u v = 0) → u = 0) (hB'₂ : ∀ v, (∀ u, B' u v = 0) → v = 0)
    (φ : V₁ ≃ₗ[K] W₁)
    (T₁ : V₁ ≃ₗ[K] V₁) (T₂ : V₂ ≃ₗ[K] V₂) (S₁ : W₁ ≃ₗ[K] W₁) (S₂ : W₂ ≃ₗ[K] W₂)
    (hT : ∀ u v, B (T₁ u) (T₂ v) = B u v) (hS : ∀ u v, B' (S₁ u) (S₂ v) = B' u v)
    (hφ : ∀ u, φ (T₁ u) = S₁ (φ u)) :
    ∃ ψ : V₂ ≃ₗ[K] W₂, (∀ u v, B' (φ u) (ψ v) = B u v) ∧ ∀ v, ψ (T₂ v) = S₂ (ψ v) := by
  sorry

/-- **Equivariant Witt cancellation for semisimple isometries** (Milnor, Invent. Math. 8 (1969),
§3): over a field of characteristic `0`, if `(V₀, Q₀, T₀)`, `(V₁, Q₁, T₁)`, and `(V₂, Q₂, T₂)`
are finite-dimensional nondegenerate quadratic spaces with semisimple isometries and `T₀ ⊕ T₁` is
isometrically conjugate to `T₀ ⊕ T₂`, then `T₁` is isometrically conjugate to `T₂`. -/
theorem exists_isometryEquiv_intertwine_of_prod [CharZero K]
    {V₀ V₁ V₂ : Type*} [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₀ : QuadraticForm K V₀} {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₀ : Q₀.Nondegenerate) (hQ₁ : Q₁.Nondegenerate) (hQ₂ : Q₂.Nondegenerate)
    (T₀ : Q₀.IsometryEquiv Q₀) (T₁ : Q₁.IsometryEquiv Q₁) (T₂ : Q₂.IsometryEquiv Q₂)
    (hss₀ : Module.End.IsSemisimple (T₀.toLinearEquiv : Module.End K V₀))
    (hss₁ : Module.End.IsSemisimple (T₁.toLinearEquiv : Module.End K V₁))
    (hss₂ : Module.End.IsSemisimple (T₂.toLinearEquiv : Module.End K V₂))
    (e : (Q₀.prod Q₁).IsometryEquiv (Q₀.prod Q₂))
    (he : ∀ x, e (T₀ x.1, T₁ x.2) = (T₀ (e x).1, T₂ (e x).2)) :
    ∃ g : Q₁.IsometryEquiv Q₂, ∀ x, g (T₁ x) = T₂ (g x) := by
  sorry

end GSpinGGP
