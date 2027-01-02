/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Unitary characters of a discrete subgroup of a real vector space

Every unitary character of a discrete subgroup `Λ` of a finite-dimensional real vector space `E`
(of any rank) is the restriction of a character `x ↦ e^{i ℓ(x)}` of `E`, `ℓ` a linear form
(`AddSubgroup.exists_circleExp_eq`).  So for a homomorphism `H : A → E` with discrete image, every
unitary character of `A` that is trivial on `ker H` is `a ↦ e^{i ℓ(H a)}`
(`AddMonoidHom.exists_circleExp_eq`).
-/

open Module Submodule

/-- The case of a lattice of full rank: choose `ℓ` on a basis. -/
private theorem exists_circleExp_eq_of_isZLattice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (φ : L →+ Additive Circle) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ x : L, Additive.ofMul (Circle.exp (ℓ x)) = φ x := by
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b := Free.chooseBasis ℤ L
  choose r hr using fun i => Circle.exp_surjective (φ (b i)).toMul
  let ℓ : E →ₗ[ℝ] ℝ := (b.ofZLatticeBasis ℝ L).constr ℝ r
  have hℓ (i) : ℓ (b i) = r i := by
    rw [← b.ofZLatticeBasis_apply ℝ L i]
    exact (b.ofZLatticeBasis ℝ L).constr_basis ℝ r i
  let f : L →+ Additive Circle := AddMonoidHom.mk' (fun y => .ofMul (Circle.exp (ℓ y)))
    fun y z => by rw [Submodule.coe_add, map_add, Circle.exp_add]; rfl
  have h : f.toIntLinearMap = φ.toIntLinearMap := b.ext fun i =>
    congrArg Additive.ofMul ((congrArg Circle.exp (hℓ i)).trans (hr i))
  exact ⟨ℓ, DFunLike.congr_fun h⟩

/-- **Unitary characters of a discrete subgroup extend**: for a discrete subgroup `Λ` of a
finite-dimensional real vector space `E` and a character `φ` of `Λ` with values in the circle, there
is a linear form `ℓ` on `E` with `e^{i ℓ(x)} = φ(x)` for all `x ∈ Λ`. -/
theorem AddSubgroup.exists_circleExp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : AddSubgroup E) [DiscreteTopology Λ] (φ : AddChar Λ Circle) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ x : Λ, Circle.exp (ℓ x) = φ x := by
  -- `Λ` is a lattice of full rank in its span `E'`
  let E' : Submodule ℝ E := span ℝ (Λ : Set E)
  let L : Submodule ℤ E' := Λ.toIntSubmodule.comap (E'.restrictScalars ℤ).subtype
  let j : L →+ Λ := AddMonoidHom.mk' (fun y => ⟨((y : E') : E), y.property⟩) fun _ _ => rfl
  have : DiscreteTopology L := DiscreteTopology.of_continuous_injective (f := j)
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
    fun y z h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : Λ → E) h))
  have : IsZLattice ℝ L := ⟨span_span_coe_preimage⟩
  obtain ⟨ℓ', hℓ'⟩ := exists_circleExp_eq_of_isZLattice L (φ.toAddMonoidHom.comp j)
  obtain ⟨ℓ, hℓ⟩ := ℓ'.exists_extend
  refine ⟨ℓ, fun x => ?_⟩
  have h1 : ℓ x = ℓ' ⟨x, subset_span x.property⟩ :=
    DFunLike.congr_fun hℓ ⟨x, subset_span x.property⟩
  rw [h1]
  exact Additive.ofMul.injective (hℓ' ⟨⟨x, subset_span x.property⟩, x.property⟩)

/-- For a homomorphism `H : A → E` with discrete image, a unitary character `θ` of `A` that is
trivial on the kernel of `H` is `a ↦ e^{i ℓ(H a)}` for a linear form `ℓ` on `E`. -/
theorem AddMonoidHom.exists_circleExp_eq {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddGroup A] (H : A →+ E) [DiscreteTopology H.range]
    (θ : AddChar A Circle) (hθ : ∀ a, H a = 0 → θ a = 1) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ a, Circle.exp (ℓ (H a)) = θ a := by
  have h (a b : A) (hab : H a = H b) : θ a = θ b := by
    rw [← sub_add_cancel a b, θ.map_add_eq_mul, hθ _ (by rw [map_sub, hab, sub_self]), one_mul]
  choose s hs using fun x : H.range => x.property
  obtain ⟨ℓ, hℓ⟩ := H.range.exists_circleExp_eq
    { toFun := fun x => θ (s x)
      map_zero_eq_one' := hθ _ (hs 0)
      map_add_eq_mul' := fun x y => (h _ (s x + s y) (by rw [map_add, hs, hs, hs]; rfl)).trans
        (θ.map_add_eq_mul _ _) }
  exact ⟨ℓ, fun a => (hℓ ⟨H a, a, rfl⟩).trans (h _ _ (hs _))⟩
