/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.WeilBind

/-!
# The quotient of a product by the graph of a homomorphism defined on a factor

For a continuous homomorphism `ρ : B → A`, every class of `{(ρ b, b)}\(A × B)` has exactly one
representative `(a, 1)`, so the quotient is homeomorphic to `A` (`CosetSpace.graphHomeomorph`), and
the Weil measure for `μA × μB` and `μB` is the image of `μA` (`isWeilMeasure_graph`), with constant
`1`.  For `ρ = id` this is the quotient of `A × A` by the diagonal.

`WeilBind.lean` treats a homomorphism defined on a closed subgroup `S` of `B`, with the quotient
fibred over `S\B`.
-/

open MeasureTheory Topology

namespace GSpinGGP

variable {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
  [IsTopologicalGroup A] [IsTopologicalGroup B] {ρ : B →* A}

/-- **`A ≃ {(ρ b, b)}\(A × B)`**, `a ↦ [a, 1]`; the inverse is `[a, b] ↦ ρ(b)⁻¹ a`. -/
def CosetSpace.graphHomeomorph (hρ : Continuous ρ) :
    A ≃ₜ CosetSpace (ρ.prod (MonoidHom.id B)) where
  toFun a := CosetSpace.mk _ (a, 1)
  invFun := Quotient.lift (fun x : A × B => (ρ x.2)⁻¹ * x.1) fun x y h => by
    obtain ⟨b, rfl⟩ := (CosetSpace.rel_iff _ _ _).1 h
    simp [mul_assoc]
  left_inv a := by
    change (ρ 1)⁻¹ * a = a
    simp
  right_inv q := by
    induction q using CosetSpace.ind with
    | h x =>
      refine (CosetSpace.mk_eq_mk_iff _ _ _).2 ((CosetSpace.rel_iff _ _ _).2 ⟨x.2, ?_⟩)
      change x = (ρ x.2 * ((ρ x.2)⁻¹ * x.1), x.2 * 1)
      simp
  continuous_toFun := (CosetSpace.continuous_mk _).comp (by fun_prop)
  continuous_invFun := CosetSpace.continuous_of_comp_mk _
    (((hρ.comp continuous_snd).inv).mul continuous_fst)

omit [IsTopologicalGroup B] in
@[simp] theorem CosetSpace.graphHomeomorph_apply (hρ : Continuous ρ) (a : A) :
    CosetSpace.graphHomeomorph hρ a = CosetSpace.mk _ (a, 1) := rfl

omit [IsTopologicalGroup A] [IsTopologicalGroup B] in
/-- The graph of a continuous homomorphism `ρ : B → A` is closed in `A × B`. -/
theorem isClosedEmbedding_prod_id [T2Space A] (hρ : Continuous ρ) :
    IsClosedEmbedding (ρ.prod (MonoidHom.id B)) :=
  IsClosedEmbedding.id.prodMk_of_continuous hρ

/-- **The Weil measure on the quotient by the graph of `ρ : B → A`**: for `μA × μB` and `μB` it is
the image of `μA` under `a ↦ [a, 1]`. -/
theorem isWeilMeasure_graph [LocallyCompactSpace A] [LocallyCompactSpace B] [T2Space A] [T2Space B]
    [SecondCountableTopology A] [SecondCountableTopology B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    (hρ : Continuous ρ) (μA : Measure A) [μA.IsHaarMeasure]
    (μB : Measure B) [μB.IsHaarMeasure] [μB.IsMulRightInvariant] :
    IsWeilMeasure (ρ.prod (MonoidHom.id B)) (μA.prod μB) μB
      (μA.map (CosetSpace.graphHomeomorph hρ)) := by
  have hemb := isClosedEmbedding_prod_id hρ
  refine isWeilMeasure_of_lintegral_eq hemb fun φ hφ _ _ => ?_
  have hf : Measurable fun x => ENNReal.ofReal (φ x) :=
    (ENNReal.continuous_ofReal.comp hφ).measurable
  rw [lintegral_map (measurable_lintegral_fibre hemb hf)
    (CosetSpace.graphHomeomorph hρ).continuous.measurable, lintegral_prod_symm' _ hf]
  simp_rw [CosetSpace.graphHomeomorph_apply,
    lintegral_fibre_out_mk (ρ.prod (MonoidHom.id B)) μB fun x => ENNReal.ofReal (φ x)]
  -- both sides are `∫_B ∫_A φ(ρ(b) a, b)`, by left invariance of `μA`
  have hc : Continuous fun p : B × A => ENNReal.ofReal (φ (ρ p.1 * p.2, p.1)) :=
    ENNReal.continuous_ofReal.comp (hφ.comp (by fun_prop))
  refine Eq.trans (lintegral_congr fun b => ?_)
    ((lintegral_lintegral_swap (μ := μB) (ν := μA)
      (f := fun b a => ENNReal.ofReal (φ (ρ b * a, b))) hc.aemeasurable).trans
        (lintegral_congr fun a => lintegral_congr fun b => ?_))
  · exact (lintegral_mul_left_eq_self (fun a => ENNReal.ofReal (φ (a, b))) (ρ b)).symm
  · simp

end GSpinGGP
