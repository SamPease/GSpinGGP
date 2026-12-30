/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.Representations
import TauCeti.RepresentationTheory.Continuous.Char.Twist

/-!
# Twisting a unitary representation by a continuous unitary character

For unitary representations on Hilbert spaces (`UnitaryRep`) and continuous unitary characters
`χ : G →ₜ* Circle`, `UnitaryRep.twist π χ` builds the twisted unitary representation on the same
space using Tau Ceti's `ContRepresentation.charTwist` and `ContRepresentation.IsUnitary.charTwist`
(Beuzart-Plessis, Astérisque 418, §2.2: "`π_λ` acts on the same space as `π` and
`π_λ(g) = e^{λ(H_G(g))} π(g)`"; Thesis §3.1.2).

## Main definitions

* `UnitaryRep.twist π χ`: the twist of a unitary representation by a continuous unitary character.

## Main results

* `UnitaryRep.isEquivalent_twist_one`, `UnitaryRep.isEquivalent_twist_twist`,
  `UnitaryRep.IsEquivalent.twist`: the twists are an action of the character group on unitary
  equivalence classes.
* `UnitaryRep.isIrreducible_twist_iff`: the twist is irreducible iff `π` is (same closed invariant
  subspaces).
* `WeaklyContainedIn.twist_leftRegular`: weak containment in the left regular representation is
  preserved by unitary twists.
-/

open scoped InnerProductSpace

namespace GSpinGGP

universe u

namespace UnitaryRep

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **The twist `π ⊗ χ` of a unitary representation by a continuous unitary character**
(Beuzart-Plessis, Astérisque 418, §2.2, p. 40; Thesis §3.1.2): the same Hilbert space, with
`(π ⊗ χ)(g) = χ(g) π(g)`. -/
noncomputable def twist (π : UnitaryRep G) (χ : G →ₜ* Circle) : UnitaryRep G where
  H := π.H
  toContRepresentation :=
    π.toContRepresentation.charTwist (Circle.toUnits.comp (χ : G →* Circle))
  isUnitary := π.isUnitary.charTwist fun g => Circle.norm_coe (χ g)
  strongCont v :=
    (continuous_subtypeVal.comp χ.continuous).smul (π.strongCont v)

theorem twist_ρ_apply (π : UnitaryRep G) (χ : G →ₜ* Circle) (g : G) (v : π.H) :
    (π.twist χ).ρ g v = ((χ g : Circle) : ℂ) • π.ρ g v :=
  rfl

/-- **Twisting by the trivial character changes nothing** (up to the identity equivalence). -/
theorem isEquivalent_twist_one (π : UnitaryRep G) : (π.twist 1).IsEquivalent π :=
  ⟨LinearIsometryEquiv.refl ℂ π.H, fun g v => by
    change (((1 : Circle) : ℂ) • π.ρ g v) = π.ρ g v
    rw [Circle.coe_one, one_smul]⟩

/-- **Twisting twice multiplies the characters.** -/
theorem isEquivalent_twist_twist (π : UnitaryRep G) (χ ψ : G →ₜ* Circle) :
    ((π.twist χ).twist ψ).IsEquivalent (π.twist (χ * ψ)) :=
  ⟨LinearIsometryEquiv.refl ℂ π.H, fun g v => by
    change ((ψ g : Circle) : ℂ) • ((χ g : Circle) : ℂ) • π.ρ g v =
      (((χ * ψ) g : Circle) : ℂ) • π.ρ g v
    rw [smul_smul, ContinuousMonoidHom.mul_apply, Circle.coe_mul, mul_comm]⟩

/-- **Twisting respects unitary equivalence.** -/
theorem IsEquivalent.twist {π π' : UnitaryRep G} (h : π.IsEquivalent π') (χ : G →ₜ* Circle) :
    (π.twist χ).IsEquivalent (π'.twist χ) := by
  obtain ⟨U, hU⟩ := h
  exact ⟨U, fun g v => by
    change U (((χ g : Circle) : ℂ) • π.ρ g v) = ((χ g : Circle) : ℂ) • π'.ρ g (U v)
    rw [map_smul]
    exact congrArg (((χ g : Circle) : ℂ) • ·) (hU g v)⟩

/-- **The twist of `π` is irreducible iff `π` is**: a subspace is stable under `χ(g) π(g)` iff it
is stable under `π(g)`, since `χ(g) ≠ 0`. -/
theorem isIrreducible_twist_iff (π : UnitaryRep G) (χ : G →ₜ* Circle) :
    (π.twist χ).IsIrreducible ↔ π.IsIrreducible := by
  have key : ∀ W : Submodule ℂ π.H,
      (∀ g, ∀ v ∈ W, (π.twist χ).ρ g v ∈ W) ↔ (∀ g, ∀ v ∈ W, π.ρ g v ∈ W) := by
    intro W
    refine ⟨fun h g v hv => ?_, fun h g v hv => ?_⟩
    · exact Representation.apply_mem_of_charTwist_apply_mem
        (χ := Circle.toUnits.comp (χ : G →* Circle))
        (ρ := π.toContRepresentation.toRepresentation) (fun g _ hv => h g _ hv) g hv
    · exact Representation.charTwist_apply_mem_of_apply_mem
        (χ := Circle.toUnits.comp (χ : G →* Circle))
        (ρ := π.toContRepresentation.toRepresentation) (fun g _ hv => h g _ hv) g hv
  unfold IsIrreducible
  exact and_congr Iff.rfl (forall_congr' fun W => forall_congr' fun _ => imp_congr_left (key W))

end UnitaryRep

section TwistLeftRegular

open MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Weak containment in the regular representation is stable under a unitary twist**: multiply
the approximating `L²` functions by `x ↦ χ(x)⁻¹`. -/
theorem WeaklyContainedIn.twist_leftRegular {π : UnitaryRep G}
    (h : WeaklyContainedIn π (leftRegular G)) (χ : G →ₜ* Circle) :
    WeaklyContainedIn (π.twist χ) (leftRegular G) := by
  intro v K hK ε hε
  obtain ⟨n, w, hw⟩ := h v K hK ε hε
  have hmem : ∀ f : Lp ℂ 2 (Measure.haar : Measure G),
      MemLp (fun x : G => (χ x⁻¹ : ℂ) * f x) 2 Measure.haar := fun f =>
    (Lp.memLp f).mono (((continuous_subtypeVal.comp
      (χ.continuous.comp continuous_inv)).aestronglyMeasurable).mul (Lp.aestronglyMeasurable f))
      (.of_forall fun x => by simp)
  let tw : Lp ℂ 2 (Measure.haar : Measure G) → Lp ℂ 2 (Measure.haar : Measure G) :=
    fun f => (hmem f).toLp
  have key : ∀ (g : G) (f : Lp ℂ 2 (Measure.haar : Measure G)),
      ⟪(Measure.haar : Measure G).leftRegular ℂ ℂ 2 g (tw f), tw f⟫_ℂ =
        (starRingEnd ℂ) (χ g : ℂ) * ⟪(Measure.haar : Measure G).leftRegular ℂ ℂ 2 g f, f⟫_ℂ := by
    intro g f
    rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
    have h1 := (hmem f).coeFn_toLp
    refine integral_congr_ae ?_
    filter_upwards [h1, Measure.coeFn_leftRegular (Measure.haar : Measure G) (𝕜 := ℂ) (E := ℂ) 2 g
        (tw f), Measure.coeFn_leftRegular (Measure.haar : Measure G) (𝕜 := ℂ) (E := ℂ) 2 g f,
      (measurePreserving_mul_left (Measure.haar : Measure G) g⁻¹).quasiMeasurePreserving.ae h1]
      with x hx1 hx2 hx3 hx4
    have hx1' : (tw f) x = (χ x⁻¹ : ℂ) * f x := hx1
    have hx4' : (tw f) (g⁻¹ * x) = (χ (g⁻¹ * x)⁻¹ : ℂ) * f (g⁻¹ * x) := hx4
    rw [hx2, hx3, hx4', hx1']
    have h2 : (χ x : ℂ) * (starRingEnd ℂ) (χ x : ℂ) = 1 := by
      rw [mul_comm, Complex.conj_mul', Circle.norm_coe]; norm_num
    simp only [RCLike.inner_apply, mul_inv_rev, inv_inv, map_mul, Circle.coe_mul, map_inv,
      Circle.coe_inv_eq_conj, Complex.conj_conj]
    linear_combination ((starRingEnd ℂ) (χ g : ℂ) * f x * (starRingEnd ℂ) (f (g⁻¹ * x))) * h2
  refine ⟨n, fun i => tw (w i), fun g hg => ?_⟩
  have hl : ⟪(π.twist χ).ρ g v, v⟫_ℂ = (starRingEnd ℂ) (χ g : ℂ) * ⟪π.ρ g v, v⟫_ℂ :=
    inner_smul_left _ _ _
  have hr : ∀ i, ⟪(leftRegular G).ρ g (tw (w i)), tw (w i)⟫_ℂ =
      (starRingEnd ℂ) (χ g : ℂ) * ⟪(leftRegular G).ρ g (w i), w i⟫_ℂ := fun i => key g (w i)
  rw [hl, Finset.sum_congr rfl fun i _ => hr i, ← Finset.mul_sum, ← mul_sub, norm_mul,
    Complex.norm_conj, Circle.norm_coe, one_mul]
  exact hw g hg

end TwistLeftRegular

end GSpinGGP
