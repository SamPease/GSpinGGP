/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OpenProductHaar

/-!
# Checks of the formulas on an open product of two subgroups

When `H ∩ Q = 1`, `exists_setLIntegral_mul_eq` is the usual formula
`∫_{Q H} ψ(g) dg = c ∫_H ∫_Q ψ(q h) d_L q dh` (as on the big cell `P Ū`). When `H = G`,
`modularCharacter_inf_eq` applies to every closed subgroup `Q`, unimodular or not.
-/

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal Pointwise

namespace GSpinGGP

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Q H : Subgroup G)
    [LocallyCompactSpace ↥Q] [LocallyCompactSpace ↥H] [LocallyCompactSpace ↥(H ⊓ Q)]
    (hQ : IsClosed (Q : Set G)) (hH : IsClosed (H : Set G))
    [(haar : Measure G).IsMulRightInvariant] [(haar : Measure ↥H).IsMulRightInvariant]
    (hopen : IsOpen ((Q : Set G) * (H : Set G))) (hQH : H ⊓ Q = ⊥) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ ψ : G → ℝ≥0∞, Measurable ψ →
      ∫⁻ g in (Q : Set G) * (H : Set G), ψ g ∂haar =
        c * ∫⁻ h : ↥H, ∫⁻ q : ↥Q, ψ (q * h) ∂haar ∂haar := by
  obtain ⟨c, hc0, hct, hc⟩ := exists_setLIntegral_mul_eq Q H hQ hH
    (fun h => map_mul_right_eq_self haar (h : G)) hopen
  have hs : ∀ s : ↥(H ⊓ Q), s = 1 := fun s => Subtype.ext (Subgroup.mem_bot.1 (hQH ▸ s.2))
  have : Finite ↥(H ⊓ Q) := @Finite.of_subsingleton _ ⟨fun a b => (hs a).trans (hs b).symm⟩
  -- the mass `m` of the trivial group
  set m := (haar : Measure ↥(H ⊓ Q)).inv Set.univ
  have hm0 : m ≠ 0 := by
    rw [Ne, measure_univ_eq_zero, ← measure_univ_eq_zero, Measure.inv_apply, Set.inv_univ]
    exact (isOpen_univ.measure_pos _ Set.univ_nonempty).ne'
  have hmt : m ≠ ⊤ := by
    simp only [m, Measure.inv_apply, Set.inv_univ]
    exact (Set.finite_univ.isCompact.measure_lt_top).ne
  refine ⟨m⁻¹ * c, mul_ne_zero (ENNReal.inv_ne_zero.2 hmt) hc0,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hm0) hct, fun ψ hψ => ?_⟩
  have h := hc (fun p => ψ (p.1 * p.2)) (fun g => m * ψ g) (hψ.comp (by fun_prop)) fun q h => by
    have e : ∀ s : ↥(H ⊓ Q), ψ (((q * (⟨s, s.2.2⟩ : ↥Q)⁻¹ : ↥Q) : G) *
        ((⟨s, s.2.1⟩ * h : ↥H) : G)) = ψ (q * h) := fun s => by
      rw [hs s]; simp
    simp only [e, lintegral_const, m, mul_comm]
  rw [lintegral_const_mul _ hψ] at h
  rw [mul_assoc, ← h, ← mul_assoc, ENNReal.inv_mul_cancel hm0 hmt, one_mul]

/-- `H = G`: `Q` is any closed subgroup, in general not unimodular, and `H ∩ Q = Q`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Q : Subgroup G)
    [LocallyCompactSpace ↥Q] [LocallyCompactSpace ↥(⊤ : Subgroup G)]
    [LocallyCompactSpace ↥((⊤ : Subgroup G) ⊓ Q)] (hQ : IsClosed (Q : Set G))
    [(haar : Measure G).IsMulRightInvariant]
    [(haar : Measure ↥(⊤ : Subgroup G)).IsMulRightInvariant] (s : ↥((⊤ : Subgroup G) ⊓ Q)) :
    modularCharacter (⟨s, s.2.2⟩ : ↥Q) = modularCharacter s :=
  modularCharacter_inf_eq Q ⊤ hQ (by simp) (by
    rw [Subgroup.coe_top, Set.univ_mul_of_one_mem Q.one_mem]; exact isOpen_univ) s

end GSpinGGP
