/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FixCentralizerProduct
import GSpinGGP.TraceFormula.InvariantSets

/-!
# Neighbourhoods of a semisimple point of `G(F)`

* `exists_nhds_isRegularSS_lieCentralizer_of_mul_expA`: for `g` semisimple and `Y ∈ 𝔤_g` small,
  `g e^Y` regular in `G` forces `Y` regular in `𝔤_g`.
* `exists_isInvariantClopen_forall_eq_AG_mul_conj_mul_expA`: an invariant clopen neighbourhood of a
  semisimple `g` made of the `a · k (g e^Y) k⁻¹`, `a ∈ A_G(F)`, `Y ∈ 𝔤_g` small
  (`waldspurger_goodNbhd`, `isInvariantClopen_AG_mul`).
-/

noncomputable section

open Filter Topology
open scoped Pointwise

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Regularity near a semisimple point -/

/-- **Regularity of `g e^Y` in `G` gives regularity of `Y` in `𝔤_g`**, for `g` semisimple and
`Y ∈ 𝔤_g` near `0`: `e^Y = g⁻¹ (g e^Y)` is a product of commuting semisimple elements, hence
semisimple, so `Y` is (`exists_nhds_isSS_of_isSS_expA`); and `(𝔤_g)_Y ⊆ 𝔤_{g e^Y}` is abelian. -/
theorem exists_nhds_isRegularSS_lieCentralizer_of_mul_expA (d : GGPData F) (g : ↥d.G)
    (hss : IsSS F ((g : d.ambientˣ) : d.ambient)) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ Y ∈ ω₀,
      Y ∈ lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) →
      ∀ g' : ↥d.G, ((g' : d.ambientˣ) : d.ambient) = ((g : d.ambientˣ) : d.ambient) * expA F Y →
        g' ∈ regularSet d.G d.lie →
        IsRegularSS (lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient)) Y := by
  obtain ⟨ω₀, hω₀, hss₀⟩ := exists_nhds_isSS_of_isSS_expA F (A := d.ambient)
  refine ⟨ω₀, hω₀, fun Y hYω hYc g' hg' hreg => ?_⟩
  obtain ⟨-, hgY⟩ := mem_lieCentralizer.mp hYc
  have hgeY : Commute ((g : d.ambientˣ) : d.ambient) (expA F Y) :=
    commute_expA_of_commute hgY
  -- `e^Y = g⁻¹ · g'` is semisimple
  have heY : IsSS F (expA F Y) := by
    have hc : Commute (((g : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)
        (((g : d.ambientˣ) : d.ambient) * expA F Y) :=
      ((Commute.refl _).mul_right hgeY).units_inv_left
    have := isSS_mul_of_commute hc (isSS_coe_inv hss) (hg' ▸ hreg.1)
    rwa [← mul_assoc, Units.inv_mul, one_mul] at this
  refine ⟨hss₀ Y hYω heY, ?_⟩
  -- `(𝔤_g)_Y ⊆ 𝔤_{g'}`, which is abelian
  have hsub : ∀ Z ∈ lieCentralizer (lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient)) Y,
      Z ∈ lieCentralizer d.lie ((g' : d.ambientˣ) : d.ambient) := by
    intro Z hZ
    obtain ⟨hZg, hZY⟩ := mem_lieCentralizer.mp hZ
    obtain ⟨hZl, hgZ⟩ := mem_lieCentralizer.mp hZg
    have hcz : Commute Z (expA F Y) := commute_expA_of_commute (Commute.symm hZY)
    refine mem_lieCentralizer.mpr ⟨hZl, ?_⟩
    rw [hg', mul_assoc, ← hcz.eq, ← mul_assoc, hgZ, mul_assoc]
  refine ⟨fun a b => Subtype.ext ?_⟩
  have := congrArg Subtype.val
    (hreg.2.trivial (⟨a, hsub a a.property⟩ : ↥(lieCentralizer d.lie _)) ⟨b, hsub b b.property⟩)
  exact this

/-! ## 2. Invariant clopen neighbourhoods of a semisimple point -/

/-- **An invariant clopen neighbourhood of a semisimple `x` made of the `a · k (x e^Y) k⁻¹`**,
`a ∈ A_G(F)`, `k ∈ G(F)`, `Y ∈ ω₀ ∩ 𝔤_x` (`waldspurger_goodNbhd`: its `G`-domain `Ω ∋ x` is
compact modulo conjugation, so `A_G(F) · Ω` is an invariant clopen set,
`isInvariantClopen_AG_mul`). -/
theorem exists_isInvariantClopen_forall_eq_AG_mul_conj_mul_expA (d : GGPData F) (x : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) {ω₀ : Set d.ambient}
    (hω₀ : ω₀ ∈ 𝓝 (0 : d.ambient)) :
    ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ x ∈ Ω ∧ ∀ r ∈ Ω, ∃ a : ↥d.G, a ∈ d.AG ∧
      ∃ k z : ↥d.G, z * x = x * z ∧ r = a * (k * (x * z) * k⁻¹) ∧
        ∃ Y ∈ ω₀, Y ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient) ∧
          ((z : d.ambientˣ) : d.ambient) = expA F Y := by
  obtain ⟨Ω, hΩo, hΩc, hΩinv, ⟨K, hK, hKsub⟩, hxΩ, hdec⟩ :=
    exists_isOpen_isClosed_forall_eq_conj_mul_expA d x hx hω₀
  refine ⟨(d.AG : Set ↥d.G) * Ω, d.isInvariantClopen_AG_mul hΩo hΩc hΩinv hK hKsub,
    ⟨1, d.AG.one_mem, x, hxΩ, one_mul x⟩, fun r hr => ?_⟩
  obtain ⟨a, ha, w, hw, rfl⟩ := hr
  obtain ⟨k, z, hzx, rfl, Y, hY, hYx, hz⟩ := hdec w hw
  exact ⟨a, ha, k, z, hzx, rfl, Y, hY, hYx, hz⟩

end GGPData

end GSpinGGP
