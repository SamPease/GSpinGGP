/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups

/-!
# Local expansions and germs depend only on values on the regular set

Let `G` be a subgroup of the units of a finite-dimensional algebra `A` over a `p`-adic field `F`,
`𝔤` a Lie subalgebra of `A`, and `x ∈ G` semisimple.  A local germ expansion of `θ : G → ℂ` at
`x` (`HasGermExpansion G 𝔤 b ψ θ x c`, Thesis §4.1.1; Beuzart-Plessis, Astérisque 418, §4.1, §4.5)
evaluates `θ` only at points `y = x e^X` with `X ∈ 𝔤_x` regular semisimple and close to `0`.  Such
points lie in any prescribed neighbourhood of `x` (`eventually_mul_expA_mem`) and are regular
semisimple in `G` (`exists_nhds_isRegularSS_mul_expA`).

Hence two functions agreeing on the regular set near `x` have the exact same local expansions at
`x` (`hasGermExpansion_congr_nhds_regularSet`) and therefore the same germs `c_{θ,O}(x)`
(`germ_congr_nhds_regularSet`), without any uniqueness assumption on the expansion.  Likewise,
two functions agreeing on the entire regular set are simultaneously quasi-characters
(`isQuasiCharacter_congr_regularSet_iff`).
-/

open Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A]
  [Module.Finite F A] [IsModuleTopology F A]

/-- **Local expansions at a semisimple point see only values on the regular set near `x`**
(Thesis §4.1.1; Beuzart-Plessis, Astérisque 418, §4.1): if `θ₁` and `θ₂` agree on `regularSet G 𝔤`
in a neighbourhood of a semisimple `x ∈ G`, they have the same local expansions at `x`. -/
theorem hasGermExpansion_congr_nhds_regularSet {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {θ₁ θ₂ : ↥G → ℂ} {x : ↥G}
    (hx : IsSS F ((x : Aˣ) : A))
    (heq : ∀ᶠ y in 𝓝 x, y ∈ regularSet G 𝔤 → θ₁ y = θ₂ y)
    {c : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 ((x : Aˣ) : A)) → ℂ} :
    HasGermExpansion G 𝔤 b ψ θ₁ x c ↔ HasGermExpansion G 𝔤 b ψ θ₂ x c := by
  sorry

/-- **Germs at a semisimple point see only values on the regular set near `x`** (Thesis §4.1.1,
§4.2; Beuzart-Plessis, Astérisque 418, §4.1, §4.5): if `θ₁` and `θ₂` agree on `regularSet G 𝔤` in
a neighbourhood of a semisimple `x ∈ G`, then `c_{θ₁,O}(x) = c_{θ₂,O}(x)` for every nilpotent
orbit `O` of `𝔤_x`, without invoking uniqueness of germs. -/
theorem germ_congr_nhds_regularSet {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {θ₁ θ₂ : ↥G → ℂ} {x : ↥G}
    (hx : IsSS F ((x : Aˣ) : A))
    (heq : ∀ᶠ y in 𝓝 x, y ∈ regularSet G 𝔤 → θ₁ y = θ₂ y)
    (O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 ((x : Aˣ) : A))) :
    germ G 𝔤 b ψ θ₁ x O = germ G 𝔤 b ψ θ₂ x O := by
  sorry

/-- **Being a quasi-character depends only on values on the regular set** (Thesis §4.1.1;
Beuzart-Plessis, Astérisque 418, §4.1): for `(G, 𝔤)` whose regular set is conjugation-invariant,
two functions agreeing on `regularSet G 𝔤` are simultaneously quasi-characters. -/
theorem isQuasiCharacter_congr_regularSet_iff {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {θ₁ θ₂ : ↥G → ℂ}
    (hconj : ∀ g y : ↥G, y ∈ regularSet G 𝔤 → g * y * g⁻¹ ∈ regularSet G 𝔤)
    (heq : Set.EqOn θ₁ θ₂ (regularSet G 𝔤)) :
    IsQuasiCharacter G 𝔤 b ψ θ₁ ↔ IsQuasiCharacter G 𝔤 b ψ θ₂ := by
  sorry

end GSpinGGP
