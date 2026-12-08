/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FixCentralizerProduct
import GSpinGGP.TraceFormula.JHatIdealSumFactor

/-!
# The product formula for `ĵ` at `g = fixEmbed(h') · diag u`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `d' = d.restrictFix x hx`,
`h' ∈ G'(F)` semisimple, `u ∈ T_x` semisimple with `W'_u = W'_x` and `G_g ⊆ G_x` for
`g = fixEmbed(h') · diag u`. By `isIdealSum_fixAmb`, `𝔤_g = 𝔪₁ ⊕ 𝔪₂` with `𝔪₁ = Φ(𝔤'_{h'})` and
`𝔪₂ = lieOrthFixAmb`. Then

  `ĵ^{𝔤_g}(O₁ + O₂, Y₁ + Y₂) = ĵ^{𝔪₁}(O₁, Y₁) · ĵ^{𝔪₂}(O₂, Y₂)`

for `Y₁ ∈ 𝔪₁`, `Y₂ ∈ 𝔪₂` with `Y₁ + Y₂` regular semisimple in `𝔤_g` (`jHat_fixAmb_product`), and
every nilpotent orbit of `𝔤_g` is such a sum `O₁ + O₂` (`IsIdealSum.nilOrbitEquiv`). The `u` need
not be regular in its torus. (Thesis §12.1; Beuzart-Plessis, Astérisque 418, §11.2: at a point of
the descended group the centralizer is a product and `ĵ` is a product.)

The theorem takes the `IsIdealSum` structure `hI` as an argument (any proof of it, e.g.
`isIdealSum_fixAmb`), so that the orbit `hI.nilOrbitEquiv (O₁, O₂)` in the statement is elaborated
against an abstract proof; the inputs of `IsIdealSum.jHat_sumEquiv_of_forall` are the separate
lemmas of `FixCentralizerProduct`.
-/

noncomputable section

open CliffordAlgebra Topology

namespace GSpinGGP

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

/-- **The product formula for `ĵ` on the centralizer of `g = fixEmbed(h') · diag u`**: for
`Y₁ ∈ Φ(𝔤'_{h'})`, `Y₂ ∈ 𝔪₂` with `Y₁ + Y₂` regular semisimple in `𝔤_g`,
`ĵ^{𝔤_g}(O₁ + O₂, Y₁ + Y₂) = ĵ^{𝔪₁}(O₁, Y₁) ĵ^{𝔪₂}(O₂, Y₂)`
(`IsIdealSum.jHat_sumEquiv_of_forall`; the representatives on `𝔤_g` come from
`hc_exists_isOrbitMeasure_isJHat`, the other inputs from `forall_bilin_orth_fixAmb`,
`restrictForm_lieCentralizer_nondegenerate`, `eventually_conj_eq_orbitMap_lieCentralizer`,
`forall_isSS_comp_fixAmb`, `isOpen_setOf_isRegularSS_lieCentralizer`). -/
theorem jHat_fixAmb_product (ψ : NontrivialAddChar F) (h' : ↥(d').G) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x)
    (huss : IsSS F ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient))
    (hI : IsIdealSum (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient))
      (d.lieMapFixAmb hx h') (d.lieOrthFixAmb hx h' u))
    (O₁ : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
      (d.lieMapFixAmb hx h'))
    (O₂ : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
      (d.lieOrthFixAmb hx h' u))
    {Y₁ Y₂ : d.ambient} (hY₁ : Y₁ ∈ d.lieMapFixAmb hx h') (hY₂ : Y₂ ∈ d.lieOrthFixAmb hx h' u)
    (hreg : IsRegularSS (lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) (Y₁ + Y₂)) :
    jHat (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient))
        d.bilin ψ (hI.nilOrbitEquiv (O₁, O₂)) (Y₁ + Y₂) =
      jHat (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
          (d.lieMapFixAmb hx h') d.bilin ψ O₁ Y₁ *
        jHat (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
          (d.lieOrthFixAmb hx h' u) d.bilin ψ O₂ Y₂ := by
  have hgss := d.isSS_fixEmbed_mul_of_isSS hx h' hfu huss hss
  have hp : IsRegularSS (lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient))
      ((hI.sumEquiv (⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩) : _) : d.ambient) := by
    rw [hI.coe_sumEquiv_apply]; exact hreg
  exact hI.jHat_sumEquiv_of_forall (d.forall_bilin_orth_fixAmb hx h' u) d.bilin_lie_invariant
    (restrictForm_lieCentralizer_nondegenerate d _ hgss)
    (eventually_conj_eq_orbitMap_lieCentralizer d _)
    (d.forall_isSS_comp_fixAmb hx h' hu hfu hcent hss)
    (isOpen_setOf_isRegularSS_lieCentralizer d _ hgss)
    (fun O => hc_exists_isOrbitMeasure_isJHat d ψ _ hgss O) (⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩) hp

end GGPData

end GSpinGGP
