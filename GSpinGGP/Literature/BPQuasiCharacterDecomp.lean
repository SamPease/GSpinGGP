/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieQCScale

/-!
# Scaling decomposition of Lie quasi-characters (BP, Astérisque 418, Prop 4.6.1(i))

R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary groups:
the Archimedean case*, Astérisque 418 (2020), §4.6, Proposition 4.6.1(i), p. 97 (proof
pp. 98–99, the `p`-adic case first).

**Printed setting (§1.1, pp. 11–13; §1.6–1.8, pp. 29–34; §4.1, pp. 73–74; §4.5, p. 96; §4.6,
p. 97).** Let `F` be a `p`-adic field (a finite extension of `ℚ_p`) with normalized absolute value
`|·|`, and let `G` be a connected reductive group over `F` with Lie algebra `𝔤`, adjoint action
`(g, X) ↦ g X g⁻¹`, and `δ(G) = dim(G) − dim(T)` for a maximal torus `T` of `G` (§1.1, p. 12).
Fix a continuous nontrivial unitary additive character `ψ : F → S¹` and a `G(F)`-invariant
nondegenerate bilinear form `B` on `𝔤(F)` (§1.6, pp. 29–30). A quasi-character on `𝔤(F)`
(`θ ∈ QC(𝔤(F))`, §4.1, pp. 73–74) is a `G(F)`-invariant smooth function `θ : 𝔤_reg(F) → ℂ` such
that for every `X ∈ 𝔤_ss(F)` there exist a `G`-good open neighbourhood `ω_X ⊆ 𝔤_X(F)` of `X` and
coefficients `c_{θ,O}(X)` (`O ∈ Nil(𝔤_X)`) with `θ(Y) = ∑_{O ∈ Nil(𝔤_X)} c_{θ,O}(X) ĵ(O, Y)` for
all `Y ∈ ω_{X,reg}`. The subspace `QC_c(𝔤(F))` consists of the quasi-characters whose support in
`𝔤(F)` is compact modulo conjugation (§1.7, p. 32: closed, `L = 𝒦^{G(F)}` for a compact
`𝒦 ⊆ 𝔤(F)`). For `λ ∈ F^×`, `M_λ : QC_c(𝔤(F)) → QC_c(𝔤(F))` is given by
`M_λ θ = |λ|^{-δ(G)/2} θ_λ`, where `θ_λ(X) = θ(λ⁻¹ X)` for `X ∈ 𝔤_reg(F)` (§4.6, p. 97).
By homogeneity and linear independence of the `ĵ(O, ·)`, the regular coefficients `c_{θ,O}(0)` for
`O ∈ Nil_reg(𝔤)` are uniquely defined (§4.5, p. 96).

**Printed statement (Proposition 4.6.1(i), p. 97; proof pp. 98–99).**
"Let `λ ∈ F^×` be such that `|λ| ≠ 1`. Then, we have the following:
(i) For all `θ ∈ QC_c(𝔤(F))` (resp. `θ ∈ SQC(𝔤(F))`) such that `c_{θ,O}(0) = 0` for all
`O ∈ Nil_reg(𝔤)` and for any integer `d ≥ 1`, there exist `θ₁, θ₂ ∈ QC_c(𝔤(F))` (resp.
`θ₁, θ₂ ∈ SQC(𝔤(F))`) such that
* `θ = (M_λ − 1)^d θ₁ + θ₂`;
* `0 ∉ Supp(θ₂)`."

**Identifications between print and Lean.**
We apply Proposition 4.6.1(i) to the connected reductive group `G = GSpin(W) × GSpin(V)` of
`d : GGPData F` over `p`-adic `F` (`PAdicField F`), with `G(F) = d.G`, Lie algebra `𝔤(F) = d.lie`,
additive character `ψ`, and invariant nondegenerate bilinear form `B = d.bilin` (`bilin_conj`,
`bilin_nondegenerate_lie`).
1. *Quasi-characters (`IsLieQuasiCharacter d.G d.lie d.bilin ψ` ↔ BP's `QC(𝔤(F))`).*
   - Forward (for the input `θ`): semisimplicity `IsSS` in the faithful Clifford representation
     `C(W) × C(V)` agrees with semisimplicity in `𝔤`; `lieGrpCentralizer d.G X = Z_G(X)(F) =
     G_X(F)` since centralizers of semisimple Lie-algebra elements are connected (BP §1.1, p. 13);
     a Lean local expansion `θ(X + Y) = ∑_O c_O ĵ(O, Y)` for `Y ∈ 𝔤_{X,reg}` near `0` upgrades to
     BP's expansion on a `G`-good open neighbourhood `ω_X ⊆ 𝔤_X(F)` of `X` by saturation in the
     invariant topology: the set of `Y ∈ 𝔤_X(F)` whose semisimple part is `G_X(F)`-conjugate into
     `X + ω` is open and completely `G_X(F)`-invariant (BP §1.7) and contains a `G`-good open
     neighbourhood of `X` (BP §3.2, p. 62); on its regular part the expansion holds by
     `ĵ(O, X + Y) = ĵ(O, Y)` (`jHat_add_eq`), `G(F)`-invariance of `θ` and `G_X(F)`-invariance
     of `ĵ(O, ·)`; local constancy on
     `𝔤_reg(F)` follows from the expansion at regular `X` (where `Nil(𝔤_X) = {0}` and
     `ĵ(0, ·) = 1`). Values of `θ` off `regularSetLie d.lie` play no role.
   - Backward (for the outputs `θ₁, θ₂`): extend a BP quasi-character from `𝔤_reg(F)` to `↥d.lie`
     by `0` off `𝔤_reg(F)`. Conjugation invariance on `regularSetLie d.lie` is immediate. At any
     semisimple `X ∈ d.lie`, BP's `G`-good open neighbourhood `ω_X ⊆ 𝔤_X(F)` of `X` contains
     `X + (ω ∩ 𝔤_X)` for some `ω ∈ 𝓝 (0 : d.ambient)`, on which `X + Y` is regular in `𝔤` iff `Y`
     is regular in `𝔤_X` and `ĵ(O, X + Y) = ĵ(O, Y)`. That Lean's `jHat` coincides with BP's
     `ĵ(O, ·)` (rather than the default `0`) rests on existence of the self-dual measure on `𝔤_X`
     (`exists_isSelfDual`, `restrictForm_lieCentralizer_nondegenerate`) and of the orbit measure
     and `ĵ(O, ·)` for every nilpotent orbit of `𝔤_X`
     (`GGPData.exists_isOrbitMeasure_isJHat_lieGrpCentralizer`: `hc_exists_isOrbitMeasure_isJHat`
     transported from `G_g` to `Z_G(X)` via `exists_commute_iff`).
2. *Compact support modulo conjugation (`HasCompactSupportModConj d.G d.lie` ↔ BP's `QC_c(𝔤(F))`).*
   If `{X ∈ 𝔤_reg(F) : θ(X) ≠ 0} ⊆ C^{G(F)}` with `C ⊆ 𝔤(F)` compact, then the image `π(C)` under
   the continuous projection `π : 𝔤(F) → Γ(𝔤)` is compact in the Hausdorff space `Γ(𝔤)` (BP §1.7,
   p. 31), hence closed; so `π⁻¹(π(C))` is closed and completely invariant, with compact
   intersection with every `t(F)` (the maps `Γ(T) → Γ(G)` are proper, BP §1.7, p. 31), hence
   compact modulo conjugation (BP §1.7, p. 32). `Supp(θ) = cl{X ∈ 𝔤_reg(F) : θ(X) ≠ 0}` is a closed
   invariant subset of `π⁻¹(π(C))`, hence also compact modulo conjugation. Conversely, if
   `Supp(θ) = 𝒦^{G(F)}` for a compact `𝒦 ⊆ 𝔤(F)`, then `C = 𝒦` witnesses
   `HasCompactSupportModConj d.G d.lie θ`.
3. *Regular nilpotent orbits and germs at `0`.* `lieGrpCentralizer d.G 0 = d.G` and
   `lieCentralizer d.lie 0 = d.lie`, and `lieRank d.lie` is the rank of `G` (`GGP/Germs.lean`),
   so `NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lie 0)` is BP's `Nil_reg(𝔤)`. Only one
   direction is used: a local expansion `e` of `θ` at `0` with `e O = 0` for all `O ∈ Nil_reg(𝔤)`
   certifies BP's condition `c_{θ,O}(0) = 0` for all `O ∈ Nil_reg(𝔤)`, because on `𝔤_reg(F)`
   Lean's `jHat(O, ·)` is BP's `ĵ(O, ·)` or `0`, so near `0` the function `θ` is a combination of
   BP's `ĵ(O, ·)` with `O ∉ Nil_reg(𝔤)`, and BP's `ĵ(O, ·)` are linearly independent near `0`
   (BP §4.5, p. 96).
4. *Scaling operator.* `lieDelta d.lie = dim 𝔤 − rank 𝔤 = δ(G)` and `absF` is the normalized
   absolute value on `F`, so `lieScale c` is BP's `M_c`, and `(fun φ => lieScale c φ - φ)^[k]` is
   `(M_c − 1)^k`. Since `c ≠ 0` preserves `regularSetLie d.lie`, its values on `regularSetLie d.lie`
   depend only on values of `θ₁` on `regularSetLie d.lie`.
5. *Equality and vanishing near `0`.* BP defines quasi-characters as functions on `𝔤_reg(F)`, so
   `θ = (M_c − 1)^k θ₁ + θ₂` is pointwise equality on `IsRegularSS d.lie`. Likewise
   `0 ∉ Supp(θ₂)` means `0` has an open neighbourhood disjoint from
   `{X ∈ 𝔤_reg(F) : θ₂(X) ≠ 0}`, i.e. `∃ U ∈ 𝓝 0, ∀ X ∈ U, IsRegularSS d.lie X → θ₂ X = 0`.
-/

open Topology

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **BP Astérisque 418, Proposition 4.6.1(i)** (p. 97; proof pp. 98–99): for `λ ∈ F^×` with
`|λ| ≠ 1`, `k ≥ 1`, and `θ ∈ QC_c(𝔤(F))` whose regular nilpotent germs at `0` vanish, there exist
`θ₁, θ₂ ∈ QC_c(𝔤(F))` with `θ = (M_λ − 1)^k θ₁ + θ₂` on `𝔤_reg(F)` and `0 ∉ Supp(θ₂)`.

A *derived* axiom: BP's printed statement for connected reductive groups over a `p`-adic field,
specialized to `G = GSpin(W) × GSpin(V)` on its Lie algebra `𝔤 = d.lie` for a fixed additive
character `ψ`; the identifications between BP's `QC_c(𝔤(F))` and Lean's `IsLieQuasiCharacter` /
`HasCompactSupportModConj` are checked in the module docstring. -/
axiom bp_prop_4_6_1_i (d : GGPData F) (ψ : NontrivialAddChar F)
    {c : F} (hc : c ≠ 0) (habs : absF c ≠ 1) {k : ℕ} (hk : 1 ≤ k)
    {θ : ↥d.lie → ℂ} (hθ : IsLieQuasiCharacter d.G d.lie d.bilin ψ θ)
    (hsupp : HasCompactSupportModConj d.G d.lie θ)
    {e : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lie 0) → ℂ}
    (he : HasGermExpansionLie d.G d.lie d.bilin ψ θ 0 e)
    (h0 : ∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lie 0), e O = 0) :
    ∃ θ₁ θ₂ : ↥d.lie → ℂ,
      IsLieQuasiCharacter d.G d.lie d.bilin ψ θ₁ ∧ HasCompactSupportModConj d.G d.lie θ₁ ∧
      IsLieQuasiCharacter d.G d.lie d.bilin ψ θ₂ ∧ HasCompactSupportModConj d.G d.lie θ₂ ∧
      (∀ X : ↥d.lie, IsRegularSS d.lie (X : d.ambient) →
        θ X = ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ₁) X + θ₂ X) ∧
      ∃ U ∈ 𝓝 (0 : ↥d.lie), ∀ X ∈ U, IsRegularSS d.lie (X : d.ambient) → θ₂ X = 0

end GSpinGGP
