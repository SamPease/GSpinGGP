/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieAlgebra

/-!
# Nilpotent Fourier transforms are Lie quasi-characters (BP, Astérisque 418, Prop 4.1.1(i))

R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary groups:
the Archimedean case*, Astérisque 418 (2020), §4.1, Proposition 4.1.1(i), second sentence, p. 74
(proof p. 75).

**Printed setting (§1.1, pp. 11–13; §1.6, pp. 29–30; §1.8, pp. 33–34; §4.1, pp. 73–74).**
Let `F` be a `p`-adic field (a finite extension of `ℚ_p`), and let `G` be a connected reductive
group over `F` with Lie algebra `𝔤` and adjoint action `(g, X) ↦ g X g⁻¹` (§1.1, pp. 11–12).
For semisimple `X ∈ 𝔤`, `Z_G(X) = G_X` is connected (§1.1, p. 13). Fix once and for all a
continuous nontrivial unitary additive character `ψ : F → S¹` and a `G(F)`-invariant nondegenerate
bilinear form `B` on `𝔤(F)` (§1.6, pp. 29–30). This fixes the autodual Haar measure on `𝔤(F)`, the
Fourier transform `f̂(Y) = ∫_{𝔤(F)} f(X) ψ(B(X, Y)) dX`, and for every nilpotent orbit
`O ∈ Nil(𝔤)` the natural autodual Kirillov symplectic measure on `O` and orbital integral
`J_O(f) = ∫_O f(X) dX` (§1.6, p. 30; §1.8, p. 33). By Harish-Chandra (§1.8, p. 34), for any
`O ∈ Nil(𝔤)` there exists a smooth function `ĵ(O, ·)` on `𝔤_reg(F)`, locally integrable on `𝔤(F)`,
such that `J_O(f̂) = ∫_{𝔤(F)} ĵ(O, X) f(X) dX` for all `f ∈ S(𝔤(F))`.

In §4.1 (pp. 73–74, "In this section we assume that `F` is `p`-adic"), a quasi-character on `𝔤(F)`
(`θ ∈ QC(𝔤(F))`) is a `G(F)`-invariant smooth function `θ : 𝔤_reg(F) → ℂ` such that for all
`X ∈ 𝔤_ss(F)` there exist a `G`-good open neighbourhood `ω_X ⊆ 𝔤_X(F)` of `X` and coefficients
`c_{θ,O}(X)` for all `O ∈ Nil(𝔤_X)` satisfying
`θ(Y) = ∑_{O ∈ Nil(𝔤_X)} c_{θ,O}(X) ĵ(O, Y)` for all `Y ∈ ω_{X,reg}`.

**Printed statement (Proposition 4.1.1(i), p. 74; proof p. 75).**
"Proposition 4.1.1. — (i) For all `X ∈ 𝔤_reg(F)`, `ĵ(X, .)` is a quasi-character on `𝔤(F)`. For
all `O ∈ Nil(𝔤)`, `ĵ(O, .)` is a quasi-character on `𝔤(F)`. For every irreducible admissible
representation `π` of `G(F)`, the character `θ_π` is a quasi-character on `G(F)`."
Proof (p. 75): "(i) The first part follows from Theorem 4.2 of [59] and the second from Theorem
16.2 of [32]." Here the Lie-algebra part (`ĵ(X, ·)` and `ĵ(O, ·)`) comes from J.-L. Waldspurger,
*Une formule intégrale reliée à la conjecture locale de Gross–Prasad*, Compos. Math. 146 (2010),
§4.2 Théorème, pp. 1194–1195 (citing Harish-Chandra, *Admissible invariant distributions on
reductive p-adic groups*, AMS ULS 16 (1999), Theorem 4.4, Theorem 5.11 and Corollary 6.10); the
group part (`θ_π`) is Harish-Chandra 1999, Theorem 16.2.

**Identifications between print and Lean.**
We specialize the second sentence of Proposition 4.1.1(i) to the connected reductive group
`G = GSpin(W) × GSpin(V)` of `d : GGPData F` over `p`-adic `F` (`PAdicField F`), with `G(F) = d.G`,
Lie algebra `𝔤(F) = d.lie`, fixed additive character `ψ`, and `G(F)`-invariant nondegenerate
symmetric bilinear form `B = d.bilin` (`bilin_conj`, `bilin_nondegenerate_lie`).
1. *Nilpotent orbits and `ĵ(O, ·)` on `𝔤`.* `NilOrbit d.G d.lie` is BP's `Nil(𝔤)`. The self-dual
   Haar measure on `d.lie` exists (`exists_isSelfDual`, `bilin_nondegenerate_lie`), and the orbit
   measure and `IsJHat` representative exist for every `O ∈ Nil(𝔤)`
   (`GGPData.exists_isOrbitMeasure_isJHat_lieGrpCentralizer` at `0`, from
   `hc_exists_isOrbitMeasure_isJHat` at `1`). Since `regularSetLie d.lie` is open, uniqueness of
   continuous representatives (`eqOn_of_isJHat`) identifies Lean's `jHat d.G d.lie d.bilin ψ O`
   with BP's `ĵ(O, ·)` at every point of `regularSetLie d.lie`. Values off `regularSetLie d.lie`
   are not read by `IsLieQuasiCharacter`.
2. *BP's `QC(𝔤(F))` implies Lean's `IsLieQuasiCharacter d.G d.lie d.bilin ψ`.*
   - Invariance on `regularSetLie d.lie` follows directly from BP's `G(F)`-invariance on `𝔤_reg(F)`.
   - Local expansion at every semisimple `X : ↥d.lie`: semisimplicity `IsSS` in the faithful
     Clifford representation `C(W) × C(V)` agrees with semisimplicity in `𝔤`;
     `lieGrpCentralizer d.G X = Z_G(X)(F) = G_X(F)` since `Z_G(X)` is connected for semisimple
     `X ∈ 𝔤` (BP §1.1, p. 13), so `NilOrbit (lieGrpCentralizer d.G X) (lieCentralizer d.lie X)` is
     BP's `Nil(𝔤_X)`, which is finite (giving `(Function.support c).Finite`). BP's `G`-good open
     neighbourhood `ω_X ⊆ 𝔤_X(F)` of `X` satisfies `ω_X ∩ 𝔤_{X,reg}(F) = ω_X ∩ 𝔤_reg(F)` (BP §3.2,
     p. 62) and contains `X + (ω ∩ 𝔤_X)` for some `ω ∈ 𝓝 (0 : d.ambient)` (shrunk via
     `exists_nhds_isRegularSS_add`). For each `O' ∈ Nil(𝔤_X)`, Lean's `jHat` on `(Z_G(X), 𝔤_X)`
     agrees with BP's `ĵ^{𝔤_X}(O', ·)` on `𝔤_{X,reg}` (by `exists_isSelfDual`,
     `restrictForm_lieCentralizer_nondegenerate` via `exists_commute_iff`, and
     `GGPData.exists_isOrbitMeasure_isJHat_lieGrpCentralizer`), and translation invariance
     `ĵ^{𝔤_X}(O', X + Y) = ĵ^{𝔤_X}(O', Y)` (`jHat_add_eq`: `X` is central in `𝔤_X` and orthogonal
     to its nilpotent elements under `d.bilin`) identifies BP's expansion at `X + Y` with Lean's
     `HasGermExpansionLie`.
   - Smoothness (local constancy) on `𝔤_reg(F)` is dropped, so the Lean conclusion is weaker than
     BP's statement.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **BP Astérisque 418, Proposition 4.1.1(i), second sentence** (p. 74; proof p. 75, via
Waldspurger 2010, §4.2 Théorème, pp. 1194–1195): for every nilpotent orbit `O ∈ Nil(𝔤)`, the
function `ĵ(O, ·)` is a quasi-character on `𝔤(F)`.

A *derived* axiom: BP's printed statement for connected reductive groups over a `p`-adic field,
specialized to `G = GSpin(W) × GSpin(V)` on its full Lie algebra `𝔤 = d.lie` for one fixed
additive character `ψ`; the identifications between BP's `ĵ(O, ·)` / `QC(𝔤(F))` and Lean's
`jHat` / `IsLieQuasiCharacter` are written out in the module docstring. Restriction to `𝔤⁰` and
independence of `ψ` are proved in `TraceFormula/LieJHatQC.lean`. -/
axiom bp_prop_4_1_1_i_jHat (d : GGPData F) (ψ : NontrivialAddChar F)
    (O : NilOrbit d.G d.lie) :
    IsLieQuasiCharacter d.G d.lie d.bilin ψ
      (fun Y => jHat d.G d.lie d.bilin ψ O (Y : d.ambient))

end GSpinGGP
