/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.HarishChandra
import GSpinGGP.TraceFormula.LieAlgebra

/-!
# Local boundedness of quasi-characters (cited: Beuzart-Plessis, Astérisque 418, Prop 4.1.1(ii))

R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary groups:
the Archimedean case*, Astérisque 418 (2020) (arXiv:1506.01452). Setting: `F` a local field of
characteristic `0`, `G` a connected reductive group over `F` (Chapter 1); §4.1 is the `p`-adic case.
We apply it to `G = GSpin(W) × GSpin(V)` (and its inner forms `d.twist τ`, which are again of this
form), `G(F) = d.G`, `𝔤 = d.lie`.

**BP's definition (§4.1, Astérisque p. 74; arXiv p. 81).** For `Ω ⊆ G(F)` completely
`G(F)`-invariant and open, a quasi-character on `Ω` is a `G(F)`-invariant smooth function
`θ : Ω_reg → ℂ` such that for all `x ∈ Ω_ss` there are a `G_x`-excellent open neighbourhood `ω_x`
of `0` in `𝔤_x(F)` and coefficients `c_{θ,O}(x)`, `O ∈ Nil(𝔤_x)`, with
`θ(x e^Y) = ∑_{O ∈ Nil(𝔤_x)} c_{θ,O}(x) ĵ(O, Y)` for all `Y ∈ ω_{x,reg}`.

**Lean's `IsQuasiCharacter d.G d.lie d.bilin ψ θ` (with `Ω = G(F)`) gives such a `θ|_{G_reg}`.**
* Invariance: required on `G_reg(F)` in both. Only the values on `G_reg(F)` enter the conclusion
  below, so the values of the Lean `θ` off `G_reg(F)` play no role.
* Expansion: Lean asks for it at every semisimple `x` (`IsSS`, semisimplicity in the faithful
  representation on `C(W) × C(V)`), for `Y` in some neighbourhood `ω` of `0`, `Y ∈ 𝔤_x`, `Y` regular
  in `𝔤_x`, with finitely many nonzero coefficients (BP's `Nil(𝔤_x)` is finite). BP's condition
  follows. Shrink `ω` first so that, for `Y' ∈ ω ∩ 𝔤_x`, `Z_G(x e^{Y'}) ⊆ G_x` (BP §3.2, `G`-good
  neighbourhoods; Harish-Chandra descent), hence `x e^{Y'}` is regular in `G` iff `Y'` is regular
  in `𝔤_x` (and `e` is the exponential there). Let `V ⊆ 𝔤_x(F)` be the set of `Y` whose
  semisimple part is `G_x(F)`-conjugate to a semisimple element of `ω ∩ 𝔤_x`. The
  `G_x(F)`-saturation of `ω ∩ 𝔤_{x,ss}` is open in `𝔤_{x,ss}` (a union of conjugates of an open
  set), so `V` is the preimage of an open subset of `Γ(𝔤_x)`, i.e. open for the invariant topology
  (BP §1.7, p. 31), and it contains `0`. The `G_x`-excellent open sets containing `0` form a
  basis of neighbourhoods of `0` for that topology (BP §3.3, p. 66), so there is one, `ω_x ⊆
  V`. A `Y ∈ ω_{x,reg}` is semisimple, so `Y = g Y' g⁻¹` with `g ∈ G_x(F)`, `Y' ∈ ω ∩ 𝔤_x` regular
  in `𝔤_x`; then `x e^{Y'}` and its conjugate `x e^Y` lie in `G_reg(F)`, and as `θ` is invariant
  there and `ĵ(O, ·)` is `G_x(F)`-invariant, `θ(x e^Y) = θ(x e^{Y'}) = ∑ c_O ĵ(O, Y') = ∑ c_O ĵ(O,
  Y)`. The orbits `Nil(𝔤_x)` are those of `Z_G(x)(F)` in Lean and of `G_x(F)` in BP; they agree,
  `Z_G(x)` being connected for `GSpin` (Steinberg: the derived group is simply connected).
* Smoothness: at regular `x`, `Nil(𝔤_x) = {0}` and `ĵ(0, ·) = 1`, so the Lean expansion makes `θ`
  constant on `x e^{ω ∩ 𝔤_x}`. The `G(F)`-conjugates of this set fill a neighbourhood of `x`
  (conjugation `G(F) × x e^{ω ∩ 𝔤_x} → G(F)` is open at `(1, x)`, BP §3.2, `G`-good open sets),
  so invariance spreads the constant value: `θ` is locally constant on `G_reg(F)`.
* `ĵ`: on `𝔤_{x,reg}` the Lean `jHat` is BP's `ĵ(O, ·)` when the measure `orbitMeasure` exists
  (then it is the Kirillov-normalized measure on `O`), and `0` otherwise: the self-dual measure on
  `𝔤_x(F)` exists (`exists_isSelfDual`; `b` is nondegenerate on `𝔤_x` by
  `restrictForm_lieCentralizer_nondegenerate`, GGP/Germs), so a representative continuous on the
  open set `𝔤_{x,reg}` is determined there. A zero `jHat` only removes terms from the expansion, so
  the Lean class is contained in BP's in either case. The normalization of `ĵ` (choice of `b`, `ψ`)
  rescales the `ĵ(O, ·)` and does not affect the class.

**The Lie-algebra half** (`bp_sqrt_weylDiscLie_mul_locallyBounded`). BP's definition
(§4.1, pp. 73–74):
for `ω ⊆ 𝔤(F)` completely `G(F)`-invariant and open, a quasi-character on `ω` is a `G(F)`-invariant
smooth function `θ : ω_reg → ℂ` such that for all `X ∈ ω_ss` there are a `G`-good open
neighbourhood `ω_X ⊆ 𝔤_X(F)` of `X` with `ω_X^G ⊆ ω` and coefficients `c_{θ,O}(X)`,
`O ∈ Nil(𝔤_X)`, with `θ(Y) = ∑_{O ∈ Nil(𝔤_X)} c_{θ,O}(X) ĵ(O, Y)` for all `Y ∈ ω_{X,reg}`.
We apply it with `ω = 𝔤(F)`, `G = GSpin(W) × GSpin(V)` as above, `𝔤 = d.lie`, and BP's fixed
choices (§1.6, p. 29: "We fix once and for all a (unitary) continuous non-trivial additive character
ψ", "Fix a G(F)-invariant nondegenerate bilinear form B on g(F)") taken to be our `ψ` and
`B = d.bilin` (`G`-invariant, `bilin_conj`; nondegenerate on `𝔤`, `bilin_nondegenerate_lie`;
symmetric, a trace form). BP's results hold for every such choice, so no comparison of
normalizations is needed; `ψ` is the one in the hypothesis.

The Lean statement is about functions on `𝔤⁰ = so(W) ⊕ so(V)` (`d.lieZero`), with
`𝔤 = 𝔷 ⊕ 𝔤⁰`, `𝔷 = F(1,0) ⊕ F(0,1)` central (`lie_eq_center_sup_lie0`,
`disjoint_lieCenter_lie0`) and `𝔷 ⊥ 𝔤⁰` for `B` (`bilin_lie0_lieCenter`). Given a Lean
quasi-character `θ` on `𝔤⁰` (`IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ`), let
`θ̃(z + X) = θ(X)` (`z ∈ 𝔷`, `X ∈ 𝔤⁰`) on `𝔤(F)`. **`θ̃|_{𝔤_reg(F)}` is in BP's `QC(𝔤(F))`:**
* Regular sets. For `X ∈ 𝔤⁰` and `z ∈ 𝔷`, `𝔤_{z+X} = 𝔷 ⊕ 𝔤⁰_X` (`𝔷` is central), so `z + X` is
  regular semisimple in `𝔤` iff `X` is regular semisimple in `𝔤⁰` (the semisimplicity of `z + X`
  and of `X` in the faithful representation on `C(W) × C(V)`, `IsSS`, agree as `z` is a central semisimple element
  commuting with `X`; for `GSpin` this is semisimplicity in `𝔤`).
* Invariance. `g(z + X)g⁻¹ = z + gXg⁻¹` for `g ∈ G(F)`, and Lean's `θ` is invariant on
  `𝔤⁰_reg(F)`, so `θ̃` is `G(F)`-invariant on `𝔤_reg(F)`.
* Expansion. Let `X̃ = z + X ∈ 𝔤(F)` be semisimple, so `X ∈ 𝔤⁰` is semisimple, and let `c'` be the
  Lean expansion of `θ` at `X`, valid for `Y₀ ∈ 𝔤⁰_X` regular in `𝔤⁰_X` in a neighbourhood of `0`.
  `Z_G(X̃) = Z_G(X)` (`lieGrpCentralizer d.G X`), which is connected (BP p. 13: "if X ∈ g is
  semi-simple then Z_G(X) = G_X"), so its orbits on the nilpotent cone of `𝔤_{X̃} = 𝔷 ⊕ 𝔤⁰_X` are
  BP's `Nil(𝔤_{X̃})`; the nilpotent elements lie in `𝔤⁰_X`, so these are the Lean orbits on
  `𝔤⁰_X`, with the same elements (`exists_nilOrbitEquiv_of_le`). For a regular `Y = z' + Y₀ ∈
  𝔤_{X̃}`, BP's `ĵ_{𝔤_{X̃}}(O, Y) = ĵ_{𝔤⁰_X}(O, Y₀)`: the Fourier transform of the orbit measure
  on the orthogonal sum `𝔷 ⊕ 𝔤⁰_X` does not see the `𝔷`-coordinate, the orbit measure (Kirillov
  form `B(·, [N, ·])`) being the same in both (`jHat_eq_of_central`). The Lean `jHat` is BP's `ĵ`
  on the regular set when the orbit measure and a representative exist, and `0` there otherwise
  (`jHat_eq_zero_of_not_exists`), which only drops terms; the self-dual measure on `𝔤⁰_X` is a
  genuine Haar measure, the form being nondegenerate there
  (`GGPData.restrictForm_lieCentralizer_lieZero_nondegenerate`). So, with `c_{θ̃,O}(X̃) = c'_O` for
  orbits with a genuine `ĵ` and `0` otherwise,
  `θ̃(X̃ + Y) = θ(X + Y₀) = ∑_O c_{θ̃,O}(X̃) ĵ(O, Y)` for `Y ∈ 𝔤_{X̃}` regular in `𝔤_{X̃}` near `0`.
  BP writes the expansion as `θ(Y') = ∑ c ĵ(O, Y')` for `Y'` in a `G`-good neighbourhood `ω_{X̃}`
  of `X̃` in `𝔤_{X̃}(F)`; as `X̃` is central in `𝔤_{X̃}` and orthogonal to its nilpotent elements,
  `ĵ(O, X̃ + Y) = ĵ(O, Y)` (`jHat_add_eq`), so this is the same expansion with `Y' = X̃ + Y`. The
  `G`-good open neighbourhoods of `X̃` give a basis of neighbourhoods of `X̃` for the invariant
  topology (BP §3.2, p. 62); the reduction from Lean's "some neighbourhood of `0` in `𝔤_{X̃}`" to a
  `G`-good one is the argument written above for the group (shrink to a neighbourhood on which
  `Z_G(X̃ + Y) ⊆ Z_G(X̃)`, saturate under `G_{X̃}(F)`, use the invariance of `θ̃` and of the `ĵ`).
* Smoothness on `𝔤_reg(F)`: at a regular `X̃`, `Nil(𝔤_{X̃}) = {0}` and `ĵ(0, ·) = 1`, so `θ̃` is
  constant on a neighbourhood of `X̃` in `𝔤_{X̃}`, hence (conjugation, `G`-good sets) locally
  constant.

BP's conclusion for `θ̃`, read on `𝔤⁰`: `D^G(z + X) = |det(ad(z + X))|_{𝔤/𝔤_{z+X}}|_F =
|det(ad X)|_{𝔤⁰/𝔤⁰_X}|_F` (`ad X` kills `𝔷` and preserves `𝔤⁰`), which is `weylDiscLie d.lieZero X`
(the absolute value of the trailing coefficient of the characteristic polynomial of `ad X` on `𝔤⁰`,
equal to the determinant on `𝔤⁰/𝔤⁰_X` for `X` semisimple); a neighbourhood of `X ∈ 𝔤⁰` in `𝔤(F)`
meets `𝔤⁰(F)` in a neighbourhood of `X` there, and its points regular in `𝔤` that lie in `𝔤⁰` are
those regular in `𝔤⁰`. The values of `θ` off `𝔤⁰_reg(F)` play no role.
-/

open Topology

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **BP Astérisque 418, Proposition 4.1.1(ii)** (p. 74; arXiv:1506.01452, p. 81): "For all
`θ ∈ QC(G(F))` (resp. `θ ∈ QC(𝔤(F))`) the function `(D^G)^{1/2} θ` is locally bounded."
A *derived* axiom: BP's printed statement for connected reductive groups, applied to `GSpin`;
that a Lean quasi-character is one of BP's is our step, argued in the module docstring.
The Lie-algebra half is `bp_sqrt_weylDiscLie_mul_locallyBounded`.
Here `F` is `p`-adic and `G = GSpin(W) × GSpin(V)` is connected reductive; a Lean
quasi-character is one of BP's (module docstring), and `D^G = weylDisc d.lie`
(`|det(1 − Ad z)|_{𝔤/𝔤_z}|_F` at semisimple `z`; `absF` is the normalized absolute value (the
modulus), as in BP). "Locally bounded on `G(F)`" for a function on `G_reg(F)`: every point of `G(F)`
has a neighbourhood on whose regular points the function is bounded. (BP's proof: the functions
`(D^G)^{1/2} ĵ(O, ·)` are locally bounded, Harish-Chandra, *Admissible invariant distributions on
reductive p-adic groups*, Thm 6.1, p. 38, quoted in BP §1.8, p. 34.) -/
axiom bp_sqrt_weylDisc_mul_locallyBounded (d : GGPData F) (ψ : NontrivialAddChar F)
    {θ : ↥d.G → ℂ} (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ) (y : ↥d.G) :
    ∃ U ∈ 𝓝 y, ∃ C : ℝ, ∀ z ∈ U, z ∈ regularSet d.G d.lie →
      Real.sqrt (weylDisc d.lie (z : d.ambientˣ)) * ‖θ z‖ ≤ C

/-- **BP Astérisque 418, Proposition 4.1.1(ii), Lie-algebra half** (p. 74; arXiv:1506.01452,
p. 81): "For all `θ ∈ QC(G(F))` (resp. `θ ∈ QC(𝔤(F))`) the function `(D^G)^{1/2} θ` is locally
bounded." A *derived* axiom: BP's printed statement for connected reductive groups, applied to
`G = GSpin(W) × GSpin(V)` over `p`-adic `F` and to `θ̃(z + X) = θ(X)` on `𝔤 = 𝔷 ⊕ 𝔤⁰`, then read
on `𝔤⁰`; that `θ̃` is one of BP's quasi-characters on `𝔤(F)` and that `D^G(z + X)` is
`weylDiscLie d.lieZero X` are our steps, written out in the module docstring. "Locally bounded on
`𝔤⁰(F)`" for a function on `𝔤⁰_reg(F)`: every point of `𝔤⁰(F)` has a neighbourhood on whose regular
points the function is bounded. (BP's proof: the functions `(D^G)^{1/2} ĵ(O, ·)` are locally
bounded, Harish-Chandra, quoted in BP §1.8.) -/
axiom bp_sqrt_weylDiscLie_mul_locallyBounded (d : GGPData F) (ψ : NontrivialAddChar F)
    {θ : ↥d.lieZero → ℂ} (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (Y : ↥d.lieZero) :
    ∃ U ∈ 𝓝 Y, ∃ C : ℝ, ∀ Z ∈ U, (Z : d.ambient) ∈ regularSetLie d.lieZero →
      Real.sqrt (weylDiscLie d.lieZero (Z : d.ambient)) * ‖θ Z‖ ≤ C

end GSpinGGP
