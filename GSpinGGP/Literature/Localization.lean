/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HDescentLie
import GSpinGGP.TraceFormula.HDescentQuot

/-!
# Inputs of the localization and semisimple descent (cited)

* `bp_3_2_5_HmodAGH`: Beuzart-Plessis's integration formula (3.2.5) of semisimple descent at the
  non-reductive group `H/A_{G,H}` and the image of `diag x`, through the Remark at the end of his
  §3.2, with two hypotheses that the Remark does not state.

It is an input of the descent of the distribution `J` near `diag x` (BP, proof of Prop 11.6.1,
(11.6.3), p. 251; Thesis Ch. 12), where `Ω` is the domain `descentDomainH`.  The properties of that
domain are proved in `TraceFormula/HDescent.lean`, `HDescentTop.lean` and `HDescentLie.lean`, the
unimodularity of the two groups in `isMulRightInvariant_haar_HmodAGH` (`TraceFormula/Basic.lean`)
and `isMulRightInvariant_haar_HxbSub` (`TraceFormula/HDescentUnimod.lean`).

**BP**: R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary
groups: the archimedean case*, Astérisque 418 (2020), printed page numbers.

The topology of `QC` is a definition (`qcTopology`, `TraceFormula/Geometric.lean`), and in the
`p`-adic case continuity of a linear form is compact support, so BP Prop 4.4.1, Cor 5.7.2(ii),
Prop 4.8.1(ii) and (2.7.2) are not needed for `exists_isJqc`.  BP Prop 5.7.1 at `diag x` is
`bp_prop_5_7_1_diag` (`Literature/GxLift.lean`), and the inputs on `T_x` are in
`Literature/TxHarmonic.lean`.
-/

noncomputable section

open MeasureTheory Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

open GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **BP (3.2.5), the integration formula of semisimple descent, at the non-reductive group
`H̄ = H/A_{G,H} = SO(W) ⋉ N` and `x̄`, the image of `diag x`** (derived axiom: a printed statement
whose identifications are made in this docstring, and with **two hypotheses, (H1) and (H2) below,
that the printed Remark does not state**; **stated without proof in the source**).

**Printed source** (BP; `F` is `p`-adic or `ℝ`, §1.1, p. 11; `G_x = Z_G(x)^0`, p. 13).
* §3.2, p. 63, `G` connected reductive, `x ∈ G_ss(F)`: "an open subset `Ω_x ⊆ G_x(F)` is `G`-good
  if it is completely `Z_G(x)(F)`-invariant and if moreover the map
  (3.2.3) `Ω_x ×^{Z_G(x)(F)} G(F) → G(F)`, `(y, g) ↦ g⁻¹yg` induces an `F`-analytic isomorphism
  `Ω_x ×^{Z_G(x)(F)} G(F) ≃ Ω_x^G`"; "The Jacobian of the map 3.2.3 at `(y, g)` is given by
  (3.2.4) `η_x^G(y) = |det(1 − Ad(y))|_{𝔤/𝔤_x}|`.  Thus, an open subset `Ω_x ⊆ G_x(F)` is `G`-good
  if and only if the following conditions are satisfied
  - `Ω_x` is completely `Z_G(x)(F)`-invariant;
  - for all `y ∈ Ω_x`, we have `η_x^G(y) ≠ 0`;
  - for all `g ∈ G(F)`, the intersection `g⁻¹Ω_x g ∩ Ω_x` is nonempty if and only if
    `g ∈ Z_G(x)(F)`."
* The same page: "Let `Ω_x ⊆ G_x(F)` be a `G`-good open subset and set `Ω = Ω_x^G`.  We have the
  integration formula
  (3.2.5) `∫_Ω f(y) dy = ∫_{Z_G(x)(F)\G(F)} ∫_{Ω_x} f(g⁻¹yg) η_x^G(y) dy dg
  = [Z_G(x)(F) : G_x(F)]⁻¹ ∫_{G_x(F)\G(F)} ∫_{Ω_x} f(g⁻¹yg) η_x^G(y) dy dg` for all
  `f ∈ L¹(Ω)`."
* §3.2, p. 66, Remark: "We can extend the definition of `G`-good open subsets to the case where `G`
  is not necessarily reductive (but is still a connected linear algebraic group over `F`).  The
  definition is as follows.  Let `x ∈ G_ss(F)`, an open subset `Ω_x ⊆ G_x(F)` is `G`-good if it is
  invariant by translation by `G_{x,u}(F)`, where `G_{x,u}` denotes the unipotent radical of `G_x`,
  and if moreover its image in `G_x(F)/G_{x,u}(F) = (G/G_u)_x(F)` is a `G/G_u`-good open subset,
  where this time `G_u` denotes the unipotent radical of `G`.  If `Ω_x ⊆ G_x(F)` is a `G`-good open
  subset, then the map 3.2.3 still induces an `F`-analytic isomorphism onto `Ω = Ω_x^G` whose
  Jacobian at `(y, g) ∈ Ω_x ×^{Z_G(x)(F)} G(F)` is again given by the formula 3.2.4.  It follows in
  particular that the integration formula 3.2.5 is still valid in this more general setting."
* §1.7, p. 31, for a connected linear algebraic group `H` over `F`: a subset is completely
  `H(F)`-invariant if it is `H(F)`-invariant and contains the semisimple part of each of its
  elements; "Closed invariant subsets are automatically completely `H(F)`-invariant."

**The two added hypotheses.**  The axiom is the last sentence of the Remark for `Ω_x` as defined
there, assuming in addition
* **(H1)** `η_x^G(y) ≠ 0` for all `y ∈ Ω_x`, for `G` itself (`hηH`).  By (3.2.4) this is the
  condition that the Jacobian of (3.2.3) does not vanish.  `η_x^G` is the product of `η^{G/G_u}`,
  which the condition on the image of `Ω_x` controls, and of the factor of `Lie(G_u)/Lie(G_u)_x`.
* **(H2)** `G(F)` and `G_x(F)` are unimodular (right invariance of the Haar measures `μH`, `μx`).
  Then `G_x(F)\G(F)` carries an invariant measure, the inner integral is a function on it, and
  the Jacobian of (3.2.3) for Haar measures is `η_x^G`; for non-reductive `G` this is a condition.

**Identification steps.**
1. *The group.*  `H = GSpin(W) ⋉ N` and `A_{G,H} ≅ G_m` is central in it, so `G = H̄ = H/A_{G,H}`
   is a connected linear algebraic group over `F`, with unipotent radical `H̄_u = N` and
   `H̄/H̄_u = GSpin(W)/G_m = SO(W)`: it is one of the groups of the Remark.  By Hilbert 90,
   `H̄(F) = H(F)/A_{G,H}(F)` (`HmodAGH`) and `SO(W)(F) = GSpin(W)(F)/F^×`.  Its Lie algebra is
   `𝔥⁰ = so(W) ⊕ 𝔫` (`lieHZero`).
2. *The point.*  `x̄ ∈ H̄_ss(F)`, as `x` is semisimple (`hss`; `C(W)` is a faithful representation
   of `GSpin(W)`).
3. *Centralizers.*  `Z_H(diag x) = Z_{GSpin(W)}(x) ⋉ N_x`, `N_x = Z_N(diag x)`, is connected
   (for `dim W ≤ 2`, `GSpin(W)` is a torus so `Z_{GSpin(W)}(x) = GSpin(W)`; for `dim W ≥ 3`,
   `Spin(W)` is simply connected so Steinberg's theorem applies, cf. docstring of `HxSub`; and
   `N_x` is unipotent in char `0`).  If `h ∈ H(F̄)` satisfies `h (diag x) h⁻¹ = c · diag x` with
   `c ∈ F̄^×`, taking the spinor norm on the `W`-component gives `c² = 1`, so `c ∈ {±1}` and
   `Z_H(diag x)/A_{G,H}` has index `≤ 2` in `Z_{H̄}(x̄)` over `F̄`.  Being connected of finite index
   in `Z_{H̄}(x̄)`, it equals `H̄_x̄ = Z_{H̄}(x̄)^0`, and by Hilbert 90 `H̄_x̄(F)` is the image
   `HxbSub`
   of `Z_H(diag x)(F)`.  `Z_{H̄}(x̄)(F)` is the centralizer of `x̄` in `H̄(F)`; the index
   `[Z_{H̄}(x̄)(F) : H̄_x̄(F)]` is finite (`finiteIndex_HxbSub`).
4. *The set.*  A subset `Ω_x` of `H̄_x̄(F)` is given by its preimage `Ω ⊆ Z_H(diag x)(F)`, stable
   under `A_{G,H}(F)` (`hsub`, `hAGH`); since `H(F) → H̄(F)` is an open quotient map and `H_x(F)`
   is `A_{G,H}(F)`-saturated, `Ω_x` is open (resp. closed) in `H̄_x̄(F)` if and only if `Ω` is in
   `H_x(F)` (`hopen`, `hclosed`).  `H̄_{x̄,u} = N_x`, since `Z_{GSpin(W)}(x)` is reductive; its
   points are the `n ∈ Z_H(diag x)(F)` with `n_W = 1`, and `hNx` is the invariance by translation
   (`N_x` is normal, so left and right agree).
5. *The image in `SO(W)_x̄(F)` is `SO(W)`-good*, by the three conditions of p. 63.  A subset of
   `SO(W)(F)` is an `F^×`-stable subset of `GSpin(W)(F)`, and `g ∈ GSpin(W)(F)` maps into
   `Z_{SO(W)}(x̄)(F)` if and only if `g x g⁻¹ ∈ F^× x`.  The projection
   `H_x(F) → Z_{GSpin(W)}(x)(F) → Z_{GSpin(W)}(x)(F)/F^× = SO(W)_x̄(F)` is an open quotient map
   (the first map has continuous section `g ↦ diag g`, the second is a topological group quotient)
   with kernel `A_{G,H}(F) · N_x(F)`; by `hAGH` and `hNx`, `Ω` is the full preimage of its image
   in `SO(W)_x̄(F)`, so that image is open (`hopen`) and closed (`hclosed`) in `SO(W)_x̄(F)`.
   `hinv` is invariance of the image under `Z_{SO(W)}(x̄)(F)`, hence in particular under the
   connected group `SO(W)_x̄(F)`; being closed and `SO(W)_x̄(F)`-invariant, it contains the
   semisimple part of each of its elements (p. 31), so together with `hinv` it is completely
   `Z_{SO(W)}(x̄)(F)`-invariant.  `hηW` is the second condition: `gspin(W) = F·1 ⊕ so(W)` and
   `F·1` centralizes `x`, so `descentJac (gspin W) x` is `η^{SO(W)}_x̄`.  (It also follows from
   `hηH`, and is kept because it is a printed condition.)  `hrig` is the third condition, "only
   if"; the "if" follows from `hinv` for nonempty `Ω`, and for `Ω = ∅` both sides of the formula
   are `0`.
6. *The Jacobian.*  Since `x̄` is semisimple in characteristic `0`, `Lie(H̄_x̄) = (𝔥⁰)^{Ad x̄}` is
   `lieCentralizerIn 𝔥⁰ (diag x)`.  For `ȳ ∈ H̄_x̄(F)`, `Quotient.out ȳ ∈ H_x(F)`
   (`comap_mk_HxbSub`), so it commutes with `diag x`, and `Ad(H(F))` preserves `𝔥⁰`
   (`conjAd_mem_lieHZero`); hence `descentJac` never takes its default `0` branch, and for
   `y ∈ Ω`, `descentJac 𝔥⁰ (diag x) y = |det(1 − Ad y)|_{𝔥⁰/𝔥⁰_x}|` is `η^{H̄}_x̄(ȳ)`.  Because
   `Ad` of `H(F)` on `𝔥⁰` factors through `H̄(F)`, `Quotient.out ȳ` (which differs from `y` by an
   element of central `A_{G,H}(F)`) gives the same value.  `absF` is BP's normalized absolute
   value (p. 11).
7. *Measures.*  `μH`, `μx` are any Haar measures on `H̄(F)`, `H̄_x̄(F)` and `m` is the quotient
   measure on the space of right cosets `H̄_x̄(F)\H̄(F)` (`IsWeilMeasure`, which determines `m`
   uniquely among all Borel measures, `IsWeilMeasure.unique`).  BP fixes the Haar measures; the
   formula for one choice gives it for all, both sides being multiplied by `c` when `μH` is and
   unchanged when `μx` is, `m` changing accordingly.
8. *The integrals.*  `f ∈ C_c(H̄(F))` vanishes off `Ω_x^{H̄}` (`hsupp`), so the left side is
   `∫_{Ω_x^{H̄}} f`.  On the right the integral over `Ω_x` is that of the indicator function of the
   image of `Ω`, and `g` is the representative `CosetSpace.out q`: the inner integral depends only
   on the coset, since `Ω_x` (as the full preimage of its `Z_{SO(W)}(x̄)(F)`-invariant image in
   `SO(W)_x̄(F)`), `η^{H̄}_x̄` and `μx` (by right invariance) are invariant under conjugation by
   `H̄_x̄(F)`.  Since `H̄_x̄(F)` is closed in `H̄(F)` (`isClosed_HxbSub`), `Ω_x` is open and closed
   in `H̄_x̄(F)`, and `f` has compact support, the inner integrand is continuous with compact
   support on `H̄_x̄(F)` for every `q`, its integral is a continuous function of the coset `q`, and
   it is `m`-integrable (by the formula for `|f|`), so no integral takes Lean's default value `0`.

**Weaker than the print**, besides (H1) and (H2): `Ω_x` is assumed closed, not only completely
invariant after projection, `f` is in `C_c` rather than `L¹(Ω)`, and only the second expression of
(3.2.5) is stated.  Nothing about `GSpin` is assumed: that a given `Ω` satisfies the hypotheses is
to be proved where the axiom is applied.

**Other fields.**  BP prints §3.2 for `F` `p`-adic or `ℝ`; the axiom is for `p`-adic `F`.  Over `ℝ`
the formula is the same, with the real groups, measures and normalized absolute value; what changes
is `hclosed`, which has to be replaced by complete invariance of the image of `Ω` in `SO(W)(ℝ)`,
because an open and closed subset of `H̄_x̄(ℝ)` is a union of connected components, too large for
(H1) in general.  The other hypotheses and the conclusion have the same form over `ℝ`.  The source
does not treat `F = ℂ`; there the same formula holds for the groups of complex points regarded as
real Lie groups, with the normalized absolute value `|z|_ℂ = z z̄`. -/
axiom bp_3_2_5_HmodAGH (d : GGPData F) (x : ↥(GSpin d.QW))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (Ω : Set ↥d.H)
    (hsub : Ω ⊆ (d.HxSub x : Set ↥d.H))
    (hopen : IsOpen (Subtype.val ⁻¹' Ω : Set ↥(d.HxSub x)))
    (hclosed : IsClosed (Subtype.val ⁻¹' Ω : Set ↥(d.HxSub x)))
    (hAGH : ∀ a ∈ d.AGHinH, ∀ y ∈ Ω, a * y ∈ Ω)
    (hNx : ∀ y ∈ Ω, ∀ n ∈ d.HxSub x, d.fst (n : ↥d.G) = 1 → y * n ∈ Ω)
    (hinv : ∀ g : ↥(GSpin d.QW), (∃ c : Fˣ, g * x * g⁻¹ = scalarGSpin d.QW c * x) →
      ∀ y ∈ Ω, ∃ y' ∈ Ω, ∃ c : Fˣ,
        d.fst (y' : ↥d.G) = scalarGSpin d.QW c * (g * d.fst (y : ↥d.G) * g⁻¹))
    (hηW : ∀ y ∈ Ω, descentJac (gspin d.QW) (x : (CliffordAlgebra d.QW)ˣ)
      (d.fst (y : ↥d.G) : (CliffordAlgebra d.QW)ˣ) ≠ 0)
    (hrig : ∀ g : ↥(GSpin d.QW), ∀ y ∈ Ω, ∀ y' ∈ Ω, ∀ c : Fˣ,
      g * d.fst (y : ↥d.G) * g⁻¹ = scalarGSpin d.QW c * d.fst (y' : ↥d.G) →
      ∃ c' : Fˣ, g * x * g⁻¹ = scalarGSpin d.QW c' * x)
    (hηH : ∀ y ∈ Ω, descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit y) ≠ 0)
    (μH : Measure d.HmodAGH) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (μx : Measure ↥(d.HxbSub x)) [μx.IsHaarMeasure] [μx.IsMulRightInvariant]
    (m : Measure (CosetSpace (d.HxbSub x).subtype))
    (hm : IsWeilMeasure (d.HxbSub x).subtype μH μx m)
    (f : d.HmodAGH → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hsupp : Function.support f ⊆
      {q | ∃ k : d.HmodAGH, ∃ y ∈ Ω, q = k * QuotientGroup.mk y * k⁻¹}) :
    ∫ q, f q ∂μH =
      (((d.HxbSub x).subgroupOf (Subgroup.centralizer {d.xbar x})).index : ℂ)⁻¹ *
        ∫ q, ∫ y : ↥(d.HxbSub x),
          Set.indicator {y : ↥(d.HxbSub x) | ∃ z ∈ Ω, (y : d.HmodAGH) = QuotientGroup.mk z}
            (fun y : ↥(d.HxbSub x) =>
              (descentJac d.lieHZero (d.hUnit (d.diagH x))
                  (d.hUnit (Quotient.out (y : d.HmodAGH))) : ℂ) *
                f ((CosetSpace.out (d.HxbSub x).subtype q)⁻¹ * (y : d.HmodAGH) *
                  CosetSpace.out (d.HxbSub x).subtype q)) y ∂μx ∂m

end GSpinGGP
