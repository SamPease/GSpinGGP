/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.EquivWittCancel
import GSpinGGP.Foundations.GermRegularCongr
import GSpinGGP.Foundations.InducedOrbit
import GSpinGGP.GGP.LeviGammaConj
import GSpinGGP.GGP.LeviGLPart
import GSpinGGP.GGP.LeviLie
import GSpinGGP.GGP.Germs
import GSpinGGP.TraceFormula.RegularSetAG
import TauCeti.LinearAlgebra.Charpoly.Semisimple

/-!
# Induced characters from a Levi subgroup

For a Levi subgroup `M = M_{F_W} × M_{F_V}` of a flag Levi datum `L` of
`G = GSpin(W) × GSpin(V)` and a conjugation-invariant function `θ^M` on `M(F)`, the induced
function `i_M^G(θ^M)` on `G(F)` is given on `G_reg(F)` by

  `D^G(x)^{1/2} (i_M^G θ^M)(x) = ∑_{y ∈ X^M(x)} D^M(y)^{1/2} θ^M(y)`

where `X^M(x)` is the set of `M(F)`-conjugacy classes of elements of `M(F)` that are
`G(F)`-conjugate to `x` (`relConjClasses L.Mamb d.G x`).

Sources:
* Thesis §3.5.3 (3.5.3.1)–(3.5.3.2), §7.3 Lemma 7.3.1, §7.4 Prop. 7.4.1(i);
* R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary
  groups: the archimedean case*, Astérisque 418 (2020), §3.4 (3.4.2)–(3.4.3), p. 70;
* J.-L. Waldspurger, *Une formule intégrale reliée à la conjecture locale de Gross–Prasad,
  2e partie : extension aux représentations tempérées*, arXiv:0904.0314, §2.3 (1), p. 14;
* G. van Dijk, *Computation of certain induced characters of p-adic groups*, Math. Ann. 199
  (1972), 229–240, Lemma 6(ii) p. 235 and Theorem 3 p. 238.

## Main definitions

* `GGPData.indFun`: the induced function `i_M^G(θ^M)` on `G(F)`.

## Main results

* `finite_relConjClasses_flagLevi`: for any semisimple element `x` of `GSpin(V)` over a field of
  characteristic `0` and any flag splitting `(b, wt)`, the set of `M_F`-conjugacy classes of
  elements of `M_F = flagLevi b wt` conjugate to `x` in `GSpin(V)` is finite.
* `GGPData.FlagLeviDatum.finite_relConjClasses_of_isSS`,
  `GGPData.FlagLeviDatum.finite_relConjClasses_of_mem_regularSet`: `X^M(x)` is finite for every
  semisimple (in particular, every regular semisimple) `x ∈ G(F)`.
* `GGPData.indFun_conj`, `GGPData.indFun_zero`, `GGPData.indFun_smul`,
  `GGPData.indFun_add_of_isSS`, `GGPData.indFun_eq_zero_of_relConjClasses_eq_empty`,
  `GGPData.indFun_of_len_eq_zero`: basic properties of `indFun`.
* `GGPData.FlagLeviDatum.mem_regularSet_of_conj_mem_regularSet`,
  `GGPData.indFun_congr_regularSet`, `GGPData.indFun_eq_sum_of_isConjInv`: behaviour on the
  regular set and representative-free sum formula.
* `GGPData.FlagLeviDatum.relConjClasses_eq_empty_of_mem_ellRegSet`,
  `GGPData.indFun_eq_zero_of_mem_ellRegSet`: for a proper flag Levi datum, `X^M(x) = ∅` and
  `indFun L θM x = 0` on the elliptic regular set `G_{ell,reg}(F)`.
* `GGPData.eqOn_charG_of_isCharacterOf_continuousOn`: a character function continuous on
  `G_reg(F)` agrees with `charG d π` on `G_reg(F)` (hence has the same germs at every semisimple
  point by `germ_congr_nhds_regularSet`).
-/

noncomputable section

open Module CliffordAlgebra MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## 1. Finiteness of `X^M(x)` for semisimple elements -/

section OneFactorFinite

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V}

/-- **Finiteness of `X^M(x)` in a single `GSpin(V)` factor**: for a semisimple `x ∈ GSpin(V)`
over a field of characteristic `0` and a flag splitting `(b, wt)`, there are only finitely many
`M`-conjugacy classes in `M ∩ GSpin(V)·x`, where `M = flagLevi b wt`.

Proof: for `m ∈ M` conjugate to `x`, the characteristic polynomial of `P(m)` on each positive
weight space `V_w` (`1 ≤ w ≤ len`) divides the fixed polynomial `charpoly(P(x))`, so only finitely
many tuples of characteristic polynomials occur.  Within one fibre, two elements have `GL(V_w)`-
conjugate restrictions on each `V_w` (`w > 0`, by semisimplicity and equal characteristic
polynomial), extending via contragredients to an isometry on `⨁_{w ≠ 0} V_w`, and then equivariant
Witt cancellation (`exists_isometryEquiv_intertwine_of_prod`) conjugates their restrictions on
`V_0` as well.  Lifting the resulting weight-preserving isometry to `M` splits each fibre into at
most two `SO`-classes (by determinant `±1`), and comparing `det(z ↦ m z)` on `C(V)` bounds the
central scalar ambiguity to the `N`-th roots of unity (`N = dim C(V)`). -/
theorem finite_relConjClasses_flagLevi (hQ : IsNondeg Q) {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (hs : IsFlagSplitting Fl b wt) {x : GSpin Q}
    (hx : Module.End.IsSemisimple (specP Q x : Module.End K V)) :
    (relConjClasses (flagLevi (Q := Q) b wt) ⊤ x).Finite := by
  sorry

end OneFactorFinite

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace FlagLeviDatum

variable {d : GGPData F} (L : d.FlagLeviDatum)

/-- **`X^M(x)` is finite for every semisimple `x ∈ G(F)`**: `X^M(x)` embeds into the product of
the corresponding relative conjugacy class sets in the `W` and `V` factors, each finite by
`finite_relConjClasses_flagLevi`. -/
theorem finite_relConjClasses_of_isSS {x : ↥d.G}
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) :
    (relConjClasses L.Mamb d.G (x : d.ambientˣ)).Finite := by
  sorry

/-- **`X^M(x)` is finite for every regular semisimple `x ∈ G_reg(F)`** (van Dijk 1972, §5,
p. 237; Beuzart-Plessis, Astérisque 418, §3.4 (3.4.2), p. 70; Waldspurger, arXiv:0904.0314,
§2.3 (1), p. 14). -/
theorem finite_relConjClasses_of_mem_regularSet {x : ↥d.G}
    (hx : x ∈ regularSet d.G d.lie) :
    (relConjClasses L.Mamb d.G (x : d.ambientˣ)).Finite :=
  L.finite_relConjClasses_of_isSS hx.1

/-- `D^L(m) > 0` for `m ∈ M(F)`: the characteristic polynomial of `1 − Ad m` on `𝔩` is monic, so
its trailing coefficient is nonzero. -/
theorem weylDisc_lie_pos (m : ↥L.Mamb) : 0 < weylDisc L.lie (m : d.ambientˣ) := by
  sorry

/-- **Elements of `M(F)` that are regular in `G(F)` are regular in `M(F)`** (van Dijk,
Math. Ann. 199 (1972), Lemma 6(ii), p. 235): if `m ∈ M(F)` is `G(F)`-conjugate to
`x ∈ G_reg(F)`, then `m ∈ M_reg(F)`. -/
theorem mem_regularSet_of_conj_mem_regularSet {x : ↥d.G} (hx : x ∈ regularSet d.G d.lie)
    {m : ↥L.Mamb} {g : d.ambientˣ} (hg : g ∈ d.G)
    (hgm : g * (x : d.ambientˣ) * g⁻¹ = (m : d.ambientˣ)) :
    m ∈ regularSet L.Mamb L.lie := by
  sorry

/-- **No elliptic regular element is conjugate into a proper flag Levi subgroup** (used in
van Dijk's vanishing of induced characters on `G_{ell,reg}(F)`, Math. Ann. 199 (1972), Thm. 3,
p. 238; Thesis §3.5.3 (3.5.3.2)): for a proper flag pair, `X^M(x) = ∅` for every
`x ∈ G_{ell,reg}(F)`. -/
theorem relConjClasses_eq_empty_of_mem_ellRegSet (hprop : d.IsProperFlagPair L.FW L.FV)
    {x : ↥d.G} (hx : x ∈ d.ellRegSet) :
    relConjClasses L.Mamb d.G (x : d.ambientˣ) = ∅ := by
  sorry

end FlagLeviDatum

/-! ## 2. The induced function `i_M^G(θ^M)` and its basic properties -/

section IndFun

variable (d : GGPData F)

/-- **The induced function `i_M^G(θ^M)` on `G(F)`** (Thesis §3.5.3 (3.5.3.1); Beuzart-Plessis,
Astérisque 418, §3.4 (3.4.2), p. 70; Waldspurger, arXiv:0904.0314, §2.3 (1), p. 14; van Dijk,
Math. Ann. 199 (1972), Theorem 3, p. 238):

  `(i_M^G θ^M)(x) = D^G(x)^{-1/2} ∑_{c ∈ X^M(x)} D^M(x_c)^{1/2} θ^M(x_c)`,

where `X^M(x) = relConjClasses L.Mamb d.G x` is the set of `M(F)`-conjugacy classes of elements
of `M(F)` that are `G(F)`-conjugate to `x`, finite for every semisimple `x`
(`FlagLeviDatum.finite_relConjClasses_of_isSS`).  When `θ^M` is `M(F)`-conjugation-invariant on
`M(F) ∩ G(F)·x` (for instance, on `M_reg(F)` for `x ∈ G_reg(F)`), the summand does not depend on
the chosen representative `Quotient.out c` (`indFun_eq_sum_of_isConjInv`). -/
noncomputable def indFun (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ) (x : ↥d.G) : ℂ :=
  ((Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ))⁻¹ *
    ∑ᶠ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
      (Real.sqrt (weylDisc L.lie ((Quotient.out c : ↥L.Mamb) : d.ambientˣ)) : ℂ) *
        θM (Quotient.out c)

/-- The formula in the form of Thesis §3.5.3 (3.5.3.1) / Beuzart-Plessis §3.4 (3.4.2):
`D^G(x)^{1/2} (i_M^G θ^M)(x) = ∑_{c ∈ X^M(x)} D^M(x_c)^{1/2} θ^M(x_c)`. -/
theorem sqrt_weylDisc_mul_indFun (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ) (x : ↥d.G) :
    (Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ) * d.indFun L θM x =
      ∑ᶠ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
        (Real.sqrt (weylDisc L.lie ((Quotient.out c : ↥L.Mamb) : d.ambientˣ)) : ℂ) *
          θM (Quotient.out c) := by
  sorry

/-- **`i_M^G(θ^M)` is conjugation-invariant on `G(F)`** (Thesis §3.5.3; Waldspurger,
arXiv:0904.0314, §2.3, p. 14; van Dijk 1972, Theorem 3(i), p. 238). -/
theorem indFun_conj (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ) (g x : ↥d.G) :
    d.indFun L θM (g * x * g⁻¹) = d.indFun L θM x := by
  sorry

/-- `i_M^G(0) = 0`. -/
theorem indFun_zero (L : d.FlagLeviDatum) (x : ↥d.G) :
    d.indFun L 0 x = 0 := by
  sorry

/-- `i_M^G(a • θ^M) = a · i_M^G(θ^M)`. -/
theorem indFun_smul (L : d.FlagLeviDatum) (a : ℂ) (θM : ↥L.Mamb → ℂ) (x : ↥d.G) :
    d.indFun L (a • θM) x = a * d.indFun L θM x := by
  sorry

/-- `i_M^G(θ₁ + θ₂)(x) = i_M^G(θ₁)(x) + i_M^G(θ₂)(x)` at every semisimple `x ∈ G(F)`
(`FlagLeviDatum.finite_relConjClasses_of_isSS`). -/
theorem indFun_add_of_isSS (L : d.FlagLeviDatum) (θ₁ θ₂ : ↥L.Mamb → ℂ) {x : ↥d.G}
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) :
    d.indFun L (θ₁ + θ₂) x = d.indFun L θ₁ x + d.indFun L θ₂ x := by
  sorry

/-- `i_M^G(θ^M)(x) = 0` when no `G(F)`-conjugate of `x` lies in `M(F)` (`X^M(x) = ∅`). -/
theorem indFun_eq_zero_of_relConjClasses_eq_empty (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ)
    {x : ↥d.G} (hempty : relConjClasses L.Mamb d.G (x : d.ambientˣ) = ∅) :
    d.indFun L θM x = 0 := by
  sorry

/-- **`i_M^G(θ^M)` vanishes on `G_{ell,reg}(F)` for every proper Levi subgroup** (van Dijk 1972,
Theorem 3, p. 238; Thesis §3.5.3 (3.5.3.2)). -/
theorem indFun_eq_zero_of_mem_ellRegSet (L : d.FlagLeviDatum)
    (hprop : d.IsProperFlagPair L.FW L.FV) (θM : ↥L.Mamb → ℂ)
    {x : ↥d.G} (hx : x ∈ d.ellRegSet) :
    d.indFun L θM x = 0 := by
  sorry

/-- **Degenerate case `M = G` (empty flags)**: when both flags are empty (`M = G`, `𝔩 = 𝔤`) and
`θM` is `M`-conjugation-invariant on the conjugacy class of `x`, `indFun L θM x = θM x`. -/
theorem indFun_of_len_eq_zero (L : d.FlagLeviDatum) (hW : L.FW.len = 0) (hV : L.FV.len = 0)
    (θM : ↥L.Mamb → ℂ) (x : ↥d.G) (hxM : (x : d.ambientˣ) ∈ L.Mamb)
    (hconj : ∀ m : ↥L.Mamb, θM (m * ⟨(x : d.ambientˣ), hxM⟩ * m⁻¹) =
      θM ⟨(x : d.ambientˣ), hxM⟩) :
    d.indFun L θM x = θM ⟨(x : d.ambientˣ), hxM⟩ := by
  sorry

/-- **On `G_reg(F)`, `i_M^G(θ^M)` depends only on the values of `θ^M` on `M_reg(F)`**
(`FlagLeviDatum.mem_regularSet_of_conj_mem_regularSet`). -/
theorem indFun_congr_regularSet (L : d.FlagLeviDatum) {θ₁ θ₂ : ↥L.Mamb → ℂ}
    (heq : Set.EqOn θ₁ θ₂ (regularSet L.Mamb L.lie))
    {x : ↥d.G} (hx : x ∈ regularSet d.G d.lie) :
    d.indFun L θ₁ x = d.indFun L θ₂ x := by
  sorry

/-- **Representative-free sum formula**: when `θ^M` is `M(F)`-conjugation-invariant on
`M(F) ∩ G(F)·x`, `i_M^G(θ^M)(x)` equals the sum over any finite set of representatives `S` of
`X^M(x)`, independent of `Quotient.out` (Waldspurger, arXiv:0904.0314, §2.3 (1), p. 14;
Beuzart-Plessis, Astérisque 418, §3.4 (3.4.2), p. 70). -/
theorem indFun_eq_sum_of_isConjInv (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ) {x : ↥d.G}
    (hinv : ∀ m k : ↥L.Mamb, (∃ g ∈ d.G, g * (x : d.ambientˣ) * g⁻¹ = (m : d.ambientˣ)) →
      θM (k * m * k⁻¹) = θM m)
    {S : Finset ↥L.Mamb}
    (hS_mem : ∀ m ∈ S, ∃ g ∈ d.G, g * (x : d.ambientˣ) * g⁻¹ = (m : d.ambientˣ))
    (hS_inj : Set.InjOn (ConjClasses.mk : ↥L.Mamb → ConjClasses ↥L.Mamb) (S : Set ↥L.Mamb))
    (hS_surj : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
      ∃ m ∈ S, ConjClasses.mk m = c) :
    d.indFun L θM x =
      ((Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ))⁻¹ *
        ∑ m ∈ S, (Real.sqrt (weylDisc L.lie (m : d.ambientˣ)) : ℂ) * θM m := by
  sorry

/-- **Pointwise identification on `G_reg(F)` from a character distribution**: if a function `θ`
continuous on `G_reg(F)` represents the distribution character of `π^∞`, then `charG d π = θ`
pointwise on `G_reg(F)` (since `G_reg(F)` is open and conull, `hc_regularSet_open_conull`).
Combined with `germ_congr_nhds_regularSet`, both functions have the same germs at every
semisimple point. -/
theorem eqOn_charG_of_isCharacterOf_continuousOn (π : UnitaryRep ↥d.G) {θ : ↥d.G → ℂ}
    (hchar : (smoothRep π).IsCharacterOf θ) (hcont : ContinuousOn θ (regularSet d.G d.lie)) :
    Set.EqOn (charG d π) θ (regularSet d.G d.lie) := by
  sorry

end IndFun

end GGPData

end GSpinGGP
