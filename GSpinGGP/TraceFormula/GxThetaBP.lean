/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GxFactorMeasure
import GSpinGGP.TraceFormula.ThetaFBP
import GSpinGGP.GGP.SpecialK

/-!
# Beuzart-Plessis' `θ^{G_x}_φ` on the centralizer `G_x` of `diag x`, through the Levi data of `G`

Let `x ∈ GSpin(W)(F)` and `G_x = Z_G(diag x)` (`Subgroup.centralizer {d.diag x}`).  For a function
`φ` on `G(F)` whose restriction to `G_x(F)` is strongly cuspidal, Beuzart-Plessis (Astérisque 418,
§5.2, p. 109), applied to the connected reductive group `G_x`, defines at `y ∈ G_x(F)` regular

`θ^{G_x}_φ(y) = (−1)^{a_{G_x} − a_{M(y)_x}} ν(G_{x,y})⁻¹ D^{G_x}(y)^{−1/2} J^{G_x}_{M(y)_x}(y, φ)`,

with `M(y)_x = Z_{G_x}(A_{G_y})` (BP p. 124) and the weighted orbital integral `J` of BP §1.10,
p. 36, computed with a special maximal compact subgroup `K_x` of `G_x(F)`.  This file writes that
formula through the Levi data of `G` (no Levi data native to `G_x` are introduced).  For `y` regular
in `G` and a reduced Levi datum `L` of `G` with `L.M = M(y)` (`IsMx`), and `diag x` elliptic:

* `M(y)_x = M(y) ∩ G_x`; the parabolic subgroups of `G_x` with Levi component `M(y)_x` are the
  `P ∩ G_x` for `P ∈ 𝒫(M(y))`, with unipotent radical `U_P ∩ G_x` (Waldspurger, Compos. Math. 146
  (2010), §3.2, p. 1193); the map `P ↦ P ∩ G_x` can be many-to-one, which does not change the hull
  below (it is the hull of a *set* of points, and `H_{P ∩ G_x}` depends only on `P ∩ G_x`);
* `A_{G_x} = A_G` (`diag x` elliptic; Waldspurger 2010, Lemme 6.2, p. 1205) and
  `A_{M(y)_x} = A_{M(y)}`, so `a^{G_x}_{M(y)_x} = a^G_{M(y)} = L.aMG`, with the same lattice
  `L.latticeMG` (BP §1.6, p. 30; Waldspurger 2010, §1.2, p. 1186) and the same sign;
* `H_{P ∩ G_x}(g) = H_M(m)` for `g = m u k`, `m u ∈ (P ∩ G_x)(F)`, `k ∈ K_x` (BP §1.1, p. 12),
  `v^{G_x}_{M(y)_x}(g)` is the volume in `a^G_M` of the hull of these points (BP §1.9–1.10, p. 36);
* `d_c t` on `G_y = G_{x,y}` is intrinsic to the torus (BP §1.6, p. 30), hence `L.dcMeasure y`;
  the factors `D^{G_x}(y)^{±1/2}` cancel, as in `thetaFBP_eq_integral`.

So BP's `θ^{G_x}_φ(y)` is
`(−1)^{dim a_M^G} ∫_{G_y(F)\G_x(F)} φ(g⁻¹ y g) v^{G_x}_{M(y)_x}(g) d(μ / d_c t)` (`thetaGxBP`), for
a Haar measure `μ` on `G_x(F)` (it is linear in `μ`, `thetaGxBP_smul_measure`).  Those
identifications are the reason for the definitions, not formalized statements; they are written
out where the definitions are used, in `Literature/GxLift.lean`.

**The compact subgroup.**  `GxIwasawaK x M` is a compact `K_x ⊆ G_x(F)` with
`G_x(F) = (P ∩ G_x)(F) K_x` for every `P ∈ 𝒫(M)`.  `H_{P ∩ G_x}` computed with `K_x` is the one
computed with any compact `K ⊇ K_x` with the same property (`hParGx_eq_hPar`: if `g = p k` with
`k ∈ K_x ⊆ K`, the same `p` serves for `K`), which is how a `K_x` contained in a special maximal
compact subgroup of `G_x(F)` gives BP's weight.  `GxIwasawaK.IsSpecialVia` asks
`K_x ⊆ fixEmbed(K')` for a special `K'` (`GoodK.IsSpecial`) of the group `G'_x` of `restrictFix`,
adapted to a Levi datum `L'` with `fixEmbed(L'.M) ⊆ M`.

## Main definitions

* `IsGxStronglyCuspidal x φ`: `φ|_{G_x(F)}` is strongly cuspidal (BP §5.1, p. 108).
* `GxIwasawaK x M`, `GxIwasawaK.IsSpecialVia`.
* `ReducedLeviDatum.hParGx`, `ReducedLeviDatum.vMGx`: `H_{P ∩ G_x}` and `v^{G_x}_{M_x}`.
* `gxOrbQuot`: the quotient measure `μ / ν` on `G_y(F)\G_x(F)`.
* `ReducedLeviDatum.thetaGxBP`: BP's `θ^{G_x}_φ(y)`.

## Main results

* `hParGx_mul`, `hParGx_eq_hPar`, `vMGx_eq_vM`: `H_{P ∩ G_x}` is `H_M` of the `P`-part of any
  decomposition `g = p k`, and agrees with `hPar` for a larger `IwasawaK` of `G`.
* `vMGx_mul_right`, `vMGx_mul_left`: `v^{G_x}_{M_x}` is right `K_x`-invariant and left
  `(M ∩ G_x)(F)`-invariant (`hParGx_mul_left`).
* `gxOrbQuot_smul`, `thetaGxBP_smul_measure`: `θ^{G_x}_φ` is linear in `μ`.
* `thetaGxBP_of_not_le`: the value `0` when `G_y ⊄ G_x`.
-/

noncomputable section

open MeasureTheory Topology Module
open scoped ENNReal

namespace GSpinGGP

namespace GGPData

/-! ## 1. Strong cuspidality on `G_x` and the quotient measure (any local field) -/

section LocalField

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) (x : ↥(GSpin d.QW))

/-- **`φ|_{G_x(F)}` is strongly cuspidal** (Beuzart-Plessis, Astérisque 418, §5.1, p. 108, for
the group `G_x = Z_G(diag x)`): for every pair of isotropic flags whose stabilizer
`P = whittB FW FV` contains `diag x` but not `G_x`, and every `p ∈ (P ∩ G_x)(F)`,
`u ↦ φ(p u)` is integrable on `(U ∩ G_x)(F)` (`U = whittU FW FV`) and
`∫_{(U ∩ G_x)(F)} φ(p u) du = 0`.  The parabolic subgroups of `G_x` are the `P ∩ G_x` for such
pairs, with unipotent radical `U ∩ G_x`: every parabolic subgroup `Q` of the connected reductive
group `G_x` defined over `F` is `P_{G_x}(λ)`, with unipotent radical `U_{G_x}(λ)`, for an
`F`-cocharacter `λ` of a maximal `F`-split torus of the radical of `Q` (Borel–Tits, Publ. Math.
IHÉS 27 (1965), Thm 4.15(b) p. 91, Prop 3.12 p. 78, Thm 3.13(b) p. 79, §4.3 p. 86; Milne,
*Algebraic Groups* (2015 notes), Thm 21.13 p. 362, Prop 12.13 p. 187; the steps are written out
in the docstring of `bp_prop_5_7_1_diag`); `P_{G_x}(λ) = P_G(λ) ∩ G_x` and
`U_{G_x}(λ) = U_G(λ) ∩ G_x` (Milne, proof of Thm 21.13, p. 363, for a closed subgroup of `GL_V`,
applied to `G_x ⊆ GL_V` and to `G ⊆ GL_V`); and `P_G(λ)` is the stabilizer of the isotropic
flags of the positive-weight spaces of `λ` on `W` and `V`.
Pairs whose intersection repeats a parabolic subgroup only repeat a condition.  The integrability
clause holds for every locally constant `φ` with compact support on `G_x(F)`. -/
def IsGxStronglyCuspidal (φ : ↥d.G → ℂ) : Prop :=
  ∀ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV), d.diag x ∈ d.whittB FW FV →
    ¬ Subgroup.centralizer {d.diag x} ≤ d.whittB FW FV →
    ∀ p ∈ d.whittB FW FV ⊓ Subgroup.centralizer {d.diag x},
      haveI : LocallyCompactSpace ↥(d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}) :=
        (((d.isClosed_whittU FW FV).inter
          (Set.isClosed_centralizer {d.diag x}))).locallyCompactSpace
      Integrable (fun u : ↥(d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}) => φ (p * u))
          Measure.haar ∧
        ∫ u : ↥(d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}), φ (p * u) ∂Measure.haar = 0

variable {d x}

/-- The inclusion `G_y(F) ⊆ G_x(F)` (`G_y = Z_G(y)`), given `G_y(F) ⊆ G_x(F)`. -/
def centGIncl {y : ↥d.G} (h : Subgroup.centralizer {y} ≤ Subgroup.centralizer {d.diag x}) :
    ↥(Subgroup.centralizer {y}) →* ↥(Subgroup.centralizer {d.diag x}) :=
  Subgroup.inclusion h

theorem centGIncl_apply {y : ↥d.G}
    (h : Subgroup.centralizer {y} ≤ Subgroup.centralizer {d.diag x})
    (s : ↥(Subgroup.centralizer {y})) : ((centGIncl h s : ↥(Subgroup.centralizer {d.diag x})) :
      ↥d.G) = s := rfl

theorem continuous_centGIncl {y : ↥d.G}
    (h : Subgroup.centralizer {y} ≤ Subgroup.centralizer {d.diag x}) :
    Continuous (centGIncl h) :=
  continuous_inclusion h

/-- `G_y(F)` is closed in `G_x(F)`. -/
theorem isClosedEmbedding_centGIncl {y : ↥d.G}
    (h : Subgroup.centralizer {y} ≤ Subgroup.centralizer {d.diag x}) :
    IsClosedEmbedding (centGIncl h) := by
  refine (IsClosedEmbedding.of_comp_iff
    (Set.isClosed_centralizer {d.diag x}).isClosedEmbedding_subtypeVal).1 ?_
  exact (Set.isClosed_centralizer {y}).isClosedEmbedding_subtypeVal

open Classical in
/-- **The quotient measure `μ / ν` on `G_y(F)\G_x(F)`**: the Weil measure (`IsWeilMeasure`) for the
inclusion `G_y(F) ⊆ G_x(F)`, a measure `μ` on `G_x(F)` and `ν` on `G_y(F)`, chosen by the epsilon
pattern; `0` if there is none.  For `μ`, `ν` Haar and right invariant it exists and is unique
(`weil_quotient`). -/
def gxOrbQuot (μ : Measure ↥(Subgroup.centralizer {d.diag x})) {y : ↥d.G}
    (h : Subgroup.centralizer {y} ≤ Subgroup.centralizer {d.diag x})
    (ν : Measure ↥(Subgroup.centralizer {y})) : Measure (CosetSpace (centGIncl h)) :=
  if hm : ∃ m, IsWeilMeasure (centGIncl h) μ ν m then hm.choose else 0

/-- `gxOrbQuot` is the Weil measure, for `μ`, `ν` Haar and right invariant. -/
theorem gxOrbQuot_spec (μ : Measure ↥(Subgroup.centralizer {d.diag x})) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] {y : ↥d.G}
    (h : Subgroup.centralizer {y} ≤ Subgroup.centralizer {d.diag x})
    (ν : Measure ↥(Subgroup.centralizer {y})) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] :
    IsWeilMeasure (centGIncl h) μ ν (gxOrbQuot μ h ν) := by
  classical
  have hex := (weil_quotient (centGIncl h) (continuous_centGIncl h)
    (isClosedEmbedding_centGIncl h) μ ν).exists
  unfold gxOrbQuot
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-- **Rescaling `μ` rescales `μ / ν`**: `(c μ) / ν = c (μ / ν)` for `0 < c < ∞`. -/
theorem gxOrbQuot_smul (μ : Measure ↥(Subgroup.centralizer {d.diag x})) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] {y : ↥d.G}
    (h : Subgroup.centralizer {y} ≤ Subgroup.centralizer {d.diag x})
    (ν : Measure ↥(Subgroup.centralizer {y})) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) :
    gxOrbQuot (c • μ) h ν = c • gxOrbQuot μ h ν := by
  have : (c • μ).IsHaarMeasure := Measure.IsHaarMeasure.smul μ hc0 hc
  exact IsWeilMeasure.unique (continuous_centGIncl h) (isClosedEmbedding_centGIncl h)
    (gxOrbQuot_spec (c • μ) h ν) ((gxOrbQuot_spec μ h ν).smul_left c)

end LocalField

/-! ## 2. The compact subgroup `K_x`, the weight and `θ^{G_x}_φ` (`p`-adic, as the Levi data) -/

section PAdic

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F) (x : ↥(GSpin d.QW))

/-- **A compact subgroup `K_x ⊆ G_x(F)` with `G_x(F) = (P ∩ G_x)(F) K_x` for every `P ∈ 𝒫(M)`**
(the Iwasawa decomposition of BP §1.1, p. 12, for the group `G_x` and its parabolic subgroups
`P ∩ G_x`), carried as data. -/
structure GxIwasawaK (M : Subgroup ↥d.G) where
  /-- the subgroup `K_x` -/
  K : Subgroup ↥d.G
  le_centralizer : K ≤ Subgroup.centralizer {d.diag x}
  isCompact : IsCompact (K : Set ↥d.G)
  /-- `G_x(F) = (P ∩ G_x)(F) K_x` for every `P ∈ 𝒫(M)` -/
  mul_eq : ∀ P ∈ d.parabolics M, ∀ g ∈ Subgroup.centralizer {d.diag x},
    ∃ p ∈ P, ∃ k ∈ K, g = p * k

variable {d x}

/-- **`K_x` comes from a special compact subgroup of `G'_x`**: there are a flag Levi datum `L'`
of `d' = restrictFix x hx` with `fixEmbed(L'.M) ⊆ M` and a special `K'` (`GoodK.IsSpecial`) for
`L'` with `K_x ⊆ fixEmbed(K')`.  (Special maximal compact subgroups of `G'_x(F)` map into special
maximal compact subgroups of `G_x(F)` in good position relative to `M ∩ G_x`; see the docstring of
`bp_prop_5_7_1_diag`.) -/
def GxIwasawaK.IsSpecialVia (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    {M : Subgroup ↥d.G} (Kx : d.GxIwasawaK x M) : Prop :=
  ∃ (L' : (d.restrictFix x hx).FlagLeviDatum) (K' : (d.restrictFix x hx).GoodK L'),
    K'.IsSpecial ∧ L'.M.map (d.fixEmbed hx) ≤ M ∧ Kx.K ≤ K'.K.map (d.fixEmbed hx)

namespace ReducedLeviDatum

variable (L : d.ReducedLeviDatum)

open Classical in
/-- **`H_{P ∩ G_x}(g) = H_M(m)`** (BP §1.1, p. 12, for `G_x`) for `g ∈ G_x(F)` and
`diag x ∈ L.M`, where `g = p k` with `p ∈ P` (hence `p ∈ (P ∩ G_x)(F)` since `k ∈ K_x ≤ G_x(F)`)
and `m = proj p ∈ (L.M ∩ G_x)(F)`; `0` if no such decomposition exists.  Only meaningful at
`g ∈ G_x(F)` with `diag x ∈ L.M`.  Any decomposition gives the same value (`hParGx_mul`). -/
def hParGx (Kx : d.GxIwasawaK x L.M) (P : ↥(d.parabolics L.M)) (g : ↥d.G) : L.aM :=
  if h : ∃ p : ↥(d.whittB P.2.choose P.2.choose_spec.choose), ∃ k ∈ Kx.K, g = (p : ↥d.G) * k then
    L.HM (P.2.choose_spec.choose_spec.2.proj h.choose)
  else 0

/-- **`v^{G_x}_{M ∩ G_x}(g)`** (BP §1.9–1.10, p. 36, for `G_x`): the volume, for the measure
normalized by `L.latticeMG`, in `a_M^G = a^{G_x}_{M ∩ G_x}` of the convex hull of the points
`H_{P ∩ G_x}(g)`, `P ∈ 𝒫(M)`; as `vM`, with `hParGx` in place of `hPar`. -/
def vMGx (Kx : d.GxIwasawaK x L.M) (g : ↥d.G) : ℝ :=
  Measure.hullVolume L.latticeMG
    (Set.range fun P : ↥(d.parabolics L.M) => L.aG.mkQ (L.hParGx Kx P g))

open Classical in
/-- **Beuzart-Plessis' `θ^{G_x}_φ(y)`** (Astérisque 418, §5.2, p. 109, for the group `G_x`, with
`M(y)_x = L.M ∩ G_x`; module docstring), after the cancellation of `D^{G_x}(y)^{±1/2}` and with
`ν(G_{x,y})⁻¹` absorbed in `d_c t`:
`(−1)^{dim a_M^G} ∫_{G_y(F)\G_x(F)} φ(g⁻¹ y g) v^{G_x}_{M_x}(g) d(μ / d_c t)`, integrating over
the representatives `CosetSpace.out`; `0` if `G_y(F) ⊄ G_x(F)`.  `μ` is a Haar measure on
`G_x(F)`.  It is BP's function only for `y ∈ G_x(F)` regular in `G` and `L.IsMx y`. -/
def thetaGxBP (Kx : d.GxIwasawaK x L.M) (μ : Measure ↥(Subgroup.centralizer {d.diag x}))
    (φ : ↥d.G → ℂ) (y : ↥d.G) : ℂ :=
  if h : d.centG y ≤ Subgroup.centralizer {d.diag x} then
    (-1) ^ finrank ℝ L.aMG *
      ∫ q, φ (((CosetSpace.out _ q : ↥(Subgroup.centralizer {d.diag x})) : ↥d.G)⁻¹ * y *
          (CosetSpace.out _ q : ↥(Subgroup.centralizer {d.diag x}))) *
        (L.vMGx Kx (CosetSpace.out _ q : ↥(Subgroup.centralizer {d.diag x})) : ℂ)
        ∂gxOrbQuot μ h (L.dcMeasure y)
  else 0

variable {L}

/-- **`H_{P ∩ G_x}(p k) = H_M(proj p)`** for `p` in `P` (for the flags defining `P` in `hParGx`)
and `k ∈ K_x`: any decomposition gives the value (`HM_proj_mul_of_mem`, `K_x` compact). -/
theorem hParGx_mul (Kx : d.GxIwasawaK x L.M) (P : ↥(d.parabolics L.M))
    (p : ↥(d.whittB P.2.choose P.2.choose_spec.choose)) {k : ↥d.G} (hk : k ∈ Kx.K) :
    L.hParGx Kx P ((p : ↥d.G) * k) = L.HM (P.2.choose_spec.choose_spec.2.proj p) := by
  classical
  have hex : ∃ p' : ↥(d.whittB P.2.choose P.2.choose_spec.choose), ∃ k' ∈ Kx.K,
      (p : ↥d.G) * k = (p' : ↥d.G) * k' := ⟨p, k, hk, rfl⟩
  unfold hParGx
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨k', hk', he⟩ := hex.choose_spec
  set p' := hex.choose
  set hL := P.2.choose_spec.choose_spec.2
  -- `p = p' q` with `q = k' k⁻¹ ∈ P ∩ K_x`
  have hqK : k' * k⁻¹ ∈ Kx.K := Kx.K.mul_mem hk' (Kx.K.inv_mem hk)
  have hqP : k' * k⁻¹ ∈ d.whittB P.2.choose P.2.choose_spec.choose := by
    have : k' * k⁻¹ = (p' : ↥d.G)⁻¹ * p := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← he, mul_inv_cancel_right]
    rw [this]
    exact (d.whittB _ _).mul_mem ((d.whittB _ _).inv_mem p'.2) p.2
  have hp : p = p' * ⟨k' * k⁻¹, hqP⟩ := by
    refine Subtype.ext ?_
    change (p : ↥d.G) = (p' : ↥d.G) * (k' * k⁻¹)
    rw [← mul_assoc, ← he, mul_inv_cancel_right]
  rw [hp, L.HM_proj_mul_of_mem hL Kx.isCompact p' ⟨k' * k⁻¹, hqP⟩ hqK]

/-- **`H_{P ∩ G_x}` agrees with `H_P` for a larger `IwasawaK` of `G`** on `G_x(F)`: if
`K_x ⊆ K` and `g = p k` with `k ∈ K_x`, the same decomposition computes `H_P(g)` for `K`. -/
theorem hParGx_eq_hPar (Kx : d.GxIwasawaK x L.M) (K : d.IwasawaK L.toFlagLeviDatum)
    (hK : Kx.K ≤ K.K) (P : ↥(d.parabolics L.M)) {g : ↥d.G}
    (hg : g ∈ Subgroup.centralizer {d.diag x}) :
    L.hParGx Kx P g = L.hPar K P g := by
  obtain ⟨p, hp, k, hk, rfl⟩ := Kx.mul_eq P P.2 g hg
  have hpB : p ∈ d.whittB P.2.choose P.2.choose_spec.choose :=
    P.2.choose_spec.choose_spec.1 ▸ hp
  rw [show p = ((⟨p, hpB⟩ : ↥(d.whittB P.2.choose P.2.choose_spec.choose)) : ↥d.G) from rfl,
    hParGx_mul Kx P ⟨p, hpB⟩ hk]
  exact (L.hP_eq P.2.choose_spec.choose_spec.2 K.isCompact _ ⟨p, hpB⟩ (hK hk)).symm

/-- **`v^{G_x}_{M_x} = v_M` on `G_x(F)` for a larger `IwasawaK` of `G`** (`hParGx_eq_hPar`). -/
theorem vMGx_eq_vM (Kx : d.GxIwasawaK x L.M) (K : d.IwasawaK L.toFlagLeviDatum)
    (hK : Kx.K ≤ K.K) {g : ↥d.G} (hg : g ∈ Subgroup.centralizer {d.diag x}) :
    L.vMGx Kx g = L.vM K g := by
  unfold vMGx vM
  congr 2
  funext P
  rw [hParGx_eq_hPar Kx K hK P hg]

/-- **`v^{G_x}_{M_x}` is right `K_x`-invariant** on `G_x(F)` (`hParGx_mul`). -/
theorem vMGx_mul_right (Kx : d.GxIwasawaK x L.M) {g k : ↥d.G}
    (hg : g ∈ Subgroup.centralizer {d.diag x}) (hk : k ∈ Kx.K) :
    L.vMGx Kx (g * k) = L.vMGx Kx g := by
  unfold vMGx
  congr 2
  funext P
  obtain ⟨p, hp, k₀, hk₀, rfl⟩ := Kx.mul_eq P P.2 g hg
  have hpB : p ∈ d.whittB P.2.choose P.2.choose_spec.choose :=
    P.2.choose_spec.choose_spec.1 ▸ hp
  rw [mul_assoc,
    show p = ((⟨p, hpB⟩ : ↥(d.whittB P.2.choose P.2.choose_spec.choose)) : ↥d.G) from rfl,
    hParGx_mul Kx P ⟨p, hpB⟩ (Kx.K.mul_mem hk₀ hk), hParGx_mul Kx P ⟨p, hpB⟩ hk₀]

/-- **`H_{P ∩ G_x}(m g) = H_M(m) + H_{P ∩ G_x}(g)`** for `m ∈ M` and `g ∈ G_x(F)`: with
`g = p k`, `m g = (m p) k` and `proj (m p) = m · proj p` (`hParGx_mul`). -/
theorem hParGx_mul_left (Kx : d.GxIwasawaK x L.M) (P : ↥(d.parabolics L.M)) {m g : ↥d.G}
    (hm : m ∈ L.M) (hg : g ∈ Subgroup.centralizer {d.diag x}) :
    L.hParGx Kx P (m * g) = L.HM ⟨m, hm⟩ + L.hParGx Kx P g := by
  set hL := P.2.choose_spec.choose_spec.2
  obtain ⟨p, hp, k, hk, rfl⟩ := Kx.mul_eq P P.2 g hg
  have hpB : p ∈ d.whittB P.2.choose P.2.choose_spec.choose :=
    P.2.choose_spec.choose_spec.1 ▸ hp
  have hmB : m ∈ d.whittB P.2.choose P.2.choose_spec.choose := hL.le hm
  have hmp : hL.proj ⟨m, hmB⟩ = ⟨m, hm⟩ := by
    have := hL.proj_mul ⟨m, hm⟩ (d.whittU _ _).one_mem
    simp only [mul_one] at this
    exact this
  have h1 : L.hParGx Kx P (m * p * k) = L.HM (hL.proj (⟨m, hmB⟩ * ⟨p, hpB⟩)) :=
    hParGx_mul Kx P (⟨m, hmB⟩ * ⟨p, hpB⟩) hk
  have h2 : L.hParGx Kx P (p * k) = L.HM (hL.proj ⟨p, hpB⟩) := hParGx_mul Kx P ⟨p, hpB⟩ hk
  rw [← mul_assoc, h1, h2, map_mul, HM_mul, hmp]

open Pointwise in
/-- **`v^{G_x}_{M_x}` is left `(M ∩ G_x)(F)`-invariant** on `G_x(F)` (shifting every
`H_{P ∩ G_x}` by `H_M(m)` translates the convex hull without changing its volume). -/
theorem vMGx_mul_left (Kx : d.GxIwasawaK x L.M) {m g : ↥d.G} (hm : m ∈ L.M)
    (hg : g ∈ Subgroup.centralizer {d.diag x}) :
    L.vMGx Kx (m * g) = L.vMGx Kx g := by
  have : (Set.range fun P : ↥(d.parabolics L.M) => L.aG.mkQ (L.hParGx Kx P (m * g))) =
      L.aG.mkQ (L.HM ⟨m, hm⟩) +ᵥ
        Set.range fun P : ↥(d.parabolics L.M) => L.aG.mkQ (L.hParGx Kx P g) := by
    rw [Set.vadd_set_range]
    congr 1
    funext P
    simp [hParGx_mul_left Kx P hm hg, vadd_eq_add]
  rw [vMGx, this, Measure.hullVolume_vadd]
  rfl

theorem thetaGxBP_of_not_le (Kx : d.GxIwasawaK x L.M)
    (μ : Measure ↥(Subgroup.centralizer {d.diag x})) (φ : ↥d.G → ℂ) {y : ↥d.G}
    (h : ¬ d.centG y ≤ Subgroup.centralizer {d.diag x}) : L.thetaGxBP Kx μ φ y = 0 := by
  unfold thetaGxBP
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- **`θ^{G_x}_φ` is linear in the Haar measure `μ` of `G_x(F)`**: replacing `μ` by `c μ`,
`0 < c < ∞`, multiplies it by `c` (`gxOrbQuot_smul`), for `y` with `d_c t` a Haar measure (e.g.
`L.IsMx y`; `isDcMeasure_dcMeasure`). -/
theorem thetaGxBP_smul_measure (Kx : d.GxIwasawaK x L.M)
    (μ : Measure ↥(Subgroup.centralizer {d.diag x})) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (φ : ↥d.G → ℂ) {y : ↥d.G} [(L.dcMeasure y).IsHaarMeasure]
    [(L.dcMeasure y).IsMulRightInvariant] {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) :
    L.thetaGxBP Kx (c • μ) φ y = c.toReal * L.thetaGxBP Kx μ φ y := by
  by_cases h : d.centG y ≤ Subgroup.centralizer {d.diag x}
  · unfold thetaGxBP
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h),
      gxOrbQuot_smul μ h _ hc0 hc, integral_smul_measure]
    simp only [Complex.real_smul]
    ring
  · rw [thetaGxBP_of_not_le Kx _ φ h, thetaGxBP_of_not_le Kx _ φ h, mul_zero]

end ReducedLeviDatum

end PAdic

end GGPData

end GSpinGGP
