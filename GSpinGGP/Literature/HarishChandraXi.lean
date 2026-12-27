/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.HarmonicAnalysis.HarishChandraXi
import GSpinGGP.TraceFormula.LogNormDescent
import GSpinGGP.GGP.LeviSubgroup
import GSpinGGP.TraceFormula.Basic

/-!
# Estimates for Harish-Chandra's `Ξ` function (Beuzart-Plessis §1.5; Waldspurger 2003 §II)

* **axiom** `exists_iwasawaPair_xi_le_sqrt_rho` (*derived*, identification steps only):
  `Ξ(g) ≤ C δ₀(m₀(g))^{1/2} (1 + σ(g))^D` for all `g ∈ G(F)` (Beuzart-Plessis, Astérisque 418,
  Prop. 1.5.1(ii), p. 25; Waldspurger 2003, Lemme II.4.4, p. 262, and its printed three-line proof
  from §I.1 (4), Lemme II.1.1, and Lemme II.3.2).
* **axiom** `exists_iwasawaPair_integral_oppU_xi_le` (*derived*, identification steps only):
  `δ_P(m)^{-1/2} ∫_Ū Ξ(m ū) (1 + σ(m ū))^{-D'} dū ≤ C Ξ^M(m) (1 + σ(m))^{-D}` for a standard
  parabolic `P = M U` and its opposite unipotent radical `Ū` (Waldspurger 2003, Prop. II.4.5,
  pp. 262–263; cf. Beuzart-Plessis, Prop. 1.5.1(iv), p. 25, applied to `P̄`).

The forms for an arbitrary Iwasawa datum and the log-norm `σ_G = logNormG` of the project are
theorems in `TraceFormula/XiG.lean`.  Checks: `Sanity/AxiomRedTeam/HarishChandraXi.lean`.
-/

noncomputable section

open MeasureTheory

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **`Ξ(g) ≤ C δ₀(m₀(g))^{1/2} (1 + σ(g))^D` for all `g ∈ G(F)`** (Beuzart-Plessis,
Astérisque 418, Proposition 1.5.1(ii), p. 25; Waldspurger 2003, Lemme II.4.4, p. 262).  A
*derived* axiom (identification steps only): the all-`g` statement is printed verbatim in
Beuzart-Plessis for every connected reductive `p`-adic group, and matched with our notation in the
steps below.

**Ingredients (printed).**
* R. Beuzart-Plessis, *A local trace formula for the Gan-Gross-Prasad conjecture for unitary
  groups: the Archimedean case*, Astérisque 418 (2020):
  - Setting, §1.1, p. 11: `F` is a `p`-adic field (a finite extension of `ℚ_p`) or `ℝ`, `G` is a
    connected reductive group over `F`, and "`δ_G` will stand for the modular character of `G`
    that is defined by `d_L(gg'^{-1}) = δ_G(g') d_L g` for all `g ∈ G`".
  - Log-norms, §1.2, p. 15: an abstract log-norm satisfies `σ(x) ⩾ 1`, and for an affine variety
    `X` with coordinate-ring generators `f_1, …, f_m ∈ 𝒪(X)`,
    `σ_X(x) = 1 + log (max{1, |f_1(x)|, …, |f_m(x)|})`.
  - §1.5, p. 24: `P_min` is a minimal parabolic subgroup of `G`, `K` is a maximal compact subgroup
    of `G(F)` which is special in the `p`-adic case, `G(F) = P_min(F) K`, and `Ξ^G` is defined by
    `Ξ^G(g) = (i_{P_min}^G(1, g) e_K, e_K)`.
  - Proposition 1.5.1(ii), p. 25 (verbatim):
    "Let `m_{P_min} : G(F) → M_min(F)` be any map such that `g ∈ m_{P_min}(g) U_min(F) K` for all
    `g ∈ G(F)`. Then, there exists `d > 0` such that
    `Ξ^G(g) ≪ δ_{P_min}(m_{P_min}(g))^{1/2} σ(g)^d` for all `g ∈ G(F)`."
  - Proof sentence, p. 25 (verbatim):
    "Most of these are due to Harish-Chandra. A convenient reference is [58] in the `p`-adic case
    (see Lemme II.1.1 for (i), Lemme II.4.4 for (ii), Lemme II.1.6 for (iii), Proposition II.4.5
    for (iv), Lemme II.1.5 for (v) and Lemme II.1.3 for (vi)) and [55] in the real case (see
    Theorem 30 p.339 for (i), Proposition 16(iv) p.329 for (iii), Theorem 23 p.360 for (iv),
    Proposition 31 p.340 for (v) and Proposition 16(iii) p.329 for (vi)) except concerning point
    (ii) of the proposition for which we refer the reader to [30] Lemma 85 and Corollary 1 p.108."
    (Here `[58]` is Waldspurger 2003; the "except concerning point (ii) …" clause belongs to the
    real-case list `[55]`, whereas for `p`-adic (ii) Beuzart-Plessis cites Waldspurger 2003,
    Lemme II.4.4.)
* Beuzart-Plessis's `p`-adic reference, J.-L. Waldspurger, *La formule de Plancherel pour les
  groupes `p`-adiques, d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333
  (setting §I.1, pp. 238–242: `F` non-archimedean local with finite residue field, `G` connected
  reductive, `A₀` maximal split torus, `M₀ = Z_G(A₀)`, `P₀ = M₀ U₀` minimal parabolic, `K` fixer
  of a special point in the apartment of `A₀`, `G = P₀ K`, `g = u₀(g) m₀(g) k₀(g)`,
  `‖k₁ g k₂‖ = ‖g‖`, `σ(g) = log ‖g‖`, `Ξ(g) = ∫_K δ₀(m₀(kg))^{1/2} dk` on pp. 250–251):
  Lemme II.4.4 (p. 262) states the bound only for `g = m ū` (`m ∈ M₀, ū ∈ Ū`), but its printed
  three-line proof on p. 262 proves the bound for **every** `g ∈ G`, using `g = m ū` only in its
  final equality `δ₀(m₀(m ū)) = δ₀(m) δ₀(m₀(ū))`.  The ingredients of that proof are:
  - §I.1 (4), p. 241 (**recalled without proof**, Cartan decomposition):
    `G = ⊔_{m ∈ M̄₀⁺ / M₀¹} K m K`;
  - Lemme II.1.1, p. 251 (proved in Waldspurger 2003, from Proposition I.4.3 on p. 245, which
    Waldspurger cites **without proof** from Casselman, `[C, Théorème 4.3.3]`):
    "La fonction `Ξ` est bi-invariante par `K`. Il existe `C₁, C₂ > 0` et `d ∈ ℕ` tels que pour
    tout `m ∈ M̄₀⁺`, on ait `C₁ δ₀(m)^{1/2} ⩽ Ξ(m) ⩽ C₂ δ₀(m)^{1/2} (1 + σ(m))^d`";
  - Lemme II.3.2, p. 255 (proved in Waldspurger 2003):
    "Il existe `C > 0` tel que pour tous `m ∈ M̄₀⁺`, `g ∈ K m K`, on ait l'inégalité
    `δ₀(m) ⩽ C δ₀(m₀(g))`."
  For any `g ∈ G`, choosing `h ∈ M̄₀⁺` with `g ∈ K h K` gives
  `Ξ(g) = Ξ(h) ⩽ C₂ δ₀(h)^{1/2} (1 + σ(h))^d ⩽ C₂ C^{1/2} δ₀(m₀(g))^{1/2} (1 + σ(g))^d`
  (`σ(h) = σ(g)`, since `‖k₁ g k₂‖ = ‖g‖`, p. 242).

**Steps (identifications).**
(a) *Group, minimal parabolic, and special `K_s`.* `F` (`PAdicField`) is a `p`-adic field (a
  finite extension of `ℚ_p`, non-archimedean local of characteristic `0` with finite residue field);
  `G = GSpin(W) × GSpin(V)` is connected reductive over `F`.  For full isotropic flags `F_W, F_V`,
  `P₀ = whittB F_W F_V` is the group of `F`-points of `π⁻¹(P_W) × π⁻¹(P_V)`, where `P_U ⊆ SO(U)` is
  the stabilizer of the flag; this is a parabolic subgroup (`tits_iwasawa_specialStab`, step 5).
  It is minimal.  Choose hyperbolic pairs `(e_i, f_i)` with `F_{U,i} = ⟨e_1, …, e_i⟩` and let
  `U_an = ⟨e_i, f_i⟩^⊥`.  Since the flag has length the Witt index, `U_an` is anisotropic, so the
  torus `A_U` (`e_i ↦ t_i e_i`, `f_i ↦ t_i⁻¹ f_i`) is a maximal `F`-split torus of `SO(U)`.  The
  Levi factor of `P_U` preserving `F e_i`, `F f_i` and `U_an` is `Z_{SO(U)}(A_U) = A_U × SO(U_an)`,
  whose derived group is anisotropic.  A parabolic subgroup whose Levi factor is the centralizer of
  a maximal split torus is minimal (Milne, *Algebraic Groups*, v2.00 notes, 2015, §22.142, §22.145,
  pp. 424–425; Silberger, *Introduction to Harmonic Analysis on Reductive `p`-adic Groups*,
  Princeton Univ. Press, 1979, §0.3, pp. 6–7: the standard parabolic subgroups contained in `P`
  correspond to those of its Levi factor).  `π` has central kernel `G_m`, so `P₀` is a minimal
  parabolic subgroup of `G`.  It contains the maximal split torus `A₀`, the identity component of
  the preimage of `A_W × A_V`.  The fixer `K_s` of a special point in the apartment of `A₀` is
  compact open with `G = P₀ K_s` (Beuzart-Plessis §1.5 p. 24; Waldspurger 2003 p. 240), giving an
  `IwasawaPair` `I` with `I.P = whittB F_W F_V`.
(b) *`τ₀`, `b`, and log-norm.* As in `exists_iwasawaPair_xi_sq_integrable`, `τ₀(g) = L_g` on
  `A = C(W) × C(V)` is a closed algebraic embedding `G ↪ GL(A)`, so the matrix entries of `L_g`
  and `L_{g⁻¹}` in any basis `b` generate `𝒪(G)` (since `G` is closed in `GL(A)` and
  `det(L_g)⁻¹ = det(L_{g⁻¹})`).  Choosing `b` to be an `𝒪_F`-basis of a `K_s`-stable lattice gives
  `τ₀(K_s) ⊆ GL_n(𝒪_F)` and `entryMaxNorm b d.G g = ‖g‖_W^κ` for the fixed `κ > 0` relating
  Mathlib's `‖·‖` to the normalized absolute value `|·|_F` (since `‖g‖_W ≥ 1`).  Hence
  `1 + log (entryMaxNorm b d.G g) = 1 + κ σ_W(g)` is equivalent to Beuzart-Plessis's log-norm
  `σ_G(g) = 1 + log (max{1, |f_i(g)|}) = 1 + σ_W(g) ≥ 1` (Beuzart-Plessis §1.2, p. 15), with
  `1 + σ_W(g) ≤ max(1, κ⁻¹) (1 + κ σ_W(g))`; raising to `D ∈ ℕ` (`D ≥ d`) absorbs the constant
  `max(1, κ⁻¹)^D` into `C > 0`.
(c) *`δ₀`, `I.rho`, and `I.xi`.* Beuzart-Plessis's `δ_{P_min}` (§1.1, p. 11:
  `d_L(gg'^{-1}) = δ(g') d_L g`) and Waldspurger's `δ₀ = δ_{P₀}` (p. 240: `δ_H` the module of `H`;
  p. 241: `δ₀ = δ_{P₀}`; p. 253: `δ_P(m) = |det Ad(m)|_{𝔲}|_F`) both match Mathlib's
  `Measure.modularCharacter` (`IwasawaDecomp.delta`), using the intrinsic normalized absolute value
  `|·|_F`.  Since `δ_{P₀}` is trivial on `U₀` (a union of compact subgroups) and `M₀` normalizes
  `U₀`, writing `g = u₀(g) m₀(g) k₀(g) ∈ m₀(g) U₀ K_s` gives
  `δ₀(m₀(g)) = δ_{P₀}(u₀(g) m₀(g)) = I.rho g`.  With probability Haar measure on `K_s`, `I.xi`
  equals Waldspurger's `Ξ` (and is a positive constant multiple of Beuzart-Plessis's `Ξ^G`).
(d) *All-`g` inequality.* Apply Beuzart-Plessis Prop. 1.5.1(ii) (equivalently Waldspurger 2003's
  three-line proof of Lemme II.4.4) with the choices in (a)–(c). -/
axiom exists_iwasawaPair_xi_le_sqrt_rho (d : GGPData F) (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) (hW : FW.IsFull) (hV : FV.IsFull) :
    ∃ (I : IwasawaPair ↥d.G) (_ : I.P = d.whittB FW FV)
      (b : Module.Basis (Fin (Module.finrank F d.ambient)) F d.ambient)
      (C : ℝ) (D : ℕ), 0 < C ∧ ∀ g : ↥d.G,
        I.xi g ≤ C * Real.sqrt (I.rho g) * (1 + Real.log (entryMaxNorm b d.G g)) ^ D

/-- **Integral of `Ξ` over an opposite unipotent radical** (Waldspurger 2003, Proposition II.4.5,
pp. 262–263).  Beuzart-Plessis, Astérisque 418, Proposition 1.5.1(iv), p. 25, prints the same
estimate as `δ_P(m)^{1/2} ∫_U` for an arbitrary parabolic `P`; applied to `P̄`, with
`δ_{P̄} = δ_P^{-1}` on `M`, it gives this form.  A *derived* axiom (identification steps only): a
printed statement proved for connected reductive `p`-adic groups whose hypotheses and notation are
matched with ours in the steps below.

**Ingredient (printed).** J.-L. Waldspurger, *La formule de Plancherel pour les groupes
`p`-adiques, d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333.
* Setting, §I.1, pp. 238–242: `F` non-archimedean local with finite residue field, `G` connected
  reductive; `A₀` maximal split torus, `M₀ = Z_G(A₀)`, `P₀` minimal parabolic with Levi `M₀`;
  `P = M U` standard (`P ⊃ P₀`, `M ⊃ A₀`), `P̄ = M Ū` the opposite parabolic with Levi `M`;
  `K` fixer of a special point in the apartment of `A₀`, with `G = P₀ K` and `M ∩ K` satisfying
  the same properties in `M` (so `M = (P₀ ∩ M)(M ∩ K)`; both **recalled without proof** on p. 240
  as standard Bruhat–Tits facts); Haar measures with `mes(H ∩ K) = 1`; `τ : G → GL_n(F)` algebraic
  embedding with `τ(K) ⊂ GL_n(𝒪_F)` and `σ(g) = log ‖g‖`.
* §II.1, pp. 250–252: `Ξ(g) = ∫_K δ₀(m₀(kg))^{1/2} dk`, and `Ξ^M` defined analogously on `M`
  (with `P₀ ∩ M` and `M ∩ K`).
* §II.4, p. 259 ("Soit `P = M U` un sous-groupe parabolique standard de `G`") and
  Proposition II.4.5, p. 262 (proved pp. 262–263): "Soit `d ∈ ℕ`. Il existe `d' ∈ ℕ` et `c > 0`
  tels que pour tout `m ∈ M`, on ait l'inégalité
  `δ_P(m)^{-1/2} ∫_Ū Ξ(m ū) (1 + σ(m ū))^{-d'} du ⩽ c Ξ^M(m) (1 + σ(m))^{-d}`"
  (the printed displayed statement omits the bar on `du`, writing `dū` throughout the proof on
  pp. 262–263).

**Steps (identifications).**
(a) *Standard parabolic `P = M U`, Levi `M`, opposite `Ū`, and `A₀ ⊆ M`.* `F` (`PAdicField`) is
  non-archimedean local of characteristic `0` with finite residue field; `G = GSpin(W) × GSpin(V)`
  is connected reductive.  For `L : d.FlagLeviDatum`, `L.P = whittB L.FW L.FV` is a parabolic
  subgroup `P(F)` of `G` with unipotent radical `L.U = U(F)` and Levi subgroup `L.M = M(F)`
  (`tits_iwasawa_specialStab`, step 5; `cartier_admissible_leviQuot`, steps 1–3).  `L.opp` negates
  the weights of `(L.bW, L.wtW)` and `(L.bV, L.wtV)` on the same bases, so `L.U` raises weights,
  `L.opp.U` lowers them, and `L.opp.P` is the unique opposite parabolic `P̄ = M Ū` with Levi
  `L.opp.M = L.M` (`FlagLeviDatum.opp_M`) and `P ∩ P̄ = M` (Silberger, *Introduction to Harmonic
  Analysis on Reductive `p`-adic Groups*, Princeton Univ. Press, 1979, §0.3, p. 6; Milne,
  *Algebraic Groups*, v2.00 notes, 2015, §22.149, p. 425).  For full isotropic flags `FW0, FV0`,
  `P₀ = whittB FW0 FV0` is the `F`-points of a minimal `F`-parabolic subgroup of `G`
  (`exists_iwasawaPair_xi_le_sqrt_rho`, step (a)).  Since `F` is infinite and perfect (char `0`),
  `P₀(F)` is Zariski dense in `P₀` (Silberger §0.4, p. 8; Milne §3.26, §3.30, p. 61), so
  `hP0 : d.whittB FW0 FV0 ≤ L.P` implies `P₀ ⊆ P` as algebraic `F`-groups.  Hence
  `U = R_u(P) ⊆ P₀`, `P₀ = (P₀ ∩ M) ⋉ U`, and `P₀ ∩ M` is a minimal `F`-parabolic subgroup of the
  connected reductive group `M`; choosing a maximal `F`-split torus `A₀ ⊆ P₀ ∩ M` of `M`, `A₀` is
  maximal `F`-split in `G` and `M` is the unique Levi subgroup of `P` containing `A₀` (Waldspurger
  2003, p. 238; Silberger §0.3, pp. 5–7; Milne §22.145–22.148, p. 425).  Thus `P = M U` is standard
  relative to `(A₀, P₀)`.
(b) *Special `K_s`, `I`, and `IM`.* Take `K_s` to be the fixer of a special point in the apartment
  of `A₀` (Waldspurger 2003, p. 240).  Then `K_s` is compact open with `G = P₀ K_s` (giving
  `I : IwasawaPair ↥d.G` with `I.P = d.whittB FW0 FV0`), and `M ∩ K_s` is compact open in `M` with
  `M = (P₀ ∩ M)(M ∩ K_s)` (giving `IM : IwasawaPair ↥L.M` with
  `IM.P = (d.whittB FW0 FV0).subgroupOf L.M`).  Independently, existence of an `IwasawaPair ↥L.M`
  with `IM.P = (d.whittB FW0 FV0).subgroupOf L.M` is proved in `GGP/LeviIwasawa.lean`
  (`GGPData.FlagLeviDatum.exists_iwasawaPair_of_le`, from `tits_iwasawa_specialStab`).
(c) *`τ₀`, `b`, and norm scaling.* As in `exists_iwasawaPair_xi_sq_integrable`, `τ₀(g) = L_g` on
  `A = C(W) × C(V)` is a closed algebraic embedding; an `𝒪_F`-basis `b` of a `K_s`-stable lattice
  has `τ₀(K_s) ⊆ GL_n(𝒪_F)` (hence `τ₀(M ∩ K_s) ⊆ GL_n(𝒪_F)`), and
  `1 + log (entryMaxNorm b d.G g) = 1 + κ σ(g)` for the fixed `κ > 0` relating `‖·‖` to `|·|_F`.
  With `min(1, κ) (1 + σ) ≤ 1 + κ σ ≤ max(1, κ) (1 + σ)`, passing from `1 + σ` to `1 + κ σ` on
  both sides multiplies Waldspurger's constant `c` by `min(1, κ)^{-D'} max(1, κ)^D > 0`, leaving
  `D'` unchanged.
(d) *`δ_P`, `Ξ`, `Ξ^M`, and Haar measures.* `Measure.modularCharacter` on `↥L.P` agrees with
  Waldspurger's `δ_P` (intrinsic normalized `|·|_F`, left Haar convention); `I.xi` and `IM.xi`
  equal Waldspurger's `Ξ` and `Ξ^M` (exact constant `1`); `(Measure.haar : Measure ↥L.opp.U)` is
  a positive multiple of Waldspurger's `dū`, absorbed into `C > 0` without affecting integrability.
(e) *Integrability.* For every `m ∈ M`, Waldspurger's inequality bounds the integral of the
  nonnegative function `ū ↦ Ξ(m ū) (1 + σ(m ū))^{-d'}` by a finite quantity, so the integral is
  finite.  In the proof (pp. 262–263) the statement is reduced to `m ∈ M̄₀^{M+}` through
  `M = (K ∩ M) M̄₀^{M+} (K ∩ M)`: both sides are bi-`(K ∩ M)`-invariant, and conjugation by
  `K ∩ M` preserves `dū`.  For such `m` the left-hand side `X(m)` is bounded by
  `C₄ Ξ^M(m) (1 + σ(m))^{(D_W - d')/2} ∫_Ū δ₀(m₀(ū))^{1/2} (1 + σ(ū))^{(D_W - d')/2} dū`, which
  is finite for `d'` large by Lemme II.4.2 (p. 261).  Here `D_W` is the exponent of Lemme II.4.4,
  not the Lean `D`.  Since `1 + κ σ ≥ min(1, κ) (1 + σ)`, the Lean integrand is dominated by a
  constant times Waldspurger's.  It is continuous, so it is `Integrable`. -/
axiom exists_iwasawaPair_integral_oppU_xi_le (d : GGPData F) (L : d.FlagLeviDatum)
    (FW0 : IsotropicFlag d.QW) (FV0 : IsotropicFlag d.QV)
    (hW0 : FW0.IsFull) (hV0 : FV0.IsFull) (hP0 : d.whittB FW0 FV0 ≤ L.P) :
    ∃ (I : IwasawaPair ↥d.G) (_ : I.P = d.whittB FW0 FV0)
      (IM : IwasawaPair ↥L.M) (_ : IM.P = (d.whittB FW0 FV0).subgroupOf L.M)
      (b : Module.Basis (Fin (Module.finrank F d.ambient)) F d.ambient),
      ∀ D : ℕ, ∃ (D' : ℕ) (C : ℝ), 0 < C ∧ ∀ m : ↥L.M,
        Integrable (fun u : ↥L.opp.U =>
            I.xi ((m : ↥d.G) * (u : ↥d.G)) *
              ((1 + Real.log (entryMaxNorm b d.G ((m : ↥d.G) * (u : ↥d.G)))) ^ D')⁻¹)
          (Measure.haar : Measure ↥L.opp.U) ∧
        (Real.sqrt (Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.2⟩ : ↥L.P) : ℝ))⁻¹ *
          ∫ u : ↥L.opp.U,
            I.xi ((m : ↥d.G) * (u : ↥d.G)) *
              ((1 + Real.log (entryMaxNorm b d.G ((m : ↥d.G) * (u : ↥d.G)))) ^ D')⁻¹
            ∂(Measure.haar : Measure ↥L.opp.U) ≤
          C * IM.xi m * ((1 + Real.log (entryMaxNorm b d.G (m : ↥d.G))) ^ D)⁻¹

end GSpinGGP
