/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.MGeom
import GSpinGGP.TraceFormula.HypPlaneMGeom
import GSpinGGP.TraceFormula.Lie

/-!
# The induction on `dim G` for the limit defining `m_geom` (Thesis Prop 12.1.1(i))

Thesis Prop 12.1.1(i), (12.1.4) (BP Astérisque 418, Prop 11.2.1(i), p. 240): for
`θ ∈ QC(G(F), χ)` the limit `lim_{s → 0⁺} m_{geom,s}(θ)` exists.  The thesis (§12.1, following
BP pp. 241–247) proves it by induction on `dim G` over all GGP triples.  This file fixes the shape
of that induction for `p`-adic `F`.

* **Triples with a hyperbolic-plane factor** (§1).  If `W` or `V` is a hyperbolic plane, every
  torus `T_x`, `x ∈ Γ(G,H)`, is `T_1 = A_{G,H}`, so `m_{geom,s}(θ)` does not depend on `s`
  (`mGeomS_eq_of_forall_torusOf_eq_one`) and the limit exists for every `θ`
  (`tendsto_mGeomS_of_isHypPlane_W`, `tendsto_mGeomS_of_isHypPlane_V`).  These are the triples
  excluded from the descent to the Lie algebra, and the induction reaches them through
  `restrictFix`.
* **The induction skeleton** (§2, `tendsto_mGeomS_of_mem_QC_of_steps`).  The limit holds for every
  GGP datum, every `χ` and every `θ ∈ QC d χ`, provided three step statements hold for every
  datum without a hyperbolic-plane factor:
  - (S1) away from the centre (Thesis (12.1.6)–(12.1.7) = BP (11.2.10)–(11.2.11), p. 242–243):
    for semisimple `x ∈ GSpin(W)(F)` with `x̄ ≠ 1` (i.e. `x ∉ A_{G,H}(F)`), the induction
    hypothesis for the descended datum `restrictFix x` (for all of its central characters) gives
    an invariant clopen neighbourhood `Ω` of `x` on which the limit exists for every `θ ∈ QC d χ`
    vanishing on the regular elements outside `Ω`;
  - (S2) near the centre (Thesis (12.1.9) = BP (11.2.13), pp. 243–244): granted the limit for every
    `θ ∈ QC d χ` vanishing near `1` (Thesis (12.1.8) = BP (11.2.12)), there is such a good
    invariant clopen neighbourhood of `1`;
  - (S3) gluing (the invariant partition of unity, Thesis Prop 3.5.1(ii) = BP Prop 3.1.1(ii)):
    if `θ ∈ QC d χ` vanishes on the regular elements of a set `U₀` and every semisimple
    `x ∈ GSpin(W)(F)` that is not `A_G(F)`-conjugate into the interior of `U₀` has a good invariant
    clopen neighbourhood, then the limit exists for `θ`.
  The skeleton derives (12.1.8) from (S1), (S3) and the induction hypothesis, then (12.1.4) from
  (S2), (S1) and (S3).  `G_x` is the product of `GSpin(W'_x) × GSpin(V'_x)` and a factor built from
  `H''_x` only up to the centre, so (S1) takes the induction hypothesis for all central characters
  of the descended datum rather than a statement about a direct product.
  The points `x` in (S1) range over all of `H_ss` as in the thesis, not only over `Γ(G,H)`:
  `Γ(G,H)` is not closed in a torus `T_x`, and the covering in (S3) must reach the limit points.
-/

noncomputable section

open MeasureTheory Topology Filter

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (ψ : NontrivialAddChar F)

/-! ## 1. Triples whose tori of `Γ(G,H)` are all `T_1` -/

/-- **`m_{geom,s}(θ)` does not depend on `s` when every torus of `Γ(G,H)` is `T_1`**: `Γ(G,H)` is
then the single class `[T_1]`, `|W(T_1)| = 1`, `T_1(F)/A_{G,H}(F)` is a point, and the integrand at
a central point is the germ there (`D^G = Δ = 1`, `gammaIntegrand_central`), for any `θ`. -/
theorem mGeomS_eq_of_forall_torusOf_eq_one (d : GGPData F)
    (h : ∀ x : ↥(GSpin d.QW), d.IsGammaElt x → d.torusOf x = d.torusOf 1)
    (θ : ↥d.G → ℂ) (s s' : ℝ) : mGeomS ψ d θ s = mGeomS ψ d θ s' := by
  have hsub : Subsingleton (GammaClass d) := by
    refine ⟨fun c c' => ?_⟩
    have key : ∀ c : GammaClass d, c = atomClass d := fun c => by
      refine atomClass_unique c ?_
      obtain ⟨x, hx, hxT⟩ := (Quot.out c).property
      rw [← hxT]
      exact h x hx
    rw [key c, key c']
  set t : ↥(GSpin d.QW) := ((Quotient.out (1 : d.TorusQuot (d.torusOf 1)) :
    ↥(d.torusOf 1)) : ↥(GSpin d.QW))
  have ht : IsCentralW d t :=
    d.isCentralW_of_mem_torusOf_one (Quotient.out (1 : d.TorusQuot (d.torusOf 1))).property
  have hS : ∀ s, mGeomS ψ d θ s = germ d.G d.lie d.bilin ψ θ (d.diag t) (orbitChoice d t) := by
    intro s
    unfold mGeomS
    rw [tsum_eq_single (L := SummationFilter.unconditional (GammaClass d)) (atomClass d)
      fun c hc => (hc (Subsingleton.elim _ _)).elim]
    have hT : ∀ (T : Subgroup ↥(GSpin d.QW)), T = d.torusOf 1 →
        ((weylCardOf d T : ℂ))⁻¹ * torusIntegral ψ d θ T s =
          germ d.G d.lie d.bilin ψ θ (d.diag t) (orbitChoice d t) := by
      rintro T rfl
      rw [weylCardOf_torusOf_one]
      unfold torusIntegral
      rw [integral_probHaar_torusQuot_one, gammaIntegrand_central ψ _ s t ht]
      simp
    exact hT _ out_atomClass
  rw [hS s, hS s']

/-- The limit `lim_{s → 0⁺} m_{geom,s}(θ)` exists, for every `θ`, when every torus of `Γ(G,H)` is
`T_1` (`m_{geom,s}(θ)` is constant in `s`). -/
theorem tendsto_mGeomS_of_forall_torusOf_eq_one (d : GGPData F)
    (h : ∀ x : ↥(GSpin d.QW), d.IsGammaElt x → d.torusOf x = d.torusOf 1)
    (θ : ↥d.G → ℂ) : ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  refine ⟨mGeomS ψ d θ 0, ?_⟩
  rw [show mGeomS ψ d θ = fun _ => mGeomS ψ d θ 0 from
    funext fun s => mGeomS_eq_of_forall_torusOf_eq_one ψ d h θ s 0]
  exact tendsto_const_nhds

/-- **Thesis Prop 12.1.1(i) when `W` is a hyperbolic plane**: every torus of `Γ(G,H)` is `T_1`
(`torusOf_eq_torusOf_one_of_isGammaElt`), so the limit exists for every `θ`. -/
theorem tendsto_mGeomS_of_isHypPlane_W (d : GGPData F) (hW : IsHypPlane d.QW)
    (θ : ↥d.G → ℂ) : ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  tendsto_mGeomS_of_forall_torusOf_eq_one ψ d
    (fun _ hx => d.torusOf_eq_torusOf_one_of_isGammaElt hW hx) θ

/-- **Thesis Prop 12.1.1(i) when `V` is a hyperbolic plane**: then `W` is a line, every element of
`GSpin(W)(F)` is a central scalar (`HypVAux.gspinW_mem_range`), so every `T_x` is `T_1` and the
limit exists for every `θ`. -/
theorem tendsto_mGeomS_of_isHypPlane_V (d : GGPData F) (hV : IsHypPlane d.QV)
    (θ : ↥d.G → ℂ) : ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  tendsto_mGeomS_of_forall_torusOf_eq_one ψ d
    (fun x _ => torusOf_eq_one_of_central x (HypVAux.gspinW_mem_range hV x)) θ

/-! ## 2. The induction skeleton -/

/-- **Thesis Prop 12.1.1(i), (12.1.4), from the steps of its proof** (BP Astérisque 418,
Prop 11.2.1(i), proof pp. 241–247): if the step statements (S1), (S2), (S3) below hold for every
GGP datum without a hyperbolic-plane factor, then for every GGP datum `d`, every `χ` and every
`θ ∈ QC d χ` the limit `lim_{s → 0⁺} m_{geom,s}(θ)` exists.  The proof is the thesis's induction
on `dim G` (strong induction on `d.dimG`; the descended datum `restrictFix x` has smaller
dimension for `x̄ ≠ 1`, `dimG_restrictFix_lt`); triples with a hyperbolic-plane factor are settled
outright (§1).  "Good" below means: the limit exists for every `θ ∈ QC d χ` vanishing on the
regular elements outside the set.

* (S1) **away from the centre** (Thesis (12.1.6)–(12.1.7) = BP (11.2.10)–(11.2.11), p. 242–243):
  for `x ∈ GSpin(W)(F)` semisimple with `x̄ ≠ 1`, the limit for every central character and every
  quasi-character of the descended datum `restrictFix x` gives a good invariant clopen
  neighbourhood of `x`.  Proof route for the Lean proof: descent to `G_x` on a small `G`-good
  neighbourhood (BP Lemma 11.1.1), `η^H_{x,G}` constant near `x` (`p`-adic), and the
  factorisation of `G_x` into `GSpin(W'_x) × GSpin(V'_x)` and a factor built from `H''_x`, glued
  along the centre.
* (S2) **near the centre** (Thesis (12.1.9)–(12.1.19) = BP (11.2.13)–(11.2.23), p. 243–246):
  granted the limit for every `θ ∈ QC d χ` vanishing near `1` (Thesis (12.1.8)), there is a good
  invariant clopen neighbourhood of `1`.  Proof route for the Lean proof: descent to `𝔤⁰` near
  `1` (Thesis (12.1.10), BP Lemma 11.1.2), the Lie-algebra limit for compactly supported
  quasi-characters on `𝔤⁰` away from `0` (from (12.1.8)), homogeneity (BP Prop 4.6.1(i), whose
  hypothesis is the vanishing of the germs at `0` for every regular nilpotent orbit), and, for
  each regular nilpotent orbit `O` of `𝔤⁰`, a cut-off `φ ĵ(O, ·)` whose support meets
  `Γ^Lie(G,H)` only in `0` (BP (3.4.6) for the odd-dimensional factor, which is split with a
  unique regular orbit when `G` is quasi-split), so that `m^Lie_{geom,s}(φ ĵ(O, ·))` is constant
  in `s`.
* (S3) **gluing** (Thesis Prop 3.5.1(ii), invariant partition of unity; `Γ(G,H)` compact modulo
  conjugation and `A_{G,H}(F)`): if `θ ∈ QC d χ` vanishes on the regular elements of `U₀`, and
  every semisimple `x ∈ GSpin(W)(F)` that is not `A_G(F)`-conjugate into the interior of `U₀` has
  a good invariant clopen neighbourhood, then the limit exists for `θ`.  It is used with `U₀` a
  neighbourhood of `1` (for (12.1.8)) and with `U₀ = ∅` (for the final assembly). -/
theorem tendsto_mGeomS_of_mem_QC_of_steps
    (S1 : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ (x : ↥(GSpin d.QW)) (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)),
      IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) →
      specP d.QW x ≠ 1 →
      (∀ (χ' : CentralCharOn (d.restrictFix x hx)) (θ' : ↥(d.restrictFix x hx).G → ℂ),
        θ' ∈ QC (d.restrictFix x hx) χ' →
        ∃ L : ℂ, Tendsto (mGeomS ψ (d.restrictFix x hx) θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∀ χ : CentralCharOn d, ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ d.diag x ∈ Ω ∧
        ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (S2 : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ χ : CentralCharOn d,
      (∀ θ ∈ QC d χ, VanishesNearOne d θ →
        ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
        ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (S3 : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ (χ : CentralCharOn d), ∀ θ ∈ QC d χ, ∀ U₀ : Set ↥d.G,
      (∀ g ∈ U₀, g ∈ regularSet d.G d.lie → θ g = 0) →
      (∀ x : ↥(GSpin d.QW), IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) →
        (¬ ∃ (a : ↥d.AG) (y : ↥d.G), U₀ ∈ 𝓝 (((a : ↥d.G))⁻¹ * (y * d.diag x * y⁻¹))) →
        ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ d.diag x ∈ Ω ∧
          ∀ θ' ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ' g = 0) →
            ∃ L : ℂ, Tendsto (mGeomS ψ d θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (d : GGPData F) {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) :
    ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  suffices H : ∀ n, ∀ d : GGPData F, d.dimG = n → ∀ (χ : CentralCharOn d) (θ : ↥d.G → ℂ),
      θ ∈ QC d χ → ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) from
    H _ d rfl χ θ hθ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d hn χ θ hθ
  by_cases hW : IsHypPlane d.QW
  · exact tendsto_mGeomS_of_isHypPlane_W ψ d hW θ
  by_cases hV : IsHypPlane d.QV
  · exact tendsto_mGeomS_of_isHypPlane_V ψ d hV θ
  -- the induction hypothesis for the descended datum
  have hIH : ∀ (x : ↥(GSpin d.QW)) (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)),
      specP d.QW x ≠ 1 → ∀ (χ' : CentralCharOn (d.restrictFix x hx))
        (θ' : ↥(d.restrictFix x hx).G → ℂ), θ' ∈ QC (d.restrictFix x hx) χ' →
        ∃ L : ℂ, Tendsto (mGeomS ψ (d.restrictFix x hx) θ') (𝓝[>] (0 : ℝ)) (𝓝 L) :=
    fun x hx h1 χ' θ' hθ' =>
      ih _ (hn ▸ d.dimG_restrictFix_lt hx h1) _ rfl χ' θ' hθ'
  -- `x̄ = 1` exactly for the central scalars `x ∈ A_{G,H}(F)`
  have hcen : ∀ x : ↥(GSpin d.QW), specP d.QW x = 1 → ∃ c, scalarGSpin d.QW c = x := by
    intro x hx
    have hk : x ∈ (specP d.QW).ker := hx
    rw [ker_specP d.nondeg] at hk
    exact hk
  have hAG : ∀ c : Fˣ, d.diag (scalarGSpin d.QW c) ∈ d.AG := fun c => d.AGH_le_AG ⟨c, rfl⟩
  have hS1 : ∀ (χ : CentralCharOn d) (x : ↥(GSpin d.QW))
      (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW)),
      specP d.QW x ≠ 1 → ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ d.diag x ∈ Ω ∧
        ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := fun χ x hss h1 =>
    S1 d hW hV x (isNondeg_fixedSub_of_isSS d.nondeg x hss) hss h1
      (hIH x (isNondeg_fixedSub_of_isSS d.nondeg x hss) h1) χ
  -- Thesis (12.1.8): the limit for `θ` vanishing near `1`, from S1, S3 and the induction hypothesis
  have away : ∀ θ ∈ QC d χ, VanishesNearOne d θ →
      ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    rintro θ hθ ⟨U, hU, hzero⟩
    refine S3 d hW hV χ θ hθ U hzero fun x hss hnot => hS1 χ x hss fun h1 => ?_
    obtain ⟨c, rfl⟩ := hcen x h1
    exact hnot ⟨⟨_, hAG c⟩, 1, by simpa using hU⟩
  -- Thesis (12.1.9): a good invariant clopen neighbourhood of `1`
  obtain ⟨Ω₁, hΩ₁, h1Ω₁, hgood₁⟩ := S2 d hW hV χ away
  -- assembly: central points are covered by `Ω₁` (it is `A_G(F)`-stable), the others by S1
  refine S3 d hW hV χ θ hθ ∅ (fun g hg => hg.elim) fun x hss _ => ?_
  by_cases h1 : specP d.QW x = 1
  · obtain ⟨c, rfl⟩ := hcen x h1
    refine ⟨Ω₁, hΩ₁, ?_, hgood₁⟩
    simpa using hΩ₁.2.2.2 ⟨_, hAG c⟩ 1 h1Ω₁
  · exact hS1 χ x hss h1

end GSpinGGP
