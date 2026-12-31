/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ParIndSmoothCoeff
import GSpinGGP.TraceFormula.ExplicitIntertwining

/-!
# Smooth dependence of `𝓛_{π_ν}` and of the operator sections on the twist

Let `P = M U` be a parabolic subgroup of `G = GSpin(W) × GSpin(V)`, `K` a compact subgroup with
`G(F) = P(F) K`, `σ` an admissible unitary representation of `P/U ≅ M(F)` weakly contained in the
left regular representation with central character `χ` on `A_G(F)`, and `π_ν = i_P^G(σ_{iν})` for
`ν ∈ (a_M^G)^*` (`ReducedLeviDatum.aMGDual`), realized in the compact picture
(`ParIndData.twistEquiv`).

This file proves the non-archimedean case of Thesis Lemma 9.2.3(i), (iii) and §9.4 (Beuzart-Plessis,
Astérisque 418, Lemma 7.2.2(i), (iii), pp. 163–165, and §7.5, pp. 182–183):

1. **Smoothness of `ν ↦ 𝓛_{π_ν}(e, e')`** (`ParIndData.contDiff_Lpi_twistEquiv_coe`,
   `ParIndData.contDiff_Lpi_twistEquiv`): on `(a_M^G)^*`, every `π_ν` has central character `χ` on
   `A_G(F)`, its compact-picture matrix coefficients lie in `𝒞^w(A_G(F)\G(F), χ⁻¹)` and are
   bi-invariant under a fixed compact open subgroup `K''` independent of `ν`.  Hence
   `𝓛_{π_ν}(e, e')` equals the truncated integral over `{|λ| ≤ c₀}` for a single `c₀`
   (`exists_xiIntegral_eq_xiTrunc`),
   and differentiation under the integral sign (`hasFTaylorSeriesUpToOn_integral_of_le_bound`) using
   the derivative bounds of `TraceFormula/ParIndSmoothCoeff.lean` and the integrable majorants of
   `TraceFormula/XiIntegral.lean` (`exists_integrable_majorant`) gives `ContDiff ℝ ∞`.
2. **The form on operators and the sandwich `S L_π T`** (`GGPData.LpiOp`, `GGPData.LpiSandwichOn`):
   `LpiOp π T = ∫^* Tr(π(h⁻¹) T) ξ(h) dh` extends `𝓛_π` to operators (`LpiOp_smulRight`,
   `LpiOp_eq_sum_Lpi`), and `LpiSandwichOn W S T` realizes `S L_π T` (`LpiSandwichOn_apply`,
   `LpiSandwichOn_smulRight`, `LpiOp_LpiSandwichOn` when `m(π) ≤ 1`).
3. **Smoothness of `T²_ν = 𝓛_{π_ν}(T¹_ν) T⁰_ν` and `T³_ν = T¹_ν L_{π_ν} T⁰_ν`**
   (`ParIndData.contDiff_LpiOp_section`, `ParIndData.contDiff_LpiOp_smul_section`,
   `ParIndData.isBiInvariantSection_LpiOp_smul`, `ParIndData.contDiff_LpiSandwich_section`,
   `ParIndData.isBiInvariantSection_LpiSandwich`): for smooth `K'`-bi-invariant sections `T⁰, T¹`,
   both derived sections are `C^∞` on `(a_M^G)^*` and `K'`-bi-invariant.

**Three cases.**  The file binds `[PAdicField F]`, inherited from `TraceFormula/XiIntegral.lean`,
`TraceFormula/ExplicitIntertwining.lean`, and `TraceFormula/ParIndSmoothCoeff.lean`.

* `GGPData.LpiOp`, `ParIndData.contDiff_Lpi_twistEquiv`: unified in statement (over `ℝ` and `ℂ`,
  `contDiff_Lpi_twistEquiv` follows from Beuzart-Plessis Lemma 1.5.3(ii), Lemma 2.3.1(ii), and
  Prop. 7.1.1 via elliptic regularization).
* `GGPData.LpiSandwichOn`, `contDiff_LpiOp_smul_section`, `contDiff_LpiSandwich_section`:
  non-archimedean finite-rank formulation via `K'`-bi-invariant operators; over `ℝ` and `ℂ`, the
  counterpart is Beuzart-Plessis Lemma 7.2.2(iii), p. 164, on `End(π)^∞ ≅ π^∞ ⊗̂_p \overline{π^∞}`
  with the strong topology.
-/

open MeasureTheory Topology Filter Module
open scoped InnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Central character and membership in `𝒞^w` along `(a_M^G)^*` -/

namespace ParIndData

variable {d : GGPData F} (D : d.ParIndData) (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-- Along the central-character-preserving slice `(a_M^G)^*`, the induced representations
`i_P^G(σ_{iν})` all have central character `χ` on `A_G(F)`. -/
theorem hasCentralChar_parInd_unramTwist {χ : CentralCharOn d}
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) =
      ((χ.toHom a : Circle) : ℂ) • 1)
    (ν : ↥L.aMGDual) :
    HasCentralChar (d.parInd (D.unramTwist L hL ν)) d.AG (fun a => (χ.toHom a : ℂ)) := by
  intro a
  refine (D.unramTwist L hL ν).rho_ext fun f => ?_
  change (D.unramTwist L hL ν).rho (a : ↥d.G) (f : (D.unramTwist L hL ν).Hil) =
    ((χ.toHom a : Circle) : ℂ) • (f : (D.unramTwist L hL ν).Hil)
  rw [rho_coe, ← UniformSpace.Completion.coe_smul]
  congr 1
  refine Subtype.ext (funext fun g => ?_)
  change (D.unramTwist L hL ν).toFun f (g * a) = ((χ.toHom a : Circle) : ℂ) •
    (D.unramTwist L hL ν).toFun f g
  have hcomm : g * (a : ↥d.G) = (a : ↥d.G) * g :=
    Subgroup.mem_center_iff.1 (d.AG_le_center a.property) g
  rw [hcomm]
  let aP : ↥D.P := ⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩
  have hδ : D.toIwasawaDecomp.delta aP = 1 :=
    D.toIwasawaDecomp.delta_eq_one_of_central aP fun p =>
      Subtype.ext (Subgroup.mem_center_iff.1 (d.AG_le_center a.property) p)
  have hproj : hL.proj aP = ⟨(a : ↥d.G), L.AG_le_M a.property⟩ :=
    hL.proj_coe ⟨(a : ↥d.G), L.AG_le_M a.property⟩
  have hchar : L.charQuot hL ν (QuotientGroup.mk aP) = 1 := by
    rw [ReducedLeviDatum.charQuot_mk, hproj]
    exact L.unitaryUnramChar_eq_one_of_mem_AG ν.property a.property
  have h1 := (D.unramTwist L hL ν).apply_mul_of_mem ((D.unramTwist L hL ν).toFun_mem f) aP g
  change (D.unramTwist L hL ν).toFun f ((a : ↥d.G) * g) = _ at h1
  rw [h1]
  change ((Real.sqrt (D.toIwasawaDecomp.delta aP) : ℝ) : ℂ) •
    ((L.charQuot hL ν (QuotientGroup.mk aP) : Circle) : ℂ) •
      D.σ.ρ (QuotientGroup.mk aP) ((D.unramTwist L hL ν).toFun f g) = _
  rw [hδ, Real.sqrt_one, Complex.ofReal_one, one_smul, hchar, Circle.coe_one, one_smul, hχ a]
  rfl

/-- Matrix coefficients of `i_P^G(σ_{iν})` for `ν ∈ (a_M^G)^*` are `χ⁻¹`-equivariant. -/
theorem isChiEquivariant_matCoeff_unramTwist {χ : CentralCharOn d}
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) =
      ((χ.toHom a : Circle) : ℂ) • 1)
    (ν : ↥L.aMGDual) (e e' : (d.parInd (D.unramTwist L hL ν)).H) :
    IsChiEquivariant d χ (d.matCoeff (d.parInd (D.unramTwist L hL ν)) e e') := by
  intro a g
  have hcc := D.hasCentralChar_parInd_unramTwist L hL hχ ν a
  have h3 : (d.parInd (D.unramTwist L hL ν)).ρ ((a : ↥d.G) * g) e' =
      ((χ.toHom a : Circle) : ℂ) • (d.parInd (D.unramTwist L hL ν)).ρ g e' := by
    rw [map_mul, hcc]
    rfl
  rw [matCoeff, h3, inner_smul_left, ← Circle.coe_inv_eq_conj]
  rfl

/-- Matrix coefficients of `f, f' ∈ D.preFix K'` in the compact picture lie in
`𝒞^w(A_G(F)\G(F), χ⁻¹)` for all `ν ∈ (a_M^G)^*`. -/
theorem matCoeff_twistEquiv_coe_mem_weakSchwartzChi {χ : CentralCharOn d} (IW : d.IwasawaDatum)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) =
      ((χ.toHom a : Circle) : ℂ) • 1)
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {f f' : D.Pre} (hf : f ∈ D.preFix K') (hf' : f' ∈ D.preFix K') (ν : ↥L.aMGDual) :
    d.matCoeff (d.parInd (D.unramTwist L hL ν))
      (D.twistEquiv L hL ν (f : D.Hil)) (D.twistEquiv L hL ν (f' : D.Hil)) ∈
      d.WeakSchwartzChi χ IW := by
  obtain ⟨K'', hK''o, _, _, _, hfix⟩ := D.exists_compactOpen_twistEquiv_mem_fixedSpace L hL hK'o
  have hfK : (f : D.Hil) ∈ fixedSpace (d.parInd D) K' := fun k hk => by
    change D.rho k (f : D.Hil) = (f : D.Hil); rw [rho_coe, hf k hk]
  have hf'K : (f' : D.Hil) ∈ fixedSpace (d.parInd D) K' := fun k hk => by
    change D.rho k (f' : D.Hil) = (f' : D.Hil); rw [rho_coe, hf' k hk]
  obtain ⟨C, _, hbd⟩ := D.exists_norm_iteratedFDeriv_matCoeff_aMGDual_coe_le L hL IW hσ hK'o 0
  refine mem_weakSchwartzChi_of_isOpen hK''o
    (d.isBiInvariant_matCoeff (hfix ν _ hfK) (hfix ν _ hf'K))
    (D.isChiEquivariant_matCoeff_unramTwist L hL hχ ν _ _) (n := 0) ?_
  refine hasWeakGrowth_iff.2 ⟨C * ‖f‖ * ‖f'‖, fun g => ?_⟩
  have h0 := hbd f hf f' hf' ν g
  rw [norm_iteratedFDeriv_zero] at h0
  simpa only [mul_assoc] using h0

/-- Matrix coefficients of `K'`-fixed vectors in the compact picture lie in
`𝒞^w(A_G(F)\G(F), χ⁻¹)` for all `ν ∈ (a_M^G)^*` when `σ` is admissible. -/
theorem matCoeff_twistEquiv_mem_weakSchwartzChi {χ : CentralCharOn d} (IW : d.IwasawaDatum)
    (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) =
      ((χ.toHom a : Circle) : ℂ) • 1)
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G))
    {e e' : (d.parInd D).H} (he : e ∈ fixedSpace (d.parInd D) K')
    (he' : e' ∈ fixedSpace (d.parInd D) K') (ν : ↥L.aMGDual) :
    d.matCoeff (d.parInd (D.unramTwist L hL ν))
      (D.twistEquiv L hL ν e) (D.twistEquiv L hL ν e') ∈
      d.WeakSchwartzChi χ IW :=
  D.of_preFix_pair
    (fun (u v : D.Hil) =>
      d.matCoeff (d.parInd (D.unramTwist L hL ν))
        (D.twistEquiv L hL ν u) (D.twistEquiv L hL ν v) ∈ d.WeakSchwartzChi χ IW)
    hσ_adm hK'o hK'c
    (fun _ hf _ hf' => D.matCoeff_twistEquiv_coe_mem_weakSchwartzChi L hL IW hσ hχ hK'o hf hf' ν)
    he he'

/-! ## 2. Smoothness of `ν ↦ 𝓛_{π_ν}(e, e')` on `(a_M^G)^*` -/

/-- **Smoothness of `ν ↦ 𝓛_{π_ν}(U_ν f, U_ν f')`** on `(a_M^G)^*` for `f, f' ∈ D.preFix K'`
(Thesis Lemma 9.2.3(i); Beuzart-Plessis, Lemma 7.2.2(i), pp. 163–164). -/
theorem contDiff_Lpi_twistEquiv_coe {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) =
      ((χ.toHom a : Circle) : ℂ) • 1)
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {f f' : D.Pre} (hf : f ∈ D.preFix K') (hf' : f' ∈ D.preFix K') :
    ContDiff ℝ ∞ fun ν : ↥L.aMGDual =>
      d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν))
        (D.twistEquiv L hL ν (f : D.Hil)) (D.twistEquiv L hL ν (f' : D.Hil)) := by
  -- Step 1: obtain a single compact open `K''` and truncation radius `c₀` independent of `ν`.
  obtain ⟨K'', hK''o, hK''c, _, _, hfix⟩ := D.exists_compactOpen_twistEquiv_mem_fixedSpace L hL hK'o
  have hfK : (f : D.Hil) ∈ fixedSpace (d.parInd D) K' := fun k hk => by
    change D.rho k (f : D.Hil) = (f : D.Hil); rw [rho_coe, hf k hk]
  have hf'K : (f' : D.Hil) ∈ fixedSpace (d.parInd D) K' := fun k hk => by
    change D.rho k (f' : D.Hil) = (f' : D.Hil); rw [rho_coe, hf' k hk]
  have hbi : ∀ ν : ↥L.aMGDual, IsBiInvariant K''
      (d.matCoeff (d.parInd (D.unramTwist L hL ν))
        (D.twistEquiv L hL ν (f : D.Hil)) (D.twistEquiv L hL ν (f' : D.Hil))) := fun ν =>
    d.isBiInvariant_matCoeff (hfix ν _ hfK) (hfix ν _ hf'K)
  obtain ⟨c₀, _, htrunc⟩ := d.exists_xiIntegral_eq_xiTrunc ψ K'' hK''o hK''c
  let S : Set d.HmodAGH := {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ≤ c₀}
  have hS_meas : MeasurableSet S := by
    have hlam : Continuous fun q : d.HmodAGH => d.lam (Quotient.out q) :=
      continuous_comp_out_of_invariant _ d.continuous_lam fun h a ha => by
        rw [d.lam_mul, d.lam_eq_zero_of_mem_AGH (Subgroup.mem_subgroupOf.1 ha), add_zero]
    exact (isClosed_le hlam.norm continuous_const).measurableSet
  -- Rewrite `Lpi` as a fixed set integral over `S`.
  let coeff : ↥L.aMGDual → ↥d.G → ℂ := fun ν g =>
    d.matCoeff (d.parInd (D.unramTwist L hL ν))
      (D.twistEquiv L hL ν (f : D.Hil)) (D.twistEquiv L hL ν (f' : D.Hil)) g
  let F_int : ↥L.aMGDual → d.HmodAGH → ℂ := fun ν q =>
    coeff ν (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q)
  have heq : (fun ν : ↥L.aMGDual => d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν))
      (D.twistEquiv L hL ν (f : D.Hil)) (D.twistEquiv L hL ν (f' : D.Hil))) =
      fun ν => ∫ q, F_int ν q ∂((Measure.haar : Measure d.HmodAGH).restrict S) := by
    funext ν
    exact htrunc χ IW _ (D.matCoeff_twistEquiv_coe_mem_weakSchwartzChi L hL IW hσ hχ hK'o hf hf' ν)
      (hbi ν) c₀ le_rfl
  rw [heq]
  -- Step 2: collect the `n`-th derivative bounds and integrable majorants on `S`.
  have hcd : ∀ g : ↥d.G, ContDiff ℝ ∞ fun ν : ↥L.aMGDual => coeff ν g := fun g =>
    (D.contDiff_matCoeff_twistEquiv_coe L hL f f' g).comp L.aMGDual.subtypeL.contDiff
  have hcd_int : ∀ q : d.HmodAGH, ContDiff ℝ ∞ fun ν : ↥L.aMGDual => F_int ν q := fun q =>
    (hcd _).mul contDiff_const
  choose C hC0 hCbd using fun n : ℕ =>
    D.exists_norm_iteratedFDeriv_matCoeff_aMGDual_coe_le L hL IW hσ hK'o n
  choose B hBint hB0 hBle using fun n : ℕ => exists_integrable_majorant (d := d) IW n c₀
  let bound : ℕ → d.HmodAGH → ℝ := fun n q => (C n * ‖f‖ * ‖f'‖) * B n q
  -- Step 3: apply `hasFTaylorSeriesUpToOn_integral_of_le_bound`.
  have hts : HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : ℕ∞ω)
      (fun ν : ↥L.aMGDual => ∫ q, F_int ν q ∂((Measure.haar : Measure d.HmodAGH).restrict S))
      (fun ν n => ∫ q, ftaylorSeries ℝ (fun x => F_int x q) ν n
        ∂((Measure.haar : Measure d.HmodAGH).restrict S)) Set.univ := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := bound) isOpen_univ ?_ ?_ ?_ ?_
    · -- Measurability: `q ↦ ftaylorSeries ℝ (F_int · q) ν i` is continuous on `d.HmodAGH`.
      intro ν _ i _
      have hconst_K : ∀ (h : ↥d.H) (u : ↥d.H), (u : ↥d.G) ∈ K'' →
          iteratedFDeriv ℝ i (fun x : ↥L.aMGDual => coeff x (h * u : ↥d.H)) ν =
            iteratedFDeriv ℝ i (fun x : ↥L.aMGDual => coeff x (h : ↥d.H)) ν := fun h u hu => by
        congr 1; funext x; exact (hbi x u hu h).2
      have hcont_H : Continuous fun h : ↥d.H =>
          iteratedFDeriv ℝ i (fun x : ↥L.aMGDual => coeff x (h : ↥d.H)) ν :=
        (isLocallyConstant_of_mul_right_invariant (K := K''.subgroupOf d.H)
          (hK''o.preimage continuous_subtypeVal) fun h u hu => hconst_K h u hu).continuous
      have hinv_H : ∀ (h : ↥d.H) (a : ↥d.H), a ∈ d.AGHinH →
          iteratedFDeriv ℝ i (fun x : ↥L.aMGDual => coeff x ((h * a : ↥d.H) : ↥d.G)) ν =
            iteratedFDeriv ℝ i (fun x : ↥L.aMGDual => coeff x (h : ↥d.H)) ν := fun h a ha => by
        congr 1; funext x
        have haAG : (a : ↥d.G) ∈ d.AG := d.AGH_le_AG (Subgroup.mem_subgroupOf.1 ha)
        have hcomm : (h : ↥d.G) * (a : ↥d.G) = (a : ↥d.G) * (h : ↥d.G) :=
          Subgroup.mem_center_iff.1 (d.AG_le_center haAG) h
        change d.matCoeff (d.parInd (D.unramTwist L hL x))
            (D.twistEquiv L hL x (f : D.Hil)) (D.twistEquiv L hL x (f' : D.Hil))
            ((h : ↥d.G) * (a : ↥d.G)) =
          d.matCoeff (d.parInd (D.unramTwist L hL x))
            (D.twistEquiv L hL x (f : D.Hil)) (D.twistEquiv L hL x (f' : D.Hil)) (h : ↥d.G)
        rw [hcomm, D.isChiEquivariant_matCoeff_unramTwist L hL hχ x _ _ ⟨a, haAG⟩ (h : ↥d.G),
          χ.trivial_AGH _ (Subgroup.mem_subgroupOf.1 ha), inv_one, Circle.coe_one, one_mul]
      have hcont_Q : Continuous fun q : d.HmodAGH =>
          iteratedFDeriv ℝ i (fun x : ↥L.aMGDual => coeff x (Quotient.out q : ↥d.H)) ν :=
        continuous_comp_out_of_invariant _ hcont_H hinv_H
      have hxi_Q : Continuous fun q : d.HmodAGH => d.xi ψ.toAddChar (Quotient.out q) :=
        continuous_comp_out_of_invariant _ (d.continuous_xi ψ) fun h a ha => by
          rw [d.xi_mul, d.xi_eq_one_of_mem_AGH' ψ.toAddChar a (Subgroup.mem_subgroupOf.1 ha),
            mul_one]
      have hcont_F : Continuous fun q : d.HmodAGH => ftaylorSeries ℝ (fun x => F_int x q) ν i := by
        have hsmul : (fun q : d.HmodAGH => ftaylorSeries ℝ (fun x => F_int x q) ν i) =
            fun q => d.xi ψ.toAddChar (Quotient.out q) •
              iteratedFDeriv ℝ i (fun x : ↥L.aMGDual => coeff x (Quotient.out q : ↥d.H)) ν := by
          funext q
          change iteratedFDeriv ℝ i (fun x => coeff x (Quotient.out q : ↥d.H) *
            d.xi ψ.toAddChar (Quotient.out q)) ν = _
          have h1 : (fun x : ↥L.aMGDual => coeff x (Quotient.out q : ↥d.H) *
              d.xi ψ.toAddChar (Quotient.out q)) =
              fun x => d.xi ψ.toAddChar (Quotient.out q) • coeff x (Quotient.out q : ↥d.H) := by
            funext x; rw [smul_eq_mul, mul_comm]
          rw [h1, iteratedFDeriv_const_smul_apply' ((hcd _).contDiffAt.of_le (by simp))]
        rw [hsmul]
        exact hxi_Q.smul hcont_Q
      exact hcont_F.aestronglyMeasurable
    · -- Uniform derivative bound on `S`.
      refine ae_restrict_of_forall_mem hS_meas fun q hq ν _ i _ => ?_
      change ‖iteratedFDeriv ℝ i (fun x => coeff x (Quotient.out q : ↥d.H) *
        d.xi ψ.toAddChar (Quotient.out q)) ν‖ ≤ bound i q
      have h1 : (fun x : ↥L.aMGDual => coeff x (Quotient.out q : ↥d.H) *
          d.xi ψ.toAddChar (Quotient.out q)) =
          fun x => d.xi ψ.toAddChar (Quotient.out q) • coeff x (Quotient.out q : ↥d.H) := by
        funext x; rw [smul_eq_mul, mul_comm]
      rw [h1, iteratedFDeriv_const_smul_apply' ((hcd _).contDiffAt.of_le (by simp)), norm_smul,
        xi, Circle.norm_coe, one_mul]
      calc ‖iteratedFDeriv ℝ i (fun x : ↥L.aMGDual => coeff x (Quotient.out q : ↥d.H)) ν‖
          ≤ C i * ‖f‖ * ‖f'‖ * IW.xiHC (Quotient.out q : ↥d.H) *
              d.logNormModAG (Quotient.out q : ↥d.H) ^ i := hCbd i f hf f' hf' ν _
        _ = (C i * ‖f‖ * ‖f'‖) * (IW.xiHC (Quotient.out q : ↥d.H) *
              d.logNormModAG (Quotient.out q : ↥d.H) ^ i) := by ring
        _ ≤ (C i * ‖f‖ * ‖f'‖) * B i q :=
            mul_le_mul_of_nonneg_left (hBle i q hq)
              (mul_nonneg (mul_nonneg (hC0 i) (norm_nonneg f)) (norm_nonneg f'))
    · -- Integrability of the majorant on `S`.
      intro i _
      exact ((hBint i).const_mul (C i * ‖f‖ * ‖f'‖)).integrableOn
    · -- Smoothness in `ν` for every `q`.
      exact Eventually.of_forall fun q =>
        hasFTaylorSeriesUpToOn_univ_iff.2 (hcd_int q).ftaylorSeries
  exact contDiffOn_univ.1 hts.contDiffOn

/-- **Smoothness of `ν ↦ 𝓛_{π_ν}(U_ν e, U_ν e')`** on `(a_M^G)^*` for smooth vectors
`e, e' ∈ (i_P^G(σ))^∞` when `σ` is admissible and weakly contained in the left regular
representation (Thesis Lemma 9.2.3(i); Beuzart-Plessis, Lemma 7.2.2(i), pp. 163–164). -/
theorem contDiff_Lpi_twistEquiv {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) =
      ((χ.toHom a : Circle) : ℂ) • 1)
    {e e' : (d.parInd D).H} (he : e ∈ localSmoothVectors F (d.parInd D))
    (he' : e' ∈ localSmoothVectors F (d.parInd D)) :
    ContDiff ℝ ∞ fun ν : ↥L.aMGDual =>
      d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν))
        (D.twistEquiv L hL ν e) (D.twistEquiv L hL ν e') := by
  rw [localSmoothVectors_of_isUltrametricDist] at he he'
  obtain ⟨U₁, hU₁, h₁⟩ := (mem_smoothVectors_iff _).1 he
  obtain ⟨U₂, hU₂, h₂⟩ := (mem_smoothVectors_iff _).1 he'
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨K', hK'o, hK'c, hK'le⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _
    ((hU₁.inter hU₂).mem_nhds ⟨U₁.one_mem, U₂.one_mem⟩)
  have heK : e ∈ fixedSpace (d.parInd D) K' := fun k hk => h₁ k (hK'le hk).1
  have he'K : e' ∈ fixedSpace (d.parInd D) K' := fun k hk => h₂ k (hK'le hk).2
  exact D.of_preFix_pair
    (fun (u v : D.Hil) => ContDiff ℝ ∞ fun ν : ↥L.aMGDual =>
      d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν))
        (D.twistEquiv L hL ν u) (D.twistEquiv L hL ν v))
    hσ_adm hK'o hK'c
    (fun f hf f' hf' => D.contDiff_Lpi_twistEquiv_coe L hL ψ IW hσ hχ hK'o hf hf')
    heK he'K

end ParIndData

/-! ## 3. The form `𝓛_π` on operators and the sandwich `S L_π T` -/

section Operators

variable (d : GGPData F) (χ : CentralCharOn d) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)

/-- **The form `𝓛_π` on operators** (Thesis §9.2; Beuzart-Plessis, Astérisque 418, §7.2, p. 162):
`𝓛_π(T) = ∫^*_{H(F)/A_{G,H}(F)} Tr(π(h⁻¹) T) ξ(h) dh`. -/
def LpiOp (π : UnitaryRep ↥d.G) (T : π.H →L[ℂ] π.H) : ℂ :=
  d.xiIntegral χ ψ IW (fun g => hilbertTrace (π.ρ g⁻¹ ∘L T))

/-- On a rank-one operator `T_{e, e'}(x) = ⟪e', x⟫ e`, `𝓛_π(T_{e, e'}) = 𝓛_π(e, e')`. -/
theorem LpiOp_smulRight (π : UnitaryRep ↥d.G) (e e' : π.H) :
    d.LpiOp χ ψ IW π ((innerSL ℂ e').smulRight e) = d.Lpi χ ψ IW π e e' := by
  unfold LpiOp Lpi
  congr 1
  funext g
  have hcomp : π.ρ g⁻¹ ∘L (innerSL ℂ e').smulRight e = (innerSL ℂ e').smulRight (π.ρ g⁻¹ e) := by
    ext v; simp
  rw [hcomp, hilbertTrace_innerSL_smulRight, d.matCoeff_eq_inner_inv]

/-- Naturality of `LpiOp` under unitary equivalences. -/
theorem LpiOp_conj {π π' : UnitaryRep ↥d.G} (U : π.H ≃ₗᵢ[ℂ] π'.H)
    (hU : ∀ g v, U (π.ρ g v) = π'.ρ g (U v)) (T : π.H →L[ℂ] π.H) :
    d.LpiOp χ ψ IW π' (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap) = d.LpiOp χ ψ IW π T := by
  unfold LpiOp
  congr 1
  funext g
  have heq : π'.ρ g⁻¹ ∘L (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      U.toContinuousLinearEquiv.toContinuousLinearMap ∘L (π.ρ g⁻¹ ∘L T) ∘L
      U.toContinuousLinearEquiv.symm.toContinuousLinearMap := by
    ext v
    change π'.ρ g⁻¹ (U (T (U.symm v))) = U (π.ρ g⁻¹ (T (U.symm v)))
    exact (hU g⁻¹ _).symm
  rw [heq, hilbertTrace_conj]

/-- Evaluation of a finite sum of continuous linear maps. -/
private theorem clm_sum_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {ι : Type*} (s : Finset ι)
    (f : ι → E →L[ℂ] H) (v : E) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v :=
  map_sum (ContinuousLinearMap.apply ℂ H v) f s

/-- Complex scalar multiplication of `ℝ`-smooth maps is `ℝ`-smooth. -/
private theorem contDiff_complex_smul {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    {f : E → ℂ} {g : E → H} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => f x • g x :=
  have hbil : IsBoundedBilinearMap ℂ (fun p : ℂ × H => p.1 • p.2) := isBoundedBilinearMap_smul
  (hbil.contDiff.restrict_scalars ℝ).comp (hf.prodMk hg)

/-- `smulRight` of `ℝ`-smooth families of functionals and vectors is `ℝ`-smooth. -/
private theorem contDiff_smulRight_real {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : E → H →L[ℂ] ℂ} {g : E → H} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => (f x).smulRight (g x) :=
  ((isBoundedBilinearMap_smulRight (𝕜 := ℂ) (E := H) (F := H)).contDiff.restrict_scalars ℝ).comp
    (hf.prodMk hg)

/-- A `K'`-bi-invariant operator maps into `fixedSpace π K'`, and its adjoint does too. -/
private theorem biInvariant_mem_fixedSpace {G : Type*} [Group G] [TopologicalSpace G]
    {π : UnitaryRep G} {K' : Subgroup G} {T : π.H →L[ℂ] π.H}
    (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T) :
    (∀ v, T v ∈ fixedSpace π K') ∧ (∀ v, T.adjoint v ∈ fixedSpace π K') := by
  refine ⟨fun v k hk => DFunLike.congr_fun (hT k hk).1 v, fun v k hk => ?_⟩
  refine ext_inner_right ℂ fun x => ?_
  have hin : ⟪π.ρ k⁻¹ (π.ρ k (T.adjoint v)), π.ρ k⁻¹ x⟫_ℂ = ⟪π.ρ k (T.adjoint v), x⟫_ℂ :=
    π.isUnitary.inner_map_map k⁻¹ _ _
  have hcancel : π.ρ k⁻¹ (π.ρ k (T.adjoint v)) = T.adjoint v := by
    change (π.ρ k⁻¹ * π.ρ k) (T.adjoint v) = _; rw [← map_mul, inv_mul_cancel, map_one]; rfl
  rw [← hin, hcancel, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (inner ℂ v) (DFunLike.congr_fun (hT k⁻¹ (K'.inv_mem hk)).2 x)

/-- Expansion of a `K'`-bi-invariant operator in an orthonormal basis of `fixedSpace π K'`. -/
private theorem biInvariant_eq_sum_smulRight {G : Type*} [Group G] [TopologicalSpace G]
    {π : UnitaryRep G} {K' : Subgroup G} {T : π.H →L[ℂ] π.H}
    (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T)
    [FiniteDimensional ℂ (fixedSpace π K')] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ↥(fixedSpace π K')) :
    T = ∑ i : ι, (innerSL ℂ (b i : π.H)).smulRight (T (b i)) := by
  have hfix := biInvariant_mem_fixedSpace hT
  ext v
  rw [clm_sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  -- Write `v = w + u` with `w ∈ fixedSpace π K'` and `u ∈ (fixedSpace π K')ᗮ`.
  have : CompleteSpace ↥(fixedSpace π K') := FiniteDimensional.completeSpace ℂ _
  obtain ⟨w, hw, u, hu, rfl⟩ := (fixedSpace π K').exists_add_mem_mem_orthogonal v
  have hTu : T u = 0 := by
    refine ext_inner_left ℂ fun y => ?_
    rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
    exact Submodule.inner_right_of_mem_orthogonal (hfix.2 y) hu
  have hw_eq : w = ∑ i : ι, ⟪(b i : π.H), w⟫_ℂ • (b i : π.H) := by
    have h := b.sum_repr ⟨w, hw⟩
    exact (congrArg Subtype.val h).symm.trans (by simp [OrthonormalBasis.repr_apply_apply])
  have hinner : ∀ i : ι, ⟪(b i : π.H), w + u⟫_ℂ = ⟪(b i : π.H), w⟫_ℂ := fun i => by
    rw [inner_add_right, Submodule.inner_right_of_mem_orthogonal (b i).property hu, add_zero]
  simp_rw [hinner]
  rw [map_add, hTu, add_zero]
  conv_lhs => rw [hw_eq]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul T _ _

/-- Trace of `π(g⁻¹) ∘ T` for a `K'`-bi-invariant operator in an orthonormal basis of `π^{K'}`. -/
private theorem hilbertTrace_rho_inv_comp_biInvariant {G : Type*} [Group G] [TopologicalSpace G]
    {π : UnitaryRep G} {K' : Subgroup G} {T : π.H →L[ℂ] π.H}
    (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T)
    [FiniteDimensional ℂ (fixedSpace π K')] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ↥(fixedSpace π K')) (g : G) :
    hilbertTrace (π.ρ g⁻¹ ∘L T) = ∑ i : ι, ⟪(b i : π.H), π.ρ g⁻¹ (T (b i))⟫_ℂ := by
  have hsum : π.ρ g⁻¹ ∘L T = ∑ i : ι, (innerSL ℂ (b i : π.H)).smulRight (π.ρ g⁻¹ (T (b i))) := by
    conv_lhs => rw [biInvariant_eq_sum_smulRight hT b]
    ext v
    rw [ContinuousLinearMap.comp_apply, clm_sum_apply, clm_sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [hsum]
  have htr : ∀ (s : Finset ι),
      hilbertTrace (∑ i ∈ s, (innerSL ℂ (b i : π.H)).smulRight (π.ρ g⁻¹ (T (b i)))) =
        ∑ i ∈ s, ⟪(b i : π.H), π.ρ g⁻¹ (T (b i))⟫_ℂ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        hilbertTrace_add (TauCeti.smulRight_mem_nuclearOperators _ _)
          (Submodule.sum_mem _ fun j _ => TauCeti.smulRight_mem_nuclearOperators _ _),
        hilbertTrace_innerSL_smulRight, ih]
  exact htr Finset.univ

/-- **Basis formula for `LpiOp`**: for a `K'`-bi-invariant operator `T` whose basis matrix
coefficients lie in `𝒞^w`, `LpiOp π T = ∑ᵢ 𝓛_π(T bᵢ, bᵢ)`. -/
theorem LpiOp_eq_sum_Lpi {π : UnitaryRep ↥d.G} {K' : Subgroup ↥d.G}
    {T : π.H →L[ℂ] π.H} (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T)
    [FiniteDimensional ℂ (fixedSpace π K')] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ↥(fixedSpace π K'))
    (hmem : ∀ i, d.matCoeff π (T (b i)) (b i) ∈ d.WeakSchwartzChi χ IW) :
    d.LpiOp χ ψ IW π T = ∑ i : ι, d.Lpi χ ψ IW π (T (b i)) (b i) := by
  have heq : (fun g => hilbertTrace (π.ρ g⁻¹ ∘L T)) =
      ∑ i : ι, d.matCoeff π (T (b i)) (b i) := funext fun g => by
    rw [hilbertTrace_rho_inv_comp_biInvariant hT b g, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (d.matCoeff_eq_inner_inv _ _ g).symm
  rw [LpiOp, heq]
  exact xiIntegral_sum ψ Finset.univ fun i _ => hmem i

/-- **The operator sandwich `S L_π T`** relative to a finite-dimensional subspace `W ⊆ π.H`
(Thesis Lemma 9.2.3(ii)–(iii); Beuzart-Plessis, Astérisque 418, §7.2, pp. 163–165, and §7.5,
p. 183): in an orthonormal basis `(bᵢ)` of `W`,
`S L_π T = ∑ᵢ ∑ⱼ 𝓛_π(bⱼ, bᵢ) • (⟪bⱼ, T ·⟫ • S bᵢ)`. -/
def LpiSandwichOn (π : UnitaryRep ↥d.G) (W : Submodule ℂ π.H) [FiniteDimensional ℂ W]
    (S T : π.H →L[ℂ] π.H) : π.H →L[ℂ] π.H :=
  let b := stdOrthonormalBasis ℂ ↥W
  ∑ i, ∑ j, d.Lpi χ ψ IW π (b j : π.H) (b i : π.H) •
    ((innerSL ℂ (b j : π.H) ∘L T).smulRight (S (b i : π.H)))

/-- Finite additivity in the first slot of `𝓛_π` on a subspace `W`. -/
private theorem Lpi_sum_left {π : UnitaryRep ↥d.G} {W : Submodule ℂ π.H}
    (hadd : ∀ a₁ ∈ W, ∀ a₂ ∈ W, ∀ c ∈ W, d.Lpi χ ψ IW π (a₁ + a₂) c =
      d.Lpi χ ψ IW π a₁ c + d.Lpi χ ψ IW π a₂ c)
    {κ : Type*} (s : Finset κ) (u : κ → π.H) (hu : ∀ k ∈ s, u k ∈ W)
    {c : π.H} (hc : c ∈ W) :
    d.Lpi χ ψ IW π (∑ k ∈ s, u k) c = ∑ k ∈ s, d.Lpi χ ψ IW π (u k) c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using d.Lpi_smul_left ψ IW (χ := χ) (π := π) 0 0 c
  | insert k s hk ih =>
    have hs := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      hadd _ (hu k (Finset.mem_insert_self k s)) _ (W.sum_mem hs) _ hc, ih hs]

/-- Finite additivity in the second slot of `𝓛_π` on a subspace `W`. -/
private theorem Lpi_sum_right {π : UnitaryRep ↥d.G} {W : Submodule ℂ π.H}
    (hadd' : ∀ a ∈ W, ∀ c₁ ∈ W, ∀ c₂ ∈ W, d.Lpi χ ψ IW π a (c₁ + c₂) =
      d.Lpi χ ψ IW π a c₁ + d.Lpi χ ψ IW π a c₂)
    {κ : Type*} (s : Finset κ) {a : π.H} (ha : a ∈ W)
    (u : κ → π.H) (hu : ∀ k ∈ s, u k ∈ W) :
    d.Lpi χ ψ IW π a (∑ k ∈ s, u k) = ∑ k ∈ s, d.Lpi χ ψ IW π a (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using d.Lpi_smul_right ψ IW (χ := χ) (π := π) 0 a 0
  | insert k s hk ih =>
    have hs := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      hadd' _ ha _ (hu k (Finset.mem_insert_self k s)) _ (W.sum_mem hs), ih hs]

/-- Action of `LpiSandwichOn` in an arbitrary orthonormal basis of `W` (showing independence of the
basis when `T` maps into `W` and `𝓛_π` is sesquilinear on `W`). -/
theorem LpiSandwichOn_apply_eq_sum {π : UnitaryRep ↥d.G} {W : Submodule ℂ π.H}
    [FiniteDimensional ℂ W] {S T : π.H →L[ℂ] π.H}
    (hT : ∀ v, T v ∈ W)
    (hadd : ∀ a₁ ∈ W, ∀ a₂ ∈ W, ∀ c ∈ W, d.Lpi χ ψ IW π (a₁ + a₂) c =
      d.Lpi χ ψ IW π a₁ c + d.Lpi χ ψ IW π a₂ c)
    (hadd' : ∀ a ∈ W, ∀ c₁ ∈ W, ∀ c₂ ∈ W, d.Lpi χ ψ IW π a (c₁ + c₂) =
      d.Lpi χ ψ IW π a c₁ + d.Lpi χ ψ IW π a c₂)
    {ι : Type*} [Fintype ι] (b' : OrthonormalBasis ι ℂ ↥W) (v : π.H) :
    d.LpiSandwichOn χ ψ IW π W S T v =
      ∑ i : ι, d.Lpi χ ψ IW π (T v) (b' i : π.H) • S (b' i : π.H) := by
  let b := stdOrthonormalBasis ℂ ↥W
  -- First collapse the inner sum over `j` using `T v = ∑ j, ⟪b j, T v⟫ • b j`.
  have hTv : T v = ∑ j, ⟪(b j : π.H), T v⟫_ℂ • (b j : π.H) := by
    have h := b.sum_repr ⟨T v, hT v⟩
    exact (congrArg Subtype.val h).symm.trans (by simp [OrthonormalBasis.repr_apply_apply])
  have hstep1 : d.LpiSandwichOn χ ψ IW π W S T v =
      ∑ i, d.Lpi χ ψ IW π (T v) (b i : π.H) • S (b i : π.H) := by
    unfold LpiSandwichOn
    dsimp only
    rw [clm_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [clm_sum_apply]
    have hinner : ∑ j, (d.Lpi χ ψ IW π (b j : π.H) (b i : π.H) •
        ((innerSL ℂ (b j : π.H) ∘L T).smulRight (S (b i : π.H)))) v =
        (∑ j, d.Lpi χ ψ IW π (b j : π.H) (b i : π.H) * ⟪(b j : π.H), T v⟫_ℂ) •
          S (b i : π.H) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      change d.Lpi χ ψ IW π (b j : π.H) (b i : π.H) •
          (⟪(b j : π.H), T v⟫_ℂ • S (b i : π.H)) = _
      rw [smul_smul]
    rw [hinner]
    congr 1
    conv_rhs => rw [hTv]
    rw [Lpi_sum_left d χ ψ IW hadd Finset.univ _
      (fun j _ => W.smul_mem _ (b j).property) (b i).property]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [d.Lpi_smul_left, mul_comm]
  rw [hstep1]
  -- Change basis from `b` to `b'`.
  have hb_exp : ∀ i, (b i : π.H) = ∑ k : ι, ⟪(b' k : π.H), (b i : π.H)⟫_ℂ • (b' k : π.H) :=
    fun i => (congrArg Subtype.val (b'.sum_repr (b i))).symm.trans
      (by simp [OrthonormalBasis.repr_apply_apply])
  have hS_exp : ∀ i, S (b i : π.H) = ∑ l : ι, ⟪(b' l : π.H), (b i : π.H)⟫_ℂ • S (b' l : π.H) :=
    fun i => by conv_lhs => rw [hb_exp i]; rw [map_sum]; simp [map_smul]
  have hL_exp : ∀ i, d.Lpi χ ψ IW π (T v) (b i : π.H) =
      ∑ k : ι, conj ⟪(b' k : π.H), (b i : π.H)⟫_ℂ * d.Lpi χ ψ IW π (T v) (b' k : π.H) :=
    fun i => by
      conv_lhs => rw [hb_exp i]
      rw [Lpi_sum_right d χ ψ IW hadd' Finset.univ (hT v) _
        (fun k _ => W.smul_mem _ (b' k).property)]
      exact Finset.sum_congr rfl fun k _ => d.Lpi_smul_right ψ IW _ _ _
  calc ∑ i, d.Lpi χ ψ IW π (T v) (b i : π.H) • S (b i : π.H)
      = ∑ i, ∑ k : ι, ∑ l : ι,
          (conj ⟪(b' k : π.H), (b i : π.H)⟫_ℂ * ⟪(b' l : π.H), (b i : π.H)⟫_ℂ) •
            (d.Lpi χ ψ IW π (T v) (b' k : π.H) • S (b' l : π.H)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hL_exp i, hS_exp i, Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_smul, smul_smul]; congr 1; ring
    _ = ∑ k : ι, ∑ l : ι,
          (∑ i, ⟪(b i : π.H), (b' k : π.H)⟫_ℂ * ⟪(b' l : π.H), (b i : π.H)⟫_ℂ) •
            (d.Lpi χ ψ IW π (T v) (b' k : π.H) • S (b' l : π.H)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_conj_symm]
    _ = ∑ k : ι, d.Lpi χ ψ IW π (T v) (b' k : π.H) • S (b' k : π.H) := by
        classical
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · have h1 : ∑ i, ⟪(b i : π.H), (b' k : π.H)⟫_ℂ * ⟪(b' k : π.H), (b i : π.H)⟫_ℂ = 1 := by
            have := b.sum_inner_mul_inner (b' k) (b' k)
            rw [orthonormal_iff_ite.1 b'.orthonormal k k] at this
            simp only [↓reduceIte] at this
            change ∑ i, ⟪(b' k : π.H), (b i : π.H)⟫_ℂ * ⟪(b i : π.H), (b' k : π.H)⟫_ℂ = 1 at this
            simpa only [mul_comm] using this
          rw [h1, one_smul]
        · intro l _ hlk
          have h0 : ∑ i, ⟪(b i : π.H), (b' k : π.H)⟫_ℂ * ⟪(b' l : π.H), (b i : π.H)⟫_ℂ = 0 := by
            have := b.sum_inner_mul_inner (b' l) (b' k)
            rw [orthonormal_iff_ite.1 b'.orthonormal l k] at this
            simp only [hlk, ↓reduceIte] at this
            change ∑ i, ⟪(b' l : π.H), (b i : π.H)⟫_ℂ * ⟪(b i : π.H), (b' k : π.H)⟫_ℂ = 0 at this
            simpa only [mul_comm] using this
          rw [h0, zero_smul]
        · intro hk; exact absurd (Finset.mem_univ k) hk

/-- **`LpiSandwichOn` is `K'`-bi-invariant whenever `S` and `T` are.** -/
theorem biInvariant_LpiSandwichOn {π : UnitaryRep ↥d.G} {W : Submodule ℂ π.H}
    [FiniteDimensional ℂ W] {K' : Subgroup ↥d.G} {S T : π.H →L[ℂ] π.H}
    (hS : ∀ k ∈ K', π.ρ k ∘L S = S ∧ S ∘L π.ρ k = S)
    (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T) :
    ∀ k ∈ K', π.ρ k ∘L d.LpiSandwichOn χ ψ IW π W S T = d.LpiSandwichOn χ ψ IW π W S T ∧
      d.LpiSandwichOn χ ψ IW π W S T ∘L π.ρ k = d.LpiSandwichOn χ ψ IW π W S T := by
  intro k hk
  let b := stdOrthonormalBasis ℂ ↥W
  have happ : ∀ v, d.LpiSandwichOn χ ψ IW π W S T v =
      ∑ i, ∑ j, d.Lpi χ ψ IW π (b j : π.H) (b i : π.H) •
        ⟪(b j : π.H), T v⟫_ℂ • S (b i : π.H) := fun v => by
    unfold LpiSandwichOn
    dsimp only
    rw [clm_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [clm_sum_apply]
    refine Finset.sum_congr rfl fun j _ => rfl
  constructor <;> ext v
  · rw [ContinuousLinearMap.comp_apply, happ v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]
    exact congrArg (fun x => _ • _ • x) (DFunLike.congr_fun (hS k hk).1 _)
  · rw [ContinuousLinearMap.comp_apply, happ (π.ρ k v), happ v]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show T (π.ρ k v) = T v from DFunLike.congr_fun (hT k hk).2 v]

/-- **Rank-one property on operators** (Thesis Lemma 9.2.3(ii); Beuzart-Plessis Lemma 7.2.2(ii),
p. 164): when `m(π) ≤ 1`, `𝓛_π(S L_π T) = 𝓛_π(S) 𝓛_π(T)` for `K'`-bi-invariant operators `S, T`. -/
theorem LpiOp_LpiSandwichOn {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π)
    (hm : mult ψ d π ≤ 1) {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    [FiniteDimensional ℂ (fixedSpace π K')] {S T : π.H →L[ℂ] π.H}
    (hS : ∀ k ∈ K', π.ρ k ∘L S = S ∧ S ∘L π.ρ k = S)
    (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T) :
    d.LpiOp χ ψ IW π (d.LpiSandwichOn χ ψ IW π (fixedSpace π K') S T) =
      d.LpiOp χ ψ IW π S * d.LpiOp χ ψ IW π T := by
  let W := fixedSpace π K'
  let b := stdOrthonormalBasis ℂ ↥W
  have hW_sm : W ≤ localSmoothVectors F π :=
    (fixedSpace_le_smoothVectors π hK'o).trans (localSmoothVectors_of_isUltrametricDist π).ge
  have hST_bi := d.biInvariant_LpiSandwichOn χ ψ IW (W := W) hS hT
  have hST_fix := (biInvariant_mem_fixedSpace hST_bi).1
  have hS_fix := (biInvariant_mem_fixedSpace hS).1
  have hT_fix := (biInvariant_mem_fixedSpace hT).1
  rw [d.LpiOp_eq_sum_Lpi χ ψ IW hST_bi b (fun i =>
      d.matCoeff_mem_weakSchwartzChi IW hπ (hW_sm (hST_fix _)) (hW_sm (b i).property)),
    d.LpiOp_eq_sum_Lpi χ ψ IW hS b (fun i =>
      d.matCoeff_mem_weakSchwartzChi IW hπ (hW_sm (hS_fix _)) (hW_sm (b i).property)),
    d.LpiOp_eq_sum_Lpi χ ψ IW hT b (fun i =>
      d.matCoeff_mem_weakSchwartzChi IW hπ (hW_sm (hT_fix _)) (hW_sm (b i).property))]
  calc ∑ j, d.Lpi χ ψ IW π (d.LpiSandwichOn χ ψ IW π W S T (b j : π.H)) (b j : π.H)
      = ∑ j, ∑ i, d.Lpi χ ψ IW π (T (b j : π.H)) (b i : π.H) *
          d.Lpi χ ψ IW π (S (b i : π.H)) (b j : π.H) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hadd : ∀ a₁ ∈ W, ∀ a₂ ∈ W, ∀ c ∈ W, d.Lpi χ ψ IW π (a₁ + a₂) c =
            d.Lpi χ ψ IW π a₁ c + d.Lpi χ ψ IW π a₂ c := fun a₁ ha₁ a₂ ha₂ c hc =>
          d.Lpi_add_left ψ IW hπ (hW_sm ha₁) (hW_sm ha₂) (hW_sm hc)
        rw [d.LpiSandwichOn_apply_eq_sum χ ψ IW hT_fix hadd
          (fun a ha c₁ hc₁ c₂ hc₂ => d.Lpi_add_right ψ IW hπ (hW_sm ha) (hW_sm hc₁) (hW_sm hc₂))
          b (b j : π.H)]
        rw [Lpi_sum_left d χ ψ IW hadd Finset.univ _
          (fun i _ => W.smul_mem _ (hS_fix _)) (b j).property]
        exact Finset.sum_congr rfl fun i _ => d.Lpi_smul_left ψ IW _ _ _
    _ = ∑ j, ∑ i, d.Lpi χ ψ IW π (S (b i : π.H)) (b i : π.H) *
          d.Lpi χ ψ IW π (T (b j : π.H)) (b j : π.H) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, d.Lpi_mul_Lpi ψ IW hπ hm (hW_sm (hS_fix _)) (hW_sm (b j).property)
          (hW_sm (hT_fix _)) (hW_sm (b i).property)]
    _ = (∑ i, d.Lpi χ ψ IW π (S (b i : π.H)) (b i : π.H)) *
          (∑ j, d.Lpi χ ψ IW π (T (b j : π.H)) (b j : π.H)) := by
        rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

end Operators

/-! ## 4. Smoothness of the sections `T²_ν = 𝓛_ν(T¹_ν) T⁰_ν` and `T³_ν = T¹_ν L_ν T⁰_ν` -/

namespace ParIndData

variable {d : GGPData F} (D : d.ParIndData) (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-- Basis expansion of `LpiOp π_ν (twistConj ν T)` for a `K''`-bi-invariant operator `T` when
`twistEquiv ν` commutes with `K''`. -/
private theorem LpiOp_twistConj_eq_sum {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) =
      ((χ.toHom a : Circle) : ℂ) • 1)
    {K'' : Subgroup ↥d.G} (hK''o : IsOpen (K'' : Set ↥d.G)) (hK''c : IsCompact (K'' : Set ↥d.G))
    [FiniteDimensional ℂ (fixedSpace (d.parInd D) K'')]
    (ν : ↥L.aMGDual)
    (hcomm : ∀ u ∈ K'', ∀ v, D.twistEquiv L hL ν ((d.parInd D).ρ u v) =
      (d.parInd (D.unramTwist L hL ν)).ρ u (D.twistEquiv L hL ν v))
    {T : (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT_biν : ∀ k ∈ K'', (d.parInd (D.unramTwist L hL ν)).ρ k ∘L D.twistConj L hL ν T =
      D.twistConj L hL ν T ∧
      D.twistConj L hL ν T ∘L (d.parInd (D.unramTwist L hL ν)).ρ k = D.twistConj L hL ν T) :
    let b := stdOrthonormalBasis ℂ ↥(fixedSpace (d.parInd D) K'')
    d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν T) =
      ∑ i, ∑ j, ⟪(b j : (d.parInd D).H), T (b i : (d.parInd D).H)⟫_ℂ *
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν))
          (D.twistEquiv L hL ν (b j : (d.parInd D).H))
          (D.twistEquiv L hL ν (b i : (d.parInd D).H)) := by
  intro b
  set π := d.parInd (D.unramTwist L hL ν)
  set U := D.twistEquiv L hL ν
  let W := fixedSpace (d.parInd D) K''
  have hT_bi0 : ∀ k ∈ K'', (d.parInd D).ρ k ∘L T = T ∧ T ∘L (d.parInd D).ρ k = T := by
    intro k hk
    obtain ⟨h1, h2⟩ := hT_biν k hk
    constructor <;> refine ContinuousLinearMap.ext fun v => U.injective ?_
    · change U ((d.parInd D).ρ k (T v)) = U (T v)
      rw [hcomm k hk]
      have := DFunLike.congr_fun h1 (U v)
      simpa [twistConj_apply, U] using this
    · change U (T ((d.parInd D).ρ k v)) = U (T v)
      have := DFunLike.congr_fun h2 (U v)
      simpa [twistConj_apply, U, ← hcomm k hk] using this
  let eW : ↥W ≃ₗᵢ[ℂ] ↥(fixedSpace π K'') :=
    { toLinearEquiv := LinearEquiv.ofBijective
        ((U.toLinearMap.comp W.subtype).codRestrict (fixedSpace π K'') fun x k hk => by
          change π.ρ k (U x.val) = U x.val
          rw [← hcomm k hk, x.property k hk])
        ⟨fun x y h => Subtype.ext (U.injective (congrArg Subtype.val h)), fun y =>
          ⟨⟨U.symm y.val, fun k hk => U.injective (by
            rw [hcomm k hk, U.apply_symm_apply, y.property k hk])⟩,
            Subtype.ext (U.apply_symm_apply y.val)⟩⟩
      norm_map' := fun x => U.norm_map x.val }
  have : FiniteDimensional ℂ (fixedSpace π K'') := eW.toLinearEquiv.finiteDimensional
  let bν := b.map eW
  have hbν : ∀ i, (bν i : π.H) = U (b i : (d.parInd D).H) := fun _ => rfl
  have hmem_W : ∀ x ∈ W, ∀ y ∈ W, d.matCoeff π (U x) (U y) ∈ d.WeakSchwartzChi χ IW :=
    fun _ hx _ hy => D.matCoeff_twistEquiv_mem_weakSchwartzChi L hL IW hσ_adm hσ hχ hK''o hK''c
      hx hy ν
  have hT_mem : ∀ i, d.matCoeff π (D.twistConj L hL ν T (bν i)) (bν i) ∈
      d.WeakSchwartzChi χ IW := fun i => by
    rw [hbν, twistConj_apply, U.symm_apply_apply]
    exact hmem_W _ ((biInvariant_mem_fixedSpace hT_bi0).1 (b i : (d.parInd D).H)) _ (b i).property
  rw [d.LpiOp_eq_sum_Lpi χ ψ IW hT_biν bν hT_mem]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbν, twistConj_apply, U.symm_apply_apply]
  have hTbi : T (b i : (d.parInd D).H) ∈ W :=
    (biInvariant_mem_fixedSpace hT_bi0).1 (b i : (d.parInd D).H)
  have hexp : T (b i : (d.parInd D).H) =
      ∑ j, ⟪(b j : (d.parInd D).H), T (b i : (d.parInd D).H)⟫_ℂ • (b j : (d.parInd D).H) :=
    (congrArg Subtype.val (b.sum_repr ⟨_, hTbi⟩)).symm.trans
      (by simp [OrthonormalBasis.repr_apply_apply])
  conv_lhs => rw [hexp, map_sum]
  have hmc : d.matCoeff π (∑ j, U (⟪(b j : (d.parInd D).H),
      T (b i : (d.parInd D).H)⟫_ℂ • (b j : (d.parInd D).H))) (U (b i : (d.parInd D).H)) =
      ∑ j, ⟪(b j : (d.parInd D).H), T (b i : (d.parInd D).H)⟫_ℂ •
        d.matCoeff π (U (b j : (d.parInd D).H)) (U (b i : (d.parInd D).H)) := by
    funext g
    simp only [matCoeff, map_smul, inner_sum, inner_smul_right, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  rw [Lpi, hmc, xiIntegral_sum ψ Finset.univ (fun j _ =>
    Submodule.smul_mem _ _ (hmem_W _ (b j).property _ (b i).property))]
  exact Finset.sum_congr rfl fun j _ => by rw [xiIntegral_smul, Lpi]

/-- **Smoothness of `ν ↦ 𝓛_{π_ν}(T₁_ν)`** on `(a_M^G)^*` for a smooth `K'`-bi-invariant section
`T₁` (Thesis Lemma 9.2.3(i) and §9.4; Beuzart-Plessis §7.5, p. 182). -/
theorem contDiff_LpiOp_section {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) =
      ((χ.toHom a : Circle) : ℂ) • 1)
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {T₁ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT₁_cd : ContDiff ℝ ∞ fun ν : ↥L.aMGDual => T₁ ν)
    (hT₁_bi : D.IsBiInvariantSection L hL K' T₁) :
    ContDiff ℝ ∞ fun ν : ↥L.aMGDual =>
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν (T₁ ν)) := by
  obtain ⟨K'', hK''o, hK''c, hK''le, hcomm, _⟩ :=
    D.exists_compactOpen_twistEquiv_mem_fixedSpace L hL hK'o
  have : FiniteDimensional ℂ (fixedSpace (d.parInd D) K'') :=
    (d.isAdmissible_parInd D hσ_adm) K'' hK''o hK''c
  let W := fixedSpace (d.parInd D) K''
  let b := stdOrthonormalBasis ℂ ↥W
  have heq : (fun ν : ↥L.aMGDual =>
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν (T₁ ν))) =
      fun ν : ↥L.aMGDual => ∑ i, ∑ j, ⟪(b j : (d.parInd D).H), T₁ ν (b i : (d.parInd D).H)⟫_ℂ *
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν))
          (D.twistEquiv L hL ν (b j : (d.parInd D).H))
          (D.twistEquiv L hL ν (b i : (d.parInd D).H)) := funext fun ν =>
    D.LpiOp_twistConj_eq_sum L hL ψ IW hσ_adm hσ hχ hK''o hK''c ν
      (fun u hu v => hcomm ν u hu v) (fun k hk => hT₁_bi ν k (hK''le hk))
  rw [heq]
  have hW_sm : W ≤ localSmoothVectors F (d.parInd D) :=
    (fixedSpace_le_smoothVectors (d.parInd D) hK''o).trans
      (localSmoothVectors_of_isUltrametricDist (d.parInd D)).ge
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.mul ?_ ?_
  · let eval : ((d.parInd D).H →L[ℂ] (d.parInd D).H) →L[ℝ] ℂ :=
      ((innerSL ℂ (b j : (d.parInd D).H)).comp
        (ContinuousLinearMap.apply ℂ (d.parInd D).H (b i : (d.parInd D).H))).restrictScalars ℝ
    exact eval.contDiff.comp hT₁_cd
  · exact D.contDiff_Lpi_twistEquiv L hL ψ IW hσ_adm hσ hχ
      (hW_sm (b j).property) (hW_sm (b i).property)

/-- **Smoothness of `T²_ν = 𝓛_{π_ν}(T¹_ν) T⁰_ν`** on `(a_M^G)^*` (Thesis §9.4; Beuzart-Plessis
§7.5, p. 182). -/
theorem contDiff_LpiOp_smul_section {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) =
      ((χ.toHom a : Circle) : ℂ) • 1)
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {T₀ T₁ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT₀_cd : ContDiff ℝ ∞ fun ν : ↥L.aMGDual => T₀ ν)
    (hT₁_cd : ContDiff ℝ ∞ fun ν : ↥L.aMGDual => T₁ ν)
    (hT₁_bi : D.IsBiInvariantSection L hL K' T₁) :
    ContDiff ℝ ∞ fun ν : ↥L.aMGDual =>
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν (T₁ ν)) • T₀ ν :=
  contDiff_complex_smul
    (D.contDiff_LpiOp_section L hL ψ IW hσ_adm hσ hχ hK'o hT₁_cd hT₁_bi) hT₀_cd

/-- **`T²_ν = 𝓛_{π_ν}(T¹_ν) T⁰_ν` is a `K'`-bi-invariant section whenever `T⁰` is.** -/
theorem isBiInvariantSection_LpiOp_smul {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {K' : Subgroup ↥d.G}
    {T₀ T₁ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT₀_bi : D.IsBiInvariantSection L hL K' T₀) :
    D.IsBiInvariantSection L hL K' fun ν =>
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν (T₁ ν)) • T₀ ν := by
  intro ν k hk
  obtain ⟨h1, h2⟩ := hT₀_bi ν k hk
  have hconj : D.twistConj L hL ν
      (d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν (T₁ ν)) • T₀ ν) =
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν (T₁ ν)) •
        D.twistConj L hL ν (T₀ ν) := by
    ext v; simp [twistConj_apply]
  rw [hconj]
  constructor <;> ext v
  · simp [DFunLike.congr_fun h1 v]
  · simp [DFunLike.congr_fun h2 v]

/-- **The compact-picture section `T³_ν = T¹_ν L_{π_ν} T⁰_ν`** relative to a finite-dimensional
fixed space `W = (i_P^G(σ))^{K''}`:
`T³_ν = ∑ᵢ ∑ⱼ 𝓛_{π_ν}(U_ν bⱼ, U_ν bᵢ) • ((⟪bⱼ, T⁰_ν ·⟫) • T¹_ν bᵢ)`. -/
def lpiSandwichSection (χ : CentralCharOn d) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (W : Submodule ℂ (d.parInd D).H) [FiniteDimensional ℂ W]
    (T₁ T₀ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H)
    (ν : L.aMDual) : (d.parInd D).H →L[ℂ] (d.parInd D).H :=
  let b := stdOrthonormalBasis ℂ ↥W
  ∑ i, ∑ j,
    d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν))
      (D.twistEquiv L hL ν (b j : (d.parInd D).H))
      (D.twistEquiv L hL ν (b i : (d.parInd D).H)) •
    ((innerSL ℂ (b j : (d.parInd D).H) ∘L T₀ ν).smulRight (T₁ ν (b i : (d.parInd D).H)))

/-- Generic conjugation formula for a double sum of rank-one operators under a linear isometry. -/
private theorem conj_sum_smulRight {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] {ι : Type*} [Fintype ι]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (c : ι → ι → ℂ) (b : ι → H₁) (T₁ T₀ : H₁ →L[ℂ] H₁) (v : H₂) :
    U ((∑ i, ∑ j, c i j • ((innerSL ℂ (b j) ∘L T₀).smulRight (T₁ (b i)))) (U.symm v)) =
      ∑ i, ∑ j, c i j • ⟪U (b j), U (T₀ (U.symm v))⟫_ℂ • U (T₁ (b i)) := by
  rw [clm_sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clm_sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change U (c i j • ⟪b j, T₀ (U.symm v)⟫_ℂ • T₁ (b i)) = _
  rw [map_smul, map_smul, ← U.inner_map_map]

/-- Linear isometry equivalence between a submodule and its image under a linear isometry
equivalence. -/
private def submoduleLinearIsometryEquiv {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (W : Submodule ℂ H₁) : ↥W ≃ₗᵢ[ℂ] ↥(W.map U.toLinearMap) where
  toLinearEquiv := LinearEquiv.ofBijective
    ((U.toLinearMap.comp W.subtype).codRestrict (W.map U.toLinearMap) fun x =>
      ⟨x.val, x.property, rfl⟩)
    ⟨fun x y h => Subtype.ext (U.injective (congrArg Subtype.val h)),
      fun y => by rcases y.property with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  norm_map' x := U.norm_map x.val

/-- Generic algebraic collapse of a conjugated double basis sum into a single sum in the
transported orthonormal basis. -/
private theorem conj_sum_eq_mapped_basis_sum {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (W : Submodule ℂ H₁) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ↥W) (bν : OrthonormalBasis ι ℂ ↥(W.map U.toLinearMap))
    (hbν : ∀ i, (bν i : H₂) = U (b i : H₁))
    (Φ : H₂ → H₂ → ℂ)
    (hadd : ∀ a₁ ∈ W.map U.toLinearMap, ∀ a₂ ∈ W.map U.toLinearMap, ∀ c ∈ W.map U.toLinearMap,
      Φ (a₁ + a₂) c = Φ a₁ c + Φ a₂ c)
    (hsmul : ∀ (a : ℂ) (x y : H₂), Φ (a • x) y = a * Φ x y)
    (T₁ T₀ : H₁ →L[ℂ] H₁) (T₁' T₀' : H₂ →L[ℂ] H₂)
    (hT₁' : ∀ x, T₁' (U x) = U (T₁ x)) (hT₀' : ∀ v, T₀' v = U (T₀ (U.symm v)))
    (hT₀W : ∀ v, T₀ v ∈ W) (v : H₂) :
    ∑ i, ∑ j, Φ (U (b j : H₁)) (U (b i : H₁)) •
      ⟪U (b j : H₁), U (T₀ (U.symm v))⟫_ℂ • U (T₁ (b i : H₁)) =
      ∑ i, Φ (T₀' v) (bν i : H₂) • T₁' (bν i : H₂) := by
  have hT₀'W : T₀' v ∈ W.map U.toLinearMap := ⟨T₀ (U.symm v), hT₀W _, (hT₀' v).symm⟩
  have hTv : T₀' v = ∑ j, ⟪(bν j : H₂), T₀' v⟫_ℂ • (bν j : H₂) :=
    (congrArg Subtype.val (bν.sum_repr ⟨_, hT₀'W⟩)).symm.trans
      (by simp [OrthonormalBasis.repr_apply_apply])
  have hsum : ∀ (s : Finset ι) (u : ι → H₂),
      (∀ k ∈ s, u k ∈ W.map U.toLinearMap) → ∀ c ∈ W.map U.toLinearMap,
        Φ (∑ k ∈ s, u k) c = ∑ k ∈ s, Φ (u k) c := by
    intro s u hu c hc
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa using hsmul 0 0 c
    | insert k s hk ih =>
      have hs := fun j hj => hu j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hk, Finset.sum_insert hk,
        hadd _ (hu k (Finset.mem_insert_self k s)) _ ((W.map U.toLinearMap).sum_mem hs) _ hc, ih hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hA : Φ (T₀' v) (bν i : H₂) =
      ∑ j, ⟪(bν j : H₂), T₀' v⟫_ℂ * Φ (bν j : H₂) (bν i : H₂) := by
    conv_lhs => rw [hTv]
    refine (hsum Finset.univ (fun j : ι => ⟪(bν j : H₂), T₀' v⟫_ℂ • (bν j : H₂))
      (fun (j : ι) _ => (W.map U.toLinearMap).smul_mem _ (bν j).property)
      (bν i : H₂) (bν i).property).trans ?_
    exact Finset.sum_congr rfl fun j _ => hsmul _ _ _
  rw [hA, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hbν i, hbν j, hT₀' v, hT₁' (b i : H₁), smul_smul, mul_comm]

/-- **Transporting `lpiSandwichSection` to `π_ν` via `twistConj` gives the explicit sum on
`U_ν(W)`.** -/
theorem twistConj_lpiSandwichSection {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (W : Submodule ℂ (d.parInd D).H) [FiniteDimensional ℂ W]
    (T₁ T₀ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H) (ν : L.aMDual)
    (v : (d.parInd (D.unramTwist L hL ν)).H) :
    D.twistConj L hL ν (D.lpiSandwichSection L hL χ ψ IW W T₁ T₀ ν) v =
      ∑ i, ∑ j,
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν))
          (D.twistEquiv L hL ν (stdOrthonormalBasis ℂ ↥W j : (d.parInd D).H))
          (D.twistEquiv L hL ν (stdOrthonormalBasis ℂ ↥W i : (d.parInd D).H)) •
        ⟪D.twistEquiv L hL ν (stdOrthonormalBasis ℂ ↥W j : (d.parInd D).H),
          D.twistConj L hL ν (T₀ ν) v⟫_ℂ •
        D.twistConj L hL ν (T₁ ν)
          (D.twistEquiv L hL ν (stdOrthonormalBasis ℂ ↥W i : (d.parInd D).H)) := by
  have h := conj_sum_smulRight (D.twistEquiv L hL ν)
    (fun i j => d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν))
      (D.twistEquiv L hL ν (stdOrthonormalBasis ℂ ↥W j : (d.parInd D).H))
      (D.twistEquiv L hL ν (stdOrthonormalBasis ℂ ↥W i : (d.parInd D).H)))
    (fun i => (stdOrthonormalBasis ℂ ↥W i : (d.parInd D).H)) (T₁ ν) (T₀ ν) v
  refine h.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  congr 1
  congr 1
  exact (congrArg (fun x => D.twistEquiv L hL ν (T₁ ν x))
    ((D.twistEquiv L hL ν).symm_apply_apply _)).symm

/-- **Transporting `lpiSandwichSection` to `π_ν` via `twistConj` equals `LpiSandwichOn` on
`U_ν(W)`** when `T₀ ν` maps into `W`, `σ` is admissible and weakly contained in the left regular
representation with central character `χ` on `A_G(F)`, and `ν ∈ (a_M^G)^*`. -/
theorem twistConj_lpiSandwichSection_eq_LpiSandwichOn {χ : CentralCharOn d}
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) =
      ((χ.toHom a : Circle) : ℂ) • 1)
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G))
    {W : Submodule ℂ (d.parInd D).H} [FiniteDimensional ℂ W]
    (hWK : W ≤ fixedSpace (d.parInd D) K')
    {T₁ T₀ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (ν : ↥L.aMGDual) (hT₀W : ∀ v, T₀ ν v ∈ W)
    [FiniteDimensional ℂ (W.map (D.twistEquiv L hL ν).toLinearMap)] :
    D.twistConj L hL ν (D.lpiSandwichSection L hL χ ψ IW W T₁ T₀ ν) =
      d.LpiSandwichOn χ ψ IW (d.parInd (D.unramTwist L hL ν))
        (W.map (D.twistEquiv L hL ν).toLinearMap)
        (D.twistConj L hL ν (T₁ ν)) (D.twistConj L hL ν (T₀ ν)) := by
  have hmem : ∀ x ∈ W.map (D.twistEquiv L hL ν).toLinearMap,
      ∀ y ∈ W.map (D.twistEquiv L hL ν).toLinearMap,
        d.matCoeff (d.parInd (D.unramTwist L hL ν)) x y ∈ d.WeakSchwartzChi χ IW := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩
    exact D.matCoeff_twistEquiv_mem_weakSchwartzChi L hL IW hσ_adm hσ hχ hK'o hK'c
      (hWK ha) (hWK hc) ν
  have hadd : ∀ a₁ ∈ W.map (D.twistEquiv L hL ν).toLinearMap,
      ∀ a₂ ∈ W.map (D.twistEquiv L hL ν).toLinearMap,
      ∀ c ∈ W.map (D.twistEquiv L hL ν).toLinearMap,
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν)) (a₁ + a₂) c =
          d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν)) a₁ c +
          d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν)) a₂ c := by
    intro a₁ ha₁ a₂ ha₂ c hc
    have hmc : d.matCoeff (d.parInd (D.unramTwist L hL ν)) (a₁ + a₂) c =
        d.matCoeff (d.parInd (D.unramTwist L hL ν)) a₁ c +
        d.matCoeff (d.parInd (D.unramTwist L hL ν)) a₂ c :=
      funext fun g => by simp [matCoeff, inner_add_right]
    rw [Lpi, hmc, xiIntegral_add ψ (hmem a₁ ha₁ c hc) (hmem a₂ ha₂ c hc), Lpi, Lpi]
  have hadd' : ∀ a ∈ W.map (D.twistEquiv L hL ν).toLinearMap,
      ∀ c₁ ∈ W.map (D.twistEquiv L hL ν).toLinearMap,
      ∀ c₂ ∈ W.map (D.twistEquiv L hL ν).toLinearMap,
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν)) a (c₁ + c₂) =
          d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν)) a c₁ +
          d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν)) a c₂ := by
    intro a ha c₁ hc₁ c₂ hc₂
    have hmc : d.matCoeff (d.parInd (D.unramTwist L hL ν)) a (c₁ + c₂) =
        d.matCoeff (d.parInd (D.unramTwist L hL ν)) a c₁ +
        d.matCoeff (d.parInd (D.unramTwist L hL ν)) a c₂ :=
      funext fun g => by simp [matCoeff, map_add, inner_add_left]
    rw [Lpi, hmc, xiIntegral_add ψ (hmem a ha c₁ hc₁) (hmem a ha c₂ hc₂), Lpi, Lpi]
  have hT₀'W : ∀ v, D.twistConj L hL ν (T₀ ν) v ∈ W.map (D.twistEquiv L hL ν).toLinearMap :=
    fun v => ⟨T₀ ν ((D.twistEquiv L hL ν).symm v), hT₀W _, rfl⟩
  let b := stdOrthonormalBasis ℂ ↥W
  let bν := b.map (submoduleLinearIsometryEquiv (D.twistEquiv L hL ν) W)
  ext v
  rw [d.LpiSandwichOn_apply_eq_sum χ ψ IW (W := W.map (D.twistEquiv L hL ν).toLinearMap)
    hT₀'W hadd hadd' bν v]
  exact (conj_sum_smulRight (D.twistEquiv L hL ν)
    (fun i j => d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν))
      (D.twistEquiv L hL ν (b j : (d.parInd D).H))
      (D.twistEquiv L hL ν (b i : (d.parInd D).H)))
    (fun i => (b i : (d.parInd D).H)) (T₁ ν) (T₀ ν) v).trans
    (conj_sum_eq_mapped_basis_sum (D.twistEquiv L hL ν) W b bν (fun _ => rfl)
      (d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν))) hadd
      (fun a x y => d.Lpi_smul_left ψ IW a x y)
      (T₁ ν) (T₀ ν) (D.twistConj L hL ν (T₁ ν)) (D.twistConj L hL ν (T₀ ν))
      (fun x => by rw [twistConj_apply, LinearIsometryEquiv.symm_apply_apply])
      (fun _ => rfl) hT₀W v)

/-- **Smoothness of `T³_ν = T¹_ν L_{π_ν} T⁰_ν`** on `(a_M^G)^*` (Thesis Lemma 9.2.3(iii) and
§9.4; Beuzart-Plessis Lemma 7.2.2(iii), p. 164, and §7.5, p. 183). -/
theorem contDiff_lpiSandwichSection {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) =
      ((χ.toHom a : Circle) : ℂ) • 1)
    {W : Submodule ℂ (d.parInd D).H} [FiniteDimensional ℂ W]
    (hW : W ≤ localSmoothVectors F (d.parInd D))
    {T₁ T₀ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT₁_cd : ContDiff ℝ ∞ fun ν : ↥L.aMGDual => T₁ ν)
    (hT₀_cd : ContDiff ℝ ∞ fun ν : ↥L.aMGDual => T₀ ν) :
    ContDiff ℝ ∞ fun ν : ↥L.aMGDual =>
      D.lpiSandwichSection L hL χ ψ IW W T₁ T₀ ν := by
  let b := stdOrthonormalBasis ℂ ↥W
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have h1 : ContDiff ℝ ∞ fun ν : ↥L.aMGDual =>
      d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν))
        (D.twistEquiv L hL ν (b j : (d.parInd D).H))
        (D.twistEquiv L hL ν (b i : (d.parInd D).H)) :=
    D.contDiff_Lpi_twistEquiv L hL ψ IW hσ_adm hσ hχ
      (hW (b j).property) (hW (b i).property)
  let leftMap : ((d.parInd D).H →L[ℂ] (d.parInd D).H) →L[ℝ]
      ((d.parInd D).H →L[ℂ] ℂ) :=
    ((ContinuousLinearMap.compL ℂ (d.parInd D).H (d.parInd D).H ℂ)
      (innerSL ℂ (b j : (d.parInd D).H))).restrictScalars ℝ
  let rightMap : ((d.parInd D).H →L[ℂ] (d.parInd D).H) →L[ℝ] (d.parInd D).H :=
    (ContinuousLinearMap.apply ℂ (d.parInd D).H (b i : (d.parInd D).H)).restrictScalars ℝ
  have h2 : ContDiff ℝ ∞ fun ν : ↥L.aMGDual =>
      (innerSL ℂ (b j : (d.parInd D).H) ∘L T₀ ν).smulRight (T₁ ν (b i : (d.parInd D).H)) :=
    contDiff_smulRight_real (leftMap.contDiff.comp hT₀_cd) (rightMap.contDiff.comp hT₁_cd)
  exact contDiff_complex_smul h1 h2

/-- **`T³_ν = T¹_ν L_{π_ν} T⁰_ν` is a `K'`-bi-invariant section whenever `T⁰` and `T¹` are.** -/
theorem isBiInvariantSection_lpiSandwichSection {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (W : Submodule ℂ (d.parInd D).H) [FiniteDimensional ℂ W]
    {K' : Subgroup ↥d.G} {T₁ T₀ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT₁_bi : D.IsBiInvariantSection L hL K' T₁) (hT₀_bi : D.IsBiInvariantSection L hL K' T₀) :
    D.IsBiInvariantSection L hL K' (D.lpiSandwichSection L hL χ ψ IW W T₁ T₀) := by
  intro ν k hk
  obtain ⟨h1L, _⟩ := hT₁_bi ν k hk
  obtain ⟨_, h0R⟩ := hT₀_bi ν k hk
  constructor <;> ext v
  · rw [ContinuousLinearMap.comp_apply, D.twistConj_lpiSandwichSection L hL ψ IW W T₁ T₀ ν v,
      map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]
    exact congrArg (fun x => _ • _ • x) (DFunLike.congr_fun h1L _)
  · rw [ContinuousLinearMap.comp_apply,
      D.twistConj_lpiSandwichSection L hL ψ IW W T₁ T₀ ν ((d.parInd (D.unramTwist L hL ν)).ρ k v),
      D.twistConj_lpiSandwichSection L hL ψ IW W T₁ T₀ ν v]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show D.twistConj L hL ν (T₀ ν) ((d.parInd (D.unramTwist L hL ν)).ρ k v) =
      D.twistConj L hL ν (T₀ ν) v from DFunLike.congr_fun h0R v]

/-- **Packaged existence of `T³_ν = T¹_ν L_{π_ν} T⁰_ν`** for smooth `K'`-bi-invariant sections
`T⁰, T¹`: there is a compact open subgroup `K'' ≤ K'` and a section `T³` which is `C^∞` on
`(a_M^G)^*`, `K'`-bi-invariant, and whose transport to `π_ν` equals `LpiSandwichOn` on
`(π_ν)^{K''}` for every `ν ∈ (a_M^G)^*`. -/
theorem exists_lpiSandwichSection {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) =
      ((χ.toHom a : Circle) : ℂ) • 1)
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {T₁ T₀ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT₁_cd : ContDiff ℝ ∞ fun ν : ↥L.aMGDual => T₁ ν)
    (hT₀_cd : ContDiff ℝ ∞ fun ν : ↥L.aMGDual => T₀ ν)
    (hT₁_bi : D.IsBiInvariantSection L hL K' T₁) (hT₀_bi : D.IsBiInvariantSection L hL K' T₀) :
    ∃ (K'' : Subgroup ↥d.G) (_ : IsOpen (K'' : Set ↥d.G)) (_ : IsCompact (K'' : Set ↥d.G))
      (_ : K'' ≤ K') (T₃ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H),
      (ContDiff ℝ ∞ fun ν : ↥L.aMGDual => T₃ ν) ∧
      D.IsBiInvariantSection L hL K' T₃ ∧
      ∀ ν : ↥L.aMGDual,
        let W := fixedSpace (d.parInd D) K''
        let U := D.twistEquiv L hL ν
        let Wν := W.map U.toLinearMap
        ∃ (_ : FiniteDimensional ℂ Wν),
          Wν = fixedSpace (d.parInd (D.unramTwist L hL ν)) K'' ∧
          D.twistConj L hL ν (T₃ ν) =
            d.LpiSandwichOn χ ψ IW (d.parInd (D.unramTwist L hL ν)) Wν
              (D.twistConj L hL ν (T₁ ν)) (D.twistConj L hL ν (T₀ ν)) := by
  obtain ⟨K'', hK''o, hK''c, hK''le, hcomm, _⟩ :=
    D.exists_compactOpen_twistEquiv_mem_fixedSpace L hL hK'o
  have : FiniteDimensional ℂ (fixedSpace (d.parInd D) K'') :=
    (d.isAdmissible_parInd D hσ_adm) K'' hK''o hK''c
  let W := fixedSpace (d.parInd D) K''
  have hWsm : W ≤ localSmoothVectors F (d.parInd D) :=
    (fixedSpace_le_smoothVectors (d.parInd D) hK''o).trans
      (localSmoothVectors_of_isUltrametricDist (d.parInd D)).ge
  refine ⟨K'', hK''o, hK''c, hK''le, D.lpiSandwichSection L hL χ ψ IW W T₁ T₀,
    D.contDiff_lpiSandwichSection L hL ψ IW hσ_adm hσ hχ hWsm hT₁_cd hT₀_cd,
    D.isBiInvariantSection_lpiSandwichSection L hL ψ IW W hT₁_bi hT₀_bi, fun ν => ?_⟩
  let U := D.twistEquiv L hL ν
  have : FiniteDimensional ℂ (W.map U.toLinearMap) := Module.Finite.map W U.toLinearMap
  have hWν : W.map U.toLinearMap = fixedSpace (d.parInd (D.unramTwist L hL ν)) K'' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ k hk
      change (d.parInd (D.unramTwist L hL ν)).ρ k (U x) = U x
      rw [← hcomm ν k hk, hx k hk]
    · intro hy
      refine ⟨U.symm y, fun k hk => U.injective ?_, U.apply_symm_apply y⟩
      rw [hcomm ν k hk, U.apply_symm_apply, hy k hk]
  have hT₀W : ∀ v, T₀ ν v ∈ W := fun v k hk => U.injective (by
    rw [hcomm ν k hk]
    have := DFunLike.congr_fun (hT₀_bi ν k (hK''le hk)).1 (U v)
    simpa [twistConj_apply, U] using this)
  refine ⟨inferInstance, hWν,
    D.twistConj_lpiSandwichSection_eq_LpiSandwichOn L hL ψ IW hσ_adm hσ hχ hK''o hK''c le_rfl
      ν hT₀W⟩

end ParIndData

end GGPData

end GSpinGGP
