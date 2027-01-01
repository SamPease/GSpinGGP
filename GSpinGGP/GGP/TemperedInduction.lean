/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.SmoothIsometry
import GSpinGGP.GGP.InducedIntertwining
import GSpinGGP.GGP.TwistSlice

/-!
# Induction from tempered representations of a Levi subgroup

Let `Q` be a parabolic subgroup of `G = GSpin(W) × GSpin(V)`, `M_Q = Q/U_Q`, and `σ` an irreducible
tempered representation of `M_Q(F)`.  By Waldspurger 2003, Prop. III.4.1(i), p. 269, for the group
`M_Q` (`waldspurger2003_prop_III_4_1_i`), `σ` embeds in `i_{P/U_Q}^{M_Q}(ω)` for a parabolic
subgroup `P ⊆ Q` and an irreducible square-integrable representation `ω` of a Levi subgroup of `P`.
By induction in stages `i_Q^G(σ)` embeds in `i_P^G(ω)` (the argument of Thesis Cor. 9.5.1(i);
Beuzart-Plessis, Astérisque 418, proof of Cor. 7.6.1(i), pp. 183–184).

* `GGPData.exists_isometry_unitaryInd_of_isTempered`: the embedding of `σ`, for Hilbert spaces.
* `GGPData.ParIndData.exists_isometry_parInd_of_isTempered`: `i_Q^G(σ)` embeds isometrically in some
  `i_P^G(ω)`.
* `GGPData.exists_isometry_parInd_of_isTempered`,
  `GGPData.exists_injective_smoothInd_of_isTempered`: the case `Q = G`, for Hilbert spaces and for
  smooth vectors.
* `GGPData.ParIndData.hasCentralChar_parInd_of_isometry`: `i_P^G(ω)` has the central character of
  its subrepresentations.

**Three cases.**  The statements are for `F` non-archimedean, as the cited proposition, the reduced
Levi data and the passage from smooth vectors to Hilbert spaces are.  Over `ℝ` the counterpart of
the proposition is N. R. Wallach, *Real reductive groups I*, Prop. 5.2.5, p. 142, and that of the
passage to Hilbert spaces is Harish-Chandra's theorem that infinitesimally equivalent irreducible
unitary representations are unitarily equivalent.  Induction in stages is proved over every local
field.
-/

noncomputable section

open MeasureTheory Topology

namespace GSpinGGP.GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- **A tempered representation of a Levi quotient embeds isometrically in a representation
induced from a square-integrable one.** -/
theorem exists_isometry_unitaryInd_of_isTempered {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    {σ : UnitaryRep (d.LeviQuot QW QV)} (hσ : IsTempered σ) :
    ∃ (L : d.ReducedLeviDatum) (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M)
      (hW : D.FW.Refines QW) (hV : D.FV.Refines QV),
      L.IsSquareIntegrable (D.leviRep hL) ∧
        ∃ T : σ.H →ₗᵢ[ℂ] (unitaryInd (d.leviIwasawaDecomp D hW hV)
            (D.σ.comap (d.parabolicInLeviProj hW hV)
              (d.continuous_parabolicInLeviProj hW hV))).H,
          ∀ m v, T (σ.ρ m v) = (unitaryInd (d.leviIwasawaDecomp D hW hV)
            (D.σ.comap (d.parabolicInLeviProj hW hV)
              (d.continuous_parabolicInLeviProj hW hV))).ρ m (T v) := by
  obtain ⟨L, D, hL, hW, hV, hsq, f, hf⟩ := waldspurger2003_prop_III_4_1_i d QW QV σ hσ
  refine ⟨L, D, hL, hW, hV, hsq, ?_⟩
  obtain ⟨g, hg⟩ := (d.leviIwasawaDecomp D hW hV).exists_injective_smoothInd_unitaryInd
    (τ := (smoothRep D.σ).comp (d.parabolicInLeviProj hW hV))
    (σ := D.σ.comap (d.parabolicInLeviProj hW hV) (d.continuous_parabolicInLeviProj hW hV))
    (smoothVectors D.σ).subtype (fun _ _ => rfl) Subtype.val_injective
  exact UnitaryRep.exists_isometry_of_injective_smoothRep
    (d.exists_compactOpenSubgroup_subset_leviQuot QW QV) hσ.1
    ((isAdmissible_iff_isAdmissible_smoothRep σ).2 (cartier_admissible_leviQuot d QW QV σ hσ.1))
    (g.comp f) (hg.comp hf)

/-- **`i_Q^G(σ)`, `σ` tempered, is a direct summand of some `i_P^G(ω)`, `ω` square-integrable.** -/
theorem ParIndData.exists_isometry_parInd_of_isTempered (D : d.ParIndData) (hσ : IsTempered D.σ) :
    ∃ (L : d.ReducedLeviDatum) (D' : d.ParIndData) (hL : d.IsLevi D'.FW D'.FV L.M),
      D'.FW.Refines D.FW ∧ D'.FV.Refines D.FV ∧ L.IsSquareIntegrable (D'.leviRep hL) ∧
        ∃ S : (d.parInd D).H →ₗᵢ[ℂ] (d.parInd D').H,
          ∀ g v, S ((d.parInd D).ρ g v) = (d.parInd D').ρ g (S v) := by
  obtain ⟨L, D', hL, hW, hV, hsq, T, hT⟩ := exists_isometry_unitaryInd_of_isTempered hσ
  obtain ⟨S, hS, -⟩ := d.parInd_directSummand_of_isometry_stages D' hW hV
    (d.leviIwasawaDecomp D' hW hV) rfl D rfl rfl T hT
  exact ⟨L, D', hL, hW, hV, hsq, S, hS⟩

/-- For empty flags `M = G`. -/
private theorem M_eq_top_of_len_eq_zero (L : d.FlagLeviDatum) (hW : L.FW.len = 0)
    (hV : L.FV.len = 0) : L.M = ⊤ := by
  have h1 (j : L.ιW) : L.wtW j = 0 := by
    have := L.hsW.wt_le j; have := L.hsW.neg_len_le j; omega
  have h2 (j : L.ιV) : L.wtV j = 0 := by
    have := L.hsV.wt_le j; have := L.hsV.neg_len_le j; omega
  exact eq_top_iff.2 fun g _ =>
    ⟨mem_flagLevi_iff.2 fun j i hi => absurd ((h1 i).trans (h1 j).symm) hi,
      mem_flagLevi_iff.2 fun j i hi => absurd ((h2 i).trans (h2 j).symm) hi⟩

/-- **The case `Q = G`**: an irreducible tempered representation of `G(F)` embeds isometrically in
some `i_P^G(ω)`, `ω` square-integrable. -/
theorem exists_isometry_parInd_of_isTempered {π : UnitaryRep ↥d.G} (hπ : IsTempered π) :
    ∃ (L : d.ReducedLeviDatum) (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M),
      L.IsSquareIntegrable (D.leviRep hL) ∧
        ∃ S : π.H →ₗᵢ[ℂ] (d.parInd D).H, ∀ g v, S (π.ρ g v) = (d.parInd D).ρ g (S v) := by
  -- the induction datum `P = G`, `σ = π` carried over by `E : G ≃ G/1`
  obtain ⟨Λ, hΛW, hΛV⟩ := exists_flagLeviDatum (d := d) (.bot d.QW) (.bot d.QV)
  have hM : Λ.M = ⊤ := M_eq_top_of_len_eq_zero Λ (by rw [hΛW]; rfl) (by rw [hΛV]; rfl)
  have hΛ : d.IsLevi (.bot d.QW) (.bot d.QV) ⊤ := by rw [← hM, ← hΛW, ← hΛV]; exact Λ.isLevi
  have hP : d.whittB (.bot d.QW) (.bot d.QV) = ⊤ := top_le_iff.1 hΛ.le
  let E : ↥d.G ≃ₜ* d.LeviQuot (.bot d.QW) (.bot d.QV) :=
    Subgroup.topContinuousMulEquiv.symm.trans hΛ.leviQuotContinuousMulEquiv
  let D₀ : d.ParIndData :=
    { FW := .bot d.QW
      FV := .bot d.QV
      K := ⊥
      isCompact_K := isCompact_singleton
      mul_eq := fun g => ⟨g, hP ▸ Subgroup.mem_top g, 1, rfl, (mul_one g).symm⟩
      σ := π.comapCME E.symm }
  have hσ : IsTempered D₀.σ := (isTempered_comapCME_iff E.symm π).2 hπ
  -- `π` embeds in `i_G^G(σ)`, which embeds in some `i_P^G(ω)`
  obtain ⟨S₀, hS₀⟩ := UnitaryInd.exists_isometry_of_delta_eq_one D₀.toIwasawaDecomp D₀.sigmaP
    (D₀.toIwasawaDecomp.delta_eq_one_of_P_eq_top hP) (π := π) LinearIsometry.id fun p v =>
      congrArg (fun g => π.ρ g v) (E.symm_apply_apply (p : ↥d.G)).symm
  obtain ⟨L, D, hL, -, -, hsq, S, hS⟩ := D₀.exists_isometry_parInd_of_isTempered hσ
  exact ⟨L, D, hL, hsq, S.comp S₀, fun g v => (congrArg S (hS₀ g v)).trans (hS g (S₀ v))⟩

/-- **The case `Q = G` on smooth vectors**: for `π` irreducible and tempered, `π^∞` embeds in some
`i_P^G(ω^∞)`, `ω` square-integrable. -/
theorem exists_injective_smoothInd_of_isTempered {π : UnitaryRep ↥d.G} (hπ : IsTempered π) :
    ∃ (L : d.ReducedLeviDatum) (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M),
      L.IsSquareIntegrable (D.leviRep hL) ∧
        ∃ f : (smoothRep π).IntertwiningMap D.smoothInd, Function.Injective f := by
  obtain ⟨L, D, hL, hsq, S, hS⟩ := exists_isometry_parInd_of_isTempered hπ
  exact ⟨L, D, hL, hsq, D.exists_injective_smoothInd
    (ParIndData.isAdmissible_σ_of_isSquareIntegrable hsq) (A := S.toContinuousLinearMap)
    S.injective hS⟩

/-- **The central character passes to the larger induced representation.**  If `i_P^G(ω)`, `ω`
irreducible, contains a nonzero representation with central character `χ`, it has central
character `χ`. -/
theorem ParIndData.hasCentralChar_parInd_of_isometry {D : d.ParIndData} (hσ : D.σ.IsIrreducible)
    {π : UnitaryRep ↥d.G} [Nontrivial π.H] {χ : ↥d.AG → ℂ} (hχ : HasCentralChar π d.AG χ)
    (S : π.H →ₗᵢ[ℂ] (d.parInd D).H) (hS : ∀ g v, S (π.ρ g v) = (d.parInd D).ρ g (S v)) :
    HasCentralChar (d.parInd D) d.AG χ := by
  obtain ⟨ζ, hζ⟩ := schur_central D.σ hσ
  have hc : ∀ a : ↥d.AG, (QuotientGroup.mk (⟨a, d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P) :
      d.LeviQuot D.FW D.FV) ∈ Subgroup.center (d.LeviQuot D.FW D.FV) := fun a =>
    Subgroup.mem_center_iff.2 fun q => by
      obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective q
      exact congrArg QuotientGroup.mk
        (Subtype.ext (Subgroup.mem_center_iff.1 (d.AG_le_center a.property) p))
  have h := ParIndData.hasCentralChar_parInd_of_sigma (D := D) (χ := fun a => ζ ⟨_, hc a⟩)
    fun a => hζ ⟨_, hc a⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : π.H)
  intro a
  have h1 : ζ ⟨_, hc a⟩ = χ a := by
    have h2 := hS a v
    rw [hχ a, h a] at h2
    have h3 : χ a • S v = ζ ⟨_, hc a⟩ • S v := by simpa using h2
    exact (smul_left_injective ℂ (fun h0 => hv (S.injective (h0.trans (map_zero S).symm)))
      h3).symm
  exact (h a).trans (congrArg (· • (1 : (d.parInd D).H →L[ℂ] (d.parInd D).H)) h1)

end GSpinGGP.GGPData
