/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.BPThetaF
import GSpinGGP.Sanity.GL2IsMx
import GSpinGGP.Sanity.InducedRankOne
import GSpinGGP.TraceFormula.TemperedRankOne

/-!
# Checks of induction from tempered representations

Checks of `waldspurger2003_prop_III_4_1_i`, stated for the Levi quotients `M_Q`, and of
`ParIndData.Lpi_mul_Lpi_parInd_of_isTempered`.  See also
`Sanity/AxiomRedTeam/SquareIntegrableInduction.lean`.

* **A proper parabolic subgroup.**  On `gl2Data`, `Q` the Borel subgroup and `σ = 1` on the torus,
  hypothesis and conclusion hold, without the axiom (`gl2_borel_conclusion`).
* **The converse.**  For `Q = G`, an irreducible representation that embeds as in the conclusion is
  tempered (`isTempered_of_embedding`).
* **The hypothesis is needed.**  On `gl2Data`, `Q = G`, the conclusion fails for the irreducible
  representation `1` (`gl2_not_trivialRepEmbeds`); at `toyD` it holds (`toyD_trivialRepEmbeds`).
* **Agreement.**  On `gl2Data`, `σ = 1` on the torus, the rank statement for tempered `σ` gives the
  statement known for square-integrable `σ` (`gl2_Lpi_mul_Lpi_of_isTempered`).  Only this check uses
  the axiom.

Not covered: an infinite-dimensional `σ`, and a tempered `σ` that is not square-integrable on a
proper `M_Q`.
-/

noncomputable section

open MeasureTheory Topology Module GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData GSpinGGP.AxiomRedTeam

namespace GSpinGGP.TemperedInductionAudit

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝔾" => (gl2Data (F := F))
local notation "𝕃" => (gl2Levi (F := F))

open scoped GL2Instances

/-- **(V) A proper parabolic subgroup**: on `gl2Data`, `Q` the Borel subgroup and `σ = 1` on the
torus, hypothesis and conclusion of the axiom hold, without the axiom. -/
theorem gl2_borel_conclusion :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    IsTempered D.σ ∧
      ∃ (L : (𝔾).ReducedLeviDatum) (D' : (𝔾).ParIndData)
        (hL : (𝔾).IsLevi D'.FW D'.FV L.M)
        (hW : D'.FW.Refines D.FW) (hV : D'.FV.Refines D.FV),
        L.IsSquareIntegrable (D'.leviRep hL) ∧
          ∃ f : (smoothRep D.σ).IntertwiningMap (D'.smoothIndLevi hW hV),
            Function.Injective f := by
  intro D
  have hsq := (gl2_hypotheses (F := F)).1
  exact ⟨D.isTempered_σ_of_isSquareIntegrable 𝕃 (𝕃).isLevi hsq,
    𝕃, D, (𝕃).isLevi, .refl _, .refl _, hsq, exists_embedding_refl D⟩

/-- **(C) The converse**: an irreducible representation of `G(F)` that embeds as in the conclusion
is tempered.  So "tempered" cannot be weakened. -/
theorem isTempered_of_embedding {d : GGPData F} {π : UnitaryRep ↥d.G} (hπ : π.IsIrreducible)
    {L : d.ReducedLeviDatum} {D : d.ParIndData} {hL : d.IsLevi D.FW D.FV L.M}
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (f : (smoothRep π).IntertwiningMap D.smoothInd) (hf : Function.Injective f) :
    IsTempered π := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨T, hT⟩ := UnitaryRep.exists_isometry_of_injective_smoothRep
    (exists_compactOpenSubgroup_subset (G₀ := ↥d.G)) hπ
    ((isAdmissible_iff_isAdmissible_smoothRep π).2 (smoothRep_isIrreducible_isAdmissible d hπ).2)
    (D.smoothIndToParInd.comp f) (D.injective_smoothIndToParInd.comp hf)
  exact ⟨hπ, (weaklyContainedIn_parInd D
    (D.weaklyContainedIn_σ_of_isSquareIntegrable L hL hsq)).of_isometry T hT⟩

/-- The conclusion of the axiom for `Q = G` and the trivial representation. -/
def TrivialRepEmbeds (d : GGPData F) : Prop :=
  ∃ (L : d.ReducedLeviDatum) (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M)
    (hW : D.FW.Refines (.bot d.QW)) (hV : D.FV.Refines (.bot d.QV)),
    L.IsSquareIntegrable (D.leviRep hL) ∧
      ∃ f : (smoothRep (trivialRep (d.LeviQuot (.bot d.QW) (.bot d.QV)))).IntertwiningMap
        (D.smoothIndLevi hW hV), Function.Injective f

/-- At `toyD` it holds, `G(F)` being commutative: the definition is not always false. -/
theorem toyD_trivialRepEmbeds : TrivialRepEmbeds (toyD (F := F)) :=
  toyD_conclusion_III_4_1_i.2

/-! ## The trivial representation of `GL₂(F)` -/

/-- If `v = r w` with `r ≥ 0` and `‖w‖ = ‖v‖ ≠ 0`, then `r = 1`. -/
private theorem eq_one_of_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {v w : E}
    {r : ℝ} (hr : 0 ≤ r) (hv : v ≠ 0) (hw : ‖w‖ = ‖v‖) (h : v = (r : ℂ) • w) : r = 1 := by
  have h1 := congrArg norm h
  rw [norm_smul, hw, Complex.norm_real, Real.norm_of_nonneg hr] at h1
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 hv) (h1.symm.trans (one_mul _).symm)

/-- **A trivial subrepresentation of `i_P^{M_Q}(σ^∞)`** gives a nonzero `v ∈ σ` with
`δ^{1/2}(p) σ(p) v = v`.  As `σ` is unitary, `δ = 1` on `P/U_Q` and `v` is fixed by `P`. -/
private theorem exists_fixed_of_embedding {d : GGPData F} {D : d.ParIndData}
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV} (hW : D.FW.Refines QW)
    (hV : D.FV.Refines QV)
    (f : (smoothRep (trivialRep (d.LeviQuot QW QV))).IntertwiningMap (D.smoothIndLevi hW hV))
    (hf : Function.Injective f) :
    (∀ p, (d.leviIwasawaDecomp D hW hV).delta (d.parabolicInLeviMk hW hV p) = 1) ∧
      ∃ v : D.σ.H, v ≠ 0 ∧ ∀ p : ↥D.P, D.σ.ρ (QuotientGroup.mk p) v = v := by
  let I := d.leviIwasawaDecomp D hW hV
  let e : ↥(smoothVectors (trivialRep (d.LeviQuot QW QV))) :=
    ⟨show (trivialRep (d.LeviQuot QW QV)).H from (1 : ℂ),
      (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun k _ => trivialRep_ρ_apply _ k _⟩⟩
  have he : e ≠ 0 := fun h => one_ne_zero (α := ℂ) (congrArg Subtype.val h)
  -- `φ = f(1)` is constant
  let φ := f e
  have hφ (g : d.LeviQuot QW QV) : φ.val.val g = φ.val.val 1 := by
    have h1 : D.smoothIndLevi hW hV g φ = φ :=
      (DFunLike.congr_fun (f.isIntertwining' g) e).symm.trans
        (congrArg f (Subtype.ext (trivialRep_ρ_apply _ g e.val)))
    have h2 : φ.val.val (1 * g) = φ.val.val 1 :=
      congrArg (fun ψ : ↥((I.normTwist _).coind I.P.subtype).smoothVectors.toSubmodule =>
        ψ.val.val 1) h1
    rwa [one_mul] at h2
  let v : D.σ.H := (φ.val.val 1).val
  have hv : v ≠ 0 := fun h => he <| hf <| (show φ = 0 from
    Subtype.ext (Subtype.ext (funext fun g => (hφ g).trans (Subtype.ext h)))).trans
      (map_zero f).symm
  have key (p : ↥D.P) : v = ((Real.sqrt (I.delta (d.parabolicInLeviMk hW hV p)) : ℝ) : ℂ) •
      D.σ.ρ (QuotientGroup.mk p) v := by
    have h := φ.val.property (d.parabolicInLeviMk hW hV p) 1
    rw [hφ] at h
    have h' := congrArg Subtype.val h
    rw [← d.parabolicInLeviProj_apply hW hV p]
    exact h'
  have hδ (p : ↥D.P) : Real.sqrt (I.delta (d.parabolicInLeviMk hW hV p)) = 1 :=
    eq_one_of_eq_smul (Real.sqrt_nonneg _) hv (D.σ.isUnitary.norm_map _ v) (key p)
  refine ⟨fun p => Real.sqrt_eq_one.1 (hδ p), v, hv, fun p => ?_⟩
  refine ((key p).trans ?_).symm
  exact (congrArg (fun r : ℝ => (r : ℂ) • D.σ.ρ (QuotientGroup.mk p) v) (hδ p)).trans
    (by rw [Complex.ofReal_one, one_smul])

/-- For `Q = G` the modular characters of `P` and of its image in `G/1` agree. -/
private theorem delta_eq_of_bot {d : GGPData F} (D : d.ParIndData)
    (hW : D.FW.Refines (.bot d.QW)) (hV : D.FV.Refines (.bot d.QV)) (p : ↥D.P) :
    D.toIwasawaDecomp.delta p =
      (d.leviIwasawaDecomp D hW hV).delta (d.parabolicInLeviMk hW hV p) := by
  have hQ : d.whittB (.bot d.QW) (.bot d.QV) = ⊤ :=
    InducedCharacterCheck.whittB_of_len_eq_zero d _ _ rfl rfl
  have h := D.toIwasawaDecomp.delta_eq_mul_of_isOpenQuotientMap
    (d.isClosed_whittB (.bot d.QW) (.bot d.QV))
    (d.isClosed_whittU (.bot d.QW) (.bot d.QV)) (d.whittB_le_of_refines hW hV)
    ((d.whittU_le_of_refines hW hV).trans (d.whittU_le_whittB D.FW D.FV))
    (π := QuotientGroup.mk' ((d.whittU (.bot d.QW) (.bot d.QV)).subgroupOf
      (d.whittB (.bot d.QW) (.bot d.QV))))
    QuotientGroup.isOpenQuotientMap_mk (fun q => QuotientGroup.eq_one_iff q) p
  exact h.trans ((congrArg (_ * ·) ((D.toIwasawaDecomp.of_le
    (d.isClosed_whittB (.bot d.QW) (.bot d.QV))
    (d.whittB_le_of_refines hW hV)).delta_eq_one_of_P_eq_top hQ _)).trans (mul_one _))

/-- **`δ_P ≠ 1` for the stabilizer `P` of an isotropic line**, `dim V = 3`: take `m` with
eigenvalue `τ`, `0 < ‖τ‖ < 1`, on the line. -/
private theorem exists_modularCharacter_ne_one {d : GGPData F} (h3 : finrank F d.V = 3)
    (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (hW : FW.len = 0) (hV : FV.len = 1) :
    ∃ p : ↥(d.whittB FW FV), (Measure.modularCharacter p : ℝ) ≠ 1 := by
  classical
  obtain ⟨Λ, rfl, rfl⟩ := exists_flagLeviDatum (d := d) FW FV
  obtain ⟨τ, hτ0, hτ1⟩ := NormedField.exists_norm_lt_one F
  obtain ⟨T, hT⟩ := Λ.hsV.exists_oneWt_lift d.nondeg_QV 1 (norm_pos_iff.1 hτ0)
  have hTM : T ∈ flagLevi (Q := d.QV) Λ.bV Λ.wtV := wtScalar_le_flagLevi
    ⟨fun v => τ ^ oneWt 1 v, by simp [oneWt_zero one_ne_zero], hT⟩
  let m : ↥Λ.M := ⟨d.pair (1, T), (flagLevi (Q := d.QW) Λ.bW Λ.wtW).one_mem, hTM⟩
  have hm2 : d.snd (m : ↥d.G) = T := by simp [m, snd_pair]
  refine ⟨⟨m, Λ.isLevi.le m.property⟩, ?_⟩
  -- the weights are `1, 0, -1`, each once
  have hcard : Fintype.card Λ.ιV = 3 := by
    rw [← finrank_eq_card_basis Λ.bV, h3]
  have hc1 : 0 < Fintype.card {j // Λ.wtV j = 1} := by
    obtain ⟨j, hj⟩ := Λ.hsV.exists_wt_eq (w := 1) le_rfl (by omega)
    exact Fintype.card_pos_iff.2 ⟨⟨j, hj⟩⟩
  have hexp : wtModExp Λ.wtV 1 ≠ 0 := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := Λ.wtV) (s := Finset.univ)
      (t := {-1, 0, 1}) fun j _ => by
        have h1 := Λ.hsV.wt_le j
        have h2 := Λ.hsV.neg_len_le j
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        omega
    have hneg := Λ.hsV.card_wt_neg d.nondeg_QV 1
    simp only [Fintype.card_subtype] at hneg hc1
    rw [Finset.card_univ, hcard, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hsum
    simp only [wtModExp, Fintype.card_subtype]
    omega
  -- `|det(m | V_1)| < 1`
  set x : F := ((wtDet (Q := d.QV) Λ.bV Λ.wtV 1 ⟨d.snd m.val, m.property.2⟩ : Fˣ) : F) with hx
  have hx0 : x ≠ 0 := Units.ne_zero _
  have hx1 : ‖x‖ < 1 := by
    have h : Real.log ‖x‖ = (Fintype.card {j // Λ.wtV j = 1} : ℝ) * Real.log ‖τ‖ := by
      rw [hx, wtDet_apply, det_wtBlock_of_diag (s := fun j => τ ^ oneWt 1 (Λ.wtV j))
        (fun j => by rw [← hT j, ← hm2]; rfl),
        ReducedLeviDatum.log_norm_prod_oneWt Λ.wtV one_pos one_pos, ite_eq_left rfl]
    refine (Real.log_neg_iff (norm_pos_iff.2 hx0)).1 (h ▸ ?_)
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hc1) (Real.log_neg hτ0 hτ1)
  have hW' : IsEmpty (Fin Λ.FW.len) := by rw [hW]; infer_instance
  have h := Λ.modularCharacter_flagStab_eq_prod_wtDet m
  have hprod : (∏ i : Fin Λ.FV.len,
      absF ((wtDet (Q := d.QV) Λ.bV Λ.wtV ((i : ℤ) + 1) ⟨d.snd m.val, m.property.2⟩ : Fˣ) : F) ^
        wtModExp Λ.wtV ((i : ℤ) + 1)) = absF x ^ wtModExp Λ.wtV 1 := by
    have hi (i : Fin Λ.FV.len) : ((i : ℕ) : ℤ) + 1 = 1 := by omega
    simp only [hi]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hV, pow_one]
  rw [Finset.univ_eq_empty (α := Fin Λ.FW.len), Finset.prod_empty, one_mul, hprod] at h
  exact fun h1 => (pow_lt_one₀ (absF_pos hx0).le (absF_lt_one_of_norm_lt_one hx1) hexp).ne
    (h.symm.trans h1)

/-- **`G(F)/A` is not compact for `gl2Data`**, `A` a subgroup of the torus `M(F)`: the weight
`v_M(g⁻¹)` is a continuous function on `G(F)/A`, and it is unbounded. -/
private theorem gl2_not_compactSpace_quotient (A : Subgroup ↥(𝔾).G) (hA : A ≤ (𝕃).M) :
    ¬ CompactSpace (↥(𝔾).G ⧸ A) := fun _ => by
  let w : ↥(𝔾).G → ℝ := fun g => (𝕃).vM gl2GoodK.toIwasawaK g⁻¹
  have hw : Continuous w := ((𝕃).continuous_vM gl2GoodK).comp continuous_inv
  let w' : ↥(𝔾).G ⧸ A → ℝ := Quotient.lift w fun g g' h => by
    have ha : g⁻¹ * g' ∈ A := QuotientGroup.leftRel_apply.1 h
    have e : g⁻¹ = (g⁻¹ * g') * g'⁻¹ := by group
    change (𝕃).vM gl2GoodK.toIwasawaK g⁻¹ = (𝕃).vM gl2GoodK.toIwasawaK g'⁻¹
    rw [e]
    exact (𝕃).vM_mul_left gl2GoodK.toIwasawaK ⟨_, hA ha⟩ g'⁻¹
  have hw' : Continuous w' := hw.quotient_lift _
  obtain ⟨C, hC⟩ := (isCompact_range hw').bddAbove
  obtain ⟨ϖ, h0, h1, hmax⟩ := exists_norm_lt_one_isGreatest (F := F)
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h2 : w' (QuotientGroup.mk (gl2Nbar (ϖ ^ n)⁻¹)⁻¹) ≤ C := hC ⟨_, rfl⟩
  have h3 : w' (QuotientGroup.mk (gl2Nbar (ϖ ^ n)⁻¹)⁻¹) = 2 * n := by
    change (𝕃).vM gl2GoodK.toIwasawaK ((gl2Nbar (ϖ ^ n)⁻¹)⁻¹)⁻¹ = _
    rw [inv_inv, gl2_vM_nbar_zpow h0 h1 hmax]
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- If `M = G` for a Levi datum of `gl2Data`, then `A_M(F)` lies in the torus `gl2Levi`: it is the
group of scalars. -/
private theorem gl2_AMF_le_of_len_eq_zero (L : (𝔾).ReducedLeviDatum) (hV : L.FV.len = 0) :
    L.AMF ≤ (𝕃).M := fun a ha => by
  obtain ⟨t, ht0, ht⟩ := (L.mem_AMF_iff.1 ha).2
  have hs : specP (𝔾).QV ((𝔾).snd a) = 1 := LinearEquiv.toLinearMap_injective <|
    L.bV.ext fun j => by
      have h0 : L.wtV j = 0 := by
        have := L.hsV.wt_le j; have := L.hsV.neg_len_le j; omega
      refine (ht j).trans ?_
      rw [h0, ht0, one_smul]; rfl
  have hker : (𝔾).snd a ∈ (specP (𝔾).QV).ker := MonoidHom.mem_ker.2 hs
  rw [ker_specP (𝔾).nondeg_QV] at hker
  obtain ⟨c, hc⟩ := hker
  refine ⟨mem_flagLevi_iff.2 fun i => i.elim0, ?_⟩
  change (𝔾).snd a ∈ flagLevi (Q := (𝔾).QV) _ _
  rw [← hc]
  exact scalarGSpin_mem_flagLevi _ _ c

/-- An irreducible unitary representation with a nonzero fixed vector is trivial. -/
private theorem isEquivalent_trivialRep_of_fixed {G : Type} [Group G] [TopologicalSpace G]
    {ω : UnitaryRep G} (hω : ω.IsIrreducible) {v : ω.H} (hv : v ≠ 0) (h : ∀ g, ω.ρ g v = v) :
    (trivialRep G).IsEquivalent ω := by
  let A : (trivialRep G).H →L[ℂ] ω.H := ContinuousLinearMap.toSpanSingleton ℂ v
  have hA (c : ℂ) : A c = c • v := rfl
  refine isEquivalent_of_intertwines_of_isIrreducible (trivialRep_isIrreducible G) hω A
    (fun h0 => hv ?_) fun g (c : ℂ) => ?_
  · have h1 : A (1 : ℂ) = 0 := by rw [h0]; rfl
    rwa [hA, one_smul] at h1
  · refine (congrArg A (trivialRep_ρ_apply G g c)).trans ?_
    exact (congrArg (fun x : ω.H => c • x) (h g)).symm.trans (map_smul (ω.ρ g) c v).symm

/-- If `1` embeds in `i_P^G(ω)`, then `δ_P = 1` and `ω` has a nonzero fixed vector. -/
private theorem TrivialRepEmbeds.exists_fixed {d : GGPData F} (h : TrivialRepEmbeds d) :
    ∃ (L : d.ReducedLeviDatum) (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M),
      L.IsSquareIntegrable (D.leviRep hL) ∧ (∀ p, D.toIwasawaDecomp.delta p = 1) ∧
        ∃ v : D.σ.H, v ≠ 0 ∧ ∀ p : ↥D.P, D.σ.ρ (QuotientGroup.mk p) v = v := by
  obtain ⟨L, D, hL, hW, hV, hsq, f, hf⟩ := h
  have h := exists_fixed_of_embedding hW hV f hf
  exact ⟨L, D, hL, hsq, fun p => (delta_eq_of_bot D hW hV p).trans (h.1 p), h.2⟩

/-- For trivial flags the Levi subgroup is `G`. -/
private theorem eq_top_of_isLevi {d : GGPData F} {FW : IsotropicFlag d.QW}
    {FV : IsotropicFlag d.QV} {M : Subgroup ↥d.G} (hL : d.IsLevi FW FV M) (hW : FW.len = 0)
    (hV : FV.len = 0) : M = ⊤ := by
  have h := hL.isComplement'
  rw [InducedCharacterCheck.whittU_of_len_eq_zero d FW FV hW hV, Subgroup.bot_subgroupOf,
    Subgroup.isComplement'_bot_right, Subgroup.subgroupOf_eq_top,
    InducedCharacterCheck.whittB_of_len_eq_zero d FW FV hW hV] at h
  exact top_le_iff.1 h

/-- If `M = G` and some square-integrable `ω` has a nonzero fixed vector, `G(F)/A_M(F)` is
compact: `ω = 1`. -/
private theorem compactSpace_quotient_of_fixed {d : GGPData F} (L : d.ReducedLeviDatum)
    (hM : L.M = ⊤) {ω : UnitaryRep ↥L.M} (hsq : L.IsSquareIntegrable ω) {v : ω.H} (hv : v ≠ 0)
    (hfix : ∀ m, ω.ρ m v = v) : CompactSpace (↥d.G ⧸ L.AMF) := by
  have hω := isEquivalent_trivialRep_of_fixed hsq.1 hv hfix
  have hc : CompactSpace (↥L.M ⧸ L.AMF.subgroupOf L.M) :=
    isSquareIntegrableMod_trivialRep_iff.1 ((L.isSquareIntegrable_congr hω).2 hsq)
  let q : ↥L.M ⧸ L.AMF.subgroupOf L.M → ↥d.G ⧸ L.AMF :=
    Quotient.map' Subtype.val fun a b h => by
      have h' : a⁻¹ * b ∈ L.AMF.subgroupOf L.M := QuotientGroup.leftRel_apply.1 h
      exact QuotientGroup.leftRel_apply.2 h'
  have hq : Continuous q := continuous_subtypeVal.quotient_map' _
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨QuotientGroup.mk ⟨g, hM ▸ Subgroup.mem_top g⟩, rfl⟩
  exact hqs.compactSpace hq

/-- The argument of `gl2_not_trivialRepEmbeds`: `dim V = 3`, all isotropic flags of `W` are trivial,
those of `V` have length at most `1`, and `G(F)/A_G(F)` is not compact. -/
private theorem not_trivialRepEmbeds_of_not_compactSpace {d : GGPData F} (h3 : finrank F d.V = 3)
    (hW0 : ∀ FW : IsotropicFlag d.QW, FW.len = 0) (hV1 : ∀ FV : IsotropicFlag d.QV, FV.len ≤ 1)
    (hnc : ∀ L : d.ReducedLeviDatum, L.FV.len = 0 → ¬ CompactSpace (↥d.G ⧸ L.AMF)) :
    ¬ TrivialRepEmbeds d := by
  intro hemb
  obtain ⟨L, D, hL, hsq, hδ, v, hv, hfix⟩ := hemb.exists_fixed
  -- `δ_P = 1`, so `P = G` and `M = G`
  have hV0 : D.FV.len = 0 := by
    by_contra h
    obtain ⟨p, hp⟩ := exists_modularCharacter_ne_one h3 D.FW D.FV (hW0 _)
      (by have := hV1 D.FV; omega)
    exact hp (hδ p)
  have hM : L.M = ⊤ := eq_top_of_isLevi hL (hW0 _) hV0
  have hLV : L.FV.len = 0 := by
    by_contra h
    obtain ⟨p, hp⟩ := exists_modularCharacter_ne_one h3 L.FW L.FV (hW0 _)
      (by have := hV1 L.FV; omega)
    have hP : d.whittB L.FW L.FV = ⊤ := top_le_iff.1 (hM ▸ L.isLevi.le)
    let e : ↥(d.whittB L.FW L.FV) ≃ₜ* ↥d.G :=
      (subgroupEquivOfEqCME hP).trans Subgroup.topContinuousMulEquiv
    exact hp (by rw [← e.modularCharacter_apply p, modularCharacter_G, NNReal.coe_one])
  -- `ω = 1`, so `G/A` is compact
  exact hnc L hLV (compactSpace_quotient_of_fixed L hM hsq (v := v) hv
    fun m => hfix ⟨m, hL.le m.property⟩)

/-- **(N) The hypothesis `IsTempered` cannot be replaced by `IsIrreducible`**: on `gl2Data`, with
`Q = G`, the conclusion of the axiom fails for the trivial representation, which is irreducible
(`trivialRep_isIrreducible`).  If `1` embeds in `i_P^G(ω)`, then `δ_P = 1`, so `P = G`, and `ω = 1`
is square-integrable, so `G(F)/A_G(F)` is compact; it is not. -/
theorem gl2_not_trivialRepEmbeds : ¬ TrivialRepEmbeds (𝔾) :=
  not_trivialRepEmbeds_of_not_compactSpace gl2Data_finrank_V
    (fun FW => len_eq_zero_of_forall_eq_bot FW fun _ => Subsingleton.elim _ _)
    gl2_flag_len_le_one fun L hL =>
      gl2_not_compactSpace_quotient L.AMF (gl2_AMF_le_of_len_eq_zero L hL)

/-! ## Agreement with the square-integrable case -/

/-- **(V) Rank at most one at `gl2Data`, `σ = 1` on the torus**, from the tempered statement; it
agrees with `gl2_Lpi_mul_Lpi_everywhere` at `ν = 0`. -/
theorem gl2_Lpi_mul_Lpi_of_isTempered (ψ : NontrivialAddChar F)
    (IW : (𝔾).IwasawaDatum) :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    ∀ a ∈ localSmoothVectors F ((𝔾).parInd D),
    ∀ b ∈ localSmoothVectors F ((𝔾).parInd D),
    ∀ c ∈ localSmoothVectors F ((𝔾).parInd D),
    ∀ e ∈ localSmoothVectors F ((𝔾).parInd D),
      (𝔾).Lpi (CentralCharOn.one (𝔾)) ψ IW ((𝔾).parInd D) a b *
        (𝔾).Lpi (CentralCharOn.one (𝔾)) ψ IW ((𝔾).parInd D) c e =
      (𝔾).Lpi (CentralCharOn.one (𝔾)) ψ IW ((𝔾).parInd D) a e *
        (𝔾).Lpi (CentralCharOn.one (𝔾)) ψ IW ((𝔾).parInd D) c b := by
  intro D a ha b hb c hc e he
  exact D.Lpi_mul_Lpi_parInd_of_isTempered (gl2_borel_conclusion (F := F)).1 ψ IW
    (WavePacketChiAudit.hasCentralChar_parInd_of_trivial D fun _ v => one_smul ℂ v) ha hb hc he

end GSpinGGP.TemperedInductionAudit
