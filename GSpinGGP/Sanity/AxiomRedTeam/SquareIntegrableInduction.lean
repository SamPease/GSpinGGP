/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.SquareIntegrableInduction
import GSpinGGP.Sanity.AxiomRedTeam.ParabolicInductionFiniteLength
import GSpinGGP.Sanity.ThetaFBPAudit

/-!
# Checks of `waldspurger2003_prop_III_4_1_i` and `waldspurger2003_prop_IV_2_2_i`

What was tried, and the outcome:

* **The definitions are neither always true nor always false.**  For a closed normal subgroup `A`
  of `M`, the trivial representation is square-integrable modulo `A` exactly when `M / A` is compact
  (`isSquareIntegrableMod_trivialRep_iff`).  The trivial representation of a subgroup `M` is
  `G`-regular exactly when `N_G(M) ≤ M` (`isGRegular_trivialRep_iff`).  So the hypothesis of
  `G`-regularity of the second axiom excludes the unramified principal series at the trivial
  character, say, and square-integrability excludes the trivial representation of a noncompact
  `M(F)/A_M(F)`.
* **Degenerate instances: `P = G`.**  At `toyD` there is a reduced Levi datum with `M = G`
  (`exists_toyD_topLevi`), and the trivial representation satisfies the hypotheses of both axioms
  (`toyD_hypotheses`).  There the conclusions are proved without the axioms: `i_G^G(1)` is
  irreducible (`toyD_isIrreducible_smoothInd`), and `1` embeds in `i_G^G(1)`
  (`toyD_exists_embedding`), so that the conclusion of the first axiom holds for the tempered
  representation `π = 1` (`toyD_conclusion_III_4_1_i`).
* **Junk values.**  In `IsSquareIntegrableMod` the coefficients are functions on
  `M / A` by the central character, with no choice of representatives.  `A_M(F)` is closed
  (`ReducedLeviDatum.isClosed_AMF`), so `M(F)/A_M(F)` is Hausdorff and its Haar measure is not a
  junk value.
* **Conflicts.**  The two axioms agree with `casselman_isFiniteLength_smoothInd`: irreducible
  representations have finite length.  The first produces objects (`L`, `D`) by an existential
  statement and says nothing on data defined elsewhere.
* **Hidden existence.**  The first axiom gives, for every group `G(F)` with an irreducible tempered
  representation, a Levi datum with a square-integrable representation; this is its content.
* **Automation.**  `simp_all` on `False`, with both axioms' instances at `toyD` in context, finds
  nothing (`toyD_probe`).

Not covered: a proper parabolic subgroup, and an infinite-dimensional `σ`.
-/

open MeasureTheory Topology GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData

noncomputable section

namespace GSpinGGP.AxiomRedTeam

section Definitions

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The trivial representation is square-integrable modulo `A` iff `G / A` is compact.** -/
theorem isSquareIntegrableMod_trivialRep_iff [LocallyCompactSpace G] {A : Subgroup G} [A.Normal] :
    IsSquareIntegrableMod A (trivialRep G) ↔ CompactSpace (G ⧸ A) := by
  have hχ : (trivialRep G).toContRepresentation.HasUnitaryCentralCharacter A :=
    ⟨1, fun a v => by
      change (trivialRep G).ρ a v = _
      rw [trivialRep_ρ_apply]
      simp⟩
  refine ⟨fun h => ?_, fun _ =>
    isSquareIntegrableMod_of_compactSpace (trivialRep_isIrreducible G) hχ⟩
  borelize (G ⧸ A)
  by_contra hc
  have : NoncompactSpace (G ⧸ A) := not_compactSpace_iff.1 hc
  obtain ⟨-, hχ', hL⟩ := isSquareIntegrableMod_iff_memLp.1 h
  have h1 : MemLp (fun _ : G ⧸ A => (1 : ℝ)) 2 (Measure.haar : Measure (G ⧸ A)) := by
    convert hL (1 : ℂ) (1 : ℂ) using 1
    ext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      refine Eq.trans ?_ (hχ'.normCoeffMod_mk (1 : ℂ) (1 : ℂ) g).symm
      exact (show (1 : ℝ) = ‖inner ℂ (1 : ℂ) (1 : ℂ)‖ by simp).trans
        (congrArg (fun x : ℂ => ‖inner ℂ x (1 : ℂ)‖) (trivialRep_ρ_apply G g (1 : ℂ)).symm)
  rcases (memLp_const_iff ENNReal.ofNat_ne_top).1 h1 with h2 | h2
  · exact one_ne_zero h2
  · exact h2.ne (measure_univ_of_isMulLeftInvariant _)

/-- **The trivial representation of `M` is `G`-regular iff `N_G(M) ≤ M`.** -/
theorem isGRegular_trivialRep_iff {M : Subgroup G} :
    IsGRegular M (trivialRep ↥M) ↔ Subgroup.normalizer (M : Set G) ≤ M := by
  refine ⟨fun h n hn => ?_, fun h => isGRegular_of_normalizer_le h _⟩
  by_contra hnM
  exact h ⟨n, hn⟩ hnM ⟨LinearIsometryEquiv.refl ℂ ℂ, fun _ _ => rfl⟩

end Definitions

section Toy

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝕋" => (toyD (F := F))

/-- At `toyD` there is a reduced Levi datum for the empty flags, with `M = G`. -/
theorem exists_toyD_topLevi : ∃ L : (𝕋).ReducedLeviDatum,
    L.FW = emptyFlag _ ∧ L.FV = emptyFlag _ ∧ L.M = ⊤ := by
  classical
  obtain ⟨ιW, _, _, bW, wtW, hsW⟩ := exists_flagSplitting (𝕋).nondeg (emptyFlag (𝕋).QW)
  obtain ⟨ιV, _, _, bV, wtV, hsV⟩ := exists_flagSplitting (𝕋).nondeg_QV (emptyFlag (𝕋).QV)
  have hW1 : Module.finrank F (Fin (𝕋).m → F) ≤ 1 := by
    rw [Module.finrank_fin_fun]; simp [toyD]
  have hV1 : Module.finrank F (𝕋).V ≤ 1 := by
    simp only [GGPData.V]
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]; simp [toyD]
  let L : (𝕋).ReducedLeviDatum :=
    { FW := emptyFlag _, FV := emptyFlag _, ιW := ιW, ιV := ιV, bW := bW, wtW := wtW, bV := bV,
      wtV := wtV, hsW := hsW, hsV := hsV
      reducedW := not_isHypPlane_comp_of_finrank_le _ _ hW1
      reducedV := not_isHypPlane_comp_of_finrank_le _ _ hV1 }
  exact ⟨L, rfl, rfl, L.M_eq_top_of_len_eq_zero rfl rfl⟩

/-- The datum `P = G`, `σ = 1` at `toyD`. -/
abbrev toyTrivData : (𝕋).ParIndData := emptyFlagData (toyD (F := F))
  (trivialRep ((toyD (F := F)).LeviQuot (emptyFlag _) (emptyFlag _)))

/-- At `toyD` every irreducible one-dimensional representation, in particular `1`, is
square-integrable modulo `A_M(F) = M(F)`. -/
theorem toyD_isSquareIntegrable (L : (𝕋).ReducedLeviDatum) :
    L.IsSquareIntegrable (trivialRep ↥L.M) := by
  have h : L.AMF.subgroupOf L.M = ⊤ := by rw [toyD_AMF_eq_top L]; exact Subgroup.top_subgroupOf _
  have : Subsingleton (↥L.M ⧸ L.AMF.subgroupOf L.M) :=
    QuotientGroup.subsingleton_iff.2 h
  exact isSquareIntegrableMod_trivialRep_iff.2 inferInstance

/-- **(V) The hypotheses of both axioms hold at `toyD`, `P = G`, `σ = 1`**, without any
axiom. -/
theorem toyD_hypotheses : ∃ (L : (𝕋).ReducedLeviDatum)
    (hL : (𝕋).IsLevi (toyTrivData (F := F)).FW (toyTrivData (F := F)).FV L.M),
    L.IsSquareIntegrable ((toyTrivData (F := F)).leviRep L hL) ∧
      IsGRegular L.M ((toyTrivData (F := F)).leviRep L hL) := by
  obtain ⟨L, hW, hV, hM⟩ := exists_toyD_topLevi (F := F)
  have hL : (𝕋).IsLevi (emptyFlag _) (emptyFlag _) L.M := by
    have := L.isLevi
    rwa [hW, hV] at this
  exact ⟨L, hL, toyD_isSquareIntegrable L,
    isGRegular_of_normalizer_le (hM ▸ le_top) _⟩

/-- `δ_P = 1` at `toyD` (`G` is commutative). -/
theorem toyD_delta (D : (𝕋).ParIndData) (p : ↥D.P) : D.toIwasawaDecomp.delta p = 1 := by
  have : LocallyCompactSpace ↥D.P := ((𝕋).isClosed_whittB D.FW D.FV).locallyCompactSpace
  have h := TauCeti.modularCharacter_eq_one_of_mem_center (z := p)
    (Subgroup.mem_center_iff.2 fun q => Subtype.ext (toyD_G_comm (q : ↥(𝕋).G) p))
  exact congrArg NNReal.toReal h

/-- **(V) `1` embeds in `i_G^G(1)` at `toyD`**: `c` goes to the constant function `c`. -/
theorem toyD_exists_embedding :
    ∃ f : (smoothRep (trivialRep ↥(𝕋).G)).IntertwiningMap (toyTrivData (F := F)).smoothInd,
      Function.Injective f := by
  set D := toyTrivData (F := F)
  have hs : ∀ c : ℂ, c ∈ smoothVectors D.σ := fun c =>
    (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun k _ => trivialRep_ρ_apply _ k c⟩
  let φ (c : ℂ) : ↥(Representation.coindV D.P.subtype (D.normTwist (smoothRep D.σ))) :=
    ⟨fun _ => ⟨c, hs c⟩, fun p g => Subtype.ext (by
      change c = ((Real.sqrt (D.toIwasawaDecomp.delta p) : ℝ) : ℂ) • c
      rw [toyD_delta, Real.sqrt_one, Complex.ofReal_one, one_smul])⟩
  let ψ (c : ℂ) : D.SmoothIndV := ⟨φ c, by
    change IsOpen (((Representation.coind D.P.subtype
      (D.normTwist (smoothRep D.σ))).stabilizer (φ c) : Subgroup ↥(𝕋).G) : Set ↥(𝕋).G)
    exact Subgroup.isOpen_mono (H₁ := ⊤)
      (fun k _ => Representation.mem_stabilizer.2 (Subtype.ext rfl)) isOpen_univ⟩
  let T : ↥(smoothVectors (trivialRep ↥(𝕋).G)) →ₗ[ℂ] D.SmoothIndV :=
    { toFun := fun v => ψ v.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨⟨T, fun g => ?_⟩, fun v w h => ?_⟩
  · ext v
    exact congrArg ψ (trivialRep_ρ_apply _ g v.val)
  · have h1 : φ v.val = φ w.val := congrArg Subtype.val h
    have h2 := congrArg (fun x : ↥(smoothVectors D.σ) => x.val)
      (congrFun (congrArg Subtype.val h1) 1)
    exact Subtype.ext h2

/-- **(V) `i_G^G(1)` is irreducible at `toyD`**, without the axiom: a function in it is
determined by its value at `1`. -/
theorem toyD_isIrreducible_smoothInd : (toyTrivData (F := F)).smoothInd.IsIrreducible := by
  set D := toyTrivData (F := F)
  let ev (f : D.SmoothIndV) : ℂ := (f.val.val 1).val
  have hev (f f' : D.SmoothIndV) (h : ev f = ev f') : f = f' := by
    refine Subtype.ext (Subtype.ext (funext fun g => ?_))
    have hg : g ∈ D.P := by
      change g ∈ (𝕋).whittB (emptyFlag _) (emptyFlag _)
      rw [whittB_emptyFlag]; trivial
    have key (φ : D.SmoothIndV) :
        φ.val.val g = D.normTwist (smoothRep D.σ) ⟨g, hg⟩ (φ.val.val 1) := by
      have := Representation.mem_coindV.1 φ.val.property ⟨g, hg⟩ 1
      simpa only [Subgroup.coe_subtype, mul_one] using this
    rw [key f, key f']
    exact congrArg _ (Subtype.ext h)
  obtain ⟨φ, hφ⟩ := toyD_exists_embedding (F := F)
  have hne : Nontrivial ↥(smoothVectors (trivialRep ↥(𝕋).G)) :=
    ⟨⟨show (trivialRep ↥(𝕋).G).H from (1 : ℂ),
      (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ,
      fun k _ => trivialRep_ρ_apply _ k _⟩⟩,
      0, fun h => one_ne_zero (α := ℂ) (congrArg Subtype.val h)⟩
  have : Nontrivial D.SmoothIndV := hφ.nontrivial
  have : Nontrivial (Subrepresentation D.smoothInd) := by
    refine ⟨⊥, ⊤, fun h => ?_⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : D.SmoothIndV)
    have hx' : x ∈ (⊥ : Subrepresentation D.smoothInd) := h ▸ trivial
    exact hx hx'
  refine ⟨fun W => or_iff_not_imp_left.2 fun hW => ?_⟩
  -- a nonzero `f ∈ W` spans the whole space
  obtain ⟨f, hfW, hf⟩ : ∃ f ∈ W, f ≠ 0 := by
    by_contra! h
    refine hW (Subrepresentation.ext (Submodule.eq_bot_iff _ |>.2 fun f hf => h f hf))
  have hf1 : ev f ≠ 0 := fun h => hf (hev f 0 h)
  refine Subrepresentation.ext (Submodule.eq_top_iff'.2 fun f' => ?_)
  have h : f' = (ev f' / ev f) • f := hev _ _ (show ev f' = ev f' / ev f * ev f from
    (div_mul_cancel₀ (ev f') hf1).symm)
  rw [h]
  exact W.toSubmodule.smul_mem _ hfW

/-- **(V) The conclusion of `waldspurger2003_prop_III_4_1_i` at `toyD`, `π = 1`**, without the
axiom; `1` is tempered there (`toyD_trivialRep_isTempered`). -/
theorem toyD_conclusion_III_4_1_i : IsTempered (trivialRep ↥(𝕋).G) ∧
    ∃ (L : (𝕋).ReducedLeviDatum) (D : (𝕋).ParIndData) (hL : (𝕋).IsLevi D.FW D.FV L.M),
      L.IsSquareIntegrable (D.leviRep L hL) ∧
        ∃ f : (smoothRep (trivialRep ↥(𝕋).G)).IntertwiningMap D.smoothInd,
          Function.Injective f := by
  obtain ⟨L, hL, hsq, -⟩ := toyD_hypotheses (F := F)
  exact ⟨toyD_trivialRep_isTempered, L, _, hL, hsq, toyD_exists_embedding⟩

/-- The second axiom at `toyD`, `P = G`, `σ = 1`: it agrees with `toyD_isIrreducible_smoothInd`. -/
theorem toyD_conclusion_IV_2_2_i : (toyTrivData (F := F)).smoothInd.IsIrreducible := by
  obtain ⟨L, hL, hsq, hreg⟩ := toyD_hypotheses (F := F)
  exact waldspurger2003_prop_IV_2_2_i L _ hL hsq hreg

/-- Automation probe on `False`. -/
theorem toyD_probe (F : Type) [NontriviallyNormedField F] [PAdicField F] : True := by
  have _h1 := waldspurger2003_prop_III_4_1_i (toyD (F := F)) _ toyD_trivialRep_isTempered
  have _h2 := toyD_conclusion_IV_2_2_i (F := F)
  have _h3 := toyD_isIrreducible_smoothInd (F := F)
  fail_if_success (exfalso; simp_all; done)
  trivial

end Toy

end GSpinGGP.AxiomRedTeam
