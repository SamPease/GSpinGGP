/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.SquareIntegrableInduction
import GSpinGGP.Sanity.AxiomRedTeam.InducedCharacter
import GSpinGGP.Sanity.AxiomRedTeam.ParabolicInductionFiniteLength
import GSpinGGP.Sanity.ThetaFBPAudit

/-!
# Checks of `waldspurger2003_prop_III_4_1_i`, `waldspurger2003_prop_IV_2_2_i` and
`waldspurger2003_prop_III_4_1_ii`

What was tried, and the outcome, for the first two (called the first and the second axiom):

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

* **A proper parabolic subgroup.**  On `gl2Data`, with `M` the split torus `gl2Levi`, the trivial
  representation is square-integrable modulo `A_M(F) = M(F)`
  (`gl2Levi_isSquareIntegrable_trivialRep`) and not `G`-regular, because of the Weyl element
  (`gl2Levi_not_isGRegular_trivialRep`, `gl2_hypotheses`).

Not covered: a proper parabolic subgroup with a `G`-regular `σ`, and an infinite-dimensional `σ`.

For `waldspurger2003_prop_III_4_1_ii`:

* **`P = G`.**  For two characters `χ`, `χ'` of `G(F)` the hypotheses force `χ = χ'`; this is
  proved without the axiom (`eq_of_common_constituent_top`).  For `χ ≠ χ'`, in particular for two
  unramified twists of one `χ` that differ on `G(F)`, there is no common constituent, and the axiom
  says nothing.  This is Schur's lemma.
* **The hypotheses hold** at `toyD` (`toyD_conclusion_III_4_1_ii`; the scalars of the previous item
  are there `1`, `toyD_actsByScalar`).
* **Junk values.**  An injective map from a zero space would make the hypotheses empty; the smooth
  vectors of an irreducible `π` are not zero (`smoothVectors_ne_bot_of_isIrreducible`).
* **A proper parabolic subgroup, and conflicts.**  On `gl2Data` let `χ`, `χ'` be unitary characters
  of the torus, and suppose that `i_B^G(χ)` and `i_B^G(χ')` have a common constituent.  With
  `bp_eq_3_4_3_parInd` the axiom gives `χ(t) + χ(w t w⁻¹) = χ'(t) + χ'(w t w⁻¹)` for the regular `t`
  of the derived torus (`gl2_common_constituent`), which is what `χ' ∈ {χ, χ ∘ Ad(w)}` implies.
  In particular the hypotheses exclude the pairs of characters for which the sums differ.
* **Automation.**  `simp_all` on `False` with the instances at `toyD` finds nothing
  (`toyD_probe_III_4_1_ii`).
-/

open MeasureTheory Topology GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData

noncomputable section

namespace GSpinGGP.AxiomRedTeam

section Definitions

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The trivial representation is square-integrable modulo `A` iff `G / A` is compact.** -/
theorem isSquareIntegrableMod_trivialRep_iff [LocallyCompactSpace G] {A : Subgroup G} [A.Normal] :
    IsSquareIntegrableMod A (trivialRep G) ↔ CompactSpace (G ⧸ A) := by
  have : FiniteDimensional ℂ (trivialRep G).H := inferInstanceAs (FiniteDimensional ℂ ℂ)
  exact isSquareIntegrableMod_iff_compactSpace_of_finiteDimensional (trivialRep_isIrreducible G)
    ⟨1, fun a v => by
      change (trivialRep G).ρ a v = _
      rw [trivialRep_ρ_apply]
      simp⟩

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
    L.IsSquareIntegrable ((toyTrivData (F := F)).leviRep hL) ∧
      IsGRegular L.M ((toyTrivData (F := F)).leviRep hL) := by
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
      L.IsSquareIntegrable (D.leviRep hL) ∧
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

/-- The smooth vectors of an irreducible unitary representation of `G(F)` are not zero. -/
theorem smoothVectors_ne_bot_of_isIrreducible {d : GGPData F} {π : UnitaryRep ↥d.G}
    (hπ : π.IsIrreducible) : smoothVectors π ≠ ⊥ := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have := hπ.1
  exact smoothVectors_ne_bot_of_dense
    (dense_smoothVectors_of_compactOpen (exists_compactOpenSubgroup_subset (G₀ := ↥d.G)) π)

/-- `p ∈ P(F)` acts on `σ δ_P^{1/2}` by the scalar `z`. -/
def ActsByScalar {d : GGPData F} (D : d.ParIndData) (p : ↥D.P) (z : ℂ) : Prop :=
  ∀ v : D.σ.H, ((Real.sqrt (D.toIwasawaDecomp.delta p) : ℝ) : ℂ) •
    D.σ.ρ (QuotientGroup.mk p) v = z • v

/-- If `P = G` and `p` acts on `σ δ_P^{1/2}` by a scalar `z`, it acts on `i_G^G(σ^∞)` by `z`. -/
private theorem smoothInd_eq_smul {d : GGPData F} (D : d.ParIndData) (hP : ∀ g, g ∈ D.P)
    (p : ↥D.P) (z : ℂ) (hz : ActsByScalar D p z) (φ : D.SmoothIndV) :
    D.smoothInd (p : ↥d.G) φ = z • φ := by
  have key (q : ↥D.P) (g : ↥d.G) :
      φ.val.val ((q : ↥d.G) * g) = D.normTwist (smoothRep D.σ) q (φ.val.val g) :=
    Representation.mem_coindV.1 φ.val.property q g
  refine Subtype.ext (Subtype.ext (funext fun x => ?_))
  change φ.val.val (x * p) = z • φ.val.val x
  have h1 := key ⟨x, hP x⟩ p
  have h2 := key ⟨x, hP x⟩ 1
  have h3 := key p 1
  have h4 : D.normTwist (smoothRep D.σ) p (φ.val.val 1) = z • φ.val.val 1 :=
    Subtype.ext (hz (φ.val.val 1).val)
  rw [mul_one] at h2 h3
  rw [h3, h4, map_smul] at h1
  exact h1.trans (congrArg (z • ·) h2.symm)

/-- If `P = G` and `p` acts on `σ δ_P^{1/2}` by a scalar `z`, it acts by the same scalar on every
smooth representation embedded in `i_G^G(σ^∞)`. -/
private theorem apply_eq_smul_of_injective {d : GGPData F} (D : d.ParIndData)
    (hP : ∀ g, g ∈ D.P) (p : ↥D.P) (z : ℂ)
    (hz : ActsByScalar D p z) {π : UnitaryRep ↥d.G}
    (f : (smoothRep π).IntertwiningMap D.smoothInd) (hf : Function.Injective f)
    (w : ↥(smoothVectors π)) : smoothRep π (p : ↥d.G) w = z • w :=
  hf <| ((DFunLike.congr_fun (f.isIntertwining' (p : ↥d.G)) w).trans
    (smoothInd_eq_smul D hP p z hz (f w))).trans (map_smul f z w).symm

/-- **(V) `P = P' = G`, with `G(F)` acting by scalars**: let `z(g)` and `z'(g)` be the scalars by
which `g` acts on `σ δ_P^{1/2}` and `σ' δ_{P'}^{1/2}`.  If `i_G^G(σ)` and `i_G^G(σ')` have a common
irreducible constituent, `z = z'`, without the axiom.  So two characters of `G(F)`, for instance two
unramified twists of one character, that are different have no common constituent. -/
theorem eq_of_common_constituent_top {d : GGPData F} {D D' : d.ParIndData}
    (hP : ∀ g, g ∈ D.P) (hP' : ∀ g, g ∈ D'.P) {z z' : ↥d.G → ℂ}
    (hz : ∀ p : ↥D.P, ActsByScalar D p (z p)) (hz' : ∀ p : ↥D'.P, ActsByScalar D' p (z' p))
    {π : UnitaryRep ↥d.G} (hπ : π.IsIrreducible)
    (f : (smoothRep π).IntertwiningMap D.smoothInd) (hf : Function.Injective f)
    (f' : (smoothRep π).IntertwiningMap D'.smoothInd) (hf' : Function.Injective f') : z = z' := by
  have h1 := fun g => apply_eq_smul_of_injective D hP ⟨g, hP g⟩ (z g) (hz ⟨g, hP g⟩) f hf
  have h2 := fun g => apply_eq_smul_of_injective D' hP' ⟨g, hP' g⟩ (z' g) (hz' ⟨g, hP' g⟩) f' hf'
  obtain ⟨v, hv, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (smoothVectors_ne_bot_of_isIrreducible hπ)
  funext g
  have hw : (⟨v, hv⟩ : ↥(smoothVectors π)) ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
  exact smul_left_injective ℂ hw ((h1 g _).symm.trans (h2 g _))

/-- The scalars at `toyD`, `σ = 1`, are `1`. -/
theorem toyD_actsByScalar (p : ↥(toyTrivData (F := F)).P) :
    ActsByScalar (toyTrivData (F := F)) p 1 := fun v => by
  rw [toyD_delta, Real.sqrt_one, Complex.ofReal_one, one_smul, one_smul]
  exact trivialRep_ρ_apply _ _ v

/-- The third axiom at `toyD`, `P = P' = G`, `σ = σ' = 1`, `π = 1`: the hypotheses hold. -/
theorem toyD_conclusion_III_4_1_ii :
    ((𝕋).parInd (toyTrivData (F := F))).IsEquivalent ((𝕋).parInd (toyTrivData (F := F))) := by
  obtain ⟨L, hL, hsq, -⟩ := toyD_hypotheses (F := F)
  obtain ⟨f, hf⟩ := toyD_exists_embedding (F := F)
  exact waldspurger2003_prop_III_4_1_ii (trivialRep_isIrreducible _) hsq hsq f hf f hf

/-- Automation probe on `False`. -/
theorem toyD_probe_III_4_1_ii (F : Type) [NontriviallyNormedField F] [PAdicField F] : True := by
  have _h1 := toyD_conclusion_III_4_1_ii (F := F)
  have _h2 := toyD_conclusion_IV_2_2_i (F := F)
  have _h3 := toyD_hypotheses (F := F)
  fail_if_success (exfalso; simp_all; done)
  trivial

end Toy

section ProperParabolicGL2

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝔾" => (GGPData.gl2Data (F := F))
local notation "𝕃" => (GGPData.gl2Levi (F := F))

private theorem gl2WeylV_specP_0 :
    specP (𝔾).QV (gl2WeylV (F := F)) (GGPData.gl2Basis 0) = -(GGPData.gl2Basis 2) := by
  change (specP (𝔾).QV (gl2WeylV (F := F)) : (𝔾).V →ₗ[F] (𝔾).V) _ = _
  rw [gl2WeylV, specP_gspinPair, mul_apply_eq_comp, quadReflection_apply,
    quadReflection_apply, GGPData.gl2_QV_eq, GGPData.gl2_QV_eq,
    GGPData.gl2_polar, GGPData.gl2_polar]; simp

private theorem gl2WeylV_specP_1 :
    specP (𝔾).QV (gl2WeylV (F := F)) (GGPData.gl2Basis 1) = -(GGPData.gl2Basis 1) := by
  change (specP (𝔾).QV (gl2WeylV (F := F)) : (𝔾).V →ₗ[F] (𝔾).V) _ = _
  rw [gl2WeylV, specP_gspinPair, mul_apply_eq_comp, quadReflection_apply,
    quadReflection_apply, GGPData.gl2_QV_eq, GGPData.gl2_QV_eq,
    GGPData.gl2_polar, GGPData.gl2_polar]; simp; module

private theorem gl2WeylV_specP_2 :
    specP (𝔾).QV (gl2WeylV (F := F)) (GGPData.gl2Basis 2) = -(GGPData.gl2Basis 0) := by
  change (specP (𝔾).QV (gl2WeylV (F := F)) : (𝔾).V →ₗ[F] (𝔾).V) _ = _
  rw [gl2WeylV, specP_gspinPair, mul_apply_eq_comp, quadReflection_apply,
    quadReflection_apply, GGPData.gl2_QV_eq, GGPData.gl2_QV_eq,
    GGPData.gl2_polar, GGPData.gl2_polar]; simp

private theorem mem_flagLevi_W_gl2 (x : GSpin (𝔾).QW) :
    x ∈ flagLevi (Q := (𝔾).QW) (𝕃).bW (𝕃).wtW := by
  rw [mem_flagLevi_iff]; intro i; exact i.elim0

/-- The Weyl element normalizes the torus `gl2Levi.M`. -/
theorem gl2Weyl_mem_normalizer : gl2Weyl (F := F) ∈ Subgroup.normalizer ((𝕃).M : Set ↥(𝔾).G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro m
  have conj_mem : ∀ x ∈ (𝕃).M, gl2Weyl * x * gl2Weyl⁻¹ ∈ (𝕃).M := by
    intro x hx
    obtain ⟨s, e, hV⟩ := gl2_flagLevi_eq_scalar_mul_torus hx.2
    refine ⟨mem_flagLevi_W_gl2 _, ?_⟩
    show (𝔾).snd (gl2Weyl * x * gl2Weyl⁻¹) ∈ flagLevi (Q := (𝔾).QV) (𝔾).stdBasis (𝔾).stdWt
    have h1 : (𝔾).snd (gl2Weyl * x * gl2Weyl⁻¹) =
        gl2WeylV * ((𝔾).snd x) * gl2WeylV⁻¹ := by
      rw [map_mul, map_mul, map_inv, gl2Weyl, GGPData.snd_inr]
    rw [h1, hV]
    have hcomm : gl2WeylV * scalarGSpin (𝔾).QV s = scalarGSpin (𝔾).QV s * gl2WeylV :=
      Subgroup.mem_center_iff.1 (scalarGSpin_mem_center _ s) gl2WeylV
    have h2 : gl2WeylV * (scalarGSpin (𝔾).QV s * GGPData.gl2Torus e) * gl2WeylV⁻¹ =
        scalarGSpin (𝔾).QV s * (gl2WeylV * GGPData.gl2Torus e * gl2WeylV⁻¹) := by
      rw [← mul_assoc, hcomm, mul_assoc, mul_assoc, mul_assoc]
    rw [h2, gl2WeylV_conj_torus]
    exact (flagLevi (Q := (𝔾).QV) (𝔾).stdBasis (𝔾).stdWt).mul_mem
      (scalarGSpin_mem_flagLevi _ _ s)
      ((flagLevi (Q := (𝔾).QV) (𝔾).stdBasis (𝔾).stdWt).mul_mem
        (scalarGSpin_mem_flagLevi _ _ e) (GGPData.gl2_torus_mem_M e⁻¹).2)
  constructor
  · exact conj_mem m
  · intro h
    have h2 : gl2Weyl * (gl2Weyl * m * gl2Weyl⁻¹) * gl2Weyl⁻¹ ∈ (𝕃).M := conj_mem _ h
    have hw2 : gl2Weyl * gl2Weyl ∈ (𝕃).M := by
      refine ⟨mem_flagLevi_W_gl2 _, ?_⟩
      show (𝔾).snd (gl2Weyl * gl2Weyl) ∈ flagLevi (Q := (𝔾).QV) (𝔾).stdBasis (𝔾).stdWt
      rw [map_mul, gl2Weyl, GGPData.snd_inr]
      have hspec : specP (𝔾).QV (gl2WeylV * gl2WeylV) = 1 := by
        let S : (𝔾).V →ₗ[F] (𝔾).V := (specP (𝔾).QV (gl2WeylV (F := F))).toLinearMap
        have hS0 : S (GGPData.gl2Basis 0) = -(GGPData.gl2Basis 2) := gl2WeylV_specP_0
        have hS1 : S (GGPData.gl2Basis 1) = -(GGPData.gl2Basis 1) := gl2WeylV_specP_1
        have hS2 : S (GGPData.gl2Basis 2) = -(GGPData.gl2Basis 0) := gl2WeylV_specP_2
        have hSS : S.comp S = LinearMap.id := GGPData.gl2Basis.ext fun i => by
          change S (S (GGPData.gl2Basis i)) = GGPData.gl2Basis i
          match i with
          | ⟨0, _⟩ => rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, hS0, map_neg, hS2, neg_neg]
          | ⟨1, _⟩ => rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, hS1, map_neg, hS1, neg_neg]
          | ⟨2, _⟩ => rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, hS2, map_neg, hS0, neg_neg]
        exact LinearEquiv.toLinearMap_injective (by rw [map_mul]; exact hSS)
      have hker : gl2WeylV * gl2WeylV ∈ (specP (𝔾).QV).ker := by
        rw [MonoidHom.mem_ker]; exact hspec
      rw [ker_specP (𝔾).nondeg_QV] at hker
      obtain ⟨c, hc⟩ := hker
      rw [← hc]
      exact scalarGSpin_mem_flagLevi _ _ c
    have hm : m = (gl2Weyl * gl2Weyl)⁻¹ * (gl2Weyl * (gl2Weyl * m * gl2Weyl⁻¹) * gl2Weyl⁻¹) *
        (gl2Weyl * gl2Weyl) := by group
    rw [hm]
    exact (𝕃).M.mul_mem ((𝕃).M.mul_mem ((𝕃).M.inv_mem hw2) h2) hw2

/-- The Weyl element does not lie in the torus. -/
theorem gl2Weyl_not_mem_M : gl2Weyl (F := F) ∉ (𝕃).M := by
  intro hm
  have hV : (𝔾).snd (gl2Weyl (F := F)) ∈ flagLevi (Q := (𝔾).QV) (𝔾).stdBasis (𝔾).stdWt := hm.2
  rw [gl2Weyl, GGPData.snd_inr] at hV
  have h0 := GGPData.gl2_levi_apply hV 0
  rw [gl2WeylV_specP_0] at h0
  have h2 := congrArg (fun v => GGPData.gl2Basis.repr v 2) h0
  simp only [map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), mul_zero] at h2
  exact neg_ne_zero.2 one_ne_zero h2

/-- On the proper parabolic `gl2Levi`, the trivial representation is not `G`-regular. -/
theorem gl2Levi_not_isGRegular_trivialRep : ¬ IsGRegular (𝕃).M (trivialRep ↥(𝕃).M) := by
  rw [isGRegular_trivialRep_iff]
  intro hle
  exact gl2Weyl_not_mem_M (hle gl2Weyl_mem_normalizer)

/-- `A_M(F) = M(F)` at `gl2Levi`, a split torus. -/
theorem gl2Levi_AMF_eq_M : (𝕃).AMF = (𝕃).M :=
  le_antisymm (𝕃).AMF_le_M GGPData.gl2_M_le_AMF

/-- `1` is square-integrable modulo `A_M(F)` on the split torus `gl2Levi`. -/
theorem gl2Levi_isSquareIntegrable_trivialRep :
    (𝕃).IsSquareIntegrable (trivialRep ↥(𝕃).M) := by
  have : LocallyCompactSpace ↥(𝕃).M := (𝕃).toFlagLeviDatum.locallyCompactSpace_M
  have : ((𝕃).AMF.subgroupOf (𝕃).M).Normal := (𝕃).normal_AMF_subgroupOf
  have h : (𝕃).AMF.subgroupOf (𝕃).M = ⊤ := by
    rw [gl2Levi_AMF_eq_M]; exact Subgroup.subgroupOf_self _
  have : Subsingleton (↥(𝕃).M ⧸ (𝕃).AMF.subgroupOf (𝕃).M) := QuotientGroup.subsingleton_iff.2 h
  exact isSquareIntegrableMod_trivialRep_iff.2 inferInstance

/-- **(V) The datum `i_B^G(1)` on `gl2Data`**, `B` a proper parabolic subgroup: `σ = 1` is
square-integrable and not `G`-regular.  So the second axiom does not apply to it, as it should not
in general, while the hypotheses of the wave-packet axiom do hold. -/
theorem gl2_hypotheses :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    (𝕃).IsSquareIntegrable (D.leviRep (𝕃).isLevi) ∧
      ¬ IsGRegular (𝕃).M (D.leviRep (𝕃).isLevi) := by
  intro D
  have heq : (D.leviRep (𝕃).isLevi).IsEquivalent (trivialRep ↥(𝕃).M) :=
    ⟨LinearIsometryEquiv.refl ℂ ℂ, fun m v => by
      change ((1 : Circle) : ℂ) • v = v
      simp⟩
  exact ⟨((𝕃).isSquareIntegrable_congr heq).2 gl2Levi_isSquareIntegrable_trivialRep,
    fun h => gl2Levi_not_isGRegular_trivialRep ((isGRegular_congr heq).1 h)⟩

/-- If `1` is square-integrable modulo `A_M(F)`, so is every unitary character `χ` of `M(F)`. -/
private theorem isSquareIntegrable_leviRep_char {d : GGPData F} (L : d.ReducedLeviDatum)
    (h1 : L.IsSquareIntegrable (trivialRep ↥L.M)) (K : Subgroup ↥d.G)
    (hK : IsCompact (K : Set ↥d.G))
    (hm : ∀ g : ↥d.G, ∃ p ∈ d.whittB L.FW L.FV, ∃ k ∈ K, g = p * k) (χ : ↥L.Mamb →ₜ* Circle) :
    L.IsSquareIntegrable (ParIndData.leviRep
      (⟨L.FW, L.FV, K, hK, hm, (charRep χ).comapCME L.equivLeviQuot.symm⟩ : d.ParIndData)
        L.isLevi) := by
  let χM : ↥L.M →ₜ* Circle :=
    ⟨χ.toMonoidHom.comp (L.equivLeviQuot.symm.toMulEquiv.toMonoidHom.comp
      L.isLevi.leviQuotEquiv.toMonoidHom),
      χ.continuous.comp (L.equivLeviQuot.symm.continuous.comp L.isLevi.continuous_leviQuotEquiv)⟩
  have he : ((trivialRep ↥L.M).twist χM).IsEquivalent (ParIndData.leviRep
      (⟨L.FW, L.FV, K, hK, hm, (charRep χ).comapCME L.equivLeviQuot.symm⟩ : d.ParIndData)
        L.isLevi) := ⟨LinearIsometryEquiv.refl ℂ ℂ, fun _ _ => rfl⟩
  exact (L.isSquareIntegrable_congr he).1 (IsSquareIntegrableMod.twist h1 χM)

/-- Equivalent representations have the same character. -/
private theorem charG_congr {d : GGPData F} {π π' : UnitaryRep ↥d.G} (h : π.IsEquivalent π') :
    charG d π = charG d π' := by
  rw [charG_eq_characterOn, charG_eq_characterOn, characterOn_congr h]

/-- For every continuous unitary character `χ` of the torus, the inducing representation of
`i_B^G(χ)` is square-integrable modulo `A_M(F) = M(F)`. -/
theorem gl2_isSquareIntegrable_char (χ : ↥(𝕃).Mamb →* Circle) (hχ : Continuous χ) :
    (𝕃).IsSquareIntegrable ((InducedCharacterCheck.gl2ParIndData χ hχ).leviRep (𝕃).isLevi) :=
  isSquareIntegrable_leviRep_char 𝕃 gl2Levi_isSquareIntegrable_trivialRep _ _ _ ⟨χ, hχ⟩

/-- **(C) Principal series of `gl2Data` with a common constituent**: the axiom and the formula
`bp_eq_3_4_3_parInd` for the induced character give `χ(t) + χ(w t w⁻¹) = χ'(t) + χ'(w t w⁻¹)`. -/
theorem gl2_common_constituent {χ χ' : ↥(𝕃).Mamb →* Circle} (hχ : Continuous χ)
    (hχ' : Continuous χ') {π : UnitaryRep ↥(𝔾).G} (hπ : π.IsIrreducible)
    (f : (smoothRep π).IntertwiningMap (InducedCharacterCheck.gl2ParIndData χ hχ).smoothInd)
    (hf : Function.Injective f)
    (f' : (smoothRep π).IntertwiningMap (InducedCharacterCheck.gl2ParIndData χ' hχ').smoothInd)
    (hf' : Function.Injective f') {c : Fˣ} (hc : (c : F) ≠ 1) :
    (χ (gl2TorusM c) : ℂ) + (χ (gl2TorusConjM c) : ℂ) =
      (χ' (gl2TorusM c) : ℂ) + (χ' (gl2TorusConjM c) : ℂ) := by
  have he := waldspurger2003_prop_III_4_1_ii hπ (gl2_isSquareIntegrable_char χ hχ)
    (gl2_isSquareIntegrable_char χ' hχ') f hf f' hf'
  have h1 := InducedCharacterCheck.check_bp_gl2_torus χ hχ hc
  have h2 := InducedCharacterCheck.check_bp_gl2_torus χ' hχ' hc
  have hch := charG_congr he
  have hc' : (c : F)⁻¹ ≠ 1 := fun h => hc (inv_eq_one.1 h)
  have hpos : 0 < absF ((1 - (c : F)⁻¹) * (1 - (c : F))) :=
    absF_pos (mul_ne_zero (sub_ne_zero.2 hc'.symm) (sub_ne_zero.2 (Ne.symm hc)))
  refine mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'))
    (h1.symm.trans ((congrFun hch _).trans h2))

end ProperParabolicGL2

end GSpinGGP.AxiomRedTeam
