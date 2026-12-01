/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.SmoothRepresentations
import GSpinGGP.Sanity.AxiomRedTeam.Tits
import GSpinGGP.TraceFormula.ParIndFiniteLength

/-!
# Checks of `cartier_admissible_leviQuot` (Cartier's Corollary 2.3 for the Levi quotient)

What was tried, and the outcome:

* **Junk values / degenerate representations.** The zero representation is not irreducible
  (`UnitaryRep.IsIrreducible` asks for `Nontrivial π.H`; `not_isIrreducible_of_subsingleton`), so
  the axiom says nothing about it (its conclusion holds there anyway). Every finite-dimensional
  unitary representation of any topological group has admissible smooth part
  (`isAdmissible_smoothRep_of_finiteDimensional`, without the axiom): the axiom has content only in
  infinite dimension.
* **Empty flags: agreement with `cartier_smoothVectors_dense_admissible`.** For empty flags
  `P = G` and `U = 1` (`whittB_emptyFlag`, `whittU_emptyFlag`), so `G` itself is a Levi subgroup
  (`isLevi_top_emptyFlag`) and `G(F) ≃ₜ* P/U` (`emptyFlagEquiv`). Admissibility and irreducibility
  transport along this isomorphism (`isAdmissible_smoothRep_comapCME_iff`,
  `UnitaryRep.isIrreducible_comapCME`), so there the new axiom follows from the old one
  (`cartier_admissible_emptyFlag_of_old`, which does not use the new axiom) and the admissibility
  half of the old one follows from the new one (`cartier_old_admissible_of_new`): the two agree.
  On `toyD` (`W = 0`, `V` a line, Witt index `0`) the empty flags are the full flags, and the
  axiom's instance there is verified for the trivial representation (`toyD_cartier_levi_check`).
* **A torus Levi.** At `Sanity.hypVData` (`V` a hyperbolic plane) with full flags, `F_V` a line,
  `P = G` (`whittB_eq_top_of_isHypPlane_V`) and the Levi quotient is commutative
  (`hypV_leviQuot_comm`). Its characters are irreducible and have admissible smooth part without
  the axiom (`hypV_cartier_levi_check` for the trivial character, and
  `isAdmissible_smoothRep_of_finiteDimensional` for all of them). That every irreducible unitary
  representation of a commutative group is a character (Schur's lemma for unitary
  representations) is not formalized here, so this case is consistency, not a full verification.
* **Conflicts.** With `cartier_smoothVectors_dense_admissible`: as above. With the proved
  `UnitaryRep.dense_smoothVectors`: together they give Cartier's full Corollary 2.3 on every Levi
  quotient (`cartier_full_leviQuot`), the shape of the axiom for `G(F)`. With the proved
  `GGPData.isAdmissible_parInd`: every tempered induction datum induces an admissible
  representation (`isAdmissible_parInd_of_isTempIndData`), which is true. With
  `hc_character_exists_admissible` (stated on `G(F)`): at empty flags the new axiom yields its
  hypotheses for `π ∘ e` exactly as the old axiom does (`cartier_old_admissible_of_new`). With
  `flath_tensor_decomposition`: no shared object (it is stated for a product of two groups, the
  Levi quotient is not presented as one).
* **Hidden existence.** The statement contains no object defined by choice (no
  `if h : ∃ …` normalization); its conclusion is a property of `π^∞` only, so it forces no
  existence.
* **Automation.** `exact?` and `aesop` on `False`, with the axiom's instance at `toyD` (trivial
  representation, empty flags) and with `cartier_full_leviQuot` in context, found nothing
  (2026-12-01).

Not covered: an infinite-dimensional irreducible unitary representation of a nonabelian Levi
quotient (none can be built here); a concrete instance at a proper parabolic (both concrete data
above have `P = G`; proper parabolics are covered only through the finite-dimensional lemma).
-/

open Topology GSpinGGP GSpinGGP.Sanity

noncomputable section

namespace GSpinGGP.AxiomRedTeam

set_option linter.unusedSectionVars false

section General

variable {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G']
  [TopologicalSpace G'] [IsTopologicalGroup G']

/-- The zero representation is not irreducible. -/
theorem not_isIrreducible_of_subsingleton (π : UnitaryRep G) [Subsingleton π.H] :
    ¬ π.IsIrreducible :=
  fun h => not_nontrivial π.H h.1

/-- A finite-dimensional unitary representation has admissible smooth part. -/
theorem isAdmissible_smoothRep_of_finiteDimensional (π : UnitaryRep G)
    [FiniteDimensional ℂ π.H] : (smoothRep π).IsAdmissible :=
  (isAdmissible_iff_isAdmissible_smoothRep π).1 fun _ _ _ => inferInstance

/-- `(π ∘ e)^K = π^{e(K)}`. -/
theorem fixedSpace_comapCME (e : G ≃ₜ* G') (π : UnitaryRep G') (K : Subgroup G) :
    fixedSpace (π.comapCME e) K = fixedSpace π (K.map (e : G ≃* G').toMonoidHom) := by
  ext v
  constructor
  · rintro hv _ ⟨k, hk, rfl⟩
    exact hv k hk
  · intro hv k hk
    exact hv _ ⟨k, hk, rfl⟩

/-- Admissibility transports along an isomorphism of topological groups. -/
theorem isAdmissible_comapCME_iff (e : G ≃ₜ* G') (π : UnitaryRep G') :
    IsAdmissible (π.comapCME e) ↔ IsAdmissible π := by
  have hmapo : ∀ K : Subgroup G, IsOpen (K : Set G) →
      IsOpen ((K.map (e : G ≃* G').toMonoidHom : Subgroup G') : Set G') := fun K hK => by
    rw [Subgroup.coe_map]
    exact e.toHomeomorph.isOpenMap _ hK
  have hmapc : ∀ K : Subgroup G, IsCompact (K : Set G) →
      IsCompact ((K.map (e : G ≃* G').toMonoidHom : Subgroup G') : Set G') := fun K hK => by
    rw [Subgroup.coe_map]
    exact hK.image e.continuous
  constructor
  · intro h K' hKo hKc
    have hmap : (K'.comap (e : G ≃* G').toMonoidHom).map (e : G ≃* G').toMonoidHom = K' :=
      Subgroup.map_comap_eq_self_of_surjective (e : G ≃* G').surjective K'
    have := h (K'.comap (e : G ≃* G').toMonoidHom) (hKo.preimage e.continuous)
      (e.toHomeomorph.isCompact_preimage.2 hKc)
    rw [fixedSpace_comapCME, hmap] at this
    exact this
  · intro h K hKo hKc
    rw [fixedSpace_comapCME]
    exact h _ (hmapo K hKo) (hmapc K hKc)

/-- Admissibility of the smooth part transports along an isomorphism of topological groups. -/
theorem isAdmissible_smoothRep_comapCME_iff (e : G ≃ₜ* G') (π : UnitaryRep G') :
    (smoothRep (π.comapCME e)).IsAdmissible ↔ (smoothRep π).IsAdmissible := by
  rw [← isAdmissible_iff_isAdmissible_smoothRep, ← isAdmissible_iff_isAdmissible_smoothRep,
    isAdmissible_comapCME_iff]

/-- `⊤ ≃ₜ* G`. -/
def topContinuousMulEquiv : ↥(⊤ : Subgroup G) ≃ₜ* G where
  toMulEquiv := Subgroup.topEquiv
  continuous_toFun := continuous_subtypeVal
  continuous_invFun := continuous_id.subtype_mk _

end General

section Levi

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **Cartier's full Corollary 2.3 on every Levi quotient**: density (a theorem) and
admissibility (the axiom). -/
theorem cartier_full_leviQuot (d : GGPData F) (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (π : UnitaryRep (d.LeviQuot FW FV)) (hπ : π.IsIrreducible) :
    Dense (smoothVectors π : Set π.H) ∧ (smoothRep π).IsAdmissible := by
  refine ⟨π.dense_smoothVectors fun N hN => ?_, cartier_admissible_leviQuot d FW FV π hπ⟩
  obtain ⟨K, hKo, -, hKN⟩ := d.exists_compactOpenSubgroup_subset_leviQuot FW FV N hN
  exact ⟨K, hKo, hKN⟩

/-- **With `isAdmissible_parInd`**: a tempered induction datum induces an admissible
representation. -/
theorem isAdmissible_parInd_of_isTempIndData (d : GGPData F) {η : CentralCharOn d}
    {D : d.ParIndData} (hD : d.IsTempIndData η D) : IsAdmissible (d.parInd D) :=
  d.isAdmissible_parInd D hD.isAdmissible_σ

/-! ### Empty flags: agreement with `cartier_smoothVectors_dense_admissible` -/

variable (d : GGPData F)

/-- For empty flags `P = G`. -/
theorem whittB_emptyFlag : d.whittB (emptyFlag d.QW) (emptyFlag d.QV) = ⊤ :=
  eq_top_iff.2 fun _ _ => ⟨fun _ => Submodule.map_bot _, fun _ => Submodule.map_bot _⟩

/-- The unipotent radical of the empty flag is trivial: `P(g) = 1` on `Z_lenᗮ = V` makes `g` a
scalar (`ker_specP`), and a unipotent scalar is `1`. -/
theorem flagUnip_emptyFlag {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {Q : QuadraticForm F V} (hQ : IsNondeg Q) : flagUnip (emptyFlag Q) = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨-, -, h2, h3⟩
  have hP : specP Q g = 1 := by
    refine LinearEquiv.ext fun v => ?_
    have hv : v ∈ (bform Q).orthogonal (emptyFlag Q).top := fun n hn => by
      rw [show n = 0 from (Submodule.mem_bot F).1 hn]
      exact LinearMap.BilinForm.zero_left _
    have := h2 v hv
    rw [show (emptyFlag Q).top = ⊥ from rfl, Submodule.mem_bot, sub_eq_zero] at this
    simpa using this
  obtain ⟨c, hc⟩ : g ∈ (scalarGSpin Q).range := by rw [← ker_specP hQ]; exact hP
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply Units.ext
  have := eq_one_of_scalar_of_isNilpotent (Q := Q)
    (x := ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ⟨c, by rw [← hc]; rfl⟩ h3
  simpa using this

/-- For empty flags `U = 1`. -/
theorem whittU_emptyFlag : d.whittU (emptyFlag d.QW) (emptyFlag d.QV) = ⊥ := by
  rw [eq_bot_iff]
  rintro u ⟨hW, hV⟩
  have h1 : d.fst u = 1 := by
    have : d.fst u ∈ flagUnip (emptyFlag d.QW) := hW
    rwa [flagUnip_emptyFlag d.nondeg, Subgroup.mem_bot] at this
  have h2 : d.snd u = 1 := by
    have : d.snd u ∈ flagUnip (emptyFlag d.QV) := hV
    rwa [flagUnip_emptyFlag d.nondeg_QV, Subgroup.mem_bot] at this
  rw [Subgroup.mem_bot, ← d.pair_fst_snd u, h1, h2]
  exact map_one d.pair

/-- For empty flags `G` itself is a Levi subgroup of `P = G`. -/
theorem isLevi_top_emptyFlag : d.IsLevi (emptyFlag d.QW) (emptyFlag d.QV) ⊤ where
  isClosed := isClosed_univ
  le := (whittB_emptyFlag d).ge
  isComplement' := by
    rw [Subgroup.top_subgroupOf, whittU_emptyFlag, Subgroup.bot_subgroupOf]
    exact Subgroup.isComplement'_top_bot

/-- **`G(F) ≃ₜ* P/U` for empty flags.** -/
def emptyFlagEquiv : ↥d.G ≃ₜ* d.LeviQuot (emptyFlag d.QW) (emptyFlag d.QV) :=
  topContinuousMulEquiv.symm.trans (isLevi_top_emptyFlag d).leviQuotContinuousMulEquiv

/-- **(C) The new axiom at empty flags follows from `cartier_smoothVectors_dense_admissible`**
(this proof does not use `cartier_admissible_leviQuot`). -/
theorem cartier_admissible_emptyFlag_of_old
    (π : UnitaryRep (d.LeviQuot (emptyFlag d.QW) (emptyFlag d.QV))) (hπ : π.IsIrreducible) :
    (smoothRep π).IsAdmissible :=
  (isAdmissible_smoothRep_comapCME_iff (emptyFlagEquiv d) π).1
    (cartier_smoothVectors_dense_admissible d _
      ((UnitaryRep.isIrreducible_comapCME (emptyFlagEquiv d) π).2 hπ)).2

/-- **(C) The admissibility half of `cartier_smoothVectors_dense_admissible` follows from the new
axiom** at empty flags. -/
theorem cartier_old_admissible_of_new (π : UnitaryRep ↥d.G) (hπ : π.IsIrreducible) :
    (smoothRep π).IsAdmissible :=
  (isAdmissible_smoothRep_comapCME_iff (emptyFlagEquiv d).symm π).1
    (cartier_admissible_leviQuot d _ _ _
      ((UnitaryRep.isIrreducible_comapCME (emptyFlagEquiv d).symm π).2 hπ))

/-- **(V) at `toyD`, empty (= full) flags, `π = 1`**: hypotheses and conclusion, without the
axiom. -/
theorem toyD_cartier_levi_check :
    (emptyFlag (toyD (F := F)).QW).IsFull ∧ (emptyFlag (toyD (F := F)).QV).IsFull ∧
      (trivialRep ((toyD (F := F)).LeviQuot (emptyFlag _) (emptyFlag _))).IsIrreducible ∧
      (smoothRep
        (trivialRep ((toyD (F := F)).LeviQuot (emptyFlag _) (emptyFlag _)))).IsAdmissible :=
  ⟨emptyFlag_isFull toyData_wittIndex_QW, emptyFlag_isFull toyData_wittIndex_QV,
    trivialRep_isIrreducible _,
    have : FiniteDimensional ℂ (trivialRep ((toyD (F := F)).LeviQuot (emptyFlag _)
      (emptyFlag _))).H := inferInstanceAs (FiniteDimensional ℂ ℂ)
    isAdmissible_smoothRep_of_finiteDimensional _⟩

/-! ### A commutative Levi quotient: `V` a hyperbolic plane -/

/-- At `hypVData` every Levi quotient is commutative (`A_G = G` is central). -/
theorem hypV_leviQuot_comm (FW : IsotropicFlag (hypVData (F := F)).QW)
    (FV : IsotropicFlag (hypVData (F := F)).QV)
    (x y : (hypVData (F := F)).LeviQuot FW FV) : x * y = y * x := by
  induction x using QuotientGroup.induction_on with | H p => ?_
  induction y using QuotientGroup.induction_on with | H q => ?_
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  apply Subtype.ext
  have hp : (p : ↥(hypVData (F := F)).G) ∈ (hypVData (F := F)).AG := by
    rw [HypVAux.AG_eq_top hypVData_isHypPlane_QV]; trivial
  exact Subgroup.mem_center_iff.mp ((hypVData (F := F)).AG_le_center hp) _ |>.symm

/-- **(V) at `hypVData`, full flags with `F_V` a line, `π = 1`**: `P = G`, the Levi quotient is
commutative, and the trivial character is irreducible with admissible smooth part, without the
axiom. -/
theorem hypV_cartier_levi_check :
    ∃ (FW : IsotropicFlag (hypVData (F := F)).QW) (FV : IsotropicFlag (hypVData (F := F)).QV),
      FW.IsFull ∧ FV.IsFull ∧ FV.len = 1 ∧ (hypVData (F := F)).whittB FW FV = ⊤ ∧
      (∀ x y : (hypVData (F := F)).LeviQuot FW FV, x * y = y * x) ∧
      (trivialRep ((hypVData (F := F)).LeviQuot FW FV)).IsIrreducible ∧
      (smoothRep (trivialRep ((hypVData (F := F)).LeviQuot FW FV))).IsAdmissible := by
  obtain ⟨FW, hW⟩ := IsotropicFlag.exists_isFull (hypVData (F := F)).QW
  obtain ⟨FV, hV⟩ := IsotropicFlag.exists_isFull (hypVData (F := F)).QV
  have : FiniteDimensional ℂ (trivialRep ((hypVData (F := F)).LeviQuot FW FV)).H :=
    inferInstanceAs (FiniteDimensional ℂ ℂ)
  exact ⟨FW, FV, hW, hV, hV.1.trans hypVData_isHypPlane_QV.2.2,
    whittB_eq_top_of_isHypPlane_V _ hypVData_isHypPlane_QV FW FV, hypV_leviQuot_comm FW FV,
    trivialRep_isIrreducible _, isAdmissible_smoothRep_of_finiteDimensional _⟩

end Levi

end GSpinGGP.AxiomRedTeam
