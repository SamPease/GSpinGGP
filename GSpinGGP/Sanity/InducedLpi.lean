/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GLBlockTempered
import GSpinGGP.TraceFormula.PairInduction
import GSpinGGP.Sanity.ExplicitIntertwining
import GSpinGGP.Sanity.LieAudit
import GSpinGGP.Sanity.AxiomRedTeam.GLWhittaker

/-!
# Checks of temperedness and `𝓛 ≠ 0` for a pair of spaces, and of the induction statements

* `not_presents_self`, `forall_presents_and_not_pairTempered`: no datum presents `{X, X}`, so
  `PairTempered` and `PairLpiNeZero` are false there, while the same conditions with "for every
  datum presenting the pair" hold trivially.  For a pair that some datum presents, the two readings
  of `PairTempered` agree by `PairTempered.exists_isTemperedChi`, and for a `PairTempered`
  representation the two readings of `PairLpiNeZero` agree by `pairLpiNeZero_iff`.
* `exists_isBlockProj_one_one`: for `a = c = 1`, `B` is a proper subgroup of `GL_2(F)`, its
  projection sends `diag(t, u)` to `(t, u)`, and `χ × χ'` is irreducible tempered for all unitary
  characters `χ`, `χ'` of `F^×`.
* `pairLpiNeZero_ind_regModAG`: both sides of `pairLpiNeZero_ind_iff_of_finrank_eq` are true for
  every datum `d`, with `X = V(d)`, `Y' = W(d)`, `ρ = L²(G(F)/A_G(F))` and every irreducible
  tempered `μ`; `exists_hypWData_pairLpiNeZero_ind` is the case `dim Y' = 2`, `dim X = 3`,
  `dim Y = 4` with an arbitrary unitary character of `GL_1(F)`.

An example in which both sides are false is in `Sanity/InducedLpiGeneral.lean`, for the theorem on a
general parabolic subgroup.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix Module GSpinGGP.AxiomRedTeam

namespace GSpinGGP.Sanity

open GGPData

variable {F : Type} [NontriviallyNormedField F]

attribute [local instance] GSpin.locallyCompactSpace GSpin.isTopologicalGroup
  GSpin.secondCountableTopology GSpin.t2Space

/-! ## 1. A pair that no datum presents -/

section Self

variable {X : Type} [AddCommGroup X] [Module F X] {Q : QuadraticForm F X}

/-- **No datum presents `{X, X}`**: the dimensions of `W` and `V` differ by an odd number. -/
theorem not_presents_self [LocalField F] {c : GGPData F}
    {e : ↥c.G ≃ₜ* ↥(GSpin Q) × ↥(GSpin Q)} : ¬ Presents c Q Q e := by
  have hc := c.finrank_V
  rintro (⟨a, b, -⟩ | ⟨a, b, -⟩) <;>
  · have h1 := a.toLinearEquiv.finrank_eq
    have h2 := b.toLinearEquiv.finrank_eq
    omega

/-- **"For some datum" and "for every datum" differ on `{X, X}`**: `PairTempered` is false for every
representation, and the condition on every datum holds. -/
theorem forall_presents_and_not_pairTempered [LocalField F]
    (ρ : UnitaryRep (↥(GSpin Q) × ↥(GSpin Q))) :
    (∀ (c : GGPData F) (e : ↥c.G ≃ₜ* ↥(GSpin Q) × ↥(GSpin Q)), Presents c Q Q e →
      ∃ χ, c.IsTemperedChi χ (ρ.comapCME e)) ∧ ¬ PairTempered Q Q ρ :=
  ⟨fun _ _ h => (not_presents_self h).elim, fun ⟨_, _, _, h, _⟩ => not_presents_self h⟩

/-- The same for `𝓛 ≠ 0`. -/
theorem forall_presents_and_not_pairLpiNeZero [PAdicField F] (ψ : NontrivialAddChar F)
    (ρ : UnitaryRep (↥(GSpin Q) × ↥(GSpin Q))) :
    (∀ (c : GGPData F) (e : ↥c.G ≃ₜ* ↥(GSpin Q) × ↥(GSpin Q)) (χ : CentralCharOn c)
      (IW : c.IwasawaDatum), Presents c Q Q e → c.IsTemperedChi χ (ρ.comapCME e) →
        c.LpiNeZero χ ψ IW (ρ.comapCME e)) ∧
      ¬ PairLpiNeZero ψ Q Q ρ :=
  ⟨fun _ _ _ _ h _ => (not_presents_self h).elim,
    fun ⟨_, _, _, _, h, _⟩ => not_presents_self h⟩

end Self

/-! ## 2. The blocks `a = c = 1` -/

/-- **`IsBlockProj` and `isTempered_blockInd` for `a = c = 1`**: `B` is not all of `GL_2(F)`, its
projection separates the two blocks, and `χ × χ'` is irreducible tempered for all `χ`, `χ'`. -/
theorem exists_isBlockProj_one_one [PAdicField F] [MeasurableSpace (GL (Fin (1 + 1)) F)]
    [BorelSpace (GL (Fin (1 + 1)) F)] [SecondCountableTopology (GL (Fin (1 + 1)) F)]
    [(haar : Measure (GL (Fin (1 + 1)) F)).IsMulRightInvariant] :
    ∃ B : ParQuot (GL (Fin (1 + 1)) F) (GL (Fin 1) F × GL (Fin 1) F), IsBlockProj B ∧ B.P ≠ ⊤ ∧
      (∀ x, ∃ h : blockDiagGL F 1 1 x ∈ B.P, B.q ⟨_, h⟩ = x) ∧
      ∀ χ χ' : GL (Fin 1) F →ₜ* Circle,
        IsTempered (B.ind ((charRep χ).outerTensor (charRep χ'))) := by
  obtain ⟨B, hB⟩ := exists_isBlockProj (F := F) 1 1
  let _ : MeasurableSpace (GL (Fin 1) F) := borel _
  have : BorelSpace (GL (Fin 1) F) := ⟨rfl⟩
  refine ⟨B, hB, fun h => ?_, fun x => ?_, fun χ χ' =>
    isTempered_blockInd hB (isTempered_charRep_gl1 χ) (isTempered_charRep_gl1 χ')⟩
  · -- the lower triangular unipotent matrix is not in `B`
    let g : GL (Fin (1 + 1)) F := GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp)
    have hg := (hB.mem_P g).1 (h ▸ Subgroup.mem_top g) 0 0
    exact one_ne_zero (α := F) hg
  · have h : blockDiagGL F 1 1 x ∈ B.P := (hB.mem_P _).2 <|
      mem_blockTriangularGroup_blockIndex.1
        (leviSubgroup_le_blockTriangularGroup (blockDiagGL_mem_leviSubgroup x))
    exact ⟨h, hB.q_blockDiagGL x h⟩

/-! ## 3. Codimension one -/

section CodimOne

variable [PAdicField F] (d : GGPData F)

/-- `A_G(F)` is amenable: it is commutative. -/
theorem isCoeffLimit_one_AG : IsCoeffLimit (leftRegular ↥d.AG) fun _ => 1 := by
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have : LocallyCompactSpace ↥d.AG := d.isClosed_AG.locallyCompactSpace
  obtain ⟨C, hCo, hCc, -⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.AG) _ Filter.univ_mem
  have h1 : WeaklyContainedIn (trivialRep ↥d.AG) (leftRegular ↥d.AG) :=
    weaklyContainedIn_leftRegular_of_comm
      (fun a b : ↥d.AG => Subtype.ext (Subgroup.mem_center_iff.1 (d.AG_le_center b.2) a))
      C hCc hCo (trivialRep ↥d.AG) (trivialRep_ρ_apply _)
  have h3 := weaklyContainedIn_iff_isCoeffLimit.1 h1 (1 : ℂ)
  have h4 : (fun g => inner ℂ ((trivialRep ↥d.AG).ρ g (1 : ℂ)) (1 : ℂ)) = fun _ => (1 : ℂ) :=
    funext fun g => (congrArg (inner ℂ · (1 : ℂ)) (trivialRep_ρ_apply _ g (1 : ℂ))).trans
      (by simp)
  exact h4 ▸ h3

/-- `L²(G(F)/A_G(F))` is tempered with trivial central character: `A_G(F)` is amenable. -/
theorem isTemperedChi_regModAG : d.IsTemperedChi (CentralCharOn.one d) (regModAG d) := by
  have : LocallyCompactSpace ↥d.AG := d.isClosed_AG.locallyCompactSpace
  have h3 : WeaklyContainedIn (leftRegular d.GmodAG) (leftRegular d.GmodAG) :=
    fun v _ _ ε hε => ⟨1, fun _ => v, fun g _ => by simpa using hε⟩
  refine ⟨h3.comap_mk (isCoeffLimit_one_AG d), fun a => ?_⟩
  have h3 : ((a : ↥d.G) : d.GmodAG) = 1 := (QuotientGroup.eq_one_iff _).2 a.2
  change (leftRegular d.GmodAG).ρ ((a : ↥d.G) : d.GmodAG) = (1 : ℂ) • 1
  rw [h3, map_one, one_smul]

variable {d} {i : ↥d.G ≃ₜ* ↥(GSpin d.QV) × ↥(GSpin d.QW)}

/-- `L²(G(F)/A_G(F))` on the pair `{V, W}` of `d`: tempered with `𝓛 ≠ 0`. -/
theorem pairTempered_and_pairLpiNeZero_regModAG (hi : Presents d d.QV d.QW i)
    (ψ : NontrivialAddChar F) : PairTempered d.QV d.QW ((regModAG d).comapCME i.symm) ∧
      PairLpiNeZero ψ d.QV d.QW ((regModAG d).comapCME i.symm) := by
  have hE : (((regModAG d).comapCME i.symm).comapCME i).IsEquivalent (regModAG d) :=
    ⟨.refl ℂ _, fun g v => congrArg (fun x => (regModAG d).ρ x v) (i.symm_apply_apply g)⟩
  have hT : d.IsTemperedChi (CentralCharOn.one d) (((regModAG d).comapCME i.symm).comapCME i) := by
    obtain ⟨U, hU⟩ := hE
    exact (isTemperedChi_regModAG d).of_isometry U.toLinearIsometry hU
  obtain ⟨IW⟩ := d.exists_iwasawaDatum
  refine ⟨⟨d, i, _, hi, hT⟩, (pairLpiNeZero_iff hi hT IW).2 ?_⟩
  obtain ⟨e, he, -, hne⟩ := exists_Lpi_regModAG_ne_zero d ψ IW
  exact (exists_Lpi_ne_zero_iff_of_isEquivalent _ ψ IW hE).2 ⟨e, he, e, he, hne⟩

/-- `GSpin(V(d)) × GSpin(Y)` is unimodular. -/
private theorem isMulRightInvariant_aux (d : GGPData F) :
    (haar : Measure (↥(GSpin d.QV) × ↥(GSpin d.auxData.QV))).IsMulRightInvariant :=
  isMulRightInvariant_of_modularCharacter_eq_one_of_regular _ fun p => by
    rw [modularCharacter_prod, GSpin.modularCharacter_eq_one d.nondeg_QV,
      GSpin.modularCharacter_eq_one d.auxData.nondeg_QV, one_mul]

attribute [local instance] isMulRightInvariant_aux

/-- **`pairLpiNeZero_ind_iff_of_finrank_eq` with both sides true**, for every datum `d`: `X = V(d)`,
`Y' = W(d)`, `Y = X ⊥ ⟨-ν⟩`, `ρ = L²(G(F)/A_G(F))` and `μ` any irreducible tempered representation
of `GL_{r+1}(F)`. -/
theorem pairLpiNeZero_ind_regModAG (hi : Presents d d.QV d.QW i)
    {R : ParQuot (↥(GSpin d.QV) × ↥(GSpin d.auxData.QV))
      (GL (Fin (d.r + 1)) F × (↥(GSpin d.QV) × ↥(GSpin d.QW)))}
    (hR : IsFrameProj d.nondeg d.isHypFrame_aux R) [MeasurableSpace (GL (Fin (d.r + 1)) F)]
    [BorelSpace (GL (Fin (d.r + 1)) F)] {μ : UnitaryRep (GL (Fin (d.r + 1)) F)}
    (hμ : IsTempered μ) (ψ : NontrivialAddChar F) :
    PairLpiNeZero ψ d.QV d.auxData.QV
      (R.ind (μ.outerTensor ((regModAG d).comapCME i.symm))) := by
  have hd : finrank F d.auxData.V = finrank F d.V + 1 := by
    rw [d.auxData.finrank_V, ← d.auxIso.toLinearEquiv.finrank_eq]; rfl
  obtain ⟨h1, h2⟩ := pairTempered_and_pairLpiNeZero_regModAG hi ψ
  exact (pairLpiNeZero_ind_iff_of_finrank_eq hR hd hμ h1 ψ).2 h2

/-- **The case `dim Y' = 2`, `dim X = 3`, `dim Y = 4`**, for `W` a hyperbolic plane and every
unitary character `χ` of `GL_1(F)`. -/
theorem exists_hypWData_pairLpiNeZero_ind (χ : GL (Fin (0 + 1)) F →ₜ* Circle)
    (ψ : NontrivialAddChar F) :
    let d := hypWData (F := F)
    finrank F (Fin d.m → F) = 2 ∧ finrank F d.V = 3 ∧ finrank F d.auxData.V = 4 ∧
      ∃ (i : ↥d.G ≃ₜ* ↥(GSpin d.QV) × ↥(GSpin d.QW))
        (R : ParQuot (↥(GSpin d.QV) × ↥(GSpin d.auxData.QV))
          (GL (Fin (d.r + 1)) F × (↥(GSpin d.QV) × ↥(GSpin d.QW)))),
        Presents d d.QV d.QW i ∧ IsFrameProj d.nondeg d.isHypFrame_aux R ∧
          PairLpiNeZero ψ d.QV d.auxData.QV
            (R.ind ((charRep χ).outerTensor ((regModAG d).comapCME i.symm))) := by
  intro d
  have h1 : finrank F (Fin d.m → F) = 2 := finrank_fin_fun F
  have h2 : finrank F d.V = 3 := by rw [d.finrank_V, h1]; rfl
  have h3 : finrank F d.auxData.V = 4 := by
    rw [d.auxData.finrank_V, ← d.auxIso.toLinearEquiv.finrank_eq, h2]; rfl
  obtain ⟨e, he⟩ := exists_continuousMulEquiv_of_isometryEquiv d (.refl d.QW) (.refl d.QV)
  have hi := Presents.swap (.inl ⟨_, _, he⟩)
  obtain ⟨R, hR⟩ := exists_isFrameProj d.QV d.nondeg d.isHypFrame_aux
  let m : MeasurableSpace (GL (Fin (0 + 1)) F) := borel _
  have b : BorelSpace (GL (Fin (0 + 1)) F) := ⟨rfl⟩
  have hμ : IsTempered (charRep χ) := isTempered_charRep_gl1 χ
  exact ⟨h1, h2, h3, _, R, hi, hR, @pairLpiNeZero_ind_regModAG F _ _ d _ hi R hR m b _ hμ ψ⟩

end CodimOne

end GSpinGGP.Sanity
