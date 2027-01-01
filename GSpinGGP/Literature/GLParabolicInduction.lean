/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ModularCharacter
import GSpinGGP.Foundations.TrivialRepresentation
import GSpinGGP.Foundations.UnitriangularHaar
import GSpinGGP.HarmonicAnalysis.GLParabolic
import GSpinGGP.HarmonicAnalysis.UnitaryIndRegular

/-!
# Cited result: tempered parabolic induction on `GL_k(F)` is irreducible (Waldspurger)

* `waldspurger2010_isIrreducible_unitaryInd_gl` (an axiom): on `GL_k(F)`, `F` `p`-adic, the
  representation parabolically induced from an irreducible tempered representation is irreducible.
* `exists_isTempered_gl`: hence `GL_k(F)` has an irreducible tempered representation.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix

namespace GSpinGGP

/-- **Parabolic induction of an irreducible tempered representation of `GL_k` is irreducible.**

J.-L. Waldspurger, *Une formule intégrale reliée à la conjecture locale de Gross–Prasad, 2e partie*,
arXiv:0904.0314, §5.3, proof of (ii), p. 75: "La représentation `μ_λ` est une représentation
tempérée et irréductible de `GL_k(F)`. On sait en effet que, dans les groupes linéaires, l'induite
d'une représentation tempérée irréductible est irréductible."  The same statement:
R. Beuzart-Plessis, Astérisque 418 (2020), p. 172, for a parabolic subgroup `Q_X = L_X U_X` of
`GL_E(X)`, `L_X = GL_E(X_1) × ⋯ × GL_E(X_c)`, and tempered `σ_{i,X}`: "Note that if all the
`σ_{i,X}`, `1 ≤ i ≤ c`, are irreducible so is `σ_{1,X} × ⋯ × σ_{c,X}`."

How the statement here is read off:
1. *The field.* `F` is `p`-adic in the first source.
2. *The parabolic subgroup.* `blockTriangularGroup F b`, `b` monotone, is the standard parabolic
  subgroup whose blocks are the fibres of `b` (empty fibres are allowed and change nothing).  Its
  unipotent radical is `unitriangularSubgroup b F`, and `leviSubgroup b F` is its standard Levi
  subgroup, the product of the `GL` of the blocks.
3. *The representation.* `σ` is a unitary representation of `P` trivial on the unipotent radical
  (`hU`), and irreducible and tempered on the Levi subgroup (`hσ`).  `IsTempered` is
  irreducibility and weak containment in the regular representation.  The smooth vectors then form
  an irreducible admissible representation (P. Cartier, PSPUM 33.1 (1979), Cor. 2.3 and Thm. 2.8),
  and its coefficients satisfy the bound by `Ξ` with which the sources define "tempered"
  (M. Cowling, U. Haagerup & R. Howe, *Almost `L²` matrix coefficients*, J. reine angew. Math. 387
  (1988), Thm. 2; `IwasawaDecomp.exists_norm_coeff_le`).  Only this direction is needed.
4. *Induction.* `unitaryInd J σ` is the normalized induction on the Hilbert space completion.  Its
  smooth vectors are the smooth normalized induction of the source, which is admissible.  A closed
  invariant subspace of an admissible unitary representation is the closure of its smooth vectors,
  so the irreducibility of the smooth representation gives that of the unitary one.  The space is
  not zero, since `σ` is not.
5. *The compact subgroup.* `J.K` is any compact subgroup with `GL_k(F) = P J.K`; the invariant inner
  product depends on it only by a constant.

Over `ℝ` and `ℂ` the statement is also true; it is not stated here. -/
axiom waldspurger2010_isIrreducible_unitaryInd_gl {F : Type} [NontriviallyNormedField F]
    [PAdicField F] {k s : ℕ} {b : Fin k → Fin s} (hb : Monotone b)
    (J : IwasawaDecomp (GL (Fin k) F)) (hJ : J.P = blockTriangularGroup F b)
    [MeasurableSpace (GL (Fin k) F)] [BorelSpace (GL (Fin k) F)]
    [SecondCountableTopology (GL (Fin k) F)] [(haar : Measure (GL (Fin k) F)).IsMulRightInvariant]
    (σ : UnitaryRep ↥J.P)
    (hU : ∀ p : ↥J.P, (p : GL (Fin k) F) ∈ unitriangularSubgroup b F → σ.ρ p = 1)
    (hσ : IsTempered (σ.comap
      (Subgroup.inclusion (leviSubgroup_le_blockTriangularGroup.trans hJ.ge))
      (continuous_inclusion (leviSubgroup_le_blockTriangularGroup.trans hJ.ge)))) :
    (unitaryInd J σ).IsIrreducible

section GeneralLinear

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

omit [PAdicField F] in
/-- The diagonal torus is commutative. -/
private theorem mul_comm_leviSubgroup_id {k : ℕ} (x y : ↥(leviSubgroup (id : Fin k → Fin k) F)) :
    x * y = y * x := by
  have hd : ∀ x : ↥(leviSubgroup (id : Fin k → Fin k) F),
      ((x : GL (Fin k) F) : Matrix (Fin k) (Fin k) F) = diagonal fun i => (x : GL (Fin k) F) i i :=
    fun x => Matrix.ext fun i l => by
      by_cases h : i = l
      · rw [h, diagonal_apply_eq]
      · rw [diagonal_apply_ne _ h]; exact x.property i l h
  refine Subtype.ext (Units.ext ?_)
  change ((x : GL (Fin k) F) : Matrix (Fin k) (Fin k) F) * (y : GL (Fin k) F).val =
    (y : GL (Fin k) F).val * (x : GL (Fin k) F).val
  rw [hd x, hd y]
  exact (commute_diagonal _ _).eq

/-- A representation of the diagonal torus of `GL_k(F)` which acts trivially is weakly contained in
the regular representation. -/
theorem weaklyContainedIn_leftRegular_diagonal {k : ℕ}
    {π : UnitaryRep ↥(leviSubgroup (id : Fin k → Fin k) F)} (hπ : ∀ g v, π.ρ g v = v) :
    WeaklyContainedIn π (leftRegular ↥(leviSubgroup (id : Fin k → Fin k) F)) :=
  weaklyContainedIn_leftRegular_of_comm mul_comm_leviSubgroup_id
    ((integralGL F k).subgroupOf (leviSubgroup id F))
    ((isClosed_leviSubgroup id).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_integralGL F k))
    ((isOpen_integralGL F k).preimage continuous_subtypeVal) π hπ

/-- The trivial representation of the diagonal torus of `GL_k(F)` is tempered. -/
theorem isTempered_trivialRep_diagonal (k : ℕ) :
    IsTempered (trivialRep ↥(leviSubgroup (id : Fin k → Fin k) F)) :=
  ⟨trivialRep_isIrreducible _, weaklyContainedIn_leftRegular_diagonal (trivialRep_ρ_apply _)⟩

/-- The trivial representation of the upper triangular subgroup of `GL_k(F)` is weakly contained in
its regular representation. -/
private theorem weaklyContainedIn_trivialRep_upperTriangular {k : ℕ}
    {P : Subgroup (GL (Fin k) F)} (hP : P = blockTriangularGroup F (id : Fin k → Fin k))
    [LocallyCompactSpace ↥P] {_ : MeasurableSpace ↥P} {_ : BorelSpace ↥P} :
    WeaklyContainedIn (trivialRep ↥P) (leftRegular ↥P) := by
  have hPc : IsClosed (P : Set (GL (Fin k) F)) := hP ▸ isClosed_blockTriangularGroup _
  have hNP : unitriangularSubgroup (id : Fin k → Fin k) F ≤ P :=
    hP ▸ unitriangularSubgroup_le_blockTriangularGroup _
  have := secondCountableTopology_GL F (Fin k)
  let N := (unitriangularSubgroup (id : Fin k → Fin k) F).subgroupOf P
  have hN : N.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hNP).2
    (hP.le.trans (blockTriangularGroup_le_normalizer_unitriangularSubgroup F _))
  have hNc : IsClosed (N : Set ↥P) :=
    (isClosed_unitriangularSubgroup _).preimage continuous_subtypeVal
  have : LocallyCompactSpace ↥N := hNc.locallyCompactSpace
  have : T2Space (↥P ⧸ N) := inferInstance
  borelize (↥P ⧸ N)
  -- `P / N` is commutative: the diagonal of a product of upper triangular matrices
  have hcomm : ∀ x y : ↥P ⧸ N, x * y = y * x := by
    intro x y
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective y
    let p' : ↥(upperTriangularGroup (Fin k) F) := ⟨p, hP.le p.property⟩
    let q' : ↥(upperTriangularGroup (Fin k) F) := ⟨q, hP.le q.property⟩
    have h : UpperTriangularGroup.diag ((p' * q')⁻¹ * (q' * p')) = 1 := by
      rw [map_mul, map_inv, map_mul, map_mul, mul_comm, mul_comm (UpperTriangularGroup.diag p'),
        mul_inv_cancel]
    have h1 := UpperUnitriangularGroup.mem_iff.1 (UpperTriangularGroup.diag_eq_one_iff.1 h)
    refine QuotientGroup.eq.2 ((mem_unitriangularSubgroup _).2 ⟨h1.isUpperTriangular, ?_⟩)
    intro i l hil
    obtain rfl : i = l := hil
    rw [one_apply_eq]
    exact h1.2 i
  have h1 : WeaklyContainedIn (trivialRep (↥P ⧸ N)) (leftRegular (↥P ⧸ N)) := by
    refine weaklyContainedIn_leftRegular_of_comm hcomm
      (((integralGL F k).subgroupOf P).map (QuotientGroup.mk' N)) ?_ ?_ _ (trivialRep_ρ_apply _)
    · rw [Subgroup.coe_map]
      exact (hPc.isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompact_integralGL F k)).image continuous_quotient_mk'
    · rw [Subgroup.coe_map]
      exact QuotientGroup.isOpenMap_coe _ ((isOpen_integralGL F k).preimage continuous_subtypeVal)
  exact h1.comap_mk (isCoeffLimit_one_unitriangularSubgroup _ hNP)

/-- `GL_k(F)` has an irreducible tempered representation: the one induced from the trivial
character of the upper triangular subgroup. -/
theorem exists_isTempered_gl (k : ℕ) [MeasurableSpace (GL (Fin k) F)] [BorelSpace (GL (Fin k) F)] :
    ∃ μ : UnitaryRep (GL (Fin k) F), IsTempered μ := by
  have := secondCountableTopology_GL F (Fin k)
  have : (haar : Measure (GL (Fin k) F)).IsMulRightInvariant := isMulRightInvariant_haar_GL
  obtain ⟨J, hJ⟩ : ∃ J : IwasawaDecomp (GL (Fin k) F), J.P = blockTriangularGroup F id :=
    ⟨glIwasawaDecomp monotone_id, rfl⟩
  refine ⟨unitaryInd J (trivialRep ↥J.P), ?_,
    weaklyContainedIn_unitaryInd J (weaklyContainedIn_trivialRep_upperTriangular hJ)⟩
  exact waldspurger2010_isIrreducible_unitaryInd_gl monotone_id J hJ (trivialRep ↥J.P)
    (fun p _ => ContinuousLinearMap.ext (trivialRep_ρ_apply _ p)) (isTempered_trivialRep_diagonal k)

end GeneralLinear

end GSpinGGP
