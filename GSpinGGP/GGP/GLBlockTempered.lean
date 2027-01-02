/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.UnitriangularHaar
import GSpinGGP.GGP.ParabolicQuotientTempered
import GSpinGGP.HarmonicAnalysis.GLBlock
import GSpinGGP.Literature.GLParabolicInduction

/-!
# The product `μ' × μ` of two tempered representations of `GL_a` and `GL_c`

`isTempered_blockInd`: the representation of `GL_{a+c}(F)` induced from `μ' ⊠ μ` is irreducible and
tempered if `μ'` and `μ` are, for a `p`-adic field `F`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] {a c : ℕ}

/-- **`μ' × μ` is irreducible and tempered** if `μ'` and `μ` are.  Irreducibility is
`waldspurger2010_isIrreducible_unitaryInd_gl`, and for this reason `F` is `p`-adic; over `ℂ` the
statement is the same and printed, over `ℝ` it is also true (see that axiom).  Weak containment in
the regular representation does not use the axiom. -/
theorem isTempered_blockInd [PAdicField F]
    [MeasurableSpace (GL (Fin (a + c)) F)] [BorelSpace (GL (Fin (a + c)) F)]
    [SecondCountableTopology (GL (Fin (a + c)) F)]
    [(haar : Measure (GL (Fin (a + c)) F)).IsMulRightInvariant]
    [MeasurableSpace (GL (Fin a) F)] [BorelSpace (GL (Fin a) F)]
    [MeasurableSpace (GL (Fin c) F)] [BorelSpace (GL (Fin c) F)]
    {B : ParQuot (GL (Fin (a + c)) F) (GL (Fin a) F × GL (Fin c) F)} (hB : IsBlockProj B)
    {μ' : UnitaryRep (GL (Fin a) F)} (hμ' : IsTempered μ') {μ : UnitaryRep (GL (Fin c) F)}
    (hμ : IsTempered μ) : IsTempered (B.ind (μ'.outerTensor μ)) := by
  have := secondCountableTopology_GL F (Fin a)
  have := secondCountableTopology_GL F (Fin c)
  have hJ : B.P = blockTriangularGroup F (blockIndex a c) :=
    Subgroup.ext fun g => (hB.mem_P g).trans mem_blockTriangularGroup_blockIndex.symm
  have ho := isOuterTensor_outerTensor μ' μ
  have hτ : IsTempered (μ'.outerTensor μ) :=
    ⟨ho.isIrreducible hμ'.1 hμ.1, ho.weaklyContainedIn hμ'.2 hμ.2⟩
  refine ⟨waldspurger2010_isIrreducible_unitaryInd_gl monotone_blockIndex B.toIwasawaDecomp hJ _
    (fun p hp => ?_) ?_, B.weaklyContainedIn_ind hB.q_eq_one_iff
      (isClosed_unitriangularSubgroup _) ?_ hτ.2⟩
  · change (μ'.outerTensor μ).ρ (B.q p) = 1
    rw [(hB.q_eq_one_iff p).2 hp, map_one]
  · exact (isTempered_comapCME_iff
      (hB.leviEquiv (leviSubgroup_le_blockTriangularGroup.trans hJ.ge)) _).2 hτ
  · intro h
    exact @isCoeffLimit_one_unitriangularSubgroup F _ _ _ _ _ (blockIndex a c) B.P
      ((unitriangularSubgroup_le_blockTriangularGroup _).trans hJ.ge) h Subtype.instMeasurableSpace
      (Subtype.borelSpace _)

end GSpinGGP
