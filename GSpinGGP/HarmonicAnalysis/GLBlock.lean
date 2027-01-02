/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OpenQuotientSection
import GSpinGGP.HarmonicAnalysis.GLParabolic
import GSpinGGP.HarmonicAnalysis.ParabolicQuotient
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Block

/-!
# The maximal parabolic subgroup of `GL_{a+c}` with its two diagonal blocks

* `IsBlockProj B`: `B` is the subgroup of block upper triangular matrices in `GL_{a+c}(F)`, with
  the projection to the two diagonal blocks in `GL_a(F) × GL_c(F)`;
* `exists_isBlockProj_of_isCompact`: such a `B` exists for a compact `K` with `GL_{a+c}(F) = P K`,
  over every local field;
* `exists_isBlockProj`: such a `B` exists, for `F` non-archimedean.
-/

noncomputable section

open TauCeti Matrix Topology

namespace GSpinGGP

section Index

variable {a c : ℕ}

variable (a c) in
/-- The block of an index: `0` for the first `a` indices and `1` for the last `c`. -/
def blockIndex : Fin (a + c) → Fin 2 := Fin.addCases (fun _ => 0) fun _ => 1

@[simp] theorem blockIndex_castAdd (i : Fin a) : blockIndex a c (Fin.castAdd c i) = 0 :=
  Fin.addCases_left i

@[simp] theorem blockIndex_natAdd (i : Fin c) : blockIndex a c (Fin.natAdd a i) = 1 :=
  Fin.addCases_right i

theorem monotone_blockIndex : Monotone (blockIndex a c) := fun i l h => by
  induction i using Fin.addCases with
  | left i => simp
  | right i =>
    induction l using Fin.addCases with
    | left l => exact absurd h (by simp [Fin.le_def]; omega)
    | right l => simp

end Index

section Diagonal

variable {R : Type*} [Ring R] {a c : ℕ}

variable (R a c) in
/-- The block diagonal matrices: `fromBlocksGL` with the indices numbered by `Fin (a + c)`. -/
def blockDiagGL : GL (Fin a) R × GL (Fin c) R →* GL (Fin (a + c)) R :=
  ((finSumFinEquiv (m := a) (n := c)).reindexGL R).toMonoidHom.comp fromBlocksGL

theorem coe_blockDiagGL (x : GL (Fin a) R × GL (Fin c) R) :
    (blockDiagGL R a c x : Matrix (Fin (a + c)) (Fin (a + c)) R) =
      (fromBlocks (x.1 : Matrix (Fin a) (Fin a) R) 0 0 (x.2 : Matrix (Fin c) (Fin c) R)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := rfl

end Diagonal

section Algebra

variable {R : Type*} [CommRing R] {a c : ℕ}

variable (R a c) in
theorem continuous_blockDiagGL [TopologicalSpace R] : Continuous (blockDiagGL R a c) :=
  Equiv.continuous_reindexGL.comp continuous_fromBlocksGL

theorem mem_blockTriangularGroup_blockIndex {g : GL (Fin (a + c)) R} :
    g ∈ blockTriangularGroup R (blockIndex a c) ↔
      ∀ (i : Fin c) (l : Fin a), g (Fin.natAdd a i) (Fin.castAdd c l) = 0 := by
  rw [mem_blockTriangularGroup_iff]
  refine ⟨fun h i l => h (by simp), fun h i l hil => ?_⟩
  induction i using Fin.addCases with
  | left i => simp at hil
  | right i =>
    induction l using Fin.addCases with
    | left l => exact h i l
    | right l => simp at hil

private theorem blockIndex_eq_zero_iff (i : Fin (a + c)) :
    blockIndex a c i = 0 ↔ i ∈ Set.range (Fin.castAddEmb c : Fin a ↪ Fin (a + c)) := by
  induction i using Fin.addCases with
  | left i => simp
  | right i => simp [Fin.ext_iff]; omega

private theorem blockIndex_eq_one_iff (i : Fin (a + c)) :
    blockIndex a c i = 1 ↔ i ∈ Set.range (Fin.natAddEmb a : Fin c ↪ Fin (a + c)) := by
  induction i using Fin.addCases with
  | left i => simp [Fin.ext_iff]; omega
  | right i => simp

variable (R a c) in
/-- The two diagonal blocks. -/
private def blockProj :
    ↥(blockTriangularGroup R (blockIndex a c)) →* GL (Fin a) R × GL (Fin c) R :=
  (BlockTriangularGroup.reindexDiagBlock blockIndex_eq_zero_iff).prod
    (BlockTriangularGroup.reindexDiagBlock blockIndex_eq_one_iff)

private theorem blockProj_fst (p : ↥(blockTriangularGroup R (blockIndex a c))) (i l : Fin a) :
    (blockProj R a c p).1 i l = (p : GL (Fin (a + c)) R) (Fin.castAdd c i) (Fin.castAdd c l) :=
  congrFun₂ (BlockTriangularGroup.coe_reindexDiagBlock blockIndex_eq_zero_iff p) i l

private theorem blockProj_snd (p : ↥(blockTriangularGroup R (blockIndex a c))) (i l : Fin c) :
    (blockProj R a c p).2 i l = (p : GL (Fin (a + c)) R) (Fin.natAdd a i) (Fin.natAdd a l) :=
  congrFun₂ (BlockTriangularGroup.coe_reindexDiagBlock blockIndex_eq_one_iff p) i l

/-- The kernel of the two diagonal blocks is the unipotent radical. -/
private theorem ker_blockProj : (blockProj R a c).ker =
    (unitriangularSubgroup (blockIndex a c) R).subgroupOf
      (blockTriangularGroup R (blockIndex a c)) := by
  rw [← BlockTriangularGroup.ker_diagBlocks]
  ext p
  simp only [blockProj, MonoidHom.mem_ker, MonoidHom.prod_apply, Prod.mk_eq_one,
    BlockTriangularGroup.reindexDiagBlock_apply, map_eq_one_iff _ (MulEquiv.injective _),
    funext_iff, Fin.forall_fin_two, BlockTriangularGroup.diagBlocks_apply, Pi.one_apply]

/-- Block diagonal matrices lie in the Levi subgroup. -/
theorem blockDiagGL_mem_leviSubgroup (x : GL (Fin a) R × GL (Fin c) R) :
    blockDiagGL R a c x ∈ leviSubgroup (blockIndex a c) R := by
  refine (mem_leviSubgroup _).2 fun i l h => ?_
  rw [coe_blockDiagGL]
  induction i using Fin.addCases <;> induction l using Fin.addCases <;> simp at h ⊢

end Algebra

variable {F : Type} [NontriviallyNormedField F] {a c : ℕ}

/-- `B` is the group of block upper triangular matrices, with its projection to the two diagonal
blocks.  Unified: every local field. -/
structure IsBlockProj (B : ParQuot (GL (Fin (a + c)) F) (GL (Fin a) F × GL (Fin c) F)) : Prop where
  mem_P (g : GL (Fin (a + c)) F) : g ∈ B.P ↔
    ∀ (i : Fin c) (l : Fin a), g (Fin.natAdd a i) (Fin.castAdd c l) = 0
  q_fst (p : ↥B.P) (i l : Fin a) : (B.q p).1 i l =
    (p : GL (Fin (a + c)) F) (Fin.castAdd c i) (Fin.castAdd c l)
  q_snd (p : ↥B.P) (i l : Fin c) : (B.q p).2 i l =
    (p : GL (Fin (a + c)) F) (Fin.natAdd a i) (Fin.natAdd a l)

/-- **The block upper triangular matrices form a parabolic subgroup with Levi quotient
`GL_a × GL_c`**, given a compact subgroup `K` with `GL_{a+c}(F) = P K`.  Unified: every local
field. -/
theorem exists_isBlockProj_of_isCompact [LocalField F] {K : Subgroup (GL (Fin (a + c)) F)}
    (hK : IsCompact (K : Set (GL (Fin (a + c)) F)))
    (hdec : ∀ g : GL (Fin (a + c)) F, ∃ p : GL (Fin (a + c)) F,
      (∀ (i : Fin c) (l : Fin a), p (Fin.natAdd a i) (Fin.castAdd c l) = 0) ∧
        ∃ k ∈ K, g = p * k) :
    ∃ B : ParQuot (GL (Fin (a + c)) F) (GL (Fin a) F × GL (Fin c) F), IsBlockProj B := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hcl := isClosed_blockTriangularGroup (F := F) (blockIndex a c)
  have : LocallyCompactSpace ↥(blockTriangularGroup F (blockIndex a c)) := hcl.locallyCompactSpace
  let s := blockDiagGL F a c
  have hsP : ∀ x, s x ∈ blockTriangularGroup F (blockIndex a c) := fun x =>
    mem_blockTriangularGroup_blockIndex.2 fun i l => by
      simp [s, coe_blockDiagGL]
  refine ⟨{ P := blockTriangularGroup F (blockIndex a c)
            K := K
            isClosed_P := hcl
            isCompact_K := hK
            mul_eq := fun g => ?_
            q := blockProj F a c
            isOpenQuotientMap_q := isOpenQuotientMap_of_section _ (s.codRestrict _ hsP)
              ((continuous_blockDiagGL F a c).subtype_mk _) (fun x => ?_) ?_ },
    fun g => mem_blockTriangularGroup_blockIndex, fun p i l => ?_, fun p i l => ?_⟩
  · obtain ⟨p, hp, h⟩ := hdec g
    exact ⟨p, mem_blockTriangularGroup_blockIndex.2 hp, h⟩
  · refine Prod.ext (Units.ext (Matrix.ext fun i l => ?_)) (Units.ext (Matrix.ext fun i l => ?_))
    · exact (blockProj_fst _ i l).trans (by simp [s, coe_blockDiagGL])
    · exact (blockProj_snd _ i l).trans (by simp [s, coe_blockDiagGL])
  · rw [ker_blockProj]
    exact (isClosed_unitriangularSubgroup _).preimage continuous_subtypeVal
  · exact blockProj_fst p i l
  · exact blockProj_snd p i l

/-- The kernel of the projection is the unipotent radical.  Unified: every local field. -/
theorem IsBlockProj.q_eq_one_iff
    {B : ParQuot (GL (Fin (a + c)) F) (GL (Fin a) F × GL (Fin c) F)} (hB : IsBlockProj B)
    (p : ↥B.P) : B.q p = 1 ↔
      (p : GL (Fin (a + c)) F) ∈ unitriangularSubgroup (blockIndex a c) F := by
  have hp := mem_blockTriangularGroup_blockIndex.2 ((hB.mem_P _).1 p.2)
  let p' : ↥(blockTriangularGroup F (blockIndex a c)) := ⟨p, hp⟩
  have h : B.q p = blockProj F a c p' := Prod.ext
    (Units.ext (Matrix.ext fun i l => (hB.q_fst p i l).trans (blockProj_fst p' i l).symm))
    (Units.ext (Matrix.ext fun i l => (hB.q_snd p i l).trans (blockProj_snd p' i l).symm))
  rw [h, ← MonoidHom.mem_ker, ker_blockProj, Subgroup.mem_subgroupOf]

/-- The projection is a left inverse of `blockDiagGL`.  Unified: every local field. -/
theorem IsBlockProj.q_blockDiagGL
    {B : ParQuot (GL (Fin (a + c)) F) (GL (Fin a) F × GL (Fin c) F)} (hB : IsBlockProj B)
    (x : GL (Fin a) F × GL (Fin c) F) (h : blockDiagGL F a c x ∈ B.P) : B.q ⟨_, h⟩ = x := by
  refine Prod.ext (Units.ext (Matrix.ext fun i l => ?_)) (Units.ext (Matrix.ext fun i l => ?_))
  · exact (hB.q_fst _ i l).trans (by simp [coe_blockDiagGL])
  · exact (hB.q_snd _ i l).trans (by simp [coe_blockDiagGL])

/-- The Levi subgroup of block diagonal matrices lies in `B`. -/
private theorem IsBlockProj.leviSubgroup_le
    {B : ParQuot (GL (Fin (a + c)) F) (GL (Fin a) F × GL (Fin c) F)} (hB : IsBlockProj B) :
    leviSubgroup (blockIndex a c) F ≤ B.P := fun g hg =>
  (hB.mem_P g).2 (mem_blockTriangularGroup_blockIndex.1 (leviSubgroup_le_blockTriangularGroup hg))

/-- On the Levi subgroup the projection is an isomorphism, with inverse `blockDiagGL`.  Unified:
every local field. -/
def IsBlockProj.leviEquiv
    {B : ParQuot (GL (Fin (a + c)) F) (GL (Fin a) F × GL (Fin c) F)} (hB : IsBlockProj B) :
    ↥(leviSubgroup (blockIndex a c) F) ≃ₜ* GL (Fin a) F × GL (Fin c) F where
  toFun l := B.q ⟨l, hB.leviSubgroup_le l.2⟩
  invFun x := ⟨blockDiagGL F a c x, blockDiagGL_mem_leviSubgroup x⟩
  left_inv l := by
    refine Subtype.ext (Units.ext (Matrix.ext fun i m => ?_))
    change (blockDiagGL F a c _ : Matrix _ _ F) i m = _
    rw [coe_blockDiagGL]
    have h := (mem_leviSubgroup _).1 l.2 i m
    induction i using Fin.addCases <;> induction m using Fin.addCases <;>
      simp [hB.q_fst, hB.q_snd] at h ⊢
    · exact h.symm
    · exact h.symm
  right_inv x := hB.q_blockDiagGL x _
  map_mul' l m := B.q.map_mul ⟨l, hB.leviSubgroup_le l.2⟩ ⟨m, hB.leviSubgroup_le m.2⟩
  continuous_toFun :=
    B.isOpenQuotientMap_q.continuous.comp (continuous_subtypeVal.subtype_mk _)
  continuous_invFun := (continuous_blockDiagGL F a c).subtype_mk _

/-- **The block upper triangular matrices form a parabolic subgroup with Levi quotient
`GL_a × GL_c`**, with `K = GL_{a+c}(𝒪)`.  Non-archimedean; over `ℝ` and `ℂ` the statement is the
same, with `K = O(a + c)` or `U(a + c)`, from the archimedean Iwasawa decomposition (not proved
here). -/
theorem exists_isBlockProj [LocalField F] [IsUltrametricDist F] (a c : ℕ) :
    ∃ B : ParQuot (GL (Fin (a + c)) F) (GL (Fin a) F × GL (Fin c) F), IsBlockProj B :=
  let I := glIwasawaDecomp (F := F) (monotone_blockIndex (a := a) (c := c))
  exists_isBlockProj_of_isCompact I.isCompact_K fun g =>
    let ⟨p, hp, h⟩ := I.mul_eq g
    ⟨p, mem_blockTriangularGroup_blockIndex.1 hp, h⟩

end GSpinGGP
