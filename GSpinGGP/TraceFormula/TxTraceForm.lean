/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.TxHarmonic
import GSpinGGP.GGP.LeviNondeg
import GSpinGGP.GGP.SplitCartanOdd

/-!
# The trace form is nondegenerate on `𝔱_x` and on `𝔰_x`

For `x ∈ GSpin(W)(F)` semisimple, the invariant form on the Lie algebra `𝔱_x = lieTx x` of
`T_x` (and on its traceless part `𝔰_x = lieTxTraceless x`) is the trace form
`(X, Y) ↦ tr(L_{XY})` of `C(W)` (`cliffTraceBilin`).  This file proves it nondegenerate there,
as the theory of quasi-characters on `𝔱_x` requires (Beuzart-Plessis, Astérisque 418, §4.1:
a nondegenerate invariant symmetric form on the Lie algebra).

`𝔱_x = {X ∈ gspin(W) | X x = x X, X w = w X for w ∈ W'_x}`.  Starting from `gspin(W)`
(`restrictForm_cliffTraceBilin_gspin_nondegenerate`), each condition is a centralizer of a
semisimple unit normalizing the previous Lie algebra, and a form invariant under that unit stays
nondegenerate on its centralizer (`restrictForm_lieCentralizer_nondegenerate_of_units`):
* the centralizer of `x` (semisimple by hypothesis);
* then, for an orthogonal basis `w₁, …, w_k` of `W'_x` (nondegenerate since `x` is semisimple,
  `isNondeg_fixedSub_of_isSS`), the centralizers of `w₁, …, w_k` in turn: `w_i² = q(w_i) ≠ 0`
  makes `w_i` a semisimple unit (`isSS_ι`), `w_i` commutes with `x` (`P(x) w_i = w_i`) and
  anticommutes with `w_j` (`j ≠ i`), so conjugation by `w_i` preserves each intermediate Lie
  algebra.

## Main statements

* `restrictForm_cliffTraceBilin_commutant_nondegenerate`: the general step (any Lie subalgebra
  stable under conjugation by the anisotropic vectors of a nondegenerate subspace `U`).
* `restrictForm_cliffTraceBilin_lieTx_nondegenerate`: on `𝔱_x`.
* `restrictForm_cliffTraceBilin_lieTxTraceless_nondegenerate`: on `𝔰_x` (`𝔱_x = F·1 ⊕ 𝔰_x`, the
  two summands orthogonal, `cliffTraceBilin_span_one_soSub`).
-/

noncomputable section

open CliffordAlgebra Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

section ConjVector

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]

/-- **Conjugation by an anisotropic vector preserves `gspin(V)`** (it preserves `GSpin(V)`,
`conj_ιUnit_mem_GSpin`): `w X w⁻¹` is even, and `[w X w⁻¹, v] = w [X, w⁻¹ v w] w⁻¹` is a vector
since `w⁻¹ v w` is (`ιUnit_inv_conj_ι`, `ιUnit_conj_ι`). -/
theorem conj_ιUnit_mem_gspin {Q : QuadraticForm K V} {w : V} (hw : Q w ≠ 0)
    {X : CliffordAlgebra Q} (hX : X ∈ gspin Q) :
    ι Q w * X * (((ιUnit Q hw)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ gspin Q := by
  obtain ⟨hX0, hX1⟩ := hX
  refine ⟨?_, fun v => ?_⟩
  · rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at hX0 ⊢
    have := SetLike.mul_mem_graded (SetLike.mul_mem_graded (ι_mem_evenOdd_one Q w) hX0)
      (Submodule.smul_mem _ (Q w)⁻¹ (ι_mem_evenOdd_one Q w))
    rw [show (1 : ZMod 2) + 0 + 1 = 0 from rfl] at this
    rw [coe_ιUnit_inv]
    exact this
  · obtain ⟨t, ht⟩ := hX1 ((Q w)⁻¹ • (QuadraticMap.polar Q w v • w - Q w • v))
    refine ⟨(Q w)⁻¹ • (QuadraticMap.polar Q w t • w - Q w • t), ?_⟩
    rw [← ιUnit_conj_ι hw t, ht, ← ιUnit_inv_conj_ι hw v, Ring.lie_def, Ring.lie_def,
      ← coe_ιUnit Q hw]
    simp only [mul_sub, sub_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]

end ConjVector

section AnisotropicSS

variable {F : Type*} [NontriviallyNormedField F] [Invertible (2 : F)] {V : Type*}
  [AddCommGroup V] [Module F V]

/-- **An anisotropic vector is semisimple in `C(V)`**: `(ι w)² = q(w) ≠ 0`, so `L_{ι w}` is
annihilated by the separable polynomial `X² − q(w)`. -/
theorem isSS_ι {Q : QuadraticForm F V} {w : V} (hw : Q w ≠ 0) : IsSS F (ι Q w) := by
  unfold IsSS
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ 2 - C (Q w))
    (Polynomial.separable_X_pow_sub_C (Q w)
      (by exact_mod_cast Invertible.ne_zero (2 : F)) hw).squarefree ?_
  ext y
  simp [pow_two, ← mul_assoc, ι_sq_scalar, Algebra.smul_def]

end AnisotropicSS

section Commutant

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Nondegeneracy passes to the commutant of a nondegenerate subspace**: if the trace form is
nondegenerate on a Lie subalgebra `𝔥 ⊆ C(V)` stable under conjugation by every anisotropic
`w ∈ U`, and `U ⊆ V` is nondegenerate, it is nondegenerate on
`𝔨 = {X ∈ 𝔥 | X w = w X for w ∈ U}`.  Take an orthogonal basis `w₁, …, w_k` of `U`
(`LinearMap.BilinForm.exists_orthogonal_basis`; `q(w_i) ≠ 0` by nondegeneracy) and pass to the
centralizers of `w₁, …, w_k` in turn (`restrictForm_lieCentralizer_nondegenerate_of_units`):
`w_i` is a semisimple unit (`isSS_ι`), the form is invariant under it (`cliffTraceBilin_conj`),
and it normalizes each intermediate algebra since `w_i w_j = −w_j w_i` for `j ≠ i`. -/
theorem restrictForm_cliffTraceBilin_commutant_nondegenerate {Q : QuadraticForm F V}
    {𝔥 𝔨 : LieSubalgebra F (CliffordAlgebra Q)}
    (hnd : (restrictForm 𝔥 (cliffTraceBilin Q)).Nondegenerate) {U : Submodule F V}
    (hU : IsNondeg (Q.comp U.subtype))
    (h𝔥 : ∀ w ∈ U, ∀ hw : Q w ≠ 0, ∀ X ∈ 𝔥,
      ι Q w * X * (((ιUnit Q hw)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ 𝔥)
    (h𝔨 : ∀ X, X ∈ 𝔨 ↔ X ∈ 𝔥 ∧ ∀ w ∈ U, X * ι Q w = ι Q w * X) :
    (restrictForm 𝔨 (cliffTraceBilin Q)).Nondegenerate := by
  classical
  set Q' : QuadraticForm F U := Q.comp U.subtype
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (QuadraticForm.associated_isSymm F Q')
  have hb0 : ∀ i, Q (b i : V) ≠ 0 := by
    intro i
    have h := hb.not_isOrtho_basis_self_of_separatingLeft hU.1 i
    intro h0
    apply h
    change QuadraticMap.associated Q' (b i) (b i) = 0
    rw [QuadraticMap.associated_eq_self_apply]
    exact h0
  have hort : ∀ i j, i ≠ j → Q.IsOrtho (b i : V) (b j : V) := by
    intro i j hij
    have h := hb hij
    change QuadraticMap.associated Q' (b i) (b j) = 0 at h
    rw [QuadraticMap.associated_isOrtho] at h
    exact h
  -- the intermediate Lie algebras
  let 𝔥S : Finset (Fin (Module.finrank F U)) → LieSubalgebra F (CliffordAlgebra Q) := fun S =>
    𝔥 ⊓ lieSubalgebraOfSubalgebra F _
      (Subalgebra.centralizer F ((fun i => ι Q (b i : V)) '' (S : Set _)))
  have hmem : ∀ S X, X ∈ 𝔥S S ↔ X ∈ 𝔥 ∧ ∀ i ∈ S, X * ι Q (b i : V) = ι Q (b i : V) * X := by
    intro S X
    change X ∈ 𝔥 ∧ X ∈ Subalgebra.centralizer F _ ↔ _
    rw [Subalgebra.mem_centralizer_iff]
    simp only [Set.mem_image, Finset.mem_coe, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact and_congr_right fun _ => forall₂_congr fun i _ => eq_comm
  have hS : ∀ S, (restrictForm (𝔥S S) (cliffTraceBilin Q)).Nondegenerate := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have e : 𝔥S ∅ = 𝔥 := by
        ext X; rw [hmem]; simp
      rw [e]; exact hnd
    | insert i S hi ih =>
      set c := ιUnit Q (hb0 i)
      have e : 𝔥S (insert i S) = lieCentralizer (𝔥S S) (c : CliffordAlgebra Q) := by
        ext X
        rw [hmem, mem_lieCentralizer, hmem, coe_ιUnit, Finset.forall_mem_insert]
        constructor
        · rintro ⟨hX, hi', hS'⟩; exact ⟨⟨hX, hS'⟩, hi'.symm⟩
        · rintro ⟨⟨hX, hS'⟩, hi'⟩; exact ⟨hX, hi'.symm, hS'⟩
      rw [e]
      refine restrictForm_lieCentralizer_nondegenerate_of_units ih c
        (by rw [coe_ιUnit]; exact isSS_ι (hb0 i)) ?_ (fun X Y => cliffTraceBilin_conj Q c X Y)
      intro X hX
      rw [hmem] at hX ⊢
      refine ⟨h𝔥 _ (b i).property (hb0 i) X hX.1, fun j hj => ?_⟩
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      have hanti : ι Q (b i : V) * ι Q (b j : V) = -(ι Q (b j : V) * ι Q (b i : V)) :=
        ι_mul_ι_comm_of_isOrtho (hort i j hji.symm)
      have hinv : (((c⁻¹ : (CliffordAlgebra Q)ˣ)) : CliffordAlgebra Q) * ι Q (b j : V) =
          -(ι Q (b j : V) * ((c⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
        rw [coe_ιUnit_inv, smul_mul_assoc, mul_smul_comm, hanti, smul_neg]
      have hXj := hX.2 j hj
      change ι Q (b i : V) * X * ((c⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ι Q (b j : V) =
        ι Q (b j : V) * (ι Q (b i : V) * X * ((c⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
      rw [mul_assoc, hinv, mul_neg, ← mul_assoc, mul_assoc _ X, hXj, ← mul_assoc, hanti]
      noncomm_ring
  have e : 𝔨 = 𝔥S Finset.univ := by
    ext X
    rw [h𝔨, hmem]
    refine and_congr_right fun _ => ⟨fun h i _ => h _ (b i).property, fun h w hw => ?_⟩
    have hw' : w = ∑ i, b.repr ⟨w, hw⟩ i • (b i : V) := by
      have := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    have hc : Commute X (ι Q w) := by
      rw [hw', map_sum]
      exact Commute.sum_right _ _ _ fun i _ => by
        rw [map_smul]
        exact (show Commute X (ι Q (b i : V)) from h i (Finset.mem_univ i)).smul_right _
    exact hc.eq
  rw [e]
  exact hS Finset.univ

end Commutant

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- **The trace form is nondegenerate on `𝔱_x`** for `x` semisimple: `𝔱_x` is the commutant of
`W'_x` (nondegenerate, `isNondeg_fixedSub_of_isSS`) in the centralizer `gspin(W)_x` of `x`, on
which the form is nondegenerate (`restrictForm_lieCentralizer_nondegenerate_of_units` from
`gspin(W)`); conjugation by `w ∈ W'_x` preserves `gspin(W)` and commutes with `x`
(`restrictForm_cliffTraceBilin_commutant_nondegenerate`). -/
theorem restrictForm_cliffTraceBilin_lieTx_nondegenerate
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (restrictForm (d.lieTx x) (cliffTraceBilin d.QW)).Nondegenerate := by
  set u : (CliffordAlgebra d.QW)ˣ := (x : (CliffordAlgebra d.QW)ˣ)
  have h1 : (restrictForm (lieCentralizer (gspin d.QW) (u : CliffordAlgebra d.QW))
      (cliffTraceBilin d.QW)).Nondegenerate :=
    restrictForm_lieCentralizer_nondegenerate_of_units
      (restrictForm_cliffTraceBilin_gspin_nondegenerate d.nondeg) u hss
      (fun X hX => conj_mem_gspin d.QW x hX) (fun X Y => cliffTraceBilin_conj d.QW u X Y)
  -- `w ∈ W'_x` commutes with `x`
  have hwx : ∀ w ∈ fixedSub x, ι d.QW w * (u : CliffordAlgebra d.QW) =
      (u : CliffordAlgebra d.QW) * ι d.QW w := by
    intro w hw
    have hfix : specP d.QW x w = w := by
      have h0 := LinearMap.mem_ker.mp hw
      simpa [sub_eq_zero] using h0
    have e := congrArg (ι d.QW) hfix
    rw [ι_specP] at e
    calc ι d.QW w * (u : CliffordAlgebra d.QW)
        = (u : CliffordAlgebra d.QW) * ι d.QW w * ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) * (u : CliffordAlgebra d.QW) := by rw [e]
      _ = (u : CliffordAlgebra d.QW) * ι d.QW w := by
          rw [mul_assoc _ _ (u : CliffordAlgebra d.QW), Units.inv_mul, mul_one]
  refine restrictForm_cliffTraceBilin_commutant_nondegenerate h1
    (isNondeg_fixedSub_of_isSS d.nondeg x hss) ?_ ?_
  · intro w hw hw0 X hX
    rw [mem_lieCentralizer] at hX ⊢
    refine ⟨conj_ιUnit_mem_gspin hw0 hX.1, ?_⟩
    have hc : Commute (u : CliffordAlgebra d.QW) (ι d.QW w) := (hwx w hw).symm
    have hci : Commute (u : CliffordAlgebra d.QW)
        (((ιUnit d.QW hw0)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      rw [coe_ιUnit_inv]; exact hc.smul_right _
    exact ((hc.mul_right hX.2).mul_right hci).eq
  · intro X
    rw [mem_lieTx, mem_lieCentralizer]
    refine ⟨fun ⟨h0, h1, h2⟩ => ⟨⟨h0, h1.symm⟩, fun w hw => ?_⟩,
      fun ⟨⟨h0, h1⟩, h2⟩ => ⟨h0, h1.symm, fun w hw => ?_⟩⟩
    · have := ι_adV h0 w
      rw [h2 w hw, map_zero] at this
      exact sub_eq_zero.1 this.symm
    · apply ι_injective d.QW
      rw [ι_adV h0, h2 w hw, sub_self, map_zero]

/-- **The trace form is nondegenerate on `𝔰_x`** for `x` semisimple: `𝔱_x = F·1 + 𝔰_x`
(`lieTx_eq_span_one_sup_lieTxTraceless`) with `F·1 ⊥ so(W)` (`cliffTraceBilin_span_one_soSub`),
so an element of `𝔰_x` orthogonal to `𝔰_x` is orthogonal to `𝔱_x`, hence `0`
(`restrictForm_cliffTraceBilin_lieTx_nondegenerate`). -/
theorem restrictForm_cliffTraceBilin_lieTxTraceless_nondegenerate
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (restrictForm (d.lieTxTraceless x) (cliffTraceBilin d.QW)).Nondegenerate := by
  have hnd := restrictForm_cliffTraceBilin_lieTx_nondegenerate hss
  have hL : ∀ Z : ↥(d.lieTxTraceless x),
      (∀ Y, restrictForm (d.lieTxTraceless x) (cliffTraceBilin d.QW) Z Y = 0) → Z = 0 := by
    intro Z hZ
    have h0 : (⟨Z, Z.property.1⟩ : ↥(d.lieTx x)) = 0 := hnd.1 _ fun W => by
      have hW : (W : CliffordAlgebra d.QW) ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)} ⊔
          (d.lieTxTraceless x).toSubmodule := by
        rw [← lieTx_eq_span_one_sup_lieTxTraceless]; exact W.property
      obtain ⟨a, ha, m, hm, hWam⟩ := Submodule.mem_sup.mp hW
      change cliffTraceBilin d.QW (Z : CliffordAlgebra d.QW) (W : CliffordAlgebra d.QW) = 0
      rw [← hWam, map_add, cliffTraceBilin_symm d.QW _ a,
        cliffTraceBilin_span_one_soSub d.QW ha Z.property.2, zero_add]
      exact hZ ⟨m, hm⟩
    exact Subtype.ext (show (Z : CliffordAlgebra d.QW) = 0 from congrArg Subtype.val h0)
  refine ⟨hL, fun Y hY => hL Y fun X => ?_⟩
  have := hY X
  change cliffTraceBilin d.QW (X : CliffordAlgebra d.QW) (Y : CliffordAlgebra d.QW) = 0 at this
  change cliffTraceBilin d.QW (Y : CliffordAlgebra d.QW) (X : CliffordAlgebra d.QW) = 0
  rwa [cliffTraceBilin_symm]

end GGPData

end GSpinGGP
