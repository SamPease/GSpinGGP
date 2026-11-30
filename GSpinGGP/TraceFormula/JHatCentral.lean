/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.JHatScale

/-!
# `ĵ(O, ·)` across a central orthogonal summand

Let `𝔥 = 𝔷 ⊕ 𝔪` be a Lie subalgebra of the ambient algebra, with `𝔷` central in the ambient
algebra, `𝔪` a Lie subalgebra, and `𝔷 ⊥ 𝔪` for the form `b`; suppose every nilpotent element of
`𝔥` lies in `𝔪`.  (Example: `𝔥 = 𝔤_y = 𝔷 ⊕ 𝔤⁰_y`, Thesis §12.4, Waldspurger 2010 §3.1.)  Then:

* `exists_nilOrbitEquiv_of_le`: the nilpotent orbits of `𝔪` and of `𝔥` (for the same group) are
  the same sets;
* `isRegularNil_iff_of_central`, `nilOrbitEquiv_mem_nilReg_iff`: they have the same regular ones
  (`dim 𝔥_N = dim 𝔷 + dim 𝔪_N` and `rank 𝔥 = dim 𝔷 + rank 𝔪`);
* `isRegularSS_of_central_add`: `Z + Y₀` regular semisimple in `𝔥` forces `Y₀` regular semisimple
  in `𝔪`.
-/

noncomputable section

open MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] {A : Type*} [Ring A] [Algebra F A]

/-! ## Nilpotent orbits of a subalgebra containing all nilpotents -/

section NilOrbit

/-- The elements of the orbit `O`, as a subset of the ambient algebra. -/
theorem image_val_nilOrbitSet {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} (O : NilOrbit G 𝔤) :
    (Subtype.val '' nilOrbitSet O : Set A) =
      {X | ∃ hX : X ∈ 𝔤 ∧ IsNilpotent X, Quotient.mk (nilSetoid G 𝔤) ⟨X, hX⟩ = O} := by
  ext X
  constructor
  · rintro ⟨Y, ⟨hn, hO⟩, rfl⟩
    exact ⟨⟨Y.2, hn⟩, hO⟩
  · rintro ⟨hX, hO⟩
    exact ⟨⟨X, hX.1⟩, ⟨hX.2, hO⟩, rfl⟩

/-- **The nilpotent orbits of `𝔪 ≤ 𝔥` and of `𝔥` agree** (for the same group `G`) when every
nilpotent element of `𝔥` lies in `𝔪`: the inclusion induces a bijection `Nil(𝔪) ≃ Nil(𝔥)`
preserving the orbits as sets. -/
theorem exists_nilOrbitEquiv_of_le {G : Subgroup Aˣ} {𝔪 𝔥 : LieSubalgebra F A} (h : 𝔪 ≤ 𝔥)
    (hnil : ∀ N ∈ 𝔥, IsNilpotent N → N ∈ 𝔪) :
    ∃ E : NilOrbit G 𝔪 ≃ NilOrbit G 𝔥, ∀ O,
      (Subtype.val '' nilOrbitSet (E O) : Set A) = Subtype.val '' nilOrbitSet O := by
  let e : {X : A // X ∈ 𝔪 ∧ IsNilpotent X} ≃ {X : A // X ∈ 𝔥 ∧ IsNilpotent X} :=
    { toFun := fun X => ⟨X.1, h X.2.1, X.2.2⟩
      invFun := fun X => ⟨X.1, hnil X.1 X.2.1 X.2.2, X.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E : NilOrbit G 𝔪 ≃ NilOrbit G 𝔥 :=
    Quotient.congr e fun _ _ => Iff.rfl
  refine ⟨E, fun O => ?_⟩
  rw [image_val_nilOrbitSet, image_val_nilOrbitSet]
  obtain ⟨X, rfl⟩ := Quotient.exists_rep O
  have hE : E (Quotient.mk _ X) = Quotient.mk (nilSetoid G 𝔥) (e X) := rfl
  rw [hE]
  ext Y
  constructor
  · rintro ⟨hY, hYO⟩
    refine ⟨⟨hnil Y hY.1 hY.2, hY.2⟩, Quotient.sound ?_⟩
    obtain ⟨g, hg, hgY⟩ := Quotient.exact hYO
    exact ⟨g, hg, hgY⟩
  · rintro ⟨hY, hYO⟩
    refine ⟨⟨h hY.1, hY.2⟩, Quotient.sound ?_⟩
    obtain ⟨g, hg, hgY⟩ := Quotient.exact hYO
    exact ⟨g, hg, hgY⟩

end NilOrbit

/-! ## Dimensions of centralizers across a central summand -/

section Rank

variable {𝔥 𝔪 : LieSubalgebra F A} {𝔷 : Submodule F A}

/-- `𝔥_{Z + Y₀} = 𝔷 ⊕ 𝔪_{Y₀}` for `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` central. -/
theorem lieCentralizer_toSubmodule_of_central (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hcen : ∀ Z ∈ 𝔷, ∀ a : A, Commute Z a) {Z Y₀ : A} (hZ : Z ∈ 𝔷) :
    (lieCentralizer 𝔥 (Z + Y₀)).toSubmodule = 𝔷 ⊔ (lieCentralizer 𝔪 Y₀).toSubmodule := by
  apply le_antisymm
  · intro Y hY
    obtain ⟨hY𝔥, hYc⟩ := mem_lieCentralizer.mp hY
    have hY' : Y ∈ 𝔷 ⊔ 𝔪.toSubmodule := by rw [← hsum]; exact hY𝔥
    obtain ⟨Z', hZ', W, hW, rfl⟩ := Submodule.mem_sup.mp hY'
    refine Submodule.mem_sup.mpr ⟨Z', hZ', W, mem_lieCentralizer.mpr ⟨hW, ?_⟩, rfl⟩
    have e1 : (Z + Y₀) * (Z' + W) = Z * (Z' + W) + Z' * Y₀ + Y₀ * W := by
      rw [add_mul, mul_add Y₀, (hcen Z' hZ' Y₀).eq.symm]; abel
    have e2 : (Z' + W) * (Z + Y₀) = Z * (Z' + W) + Z' * Y₀ + W * Y₀ := by
      rw [mul_add, (hcen Z hZ _).eq, add_mul Z' W Y₀]; abel
    rw [e1, e2] at hYc
    exact add_left_cancel hYc
  · refine sup_le (fun Z' hZ' => ?_) (fun W hW => ?_)
    · have h𝔷 : Z' ∈ 𝔥.toSubmodule := by rw [hsum]; exact Submodule.mem_sup_left hZ'
      exact mem_lieCentralizer.mpr ⟨h𝔷, (hcen Z' hZ' _).eq.symm⟩
    · obtain ⟨hW𝔪, hWc⟩ := mem_lieCentralizer.mp hW
      have h𝔪 : W ∈ 𝔥.toSubmodule := by rw [hsum]; exact Submodule.mem_sup_right hW𝔪
      refine mem_lieCentralizer.mpr ⟨h𝔪, ?_⟩
      rw [add_mul, mul_add, (hcen Z hZ W).eq, hWc]

variable [FiniteDimensional F A]

/-- `dim 𝔥_{Z + Y₀} = dim 𝔷 + dim 𝔪_{Y₀}` for `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` central. -/
theorem finrank_lieCentralizer_of_central (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hdisj : Disjoint 𝔷 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a : A, Commute Z a) {Z Y₀ : A}
    (hZ : Z ∈ 𝔷) :
    Module.finrank F ↥(lieCentralizer 𝔥 (Z + Y₀)) =
      Module.finrank F ↥𝔷 + Module.finrank F ↥(lieCentralizer 𝔪 Y₀) := by
  change Module.finrank F ↥(lieCentralizer 𝔥 (Z + Y₀)).toSubmodule =
    Module.finrank F ↥𝔷 + Module.finrank F ↥(lieCentralizer 𝔪 Y₀).toSubmodule
  have hd : Disjoint 𝔷 (lieCentralizer 𝔪 Y₀).toSubmodule :=
    hdisj.mono_right fun W hW => (mem_lieCentralizer.mp hW).1
  rw [lieCentralizer_toSubmodule_of_central hsum hcen hZ,
    ← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot, finrank_bot, add_zero]

/-- `rank 𝔥 = dim 𝔷 + rank 𝔪` for `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` central. -/
theorem lieRank_of_central (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hdisj : Disjoint 𝔷 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a : A, Commute Z a) :
    lieRank 𝔥 = Module.finrank F ↥𝔷 + lieRank 𝔪 := by
  have h𝔪𝔥 : ∀ W ∈ 𝔪, W ∈ 𝔥 := fun W hW => by
    have : W ∈ 𝔥.toSubmodule := by rw [hsum]; exact Submodule.mem_sup_right hW
    exact this
  apply le_antisymm
  · obtain ⟨Y₀, hY₀⟩ : lieRank 𝔪 ∈ Set.range fun X : ↥𝔪 =>
        Module.finrank F ↥(lieCentralizer 𝔪 (X : A)) := Nat.sInf_mem (Set.range_nonempty _)
    calc lieRank 𝔥 ≤ Module.finrank F ↥(lieCentralizer 𝔥 ((⟨Y₀, h𝔪𝔥 _ Y₀.2⟩ : ↥𝔥) : A)) :=
          ciInf_le (OrderBot.bddBelow _) _
      _ = Module.finrank F ↥(lieCentralizer 𝔥 (0 + (Y₀ : A))) := by rw [zero_add]
      _ = _ := by
          rw [finrank_lieCentralizer_of_central hsum hdisj hcen (zero_mem 𝔷)]
          simp only at hY₀
          rw [hY₀]
  · refine le_ciInf fun Y => ?_
    have hY : (Y : A) ∈ 𝔷 ⊔ 𝔪.toSubmodule := by rw [← hsum]; exact Y.2
    obtain ⟨Z, hZ, Y₀, hY₀, hYe⟩ := Submodule.mem_sup.mp hY
    rw [← hYe, finrank_lieCentralizer_of_central hsum hdisj hcen hZ]
    exact Nat.add_le_add_left (ciInf_le (OrderBot.bddBelow _) (⟨Y₀, hY₀⟩ : ↥𝔪)) _

/-- **Regular nilpotent elements agree** in `𝔪` and in `𝔥 = 𝔷 ⊕ 𝔪` (`𝔷` central). -/
theorem isRegularNil_iff_of_central (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hdisj : Disjoint 𝔷 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a : A, Commute Z a) {N : A}
    (hN : N ∈ 𝔪) : IsRegularNil 𝔥 N ↔ IsRegularNil 𝔪 N := by
  have hN𝔥 : N ∈ 𝔥 := by
    have : N ∈ 𝔥.toSubmodule := by rw [hsum]; exact Submodule.mem_sup_right hN
    exact this
  have hdim := finrank_lieCentralizer_of_central (Y₀ := N) hsum hdisj hcen (zero_mem 𝔷)
  rw [zero_add] at hdim
  unfold IsRegularNil
  rw [hdim, lieRank_of_central hsum hdisj hcen, Nat.add_left_cancel_iff]
  exact ⟨fun h => ⟨hN, h.2⟩, fun h => ⟨hN𝔥, h.2⟩⟩

/-- **The bijection `Nil(𝔪) ≃ Nil(𝔥)` preserves regular orbits**, when conjugation by `G`
preserves `𝔪` and `𝔥`. -/
theorem nilOrbitEquiv_mem_nilReg_iff {G : Subgroup Aˣ} (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hdisj : Disjoint 𝔷 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a : A, Commute Z a)
    (hG𝔪 : ∀ g ∈ G, ∀ Y ∈ 𝔪, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔪)
    (hG𝔥 : ∀ g ∈ G, ∀ Y ∈ 𝔥, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔥)
    (E : NilOrbit G 𝔪 → NilOrbit G 𝔥)
    (hE : ∀ O, (Subtype.val '' nilOrbitSet (E O) : Set A) = Subtype.val '' nilOrbitSet O)
    (O : NilOrbit G 𝔪) : E O ∈ NilReg G 𝔥 ↔ O ∈ NilReg G 𝔪 := by
  have hO := hE O
  rw [image_val_nilOrbitSet, image_val_nilOrbitSet] at hO
  obtain ⟨X, rfl⟩ := Quotient.exists_rep O
  have hX : X.1 ∈ {Y | ∃ hY : Y ∈ 𝔥 ∧ IsNilpotent Y,
      Quotient.mk (nilSetoid G 𝔥) ⟨Y, hY⟩ = E (Quotient.mk _ X)} := by
    rw [hO]
    exact ⟨X.2, rfl⟩
  obtain ⟨hX', hXO⟩ := hX
  rw [← hXO]
  exact (mk_mem_nilReg_iff hG𝔥 ⟨X.1, hX'⟩).trans
    ((isRegularNil_iff_of_central hsum hdisj hcen X.2.1).trans (mk_mem_nilReg_iff hG𝔪 X).symm)

end Rank

/-! ## Regular semisimple elements across a central summand -/

section Regular

variable [PAdicField F] [TopologicalSpace A] [IsModuleTopology F A] [FiniteDimensional F A] [PerfectField F] {𝔥 𝔪 : LieSubalgebra F A} {𝔷 : Submodule F A}

/-- **`Z + Y₀` regular semisimple in `𝔥` forces `Y₀` regular semisimple in `𝔪`**, for `𝔪 ≤ 𝔥`,
`Z` central and semisimple: `Y₀ = (Z + Y₀) − Z` is a difference of commuting semisimple elements,
and `𝔪_{Y₀} ⊆ 𝔥_{Z + Y₀}`. -/
theorem isRegularSS_of_central_add (h𝔪 : 𝔪 ≤ 𝔥) {Z Y₀ : A} (hcen : ∀ a : A, Commute Z a)
    (hss : IsSS F (-Z)) (hreg : IsRegularSS 𝔥 (Z + Y₀)) : IsRegularSS 𝔪 Y₀ := by
  refine ⟨?_, isLieAbelian_of_le (fun W hW => ?_) hreg.2⟩
  · have := isSS_add_of_commute ((hcen _).neg_left.symm) hreg.1 hss
    rwa [add_comm Z, add_neg_cancel_right] at this
  · obtain ⟨hW, hWc⟩ := mem_lieCentralizer.mp hW
    refine mem_lieCentralizer.mpr ⟨h𝔪 hW, ?_⟩
    rw [add_mul, mul_add, (hcen W).eq, hWc]

end Regular

end GSpinGGP
