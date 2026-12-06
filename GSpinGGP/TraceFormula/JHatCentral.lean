/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.JHatScale
import TauCeti.Topology.Algebra.Group.LocallyConstant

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
  in `𝔪`;
* `isOrbitMeasure_map_of_central`: the orbit measure of `O ⊆ 𝔪` pushed forward to `𝔥` is that of
  `O ⊆ 𝔥` (`b(𝔷, 𝔪) = 0`);
* `isJHat_comp_of_central`: a representative of the Fourier transform of the orbit measure on `𝔪`,
  composed with the projection along `𝔷`, is one on `𝔥`;
* `jHat_eq_of_central`: `ĵ_𝔥(O, z + Y₀) = ĵ_𝔪(O, Y₀)` at regular points, for orbits whose orbit
  measure and `ĵ` exist on `𝔪`; `jHat_eq_zero_of_not_exists`: otherwise `ĵ_𝔪(O, ·) = 0` on the
  regular set.
* `toSubmodule_eq_inf_orthogonal_sup`: for `b` nondegenerate on `𝔪 ≤ 𝔥`, `𝔥 ∩ 𝔪^⊥` is an
  orthogonal complement of `𝔪` in `𝔥`; `commute_of_mem_inf_orthogonal`: it commutes with `𝔥`
  when `[𝔥, 𝔥] ⊆ 𝔪` and `b` is invariant.

The versions with suffix `_in` only ask `𝔷` to commute with `𝔥` (not with the whole ambient
algebra); every use of centrality in the proofs is a commutation with an element of `𝔥`.  This is
the case of `𝔥 = 𝔤`, `𝔷 = Lie(A_G) = gspin(W) ⊕ F·(0, 1)` when `W` is a hyperbolic plane
(`gspin(W)` is commutative but not central in `C(W)`).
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

/-- Two nilpotent orbits with the same elements are equal. -/
theorem eq_of_image_val_nilOrbitSet_eq {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {O₁ O₂ : NilOrbit G 𝔤}
    (h : (Subtype.val '' nilOrbitSet O₁ : Set A) = Subtype.val '' nilOrbitSet O₂) : O₁ = O₂ := by
  obtain ⟨X, rfl⟩ := Quotient.exists_rep O₁
  have hX : X.1 ∈ (Subtype.val '' nilOrbitSet (Quotient.mk (nilSetoid G 𝔤) X : NilOrbit G 𝔤) :
      Set A) := ⟨⟨X.1, X.2.1⟩, ⟨X.2.2, rfl⟩, rfl⟩
  rw [h] at hX
  obtain ⟨Y, ⟨hn, hYO⟩, hYX⟩ := hX
  rw [← hYO]
  exact congrArg _ (Subtype.ext hYX.symm)

/-- The identification of `Nil(𝔤)` and `Nil(𝔤')` for equal descent data preserves the orbits as
sets. -/
theorem image_val_nilOrbitSet_nilOrbitCongr {G G' : Subgroup Aˣ} {𝔤 𝔤' : LieSubalgebra F A}
    [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A] [PAdicField F]
    (hG : G = G') (h𝔤 : 𝔤 = 𝔤') (O : NilOrbit G 𝔤) :
    (Subtype.val '' nilOrbitSet (nilOrbitCongr hG h𝔤 O) : Set A) =
      Subtype.val '' nilOrbitSet O := by
  subst hG h𝔤
  rfl

/-- Orbit measures and `ĵ` for equal descent data. -/
theorem exists_isOrbitMeasure_nilOrbitCongr_iff {G G' : Subgroup Aˣ} {𝔤 𝔤' : LieSubalgebra F A}
    [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A] [PAdicField F]
    (hG : G = G') (h𝔤 : 𝔤 = 𝔤') (b : LinearMap.BilinForm F A) (ψ : NontrivialAddChar F)
    (O : NilOrbit G 𝔤) :
    ((∃ μ, IsOrbitMeasure G' 𝔤' b ψ (nilOrbitCongr hG h𝔤 O) μ) ∧
        ∃ j, IsJHat G' 𝔤' b ψ (nilOrbitCongr hG h𝔤 O) j) ↔
      ((∃ μ, IsOrbitMeasure G 𝔤 b ψ O μ) ∧ ∃ j, IsJHat G 𝔤 b ψ O j) := by
  subst hG h𝔤
  rfl

end NilOrbit

/-! ## Dimensions of centralizers across a central summand -/

section Rank

variable {𝔥 𝔪 : LieSubalgebra F A} {𝔷 : Submodule F A}

/-- `𝔷 ≤ 𝔥` for a Lie subalgebra `𝔥` whose underlying submodule is `𝔷 ⊔ 𝔪`. -/
theorem mem_of_toSubmodule_eq_sup_left (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule) {Z : A}
    (hZ : Z ∈ 𝔷) : Z ∈ 𝔥 := by
  have : Z ∈ 𝔥.toSubmodule := by rw [hsum]; exact Submodule.mem_sup_left hZ
  exact this

/-- `𝔪 ≤ 𝔥` for a Lie subalgebra `𝔥` whose underlying submodule is `𝔷 ⊔ 𝔪`. -/
theorem mem_of_toSubmodule_eq_sup_right (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule) {W : A}
    (hW : W ∈ 𝔪) : W ∈ 𝔥 := by
  have : W ∈ 𝔥.toSubmodule := by rw [hsum]; exact Submodule.mem_sup_right hW
  exact this

/-- `𝔥_{Z + Y₀} = 𝔷 ⊕ 𝔪_{Y₀}` for `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` central in `𝔥` and commuting with `Y₀`. -/
theorem lieCentralizer_toSubmodule_of_central_in (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a) {Z Y₀ : A} (hZ : Z ∈ 𝔷)
    (hY₀ : ∀ Z' ∈ 𝔷, Commute Z' Y₀) :
    (lieCentralizer 𝔥 (Z + Y₀)).toSubmodule = 𝔷 ⊔ (lieCentralizer 𝔪 Y₀).toSubmodule := by
  apply le_antisymm
  · intro Y hY
    obtain ⟨hY𝔥, hYc⟩ := mem_lieCentralizer.mp hY
    have hY' : Y ∈ 𝔷 ⊔ 𝔪.toSubmodule := by rw [← hsum]; exact hY𝔥
    obtain ⟨Z', hZ', W, hW, rfl⟩ := Submodule.mem_sup.mp hY'
    refine Submodule.mem_sup.mpr ⟨Z', hZ', W, mem_lieCentralizer.mpr ⟨hW, ?_⟩, rfl⟩
    have e1 : (Z + Y₀) * (Z' + W) = Z * (Z' + W) + Z' * Y₀ + Y₀ * W := by
      rw [add_mul, mul_add Y₀, (hY₀ Z' hZ').eq.symm]; abel
    have e2 : (Z' + W) * (Z + Y₀) = Z * (Z' + W) + Z' * Y₀ + W * Y₀ := by
      rw [mul_add, (hcen Z hZ _ hY𝔥).eq, add_mul Z' W Y₀]; abel
    rw [e1, e2] at hYc
    exact add_left_cancel hYc
  · refine sup_le (fun Z' hZ' => ?_) (fun W hW => ?_)
    · exact mem_lieCentralizer.mpr ⟨mem_of_toSubmodule_eq_sup_left hsum hZ',
        ((hcen Z' hZ' Z (mem_of_toSubmodule_eq_sup_left hsum hZ)).add_right (hY₀ Z' hZ')).eq.symm⟩
    · obtain ⟨hW𝔪, hWc⟩ := mem_lieCentralizer.mp hW
      refine mem_lieCentralizer.mpr ⟨mem_of_toSubmodule_eq_sup_right hsum hW𝔪, ?_⟩
      rw [add_mul, mul_add, (hcen Z hZ W (mem_of_toSubmodule_eq_sup_right hsum hW𝔪)).eq, hWc]

/-- `𝔥_{Z + Y₀} = 𝔷 ⊕ 𝔪_{Y₀}` for `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` central. -/
theorem lieCentralizer_toSubmodule_of_central (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hcen : ∀ Z ∈ 𝔷, ∀ a : A, Commute Z a) {Z Y₀ : A} (hZ : Z ∈ 𝔷) :
    (lieCentralizer 𝔥 (Z + Y₀)).toSubmodule = 𝔷 ⊔ (lieCentralizer 𝔪 Y₀).toSubmodule :=
  lieCentralizer_toSubmodule_of_central_in hsum (fun Z hZ a _ => hcen Z hZ a) hZ
    fun Z' hZ' => hcen Z' hZ' Y₀

variable [FiniteDimensional F A]

/-- `dim 𝔥_{Z + Y₀} = dim 𝔷 + dim 𝔪_{Y₀}` for `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` central in `𝔥` and
commuting with `Y₀`. -/
theorem finrank_lieCentralizer_of_central_in (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hdisj : Disjoint 𝔷 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a) {Z Y₀ : A}
    (hZ : Z ∈ 𝔷) (hY₀ : ∀ Z' ∈ 𝔷, Commute Z' Y₀) :
    Module.finrank F ↥(lieCentralizer 𝔥 (Z + Y₀)) =
      Module.finrank F ↥𝔷 + Module.finrank F ↥(lieCentralizer 𝔪 Y₀) := by
  change Module.finrank F ↥(lieCentralizer 𝔥 (Z + Y₀)).toSubmodule =
    Module.finrank F ↥𝔷 + Module.finrank F ↥(lieCentralizer 𝔪 Y₀).toSubmodule
  have hd : Disjoint 𝔷 (lieCentralizer 𝔪 Y₀).toSubmodule :=
    hdisj.mono_right fun W hW => (mem_lieCentralizer.mp hW).1
  rw [lieCentralizer_toSubmodule_of_central_in hsum hcen hZ hY₀,
    ← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot, finrank_bot, add_zero]

/-- `dim 𝔥_{Z + Y₀} = dim 𝔷 + dim 𝔪_{Y₀}` for `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` central. -/
theorem finrank_lieCentralizer_of_central (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hdisj : Disjoint 𝔷 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a : A, Commute Z a) {Z Y₀ : A}
    (hZ : Z ∈ 𝔷) :
    Module.finrank F ↥(lieCentralizer 𝔥 (Z + Y₀)) =
      Module.finrank F ↥𝔷 + Module.finrank F ↥(lieCentralizer 𝔪 Y₀) :=
  finrank_lieCentralizer_of_central_in hsum hdisj (fun Z hZ a _ => hcen Z hZ a) hZ
    fun Z' hZ' => hcen Z' hZ' Y₀

/-- `rank 𝔥 = dim 𝔷 + rank 𝔪` for `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` central in `𝔥`. -/
theorem lieRank_of_central_in (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hdisj : Disjoint 𝔷 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a) :
    lieRank 𝔥 = Module.finrank F ↥𝔷 + lieRank 𝔪 := by
  apply le_antisymm
  · obtain ⟨Y₀, hY₀⟩ : lieRank 𝔪 ∈ Set.range fun X : ↥𝔪 =>
        Module.finrank F ↥(lieCentralizer 𝔪 (X : A)) := Nat.sInf_mem (Set.range_nonempty _)
    calc lieRank 𝔥 ≤ Module.finrank F ↥(lieCentralizer 𝔥
          ((⟨Y₀, mem_of_toSubmodule_eq_sup_right hsum Y₀.2⟩ : ↥𝔥) : A)) :=
          ciInf_le (OrderBot.bddBelow _) _
      _ = Module.finrank F ↥(lieCentralizer 𝔥 (0 + (Y₀ : A))) := by rw [zero_add]
      _ = _ := by
          rw [finrank_lieCentralizer_of_central_in hsum hdisj hcen (zero_mem 𝔷)
            fun Z' hZ' => hcen Z' hZ' _ (mem_of_toSubmodule_eq_sup_right hsum Y₀.2)]
          simp only at hY₀
          rw [hY₀]
  · refine le_ciInf fun Y => ?_
    have hY : (Y : A) ∈ 𝔷 ⊔ 𝔪.toSubmodule := by rw [← hsum]; exact Y.2
    obtain ⟨Z, hZ, Y₀, hY₀, hYe⟩ := Submodule.mem_sup.mp hY
    rw [← hYe, finrank_lieCentralizer_of_central_in hsum hdisj hcen hZ
      fun Z' hZ' => hcen Z' hZ' _ (mem_of_toSubmodule_eq_sup_right hsum hY₀)]
    exact Nat.add_le_add_left (ciInf_le (OrderBot.bddBelow _) (⟨Y₀, hY₀⟩ : ↥𝔪)) _

/-- `rank 𝔥 = dim 𝔷 + rank 𝔪` for `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` central. -/
theorem lieRank_of_central (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hdisj : Disjoint 𝔷 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a : A, Commute Z a) :
    lieRank 𝔥 = Module.finrank F ↥𝔷 + lieRank 𝔪 :=
  lieRank_of_central_in hsum hdisj fun Z hZ a _ => hcen Z hZ a

/-- **Regular nilpotent elements agree** in `𝔪` and in `𝔥 = 𝔷 ⊕ 𝔪` (`𝔷` central in `𝔥`). -/
theorem isRegularNil_iff_of_central_in (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hdisj : Disjoint 𝔷 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a) {N : A}
    (hN : N ∈ 𝔪) : IsRegularNil 𝔥 N ↔ IsRegularNil 𝔪 N := by
  have hN𝔥 : N ∈ 𝔥 := mem_of_toSubmodule_eq_sup_right hsum hN
  have hdim := finrank_lieCentralizer_of_central_in (Y₀ := N) hsum hdisj hcen (zero_mem 𝔷)
    fun Z' hZ' => hcen Z' hZ' N hN𝔥
  rw [zero_add] at hdim
  unfold IsRegularNil
  rw [hdim, lieRank_of_central_in hsum hdisj hcen, Nat.add_left_cancel_iff]
  exact ⟨fun h => ⟨hN, h.2⟩, fun h => ⟨hN𝔥, h.2⟩⟩

/-- **Regular nilpotent elements agree** in `𝔪` and in `𝔥 = 𝔷 ⊕ 𝔪` (`𝔷` central). -/
theorem isRegularNil_iff_of_central (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hdisj : Disjoint 𝔷 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a : A, Commute Z a) {N : A}
    (hN : N ∈ 𝔪) : IsRegularNil 𝔥 N ↔ IsRegularNil 𝔪 N :=
  isRegularNil_iff_of_central_in hsum hdisj (fun Z hZ a _ => hcen Z hZ a) hN

/-- **The bijection `Nil(𝔪) ≃ Nil(𝔥)` preserves regular orbits**, when `𝔷` is central in `𝔥` and
conjugation by `G` preserves `𝔪` and `𝔥`. -/
theorem nilOrbitEquiv_mem_nilReg_iff_in {G : Subgroup Aˣ}
    (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hdisj : Disjoint 𝔷 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a)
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
    ((isRegularNil_iff_of_central_in hsum hdisj hcen X.2.1).trans (mk_mem_nilReg_iff hG𝔪 X).symm)

/-- **The bijection `Nil(𝔪) ≃ Nil(𝔥)` preserves regular orbits**, when conjugation by `G`
preserves `𝔪` and `𝔥`. -/
theorem nilOrbitEquiv_mem_nilReg_iff {G : Subgroup Aˣ} (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hdisj : Disjoint 𝔷 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a : A, Commute Z a)
    (hG𝔪 : ∀ g ∈ G, ∀ Y ∈ 𝔪, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔪)
    (hG𝔥 : ∀ g ∈ G, ∀ Y ∈ 𝔥, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔥)
    (E : NilOrbit G 𝔪 → NilOrbit G 𝔥)
    (hE : ∀ O, (Subtype.val '' nilOrbitSet (E O) : Set A) = Subtype.val '' nilOrbitSet O)
    (O : NilOrbit G 𝔪) : E O ∈ NilReg G 𝔥 ↔ O ∈ NilReg G 𝔪 :=
  nilOrbitEquiv_mem_nilReg_iff_in hsum hdisj (fun Z hZ a _ => hcen Z hZ a) hG𝔪 hG𝔥 E hE O

end Rank

/-! ## Regular semisimple elements across a central summand -/

section Regular

variable [PAdicField F] [TopologicalSpace A] [IsModuleTopology F A] [FiniteDimensional F A]
    [PerfectField F] {𝔥 𝔪 : LieSubalgebra F A} {𝔷 : Submodule F A}

/-- **`Z + Y₀` regular semisimple in `𝔥` forces `Y₀` regular semisimple in `𝔪`**, for `𝔪 ≤ 𝔥`,
`Z` semisimple and commuting with `𝔥` and with `Y₀`: `Y₀ = (Z + Y₀) − Z` is a difference of
commuting semisimple elements, and `𝔪_{Y₀} ⊆ 𝔥_{Z + Y₀}`. -/
theorem isRegularSS_of_central_add_in (h𝔪 : 𝔪 ≤ 𝔥) {Z Y₀ : A}
    (hcen : ∀ a ∈ 𝔥, Commute Z a) (hZY : Commute Z Y₀)
    (hss : IsSS F (-Z)) (hreg : IsRegularSS 𝔥 (Z + Y₀)) : IsRegularSS 𝔪 Y₀ := by
  refine ⟨?_, isLieAbelian_of_le (fun W hW => ?_) hreg.2⟩
  · have := isSS_add_of_commute ((Commute.refl Z).add_right hZY).neg_left.symm hreg.1 hss
    rwa [add_comm Z, add_neg_cancel_right] at this
  · obtain ⟨hW, hWc⟩ := mem_lieCentralizer.mp hW
    refine mem_lieCentralizer.mpr ⟨h𝔪 hW, ?_⟩
    rw [add_mul, mul_add, (hcen W (h𝔪 hW)).eq, hWc]

/-- **`Z + Y₀` regular semisimple in `𝔥` forces `Y₀` regular semisimple in `𝔪`**, for `𝔪 ≤ 𝔥`,
`Z` central and semisimple: `Y₀ = (Z + Y₀) − Z` is a difference of commuting semisimple elements,
and `𝔪_{Y₀} ⊆ 𝔥_{Z + Y₀}`. -/
theorem isRegularSS_of_central_add (h𝔪 : 𝔪 ≤ 𝔥) {Z Y₀ : A} (hcen : ∀ a : A, Commute Z a)
    (hss : IsSS F (-Z)) (hreg : IsRegularSS 𝔥 (Z + Y₀)) : IsRegularSS 𝔪 Y₀ :=
  isRegularSS_of_central_add_in h𝔪 (fun a _ => hcen a) (hcen Y₀) hss hreg

end Regular

/-! ## The decomposition `𝔥 ≅ 𝔷 × 𝔪` and orbit measures -/

section Decomp

variable {𝔥 𝔪 : LieSubalgebra F A} {𝔷 : Submodule F A}

/-- `𝔥 = 𝔷 ⊕ 𝔪` (internal direct sum) as a linear isomorphism `𝔷 × 𝔪 ≃ 𝔥`, `(z, m) ↦ z + m`. -/
theorem exists_linearEquiv_prod_of_isCompl (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hdisj : Disjoint 𝔷 𝔪.toSubmodule) :
    ∃ Φ : (↥𝔷 × ↥𝔪) ≃ₗ[F] ↥𝔥, ∀ p, (Φ p : A) = (p.1 : A) + (p.2 : A) := by
  have h𝔷 : ∀ z ∈ 𝔷, z ∈ 𝔥.toSubmodule := fun z hz => by rw [hsum]; exact Submodule.mem_sup_left hz
  have h𝔪 : ∀ m ∈ 𝔪, m ∈ 𝔥.toSubmodule := fun m hm => by
    rw [hsum]; exact Submodule.mem_sup_right hm
  let f : (↥𝔷 × ↥𝔪) →ₗ[F] ↥𝔥 :=
    { toFun := fun p => ⟨(p.1 : A) + (p.2 : A), 𝔥.add_mem (h𝔷 _ p.1.2) (h𝔪 _ p.2.2)⟩
      map_add' := fun p q => Subtype.ext (by
        change (p.1 : A) + q.1 + (p.2 + q.2) = (p.1 + p.2) + (q.1 + q.2)
        abel)
      map_smul' := fun c p => Subtype.ext (by simp [smul_add]) }
  have hinj : Function.Injective f := by
    intro p q hpq
    have h : (p.1 : A) - (q.1 : A) = (q.2 : A) - (p.2 : A) := by
      have := congrArg Subtype.val hpq
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
    have h0 : (p.1 : A) - (q.1 : A) = 0 :=
      Submodule.disjoint_def.mp hdisj _ (sub_mem p.1.2 q.1.2) (h ▸ sub_mem q.2.2 p.2.2)
    have h1 : p.1 = q.1 := Subtype.ext (sub_eq_zero.mp h0)
    have h2 : p.2 = q.2 := Subtype.ext (by rw [h0] at h; exact (sub_eq_zero.mp h.symm).symm)
    exact Prod.ext h1 h2
  have hsurj : Function.Surjective f := by
    intro Y
    have hY : (Y : A) ∈ 𝔷 ⊔ 𝔪.toSubmodule := by rw [← hsum]; exact Y.2
    obtain ⟨z, hz, m, hm, hzm⟩ := Submodule.mem_sup.mp hY
    exact ⟨(⟨z, hz⟩, ⟨m, hm⟩), Subtype.ext hzm⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun p => rfl⟩

/-- **The orthogonal complement as the central summand**: for `𝔪 ≤ 𝔥` and a reflexive form `b`
nondegenerate on `𝔪`, `𝔷 = 𝔥 ∩ 𝔪^⊥` is a complement of `𝔪` in `𝔥` orthogonal to `𝔪`. These are
the hypotheses `hsum`, `hdisj`, `horth` of `jHat_eq_of_central_in` for this choice of `𝔷`. -/
theorem toSubmodule_eq_inf_orthogonal_sup [FiniteDimensional F A] {b : LinearMap.BilinForm F A}
    (hb : b.IsRefl) (h : 𝔪 ≤ 𝔥) (hnd : (restrictForm 𝔪 b).Nondegenerate) :
    𝔥.toSubmodule = 𝔥.toSubmodule ⊓ b.orthogonal 𝔪.toSubmodule ⊔ 𝔪.toSubmodule ∧
      Disjoint (𝔥.toSubmodule ⊓ b.orthogonal 𝔪.toSubmodule) 𝔪.toSubmodule ∧
      ∀ Z ∈ 𝔥.toSubmodule ⊓ b.orthogonal 𝔪.toSubmodule, ∀ Y ∈ 𝔪, b Z Y = 0 := by
  have hc : IsCompl 𝔪.toSubmodule (b.orthogonal 𝔪.toSubmodule) :=
    b.isCompl_orthogonal_of_restrict_nondegenerate hb hnd
  have hle : 𝔪.toSubmodule ≤ 𝔥.toSubmodule := fun _ hm => h hm
  refine ⟨?_, hc.disjoint.symm.mono_left inf_le_right, fun Z hZ Y hY => hb _ _ (hZ.2 Y hY)⟩
  rw [sup_comm, inf_comm, ← sup_inf_assoc_of_le _ hle, hc.sup_eq_top, top_inf_eq]

/-- **The orthogonal complement is central** when `[𝔥, 𝔥] ⊆ 𝔪`: for an invariant reflexive form
`b` nondegenerate on `𝔪 ≤ 𝔥`, every `Z ∈ 𝔥 ∩ 𝔪^⊥` commutes with `𝔥`. Indeed `[Z, a] ∈ 𝔪` and
`b([Z, a], m) = b(Z, [a, m]) = 0` for `m ∈ 𝔪`. This is the hypothesis `hcen` of
`jHat_eq_of_central_in` for `𝔷 = 𝔥 ∩ 𝔪^⊥`. -/
theorem commute_of_mem_inf_orthogonal {b : LinearMap.BilinForm F A} (hb : b.IsRefl)
    (hinv : ∀ X Y W : A, b (X * Y - Y * X) W = b X (Y * W - W * Y)) (h : 𝔪 ≤ 𝔥)
    (hnd : (restrictForm 𝔪 b).Nondegenerate) (hbr : ∀ a ∈ 𝔥, ∀ a' ∈ 𝔥, a * a' - a' * a ∈ 𝔪)
    {Z : A} (hZ : Z ∈ 𝔥.toSubmodule ⊓ b.orthogonal 𝔪.toSubmodule) {a : A} (ha : a ∈ 𝔥) :
    Commute Z a := by
  have hc : Z * a - a * Z ∈ 𝔪 := hbr Z hZ.1 a ha
  have h0 : (⟨Z * a - a * Z, hc⟩ : ↥𝔪) = 0 := hnd.1 _ fun m => by
    change b (Z * a - a * Z) (m : A) = 0
    rw [hinv]
    exact hb _ _ (hZ.2 _ (hbr a ha _ (h m.property)))
  exact sub_eq_zero.mp (congrArg Subtype.val h0)

end Decomp

section OrbitMeasure

variable [PAdicField F] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
  {G : Subgroup Aˣ} {𝔥 𝔪 : LieSubalgebra F A} {𝔷 : Submodule F A} {b : LinearMap.BilinForm F A}

/-- The inclusion `𝔪 → 𝔥` of a Lie subalgebra is a measurable embedding (its image is closed). -/
theorem measurableEmbedding_inclusion (h : 𝔪 ≤ 𝔥) :
    MeasurableEmbedding (fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥)) := by
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalRing_of_moduleTopology F A
  haveI : ContinuousSMul F A := IsModuleTopology.toContinuousSMul F A
  have hcl : IsClosed (𝔪 : Set A) := Submodule.isClosed_of_finiteDimensional 𝔪.toSubmodule
  have hind : Topology.IsInducing (fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥)) :=
    Topology.IsInducing.of_comp (continuous_subtypeVal.subtype_mk _) continuous_subtypeVal
      Topology.IsInducing.subtypeVal
  have hemb : Topology.IsClosedEmbedding (fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥)) := by
    refine ⟨⟨hind, fun a b hab => Subtype.ext (congrArg Subtype.val hab :)⟩, ?_⟩
    have : Set.range (fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥)) = Subtype.val ⁻¹' (𝔪 : Set A) := by
      ext Y
      exact ⟨fun ⟨m, hm⟩ => hm ▸ m.2, fun hY => ⟨⟨Y, hY⟩, rfl⟩⟩
    rw [this]
    exact hcl.preimage continuous_subtypeVal
  exact hemb.measurableEmbedding

/-- **Orbit measures across a central orthogonal summand.**  Let `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` commuting
with `𝔥` and `b(𝔷, 𝔪) = 0`, `G` preserving `𝔪`, and let the orbits `O' ⊆ 𝔪`, `O ⊆ 𝔥` be the
same set.  If `μ` is the orbit measure of `O'` on `𝔪` (`IsOrbitMeasure`), its push-forward to
`𝔥` is the orbit measure of `O`.  In the chart at `X ∈ O` on a complement `C` of `𝔥_X`, project
`C` along `𝔷` to a complement `C'` of `𝔪_X`: the chart `Y ↦ e^Y X e^{-Y}` does not see the
`𝔷`-component (`𝔷` commutes with `𝔥`), and the Kirillov form `b(·, [X, ·])` does not either
(`[X, 𝔥] ⊆ 𝔪 ⊥ 𝔷`), so the self-dual measures correspond (`selfDualMeasure_map`). -/
theorem isOrbitMeasure_map_of_central_in (ψ : NontrivialAddChar F)
    (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule) (hdisj : Disjoint 𝔷 𝔪.toSubmodule)
    (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a) (horth : ∀ Z ∈ 𝔷, ∀ Y ∈ 𝔪, b Z Y = 0)
    (hG𝔪 : ∀ g ∈ G, ∀ Y ∈ 𝔪, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔪) (h : 𝔪 ≤ 𝔥)
    {O' : NilOrbit G 𝔪} {O : NilOrbit G 𝔥}
    (hOO' : (Subtype.val '' nilOrbitSet O : Set A) = Subtype.val '' nilOrbitSet O')
    {μ : Measure ↥𝔪} (hμ : IsOrbitMeasure G 𝔪 b ψ O' μ) :
    IsOrbitMeasure G 𝔥 b ψ O (μ.map fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥)) := by
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalRing_of_moduleTopology F A
  haveI := isModuleTopology_lieSubalgebra 𝔥
  haveI := isModuleTopology_lieSubalgebra 𝔪
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔥
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔪
  set ι : ↥𝔪 → ↥𝔥 := fun m => ⟨m, h m.2⟩ with hιdef
  have hemb : MeasurableEmbedding ι := measurableEmbedding_inclusion h
  have hmap : ∀ T, (μ.map ι) T = μ (ι ⁻¹' T) := fun T => hemb.map_apply μ T
  have hnil : ι ⁻¹' nilOrbitSet O = nilOrbitSet O' := by
    ext m
    change ι m ∈ nilOrbitSet O ↔ m ∈ nilOrbitSet O'
    rw [← Subtype.val_injective.mem_set_image, ← Subtype.val_injective.mem_set_image (a := m)]
    exact hOO' ▸ Iff.rfl
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_of_isCompl hsum hdisj
  -- the projection `P : 𝔥 → 𝔪` along `𝔷`
  set P : ↥𝔥 →ₗ[F] ↥𝔪 := LinearMap.snd F ↥𝔷 ↥𝔪 ∘ₗ Φ.symm.toLinearMap with hPdef
  have hPz : ∀ Y : ↥𝔥, (Y : A) - (P Y : A) ∈ 𝔷 := fun Y => by
    have := hΦ (Φ.symm Y)
    rw [LinearEquiv.apply_symm_apply] at this
    simp only [hPdef, LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply,
      LinearEquiv.coe_coe]
    rw [this, add_sub_cancel_right]
    exact (Φ.symm Y).1.2
  have hPι : ∀ m : ↥𝔪, P (ι m) = m := fun m => by
    have hm : ι m = Φ (0, m) := Subtype.ext (by rw [hΦ]; simp [hιdef])
    simp [hPdef, hm]
  -- brackets with elements of `𝔪` do not see `𝔷`
  have hbr : ∀ (X : ↥𝔥) (Y : ↥𝔥), ((X : A) ∈ 𝔪) →
      (X : A) * Y - Y * X = (X : A) * (P Y : A) - (P Y : A) * X := fun X Y _ => by
    have hz := hPz Y
    have e : (Y : A) = ((Y : A) - (P Y : A)) + (P Y : A) := by abel
    conv_lhs => rw [e]
    rw [mul_add, add_mul, (hcen _ hz (X : A) X.2).eq]
    abel
  have hPcont : Continuous fun Y : ↥𝔥 => ((P Y : ↥𝔪) : A) :=
    continuous_subtypeVal.comp (IsModuleTopology.continuous_of_linearMap P)
  unfold IsOrbitMeasure
  obtain ⟨h1, h2, h3⟩ := hμ
  refine ⟨?_, ?_, ?_⟩
  · rw [hmap, Set.preimage_compl, hnil]
    exact h1
  · intro g hg S hS
    rw [hmap, hmap]
    have hS' : MeasurableSet (ι ⁻¹' S) := hemb.measurable hS
    convert h2 g hg (ι ⁻¹' S) hS' using 2
    ext m
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨Y, hY, hYe⟩
      have hm : conjAd F g (m : A) ∈ 𝔪 := hG𝔪 g hg _ m.2
      refine ⟨⟨_, hm⟩, ?_, rfl⟩
      have : ι ⟨_, hm⟩ = Y := Subtype.ext hYe.symm
      rw [this]; exact hY
    · rintro ⟨Y, hY, hYe⟩
      exact ⟨ι Y, hY, hYe⟩
  · intro X hX C hC
    have hX𝔪 : (X : A) ∈ 𝔪 := by
      have : (X : A) ∈ (Subtype.val '' nilOrbitSet O : Set A) := ⟨X, hX, rfl⟩
      rw [hOO'] at this
      obtain ⟨m, -, hm⟩ := this
      exact hm ▸ m.2
    set X' : ↥𝔪 := ⟨X, hX𝔪⟩
    have hιX : ι X' = X := rfl
    have hX' : X' ∈ nilOrbitSet O' := by rw [← hnil]; exact hX
    -- `ad X` on `𝔥` and on `𝔪`
    have had : ∀ Y : ↥𝔥, ((LieAlgebra.ad F ↥𝔥 X Y : ↥𝔥) : A) =
        ((LieAlgebra.ad F ↥𝔪 X' (P Y) : ↥𝔪) : A) := fun Y => by
      simp only [LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, Ring.lie_def]
      exact hbr X Y hX𝔪
    have hadι : ∀ m : ↥𝔪, ((LieAlgebra.ad F ↥𝔥 X (ι m) : ↥𝔥) : A) =
        ((LieAlgebra.ad F ↥𝔪 X' m : ↥𝔪) : A) := fun m => by
      simp only [LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, Ring.lie_def]; rfl
    set C' : Submodule F ↥𝔪 := C.map P
    -- `P` is injective on `C`
    have hPinj : ∀ c ∈ C, P c = 0 → c = 0 := fun c hc hPc => by
      have hz := hPz c
      rw [hPc, ZeroMemClass.coe_zero, sub_zero] at hz
      have hk : c ∈ LinearMap.ker (LieAlgebra.ad F ↥𝔥 X) := by
        rw [LinearMap.mem_ker]
        refine Subtype.ext ?_
        rw [had, hPc, map_zero]; rfl
      exact (Submodule.disjoint_def.mp hC.1) c hc hk
    have hC' : IsCompl C' (LinearMap.ker (LieAlgebra.ad F ↥𝔪 X')) := by
      constructor
      · rw [Submodule.disjoint_def]
        rintro v ⟨c, hc, rfl⟩ hv
        have hk : c ∈ LinearMap.ker (LieAlgebra.ad F ↥𝔥 X) := by
          rw [LinearMap.mem_ker]
          refine Subtype.ext ?_
          rw [had]
          exact congrArg Subtype.val (LinearMap.mem_ker.mp hv)
        rw [(Submodule.disjoint_def.mp hC.1) c hc hk, map_zero]
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        obtain ⟨c, hc, k, hk, hck⟩ := Submodule.mem_sup.mp
          (hC.2.eq_top ▸ Submodule.mem_top : ι v ∈ C ⊔ LinearMap.ker (LieAlgebra.ad F ↥𝔥 X))
        refine Submodule.mem_sup.mpr ⟨P c, ⟨c, hc, rfl⟩, P k, ?_, ?_⟩
        · rw [LinearMap.mem_ker]
          refine Subtype.ext ?_
          rw [← had]
          exact congrArg Subtype.val (LinearMap.mem_ker.mp hk)
        · rw [← map_add, hck, hPι]
    -- `P : C ≃ C'`
    let φ : ↥C ≃ₗ[F] ↥C' := LinearEquiv.ofBijective
      ((P.domRestrict C).codRestrict C' fun c => ⟨c, c.2, rfl⟩)
      ⟨fun c₁ c₂ hc => by
        have h0 : P ((c₁ : ↥𝔥) - c₂) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congrArg Subtype.val hc
        exact Subtype.ext (sub_eq_zero.mp (hPinj _ (sub_mem c₁.2 c₂.2) h0)),
       fun ⟨v, c, hc, hcv⟩ => ⟨⟨c, hc⟩, Subtype.ext hcv⟩⟩
    have hφ : ∀ c : ↥C, ((φ c : ↥𝔪) : A) = ((P c : ↥𝔪) : A) := fun _ => rfl
    haveI : IsModuleTopology F ↥C := isModuleTopologyOfFiniteDimensional (𝕜 := F)
    haveI : IsModuleTopology F ↥C' := isModuleTopologyOfFiniteDimensional (𝕜 := F)
    haveI : IsTopologicalAddGroup ↥C := IsModuleTopology.isTopologicalAddGroup F ↥C
    haveI : IsTopologicalAddGroup ↥C' := IsModuleTopology.isTopologicalAddGroup F ↥C'
    have hφc : Continuous φ := IsModuleTopology.continuous_of_linearMap φ.toLinearMap
    have hφc' : Continuous φ.symm := IsModuleTopology.continuous_of_linearMap φ.symm.toLinearMap
    -- the Kirillov forms correspond
    have hkir : ∀ u v : ↥C,
        ((kirillovForm 𝔪 b X').compl₁₂ C'.subtype C'.subtype) (φ u) (φ v) =
          ((kirillovForm 𝔥 b X).compl₁₂ C.subtype C.subtype) u v := fun u v => by
      simp only [LinearMap.compl₁₂_apply, Submodule.subtype_apply, kirillovForm,
        LinearMap.compl₂_apply, restrictForm]
      change b ((φ u : ↥𝔪) : A) ((LieAlgebra.ad F ↥𝔪 X' (φ v) : ↥𝔪) : A) =
        b ((u : ↥𝔥) : A) ((LieAlgebra.ad F ↥𝔥 X v : ↥𝔥) : A)
      rw [had, show ((φ v : ↥C') : ↥𝔪) = P v from rfl]
      have hz := hPz u
      have e : ((u : ↥𝔥) : A) = ((u : A) - ((P u : ↥𝔪) : A)) + ((P u : ↥𝔪) : A) := by abel
      conv_rhs => rw [e]
      rw [map_add, LinearMap.add_apply, horth _ hz _ (LieAlgebra.ad F ↥𝔪 X' (P v)).2, zero_add]
      rfl
    have hsd := selfDualMeasure_map φ hφc hφc' hkir ψ
    -- the chart does not see `𝔷`
    obtain ⟨U', hU', hUS'⟩ := h3 X' hX' C' hC'
    obtain ⟨Ua, hUa, hadd⟩ := expA_add_of_commute F (A := A)
    obtain ⟨Ui, hUi, hinv⟩ := expA_mul_expA_neg F (A := A)
    have hq : Continuous fun Y : ↥𝔥 => (Y : A) - ((P Y : ↥𝔪) : A) :=
      continuous_subtypeVal.sub hPcont
    have hev : ∀ᶠ Y in 𝓝 (0 : ↥𝔥), ((P Y : ↥𝔪) : A) ∈ U' ∧ ((P Y : ↥𝔪) : A) ∈ Ua ∧
        -((P Y : ↥𝔪) : A) ∈ Ua ∧ (Y : A) - ((P Y : ↥𝔪) : A) ∈ Ua ∧
        -((Y : A) - ((P Y : ↥𝔪) : A)) ∈ Ua ∧ (Y : A) - ((P Y : ↥𝔪) : A) ∈ Ui := by
      have t1 : Tendsto (fun Y : ↥𝔥 => ((P Y : ↥𝔪) : A)) (𝓝 0) (𝓝 0) :=
        hPcont.tendsto' 0 0 (by simp)
      have t2 : Tendsto (fun Y : ↥𝔥 => (Y : A) - ((P Y : ↥𝔪) : A)) (𝓝 0) (𝓝 0) :=
        hq.tendsto' 0 0 (by simp)
      have t1n : Tendsto (fun Y : ↥𝔥 => -((P Y : ↥𝔪) : A)) (𝓝 0) (𝓝 0) := by
        simpa using t1.neg
      have t2n : Tendsto (fun Y : ↥𝔥 => -((Y : A) - ((P Y : ↥𝔪) : A))) (𝓝 0) (𝓝 0) := by
        simpa using t2.neg
      exact (t1.eventually_mem hU').and ((t1.eventually_mem hUa).and ((t1n.eventually_mem hUa).and
        ((t2.eventually_mem hUa).and ((t2n.eventually_mem hUa).and (t2.eventually_mem hUi)))))
    obtain ⟨U, hU, hUsub⟩ := (mem_nhds_subtype _ _ _).mp hev
    refine ⟨U, by simpa using hU, fun S hS hSU => ?_⟩
    have hgood : ∀ Y ∈ S, _ := fun Y hY => hUsub (hSU Y hY)
    -- the orbit map at `Y` and at `P Y`
    have horb : ∀ Y ∈ S, orbitMap F (X : A) (((Y : ↥C) : ↥𝔥) : A) =
        orbitMap F (X : A) ((P (Y : ↥𝔥) : ↥𝔪) : A) := fun Y hY => by
      obtain ⟨-, ha1, ha2, ha3, ha4, hi⟩ := hgood Y hY
      set z := (((Y : ↥C) : ↥𝔥) : A) - ((P (Y : ↥𝔥) : ↥𝔪) : A)
      set w := ((P (Y : ↥𝔥) : ↥𝔪) : A)
      have hz : z ∈ 𝔷 := hPz _
      have hYe : (((Y : ↥C) : ↥𝔥) : A) = z + w := by simp [z, w]
      have hYn : -(((Y : ↥C) : ↥𝔥) : A) = -w + -z := by rw [hYe]; abel
      have czw : Commute z w := hcen _ hz w (h (P (Y : ↥𝔥)).2)
      have czX : Commute z (expA F w * (X : A) * expA F (-w)) :=
        ((commute_expA_of_commute (F := F) czw).mul_right (hcen _ hz _ X.2)).mul_right
          (commute_expA_of_commute (F := F) czw.neg_right)
      have hc : Commute (expA F z) (expA F w * (X : A) * expA F (-w)) :=
        (commute_expA_of_commute (F := F) czX.symm).symm
      unfold orbitMap
      rw [hYe, hadd z ha3 w ha1 czw, ← hYe, hYn,
        hadd (-w) ha2 (-z) ha4 (czw.neg_left.neg_right.symm)]
      calc expA F z * expA F w * (X : A) * (expA F (-w) * expA F (-z))
          = expA F z * (expA F w * (X : A) * expA F (-w)) * expA F (-z) := by
            simp only [mul_assoc]
        _ = expA F w * (X : A) * expA F (-w) * (expA F z * expA F (-z)) := by
            rw [hc.eq]; simp only [mul_assoc]
        _ = expA F w * (X : A) * expA F (-w) := by rw [hinv z hi, mul_one]
    have hSm : MeasurableSet (φ '' S) := by
      rw [LinearEquiv.image_eq_preimage_symm]
      exact hS.preimage hφc'.measurable
    have hS'U : ∀ Y' ∈ φ '' S, ((Y' : ↥𝔪) : A) ∈ U' := by
      rintro _ ⟨Y, hY, rfl⟩
      rw [hφ]
      exact (hgood Y hY).1
    have key := hUS' (φ '' S) hSm hS'U
    have himg : (fun Y : ↥C => orbitMap F (X : A) (((Y : ↥𝔥)) : A)) '' S =
        (fun Y' : ↥C' => orbitMap F ((X' : ↥𝔪) : A) ((Y' : ↥𝔪) : A)) '' (φ '' S) := by
      rw [Set.image_image]
      refine Set.image_congr fun Y hY => ?_
      rw [horb Y hY, hφ]
    rw [hmap, himg, show ι ⁻¹' (Subtype.val ⁻¹' ((fun Y' : ↥C' =>
        orbitMap F ((X' : ↥𝔪) : A) ((Y' : ↥𝔪) : A)) '' (φ '' S))) = Subtype.val ⁻¹'
        ((fun Y' : ↥C' => orbitMap F ((X' : ↥𝔪) : A) ((Y' : ↥𝔪) : A)) '' (φ '' S)) from rfl,
      key, hsd]
    let em := (⟨φ.toEquiv, hφc, hφc'⟩ : ↥C ≃ₜ ↥C').toMeasurableEquiv
    have hem : (em : ↥C → ↥C') = φ := rfl
    rw [← hem, em.map_apply, hem]
    congr 1
    exact Set.preimage_image_eq _ φ.injective

/-- **Orbit measures across a central orthogonal summand** (`𝔷` central in the ambient algebra;
`isOrbitMeasure_map_of_central_in`). -/
theorem isOrbitMeasure_map_of_central (ψ : NontrivialAddChar F)
    (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule) (hdisj : Disjoint 𝔷 𝔪.toSubmodule)
    (hcen : ∀ Z ∈ 𝔷, ∀ a : A, Commute Z a) (horth : ∀ Z ∈ 𝔷, ∀ Y ∈ 𝔪, b Z Y = 0)
    (hG𝔪 : ∀ g ∈ G, ∀ Y ∈ 𝔪, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔪) (h : 𝔪 ≤ 𝔥)
    {O' : NilOrbit G 𝔪} {O : NilOrbit G 𝔥}
    (hOO' : (Subtype.val '' nilOrbitSet O : Set A) = Subtype.val '' nilOrbitSet O')
    {μ : Measure ↥𝔪} (hμ : IsOrbitMeasure G 𝔪 b ψ O' μ) :
    IsOrbitMeasure G 𝔥 b ψ O (μ.map fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥)) :=
  isOrbitMeasure_map_of_central_in ψ hsum hdisj (fun Z hZ a _ => hcen Z hZ a) horth hG𝔪 h hOO' hμ

end OrbitMeasure

/-! ## `ĵ` across a central orthogonal summand -/

section JHat

/-- A function of the second coordinate only is locally integrable for a product with a locally
finite first factor. -/
theorem locallyIntegrable_comp_snd {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsLocallyFiniteMeasure μ] [SFinite μ] [SFinite ν] {g : Y → ℂ} (hg : LocallyIntegrable g ν) :
    LocallyIntegrable (fun p : X × Y => g p.2) (μ.prod ν) := by
  intro p
  obtain ⟨U, hU, hUint⟩ := hg p.2
  obtain ⟨V, hV, hVfin⟩ := μ.finiteAt_nhds p.1
  refine ⟨V ×ˢ U, prod_mem_nhds hV hU, ?_⟩
  haveI : IsFiniteMeasure (μ.restrict V) := isFiniteMeasure_restrict.mpr hVfin.ne
  unfold IntegrableOn
  rw [← Measure.prod_restrict]
  exact Integrable.comp_snd hUint (μ.restrict V)

variable [PAdicField F] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
  {G : Subgroup Aˣ} {𝔥 𝔪 : LieSubalgebra F A} {𝔷 : Submodule F A} {b : LinearMap.BilinForm F A}

/-- **`ĵ` across a central orthogonal summand, at the level of the defining property.**  Let
`𝔥 = 𝔷 ⊕ 𝔪` (`Φ : 𝔷 × 𝔪 ≃ 𝔥`, `(z, m) ↦ z + m`) with `𝔷` semisimple and commuting
with `𝔥`,
`b(𝔷, 𝔪) = 0`, `b` nondegenerate on `𝔥` and on `𝔪`, and let the orbit measure of `O` on `𝔥` be the
push-forward of that of `O'` on `𝔪`.  If `j'` represents `f' ↦ μ_{O'}(f̂')` on `𝔪` (`IsJHat`), then
`j' ∘ pr_𝔪` represents `f ↦ μ_O(f̂)` on `𝔥`.

The self-dual measure of `𝔥` is `κ · (λ × dY)` for a Haar measure `λ` on `𝔷`, `dY` the self-dual
measure of `𝔪` and some `κ > 0` (uniqueness of Haar measure); both sides of the defining identity
are linear in the measure of `𝔥`, so `κ` cancels.  On `𝔪 ⊇ supp μ_O`, `f̂ = κ f̂₁` with
`f₁(Y) = ∫_𝔷 f(z + Y) dz` (Fubini, `b(𝔷, 𝔪) = 0`), a test function on `𝔪`; and
`∫_𝔥 f · (j' ∘ pr_𝔪) = κ ∫_𝔪 f₁ j'`. -/
theorem isJHat_comp_of_central_in [PerfectField F] (ψ : NontrivialAddChar F) (h : 𝔪 ≤ 𝔥)
    (horth : ∀ Z ∈ 𝔷, ∀ Y ∈ 𝔪, b Z Y = 0) (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a)
    (hss : ∀ Z ∈ 𝔷, IsSS F Z)
    (hnd𝔥 : (restrictForm 𝔥 b).Nondegenerate) (hnd𝔪 : (restrictForm 𝔪 b).Nondegenerate)
    (Φ : (↥𝔷 × ↥𝔪) ≃ₗ[F] ↥𝔥) (hΦ : ∀ p, (Φ p : A) = (p.1 : A) + (p.2 : A))
    {O' : NilOrbit G 𝔪} {O : NilOrbit G 𝔥}
    (hμO : orbitMeasure G 𝔥 b ψ O =
      (orbitMeasure G 𝔪 b ψ O').map fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥))
    {j' : ↥𝔪 → ℂ} (hj' : IsJHat G 𝔪 b ψ O' j') :
    IsJHat G 𝔥 b ψ O (fun Y => j' (Φ.symm Y).2) := by
  -- instances
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalRing_of_moduleTopology F A
  haveI := isModuleTopology_lieSubalgebra 𝔥
  haveI := isModuleTopology_lieSubalgebra 𝔪
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔥
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔪
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔥
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔪
  haveI := submodule_isModuleTopology 𝔷
  haveI := submodule_isTopologicalAddGroup 𝔷
  obtain ⟨_, _, _, _, _⟩ := submodule_topology 𝔷
  letI : MeasurableSpace ↥𝔷 := borel ↥𝔷
  haveI : BorelSpace ↥𝔷 := ⟨rfl⟩
  have hsd𝔥 := isSelfDual_selfDualHaar_of_nondegenerate 𝔥 hnd𝔥 ψ
  have hsd𝔪 := isSelfDual_selfDualHaar_of_nondegenerate 𝔪 hnd𝔪 ψ
  haveI := hsd𝔥.1
  haveI := hsd𝔪.1
  set lam : Measure ↥𝔷 := Measure.addHaar
  -- `Φ` as a homeomorphism and a measurable equivalence
  have hΦc : Continuous Φ := IsModuleTopology.continuous_of_linearMap Φ.toLinearMap
  have hΦc' : Continuous Φ.symm := IsModuleTopology.continuous_of_linearMap Φ.symm.toLinearMap
  let eΦ : (↥𝔷 × ↥𝔪) ≃ₜ ↥𝔥 := ⟨Φ.toEquiv, hΦc, hΦc'⟩
  let mΦ := eΦ.toMeasurableEquiv
  have hmΦ : (mΦ : (↥𝔷 × ↥𝔪) → ↥𝔥) = Φ := rfl
  set ν : Measure ↥𝔥 := (lam.prod (selfDualHaar 𝔪 b ψ)).map mΦ
  haveI : (lam.prod (selfDualHaar 𝔪 b ψ)).IsAddHaarMeasure := inferInstance
  haveI : ν.IsAddHaarMeasure :=
    Φ.toAddEquiv.isAddHaarMeasure_map (lam.prod (selfDualHaar 𝔪 b ψ)) hΦc hΦc'
  have hκ := Measure.isAddLeftInvariant_eq_smul (selfDualHaar 𝔥 b ψ) ν
  set κ := Measure.addHaarScalarFactor (selfDualHaar 𝔥 b ψ) ν
  have hκ0 : κ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hκ
    exact (Measure.IsAddHaarMeasure.toIsOpenPosMeasure (μ := (selfDualHaar 𝔥 b ψ))).open_pos
        Set.univ isOpen_univ
      Set.univ_nonempty (by rw [hκ]; rfl)
  -- the projection and the regular sets
  set P : ↥𝔥 → ↥𝔪 := fun Y => (Φ.symm Y).2 with hPdef
  have hPc : Continuous P := continuous_snd.comp hΦc'
  have hdecomp : ∀ Y : ↥𝔥, (Y : A) = ((Φ.symm Y).1 : A) + ((Φ.symm Y).2 : A) := fun Y => by
    rw [← hΦ, LinearEquiv.apply_symm_apply]
  have hreg : ∀ Y : ↥𝔥, IsRegularSS 𝔥 (Y : A) → IsRegularSS 𝔪 ((P Y : ↥𝔪) : A) := fun Y hY => by
    have hz := (Φ.symm Y).1.2
    refine isRegularSS_of_central_add_in h (hcen _ hz) (hcen _ hz _ (h (Φ.symm Y).2.2))
      (hss _ (neg_mem hz)) ?_
    rw [← hdecomp]; exact hY
  -- the composite as a function on the product
  have hcomp : (fun Y => j' (Φ.symm Y).2) ∘ mΦ = fun p : ↥𝔷 × ↥𝔪 => j' p.2 := by
    funext p; simp [hmΦ]
  have hloc : LocallyIntegrable (fun p : ↥𝔷 × ↥𝔪 => j' p.2) (lam.prod (selfDualHaar 𝔪 b ψ)) :=
    locallyIntegrable_comp_snd hj'.2.1
  have hlocν : LocallyIntegrable (fun Y => j' (Φ.symm Y).2) ν := by
    rw [show ν = (lam.prod (selfDualHaar 𝔪 b ψ)).map eΦ from rfl, locallyIntegrable_map_homeomorph]
    have e : ((fun Y => j' (Φ.symm Y).2) ∘ ⇑eΦ) = fun p => j' p.2 := by
      funext p
      show j' (Φ.symm (Φ p)).2 = _
      rw [Φ.symm_apply_apply]
    rw [e]
    exact hloc
  refine ⟨hj'.1.comp hPc.continuousOn fun Y hY => hreg Y hY, ?_, fun f hf => ?_⟩
  · rw [hκ, locallyIntegrable_nnreal_smul_iff hκ0]
    exact hlocν
  -- the test function `f₁` on `𝔪`
  set g : ↥𝔷 × ↥𝔪 → ℂ := fun p => f (Φ p) with hgdef
  have hg : IsTestFn g := ⟨hf.1.comp_continuous hΦc, hf.2.comp_homeomorph eΦ⟩
  set f₁ : ↥𝔪 → ℂ := fun w => ∫ z, g (z, w) ∂lam with hf₁def
  have hf₁ : IsTestFn f₁ := by
    refine ⟨?_, ?_⟩
    · have hev := TauCeti.eventually_forall_apply_addAct_eq_of_hasCompactSupport (G := ↥𝔪)
        hg.1 hg.2 (act := fun p v => (p.1, p.2 + v)) (by fun_prop) (fun p => by simp)
        (fun p v => by simp)
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
      have ht : Tendsto (fun w' : ↥𝔪 => w' - w) (𝓝 w) (𝓝 0) :=
        (continuous_id.sub continuous_const).tendsto' w 0 (sub_self w)
      filter_upwards [ht hev] with w' hw'
      simp only [hf₁def]
      congr 1
      funext z
      have := hw' (z, w)
      simpa using this
    · refine HasCompactSupport.intro (hg.2.isCompact.image continuous_snd) fun w hw => ?_
      simp only [hf₁def]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      exact image_eq_zero_of_notMem_tsupport fun hz => hw ⟨(z, w), hz, rfl⟩
  -- integrability on the product
  have hψc : ∀ Y' : ↥𝔪, Continuous fun p : ↥𝔷 × ↥𝔪 =>
      (ψ (b ((p.1 : A) + (p.2 : A)) (Y' : A)) : ℂ) := by
    intro Y'
    have hb : Continuous fun a : A => b a (Y' : A) :=
      IsModuleTopology.continuous_of_linearMap (b.flip (Y' : A))
    exact (continuous_subtypeVal.comp ψ.continuous).comp
      (hb.comp ((continuous_subtypeVal.comp continuous_fst).add
        (continuous_subtypeVal.comp continuous_snd)))
  have hint1 : ∀ Y' : ↥𝔪, Integrable (fun p : ↥𝔷 × ↥𝔪 =>
      g p * (ψ (b ((p.1 : A) + (p.2 : A)) (Y' : A)) : ℂ)) (lam.prod (selfDualHaar 𝔪 b ψ)) := fun Y'
          =>
    (hg.1.continuous.mul (hψc Y')).integrable_of_hasCompactSupport (hg.2.mul_right)
  have hint2 : Integrable (fun p : ↥𝔷 × ↥𝔪 => g p * j' p.2) (lam.prod (selfDualHaar 𝔪 b ψ)) := by
    simpa [smul_eq_mul] using hloc.integrable_smul_left_of_hasCompactSupport hg.1.continuous hg.2
  -- the Fourier transform on `𝔪`
  have hfour : ∀ Y' : ↥𝔪, fourierLie 𝔥 b ψ f ⟨Y', h Y'.2⟩ = (κ : ℂ) * fourierLie 𝔪 b ψ f₁ Y' := by
    intro Y'
    unfold fourierLie fourierWRT
    change ∫ W, f W * ψ (restrictForm 𝔥 b W ⟨Y', h Y'.2⟩) ∂(selfDualHaar 𝔥 b ψ) = _
    rw [hκ, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
      integral_map_equiv mΦ]
    congr 1
    have e : ∀ x : ↥𝔷 × ↥𝔪, f (mΦ x) * ψ (restrictForm 𝔥 b (mΦ x) ⟨Y', h Y'.2⟩) =
        g x * (ψ (b ((x.1 : A) + (x.2 : A)) (Y' : A)) : ℂ) := fun x => by
      show f (Φ x) * ψ (b ((Φ x : ↥𝔥) : A) (Y' : A)) = _
      rw [hΦ]
    rw [integral_congr_ae (Eventually.of_forall e), integral_prod_symm _ (hint1 Y')]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show g (z, w) * ψ (b ((z : A) + (w : A)) (Y' : A)) = g (z, w) * ψ (b (w : A) (Y' : A))
    rw [map_add, LinearMap.add_apply, horth _ z.2 _ Y'.2, zero_add]
  set μO' := orbitMeasure G 𝔪 b ψ O'
  have hemb := measurableEmbedding_inclusion (F := F) h
  rw [hμO, hemb.integral_map]
  simp_rw [hfour]
  rw [integral_const_mul, hj'.2.2 f₁ hf₁, hκ, integral_smul_nnreal_measure, NNReal.smul_def,
    Complex.real_smul, integral_map_equiv mΦ]
  congr 1
  rw [integral_prod_symm _ (by simpa [hcomp, hmΦ, hgdef] using hint2)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [hf₁def, hmΦ, LinearEquiv.symm_apply_apply]
  rw [← integral_mul_const]

/-- `isJHat_comp_of_central_in` with `𝔷` central in the ambient algebra. -/
theorem isJHat_comp_of_central [PerfectField F] (ψ : NontrivialAddChar F) (h : 𝔪 ≤ 𝔥)
    (horth : ∀ Z ∈ 𝔷, ∀ Y ∈ 𝔪, b Z Y = 0) (hcen : ∀ Z ∈ 𝔷, ∀ a : A, Commute Z a)
    (hss : ∀ Z ∈ 𝔷, IsSS F Z)
    (hnd𝔥 : (restrictForm 𝔥 b).Nondegenerate) (hnd𝔪 : (restrictForm 𝔪 b).Nondegenerate)
    (Φ : (↥𝔷 × ↥𝔪) ≃ₗ[F] ↥𝔥) (hΦ : ∀ p, (Φ p : A) = (p.1 : A) + (p.2 : A))
    {O' : NilOrbit G 𝔪} {O : NilOrbit G 𝔥}
    (hμO : orbitMeasure G 𝔥 b ψ O =
      (orbitMeasure G 𝔪 b ψ O').map fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥))
    {j' : ↥𝔪 → ℂ} (hj' : IsJHat G 𝔪 b ψ O' j') :
    IsJHat G 𝔥 b ψ O (fun Y => j' (Φ.symm Y).2) :=
  isJHat_comp_of_central_in ψ h horth (fun Z hZ a _ => hcen Z hZ a) hss hnd𝔥 hnd𝔪 Φ hΦ hμO hj'

/-- **`ĵ(O, z + Y₀) = ĵ(O', Y₀)` across a central orthogonal summand** (Thesis §12.4; Waldspurger
2010 §3.1).  Let `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` semisimple and commuting with `𝔥`, `b(𝔷, 𝔪) = 0`, `b`
nondegenerate on `𝔥` and `𝔪`, `G` preserving `𝔪`, orbit measures on `𝔥` unique and the regular
set of `𝔥` open, and let the orbits `O' ⊆ 𝔪`, `O ⊆ 𝔥` be the same set.  If the orbit measure
of `O'` and a function representing its Fourier transform exist (`IsOrbitMeasure`, `IsJHat`), then
`ĵ_𝔥(O, z + Y₀) = ĵ_𝔪(O', Y₀)` for `z ∈ 𝔷`, `Y₀ ∈ 𝔪` with `z + Y₀` regular semisimple in `𝔥`.

Both `ĵ` and the orbit measures are defined by choice; the defining properties are transported
(`isOrbitMeasure_map_of_central`, `isJHat_comp_of_central`) and the choices on `𝔥` are then pinned
down by uniqueness (of orbit measures, and of `ĵ` on the open regular set, `eqOn_of_isJHat`). -/
theorem jHat_eq_of_central_in [PerfectField F] (ψ : NontrivialAddChar F)
    (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule) (hdisj : Disjoint 𝔷 𝔪.toSubmodule)
    (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a) (hss : ∀ Z ∈ 𝔷, IsSS F Z)
    (horth : ∀ Z ∈ 𝔷, ∀ Y ∈ 𝔪, b Z Y = 0)
    (hnd𝔥 : (restrictForm 𝔥 b).Nondegenerate) (hnd𝔪 : (restrictForm 𝔪 b).Nondegenerate)
    (hG𝔪 : ∀ g ∈ G, ∀ Y ∈ 𝔪, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔪)
    (huniq : ∀ (O : NilOrbit G 𝔥) (μ ν : Measure ↥𝔥), IsOrbitMeasure G 𝔥 b ψ O μ →
      IsOrbitMeasure G 𝔥 b ψ O ν → μ = ν)
    (hopen : IsOpen {Y : ↥𝔥 | IsRegularSS 𝔥 (Y : A)})
    {O' : NilOrbit G 𝔪} {O : NilOrbit G 𝔥}
    (hOO' : (Subtype.val '' nilOrbitSet O : Set A) = Subtype.val '' nilOrbitSet O')
    (hμ' : ∃ μ, IsOrbitMeasure G 𝔪 b ψ O' μ) (hj' : ∃ j, IsJHat G 𝔪 b ψ O' j)
    {Z Y₀ : A} (hZ : Z ∈ 𝔷) (hY₀ : Y₀ ∈ 𝔪) (hreg : IsRegularSS 𝔥 (Z + Y₀)) :
    jHat G 𝔥 b ψ O (Z + Y₀) = jHat G 𝔪 b ψ O' Y₀ := by
  haveI := t2Space_of_moduleTopology F A
  haveI := isModuleTopology_lieSubalgebra 𝔥
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔥
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔥
  have h : 𝔪 ≤ 𝔥 := fun m hm => by
    have : m ∈ 𝔥.toSubmodule := by rw [hsum]; exact Submodule.mem_sup_right hm
    exact this
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_of_isCompl hsum hdisj
  -- the orbit measures
  have hμO : orbitMeasure G 𝔥 b ψ O =
      (orbitMeasure G 𝔪 b ψ O').map fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥) := by
    have hspec : IsOrbitMeasure G 𝔪 b ψ O' (orbitMeasure G 𝔪 b ψ O') := by
      unfold orbitMeasure; rw [dite_eq_left hμ']; exact hμ'.choose_spec
    have hmap := isOrbitMeasure_map_of_central_in ψ hsum hdisj hcen horth hG𝔪 h hOO' hspec
    have hex : ∃ μ, IsOrbitMeasure G 𝔥 b ψ O μ := ⟨_, hmap⟩
    refine huniq O _ _ ?_ hmap
    unfold orbitMeasure; rw [dite_eq_left hex]; exact hex.choose_spec
  -- the functions `ĵ`
  have hJ := isJHat_comp_of_central_in ψ h horth hcen hss hnd𝔥 hnd𝔪 Φ hΦ hμO hj'.choose_spec
  have hex : ∃ j, IsJHat G 𝔥 b ψ O j := ⟨_, hJ⟩
  have hZY : Z + Y₀ ∈ 𝔥 := 𝔥.add_mem (by
    have : Z ∈ 𝔥.toSubmodule := by rw [hsum]; exact Submodule.mem_sup_left hZ
    exact this) (h hY₀)
  have hμ := isSelfDual_selfDualHaar_of_nondegenerate 𝔥 hnd𝔥 ψ
  haveI := hμ.1
  have heq := eqOn_of_isJHat hμ hex.choose_spec hJ hopen le_rfl
    (show (⟨Z + Y₀, hZY⟩ : ↥𝔥) ∈ {Y : ↥𝔥 | IsRegularSS 𝔥 (Y : A)} from hreg)
  have hP : Φ.symm ⟨Z + Y₀, hZY⟩ = (⟨Z, hZ⟩, ⟨Y₀, hY₀⟩) := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by rw [hΦ])
  simp only [jHat, hex, hj', hZY, hY₀, ↓reduceDIte]
  rw [heq]
  simp only [hP]

/-- **`ĵ(O, z + Y₀) = ĵ(O', Y₀)`** with `𝔷` central in the ambient algebra
(`jHat_eq_of_central_in`). -/
theorem jHat_eq_of_central [PerfectField F] (ψ : NontrivialAddChar F)
    (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule) (hdisj : Disjoint 𝔷 𝔪.toSubmodule)
    (hcen : ∀ Z ∈ 𝔷, ∀ a : A, Commute Z a) (hss : ∀ Z ∈ 𝔷, IsSS F Z)
    (horth : ∀ Z ∈ 𝔷, ∀ Y ∈ 𝔪, b Z Y = 0)
    (hnd𝔥 : (restrictForm 𝔥 b).Nondegenerate) (hnd𝔪 : (restrictForm 𝔪 b).Nondegenerate)
    (hG𝔪 : ∀ g ∈ G, ∀ Y ∈ 𝔪, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔪)
    (huniq : ∀ (O : NilOrbit G 𝔥) (μ ν : Measure ↥𝔥), IsOrbitMeasure G 𝔥 b ψ O μ →
      IsOrbitMeasure G 𝔥 b ψ O ν → μ = ν)
    (hopen : IsOpen {Y : ↥𝔥 | IsRegularSS 𝔥 (Y : A)})
    {O' : NilOrbit G 𝔪} {O : NilOrbit G 𝔥}
    (hOO' : (Subtype.val '' nilOrbitSet O : Set A) = Subtype.val '' nilOrbitSet O')
    (hμ' : ∃ μ, IsOrbitMeasure G 𝔪 b ψ O' μ) (hj' : ∃ j, IsJHat G 𝔪 b ψ O' j)
    {Z Y₀ : A} (hZ : Z ∈ 𝔷) (hY₀ : Y₀ ∈ 𝔪) (hreg : IsRegularSS 𝔥 (Z + Y₀)) :
    jHat G 𝔥 b ψ O (Z + Y₀) = jHat G 𝔪 b ψ O' Y₀ :=
  jHat_eq_of_central_in ψ hsum hdisj (fun Z hZ a _ => hcen Z hZ a) hss horth hnd𝔥 hnd𝔪 hG𝔪 huniq
    hopen hOO' hμ' hj' hZ hY₀ hreg

/-- **`ĵ(O, ·)` vanishes on the regular set when it is not genuinely defined**: if there is no
orbit measure or no function representing its Fourier transform, `ĵ(O, ·) = 0` at every regular
semisimple point (by definition in the second case; in the first, the orbit measure is `0`, so `0`
represents it, and representatives agree on the open regular set, `eqOn_of_isJHat`). -/
theorem jHat_eq_zero_of_not_exists {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} (ψ : NontrivialAddChar F) {O : NilOrbit G 𝔤}
    (hnd : (restrictForm 𝔤 b).Nondegenerate) (hopen : IsOpen {Y : ↥𝔤 | IsRegularSS 𝔤 (Y : A)})
    (hbad : ¬ ((∃ μ, IsOrbitMeasure G 𝔤 b ψ O μ) ∧ ∃ j, IsJHat G 𝔤 b ψ O j))
    {Y : A} (hY : Y ∈ 𝔤) (hreg : IsRegularSS 𝔤 Y) : jHat G 𝔤 b ψ O Y = 0 := by
  haveI := t2Space_of_moduleTopology F A
  haveI := isModuleTopology_lieSubalgebra 𝔤
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔤
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔤
  by_cases hj : ∃ j, IsJHat G 𝔤 b ψ O j
  swap
  · simp [jHat, hj]
  have hμ : ¬ ∃ μ, IsOrbitMeasure G 𝔤 b ψ O μ := fun h => hbad ⟨h, hj⟩
  have h0 : orbitMeasure G 𝔤 b ψ O = 0 := by simp [orbitMeasure, hμ]
  have hz : IsJHat G 𝔤 b ψ O 0 := ⟨continuousOn_const, locallyIntegrable_zero, fun f _ => by
    simp [h0]⟩
  have hsd := isSelfDual_selfDualHaar_of_nondegenerate 𝔤 hnd ψ
  haveI := hsd.1
  have heq := eqOn_of_isJHat hsd hj.choose_spec hz hopen le_rfl
    (show (⟨Y, hY⟩ : ↥𝔤) ∈ {Z : ↥𝔤 | IsRegularSS 𝔤 (Z : A)} from hreg)
  simp only [jHat, hj, hY, ↓reduceDIte]
  exact heq

end JHat

end GSpinGGP
