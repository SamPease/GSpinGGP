/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.W1Lie
import GSpinGGP.GGP.RegularNilpotentConverse

/-!
# The regular nilpotent orbit of `so(V)` in odd dimension

For a Luo datum `L` (`V = W ⊕ D ⊕ Z` nondegenerate) and `X = 0`:

* `finrank_lieCentralizer_soV_zero`: `dim so(V)_{0,N} = dim so(V)_N` (`soCent`);
* `lieRank_lieCentralizer_soV_zero`: `rank so(V) = ⌊dim V/2⌋`;
* `nilReg_soV_subsingleton`: when `dim V` is odd, `so(V)` has at most one regular nilpotent
  `SO(V)(F)`-orbit (a regular nilpotent element is a single Jordan block, and two such are
  `SO(V)(F)`-conjugate, `exists_isometry_conj_of_finrank_soCent_eq`);
* `orbitG_zero_eq`: hence the orbit `orbitG 0` is the regular nilpotent orbit, whichever was
  chosen.
-/

noncomputable section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

theorem mem_soV_iff {Y : L.EndV} :
    Y ∈ L.soV ↔ ∀ u w, bform L.QV (L.asV Y u) w = -bform L.QV u (L.asV Y w) := by
  change L.asV Y ∈ (bform L.QV).skewAdjointSubmodule ↔ _
  rw [LinearMap.mem_skewAdjointSubmodule]
  exact ⟨fun h u w => (h u w).trans (by rw [Pi.neg_apply, map_neg]),
    fun h u w => (h u w).trans (by rw [Pi.neg_apply, map_neg])⟩

/-- `End V` (the type synonym) as `Module.End F V`. -/
def asVEquiv : L.EndV ≃ₗ[F] Module.End F L.V where
  toFun := L.asV
  invFun := L.ofV
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `so(V)_{0, N} = so(V)_N` as subspaces of `End V`. -/
theorem lieCentralizer_soV_zero_eq {X : L.EndV} (hX : X = 0) (N : L.EndV) :
    (lieCentralizer (lieCentralizer L.soV X) N).toSubmodule.map L.asVEquiv.toLinearMap =
      soCent L.QV (L.asV N) := by
  subst hX
  ext M
  rw [Submodule.mem_map_equiv, LieSubalgebra.mem_toSubmodule, mem_lieCentralizer,
    mem_lieCentralizer, mem_soCent, mem_soV_iff]
  change ((∀ u w, bform L.QV (M u) w = -bform L.QV u (M w)) ∧ _) ∧ L.asV N * M = M * L.asV N ↔ _
  simp only [mul_zero, zero_mul, and_true]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩

theorem finrank_lieCentralizer_soV_zero {X : L.EndV} (hX : X = 0) (N : L.EndV) :
    finrank F ↥(lieCentralizer (lieCentralizer L.soV X) N) =
      finrank F ↥(soCent L.QV (L.asV N)) := by
  rw [← L.lieCentralizer_soV_zero_eq hX N, LinearEquiv.finrank_map_eq]
  rfl

/-- `rank so(V) = ⌊dim V/2⌋`. -/
theorem lieRank_lieCentralizer_soV_zero {X : L.EndV} (hX : X = 0) :
    lieRank (lieCentralizer L.soV X) = finrank F L.V / 2 := by
  have hskew : ∀ Y : ↥(lieCentralizer L.soV X), ∀ u w,
      bform L.QV (L.asV (Y : L.EndV) u) w = -bform L.QV u (L.asV (Y : L.EndV) w) :=
    fun Y => (L.mem_soV_iff).mp (mem_lieCentralizer.mp Y.property).1
  apply le_antisymm
  · obtain ⟨Z, hZ, hZle⟩ := exists_skew_finrank_soCent_le _ L.QV rfl L.isNondeg_QV
    have hZm : L.ofV Z ∈ lieCentralizer L.soV X := by
      subst hX
      refine mem_lieCentralizer.mpr ⟨(L.mem_soV_iff).mpr (mem_soCent.mp hZ).1, ?_⟩
      rw [zero_mul, mul_zero]
    calc lieRank (lieCentralizer L.soV X)
        ≤ finrank F ↥(lieCentralizer (lieCentralizer L.soV X)
            ((⟨L.ofV Z, hZm⟩ : ↥(lieCentralizer L.soV X)) : L.EndV)) :=
          ciInf_le (OrderBot.bddBelow _) _
      _ = finrank F ↥(soCent L.QV Z) := L.finrank_lieCentralizer_soV_zero hX _
      _ ≤ _ := hZle
  · refine le_ciInf fun Y => ?_
    rw [L.finrank_lieCentralizer_soV_zero hX]
    exact le_finrank_soCent L.isNondeg_QV (hskew Y)

/-- `dim so(⊤)_{N|⊤} = dim so(V)_N`. -/
private theorem finrank_soCent_top {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {Q : QuadraticForm F U} (N : Module.End F U)
    (hNU : ∀ u ∈ (⊤ : Submodule F U), N u ∈ (⊤ : Submodule F U)) :
    finrank F ↥(soCent (Q.comp (⊤ : Submodule F U).subtype) (N.restrict hNU)) =
      finrank F ↥(soCent Q N) := by
  have horth : ∀ u ∈ (⊤ : Submodule F U), ∀ w ∈ (⊥ : Submodule F U), bform Q u w = 0 :=
    fun u _ w hw => by rw [(Submodule.mem_bot F).mp hw, map_zero]
  have h := finrank_soCent_eq_add horth isCompl_top_bot (X := N) (fun u _ => trivial)
    (fun u hu => by rw [(Submodule.mem_bot F).mp hu, map_zero]; exact zero_mem _)
    (fun _ _ u _ => trivial)
    (fun M _ u hu => by rw [(Submodule.mem_bot F).mp hu, map_zero]; exact zero_mem _)
  have h0 : finrank F ↥(soCent (Q.comp (⊥ : Submodule F U).subtype)
      (N.restrict (fun u hu => by rw [(Submodule.mem_bot F).mp hu, map_zero]; exact zero_mem _ :
        ∀ u ∈ (⊥ : Submodule F U), N u ∈ (⊥ : Submodule F U)))) = 0 :=
    finrank_zero_of_subsingleton
  rw [h, h0, add_zero]

/-- **At most one regular nilpotent `SO(V)(F)`-orbit in `so(V)` when `dim V` is odd.** -/
theorem nilReg_soV_subsingleton (hodd : Odd (finrank F L.V)) {X : L.EndV} (hX : X = 0) :
    (NilReg (lieGrpCentralizer L.SOV X) (lieCentralizer L.soV X)).Subsingleton := by
  intro O₁ h₁ O₂ h₂
  have hdim : ∀ {N : L.EndV}, IsRegularNil (lieCentralizer L.soV X) N →
      finrank F ↥(soCent (L.QV.comp (⊤ : Submodule F L.V).subtype)
        ((L.asV N).restrict (fun u _ => trivial : ∀ u ∈ (⊤ : Submodule F L.V),
          L.asV N u ∈ (⊤ : Submodule F L.V)))) = finrank F ↥(⊤ : Submodule F L.V) / 2 := by
    intro N hN
    refine (finrank_soCent_top _ _).trans ?_
    rw [finrank_top, ← L.lieRank_lieCentralizer_soV_zero hX, ← hN.2.2]
    exact (L.finrank_lieCentralizer_soV_zero hX N).symm
  have hskew : ∀ {N : L.EndV}, IsRegularNil (lieCentralizer L.soV X) N →
      ∀ u w, bform L.QV (L.asV N u) w = -bform L.QV u (L.asV N w) :=
    fun hN => (L.mem_soV_iff).mp (mem_lieCentralizer.mp hN.1).1
  have hc : IsCompl (⊤ : Submodule F L.V) ((bform L.QV).orthogonal ⊤) := by
    rw [LinearMap.BilinForm.orthogonal_top_eq_bot L.isNondeg_QV]
    exact isCompl_top_bot
  obtain ⟨g, hdet, -, hconj⟩ := exists_isometry_conj_of_finrank_soCent_eq L.isNondeg_QV hc
    one_ne_zero (hskew h₁) (hskew h₂) h₁.2.1 h₂.2.1 (fun _ _ => trivial) (fun _ _ => trivial)
    (hdim h₁) (hdim h₂) (fun he => absurd (finrank_top F L.V ▸ he)
      (Nat.not_even_iff_odd.mpr hodd))
  set u : L.EndVˣ := (LinearMap.GeneralLinearGroup.generalLinearEquiv F L.V).symm g.toLinearEquiv
  have huSO : u ∈ L.SOV := by
    change LinearMap.GeneralLinearGroup.generalLinearEquiv F L.V u ∈ SOGrp L.QV
    rw [MulEquiv.apply_symm_apply]
    exact ⟨fun v => g.map_app v, hdet⟩
  have hmul : (u : L.EndV) * (Quotient.out O₁).val = (Quotient.out O₂).val * u := by
    refine LinearMap.ext fun v => ?_
    change (g.toLinearEquiv : Module.End F L.V) (L.asV (Quotient.out O₁).val v) =
      L.asV (Quotient.out O₂).val ((g.toLinearEquiv : Module.End F L.V) v)
    exact hconj v trivial
  rw [← Quotient.out_eq O₁, ← Quotient.out_eq O₂]
  refine Quotient.sound ⟨u, ⟨huSO, by rw [hX, mul_zero, zero_mul]⟩, ?_⟩
  rw [hmul, mul_assoc, Units.mul_inv, mul_one]

/-- **`orbitG 0` is the regular nilpotent orbit** when `dim V` is odd. -/
theorem orbitG_zero_eq (hodd : Odd (finrank F L.V))
    {O : NilOrbit (lieGrpCentralizer L.SOV (L.extLie 0)) (lieCentralizer L.soV (L.extLie 0))}
    (hO : O ∈ NilReg (lieGrpCentralizer L.SOV (L.extLie 0)) (lieCentralizer L.soV (L.extLie 0))) :
    L.orbitG 0 = O := by
  classical
  have hspec : ∀ N : L.EndV, L.SpecG 0 N := fun N => by
    unfold SpecG
    split_ifs with h
    exact absurd h.1 (Nat.not_even_iff_odd.mpr hodd)
  have h : ∃ O ∈ NilReg (lieGrpCentralizer L.SOV (L.extLie 0 : L.EndV))
      (lieCentralizer L.soV (L.extLie 0)), ∃ N ∈ nilOrbitSet O, L.SpecG 0 (N : L.EndV) := by
    refine ⟨O, hO, ⟨(Quotient.out O).val, (Quotient.out O).property.1⟩, ?_, hspec _⟩
    exact ⟨(Quotient.out O).property.2, Quotient.out_eq O⟩
  unfold orbitG
  exact (dite_eq_left h).trans (L.nilReg_soV_subsingleton hodd (map_zero _) h.choose_spec.1 hO)

end LuoDatum

end GSpinGGP
