/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LieIdealSum
import GSpinGGP.TraceFormula.LieAlgebra
import GSpinGGP.GGP.RegularNilpotentConverse
import GSpinGGP.GGP.CentralizerRank

/-!
# The two factors of `𝔤⁰ = so(W) ⊕ so(V)`

`𝔤⁰ = so(W) × so(V) ⊆ C(W) × C(V)` (Thesis §5.2) is the sum of the ideals `so(W) × 0`
(`GGPData.lieSoW`) and `0 × so(V)` (`GGPData.lieSoV`), which annihilate each other in
`C(W) × C(V)`, and `G = GSpin(W) × GSpin(V)` acts on them independently
(`GGPData.isIdealSum_lieSoW_lieSoV`). Exactly one of `W`, `V` has odd dimension; `lieOdd` and
`lieEven` are the corresponding factors.

* `lieGrpCentralizer_zero_eq`: `Z_G(0) = G`;
* `exists_gspin_conj_of_finrank_lieCentralizer_soSub_eq`: for `dim V` odd, two regular nilpotent
  elements of `so(V)` are conjugate under `GSpin(V)(F)` (one Jordan block, chain-basis Gram
  determinant, and `GSpin(V)(F) → SO(V)(F)` onto);
* `GGPData.lieRank_lieSoW`, `GGPData.lieRank_lieSoV`: `rank so(U) = ⌊dim U/2⌋`;
* `GGPData.nilReg_lieOdd_subsingleton`: the odd factor has at most one regular nilpotent
  `G(F)`-orbit.
-/

noncomputable section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

/-- `Z_G(0) = G` (alias for `lieGrpCentralizer_zero`). -/
theorem lieGrpCentralizer_zero_eq {A : Type*} [Ring A] (G : Subgroup Aˣ) :
    lieGrpCentralizer G (0 : A) = G :=
  lieGrpCentralizer_zero G

section OddRegular

/-- `dim so(V)_{adV N} = dim so_Cliff(V)_N` for `N ∈ so_Cliff(V)`
(`finrank_lieCentralizer_lieCentralizer_soSub` at `X = 0`). -/
theorem finrank_soCent_adV_eq_finrank_lieCentralizer_soSub {F : Type*} [Field F] [Invertible (2 : F)]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V}
    (hQ : IsNondeg Q) {N : CliffordAlgebra Q} (hN : N ∈ soSub Q) :
    finrank F ↥(soCent Q (adV Q N)) = finrank F ↥(lieCentralizer (soSub Q) N) := by
  have h := finrank_lieCentralizer_lieCentralizer_soSub hQ (zero_mem (soSub Q)) hN
  rw [lieCentralizer_zero] at h
  rw [h, inf_eq_right.mpr]
  intro M hM
  rw [mem_soCent] at hM ⊢
  exact ⟨hM.1, by rw [map_zero, mul_zero, zero_mul]⟩

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]
  {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Two regular nilpotent elements of `so(V)`, `dim V` odd, are `GSpin(V)(F)`-conjugate**:
a nilpotent `N ∈ so(V)` with `dim so(V)_N = ⌊dim V/2⌋` is a single Jordan block, two such are
conjugate under `SO(V)(F)` (`exists_isometry_conj_of_finrank_soCent_eq`), and
`GSpin(V)(F) → SO(V)(F)` is onto (`gspin_specP_surjective_SO`). -/
theorem exists_gspin_conj_of_finrank_lieCentralizer_soSub_eq {Q : QuadraticForm F V}
    (hQ : IsNondeg Q) (hodd : Odd (finrank F V)) {N N' : CliffordAlgebra Q}
    (hN : N ∈ soSub Q) (hN' : N' ∈ soSub Q) (hn : IsNilpotent N) (hn' : IsNilpotent N')
    (hd : finrank F ↥(lieCentralizer (soSub Q) N) = finrank F V / 2)
    (hd' : finrank F ↥(lieCentralizer (soSub Q) N') = finrank F V / 2) :
    ∃ x : GSpin Q, ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * N *
      (((x : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = N' := by
  have hdim : ∀ {M : CliffordAlgebra Q}, M ∈ soSub Q →
      finrank F ↥(lieCentralizer (soSub Q) M) = finrank F V / 2 →
      finrank F ↥(soCent (Q.comp (⊤ : Submodule F V).subtype)
        ((adV Q M).restrict (fun u _ => trivial : ∀ u ∈ (⊤ : Submodule F V),
          adV Q M u ∈ (⊤ : Submodule F V)))) = finrank F ↥(⊤ : Submodule F V) / 2 := by
    intro M hM hdM
    refine (finrank_soCent_top _ _).trans ?_
    rw [finrank_soCent_adV_eq_finrank_lieCentralizer_soSub hQ hM, hdM, finrank_top]
  have hc : IsCompl (⊤ : Submodule F V) ((bform Q).orthogonal ⊤) := by
    rw [LinearMap.BilinForm.orthogonal_top_eq_bot hQ]
    exact isCompl_top_bot
  obtain ⟨g, hdet, -, hconj⟩ := exists_isometry_conj_of_finrank_soCent_eq hQ hc one_ne_zero
    (bform_adV hN.1) (bform_adV hN'.1) (isNilpotent_adV hN.1 hn) (isNilpotent_adV hN'.1 hn')
    (fun _ _ => trivial) (fun _ _ => trivial) (hdim hN hd) (hdim hN' hd')
    (fun he => absurd (finrank_top F V ▸ he) (Nat.not_even_iff_odd.mpr hodd))
  obtain ⟨x, hx⟩ := gspin_specP_surjective_SO Q hQ g.toLinearEquiv (fun v => g.map_app v) hdet
  refine ⟨x, eq_of_mem_soSub_of_adV_eq hQ (conj_mem_soSub x hN) hN' (LinearMap.ext fun v => ?_)⟩
  rw [adV_conj x hN.1 v, map_inv, hx]
  have := hconj (g.toLinearEquiv.symm v) trivial
  simpa using this

end OddRegular

namespace GGPData

section LocalField

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

/-! ## The two factors -/

/-- `so(W) × 0 ⊆ C(W) × C(V)`, the factor `so(W)` of `𝔤⁰ = so(W) ⊕ so(V)` (Thesis §5.2). -/
def lieSoW : LieSubalgebra F d.ambient where
  carrier := {X | X.1 ∈ soSub d.QW ∧ X.2 = 0}
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨zero_mem _, rfl⟩
  smul_mem' := fun c _ ha => ⟨(soSub d.QW).smul_mem c ha.1, by simp [ha.2]⟩
  lie_mem' := fun {X Y} hX hY => ⟨by
      have := (soSub d.QW).lie_mem hX.1 hY.1
      simpa [Ring.lie_def] using this, by simp [Ring.lie_def, hX.2, hY.2]⟩

/-- `0 × so(V) ⊆ C(W) × C(V)`, the factor `so(V)` of `𝔤⁰ = so(W) ⊕ so(V)` (Thesis §5.2). -/
def lieSoV : LieSubalgebra F d.ambient where
  carrier := {X | X.1 = 0 ∧ X.2 ∈ soSub d.QV}
  add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], add_mem ha.2 hb.2⟩
  zero_mem' := ⟨rfl, zero_mem _⟩
  smul_mem' := fun c _ ha => ⟨by simp [ha.1], (soSub d.QV).smul_mem c ha.2⟩
  lie_mem' := fun {X Y} hX hY => ⟨by simp [Ring.lie_def, hX.1, hY.1], by
      have := (soSub d.QV).lie_mem hX.2 hY.2
      simpa [Ring.lie_def] using this⟩

theorem mem_lieSoW {X : d.ambient} : X ∈ d.lieSoW ↔ X.1 ∈ soSub d.QW ∧ X.2 = 0 := Iff.rfl

theorem mem_lieSoV {X : d.ambient} : X ∈ d.lieSoV ↔ X.1 = 0 ∧ X.2 ∈ soSub d.QV := Iff.rfl

/-- Conjugation by `g ∈ G` is componentwise conjugation by its two components. -/
theorem conj_eq_prod (g : ↥d.G) (Z : d.ambient) :
    ((g : d.ambientˣ) : d.ambient) * Z * (((g : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
      ((((d.fst g : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Z.1 *
          ((((d.fst g : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW),
        (((d.snd g : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * Z.2 *
          ((((d.snd g : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ)⁻¹ : (CliffordAlgebra d.QV)ˣ) :
            CliffordAlgebra d.QV)) := by
  conv_lhs => rw [← d.pair_fst_snd g]
  exact d.pair_conj _ _ Z

/-- `so(W) × 0` and `0 × so(V)` annihilate each other in `C(W) × C(V)`. -/
theorem mul_eq_zero_of_mem_lieSoW_of_mem_lieSoV {a c : d.ambient} (ha : a ∈ d.lieSoW)
    (hc : c ∈ d.lieSoV) : a * c = 0 ∧ c * a = 0 :=
  ⟨Prod.ext (by simp [hc.1]) (by simp [ha.2]), Prod.ext (by simp [hc.1]) (by simp [ha.2])⟩

/-- **`𝔤⁰ = so(W) × 0 ⊕ 0 × so(V)`**, a sum of two ideals annihilating each other in
`C(W) × C(V)`, on which `G = GSpin(W) × GSpin(V)` acts independently (Thesis §5.2). -/
theorem isIdealSum_lieSoW_lieSoV : IsIdealSum d.G d.lieZero d.lieSoW d.lieSoV :=
  IsIdealSum.of_mul_eq_zero
  (sum := by
    ext X
    change X ∈ d.lie0 ↔ _
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨(X.1, 0), ⟨h₁, rfl⟩, (0, X.2), ⟨rfl, h₂⟩, by simp⟩
    · rintro ⟨Y, ⟨h₁, e₁⟩, Z, ⟨e₂, h₂⟩, rfl⟩
      exact ⟨by simpa [e₂] using h₁, by simpa [e₁] using h₂⟩)
  (disj := by
    rw [Submodule.disjoint_def]
    rintro X ⟨-, e₂⟩ ⟨e₁, -⟩
    exact Prod.ext e₁ e₂)
  (mul₁₂ := fun _ ha _ hc => (d.mul_eq_zero_of_mem_lieSoW_of_mem_lieSoV ha hc).1)
  (mul₂₁ := fun _ ha _ hc => (d.mul_eq_zero_of_mem_lieSoW_of_mem_lieSoV ha hc).2)
  (conj₁ := fun g hg Y hY => by
    rw [d.conj_eq_prod ⟨g, hg⟩]
    exact ⟨conj_mem_soSub _ hY.1, by simp [hY.2]⟩)
  (conj₂ := fun g hg Y hY => by
    rw [d.conj_eq_prod ⟨g, hg⟩]
    exact ⟨by simp [hY.1], conj_mem_soSub _ hY.2⟩)
  (indep := fun g₁ hg₁ g₂ hg₂ => by
    refine ⟨((d.pair (d.fst ⟨g₁, hg₁⟩, d.snd ⟨g₂, hg₂⟩) : ↥d.G) : d.ambientˣ),
      (d.pair _).2, fun Y hY => ?_, fun Y hY => ?_⟩
    · rw [d.pair_conj, d.conj_eq_prod ⟨g₁, hg₁⟩]
      exact Prod.ext rfl (by simp [hY.2])
    · rw [d.pair_conj, d.conj_eq_prod ⟨g₂, hg₂⟩]
      exact Prod.ext (by simp [hY.1]) rfl)

open Classical in
/-- The factor of `𝔤⁰` of odd dimension: `so(W) × 0` if `dim W` is odd, `0 × so(V)` otherwise
(`dim V = dim W + 2r + 1`). -/
def lieOdd : LieSubalgebra F d.ambient := if Odd d.m then d.lieSoW else d.lieSoV

open Classical in
/-- The factor of `𝔤⁰` of even dimension: `0 × so(V)` if `dim W` is odd, `so(W) × 0`
otherwise. -/
def lieEven : LieSubalgebra F d.ambient := if Odd d.m then d.lieSoV else d.lieSoW

theorem lieOdd_of_odd (h : Odd d.m) : d.lieOdd = d.lieSoW := by
  classical exact ite_eq_left h

theorem lieOdd_of_not_odd (h : ¬ Odd d.m) : d.lieOdd = d.lieSoV := by
  classical exact ite_eq_right h

theorem lieEven_of_odd (h : Odd d.m) : d.lieEven = d.lieSoV := by
  classical exact ite_eq_left h

theorem lieEven_of_not_odd (h : ¬ Odd d.m) : d.lieEven = d.lieSoW := by
  classical exact ite_eq_right h

/-- `𝔤⁰ = 𝔪_even ⊕ 𝔪_odd`. -/
theorem isIdealSum_lieEven_lieOdd : IsIdealSum d.G d.lieZero d.lieEven d.lieOdd := by
  by_cases h : Odd d.m
  · rw [d.lieEven_of_odd h, d.lieOdd_of_odd h]
    exact d.isIdealSum_lieSoW_lieSoV.symm
  · rw [d.lieEven_of_not_odd h, d.lieOdd_of_not_odd h]
    exact d.isIdealSum_lieSoW_lieSoV

/-- `𝔤⁰_0 = 𝔪_even ⊕ 𝔪_odd` under `Z_G(0)`. -/
theorem isIdealSum_lieEven_lieOdd_zero :
    IsIdealSum (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) d.lieEven d.lieOdd := by
  rw [lieGrpCentralizer_zero_eq, lieCentralizer_zero]
  exact d.isIdealSum_lieEven_lieOdd

/-! ## Centralizers and rank in the factors -/

/-- `dim (so(W) × 0)_Y = dim so(W)_{Y₁}`. -/
theorem finrank_lieCentralizer_lieSoW {Y : d.ambient} (hY : Y ∈ d.lieSoW) :
    finrank F ↥(lieCentralizer d.lieSoW Y) = finrank F ↥(lieCentralizer (soSub d.QW) Y.1) := by
  refine LinearEquiv.finrank_eq
    { toFun := fun W => ⟨(W : d.ambient).1, mem_lieCentralizer.mpr
        ⟨(mem_lieCentralizer.mp W.2).1.1, congrArg Prod.fst (mem_lieCentralizer.mp W.2).2⟩⟩
      invFun := fun w => ⟨((w : CliffordAlgebra d.QW), 0), mem_lieCentralizer.mpr
        ⟨⟨(mem_lieCentralizer.mp w.2).1, rfl⟩,
          Prod.ext (mem_lieCentralizer.mp w.2).2 (by simp [hY.2])⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun W => Subtype.ext (Prod.ext rfl
        (mem_lieCentralizer.mp W.2).1.2.symm)
      right_inv := fun _ => rfl }

/-- `dim (0 × so(V))_Y = dim so(V)_{Y₂}`. -/
theorem finrank_lieCentralizer_lieSoV {Y : d.ambient} (hY : Y ∈ d.lieSoV) :
    finrank F ↥(lieCentralizer d.lieSoV Y) = finrank F ↥(lieCentralizer (soSub d.QV) Y.2) := by
  refine LinearEquiv.finrank_eq
    { toFun := fun W => ⟨(W : d.ambient).2, mem_lieCentralizer.mpr
        ⟨(mem_lieCentralizer.mp W.2).1.2, congrArg Prod.snd (mem_lieCentralizer.mp W.2).2⟩⟩
      invFun := fun w => ⟨(0, (w : CliffordAlgebra d.QV)), mem_lieCentralizer.mpr
        ⟨⟨rfl, (mem_lieCentralizer.mp w.2).1⟩,
          Prod.ext (by simp [hY.1]) (mem_lieCentralizer.mp w.2).2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun W => Subtype.ext (Prod.ext (mem_lieCentralizer.mp W.2).1.1.symm rfl)
      right_inv := fun _ => rfl }

/-- `rank so(W) = ⌊dim W/2⌋`. -/
theorem lieRank_lieSoW : lieRank d.lieSoW = d.m / 2 := by
  have hlow := fun {Z} (hZ : Z ∈ soSub d.QW) => by
    have := le_finrank_lieCentralizer_soSub_zero d.nondeg (Z := Z)
      (by rw [lieCentralizer_zero]; exact hZ)
    rwa [lieCentralizer_zero, finrank_fin_fun] at this
  obtain ⟨Z₀, hZ₀, hle⟩ := exists_finrank_lieCentralizer_soSub_zero_le d.nondeg
  rw [lieCentralizer_zero] at hZ₀ hle
  rw [finrank_fin_fun] at hle
  have hm : ((Z₀, 0) : d.ambient) ∈ d.lieSoW := ⟨hZ₀, rfl⟩
  refine le_antisymm ?_ (le_ciInf fun Y => ?_)
  · refine (ciInf_le (OrderBot.bddBelow _) (⟨_, hm⟩ : ↥d.lieSoW)).trans ?_
    rw [d.finrank_lieCentralizer_lieSoW hm]
    exact hle
  · rw [d.finrank_lieCentralizer_lieSoW Y.2]
    exact hlow Y.2.1

/-- `rank so(V) = ⌊dim V/2⌋`. -/
theorem lieRank_lieSoV : lieRank d.lieSoV = finrank F d.V / 2 := by
  have hlow := fun {Z} (hZ : Z ∈ soSub d.QV) => by
    have := le_finrank_lieCentralizer_soSub_zero d.nondeg_QV (Z := Z)
      (by rw [lieCentralizer_zero]; exact hZ)
    rwa [lieCentralizer_zero] at this
  obtain ⟨Z₀, hZ₀, hle⟩ := exists_finrank_lieCentralizer_soSub_zero_le d.nondeg_QV
  rw [lieCentralizer_zero] at hZ₀ hle
  have hm : ((0, Z₀) : d.ambient) ∈ d.lieSoV := ⟨rfl, hZ₀⟩
  refine le_antisymm ?_ (le_ciInf fun Y => ?_)
  · refine (ciInf_le (OrderBot.bddBelow _) (⟨_, hm⟩ : ↥d.lieSoV)).trans ?_
    rw [d.finrank_lieCentralizer_lieSoV hm]
    exact hle
  · rw [d.finrank_lieCentralizer_lieSoV Y.2]
    exact hlow Y.2.2

/-! ## The regular nilpotent orbit of the odd factor -/

end LocalField

section PAdic

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- At most one regular nilpotent `G(F)`-orbit in `so(W) × 0` when `dim W` is odd. -/
theorem nilReg_lieSoW_subsingleton (hodd : Odd d.m) : (NilReg d.G d.lieSoW).Subsingleton := by
  intro O₁ h₁ O₂ h₂
  have key : ∀ {N : d.ambient}, IsRegularNil d.lieSoW N →
      N.1 ∈ soSub d.QW ∧ IsNilpotent N.1 ∧
        finrank F ↥(lieCentralizer (soSub d.QW) N.1) = finrank F (Fin d.m → F) / 2 := by
    intro N hN
    refine ⟨hN.1.1, hN.2.1.map (RingHom.fst _ _), ?_⟩
    rw [← d.finrank_lieCentralizer_lieSoW hN.1, hN.2.2, lieRank_lieSoW, finrank_fin_fun]
  obtain ⟨a₁, n₁, e₁⟩ := key h₁
  obtain ⟨a₂, n₂, e₂⟩ := key h₂
  obtain ⟨x, hx⟩ := exists_gspin_conj_of_finrank_lieCentralizer_soSub_eq d.nondeg
    (by rwa [finrank_fin_fun]) a₁ a₂ n₁ n₂ e₁ e₂
  rw [← Quotient.out_eq O₁, ← Quotient.out_eq O₂]
  refine Quotient.sound ⟨((d.pair (x, 1) : ↥d.G) : d.ambientˣ), (d.pair _).2, ?_⟩
  rw [d.pair_conj]
  refine Prod.ext hx ?_
  simp only [OneMemClass.coe_one, inv_one, Units.val_one, one_mul, mul_one]
  rw [h₁.1.2, h₂.1.2]

/-- At most one regular nilpotent `G(F)`-orbit in `0 × so(V)` when `dim V` is odd. -/
theorem nilReg_lieSoV_subsingleton (hodd : Odd (finrank F d.V)) :
    (NilReg d.G d.lieSoV).Subsingleton := by
  intro O₁ h₁ O₂ h₂
  have key : ∀ {N : d.ambient}, IsRegularNil d.lieSoV N →
      N.2 ∈ soSub d.QV ∧ IsNilpotent N.2 ∧
        finrank F ↥(lieCentralizer (soSub d.QV) N.2) = finrank F d.V / 2 := by
    intro N hN
    refine ⟨hN.1.2, hN.2.1.map (RingHom.snd _ _), ?_⟩
    rw [← d.finrank_lieCentralizer_lieSoV hN.1, hN.2.2, lieRank_lieSoV]
  obtain ⟨a₁, n₁, e₁⟩ := key h₁
  obtain ⟨a₂, n₂, e₂⟩ := key h₂
  obtain ⟨x, hx⟩ := exists_gspin_conj_of_finrank_lieCentralizer_soSub_eq d.nondeg_QV hodd
    a₁ a₂ n₁ n₂ e₁ e₂
  rw [← Quotient.out_eq O₁, ← Quotient.out_eq O₂]
  refine Quotient.sound ⟨((d.pair (1, x) : ↥d.G) : d.ambientˣ), (d.pair _).2, ?_⟩
  rw [d.pair_conj]
  refine Prod.ext ?_ hx
  simp only [OneMemClass.coe_one, inv_one, Units.val_one, one_mul, mul_one]
  rw [h₁.1.1, h₂.1.1]

/-- **The odd factor has at most one regular nilpotent `G(F)`-orbit** (a regular nilpotent element
of `so(U)`, `dim U` odd, is a single Jordan block; two such are conjugate under `SO(U)(F)`, and
`GSpin(U)(F) → SO(U)(F)` is onto). -/
theorem nilReg_lieOdd_subsingleton : (NilReg d.G d.lieOdd).Subsingleton := by
  by_cases h : Odd d.m
  · rw [d.lieOdd_of_odd h]
    exact d.nilReg_lieSoW_subsingleton h
  · rw [d.lieOdd_of_not_odd h]
    refine d.nilReg_lieSoV_subsingleton ?_
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    rcases Nat.even_or_odd d.m with ⟨t, ht⟩ | ho
    · exact ⟨t + d.r, by omega⟩
    · exact absurd ho h

/-- `nilReg_lieOdd_subsingleton` for the group `Z_G(0)`. -/
theorem nilReg_lieOdd_subsingleton_zero :
    (NilReg (lieGrpCentralizer d.G 0) d.lieOdd).Subsingleton := by
  rw [lieGrpCentralizer_zero_eq]
  exact d.nilReg_lieOdd_subsingleton

end PAdic

end GGPData

end GSpinGGP
