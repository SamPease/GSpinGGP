/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups

/-!
# Sums of two commuting ideals: centralizers, rank and nilpotent orbits

Let `𝔥 = 𝔪₁ ⊕ 𝔪₂` be a Lie subalgebra of an associative algebra `A`, with `𝔪₁` and `𝔪₂` commuting
in `A` and `Y₁ + Y₂` nilpotent only if both summands are, and let `G ⊆ Aˣ` preserve both summands
and act on them independently (`IsIdealSum`). This is the situation of `𝔤⁰ = so(W) ⊕ so(V)` inside
`C(W) × C(V)` under `G = GSpin(W) × GSpin(V)` (Thesis §5.2), where `𝔪₁ 𝔪₂ = 𝔪₂ 𝔪₁ = 0`
(`IsIdealSum.of_mul_eq_zero`).

* `IsIdealSum.sumEquiv`: `𝔪₁ × 𝔪₂ ≃ 𝔥`, `(Y₁, Y₂) ↦ Y₁ + Y₂`;
* `IsIdealSum.isNilpotent_add_iff`: `Y₁ + Y₂` is nilpotent iff both summands are;
* `IsIdealSum.finrank_lieCentralizer_add`: `dim 𝔥_{Y₁ + Y₂} = dim (𝔪₁)_{Y₁} + dim (𝔪₂)_{Y₂}`;
* `IsIdealSum.lieRank_eq`: `rank 𝔥 = rank 𝔪₁ + rank 𝔪₂`;
* `IsIdealSum.isRegularNil_add_iff`: `Y₁ + Y₂` is regular nilpotent iff both summands are;
* `IsIdealSum.nilOrbitEquiv`: the nilpotent `G`-orbits of `𝔥` are the sums `O₁ + O₂` of nilpotent
  `G`-orbits of the summands (`preimage_sumEquiv_nilOrbitSet`), and `O₁ + O₂` is regular iff
  `O₁` and `O₂` are (`nilOrbitEquiv_mem_nilReg_iff`);
* `exists_nilOrbit_image_val_eq_of_le`: a nilpotent orbit of a `G`-stable `𝔪 ≤ 𝔥` is a nilpotent
  orbit of `𝔥` with the same elements.
-/

noncomputable section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] {A : Type*} [Ring A] [Algebra F A]

/-- `𝔥 = 𝔪₁ ⊕ 𝔪₂` with `𝔪₁` and `𝔪₂` commuting in `A`, a sum `Y₁ + Y₂` nilpotent only if both
summands are, both summands stable under conjugation by `G`, and `G` acting independently on them:
for `g₁, g₂ ∈ G` some `g ∈ G` acts as `g₁` on `𝔪₁` and as `g₂` on `𝔪₂` (for `G = G₁ × G₂` acting
factorwise). -/
structure IsIdealSum (G : Subgroup Aˣ) (𝔥 𝔪₁ 𝔪₂ : LieSubalgebra F A) : Prop where
  sum : 𝔥.toSubmodule = 𝔪₁.toSubmodule ⊔ 𝔪₂.toSubmodule
  disj : Disjoint 𝔪₁.toSubmodule 𝔪₂.toSubmodule
  comm : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, Commute a c
  nil_comp : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, IsNilpotent (a + c) → IsNilpotent a ∧ IsNilpotent c
  conj₁ : ∀ g ∈ G, ∀ Y ∈ 𝔪₁, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔪₁
  conj₂ : ∀ g ∈ G, ∀ Y ∈ 𝔪₂, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔪₂
  indep : ∀ g₁ ∈ G, ∀ g₂ ∈ G, ∃ g ∈ G,
    (∀ Y ∈ 𝔪₁, (g : A) * Y * (↑g⁻¹ : A) = (g₁ : A) * Y * (↑g₁⁻¹ : A)) ∧
    (∀ Y ∈ 𝔪₂, (g : A) * Y * (↑g⁻¹ : A) = (g₂ : A) * Y * (↑g₂⁻¹ : A))

namespace IsIdealSum

variable {G : Subgroup Aˣ} {𝔥 𝔪₁ 𝔪₂ : LieSubalgebra F A}

/-- `a (a + c)ⁿ = aⁿ⁺¹` when `a c = 0`. -/
private theorem mul_add_pow_of_mul_eq_zero {a c : A} (hac : a * c = 0) (n : ℕ) :
    a * (a + c) ^ n = a ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : a ^ (n + 1) * c = 0 := by rw [pow_succ, mul_assoc, hac, mul_zero]
    rw [pow_succ, ← mul_assoc, ih, mul_add, h0, add_zero, ← pow_succ]

/-- **Annihilating summands**: if `𝔪₁ 𝔪₂ = 𝔪₂ 𝔪₁ = 0` in `A`, the summands commute, and `a + c`
nilpotent forces `a`, `c` nilpotent (`a (a + c)ⁿ = aⁿ⁺¹`). -/
theorem of_mul_eq_zero (sum : 𝔥.toSubmodule = 𝔪₁.toSubmodule ⊔ 𝔪₂.toSubmodule)
    (disj : Disjoint 𝔪₁.toSubmodule 𝔪₂.toSubmodule)
    (mul₁₂ : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, a * c = 0) (mul₂₁ : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, c * a = 0)
    (conj₁ : ∀ g ∈ G, ∀ Y ∈ 𝔪₁, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔪₁)
    (conj₂ : ∀ g ∈ G, ∀ Y ∈ 𝔪₂, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔪₂)
    (indep : ∀ g₁ ∈ G, ∀ g₂ ∈ G, ∃ g ∈ G,
      (∀ Y ∈ 𝔪₁, (g : A) * Y * (↑g⁻¹ : A) = (g₁ : A) * Y * (↑g₁⁻¹ : A)) ∧
      (∀ Y ∈ 𝔪₂, (g : A) * Y * (↑g⁻¹ : A) = (g₂ : A) * Y * (↑g₂⁻¹ : A))) :
    IsIdealSum G 𝔥 𝔪₁ 𝔪₂ where
  sum := sum
  disj := disj
  comm a ha c hc := by
    change a * c = c * a
    rw [mul₁₂ a ha c hc, mul₂₁ a ha c hc]
  nil_comp a ha c hc := fun ⟨n, hn⟩ =>
    ⟨⟨n + 1, by rw [← mul_add_pow_of_mul_eq_zero (mul₁₂ a ha c hc), hn, mul_zero]⟩,
     ⟨n + 1, by rw [← mul_add_pow_of_mul_eq_zero (mul₂₁ a ha c hc), add_comm, hn, mul_zero]⟩⟩
  conj₁ := conj₁
  conj₂ := conj₂
  indep := indep

/-- The summands may be exchanged. -/
theorem symm (h : IsIdealSum G 𝔥 𝔪₁ 𝔪₂) : IsIdealSum G 𝔥 𝔪₂ 𝔪₁ where
  sum := by rw [h.sum, sup_comm]
  disj := h.disj.symm
  comm a ha c hc := (h.comm c hc a ha).symm
  nil_comp a ha c hc hn := (h.nil_comp c hc a ha (by rwa [add_comm])).symm
  conj₁ := h.conj₂
  conj₂ := h.conj₁
  indep g₁ hg₁ g₂ hg₂ := by
    obtain ⟨g, hg, h₁, h₂⟩ := h.indep g₂ hg₂ g₁ hg₁
    exact ⟨g, hg, h₂, h₁⟩

variable (h : IsIdealSum G 𝔥 𝔪₁ 𝔪₂)
include h

theorem le₁ : 𝔪₁ ≤ 𝔥 := fun Y hY => by
  change Y ∈ 𝔥.toSubmodule
  rw [h.sum]
  exact Submodule.mem_sup_left hY

theorem le₂ : 𝔪₂ ≤ 𝔥 := h.symm.le₁

/-- Elements of the two summands commute. -/
theorem commute₁₂ {a c : A} (ha : a ∈ 𝔪₁) (hc : c ∈ 𝔪₂) : Commute a c := h.comm a ha c hc

theorem exists_add {Z : A} (hZ : Z ∈ 𝔥) : ∃ Z₁ ∈ 𝔪₁, ∃ Z₂ ∈ 𝔪₂, Z₁ + Z₂ = Z := by
  have : Z ∈ 𝔥.toSubmodule := hZ
  rw [h.sum] at this
  exact Submodule.mem_sup.mp this

/-- The decomposition `Z = Z₁ + Z₂` is unique. -/
theorem eq_of_add_eq {Z₁ Z₁' Z₂ Z₂' : A} (h₁ : Z₁ ∈ 𝔪₁) (h₁' : Z₁' ∈ 𝔪₁) (h₂ : Z₂ ∈ 𝔪₂)
    (h₂' : Z₂' ∈ 𝔪₂) (he : Z₁ + Z₂ = Z₁' + Z₂') : Z₁ = Z₁' ∧ Z₂ = Z₂' := by
  have hd : Z₁ - Z₁' = Z₂' - Z₂ := by
    rw [sub_eq_sub_iff_add_eq_add, he, add_comm]
  have h0 : Z₁ - Z₁' = 0 := Submodule.disjoint_def.mp h.disj _ (sub_mem h₁ h₁')
    (show Z₁ - Z₁' ∈ 𝔪₂ from hd ▸ sub_mem h₂' h₂)
  refine ⟨sub_eq_zero.mp h0, ?_⟩
  rw [h0, eq_comm, sub_eq_zero] at hd
  exact hd.symm

/-- `𝔪₁ × 𝔪₂ ≃ 𝔥`, `(Y₁, Y₂) ↦ Y₁ + Y₂`. -/
def sumEquiv : (↥𝔪₁ × ↥𝔪₂) ≃ₗ[F] ↥𝔥 :=
  LinearEquiv.ofBijective
    { toFun := fun p => ⟨(p.1 : A) + p.2, add_mem (h.le₁ p.1.2) (h.le₂ p.2.2)⟩
      map_add' := fun p q => Subtype.ext (by
        simp only [Prod.fst_add, Prod.snd_add, AddMemClass.coe_add]
        abel)
      map_smul' := fun c p => Subtype.ext (by simp [smul_add]) }
    ⟨fun p q hpq => by
      obtain ⟨e₁, e₂⟩ := h.eq_of_add_eq p.1.2 q.1.2 p.2.2 q.2.2 (congrArg Subtype.val hpq)
      exact Prod.ext (Subtype.ext e₁) (Subtype.ext e₂),
     fun Z => by
      obtain ⟨Z₁, h₁, Z₂, h₂, hZ⟩ := h.exists_add Z.2
      exact ⟨(⟨Z₁, h₁⟩, ⟨Z₂, h₂⟩), Subtype.ext hZ⟩⟩

@[simp] theorem coe_sumEquiv_apply (p : ↥𝔪₁ × ↥𝔪₂) :
    ((h.sumEquiv p : ↥𝔥) : A) = (p.1 : A) + p.2 := rfl

theorem sumEquiv_symm_apply_fst (Z : ↥𝔥) :
    (((h.sumEquiv.symm Z).1 : ↥𝔪₁) : A) + (((h.sumEquiv.symm Z).2 : ↥𝔪₂) : A) = Z := by
  rw [← h.coe_sumEquiv_apply, LinearEquiv.apply_symm_apply]

/-- `G` preserves `𝔥`. -/
theorem conj_mem {g : Aˣ} (hg : g ∈ G) {Y : A} (hY : Y ∈ 𝔥) : (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔥 := by
  obtain ⟨Y₁, h₁, Y₂, h₂, rfl⟩ := h.exists_add hY
  rw [mul_add, add_mul]
  exact add_mem (h.le₁ (h.conj₁ g hg Y₁ h₁)) (h.le₂ (h.conj₂ g hg Y₂ h₂))

/-! ### Nilpotency and centralizers -/

/-- `Y₁ + Y₂` is nilpotent iff `Y₁` and `Y₂` are. -/
theorem isNilpotent_add_iff {Y₁ Y₂ : A} (h₁ : Y₁ ∈ 𝔪₁) (h₂ : Y₂ ∈ 𝔪₂) :
    IsNilpotent (Y₁ + Y₂) ↔ IsNilpotent Y₁ ∧ IsNilpotent Y₂ :=
  ⟨h.nil_comp _ h₁ _ h₂, fun ⟨n₁, n₂⟩ => (h.commute₁₂ h₁ h₂).isNilpotent_add n₁ n₂⟩

/-- `[Y₁ + Y₂, W₁ + W₂] = [Y₁, W₁] + [Y₂, W₂]` (the cross commutators vanish). -/
theorem commutator_add {Y₁ Y₂ W₁ W₂ : A} (hY₁ : Y₁ ∈ 𝔪₁) (hY₂ : Y₂ ∈ 𝔪₂) (hW₁ : W₁ ∈ 𝔪₁)
    (hW₂ : W₂ ∈ 𝔪₂) :
    (Y₁ + Y₂) * (W₁ + W₂) - (W₁ + W₂) * (Y₁ + Y₂) =
      (Y₁ * W₁ - W₁ * Y₁) + (Y₂ * W₂ - W₂ * Y₂) := by
  simp only [mul_add, add_mul, (h.commute₁₂ hY₁ hW₂).eq, (h.commute₁₂ hW₁ hY₂).eq]
  abel

/-- **Centralizers split**: `W₁ + W₂ ∈ 𝔥_{Y₁ + Y₂}` iff `W₁ ∈ (𝔪₁)_{Y₁}` and `W₂ ∈ (𝔪₂)_{Y₂}`. -/
theorem add_mem_lieCentralizer_add_iff {Y₁ Y₂ W₁ W₂ : A} (hY₁ : Y₁ ∈ 𝔪₁) (hY₂ : Y₂ ∈ 𝔪₂)
    (hW₁ : W₁ ∈ 𝔪₁) (hW₂ : W₂ ∈ 𝔪₂) :
    W₁ + W₂ ∈ lieCentralizer 𝔥 (Y₁ + Y₂) ↔
      W₁ ∈ lieCentralizer 𝔪₁ Y₁ ∧ W₂ ∈ lieCentralizer 𝔪₂ Y₂ := by
  have hb₁ : Y₁ * W₁ - W₁ * Y₁ ∈ 𝔪₁ := by
    have := 𝔪₁.lie_mem hY₁ hW₁; rwa [Ring.lie_def] at this
  have hb₂ : Y₂ * W₂ - W₂ * Y₂ ∈ 𝔪₂ := by
    have := 𝔪₂.lie_mem hY₂ hW₂; rwa [Ring.lie_def] at this
  simp only [mem_lieCentralizer, hW₁, hW₂, true_and, add_mem (h.le₁ hW₁) (h.le₂ hW₂)]
  rw [← sub_eq_zero, h.commutator_add hY₁ hY₂ hW₁ hW₂, ← sub_eq_zero (a := Y₁ * W₁),
    ← sub_eq_zero (a := Y₂ * W₂)]
  constructor
  · intro he
    exact h.eq_of_add_eq hb₁ (zero_mem _) hb₂ (zero_mem _) (by rw [he, add_zero])
  · rintro ⟨e₁, e₂⟩
    rw [e₁, e₂, add_zero]

theorem lieCentralizer_add_toSubmodule {Y₁ Y₂ : A} (hY₁ : Y₁ ∈ 𝔪₁) (hY₂ : Y₂ ∈ 𝔪₂) :
    (lieCentralizer 𝔥 (Y₁ + Y₂)).toSubmodule =
      (lieCentralizer 𝔪₁ Y₁).toSubmodule ⊔ (lieCentralizer 𝔪₂ Y₂).toSubmodule := by
  ext W
  rw [Submodule.mem_sup]
  constructor
  · intro hW
    obtain ⟨W₁, h₁, W₂, h₂, rfl⟩ := h.exists_add (mem_lieCentralizer.mp hW).1
    obtain ⟨c₁, c₂⟩ := (h.add_mem_lieCentralizer_add_iff hY₁ hY₂ h₁ h₂).mp hW
    exact ⟨W₁, c₁, W₂, c₂, rfl⟩
  · rintro ⟨W₁, c₁, W₂, c₂, rfl⟩
    exact (h.add_mem_lieCentralizer_add_iff hY₁ hY₂ (mem_lieCentralizer.mp c₁).1
      (mem_lieCentralizer.mp c₂).1).mpr ⟨c₁, c₂⟩

variable [Module.Finite F A]

/-- `dim 𝔥_{Y₁ + Y₂} = dim (𝔪₁)_{Y₁} + dim (𝔪₂)_{Y₂}`. -/
theorem finrank_lieCentralizer_add {Y₁ Y₂ : A} (hY₁ : Y₁ ∈ 𝔪₁) (hY₂ : Y₂ ∈ 𝔪₂) :
    finrank F ↥(lieCentralizer 𝔥 (Y₁ + Y₂)) =
      finrank F ↥(lieCentralizer 𝔪₁ Y₁) + finrank F ↥(lieCentralizer 𝔪₂ Y₂) := by
  change finrank F ↥(lieCentralizer 𝔥 (Y₁ + Y₂)).toSubmodule =
    finrank F ↥(lieCentralizer 𝔪₁ Y₁).toSubmodule + finrank F ↥(lieCentralizer 𝔪₂ Y₂).toSubmodule
  have hd : (lieCentralizer 𝔪₁ Y₁).toSubmodule ⊓ (lieCentralizer 𝔪₂ Y₂).toSubmodule = ⊥ :=
    disjoint_iff.mp (h.disj.mono (fun W hW => (mem_lieCentralizer.mp hW).1)
      (fun W hW => (mem_lieCentralizer.mp hW).1))
  rw [h.lieCentralizer_add_toSubmodule hY₁ hY₂, ← Submodule.finrank_sup_add_finrank_inf_eq, hd,
    finrank_bot, add_zero]

/-- `dim 𝔥_Z = dim (𝔪₁)_{Z₁} + dim (𝔪₂)_{Z₂}` for `Z = Z₁ + Z₂`. -/
theorem finrank_lieCentralizer_sumEquiv (p : ↥𝔪₁ × ↥𝔪₂) :
    finrank F ↥(lieCentralizer 𝔥 ((h.sumEquiv p : ↥𝔥) : A)) =
      finrank F ↥(lieCentralizer 𝔪₁ (p.1 : A)) + finrank F ↥(lieCentralizer 𝔪₂ (p.2 : A)) :=
  h.finrank_lieCentralizer_add p.1.2 p.2.2

omit h [Module.Finite F A] in
private theorem lieRank_le {𝔤 : LieSubalgebra F A} {Y : A} (hY : Y ∈ 𝔤) :
    lieRank 𝔤 ≤ finrank F ↥(lieCentralizer 𝔤 Y) :=
  ciInf_le (OrderBot.bddBelow _) (⟨Y, hY⟩ : ↥𝔤)

/-- **The rank is additive**: `rank 𝔥 = rank 𝔪₁ + rank 𝔪₂`. -/
theorem lieRank_eq : lieRank 𝔥 = lieRank 𝔪₁ + lieRank 𝔪₂ := by
  obtain ⟨p₁, hp₁⟩ := ciInf_mem fun X : ↥𝔪₁ => finrank F ↥(lieCentralizer 𝔪₁ (X : A))
  obtain ⟨p₂, hp₂⟩ := ciInf_mem fun X : ↥𝔪₂ => finrank F ↥(lieCentralizer 𝔪₂ (X : A))
  refine le_antisymm ?_ (le_ciInf fun Z => ?_)
  · refine (lieRank_le (h.sumEquiv (p₁, p₂)).2).trans ?_
    rw [h.finrank_lieCentralizer_sumEquiv]
    exact Nat.add_le_add hp₁.le hp₂.le
  · obtain ⟨p, rfl⟩ := h.sumEquiv.surjective Z
    rw [h.finrank_lieCentralizer_sumEquiv]
    exact Nat.add_le_add (lieRank_le p.1.2) (lieRank_le p.2.2)

/-- `Y₁ + Y₂` is regular nilpotent in `𝔥` iff `Y₁` and `Y₂` are regular nilpotent in the
summands. -/
theorem isRegularNil_add_iff {Y₁ Y₂ : A} (hY₁ : Y₁ ∈ 𝔪₁) (hY₂ : Y₂ ∈ 𝔪₂) :
    IsRegularNil 𝔥 (Y₁ + Y₂) ↔ IsRegularNil 𝔪₁ Y₁ ∧ IsRegularNil 𝔪₂ Y₂ := by
  have l₁ := lieRank_le hY₁
  have l₂ := lieRank_le hY₂
  simp only [IsRegularNil, h.isNilpotent_add_iff hY₁ hY₂, h.finrank_lieCentralizer_add hY₁ hY₂,
    h.lieRank_eq, hY₁, hY₂, add_mem (h.le₁ hY₁) (h.le₂ hY₂), true_and]
  constructor
  · rintro ⟨⟨n₁, n₂⟩, he⟩
    exact ⟨⟨n₁, by omega⟩, n₂, by omega⟩
  · rintro ⟨⟨n₁, e₁⟩, n₂, e₂⟩
    exact ⟨⟨n₁, n₂⟩, by omega⟩

/-! ### Nilpotent orbits -/

omit [Module.Finite F A] in
/-- Conjugation by `g ∈ G` acts componentwise: if `g (Z₁ + Z₂) g⁻¹ = Z₁' + Z₂'` then
`g Z₁ g⁻¹ = Z₁'` and `g Z₂ g⁻¹ = Z₂'`. -/
theorem conj_eq_of_conj_add_eq {g : Aˣ} (hg : g ∈ G) {Z₁ Z₂ Z₁' Z₂' : A} (h₁ : Z₁ ∈ 𝔪₁)
    (h₂ : Z₂ ∈ 𝔪₂) (h₁' : Z₁' ∈ 𝔪₁) (h₂' : Z₂' ∈ 𝔪₂)
    (he : (g : A) * (Z₁ + Z₂) * (↑g⁻¹ : A) = Z₁' + Z₂') :
    (g : A) * Z₁ * (↑g⁻¹ : A) = Z₁' ∧ (g : A) * Z₂ * (↑g⁻¹ : A) = Z₂' := by
  rw [mul_add, add_mul] at he
  exact h.eq_of_add_eq (h.conj₁ g hg _ h₁) h₁' (h.conj₂ g hg _ h₂) h₂' he

omit [Module.Finite F A] in
/-- The nilpotent element `Y₁ + Y₂` of `𝔥`. -/
def nilAdd (a : {X : A // X ∈ 𝔪₁ ∧ IsNilpotent X}) (c : {X : A // X ∈ 𝔪₂ ∧ IsNilpotent X}) :
    {X : A // X ∈ 𝔥 ∧ IsNilpotent X} :=
  ⟨a.1 + c.1, add_mem (h.le₁ a.2.1) (h.le₂ c.2.1),
    (h.isNilpotent_add_iff a.2.1 c.2.1).mpr ⟨a.2.2, c.2.2⟩⟩

omit [Module.Finite F A] in
/-- The `𝔪₁`-component of a nilpotent element of `𝔥`. -/
def nilFst (Z : {X : A // X ∈ 𝔥 ∧ IsNilpotent X}) : {X : A // X ∈ 𝔪₁ ∧ IsNilpotent X} :=
  ⟨((h.sumEquiv.symm ⟨Z.1, Z.2.1⟩).1 : A), (h.sumEquiv.symm ⟨Z.1, Z.2.1⟩).1.2,
    ((h.isNilpotent_add_iff (h.sumEquiv.symm ⟨Z.1, Z.2.1⟩).1.2
      (h.sumEquiv.symm ⟨Z.1, Z.2.1⟩).2.2).mp
      (by rw [h.sumEquiv_symm_apply_fst]; exact Z.2.2)).1⟩

omit [Module.Finite F A] in
/-- The `𝔪₂`-component of a nilpotent element of `𝔥`. -/
def nilSnd (Z : {X : A // X ∈ 𝔥 ∧ IsNilpotent X}) : {X : A // X ∈ 𝔪₂ ∧ IsNilpotent X} :=
  ⟨((h.sumEquiv.symm ⟨Z.1, Z.2.1⟩).2 : A), (h.sumEquiv.symm ⟨Z.1, Z.2.1⟩).2.2,
    ((h.isNilpotent_add_iff (h.sumEquiv.symm ⟨Z.1, Z.2.1⟩).1.2
      (h.sumEquiv.symm ⟨Z.1, Z.2.1⟩).2.2).mp
      (by rw [h.sumEquiv_symm_apply_fst]; exact Z.2.2)).2⟩

omit [Module.Finite F A] in
theorem nilFst_add_nilSnd (Z : {X : A // X ∈ 𝔥 ∧ IsNilpotent X}) :
    (h.nilFst Z).1 + (h.nilSnd Z).1 = Z.1 :=
  h.sumEquiv_symm_apply_fst ⟨Z.1, Z.2.1⟩

omit [Module.Finite F A] in
theorem nilFst_nilAdd (a : {X : A // X ∈ 𝔪₁ ∧ IsNilpotent X})
    (c : {X : A // X ∈ 𝔪₂ ∧ IsNilpotent X}) : h.nilFst (h.nilAdd a c) = a :=
  Subtype.ext (h.eq_of_add_eq (h.nilFst _).2.1 a.2.1 (h.nilSnd _).2.1 c.2.1
    (h.nilFst_add_nilSnd _)).1

omit [Module.Finite F A] in
theorem nilSnd_nilAdd (a : {X : A // X ∈ 𝔪₁ ∧ IsNilpotent X})
    (c : {X : A // X ∈ 𝔪₂ ∧ IsNilpotent X}) : h.nilSnd (h.nilAdd a c) = c :=
  Subtype.ext (h.eq_of_add_eq (h.nilFst _).2.1 a.2.1 (h.nilSnd _).2.1 c.2.1
    (h.nilFst_add_nilSnd _)).2

omit [Module.Finite F A] in
theorem nilAdd_nilFst_nilSnd (Z : {X : A // X ∈ 𝔥 ∧ IsNilpotent X}) :
    h.nilAdd (h.nilFst Z) (h.nilSnd Z) = Z :=
  Subtype.ext (h.nilFst_add_nilSnd Z)

omit [Module.Finite F A] in
theorem nilAdd_rel {a a' : {X : A // X ∈ 𝔪₁ ∧ IsNilpotent X}}
    {c c' : {X : A // X ∈ 𝔪₂ ∧ IsNilpotent X}} (ha : (nilSetoid G 𝔪₁).r a a')
    (hc : (nilSetoid G 𝔪₂).r c c') : (nilSetoid G 𝔥).r (h.nilAdd a c) (h.nilAdd a' c') := by
  obtain ⟨g₁, hg₁, e₁⟩ := ha
  obtain ⟨g₂, hg₂, e₂⟩ := hc
  obtain ⟨g, hg, f₁, f₂⟩ := h.indep g₁ hg₁ g₂ hg₂
  refine ⟨g, hg, ?_⟩
  change (g : A) * (a.1 + c.1) * (↑g⁻¹ : A) = a'.1 + c'.1
  rw [mul_add, add_mul, f₁ _ a.2.1, f₂ _ c.2.1, e₁, e₂]

omit [Module.Finite F A] in
theorem nilFst_rel {Z Z' : {X : A // X ∈ 𝔥 ∧ IsNilpotent X}} (hZ : (nilSetoid G 𝔥).r Z Z') :
    (nilSetoid G 𝔪₁).r (h.nilFst Z) (h.nilFst Z') ∧
      (nilSetoid G 𝔪₂).r (h.nilSnd Z) (h.nilSnd Z') := by
  obtain ⟨g, hg, e⟩ := hZ
  have e' : (g : A) * ((h.nilFst Z).1 + (h.nilSnd Z).1) * (↑g⁻¹ : A) =
      (h.nilFst Z').1 + (h.nilSnd Z').1 := by
    rw [h.nilFst_add_nilSnd, h.nilFst_add_nilSnd]; exact e
  obtain ⟨f₁, f₂⟩ := h.conj_eq_of_conj_add_eq hg (h.nilFst Z).2.1 (h.nilSnd Z).2.1
    (h.nilFst Z').2.1 (h.nilSnd Z').2.1 e'
  exact ⟨⟨g, hg, f₁⟩, ⟨g, hg, f₂⟩⟩

omit [Module.Finite F A] in
/-- **Nilpotent orbits of `𝔥 = 𝔪₁ ⊕ 𝔪₂` are sums of orbits**: `(O₁, O₂) ↦ O₁ + O₂` is a
bijection `Nil(𝔪₁) × Nil(𝔪₂) ≃ Nil(𝔥)` (`G` acts independently on the summands). -/
def nilOrbitEquiv : NilOrbit G 𝔪₁ × NilOrbit G 𝔪₂ ≃ NilOrbit G 𝔥 where
  toFun O := Quotient.map₂ h.nilAdd (fun _ _ ha _ _ hc => h.nilAdd_rel ha hc) O.1 O.2
  invFun O := (Quotient.map h.nilFst (fun _ _ hZ => (h.nilFst_rel hZ).1) O,
    Quotient.map h.nilSnd (fun _ _ hZ => (h.nilFst_rel hZ).2) O)
  left_inv := by
    rintro ⟨O₁, O₂⟩
    induction O₁ using Quotient.inductionOn
    induction O₂ using Quotient.inductionOn
    simp only [Quotient.map₂_mk, Quotient.map_mk, nilFst_nilAdd, nilSnd_nilAdd]
  right_inv := by
    intro O
    induction O using Quotient.inductionOn with | h Z => ?_
    exact congrArg (Quotient.mk _) (h.nilAdd_nilFst_nilSnd Z)

omit [Module.Finite F A] in
theorem nilOrbitEquiv_mk (a : {X : A // X ∈ 𝔪₁ ∧ IsNilpotent X})
    (c : {X : A // X ∈ 𝔪₂ ∧ IsNilpotent X}) :
    h.nilOrbitEquiv (Quotient.mk _ a, Quotient.mk _ c) = Quotient.mk _ (h.nilAdd a c) := rfl

omit [Module.Finite F A] in
/-- **The orbit `O₁ + O₂` as a set**: `Y₁ + Y₂ ∈ O₁ + O₂` iff `Y₁ ∈ O₁` and `Y₂ ∈ O₂`. -/
theorem preimage_sumEquiv_nilOrbitSet (O₁ : NilOrbit G 𝔪₁) (O₂ : NilOrbit G 𝔪₂) :
    h.sumEquiv ⁻¹' nilOrbitSet (h.nilOrbitEquiv (O₁, O₂)) = nilOrbitSet O₁ ×ˢ nilOrbitSet O₂ := by
  ext p
  simp only [Set.mem_preimage, Set.mem_prod, nilOrbitSet, Set.mem_ofPred_eq, coe_sumEquiv_apply]
  constructor
  · rintro ⟨hn, he⟩
    have hn' := (h.isNilpotent_add_iff p.1.2 p.2.2).mp hn
    have he' := congrArg h.nilOrbitEquiv.symm he
    rw [Equiv.symm_apply_apply] at he'
    have k₁ := h.nilFst_nilAdd ⟨p.1, p.1.2, hn'.1⟩ ⟨p.2, p.2.2, hn'.2⟩
    have k₂ := h.nilSnd_nilAdd ⟨p.1, p.1.2, hn'.1⟩ ⟨p.2, p.2.2, hn'.2⟩
    exact ⟨⟨hn'.1, Eq.trans (congrArg (Quotient.mk _) k₁.symm) (congrArg Prod.fst he')⟩,
      ⟨hn'.2, Eq.trans (congrArg (Quotient.mk _) k₂.symm) (congrArg Prod.snd he')⟩⟩
  · rintro ⟨⟨hn₁, rfl⟩, ⟨hn₂, rfl⟩⟩
    exact ⟨(h.isNilpotent_add_iff p.1.2 p.2.2).mpr ⟨hn₁, hn₂⟩, rfl⟩

/-- **`O₁ + O₂` is regular iff `O₁` and `O₂` are.** -/
theorem nilOrbitEquiv_mem_nilReg_iff (O₁ : NilOrbit G 𝔪₁) (O₂ : NilOrbit G 𝔪₂) :
    h.nilOrbitEquiv (O₁, O₂) ∈ NilReg G 𝔥 ↔ O₁ ∈ NilReg G 𝔪₁ ∧ O₂ ∈ NilReg G 𝔪₂ := by
  induction O₁ using Quotient.inductionOn with | h a => ?_
  induction O₂ using Quotient.inductionOn with | h c => ?_
  exact (mk_mem_nilReg_iff (fun g hg Y hY => h.conj_mem hg hY) (h.nilAdd a c)).trans
    ((h.isRegularNil_add_iff a.2.1 c.2.1).trans
      (and_congr (mk_mem_nilReg_iff h.conj₁ a).symm (mk_mem_nilReg_iff h.conj₂ c).symm))

end IsIdealSum

/-- **A nilpotent orbit of a `G`-stable `𝔪 ≤ 𝔥` is a nilpotent orbit of `𝔥`** with the same
elements. -/
theorem exists_nilOrbit_image_val_eq_of_le {G : Subgroup Aˣ} {𝔪 𝔥 : LieSubalgebra F A}
    (hle : 𝔪 ≤ 𝔥) (hG : ∀ g ∈ G, ∀ Y ∈ 𝔪, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔪) (O' : NilOrbit G 𝔪) :
    ∃ O : NilOrbit G 𝔥,
      (Subtype.val '' nilOrbitSet O : Set A) = Subtype.val '' nilOrbitSet O' := by
  induction O' using Quotient.inductionOn with | h a => ?_
  refine ⟨Quotient.mk _ ⟨a.1, hle a.2.1, a.2.2⟩, ?_⟩
  ext Y
  constructor
  · rintro ⟨Z, ⟨hn, hZ⟩, rfl⟩
    obtain ⟨g, hg, e⟩ := Quotient.exact hZ
    have hZm : (Z : A) ∈ 𝔪 := by
      have := hG _ (G.inv_mem hg) _ a.2.1
      rwa [inv_inv, ← (show (g : A) * Z * (↑g⁻¹ : A) = a.1 from e),
        show ((g⁻¹ : Aˣ) : A) * ((g : A) * Z * (↑g⁻¹ : A)) * (g : A) = Z by
          simp [mul_assoc]] at this
    exact ⟨⟨Z, hZm⟩, ⟨hn, Quotient.sound ⟨g, hg, e⟩⟩, rfl⟩
  · rintro ⟨Z, ⟨hn, hZ⟩, rfl⟩
    obtain ⟨g, hg, e⟩ := Quotient.exact hZ
    exact ⟨⟨Z, hle Z.2⟩, ⟨hn, Quotient.sound ⟨g, hg, e⟩⟩, rfl⟩

end GSpinGGP
