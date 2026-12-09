/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpin

/-!
# Isotropic flags from chains with repetitions; invariant subspaces of `ker A ⊕ range A`

* `Submodule.eq_inf_ker_sup_inf_range`: if `ker A ∩ range A = 0` (finite dimension), every
  `A`-invariant subspace `Z` is `(Z ∩ ker A) ⊕ (Z ∩ range A)`.  Applied to `A = P(x) − 1` for a
  semisimple `x`, this splits an `x`-stable subspace along `V = V'_x ⊕ V''_x`.
* `IsotropicFlag.ofChain`: the isotropic flag of the distinct members of a monotone chain
  `0 = s₀ ⊆ s₁ ⊆ ⋯ ⊆ sₙ` of totally isotropic subspaces (an `IsotropicFlag` is strictly
  increasing, the intersections of a flag with a subspace need not be).  Its stabilizer and the
  conditions defining its unipotent radical are those of the chain
  (`mem_flagStab_ofChain_iff`, `mem_flagUnip_ofChain_iff`).
-/

noncomputable section

open Module

namespace GSpinGGP

section KerRange

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **An `A`-invariant subspace splits along `ker A ⊕ range A`** when `ker A ∩ range A = 0`:
`A` restricted to `Z` has kernel and range meeting in `0`, so they are complementary in `Z`
(rank–nullity). -/
theorem _root_.Submodule.eq_inf_ker_sup_inf_range {A : V →ₗ[K] V}
    (hA : LinearMap.ker A ⊓ LinearMap.range A = ⊥) {Z : Submodule K V}
    (hZ : ∀ z ∈ Z, A z ∈ Z) :
    Z = (Z ⊓ LinearMap.ker A) ⊔ (Z ⊓ LinearMap.range A) := by
  refine le_antisymm (fun z hz => ?_) (sup_le inf_le_left inf_le_left)
  set B : Z →ₗ[K] Z := A.restrict hZ
  have hdisj : Disjoint (LinearMap.ker B) (LinearMap.range B) := by
    rw [disjoint_iff, eq_bot_iff]
    rintro w ⟨hw1, ⟨v, hv⟩⟩
    have h1 : (w : V) ∈ LinearMap.ker A := by
      have := congrArg Subtype.val (LinearMap.mem_ker.1 hw1)
      exact LinearMap.mem_ker.2 this
    have h2 : (w : V) ∈ LinearMap.range A := ⟨v, congrArg Subtype.val hv⟩
    have : (w : V) ∈ LinearMap.ker A ⊓ LinearMap.range A := ⟨h1, h2⟩
    rw [hA] at this
    exact (Submodule.mem_bot K).2 (Subtype.ext ((Submodule.mem_bot K).1 this))
  have hcompl : IsCompl (LinearMap.ker B) (LinearMap.range B) :=
    (Submodule.isCompl_iff_disjoint _ _ (by rw [add_comm, LinearMap.finrank_range_add_finrank_ker]
      )).2 hdisj
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
    (hcompl.sup_eq_top ▸ Submodule.mem_top : (⟨z, hz⟩ : Z) ∈ LinearMap.ker B ⊔ LinearMap.range B)
  refine Submodule.mem_sup.2 ⟨a, ⟨a.2, ?_⟩, b, ⟨b.2, ?_⟩, congrArg Subtype.val hab⟩
  · exact LinearMap.mem_ker.2 (congrArg Subtype.val (LinearMap.mem_ker.1 ha))
  · obtain ⟨v, hv⟩ := hb
    exact ⟨v, congrArg Subtype.val hv⟩

end KerRange

section Chain

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

namespace IsotropicFlag

variable {n : ℕ} (s : Fin (n + 1) → Submodule K V)

open Classical in
/-- The indices where a chain jumps: `i` with `s j ≠ s i` for all `j < i` (contains `0`). -/
def chainJumps : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => ∀ j < i, s j ≠ s i

theorem zero_mem_chainJumps : (0 : Fin (n + 1)) ∈ chainJumps s := by
  classical
  simp only [chainJumps, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun j hj => absurd hj (Fin.not_lt_zero j)

theorem chainJumps_nonempty : (chainJumps s).Nonempty := ⟨0, zero_mem_chainJumps s⟩

theorem card_chainJumps_pos : 0 < (chainJumps s).card :=
  Finset.card_pos.2 (chainJumps_nonempty s)

theorem chainJumps_card_eq : (chainJumps s).card - 1 + 1 = (chainJumps s).card :=
  Nat.sub_add_cancel (card_chainJumps_pos s)

/-- The increasing enumeration of the jumps of a chain, indexed by `Fin (len + 1)`. -/
def chainIdx (k : Fin ((chainJumps s).card - 1 + 1)) : Fin (n + 1) :=
  (chainJumps s).orderEmbOfFin rfl (Fin.cast (chainJumps_card_eq s) k)

theorem chainIdx_strictMono : StrictMono (chainIdx s) := fun a b h =>
  ((chainJumps s).orderEmbOfFin rfl).strictMono
    (show Fin.cast (chainJumps_card_eq s) a < Fin.cast (chainJumps_card_eq s) b from h)

theorem chainIdx_mem (k : Fin ((chainJumps s).card - 1 + 1)) : chainIdx s k ∈ chainJumps s :=
  Finset.orderEmbOfFin_mem _ _ _

theorem chainIdx_zero : chainIdx s 0 = 0 := by
  have h := Finset.orderEmbOfFin_zero (s := chainJumps s) rfl (card_chainJumps_pos s)
  have e : chainIdx s 0 = (chainJumps s).min' (chainJumps_nonempty s) := by
    rw [← h]; rfl
  rw [e]
  exact le_antisymm (Finset.min'_le _ _ (zero_mem_chainJumps s)) (Fin.zero_le _)

theorem exists_chainIdx_eq {i : Fin (n + 1)} (hi : i ∈ chainJumps s) :
    ∃ k, chainIdx s k = i := by
  have : i ∈ Set.range ((chainJumps s).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hi
  obtain ⟨k, hk⟩ := this
  exact ⟨Fin.cast (chainJumps_card_eq s).symm k, by simpa [chainIdx] using hk⟩

variable {s}

/-- Every member of a chain is the member at a jump at or before it. -/
theorem exists_chainIdx_le (i : Fin (n + 1)) :
    ∃ k, chainIdx s k ≤ i ∧ s (chainIdx s k) = s i := by
  classical
  set T : Finset (Fin (n + 1)) := Finset.univ.filter fun j => s j = s i
  have hT : T.Nonempty := ⟨i, by simp [T]⟩
  set j := T.min' hT
  have hjT : j ∈ T := T.min'_mem hT
  have hj : s j = s i := by simpa [T] using hjT
  have hji : j ≤ i := T.min'_le i (by simp [T])
  have hjJ : j ∈ chainJumps s := by
    simp only [chainJumps, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j' hj' he
    have : j' ∈ T := by simp [T, he, hj]
    exact absurd (T.min'_le j' this) (not_le.2 hj')
  obtain ⟨k, hk⟩ := exists_chainIdx_eq s hjJ
  exact ⟨k, hk ▸ hji, hk ▸ hj⟩

theorem chain_lt_of_mem_chainJumps (hs : Monotone s) {i j : Fin (n + 1)} (hj : j ∈ chainJumps s)
    (hij : i < j) : s i < s j := by
  classical
  refine lt_of_le_of_ne (hs hij.le) ?_
  simp only [chainJumps, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact hj i hij

variable {Q : QuadraticForm K V}

/-- **The isotropic flag of the distinct members of a monotone chain** `0 = s₀ ⊆ ⋯ ⊆ sₙ` of
totally isotropic subspaces. -/
def ofChain (hs : Monotone s) (h0 : s 0 = ⊥) (hiso : ∀ i, IsTotallyIsotropic Q (s i)) :
    IsotropicFlag Q where
  len := (chainJumps s).card - 1
  sub k := s (chainIdx s k)
  sub_zero := by rw [chainIdx_zero, h0]
  strictMono _ _ h :=
    chain_lt_of_mem_chainJumps hs (chainIdx_mem s _) (chainIdx_strictMono s h)
  isotropic k := hiso _

variable (hs : Monotone s) (h0 : s 0 = ⊥) (hiso : ∀ i, IsTotallyIsotropic Q (s i))

theorem ofChain_sub (k : Fin ((ofChain hs h0 hiso).len + 1)) :
    (ofChain hs h0 hiso).sub k = s (chainIdx s k) := rfl

/-- The members of `ofChain` are the members of the chain. -/
theorem range_ofChain_sub : Set.range (ofChain hs h0 hiso).sub = Set.range s := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨k, -, hk⟩ := exists_chainIdx_le (s := s) i
    exact ⟨k, hk⟩

theorem ofChain_top : (ofChain hs h0 hiso).top = s (Fin.last n) := by
  obtain ⟨k, -, hk⟩ := exists_chainIdx_le (s := s) (Fin.last n)
  have hle : chainIdx s k ≤ chainIdx s (Fin.last _) :=
    (chainIdx_strictMono s).monotone (Fin.le_last k)
  change s (chainIdx s (Fin.last _)) = _
  exact le_antisymm (hs (Fin.le_last _)) (hk ▸ hs hle)

/-- **Consecutive members**: the conditions `A(s_{i+1}) ⊆ s_i` along the chain are the
conditions along `ofChain`, for `A` preserving every `s_i`. -/
theorem forall_ofChain_succ_iff (A : V → V) (hA : ∀ i, ∀ v ∈ s i, A v ∈ s i) :
    (∀ k : Fin (ofChain hs h0 hiso).len, ∀ v ∈ (ofChain hs h0 hiso).sub k.succ,
        A v ∈ (ofChain hs h0 hiso).sub k.castSucc) ↔
      ∀ i : Fin n, ∀ v ∈ s i.succ, A v ∈ s i.castSucc := by
  classical
  constructor
  · intro h i v hv
    by_cases he : s i.castSucc = s i.succ
    · exact he ▸ hA _ v hv
    · have hJ : i.succ ∈ chainJumps s := by
        simp only [chainJumps, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hj hje
        have hj' : j ≤ i.castSucc := Fin.le_castSucc_iff.2 hj
        exact he (le_antisymm (hs (Fin.castSucc_le_succ i)) (hje ▸ hs hj'))
      obtain ⟨l, hl⟩ := exists_chainIdx_eq s hJ
      have hl0 : l ≠ 0 := by
        rintro rfl
        rw [chainIdx_zero] at hl
        exact Fin.succ_ne_zero i hl.symm
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hl0
      have hk := h k v (by rw [ofChain_sub]; convert hv using 2; exact hl)
      rw [ofChain_sub] at hk
      have hlt : chainIdx s k.castSucc < i.succ :=
        hl ▸ chainIdx_strictMono s (Fin.castSucc_lt_succ (i := k))
      exact hs (Fin.le_castSucc_iff.2 hlt) hk
  · intro h k v hv
    rw [ofChain_sub] at hv ⊢
    set b := chainIdx s k.succ
    have hb0 : b ≠ 0 := by
      intro hb
      have := chainIdx_strictMono s (Fin.castSucc_lt_succ (i := k))
      rw [show chainIdx s k.succ = b from rfl, hb] at this
      exact Fin.not_lt_zero _ this
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 hb0
    have h1 := h i v (by rw [hi]; exact hv)
    obtain ⟨m, hm, hms⟩ := exists_chainIdx_le (s := s) i.castSucc
    have hmk : m ≤ k.castSucc := by
      have : chainIdx s m < chainIdx s k.succ := by
        rw [show chainIdx s k.succ = b from rfl, ← hi]
        exact lt_of_le_of_lt hm (Fin.castSucc_lt_succ (i := i))
      exact Fin.le_castSucc_iff.2 ((chainIdx_strictMono s).lt_iff_lt.1 this)
    exact hs ((chainIdx_strictMono s).monotone hmk) (hms ▸ h1)

variable [Invertible (2 : K)] [FiniteDimensional K V]

/-- **The stabilizer of `ofChain`** is the stabilizer of the chain. -/
theorem mem_flagStab_ofChain_iff {g : GSpin Q} :
    g ∈ flagStab (ofChain hs h0 hiso) ↔ ∀ i, ∀ v ∈ s i, specP Q g v ∈ s i := by
  rw [mem_flagStab_iff]
  constructor
  · intro h i v hv
    obtain ⟨k, -, hk⟩ := exists_chainIdx_le (s := s) i
    exact hk ▸ h k v (show v ∈ s (chainIdx s k) from hk ▸ hv)
  · intro h k v hv
    exact h _ v hv

/-- **The unipotent radical of `ofChain`** is cut out by the conditions of the chain. -/
theorem mem_flagUnip_ofChain_iff {g : GSpin Q} :
    g ∈ flagUnip (ofChain hs h0 hiso) ↔ (∀ i, ∀ v ∈ s i, specP Q g v ∈ s i) ∧
      (∀ i : Fin n, ∀ v ∈ s i.succ, specP Q g v - v ∈ s i.castSucc) ∧
      (∀ v ∈ (bform Q).orthogonal (s (Fin.last n)), specP Q g v - v ∈ s (Fin.last n)) ∧
      IsNilpotent (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1) := by
  change (g ∈ flagStab (ofChain hs h0 hiso) ∧ _ ∧ _ ∧ _) ↔ _
  rw [mem_flagStab_ofChain_iff, ofChain_top]
  refine and_congr_right fun hst => and_congr_left fun _ => ?_
  exact forall_ofChain_succ_iff hs h0 hiso (fun v => specP Q g v - v)
    (fun i v hv => sub_mem (hst i v hv) hv)

/-- **`K^× · N` for `ofChain`** (`flagUnipSO`): the conditions of the chain, without the
nilpotency condition. -/
theorem mem_flagUnipSO_ofChain_iff {g : GSpin Q} :
    g ∈ flagUnipSO (ofChain hs h0 hiso) ↔ (∀ i, ∀ v ∈ s i, specP Q g v ∈ s i) ∧
      (∀ i : Fin n, ∀ v ∈ s i.succ, specP Q g v - v ∈ s i.castSucc) ∧
      (∀ v ∈ (bform Q).orthogonal (s (Fin.last n)), specP Q g v - v ∈ s (Fin.last n)) := by
  change (g ∈ flagStab (ofChain hs h0 hiso) ∧ _ ∧ _) ↔ _
  rw [mem_flagStab_ofChain_iff, ofChain_top]
  refine and_congr_right fun hst => and_congr_left fun _ => ?_
  exact forall_ofChain_succ_iff hs h0 hiso (fun v => specP Q g v - v)
    (fun i v hv => sub_mem (hst i v hv) hv)

end IsotropicFlag

end Chain

end GSpinGGP
