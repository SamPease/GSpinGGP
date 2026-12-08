/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.OrbitChoiceLevi
import GSpinGGP.GGP.OrbitSpecQd
import GSpinGGP.GGP.LeviLieWeights
import GSpinGGP.GGP.LeviLie
import GSpinGGP.Foundations.InducedOrbit

/-!
# The orbit `O_x` along a Levi embedding: a witness

A step towards Thesis Lemma 7.3.1.
-/

noncomputable section

open Module CliffordAlgebra TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## Extending a split family of `W̃'_t` to `W'_{μ t}` -/

section Side

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
variable {V' : Type*} [AddCommGroup V'] [Module K V'] {Q' : QuadraticForm K V'}
variable {κ : Type*} [Fintype κ] {b : Basis κ K V} {wt : κ → ℤ} {Fl : IsotropicFlag Q}

/-- The weight-`α` space of a splitting lies in the `α`-th step of the weight filtration. -/
theorem wtSpan_le_flagWt (hs : IsFlagSplitting Fl b wt) (α : ℤ) :
    wtSpan b wt α ≤ flagWt Fl α := by
  unfold wtSpan
  rw [Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩
  simp only [Set.mem_ofPred_eq] at hi
  rw [← hi]
  exact hs.mem i

/-- The elements `C + N` with `C ∈ Lie(M_F)` commuting with `C(j)(C(W̃))` and with `c`, and
`N ∈ Lie(N_F)` commuting with `c`. -/
def leviUnipSum [Module.Finite K V] (j : Q' →qᵢ Q) (b : Basis κ K V) (wt : κ → ℤ)
    (Fl : IsotropicFlag Q) (c : CliffordAlgebra Q) :
    Submodule K (CliffordAlgebra Q) :=
  ((flagLeviLie Q b wt).toSubmodule ⊓
      (Subalgebra.centralizer K (Set.range (CliffordAlgebra.map j))).toSubmodule ⊓
      (Subalgebra.centralizer K {c}).toSubmodule) ⊔
    ((flagUnipLie Q Fl).toSubmodule ⊓ (Subalgebra.centralizer K {c}).toSubmodule)

variable {j : Q' →qᵢ Q}

omit [Fintype κ] in
/-- An element of `leviUnipSum` is `C + N` as in its definition. -/
theorem exists_of_mem_leviUnipSum [Module.Finite K V] {c Y : CliffordAlgebra Q}
    (h : Y ∈ leviUnipSum j b wt Fl c) :
    ∃ C N, Y = C + N ∧ C ∈ flagLeviLie Q b wt ∧
      (∀ z, Commute C (CliffordAlgebra.map j z)) ∧ Commute c C ∧
      N ∈ flagUnipLie Q Fl ∧ Commute c N := by
  obtain ⟨C, ⟨⟨hC1, hC2⟩, hC3⟩, N, ⟨hN1, hN2⟩, rfl⟩ := Submodule.mem_sup.1 h
  refine ⟨C, N, rfl, hC1, fun z => ?_, ?_, hN1, ?_⟩
  · exact ((Subalgebra.mem_centralizer_iff K).1 hC2 _ ⟨z, rfl⟩).symm
  · exact (Subalgebra.mem_centralizer_iff K).1 hC3 c rfl
  · exact (Subalgebra.mem_centralizer_iff K).1 hN2 c rfl

/-- **A product of two weight vectors of total weight `≥ 0`** fixed by `y` lies in
`leviUnipSum`: in `Lie(M_F)` (weight `0`; then both weights are nonzero, so both vectors are
orthogonal to `im j`) or in `Lie(N_F)` (weight `≥ 1`). -/
theorem ι_mul_ι_mem_leviUnipSum [Module.Finite K V] (hs : IsFlagSplitting Fl b wt)
    (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap) (y : GSpin Q) {α β : ℤ}
    (hαβ : 0 ≤ α + β) (hne : α + β = 0 → α ≠ 0) {x z : V} (hx : x ∈ wtSpan b wt α)
    (hz : z ∈ wtSpan b wt β) (hxy : x ∈ fixedSub y) (hzy : z ∈ fixedSub y) :
    ι Q x * ι Q z ∈ leviUnipSum j b wt Fl ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  have hcy : ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ ({_} : Set _) := rfl
  have hcen : ι Q x * ι Q z ∈ (Subalgebra.centralizer K
      {((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)}).toSubmodule :=
    (Subalgebra.mem_centralizer_iff K).2 fun g hg => by
      rw [Set.mem_singleton_iff.1 hg]
      exact (commute_ι_mul_ι_of_mem_fixedSub y hxy hzy).eq
  rcases hαβ.eq_or_lt with h | h
  · refine Submodule.mem_sup_left ⟨⟨ι_mul_ι_mem_flagLeviLie hs.orth h.symm hx hz, ?_⟩, hcen⟩
    have hα := hne h.symm
    have hβ : β ≠ 0 := by omega
    have horth : ∀ {u : V} {γ : ℤ}, γ ≠ 0 → u ∈ wtSpan b wt γ → ∀ w, bform Q (j w) u = 0 :=
      fun {u γ} hγ hu w => bform_eq_zero_of_mem_wtSpan hs.orth
        (by rw [h0]; exact ⟨w, rfl⟩) hu (by omega)
    refine (Subalgebra.mem_centralizer_iff K).2 ?_
    rintro _ ⟨c, rfl⟩
    exact (commute_ι_mul_ι_map j (horth hα hx) (horth hβ hz) c).eq.symm
  · refine Submodule.mem_sup_right ⟨ι_mul_ι_mem_flagUnipLie (by omega) (wtSpan_le_flagWt hs α hx)
      (wtSpan_le_flagWt hs β hz) (bform_eq_zero_of_mem_wtSpan hs.orth hx hz (by omega)), hcen⟩

/-- **Extending a split family across the nonzero weights** (Thesis Lemma 7.3.1, construction of
the witness): for a splitting `(b, wt)` of a flag of `V` with weight-zero space `im j`, a split
family `w` of `V'` fixed by `y'` extends to a split family `w₂` of `V` fixed by `μ y' = C(j) y'`,
of length `k + n` (`n` the number of positive weights): `w₂ = j ∘ w` on `|i| ≤ k`, then the
positive-weight basis vectors in nondecreasing weight order and their duals (`exists_hypWtData`,
`extFamily`).  Each new term `ι(w₂(i+1)) ι(w₂(−i))` of `regNil` has weight `≥ 0`, so
`regNil w₂ − C(j)(regNil w) ∈ leviUnipSum`. -/
theorem exists_extFamily_side [FiniteDimensional K V] (hQ : IsNondeg Q)
    (hj : IsNondeg Q') [Module.Finite K V'] (hs : IsFlagSplitting Fl b wt)
    (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap) (y' : GSpin Q') {w : ℤ → V'} {ν : K}
    {k : ℕ} (hw : IsSplitFamily Q' w ν k) (hwy : ∀ i, w i ∈ fixedSub y') :
    ∃ w₂ : ℤ → V, IsSplitFamily Q w₂ ν (k + Fintype.card {i // 0 < wt i}) ∧
      (∀ i, w₂ i ∈ fixedSub (GSpin.map j hj y')) ∧
      (∀ i : ℤ, |i| ≤ k → w₂ i = j (w i)) ∧
      (∀ i : ℤ, ¬ |i| ≤ k → ∀ v, bform Q (j v) (w₂ i) = 0) ∧
      regNil Q w₂ ν (k + Fintype.card {i // 0 < wt i}) -
          CliffordAlgebra.map j (regNil Q' w ν k) ∈
        leviUnipSum j b wt Fl ((GSpin.map j hj y' : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  classical
  obtain ⟨n, h, γ, hn, -, hh, hγ, hh0, hγpos, hγneg, hγmono⟩ := exists_hypWtData hQ hs.orth
  rw [hn]
  have hγne : ∀ a, a < 2 * n → γ a ≠ 0 := fun a ha => by
    by_cases h1 : a < n
    · have := hγpos a h1; omega
    · have e := hγneg (2 * n - 1 - a) (by omega)
      have := hγpos (2 * n - 1 - a) (by omega)
      rw [show 2 * n - 1 - (2 * n - 1 - a) = a by omega] at e
      omega
  have hjh : ∀ a v, bform Q (j v) (h a) = 0 := fun a v => by
    by_cases ha : a < 2 * n
    · exact bform_eq_zero_of_mem_wtSpan hs.orth (by rw [h0]; exact ⟨v, rfl⟩) (hγ a ha)
        (by simpa using hγne a ha)
    · rw [hh0 a (by omega), map_zero]
  have hy : ∀ a, h a ∈ fixedSub (GSpin.map j hj y') := fun a =>
    mem_fixedSub_map_of_orth j hj y' fun v => polar_eq_zero_of_bform_eq_zero (hjh a v)
  set w₁ : ℤ → V := fun i => j (w i) with hw₁def
  have hw₁ : IsSplitFamily Q w₁ ν k := hw.map_isometry j
  have hwh : ∀ i : ℤ, |i| ≤ k → ∀ a, a < 2 * n → bform Q (w₁ i) (h a) = 0 :=
    fun i _ a _ => hjh a (w i)
  have horth : ∀ i : ℤ, ¬ |i| ≤ k → ∀ v, bform Q (j v) (extFamily w₁ h ν k n i) = 0 := by
    intro i hi v
    simp only [extFamily]
    rw [ite_eq_right hi]
    split_ifs
    · rw [map_smul, hjh, smul_zero]
    · exact hjh _ v
  refine ⟨extFamily w₁ h ν k n, isSplitFamily_extFamily hw₁ hh hwh, fun i => ?_,
    fun i hi => by simp only [extFamily, ite_eq_left hi, w₁], horth, ?_⟩
  · by_cases hi : |i| ≤ k
    · simp only [extFamily, ite_eq_left hi, w₁]
      exact (map_mem_fixedSub_map_iff j hj y' (w i)).2 (hwy i)
    · exact mem_fixedSub_map_of_orth j hj y' fun v =>
        polar_eq_zero_of_bform_eq_zero (horth i hi v)
  have hfirst : ∑ i ∈ Finset.range k, (2 * ν)⁻¹ • (ι Q (extFamily w₁ h ν k n ((i : ℤ) + 1)) *
      ι Q (extFamily w₁ h ν k n (-(i : ℤ)))) = CliffordAlgebra.map j (regNil Q' w ν k) := by
    rw [regNil, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    simp only [extFamily]
    rw [ite_eq_left (by rw [abs_le]; constructor <;> omega), ite_eq_left (by rw [abs_le]; constructor <;> omega),
      map_smul, map_mul, map_apply_ι, map_apply_ι]
  rw [regNil, Finset.sum_range_add, hfirst, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun a ha => ?_
  have ha := Finset.mem_range.1 ha
  refine Submodule.smul_mem _ _ ?_
  have ep : extFamily w₁ h ν k n (((k + a : ℕ) : ℤ) + 1) = ν • h a := by
    simp only [extFamily]
    rw [ite_eq_right (by rw [abs_le]; omega), ite_eq_left (by omega)]
    congr 2
    omega
  rw [ep, map_smul, smul_mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · have en : extFamily w₁ h ν k n (-((k + 0 : ℕ) : ℤ)) = j (w (-(k : ℤ))) := by
      simp only [extFamily]
      rw [ite_eq_left (by rw [abs_le]; constructor <;> omega)]
      simp [w₁]
    rw [en]
    have h1 := hγpos 0 ha
    exact ι_mul_ι_mem_leviUnipSum hs h0 _ (α := γ 0) (β := 0) (by omega) (fun _ => by omega)
      (hγ 0 (by omega)) (by rw [h0]; exact ⟨_, rfl⟩) (hy 0)
      ((map_mem_fixedSub_map_iff j hj y' _).2 (hwy _))
  · have en : extFamily w₁ h ν k n (-((k + a : ℕ) : ℤ)) = h (2 * n - a) := by
      simp only [extFamily]
      rw [ite_eq_right (by rw [abs_le]; omega), ite_eq_right (by omega)]
      congr 1
      omega
    rw [en]
    have hγ' : γ (2 * n - a) = -γ (a - 1) := by
      have := hγneg (a - 1) (by omega)
      rwa [show 2 * n - 1 - (a - 1) = 2 * n - a by omega] at this
    have h1 := hγpos a ha
    have h2 := hγmono (a - 1) a (by omega) ha
    exact ι_mul_ι_mem_leviUnipSum hs h0 _ (α := γ a) (β := γ (2 * n - a))
      (by rw [hγ']; omega) (fun _ => by omega) (hγ a (by omega)) (hγ _ (by omega)) (hy a) (hy _)

/-- **A split family of `j(V')^⊥` alone** (used when `V'_{y'} = 0`): for `n ≥ 1` positive
weights and any `ν ≠ 0`, the hyperbolic weight vectors `h_a` of `exists_hypWtData` give the split
family `w₀ = h₀ + (ν/2) h_{2n−1}`, extended by `h₁, …, h_{2n−2}` (`extFamily`), of length `n − 1`,
with the anisotropic vector `d₀ = h₀ − (ν/2) h_{2n−1}` orthogonal to it; again every term of
`regNil` has weight `≥ 0`. -/
theorem exists_orthFamily_side [FiniteDimensional K V] (hQ : IsNondeg Q) (hj : IsNondeg Q')
    [Module.Finite K V'] (hs : IsFlagSplitting Fl b wt)
    (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap) (y' : GSpin Q') {ν : K} (hν : ν ≠ 0)
    (hn : 0 < Fintype.card {i // 0 < wt i}) :
    ∃ (w₂ : ℤ → V) (d₀ : V), IsSplitFamily Q w₂ ν (Fintype.card {i // 0 < wt i} - 1) ∧
      (∀ i, w₂ i ∈ fixedSub (GSpin.map j hj y')) ∧ d₀ ∈ fixedSub (GSpin.map j hj y') ∧
      Q d₀ ≠ 0 ∧
      (∀ i : ℤ, |i| ≤ (Fintype.card {i // 0 < wt i} - 1 : ℕ) → bform Q (w₂ i) d₀ = 0) ∧
      regNil Q w₂ ν (Fintype.card {i // 0 < wt i} - 1) ∈
        leviUnipSum j b wt Fl ((GSpin.map j hj y' : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  classical
  obtain ⟨n, h, γ, hn', -, hh, hγ, hh0, hγpos, hγneg, hγmono⟩ := exists_hypWtData hQ hs.orth
  rw [hn'] at hn ⊢
  have hjh : ∀ a v, bform Q (j v) (h a) = 0 := fun a v => by
    by_cases ha : a < 2 * n
    · refine bform_eq_zero_of_mem_wtSpan hs.orth (by rw [h0]; exact ⟨v, rfl⟩) (hγ a ha) ?_
      by_cases h1 : a < n
      · have := hγpos a h1; omega
      · have e := hγneg (2 * n - 1 - a) (by omega)
        have := hγpos (2 * n - 1 - a) (by omega)
        rw [show 2 * n - 1 - (2 * n - 1 - a) = a by omega] at e
        omega
    · rw [hh0 a (by omega), map_zero]
  have hy : ∀ a, h a ∈ fixedSub (GSpin.map j hj y') := fun a =>
    mem_fixedSub_map_of_orth j hj y' fun v => polar_eq_zero_of_bform_eq_zero (hjh a v)
  have hQb : ∀ x, bform Q x x = Q x := fun x => QuadraticMap.associated_eq_self_apply K Q x
  set c : K := ν / 2 with hc
  have h2c : 2 * c = ν := by rw [hc]; field_simp
  set e := h (2 * n - 1)
  have b00 : bform Q (h 0) (h 0) = 0 := by rw [hh 0 0 (by omega) (by omega), ite_eq_right (by omega)]
  have bee : bform Q e e = 0 := by rw [hh _ _ (by omega) (by omega), ite_eq_right (by omega)]
  have b0e : bform Q (h 0) e = 1 := by rw [hh _ _ (by omega) (by omega), ite_eq_left (by omega)]
  have be0 : bform Q e (h 0) = 1 := by rw [bform_comm, b0e]
  set w₀ := h 0 + c • e
  set d₀ := h 0 - c • e
  let h' : ℕ → V := fun a => h (a + 1)
  have hh' : ∀ a c', a < 2 * (n - 1) → c' < 2 * (n - 1) →
      bform Q (h' a) (h' c') = if a + c' + 1 = 2 * (n - 1) then 1 else 0 := fun a c' ha hc' => by
    simp only [h']
    rw [hh _ _ (by omega) (by omega)]
    by_cases hac : a + c' + 1 = 2 * (n - 1)
    · rw [ite_eq_left (by omega), ite_eq_left hac]
    · rw [ite_eq_right (by omega), ite_eq_right hac]
  have bh0 : ∀ a, a < 2 * (n - 1) → bform Q (h 0) (h' a) = 0 := fun a ha => by
    simp only [h']; rw [hh _ _ (by omega) (by omega), ite_eq_right (by omega)]
  have bhe : ∀ a, a < 2 * (n - 1) → bform Q e (h' a) = 0 := fun a ha => by
    simp only [h', e]; rw [hh _ _ (by omega) (by omega), ite_eq_right (by omega)]
  have hww : bform Q w₀ w₀ = ν := by
    simp only [w₀, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, b00, bee, b0e,
      be0, smul_eq_mul]
    rw [← h2c]; ring
  have hmid : IsSplitFamily Q (fun _ => w₀) ν 0 := fun i i' hi hi' => by
    have : i = 0 := by rw [abs_le] at hi; omega
    have : i' = 0 := by rw [abs_le] at hi'; omega
    subst_vars
    simpa using hww
  have hwh : ∀ i : ℤ, |i| ≤ (0 : ℕ) → ∀ a, a < 2 * (n - 1) → bform Q w₀ (h' a) = 0 :=
    fun _ _ a ha => by
      simp only [w₀, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, bh0 a ha,
        bhe a ha, smul_zero, add_zero]
  have hfam := isSplitFamily_extFamily hmid hh' hwh
  rw [zero_add] at hfam
  have hmem : ∀ i, extFamily (fun _ => w₀) h' ν 0 (n - 1) i ∈ fixedSub (GSpin.map j hj y') := by
    intro i
    simp only [extFamily]
    split_ifs
    · exact add_mem (hy 0) (Submodule.smul_mem _ _ (hy _))
    · exact Submodule.smul_mem _ _ (hy _)
    · exact hy _
  have hwd : bform Q w₀ d₀ = 0 := by
    simp only [w₀, d₀, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      b00, bee, b0e, be0, smul_eq_mul]
    ring
  have hdd : Q d₀ ≠ 0 := by
    have hval : bform Q d₀ d₀ = -ν := by
      simp only [d₀, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, b00, bee, b0e,
        be0, smul_eq_mul]
      rw [← h2c]; ring
    rw [← hQb, hval]
    exact neg_ne_zero.2 hν
  have hd0 : ∀ a, a < 2 * (n - 1) → bform Q (h' a) d₀ = 0 := fun a ha => by
    simp only [d₀, map_sub, map_smul, smul_eq_mul]
    rw [bform_comm Q (h' a) (h 0), bh0 a ha, bform_comm Q (h' a) e, bhe a ha]
    simp
  refine ⟨_, d₀, hfam, hmem, sub_mem (hy 0) (Submodule.smul_mem _ _ (hy _)), hdd, fun i hi => ?_,
    ?_⟩
  · simp only [extFamily]
    split_ifs with h1 h2
    · exact hwd
    · rw [map_smul, LinearMap.smul_apply, hd0 _ (by rw [abs_le] at hi h1; omega), smul_zero]
    · exact hd0 _ (by rw [abs_le] at hi h1; omega)
  · refine Submodule.sum_mem _ fun a ha => ?_
    have ha := Finset.mem_range.1 ha
    refine Submodule.smul_mem _ _ ?_
    have ep : extFamily (fun _ => w₀) h' ν 0 (n - 1) ((a : ℤ) + 1) = ν • h (a + 1) := by
      simp only [extFamily, h']
      rw [ite_eq_right (by rw [abs_le]; omega), ite_eq_left (by omega)]
      congr 3
      omega
    rw [ep, map_smul, smul_mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    have g1 := hγpos (a + 1) (by omega)
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · have en : extFamily (fun _ => w₀) h' ν 0 (n - 1) (-((0 : ℕ) : ℤ)) = w₀ := by
        simp [extFamily]
      rw [en, map_add, map_smul, mul_add, mul_smul_comm]
      have g0 := hγpos 0 (by omega)
      have g01 := hγmono 0 1 (by omega) (by omega)
      have ge : γ (2 * n - 1) = -γ 0 := by simpa using hγneg 0 (by omega)
      refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
      · exact ι_mul_ι_mem_leviUnipSum hs h0 _ (α := γ 1) (β := γ 0) (by omega) (fun _ => by omega)
          (hγ 1 (by omega)) (hγ 0 (by omega)) (hy 1) (hy 0)
      · exact ι_mul_ι_mem_leviUnipSum hs h0 _ (α := γ 1) (β := γ (2 * n - 1))
          (by rw [ge]; omega) (fun _ => by omega) (hγ 1 (by omega)) (hγ _ (by omega)) (hy 1) (hy _)
    · have en : extFamily (fun _ => w₀) h' ν 0 (n - 1) (-(a : ℤ)) = h (2 * n - 1 - a) := by
        simp only [extFamily, h']
        rw [ite_eq_right (by rw [abs_le]; omega), ite_eq_right (by omega)]
        congr 1
        omega
      rw [en]
      have ge : γ (2 * n - 1 - a) = -γ a := hγneg a (by omega)
      have gm := hγmono a (a + 1) (by omega) (by omega)
      have ga := hγpos a (by omega)
      exact ι_mul_ι_mem_leviUnipSum hs h0 _ (α := γ (a + 1)) (β := γ (2 * n - 1 - a))
        (by rw [ge]; omega) (fun _ => by omega) (hγ _ (by omega)) (hγ _ (by omega)) (hy _) (hy _)

end Side

end GSpinGGP
