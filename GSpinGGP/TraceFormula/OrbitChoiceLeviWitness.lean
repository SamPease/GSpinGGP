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

/-- **`dim W'_{μ y'} = dim W̃'_{y'} + dim j(W̃)^⊥`** (`fixedSub_map_eq`; the two summands are
disjoint as `im j ∩ (im j)^⊥ = 0`). -/
theorem finrank_fixedSub_map [FiniteDimensional K V] [FiniteDimensional K V'] (hj : IsNondeg Q')
    (y' : GSpin Q') :
    finrank K (fixedSub (GSpin.map j hj y')) = finrank K (fixedSub y') +
      finrank K ((bform Q).orthogonal (LinearMap.range j.toLinearMap)) := by
  have hd : Disjoint ((fixedSub y').map j.toLinearMap)
      ((bform Q).orthogonal (LinearMap.range j.toLinearMap)) :=
    (isCompl_range_orthogonal j hj).disjoint.mono_left (LinearMap.map_le_range)
  have h := Submodule.finrank_sup_add_finrank_inf_eq ((fixedSub y').map j.toLinearMap)
    ((bform Q).orthogonal (LinearMap.range j.toLinearMap))
  rw [disjoint_iff.1 hd, finrank_bot, add_zero,
    ← (Submodule.equivMapOfInjective _ (injective_of_isNondeg j hj) _).finrank_eq] at h
  rw [fixedSub_map_eq j hj y', h]

/-- `X` is a nilpotent element of `gspin(V)_y` whose centralizer has at most the minimal dimension
(the output of `side_regNil_bound`, the input of `exists_nilReg_of_sides`). -/
abbrev IsSideRegNil [FiniteDimensional K V] (Q : QuadraticForm K V) (y : GSpin Q)
    (X : CliffordAlgebra Q) : Prop :=
  X ∈ lieCentralizer (gspin Q) ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∧
    IsNilpotent X ∧
    finrank K (lieCentralizer (lieCentralizer (gspin Q) ((y : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q)) X) ≤ finrank K (fixedSub y) / 2 +
        finrank K ↥(soCent Q (specP Q y : Module.End K V) ⊓ killSub (fixedSub y)) + 1

/-- `side_regNil_bound` for a family of `V` with values in `V'_y`. -/
theorem side_regNil_bound' [CharZero K] [FiniteDimensional K V] (hQ : IsNondeg Q) (y : GSpin Q)
    (hc : IsCompl (fixedSub y) ((bform Q).orthogonal (fixedSub y))) {w : ℤ → V} {ν : K} {k : ℕ}
    (hν : ν ≠ 0) (hw : IsSplitFamily Q w ν k) (hwy : ∀ i, w i ∈ fixedSub y)
    (hdim : finrank K (fixedSub y) ≤ 2 * k + 2) : IsSideRegNil Q y (regNil Q w ν k) :=
  side_regNil_bound hQ y hc (w := fun i => ⟨w i, hwy i⟩) hν
    (fun i i' hi hi' => by rw [bform_comp_subtype]; exact hw i i' hi hi') hdim

/-- `0` is a regular element of a side with `V'_y = 0` (the second case of
`exists_side_regNil`). -/
theorem side_zero_bound [CharZero K] [FiniteDimensional K V] (hQ : IsNondeg Q) (y : GSpin Q)
    (hc : IsCompl (fixedSub y) ((bform Q).orthogonal (fixedSub y)))
    (h0 : finrank K (fixedSub y) = 0) : IsSideRegNil Q y 0 := by
  have hXm : (0 : CliffordAlgebra Q) ∈
      lieCentralizer (gspin Q) ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) :=
    Submodule.zero_mem (lieCentralizer (gspin Q) _).toSubmodule
  have h : ∀ a ∈ (fixedSub y), adV Q 0 a ∈ (fixedSub y) := fun a _ => by
    rw [map_zero]; exact Submodule.zero_mem _
  have h1 := finrank_lieCentralizer_fixed_le hQ y hc hXm h
  have h2 := Submodule.finrank_le (soCent (Q.comp (fixedSub y).subtype) ((adV Q 0).restrict h))
  rw [Module.finrank_linearMap, h0, mul_zero] at h2
  exact ⟨hXm, IsNilpotent.zero, by omega⟩

end Side

/-! ## A side of `μ t` from a side of `t` -/

section SidePair

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V}
variable {V' : Type*} [AddCommGroup V'] [Module F V'] [FiniteDimensional F V']
  {Q' : QuadraticForm F V'}
variable {κ : Type*} [Fintype κ] {b : Basis κ F V} {wt : κ → ℤ} {Fl : IsotropicFlag Q}
  {j : Q' →qᵢ Q}

/-- **The side of `μ y'` built from a split family of `V'_{y'}`** (`exists_extFamily_side`): a
regular element `Y` of `gspin(V)_{μ y'}` with `Y − C(j)(regNil w) ∈ leviUnipSum`, in Luo's orbit
`O_ν` on `V'_{μ y'}` whenever `regNil w` is in `O_ν` on `V'_{y'}` via an anisotropic `d₀`. -/
theorem exists_side_lift (hQ : IsNondeg Q) (hj : IsNondeg Q') (hs : IsFlagSplitting Fl b wt)
    (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap) {y' : GSpin Q'} {y : GSpin Q}
    (hy : GSpin.map j hj y' = y) (hc : IsCompl (fixedSub y) ((bform Q).orthogonal (fixedSub y)))
    {w : ℤ → V'} {ν : F} {k : ℕ} (hν : ν ≠ 0) (hw : IsSplitFamily Q' w ν k)
    (hwy : ∀ i, w i ∈ fixedSub y') (hdim : finrank F (fixedSub y') ≤ 2 * k + 2) :
    ∃ Y, IsSideRegNil Q y Y ∧
      Y - CliffordAlgebra.map j (regNil Q' w ν k) ∈
        leviUnipSum j b wt Fl ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∧
      ∀ d₀ ∈ fixedSub y', Q' d₀ ≠ 0 → (∀ i : ℤ, |i| ≤ k → bform Q' (w i) d₀ = 0) →
        finrank F (fixedSub y') = 2 * k + 2 → IsInOrbitNu Q (fixedSub y) ν (adV Q Y) := by
  subst hy
  obtain ⟨w₂, hw₂, hmem, heq, hort, hrest⟩ :=
    exists_extFamily_side (Fl := Fl) hQ hj hs h0 y' hw hwy
  have hfd : finrank F (fixedSub (GSpin.map j hj y')) =
      finrank F (fixedSub y') + 2 * Fintype.card {i // 0 < wt i} := by
    rw [finrank_fixedSub_map hj y', finrank_orthogonal_range_of_wtSpan_zero hQ hs.orth j hj h0]
  refine ⟨_, side_regNil_bound' hQ _ hc hν hw₂ hmem (by omega), hrest,
    fun d₀ hd hQd hdw hdim' => ?_⟩
  refine isInOrbitNu_regNil_of_le hw₂ hν (d₀ := j d₀) (by rw [j.map_app]; exact hQd)
    (fun i hi => ?_) ((map_mem_fixedSub_map_iff j hj y' d₀).2 hd) (fun i _ => hmem i) (by omega)
  by_cases hik : |i| ≤ k
  · rw [heq i hik, bform_isometry]; exact hdw i hik
  · rw [bform_comm, hort i hik]

/-- **The side of `μ y'` when `V'_{y'} = 0`** (`exists_orthFamily_side`, or `0` if also
`V'_{μ y'} = 0`). -/
theorem exists_side_lift_zero (hQ : IsNondeg Q) (hj : IsNondeg Q') (hs : IsFlagSplitting Fl b wt)
    (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap) {y' : GSpin Q'} {y : GSpin Q}
    (hy : GSpin.map j hj y' = y) (hc : IsCompl (fixedSub y) ((bform Q).orthogonal (fixedSub y)))
    (hy0 : finrank F (fixedSub y') = 0) {ν : F} (hν : ν ≠ 0) :
    ∃ Y, IsSideRegNil Q y Y ∧
      Y ∈ leviUnipSum j b wt Fl ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∧
      (0 < finrank F (fixedSub y) → IsInOrbitNu Q (fixedSub y) ν (adV Q Y)) := by
  subst hy
  have hfd : finrank F (fixedSub (GSpin.map j hj y')) = 2 * Fintype.card {i // 0 < wt i} := by
    rw [finrank_fixedSub_map hj y', finrank_orthogonal_range_of_wtSpan_zero hQ hs.orth j hj h0,
      hy0, zero_add]
  rcases Nat.eq_zero_or_pos (Fintype.card {i // 0 < wt i}) with hn | hn
  · exact ⟨0, side_zero_bound hQ _ hc (by omega), Submodule.zero_mem _, fun h => by omega⟩
  · obtain ⟨w₂, d₀, hw₂, hmem, hd, hQd, hdw, hrest⟩ :=
      exists_orthFamily_side (Fl := Fl) hQ hj hs h0 y' hν hn
    exact ⟨_, side_regNil_bound' hQ _ hc hν hw₂ hmem (by omega), hrest, fun _ =>
      isInOrbitNu_regNil_of_le hw₂ hν hQd hdw hd (fun i _ => hmem i) (by omega)⟩

/-- **Regular elements of a side of `t` and of `μ t`, in Luo's orbits**: from a split family of
`V'_{y'}` in `O_ν` (via `d₀`). -/
theorem exists_side_pair_orbit (hQ : IsNondeg Q) (hj : IsNondeg Q') (hs : IsFlagSplitting Fl b wt)
    (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap) {y' : GSpin Q'} {y : GSpin Q}
    (hy : GSpin.map j hj y' = y)
    (hc' : IsCompl (fixedSub y') ((bform Q').orthogonal (fixedSub y')))
    (hc : IsCompl (fixedSub y) ((bform Q).orthogonal (fixedSub y)))
    {w : ℤ → V'} {ν : F} {k : ℕ} (hν : ν ≠ 0) (hw : IsSplitFamily Q' w ν k)
    (hwy : ∀ i, w i ∈ fixedSub y') {d₀ : V'} (hd : d₀ ∈ fixedSub y') (hQd : Q' d₀ ≠ 0)
    (hdw : ∀ i : ℤ, |i| ≤ k → bform Q' (w i) d₀ = 0)
    (hdim : finrank F (fixedSub y') = 2 * k + 2) :
    ∃ X' Y, IsSideRegNil Q' y' X' ∧ IsSideRegNil Q y Y ∧
      Y - CliffordAlgebra.map j X' ∈
        leviUnipSum j b wt Fl ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∧
      IsInOrbitNu Q' (fixedSub y') ν (adV Q' X') ∧ IsInOrbitNu Q (fixedSub y) ν (adV Q Y) := by
  obtain ⟨Y, hY, hYr, hYo⟩ := exists_side_lift hQ hj hs h0 hy hc hν hw hwy hdim.le
  exact ⟨_, Y, side_regNil_bound' hj y' hc' hν hw hwy hdim.le, hY, hYr,
    isInOrbitNu_regNil_of_le hw hν hQd hdw hd (fun i _ => hwy i) hdim, hYo d₀ hd hQd hdw hdim⟩

/-- **Regular elements of a side of `t` and of `μ t`, when `V'_{y'} = 0`**, the second in Luo's
orbit `O_ν` (any `ν ≠ 0`) if `V'_{μ y'} ≠ 0`. -/
theorem exists_side_pair_zero (hQ : IsNondeg Q) (hj : IsNondeg Q') (hs : IsFlagSplitting Fl b wt)
    (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap) {y' : GSpin Q'} {y : GSpin Q}
    (hy : GSpin.map j hj y' = y)
    (hc' : IsCompl (fixedSub y') ((bform Q').orthogonal (fixedSub y')))
    (hc : IsCompl (fixedSub y) ((bform Q).orthogonal (fixedSub y)))
    (hy0 : finrank F (fixedSub y') = 0) {ν : F} (hν : ν ≠ 0) :
    ∃ X' Y, IsSideRegNil Q' y' X' ∧ IsSideRegNil Q y Y ∧
      Y - CliffordAlgebra.map j X' ∈
        leviUnipSum j b wt Fl ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∧
      (0 < finrank F (fixedSub y) → IsInOrbitNu Q (fixedSub y) ν (adV Q Y)) := by
  obtain ⟨Y, hY, hYr, hYo⟩ := exists_side_lift_zero hQ hj hs h0 hy hc hy0 hν
  exact ⟨0, Y, side_zero_bound hj y' hc' hy0, hY, by rwa [map_zero, sub_zero], hYo⟩

/-- **Regular elements of a side of `t` and of `μ t`** for `V'_{y'}` quasi-split
(`exists_isSplitFamily_of_quasiSplit`, `exists_side_pair_zero`). -/
theorem exists_side_pair (hQ : IsNondeg Q) (hj : IsNondeg Q') (hs : IsFlagSplitting Fl b wt)
    (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap) {y' : GSpin Q'} {y : GSpin Q}
    (hy : GSpin.map j hj y' = y)
    (hc' : IsCompl (fixedSub y') ((bform Q').orthogonal (fixedSub y')))
    (hc : IsCompl (fixedSub y) ((bform Q).orthogonal (fixedSub y)))
    (hqs : IsQuasiSplitQF (Q'.comp (fixedSub y').subtype)) :
    ∃ X' Y, IsSideRegNil Q' y' X' ∧ IsSideRegNil Q y Y ∧
      Y - CliffordAlgebra.map j X' ∈
        leviUnipSum j b wt Fl ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  have hQA : IsNondeg (Q'.comp (fixedSub y').subtype) := isNondeg_comp_subtype_of_isCompl hc'
  by_cases hpos : 0 < finrank F (fixedSub y')
  · obtain ⟨w, ν, k, hν, hw, hdim⟩ := exists_isSplitFamily_of_quasiSplit hQA hqs hpos
    have hw' : IsSplitFamily Q' (fun i => (w i : V')) ν k := fun i i' hi hi' =>
      (bform_comp_subtype _ _ _ _).symm.trans (hw i i' hi hi')
    obtain ⟨Y, hY, hYr, -⟩ := exists_side_lift hQ hj hs h0 hy hc hν hw' (fun i => (w i).property) hdim
    exact ⟨_, Y, side_regNil_bound' hj y' hc' hν hw' (fun i => (w i).property) hdim, hY, hYr⟩
  · obtain ⟨X', Y, h1, h2, h3, -⟩ :=
      exists_side_pair_zero hQ hj hs h0 hy hc' hc (by omega) (one_ne_zero (α := F))
    exact ⟨X', Y, h1, h2, h3⟩

end SidePair

/-! ## The discriminant `ν` along a Levi embedding -/

section Nu

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

theorem nondegenerate_splitOddForm_zero {ν : F} (hν : ν ≠ 0) :
    (splitOddForm 0 ν).Nondegenerate :=
  (QuadraticMap.nondegenerate_associated_iff (Q := splitOddForm 0 ν)).1
    (isNondeg_splitOddForm 0 hν)

/-- `[Z_{r,ν}] = r [H] + [⟨ν⟩]` (`splitOddIso`). -/
theorem formClass_splitOddForm (r : ℕ) {ν : F} (hν : ν ≠ 0) :
    formClass (splitOddForm r ν)
        ((QuadraticMap.nondegenerate_associated_iff (Q := splitOddForm r ν)).1
          (isNondeg_splitOddForm r hν)) =
      r • hyperbolicClass F +
        formClass (splitOddForm 0 ν) (nondegenerate_splitOddForm_zero hν) := by
  rw [← formClass_hypForm, ← formClass_prod _ (nondegenerate_hypForm r), eq_comm, formClass_eq_iff]
  exact ⟨LeviAux.splitOddIso r hν⟩

/-- `⟨a⟩ ≅ ⟨b⟩` forces `a = c² b`. -/
theorem exists_sq_mul_of_formClass_eq {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : formClass (splitOddForm 0 a) (nondegenerate_splitOddForm_zero ha) =
      formClass (splitOddForm 0 b) (nondegenerate_splitOddForm_zero hb)) :
    ∃ c : F, c ≠ 0 ∧ a = c ^ 2 * b := by
  obtain ⟨e⟩ := (formClass_eq_iff _ _ _ _).1 h
  have hv := e.symm.map_app (fun _ => 1)
  rw [LeviAux.splitOddForm_zero_apply', LeviAux.splitOddForm_zero_apply', mul_one, mul_one] at hv
  generalize e.symm (fun _ => 1) 0 = t at hv
  have ht : t ≠ 0 := fun h0 => hb (by rw [← hv, h0]; ring)
  exact ⟨t⁻¹, inv_ne_zero ht, by rw [← hv]; field_simp⟩

/-- `⟨a⟩ ⊥ ⟨b⟩ ≅ H` forces `a = −c² b`. -/
theorem exists_sq_mul_neg_of_formClass_eq {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : formClass ((splitOddForm 0 a).prod (splitOddForm 0 b))
        ((nondegenerate_splitOddForm_zero ha).prod (nondegenerate_splitOddForm_zero hb)) =
      1 • hyperbolicClass F) :
    ∃ c : F, c ≠ 0 ∧ a = c ^ 2 * -b := by
  rw [← formClass_hypForm, formClass_eq_iff] at h
  obtain ⟨e⟩ := h
  set u : Fin (2 * 1) → F := Pi.single 0 1
  have hu : u ≠ 0 := fun h0 => by simpa [u] using congrFun h0 0
  obtain ⟨v, hvdef⟩ : ∃ v, v = e.symm u := ⟨_, rfl⟩
  have hv := e.symm.map_app u
  rw [← hvdef] at hv
  have hu1 : u 1 = 0 := by simp [u]
  have hv' : a * (v.1 0 * v.1 0) + b * (v.2 0 * v.2 0) = 0 := by
    have h' := hv
    simp only [QuadraticMap.prod_apply, LeviAux.splitOddForm_zero_apply',
      LeviAux.hypForm_one_apply] at h'
    rw [h', hu1]
    simp
  have hv0 : v ≠ 0 := fun h0 => hu (e.symm.injective (by
    change e.symm u = e.symm 0
    rw [← hvdef, h0, map_zero]))
  have h1 : v.1 0 ≠ 0 := by
    intro h1
    have h2 : v.2 0 = 0 := by
      have : b * (v.2 0 * v.2 0) = 0 := by rw [h1] at hv'; linear_combination hv'
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hb
      · exact mul_self_eq_zero.1 h
    exact hv0 (Prod.ext (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h1)
      (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h2))
  have h2 : v.2 0 ≠ 0 := by
    intro h2
    have : a * (v.1 0 * v.1 0) = 0 := by rw [h2] at hv'; linear_combination hv'
    rcases mul_eq_zero.1 this with h | h
    · exact ha h
    · exact h1 (mul_self_eq_zero.1 h)
  refine ⟨v.2 0 / v.1 0, div_ne_zero h2 h1, ?_⟩
  field_simp
  linear_combination hv'

end Nu

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

theorem formClass_QV (d : GGPData F) :
    formClass d.QV ((isNondeg_iff_nondegenerate _).1 d.nondeg_QV) =
      formClass d.QW ((isNondeg_iff_nondegenerate _).1 d.nondeg) +
        formClass d.QZ d.nondegenerate_QZ :=
  formClass_prod _ _ _ _

theorem formClass_QZ (d : GGPData F) :
    formClass d.QZ d.nondegenerate_QZ = d.r • hyperbolicClass F +
      formClass (splitOddForm 0 (d.ν : F)) (nondegenerate_splitOddForm_zero d.ν.ne_zero) :=
  formClass_splitOddForm d.r d.ν.ne_zero

/-- **`ν` along a Levi embedding** (first disjunct of `LeviSpec`): if the weight-zero spaces of a
flag Levi datum are `im j_W`, `im j_V` (`j_W : W̃ → W`, `j_V : Ṽ → V`), then `ν ≡ ν̃` modulo
squares.  Indeed `W ≅ H^a ⊥ W̃`, `V ≅ H^b ⊥ Ṽ` (`formClass_eq_of_wtSpan_zero`), so
`H^a ⊥ Z ≅ H^b ⊥ Z̃` by cancellation of `W̃`; with `Z ≅ H^r ⊥ ⟨ν⟩` and dimensions,
`⟨ν⟩ ≅ ⟨ν̃⟩`. -/
theorem exists_nu_eq_sq_mul (L : d.FlagLeviDatum) {d' : GGPData F} (jW : d'.QW →qᵢ d.QW)
    (jV : d'.QV →qᵢ d.QV) (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap) :
    ∃ c : F, c ≠ 0 ∧ (d.ν : F) = c ^ 2 * d'.ν := by
  have cW := formClass_eq_of_wtSpan_zero d.nondeg L.hsW.orth jW d'.nondeg hW0
  have cV := formClass_eq_of_wtSpan_zero d.nondeg_QV L.hsV.orth jV d'.nondeg_QV hV0
  rw [formClass_QV, formClass_QV] at cV
  set nW := Fintype.card {i // 0 < L.wtW i}
  set nV := Fintype.card {i // 0 < L.wtV i}
  have key : (nW + d.r) • hyperbolicClass F +
        formClass (splitOddForm 0 (d.ν : F)) (nondegenerate_splitOddForm_zero d.ν.ne_zero) =
      (nV + d'.r) • hyperbolicClass F +
        formClass (splitOddForm 0 (d'.ν : F)) (nondegenerate_splitOddForm_zero d'.ν.ne_zero) := by
    rw [add_nsmul, add_nsmul, add_assoc, add_assoc, ← formClass_QZ, ← formClass_QZ]
    apply add_left_cancel (a := formClass d'.QW ((isNondeg_iff_nondegenerate _).1 d'.nondeg))
    rw [show formClass d'.QW ((isNondeg_iff_nondegenerate _).1 d'.nondeg) +
        (nW • hyperbolicClass F + formClass d.QZ d.nondegenerate_QZ) =
      formClass d.QW ((isNondeg_iff_nondegenerate _).1 d.nondeg) +
        formClass d.QZ d.nondegenerate_QZ by rw [cW]; abel, cV]
    abel
  have hr := congrArg RegularFormClass.rank key
  simp only [RegularFormClass.rank_add, rank_nsmul_hyperbolicClass, rank_formClass,
    Module.finrank_fin_fun] at hr
  rw [show nV + d'.r = nW + d.r by omega] at key
  exact exists_sq_mul_of_formClass_eq d.ν.ne_zero d'.ν.ne_zero (add_left_cancel key)

/-- **`ν` along a swapped Levi embedding** (second disjunct of `LeviSpec`, `j_W : Ṽ → W`,
`j_V : W̃ → V`): `ν ≡ −ν̃` modulo squares (Waldspurger's `ν₀ = −ν̃₀`).  Here
`H^a ⊥ Z̃ ⊥ Z ≅ H^b`, so `⟨ν⟩ ⊥ ⟨ν̃⟩ ≅ H`. -/
theorem exists_nu_eq_sq_mul_neg (L : d.FlagLeviDatum) {d' : GGPData F} (jW : d'.QV →qᵢ d.QW)
    (jV : d'.QW →qᵢ d.QV) (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap) :
    ∃ c : F, c ≠ 0 ∧ (d.ν : F) = c ^ 2 * -(d'.ν : F) := by
  have cW := formClass_eq_of_wtSpan_zero d.nondeg L.hsW.orth jW d'.nondeg_QV hW0
  have cV := formClass_eq_of_wtSpan_zero d.nondeg_QV L.hsV.orth jV d'.nondeg hV0
  rw [formClass_QV] at cV cW
  set nW := Fintype.card {i // 0 < L.wtW i}
  set nV := Fintype.card {i // 0 < L.wtV i}
  have key : (nW + d.r + d'.r) • hyperbolicClass F +
      (formClass (splitOddForm 0 (d.ν : F)) (nondegenerate_splitOddForm_zero d.ν.ne_zero) +
        formClass (splitOddForm 0 (d'.ν : F)) (nondegenerate_splitOddForm_zero d'.ν.ne_zero)) =
      nV • hyperbolicClass F := by
    apply add_left_cancel (a := formClass d'.QW ((isNondeg_iff_nondegenerate _).1 d'.nondeg))
    calc _ = formClass d.QW ((isNondeg_iff_nondegenerate _).1 d.nondeg) +
          formClass d.QZ d.nondegenerate_QZ := by
          rw [cW, formClass_QZ, formClass_QZ, add_nsmul, add_nsmul]; abel
      _ = _ := by rw [cV]; abel
  have hr := congrArg RegularFormClass.rank key
  simp only [RegularFormClass.rank_add, rank_nsmul_hyperbolicClass, rank_formClass,
    Module.finrank_fin_fun] at hr
  rw [show nV = (nW + d.r + d'.r) + 1 by omega,
    add_nsmul (hyperbolicClass F) (nW + d.r + d'.r) 1] at key
  have key' := add_left_cancel key
  rw [← formClass_prod] at key'
  exact exists_sq_mul_neg_of_formClass_eq d.ν.ne_zero d'.ν.ne_zero key'

end GGPData

end GSpinGGP
