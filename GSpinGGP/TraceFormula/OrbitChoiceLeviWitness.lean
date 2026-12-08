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

Thesis Lemma 7.3.1 (and Prop. 7.4.1(i), geometric half), after Waldspurger (*Compositio Math.*
146 (2010), §7.1; arXiv 0904.0314, p. 17).  Let `L` be a flag Levi datum of `G` whose weight-zero
spaces are the images of isometric embeddings `j_W`, `j_V` of the spaces of a smaller GGP datum
`d'` (a Levi embedding, normalized so that `μ = C(j_W)` and `p = diag(μ t)`).  For `t ∈ Γ(G̃, H̃)`
with `O_t` regular:

* `orbitChoice_levi_witness`: some `X ∈ O_t`, `C ∈ 𝔩` commuting with `Φ = C(j_W) × C(j_V)` and
  `N ∈ 𝔲_p` satisfy `C + Φ(X) ∈ 𝔩_p` nilpotent and `C + Φ(X) + N ∈ O_{μ t}`;
* `orbitChoice_isInducedFrom_iff`: given Waldspurger's existence (`hE`) and uniqueness (`hU`)
  statements for induction at `p`, `O_{μ t}` is induced exactly from the regular orbit `O₀` of
  `𝔩_p` containing `C + Φ(O_t)`;
* `orbitChoice_levi_witness_swap`, `orbitChoice_isInducedFrom_iff_swap`: the same for the
  swapped embedding `j_W : Ṽ → W`, `j_V : W̃ → V`.

Construction (`exists_levi_sides`, `exists_levi_sides_swap`): on each side, a split family of the
fixed space of `t` (Luo's family on the side tested by `OrbitSpec`) is extended across the nonzero
weights of the flag splitting (`exists_extFamily_side`, `exists_orthFamily_side`); every new term
`ι(w_{i+1}) ι(w_{−i})` of `regNil` has weight `≥ 0`, so lies in `Lie(M)` (weight `0`) or in
`Lie(N)` (weight `≥ 1`) (`ι_mul_ι_mem_leviUnipSum`).  Regularity is `side_regNil_bound` with
`exists_nilReg_of_sides`; Luo's recipe transfers because `ν ≡ ν̃` (resp. `ν ≡ −ν̃`) modulo squares
(`exists_nu_eq_sq_mul`, `exists_nu_eq_sq_mul_neg`, by Witt cancellation in the monoid of form
classes).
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
    rw [ite_eq_left (by rw [abs_le]; constructor <;> omega),
      ite_eq_left (by rw [abs_le]; constructor <;> omega),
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
  have b00 : bform Q (h 0) (h 0) = 0 := by
    rw [hh 0 0 (by omega) (by omega), ite_eq_right (by omega)]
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
    obtain ⟨Y, hY, hYr, -⟩ :=
      exists_side_lift hQ hj hs h0 hy hc hν hw' (fun i => (w i).property) hdim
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

/-! ## Split families of the fixed spaces in Luo's orbits -/

/-- `exists_orbitNu_family_W` for `dim W ≥ 2` (same proof: `exists_wittData_W` with
`dim W = 2s + 2`, `s ≥ 0`). -/
theorem exists_orbitNu_family_W_of_two_le (d : GGPData F) (hqs : d.IsQuasiSplit) (hev : Even d.m)
    (h2 : 2 ≤ d.m) :
    ∃ (w : ℤ → Fin d.m → F) (k : ℕ) (d₀ : Fin d.m → F), IsSplitFamily d.QW w (-(d.ν : F)) k ∧
      d.QW d₀ ≠ 0 ∧ (∀ j : ℤ, |j| ≤ k → bform d.QW (w j) d₀ = 0) ∧
      finrank F (Fin d.m → F) = 2 * k + 2 := by
  have hsymmW : ∀ x y, bform d.QW x y = bform d.QW y x :=
    fun x y => QuadraticMap.associated_isSymm F d.QW x y
  have hQbW : ∀ x, bform d.QW x x = d.QW x := fun x =>
    QuadraticMap.associated_eq_self_apply F d.QW x
  obtain ⟨s, hs⟩ : ∃ s, d.m = 2 * s + 2 := by
    obtain ⟨t, ht⟩ := hev; exact ⟨t - 1, by omega⟩
  obtain ⟨h, u, d₀, hh, hu, hd₀, hud, huh, hdh⟩ := exists_wittData_W d hqs s hs
  have hw : IsSplitFamily d.QW (extFamily (fun _ => u) h (-(d.ν : F)) 0 s) (-(d.ν : F)) (0 + s) :=
    isSplitFamily_extFamily (fun i j hi hj => by
      have hi0 : i = 0 := by rw [abs_le] at hi; omega
      have hj0 : j = 0 := by rw [abs_le] at hj; omega
      subst hi0 hj0; simp [hQbW, hu]) hh (fun j _ b hb => huh b hb)
  have hdim : finrank F (Fin d.m → F) = 2 * (0 + s) + 2 := by rw [Module.finrank_fin_fun]; omega
  refine ⟨_, 0 + s, d₀, hw, hd₀, fun j hj => ?_, hdim⟩
  have hj' := abs_le.mp hj
  push_cast at hj'
  simp only [extFamily]
  split_ifs with h1 h2
  · exact hud
  · rw [map_smul, LinearMap.smul_apply, hsymmW, hdh _ (by rw [abs_le] at h1; omega), smul_zero]
  · rw [hsymmW, hdh _ (by rw [abs_le] at h1; omega)]

/-- **A split family of `W'_x` in `O_{−ν}`** for semisimple `x` with `W'_x`, `V'_x` quasi-split
and `dim W'_x ≥ 2` even (`exists_orbitNu_family_W_of_two_le` for the descended datum). -/
theorem exists_orbitNu_family_fixW (d : GGPData F) {x : GSpin d.QW}
    (hx : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW : IsQuasiSplitQF (d.QWfix x)) (hV : IsQuasiSplitQF (d.QVfix x))
    (hev : Even (finrank F (fixedSub x))) (h2 : 2 ≤ finrank F (fixedSub x)) :
    ∃ (w : ℤ → Fin d.m → F) (k : ℕ) (d₀ : Fin d.m → F), IsSplitFamily d.QW w (-(d.ν : F)) k ∧
      (∀ i, w i ∈ fixedSub x) ∧ d₀ ∈ fixedSub x ∧ d.QW d₀ ≠ 0 ∧
      (∀ i : ℤ, |i| ≤ k → bform d.QW (w i) d₀ = 0) ∧ finrank F (fixedSub x) = 2 * k + 2 := by
  have hcW := isCompl_fixedSub_orthogonal d.nondeg x (fixedSub_inf_movedSub_of_isSS x hx)
  have hnd : IsNondeg (d.QW.comp (fixedSub x).subtype) := isNondeg_comp_subtype_of_isCompl hcW
  obtain ⟨w, k, d₀, hw, hd₀, hd₀w, hdim⟩ := exists_orbitNu_family_W_of_two_le
    (d.restrictFix x hnd) (d.isQuasiSplit_restrictFix hnd hW hV)
    (show Even (d.fixDim x) from hev) (show 2 ≤ d.fixDim x from h2)
  exact ⟨fun i => d.fixIsoW x (w i), k, d.fixIsoW x d₀, hw.map_isometry (d.fixIsoW x),
    fun i => d.fixIsoW_mem x _, d.fixIsoW_mem x _,
    by rw [(d.fixIsoW x).map_app]; exact hd₀, fun i hi => (bform_isometry _ _ _).trans (hd₀w i hi),
    by rw [← finrank_restrictFix_W d hnd, hdim]⟩

/-- **A split family of `V'_x` in `O_ν`** for semisimple `x` with `W'_x`, `V'_x` quasi-split and
`dim V'_x` even (`exists_orbitNu_family_V` for the descended datum). -/
theorem exists_orbitNu_family_fixV (d : GGPData F) {x : GSpin d.QW}
    (hx : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW : IsQuasiSplitQF (d.QWfix x)) (hV : IsQuasiSplitQF (d.QVfix x))
    (hev : Even (finrank F (fixedSub (d.incl x)))) :
    ∃ (w : ℤ → d.V) (k : ℕ) (d₀ : d.V), IsSplitFamily d.QV w (d.ν : F) k ∧
      (∀ i, w i ∈ fixedSub (d.incl x)) ∧ d₀ ∈ fixedSub (d.incl x) ∧ d.QV d₀ ≠ 0 ∧
      (∀ i : ℤ, |i| ≤ k → bform d.QV (w i) d₀ = 0) ∧
      finrank F (fixedSub (d.incl x)) = 2 * k + 2 := by
  have hcW := isCompl_fixedSub_orthogonal d.nondeg x (fixedSub_inf_movedSub_of_isSS x hx)
  have hnd : IsNondeg (d.QW.comp (fixedSub x).subtype) := isNondeg_comp_subtype_of_isCompl hcW
  have hUe := prod_top_eq_fixedSub_incl d x
  obtain ⟨w, k, d₀, hw, hd₀, hd₀w, hdim⟩ := exists_orbitNu_family_V (d.restrictFix x hnd)
    (d.isQuasiSplit_restrictFix hnd hW hV).1 (by rw [finrank_restrictFix_V, hUe]; exact hev)
  have hmem : ∀ v, d.fixIsoV hnd v ∈ fixedSub (d.incl x) := fun v => by
    rw [fixIsoV_apply, d.mem_fixedSub_incl_iff]; exact d.fixIsoW_mem x _
  exact ⟨fun i => d.fixIsoV hnd (w i), k, d.fixIsoV hnd d₀, hw.map_isometry (d.fixIsoV hnd),
    fun i => hmem _, hmem _, by rw [(d.fixIsoV hnd).map_app]; exact hd₀,
    fun i hi => (bform_isometry _ _ _).trans (hd₀w i hi),
    by rw [← hUe, ← finrank_restrictFix_V d hnd, hdim]⟩

/-! ## Assembly -/

/-- **Membership in `O_x` from regular elements of the two sides** satisfying Luo's recipe
(`exists_nilReg_of_sides`, `orbitChoice_eq_of_orbitSpec`). -/
theorem mem_orbitChoice_of_sides (d : GGPData F) {x : GSpin d.QW} (hx : d.IsGammaElt x)
    {XW : CliffordAlgebra d.QW} {XV : CliffordAlgebra d.QV} (hW : IsSideRegNil d.QW x XW)
    (hV : IsSideRegNil d.QV (d.incl x) XV) (hs : OrbitSpec d x (XW, XV)) :
    ((XW, XV) : d.ambient) ∈ Subtype.val '' nilOrbitSet (orbitChoice d x) := by
  obtain ⟨O, hO, X, hX, hXe⟩ := exists_nilReg_of_sides d x hx.1
    (movedPartAbelian_of_isGammaElt d x hx) hW.1 hW.2.1 hW.2.2 hV.1 hV.2.1 hV.2.2
  rw [d.orbitChoice_eq_of_orbitSpec hx hO ⟨X, hX, by rw [hXe]; exact hs⟩]
  exact ⟨X, hX, hXe⟩

theorem isNilpotent_prod {A₁ A₂ : Type*} [Ring A₁] [Ring A₂] {a : A₁} {b : A₂}
    (ha : IsNilpotent a) (hb : IsNilpotent b) : IsNilpotent ((a, b) : A₁ × A₂) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨n + m, Prod.ext ?_ ?_⟩
  · simp [pow_add, hn]
  · simp [pow_add, hm]

/-- **The witness from the two sides of `μ t`**: if `Y = (Y_W, Y_V)` is a regular element of
`𝔤_x` satisfying Luo's recipe and `Y_W − A_W`, `Y_V − A_V` lie in `leviUnipSum` (with `A` in
`𝔩_x`), then `Y = C + A + N` with `C ∈ 𝔩` commuting with the images of `j_W`, `j_V`,
`C + A ∈ 𝔩_x` nilpotent, `N ∈ 𝔲_x` and `Y ∈ O_x`. -/
theorem levi_witness_of_sides (L : d.FlagLeviDatum) {x : GSpin d.QW} (hx : d.IsGammaElt x)
    {VW VV : Type*} [AddCommGroup VW] [Module F VW] [AddCommGroup VV] [Module F VV]
    {QW' : QuadraticForm F VW} {QV' : QuadraticForm F VV} (jW : QW' →qᵢ d.QW)
    (jV : QV' →qᵢ d.QV) {YW AW : CliffordAlgebra d.QW} {YV AV : CliffordAlgebra d.QV}
    (hYW : IsSideRegNil d.QW x YW) (hYV : IsSideRegNil d.QV (d.incl x) YV)
    (hs : OrbitSpec d x (YW, YV)) (hAW : AW ∈ flagLeviLie d.QW L.bW L.wtW)
    (hAV : AV ∈ flagLeviLie d.QV L.bV L.wtV)
    (hcW : Commute ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) AW)
    (hcV : Commute ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) AV)
    (hrW : YW - AW ∈ leviUnipSum jW L.bW L.wtW L.FW
      ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hrV : YV - AV ∈ leviUnipSum jV L.bV L.wtV L.FV
      ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) :
    ∃ C ∈ L.lie, (∀ z, Commute C.1 (CliffordAlgebra.map jW z)) ∧
      (∀ z, Commute C.2 (CliffordAlgebra.map jV z)) ∧
      C + ((AW, AV) : d.ambient) ∈
        lieCentralizer L.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient) ∧
      IsNilpotent (C + ((AW, AV) : d.ambient)) ∧
      ∃ N ∈ lieCentralizer (d.unipLie L.FW L.FV) (((d.diag x : d.G) : d.ambientˣ) : d.ambient),
        C + ((AW, AV) : d.ambient) + N ∈ Subtype.val '' nilOrbitSet (orbitChoice d x) := by
  obtain ⟨CW, NW, hW, hCW, hCWj, hCWx, hNW, hNWx⟩ := exists_of_mem_leviUnipSum hrW
  obtain ⟨CV, NV, hV, hCV, hCVj, hCVx, hNV, hNVx⟩ := exists_of_mem_leviUnipSum hrV
  have eW : YW = CW + AW + NW := by rw [add_right_comm, ← hW]; abel
  have eV : YV = CV + AV + NV := by rw [add_right_comm, ← hV]; abel
  have hdx : (((d.diag x : d.G) : d.ambientˣ) : d.ambient) =
      (((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
        ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) := rfl
  refine ⟨(CW, CV), ⟨hCW, hCV⟩, hCWj, hCVj, ?_, ?_, (NW, NV), ?_, ?_⟩
  · rw [mem_lieCentralizer, hdx]
    exact ⟨⟨add_mem hCW hAW, add_mem hCV hAV⟩,
      Prod.ext (hCWx.add_right hcW).eq (hCVx.add_right hcV).eq⟩
  · refine isNilpotent_prod
      (isNilpotent_of_add_mem_flagUnipLie d.nondeg
        (L.hsW.flagLeviLie_le_flagStabLie (add_mem hCW hAW)) hNW (eW ▸ hYW.2.1))
      (isNilpotent_of_add_mem_flagUnipLie d.nondeg_QV
        (L.hsV.flagLeviLie_le_flagStabLie (add_mem hCV hAV)) hNV (eV ▸ hYV.2.1))
  · rw [mem_lieCentralizer, hdx]
    exact ⟨⟨hNW, hNV⟩, Prod.ext hNWx.eq hNVx.eq⟩
  · have := d.mem_orbitChoice_of_sides hx hYW hYV hs
    rwa [eW, eV] at this

/-- `dim V'_x = dim W'_x + dim Z`. -/
theorem finrank_fixedSub_incl (d : GGPData F) (x : GSpin d.QW) :
    finrank F (fixedSub (d.incl x)) = finrank F (fixedSub x) + (2 * d.r + 1) := by
  rw [← (d.QVfixIso x).toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]

/-- `OrbitSpec` with `V'_x` written as `fixedSub (incl x)`. -/
theorem orbitSpec_iff (d : GGPData F) (x : GSpin d.QW) (X : d.ambient) :
    OrbitSpec d x X ↔
      if Even (finrank F (fixedSub (d.incl x))) ∧ 4 ≤ finrank F (fixedSub (d.incl x)) then
        IsInOrbitNu d.QV (fixedSub (d.incl x)) (d.ν : F) (adV d.QV X.2)
      else if Even (finrank F ↥(fixedSub x)) ∧ 4 ≤ finrank F ↥(fixedSub x) then
        IsInOrbitNu d.QW (fixedSub x) (-(d.ν : F)) (adV d.QW X.1)
      else True := by
  unfold OrbitSpec
  rw [prod_top_eq_fixedSub_incl]

/-- For `j_V ∘ (W̃ ⊆ Ṽ) = (W ⊆ V) ∘ j_W`: `C(j_V)(ι̃ t) = ι(C(j_W) t)`. -/
theorem map_incl_eq_incl_map {d' : GGPData F} (jW : d'.QW →qᵢ d.QW) (jV : d'.QV →qᵢ d.QV)
    (hnorm : jV.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ) =
      (QuadraticMap.Isometry.inl d.QW d.QZ).comp jW) (t : ↥(GSpin d'.QW)) :
    GSpin.map jV d'.nondeg_QV (d'.incl t) = d.incl (GSpin.map jW d'.nondeg t) := by
  change GSpin.map jV _ (GSpin.map (QuadraticMap.Isometry.inl d'.QW d'.QZ) d'.nondeg t) =
    GSpin.map (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg (GSpin.map jW d'.nondeg t)
  rw [← GSpin.map_comp, ← GSpin.map_comp, hnorm]

/-- **Regular elements of the sides of `t` and of `μ t` satisfying Luo's recipe** (Thesis
Lemma 7.3.1, non-swapped Levi embedding, `j_V ∘ (W̃ ⊆ Ṽ) = (W ⊆ V) ∘ j_W`): the side tested by
`OrbitSpec d (μ t)` is built from Luo's family of the same side of `t`
(`exists_orbitNu_family_fixV`, `exists_orbitNu_family_fixW`; when that side of `t` is too small for
`OrbitSpec d' t` to test it, the family still exists, or the side is `0` and
`exists_side_pair_zero` applies), with `ν ≡ ν̃` (`exists_nu_eq_sq_mul`, `isInOrbitNu_mul_sq`). -/
theorem exists_levi_sides (L : d.FlagLeviDatum) {d' : GGPData F}
    (jW : d'.QW →qᵢ d.QW) (jV : d'.QV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap)
    (hnorm : jV.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ) =
      (QuadraticMap.Isometry.inl d.QW d.QZ).comp jW)
    (t : ↥(GSpin d'.QW)) (ht : d'.IsGammaElt t) (hreg : orbitChoice d' t ∈ NilReg _ _) :
    ∃ XW' XV' YW YV, IsSideRegNil d'.QW t XW' ∧ IsSideRegNil d'.QV (d'.incl t) XV' ∧
      IsSideRegNil d.QW (GSpin.map jW d'.nondeg t) YW ∧
      IsSideRegNil d.QV (d.incl (GSpin.map jW d'.nondeg t)) YV ∧
      YW - CliffordAlgebra.map jW XW' ∈ leviUnipSum jW L.bW L.wtW L.FW
        ((GSpin.map jW d'.nondeg t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
      YV - CliffordAlgebra.map jV XV' ∈ leviUnipSum jV L.bV L.wtV L.FV
        ((d.incl (GSpin.map jW d'.nondeg t) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) ∧
      OrbitSpec d' t (XW', XV') ∧ OrbitSpec d (GSpin.map jW d'.nondeg t) (YW, YV) := by
  set x := GSpin.map jW d'.nondeg t with hxdef
  have hμ : d.IsGammaElt x := (isGammaElt_map_iff jW t).2 ht
  have hVx : GSpin.map jV d'.nondeg_QV (d'.incl t) = d.incl x := map_incl_eq_incl_map jW jV hnorm t
  have hdis' := fixedSub_inf_movedSub_of_isSS t ht.1
  have hc'W := isCompl_fixedSub_orthogonal d'.nondeg t hdis'
  have hc'V := isCompl_fixedSub_orthogonal d'.nondeg_QV (d'.incl t)
    (fixedSub_inf_movedSub_incl d' t hdis')
  have hdis := fixedSub_inf_movedSub_of_isSS x hμ.1
  have hcW := isCompl_fixedSub_orthogonal d.nondeg x hdis
  have hcV := isCompl_fixedSub_orthogonal d.nondeg_QV (d.incl x)
    (fixedSub_inf_movedSub_incl d x hdis)
  obtain ⟨hqW, hqV⟩ := (d'.orbitChoice_mem_nilReg_iff ht).1 hreg
  have hqV' : IsQuasiSplitQF (d'.QV.comp (fixedSub (d'.incl t)).subtype) :=
    QuadClassify.isQuasiSplitQF_of_isometryEquiv (d'.QVfixIso t) hqV
  have hfW : finrank F (fixedSub x) =
      finrank F (fixedSub t) + 2 * Fintype.card {i // 0 < L.wtW i} := by
    rw [hxdef, finrank_fixedSub_map d'.nondeg t,
      finrank_orthogonal_range_of_wtSpan_zero d.nondeg L.hsW.orth jW d'.nondeg hW0]
  have hfV : finrank F (fixedSub (d.incl x)) =
      finrank F (fixedSub (d'.incl t)) + 2 * Fintype.card {i // 0 < L.wtV i} := by
    rw [← hVx, finrank_fixedSub_map d'.nondeg_QV (d'.incl t),
      finrank_orthogonal_range_of_wtSpan_zero d.nondeg_QV L.hsV.orth jV d'.nondeg_QV hV0]
  have hZ := d.finrank_fixedSub_incl x
  have hZ' := d'.finrank_fixedSub_incl t
  obtain ⟨c, hc0, hνc⟩ := exists_nu_eq_sq_mul L jW jV hW0 hV0
  simp only [orbitSpec_iff]
  by_cases hVc : Even (finrank F (fixedSub (d.incl x))) ∧ 4 ≤ finrank F (fixedSub (d.incl x))
  · -- `O_ν` on `V'_{μ t}`, from Luo's family of `Ṽ'_t`
    obtain ⟨w, k, d₀, hw, hwy, hd, hQd, hdw, hdim⟩ := d'.exists_orbitNu_family_fixV ht.1 hqW hqV
      (by obtain ⟨m, hm⟩ := hVc.1; exact ⟨m - Fintype.card {i // 0 < L.wtV i}, by omega⟩)
    obtain ⟨XV', YV, hXV', hYV, hrV, hoV', hoV⟩ := exists_side_pair_orbit d.nondeg_QV
      d'.nondeg_QV L.hsV hV0 hVx hc'V hcV d'.ν.ne_zero hw hwy hd hQd hdw hdim
    obtain ⟨XW', YW, hXW', hYW, hrW⟩ :=
      exists_side_pair d.nondeg d'.nondeg L.hsW hW0 rfl hc'W hcW hqW
    refine ⟨XW', XV', YW, YV, hXW', hXV', hYW, hYV, hrW, hrV, ?_, ?_⟩
    · split_ifs with h1 h2
      · exact hoV'
      · exfalso; obtain ⟨m, hm⟩ := hVc.1; obtain ⟨m', hm'⟩ := h2.1; omega
    · rw [ite_eq_left hVc, hνc]
      exact isInOrbitNu_mul_sq hc0 hoV
  by_cases hWc : Even (finrank F (fixedSub x)) ∧ 4 ≤ finrank F (fixedSub x)
  · -- `O_{−ν}` on `W'_{μ t}`, from Luo's family of `W̃'_t` (or from `j(W̃)^⊥` if `W̃'_t = 0`)
    obtain ⟨XV', YV, hXV', hYV, hrV⟩ :=
      exists_side_pair d.nondeg_QV d'.nondeg_QV L.hsV hV0 hVx hc'V hcV hqV'
    have hev : Even (finrank F (fixedSub t)) := by
      obtain ⟨m, hm⟩ := hWc.1; exact ⟨m - Fintype.card {i // 0 < L.wtW i}, by omega⟩
    have hnV : ¬ (Even (finrank F (fixedSub (d'.incl t))) ∧
        4 ≤ finrank F (fixedSub (d'.incl t))) := fun h1 => by
      obtain ⟨m, hm⟩ := h1.1; obtain ⟨m', hm'⟩ := hev; omega
    rcases Nat.lt_or_ge (finrank F (fixedSub t)) 2 with hlt | hge
    · have h0 : finrank F (fixedSub t) = 0 := by obtain ⟨m, hm⟩ := hev; omega
      obtain ⟨XW', YW, hXW', hYW, hrW, hoW⟩ := exists_side_pair_zero d.nondeg d'.nondeg L.hsW
        hW0 rfl hc'W hcW h0 (neg_ne_zero.2 d.ν.ne_zero)
      refine ⟨XW', XV', YW, YV, hXW', hXV', hYW, hYV, hrW, hrV, ?_, ?_⟩
      · rw [ite_eq_right hnV, ite_eq_right (by omega)]; trivial
      · rw [ite_eq_right hVc, ite_eq_left hWc]; exact hoW (lt_of_lt_of_le (by norm_num) hWc.2)
    · obtain ⟨w, k, d₀, hw, hwy, hd, hQd, hdw, hdim⟩ :=
        d'.exists_orbitNu_family_fixW ht.1 hqW hqV hev hge
      obtain ⟨XW', YW, hXW', hYW, hrW, hoW', hoW⟩ := exists_side_pair_orbit d.nondeg d'.nondeg
        L.hsW hW0 rfl hc'W hcW (neg_ne_zero.2 d'.ν.ne_zero) hw hwy hd hQd hdw hdim
      refine ⟨XW', XV', YW, YV, hXW', hXV', hYW, hYV, hrW, hrV, ?_, ?_⟩
      · rw [ite_eq_right hnV]
        split_ifs
        · exact hoW'
      · rw [ite_eq_right hVc, ite_eq_left hWc,
          show -(d.ν : F) = c ^ 2 * -(d'.ν : F) by rw [hνc]; ring]
        exact isInOrbitNu_mul_sq hc0 hoW
  · -- no condition for `d`, hence none for `d'`
    obtain ⟨XV', YV, hXV', hYV, hrV⟩ :=
      exists_side_pair d.nondeg_QV d'.nondeg_QV L.hsV hV0 hVx hc'V hcV hqV'
    obtain ⟨XW', YW, hXW', hYW, hrW⟩ :=
      exists_side_pair d.nondeg d'.nondeg L.hsW hW0 rfl hc'W hcW hqW
    refine ⟨XW', XV', YW, YV, hXW', hXV', hYW, hYV, hrW, hrV, ?_, ?_⟩
    · split_ifs with h1 h2
      · exfalso; obtain ⟨m, hm⟩ := h1.1
        exact hVc ⟨⟨m + Fintype.card {i // 0 < L.wtV i}, by omega⟩, by omega⟩
      · exfalso; obtain ⟨m, hm⟩ := h2.1
        exact hWc ⟨⟨m + Fintype.card {i // 0 < L.wtW i}, by omega⟩, by omega⟩
    · rw [ite_eq_right hVc, ite_eq_right hWc]; trivial

/-- **Luo's orbit `O_{μ t}` contains `C + Φ(X) + N`** (Thesis Lemma 7.3.1 and Prop. 7.4.1(i),
geometric half; Waldspurger, *Compositio Math.* 146 (2010), §7.1 and the induction of regular
orbits, arXiv 0904.0314, p. 17), for a non-swapped Levi embedding normalized by
`j_V ∘ (W̃ ⊆ Ṽ) = (W ⊆ V) ∘ j_W` (so that `μ t = C(j_W) t` and `p = diag(μ t)`): for `t ∈ Γ(G̃, H̃)`
with `O_t` regular there are `X ∈ O_t`, `C ∈ 𝔩` commuting with `Φ = C(j_W) × C(j_V)`, with
`C + Φ(X)` nilpotent in `𝔩_p`, and `N ∈ 𝔲_p` with `C + Φ(X) + N ∈ O_{μ t}`.

The witness is built side by side (`exists_levi_sides`): on each side a split family of the fixed
space of `t` (Luo's family on the side tested by `OrbitSpec`), extended across the nonzero
weights of the flag (`exists_extFamily_side`); every new term of `regNil` has weight `≥ 0` and
falls in `𝔩` (weight `0`, this is `C`) or `𝔲` (weight `≥ 1`, this is `N`). -/
theorem orbitChoice_levi_witness (L : d.FlagLeviDatum) {d' : GGPData F}
    (jW : d'.QW →qᵢ d.QW) (jV : d'.QV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap)
    (hnorm : jV.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ) =
      (QuadraticMap.Isometry.inl d.QW d.QZ).comp jW)
    (t : ↥(GSpin d'.QW)) (ht : d'.IsGammaElt t) (hreg : orbitChoice d' t ∈ NilReg _ _) :
    ∃ X ∈ Subtype.val '' nilOrbitSet (orbitChoice d' t), ∃ C ∈ L.lie,
      (∀ z : d'.ambient,
        Commute C ((CliffordAlgebra.map jW z.1, CliffordAlgebra.map jV z.2) : d.ambient)) ∧
      C + ((CliffordAlgebra.map jW X.1, CliffordAlgebra.map jV X.2) : d.ambient) ∈
        lieCentralizer L.lie
          (((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) : d.ambient) ∧
      IsNilpotent (C + ((CliffordAlgebra.map jW X.1, CliffordAlgebra.map jV X.2) : d.ambient)) ∧
      ∃ N ∈ lieCentralizer (d.unipLie L.FW L.FV)
          (((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) : d.ambient),
        C + ((CliffordAlgebra.map jW X.1, CliffordAlgebra.map jV X.2) : d.ambient) + N ∈
          Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map jW d'.nondeg t)) := by
  obtain ⟨XW', XV', YW, YV, hXW', hXV', hYW, hYV, hrW, hrV, hs', hs⟩ :=
    exists_levi_sides L jW jV hW0 hV0 hnorm t ht hreg
  have hμ : d.IsGammaElt (GSpin.map jW d'.nondeg t) := (isGammaElt_map_iff jW t).2 ht
  have hAW := map_mem_flagLeviLie jW d'.nondeg L.bW L.wtW L.hsW.orth hW0
    (mem_lieCentralizer.1 hXW'.1).1
  have hAV := map_mem_flagLeviLie jV d'.nondeg_QV L.bV L.wtV L.hsV.orth hV0
    (mem_lieCentralizer.1 hXV'.1).1
  have hcW : Commute (((GSpin.map jW d'.nondeg t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW) (CliffordAlgebra.map jW XW') := by
    have h := congrArg (CliffordAlgebra.map jW) (mem_lieCentralizer.1 hXW'.1).2
    rw [map_mul, map_mul] at h
    exact h
  have hcV : Commute (((d.incl (GSpin.map jW d'.nondeg t) : GSpin d.QV) :
      (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) (CliffordAlgebra.map jV XV') := by
    rw [← map_incl_eq_incl_map jW jV hnorm t]
    have h := congrArg (CliffordAlgebra.map jV) (mem_lieCentralizer.1 hXV'.1).2
    rw [map_mul, map_mul] at h
    exact h
  obtain ⟨C, hC, hCW, hCV, hCA, hnil, N, hN, hO⟩ :=
    d.levi_witness_of_sides L hμ jW jV hYW hYV hs hAW hAV hcW hcV hrW hrV
  exact ⟨(XW', XV'), d'.mem_orbitChoice_of_sides ht hXW' hXV' hs', C, hC,
    fun z => Prod.ext (hCW z.1).eq (hCV z.2).eq, hCA, hnil, N, hN, hO⟩

/-- **`O_{μ t}` is induced from a unique regular orbit `O₀` of `𝔩_p`, which contains
`C + Φ(O_t)`** (Thesis Lemma 7.3.1; Waldspurger, arXiv 0904.0314, p. 17), for a normalized
non-swapped Levi embedding, given the two facts cited from Waldspurger as hypotheses: `hE`, some
regular orbit of `𝔩_p` induces `O_{μ t}`, and `hU`, the `𝔩`-parts of two elements of
`O_{μ t} ∩ (𝔩_p + 𝔲_p)` are `M_p`-conjugate (`isInducedFrom_iff_eq_of_witness`,
`orbitChoice_levi_witness`). -/
theorem orbitChoice_isInducedFrom_iff (L : d.FlagLeviDatum) {d' : GGPData F}
    (jW : d'.QW →qᵢ d.QW) (jV : d'.QV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap)
    (hnorm : jV.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ) =
      (QuadraticMap.Isometry.inl d.QW d.QZ).comp jW)
    (t : ↥(GSpin d'.QW)) (ht : d'.IsGammaElt t) (hreg : orbitChoice d' t ∈ NilReg _ _)
    (hE : ∃ O₁ ∈ NilReg (grpCentralizer L.Mamb
          ((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ))
        (lieCentralizer L.lie (((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) :
          d.ambient)),
      IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV)
          (((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) : d.ambient) : Set d.ambient)
        (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map jW d'.nondeg t)))
        (Subtype.val '' nilOrbitSet O₁))
    (hU : ∀ Y ∈ lieCentralizer L.lie
          (((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) : d.ambient),
        ∀ Y' ∈ lieCentralizer L.lie
          (((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) : d.ambient),
        ∀ N ∈ lieCentralizer (d.unipLie L.FW L.FV)
          (((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) : d.ambient),
        ∀ N' ∈ lieCentralizer (d.unipLie L.FW L.FV)
          (((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) : d.ambient),
        Y + N ∈ Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map jW d'.nondeg t)) →
        Y' + N' ∈ Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map jW d'.nondeg t)) →
        ∃ m ∈ grpCentralizer L.Mamb ((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ),
          (m : d.ambient) * Y * ((m⁻¹ : d.ambientˣ) : d.ambient) = Y') :
    ∃ O₀ ∈ NilReg (grpCentralizer L.Mamb
          ((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ))
        (lieCentralizer L.lie (((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) :
          d.ambient)),
      (∃ X ∈ Subtype.val '' nilOrbitSet (orbitChoice d' t), ∃ C ∈ L.lie,
        (∀ z : d'.ambient,
          Commute C ((CliffordAlgebra.map jW z.1, CliffordAlgebra.map jV z.2) : d.ambient)) ∧
        C + ((CliffordAlgebra.map jW X.1, CliffordAlgebra.map jV X.2) : d.ambient) ∈
          Subtype.val '' nilOrbitSet O₀) ∧
      ∀ O', IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV)
          (((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) : d.ambient) : Set d.ambient)
        (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map jW d'.nondeg t)))
        (Subtype.val '' nilOrbitSet O') ↔ O' = O₀ := by
  obtain ⟨X, hX, C, hC, hcomm, hCA, hnil, N, hN, hO⟩ :=
    orbitChoice_levi_witness L jW jV hW0 hV0 hnorm t ht hreg
  let O₀ : NilOrbit (grpCentralizer L.Mamb
      ((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ))
      (lieCentralizer L.lie (((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) :
        d.ambient)) :=
    Quotient.mk _ ⟨_, hCA, hnil⟩
  have hY₀ : C + ((CliffordAlgebra.map jW X.1, CliffordAlgebra.map jV X.2) : d.ambient) ∈
      Subtype.val '' nilOrbitSet O₀ := ⟨⟨_, hCA⟩, ⟨hnil, rfl⟩, rfl⟩
  obtain ⟨hreg₀, hiff⟩ := isInducedFrom_iff_eq_of_witness hE hU hY₀ hN hO
  exact ⟨O₀, hreg₀, ⟨X, hX, C, hC, hcomm, hY₀⟩, hiff⟩

/-- For `j_V = (W ⊆ V) ∘ j_W ∘ (W̃ ⊆ Ṽ)` (swapped embedding): `C(j_V) t = ι(μ t)` with
`μ = C(j_W ∘ (W̃ ⊆ Ṽ))`. -/
theorem map_eq_incl_map_swap {d' : GGPData F} (jW : d'.QV →qᵢ d.QW) (jV : d'.QW →qᵢ d.QV)
    (hnorm : jV = (QuadraticMap.Isometry.inl d.QW d.QZ).comp
      (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ))) (t : ↥(GSpin d'.QW)) :
    GSpin.map jV d'.nondeg t =
      d.incl (GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) := by
  subst hnorm
  exact GSpin.map_comp _ _ d'.nondeg d.nondeg t

/-- **Regular elements of the sides of `t` and of `μ t` satisfying Luo's recipe, swapped
embedding** (`exists_levi_sides` with the sides exchanged: the `W`-side of `μ t` comes from the
`V`-side of `t` and conversely, and `ν ≡ −ν̃`, `exists_nu_eq_sq_mul_neg`). -/
theorem exists_levi_sides_swap (L : d.FlagLeviDatum) {d' : GGPData F}
    (jW : d'.QV →qᵢ d.QW) (jV : d'.QW →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap)
    (hnorm : jV = (QuadraticMap.Isometry.inl d.QW d.QZ).comp
      (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)))
    (t : ↥(GSpin d'.QW)) (ht : d'.IsGammaElt t) (hreg : orbitChoice d' t ∈ NilReg _ _) :
    ∃ XW' XV' YW YV, IsSideRegNil d'.QW t XW' ∧ IsSideRegNil d'.QV (d'.incl t) XV' ∧
      IsSideRegNil d.QW (GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ))
        d'.nondeg t) YW ∧
      IsSideRegNil d.QV (d.incl (GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ))
        d'.nondeg t)) YV ∧
      YW - CliffordAlgebra.map jW XV' ∈ leviUnipSum jW L.bW L.wtW L.FW
        ((GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t :
          (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
      YV - CliffordAlgebra.map jV XW' ∈ leviUnipSum jV L.bV L.wtV L.FV
        ((d.incl (GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) :
          (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) ∧
      OrbitSpec d' t (XW', XV') ∧
      OrbitSpec d (GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t)
        (YW, YV) := by
  set x := GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t with hxdef
  have hμ : d.IsGammaElt x := (isGammaElt_map_iff _ t).2 ht
  have hWx : GSpin.map jW d'.nondeg_QV (d'.incl t) = x :=
    (GSpin.map_comp jW _ d'.nondeg d'.nondeg_QV t).symm
  have hVx : GSpin.map jV d'.nondeg t = d.incl x := map_eq_incl_map_swap jW jV hnorm t
  have hdis' := fixedSub_inf_movedSub_of_isSS t ht.1
  have hc'W := isCompl_fixedSub_orthogonal d'.nondeg t hdis'
  have hc'V := isCompl_fixedSub_orthogonal d'.nondeg_QV (d'.incl t)
    (fixedSub_inf_movedSub_incl d' t hdis')
  have hdis := fixedSub_inf_movedSub_of_isSS x hμ.1
  have hcW := isCompl_fixedSub_orthogonal d.nondeg x hdis
  have hcV := isCompl_fixedSub_orthogonal d.nondeg_QV (d.incl x)
    (fixedSub_inf_movedSub_incl d x hdis)
  obtain ⟨hqW, hqV⟩ := (d'.orbitChoice_mem_nilReg_iff ht).1 hreg
  have hqV' : IsQuasiSplitQF (d'.QV.comp (fixedSub (d'.incl t)).subtype) :=
    QuadClassify.isQuasiSplitQF_of_isometryEquiv (d'.QVfixIso t) hqV
  have hfW : finrank F (fixedSub x) =
      finrank F (fixedSub (d'.incl t)) + 2 * Fintype.card {i // 0 < L.wtW i} := by
    rw [← hWx, finrank_fixedSub_map d'.nondeg_QV (d'.incl t),
      finrank_orthogonal_range_of_wtSpan_zero d.nondeg L.hsW.orth jW d'.nondeg_QV hW0]
  have hfV : finrank F (fixedSub (d.incl x)) =
      finrank F (fixedSub t) + 2 * Fintype.card {i // 0 < L.wtV i} := by
    rw [← hVx, finrank_fixedSub_map d'.nondeg t,
      finrank_orthogonal_range_of_wtSpan_zero d.nondeg_QV L.hsV.orth jV d'.nondeg hV0]
  have hZ := d.finrank_fixedSub_incl x
  have hZ' := d'.finrank_fixedSub_incl t
  obtain ⟨c, hc0, hνc⟩ := exists_nu_eq_sq_mul_neg L jW jV hW0 hV0
  simp only [orbitSpec_iff]
  by_cases hVc : Even (finrank F (fixedSub (d.incl x))) ∧ 4 ≤ finrank F (fixedSub (d.incl x))
  · -- `O_ν` on `V'_{μ t}`, from Luo's family `O_{−ν̃}` of `W̃'_t` (or from `j_V(W̃)^⊥`)
    obtain ⟨XV', YW, hXV', hYW, hrW⟩ :=
      exists_side_pair d.nondeg d'.nondeg_QV L.hsW hW0 hWx hc'V hcW hqV'
    have hev : Even (finrank F (fixedSub t)) := by
      obtain ⟨m, hm⟩ := hVc.1; exact ⟨m - Fintype.card {i // 0 < L.wtV i}, by omega⟩
    have hnV : ¬ (Even (finrank F (fixedSub (d'.incl t))) ∧
        4 ≤ finrank F (fixedSub (d'.incl t))) := fun h1 => by
      obtain ⟨m, hm⟩ := h1.1; obtain ⟨m', hm'⟩ := hev; omega
    rcases Nat.lt_or_ge (finrank F (fixedSub t)) 2 with hlt | hge
    · have h0 : finrank F (fixedSub t) = 0 := by obtain ⟨m, hm⟩ := hev; omega
      obtain ⟨XW', YV, hXW', hYV, hrV, hoV⟩ := exists_side_pair_zero d.nondeg_QV d'.nondeg
        L.hsV hV0 hVx hc'W hcV h0 d.ν.ne_zero
      refine ⟨XW', XV', YW, YV, hXW', hXV', hYW, hYV, hrW, hrV, ?_, ?_⟩
      · rw [ite_eq_right hnV, ite_eq_right (by omega)]; trivial
      · rw [ite_eq_left hVc]; exact hoV (lt_of_lt_of_le (by norm_num) hVc.2)
    · obtain ⟨w, k, d₀, hw, hwy, hd, hQd, hdw, hdim⟩ :=
        d'.exists_orbitNu_family_fixW ht.1 hqW hqV hev hge
      obtain ⟨XW', YV, hXW', hYV, hrV, hoW', hoV⟩ := exists_side_pair_orbit d.nondeg_QV
        d'.nondeg L.hsV hV0 hVx hc'W hcV (neg_ne_zero.2 d'.ν.ne_zero) hw hwy hd hQd hdw hdim
      refine ⟨XW', XV', YW, YV, hXW', hXV', hYW, hYV, hrW, hrV, ?_, ?_⟩
      · rw [ite_eq_right hnV]
        split_ifs
        exact hoW'
      · rw [ite_eq_left hVc, hνc]
        exact isInOrbitNu_mul_sq hc0 hoV
  by_cases hWc : Even (finrank F (fixedSub x)) ∧ 4 ≤ finrank F (fixedSub x)
  · -- `O_{−ν}` on `W'_{μ t}`, from Luo's family `O_{ν̃}` of `Ṽ'_t`
    obtain ⟨w, k, d₀, hw, hwy, hd, hQd, hdw, hdim⟩ := d'.exists_orbitNu_family_fixV ht.1 hqW hqV
      (by obtain ⟨m, hm⟩ := hWc.1; exact ⟨m - Fintype.card {i // 0 < L.wtW i}, by omega⟩)
    obtain ⟨XV', YW, hXV', hYW, hrW, hoV', hoW⟩ := exists_side_pair_orbit d.nondeg
      d'.nondeg_QV L.hsW hW0 hWx hc'V hcW d'.ν.ne_zero hw hwy hd hQd hdw hdim
    obtain ⟨XW', YV, hXW', hYV, hrV⟩ :=
      exists_side_pair d.nondeg_QV d'.nondeg L.hsV hV0 hVx hc'W hcV hqW
    refine ⟨XW', XV', YW, YV, hXW', hXV', hYW, hYV, hrW, hrV, ?_, ?_⟩
    · split_ifs with h1 h2
      · exact hoV'
      · exfalso; obtain ⟨m, hm⟩ := hWc.1; obtain ⟨m', hm'⟩ := h2.1; omega
    · rw [ite_eq_right hVc, ite_eq_left hWc,
        show -(d.ν : F) = c ^ 2 * (d'.ν : F) by rw [hνc]; ring]
      exact isInOrbitNu_mul_sq hc0 hoW
  · -- no condition for `d`, hence none for `d'`
    obtain ⟨XV', YW, hXV', hYW, hrW⟩ :=
      exists_side_pair d.nondeg d'.nondeg_QV L.hsW hW0 hWx hc'V hcW hqV'
    obtain ⟨XW', YV, hXW', hYV, hrV⟩ :=
      exists_side_pair d.nondeg_QV d'.nondeg L.hsV hV0 hVx hc'W hcV hqW
    refine ⟨XW', XV', YW, YV, hXW', hXV', hYW, hYV, hrW, hrV, ?_, ?_⟩
    · split_ifs with h1 h2
      · exfalso; obtain ⟨m, hm⟩ := h1.1
        refine hWc ⟨⟨m + Fintype.card {i // 0 < L.wtW i}, by omega⟩, by omega⟩
      · exfalso; obtain ⟨m, hm⟩ := h2.1
        exact hVc ⟨⟨m + Fintype.card {i // 0 < L.wtV i}, by omega⟩, by omega⟩
    · rw [ite_eq_right hVc, ite_eq_right hWc]; trivial

/-- **Luo's orbit `O_{μ t}` contains `C + Φ(X) + N`, swapped Levi embedding** (Thesis
Lemma 7.3.1; Waldspurger, *Compositio Math.* 146 (2010), p. 123, `ν₀ = −ν̃₀`): as
`orbitChoice_levi_witness` for `j_W : Ṽ → W`, `j_V : W̃ → V` normalized by
`j_V = (W ⊆ V) ∘ j_W ∘ (W̃ ⊆ Ṽ)`, `μ = C(j_W ∘ (W̃ ⊆ Ṽ))` and
`Φ(X) = (C(j_W) X_V, C(j_V) X_W)`. -/
theorem orbitChoice_levi_witness_swap (L : d.FlagLeviDatum) {d' : GGPData F}
    (jW : d'.QV →qᵢ d.QW) (jV : d'.QW →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap)
    (hnorm : jV = (QuadraticMap.Isometry.inl d.QW d.QZ).comp
      (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)))
    (t : ↥(GSpin d'.QW)) (ht : d'.IsGammaElt t) (hreg : orbitChoice d' t ∈ NilReg _ _) :
    ∃ X ∈ Subtype.val '' nilOrbitSet (orbitChoice d' t), ∃ C ∈ L.lie,
      (∀ z : d'.ambient,
        Commute C ((CliffordAlgebra.map jW z.2, CliffordAlgebra.map jV z.1) : d.ambient)) ∧
      C + ((CliffordAlgebra.map jW X.2, CliffordAlgebra.map jV X.1) : d.ambient) ∈
        lieCentralizer L.lie (((d.diag (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) : d.G) : d.ambientˣ) :
            d.ambient) ∧
      IsNilpotent (C + ((CliffordAlgebra.map jW X.2, CliffordAlgebra.map jV X.1) : d.ambient)) ∧
      ∃ N ∈ lieCentralizer (d.unipLie L.FW L.FV) (((d.diag (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) : d.G) : d.ambientˣ) :
            d.ambient),
        C + ((CliffordAlgebra.map jW X.2, CliffordAlgebra.map jV X.1) : d.ambient) + N ∈
          Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map (jW.comp
            (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t)) := by
  obtain ⟨XW', XV', YW, YV, hXW', hXV', hYW, hYV, hrW, hrV, hs', hs⟩ :=
    exists_levi_sides_swap L jW jV hW0 hV0 hnorm t ht hreg
  have hμ : d.IsGammaElt (GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ))
      d'.nondeg t) := (isGammaElt_map_iff _ t).2 ht
  have hAW := map_mem_flagLeviLie jW d'.nondeg_QV L.bW L.wtW L.hsW.orth hW0
    (mem_lieCentralizer.1 hXV'.1).1
  have hAV := map_mem_flagLeviLie jV d'.nondeg L.bV L.wtV L.hsV.orth hV0
    (mem_lieCentralizer.1 hXW'.1).1
  have hcW : Commute (((GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t :
      GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
      (CliffordAlgebra.map jW XV') := by
    rw [GSpin.map_comp jW _ d'.nondeg d'.nondeg_QV t]
    have h := congrArg (CliffordAlgebra.map jW) (mem_lieCentralizer.1 hXV'.1).2
    rw [map_mul, map_mul] at h
    exact h
  have hcV : Commute (((d.incl (GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ))
      d'.nondeg t) : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)
      (CliffordAlgebra.map jV XW') := by
    rw [← map_eq_incl_map_swap jW jV hnorm t]
    have h := congrArg (CliffordAlgebra.map jV) (mem_lieCentralizer.1 hXW'.1).2
    rw [map_mul, map_mul] at h
    exact h
  obtain ⟨C, hC, hCW, hCV, hCA, hnil, N, hN, hO⟩ :=
    d.levi_witness_of_sides L hμ jW jV hYW hYV hs hAW hAV hcW hcV hrW hrV
  exact ⟨(XW', XV'), d'.mem_orbitChoice_of_sides ht hXW' hXV' hs', C, hC,
    fun z => Prod.ext (hCW z.2).eq (hCV z.1).eq, hCA, hnil, N, hN, hO⟩

/-- **`O_{μ t}` is induced from a unique regular orbit `O₀` of `𝔩_p`, which contains
`C + Φ(O_t)`, swapped Levi embedding** (`orbitChoice_isInducedFrom_iff` with
`orbitChoice_levi_witness_swap`). -/
theorem orbitChoice_isInducedFrom_iff_swap (L : d.FlagLeviDatum) {d' : GGPData F}
    (jW : d'.QV →qᵢ d.QW) (jV : d'.QW →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap)
    (hnorm : jV = (QuadraticMap.Isometry.inl d.QW d.QZ).comp
      (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)))
    (t : ↥(GSpin d'.QW)) (ht : d'.IsGammaElt t) (hreg : orbitChoice d' t ∈ NilReg _ _)
    (hE : ∃ O₁ ∈ NilReg (grpCentralizer L.Mamb ((d.diag (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) : d.G) : d.ambientˣ))
        (lieCentralizer L.lie (((d.diag (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) : d.G) : d.ambientˣ) :
            d.ambient)),
      IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (((d.diag (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) : d.G) : d.ambientˣ) :
            d.ambient) : Set d.ambient)
        (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t)))
        (Subtype.val '' nilOrbitSet O₁))
    (hU : ∀ Y ∈ lieCentralizer L.lie (((d.diag (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) : d.G) : d.ambientˣ) :
            d.ambient),
        ∀ Y' ∈ lieCentralizer L.lie (((d.diag (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) : d.G) : d.ambientˣ) :
            d.ambient),
        ∀ N ∈ lieCentralizer (d.unipLie L.FW L.FV) (((d.diag (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) : d.G) : d.ambientˣ) :
            d.ambient),
        ∀ N' ∈ lieCentralizer (d.unipLie L.FW L.FV) (((d.diag (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) : d.G) : d.ambientˣ) :
            d.ambient),
        Y + N ∈ Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t)) →
        Y' + N' ∈ Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t)) →
        ∃ m ∈ grpCentralizer L.Mamb ((d.diag (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) : d.G) : d.ambientˣ),
          (m : d.ambient) * Y * ((m⁻¹ : d.ambientˣ) : d.ambient) = Y') :
    ∃ O₀ ∈ NilReg (grpCentralizer L.Mamb ((d.diag (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) : d.G) : d.ambientˣ))
        (lieCentralizer L.lie (((d.diag (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) : d.G) : d.ambientˣ) :
            d.ambient)),
      (∃ X ∈ Subtype.val '' nilOrbitSet (orbitChoice d' t), ∃ C ∈ L.lie,
        (∀ z : d'.ambient,
          Commute C ((CliffordAlgebra.map jW z.2, CliffordAlgebra.map jV z.1) : d.ambient)) ∧
        C + ((CliffordAlgebra.map jW X.2, CliffordAlgebra.map jV X.1) : d.ambient) ∈
          Subtype.val '' nilOrbitSet O₀) ∧
      ∀ O', IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (((d.diag (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) : d.G) : d.ambientˣ) :
            d.ambient) : Set d.ambient)
        (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map (jW.comp
          (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t)))
        (Subtype.val '' nilOrbitSet O') ↔ O' = O₀ := by
  obtain ⟨X, hX, C, hC, hcomm, hCA, hnil, N, hN, hO⟩ :=
    orbitChoice_levi_witness_swap L jW jV hW0 hV0 hnorm t ht hreg
  let O₀ : NilOrbit (grpCentralizer L.Mamb ((d.diag (GSpin.map (jW.comp
      (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) : d.G) : d.ambientˣ))
      (lieCentralizer L.lie (((d.diag (GSpin.map (jW.comp
        (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) : d.G) : d.ambientˣ) :
          d.ambient)) :=
    Quotient.mk _ ⟨_, hCA, hnil⟩
  have hY₀ : C + ((CliffordAlgebra.map jW X.2, CliffordAlgebra.map jV X.1) : d.ambient) ∈
      Subtype.val '' nilOrbitSet O₀ := ⟨⟨_, hCA⟩, ⟨hnil, rfl⟩, rfl⟩
  obtain ⟨hreg₀, hiff⟩ := isInducedFrom_iff_eq_of_witness hE hU hY₀ hN hO
  exact ⟨O₀, hreg₀, ⟨X, hX, C, hC, hcomm, hY₀⟩, hiff⟩

end GGPData

end GSpinGGP
