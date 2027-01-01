/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.Representations

/-!
# The trivial representation, and its weak containment in `L²(G)` for commutative `G`

* `trivialRep G`: the trivial representation on `ℂ`; it is irreducible.
* `weaklyContainedIn_leftRegular_of_foelner`: the Følner criterion for `1 ≺ λ_G`.
* `weaklyContainedIn_leftRegular_of_comm`: a commutative locally compact group with a compact open
  subgroup satisfies it.

*Proof of the last.*  Let `C` be the compact open subgroup.  Cover a compact set `K` by cosets
`t_1 C, …, t_k C`.  The sets `A_n = ⋃_{a ∈ [0,n]^k} t^a C` satisfy `K · A_n ⊆ A_{n+1}` (here
commutativity is used) and `μ(C) ≤ μ(A_n) ≤ (n+1)^k μ(C)`.  Because of this polynomial growth,
`μ(A_{n+1}) ≤ (1+ε) μ(A_n)` for some `n`, and then `1_{A_n}/√μ(A_n)` is almost invariant under `K`.

The criterion is for every locally compact group.  The last statement is for totally disconnected
groups; over `ℝ` and `ℂ` commutative groups are amenable as well, by the same argument with boxes.
-/

noncomputable section

open MeasureTheory Filter Topology

open scoped InnerProductSpace ENNReal Pointwise

namespace GSpinGGP

/-! ## The trivial representation -/

/-- The trivial one-dimensional unitary representation. -/
def trivialRep (G : Type) [Group G] [TopologicalSpace G] : UnitaryRep G where
  H := ℂ
  toContRepresentation := .trivial ℂ G ℂ
  isUnitary := ContRepresentation.isUnitary_trivial
  strongCont _ := continuous_const

theorem trivialRep_ρ_apply (G : Type) [Group G] [TopologicalSpace G] (g : G)
    (v : (trivialRep G).H) : (trivialRep G).ρ g v = v := by
  have : ((1 : G →* (ℂ →L[ℂ] ℂ)) g) = 1 := one_apply g
  exact congrArg (fun T : ℂ →L[ℂ] ℂ => T (v : ℂ)) this

theorem trivialRep_comap {G H : Type} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (f : H →* G) (hf : Continuous f) :
    (trivialRep G).comap f hf = trivialRep H := rfl

theorem trivialRep_isIrreducible (G : Type) [Group G] [TopologicalSpace G] :
    (trivialRep G).IsIrreducible := by
  refine ⟨inferInstanceAs (Nontrivial ℂ), fun W _ _ => ?_⟩
  exact Ideal.eq_bot_or_top W

/-! ## The Følner criterion -/

section WeakContainment

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Følner criterion** (uniform on compacta) for weak containment of a trivial representation
in `L²(G)`: if every compact `K` admits, for every `ε > 0`, a set `A` of finite positive Haar
measure with `μ(gA ∩ A) ≥ (1 - ε) μ(A)` for `g ∈ K`, then every representation `π` acting
trivially is weakly contained in the left regular representation (take `w = ‖v‖ 1_A/√μ(A)`). -/
theorem weaklyContainedIn_leftRegular_of_foelner (π : UnitaryRep G) (hπ : ∀ g v, π.ρ g v = v)
    (hF : ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ A : Set G, MeasurableSet A ∧
      (Measure.haar : Measure G) A ≠ 0 ∧ (Measure.haar : Measure G) A ≠ ∞ ∧
      ∀ g ∈ K, (1 - ε) * (Measure.haar : Measure G).real A ≤
        (Measure.haar : Measure G).real ((fun x => g⁻¹ * x) ⁻¹' A ∩ A)) :
    WeaklyContainedIn π (leftRegular G) := by
  intro v K hK ε hε
  set μ : Measure G := Measure.haar
  have hv : 0 ≤ ‖v‖ ^ 2 := by positivity
  obtain ⟨A, hA, hA0, hAt, hFA⟩ := hF K hK (ε / (‖v‖ ^ 2 + 1)) (by positivity)
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 hAt
  let c : ℂ := ((‖v‖ / Real.sqrt (μ.real A) : ℝ) : ℂ)
  refine ⟨1, fun _ => indicatorConstLp 2 hA hAt c, fun g hg => ?_⟩
  have hpre : MeasurableSet ((fun x => g⁻¹ * x) ⁻¹' A) := hA.preimage (measurable_const_mul _)
  have hpret : μ ((fun x => g⁻¹ * x) ⁻¹' A) ≠ ∞ := by
    rwa [(measurePreserving_mul_left μ g⁻¹).measure_preimage hA.nullMeasurableSet]
  have h1 : ((leftRegular G).ρ g) (indicatorConstLp 2 hA hAt c) =
      indicatorConstLp 2 hpre hpret c := rfl
  have h2 : ⟪π.ρ g v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [hπ, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have h3 : ⟪(indicatorConstLp 2 hpre hpret c : Lp ℂ 2 μ), indicatorConstLp 2 hA hAt c⟫_ℂ =
      μ.real ((fun x => g⁻¹ * x) ⁻¹' A ∩ A) • ⟪c, c⟫_ℂ :=
    L2.inner_indicatorConstLp_indicatorConstLp hpre hA hpret hAt c c
  rw [h1, h2]
  erw [h3]
  have hc : ⟪c, c⟫_ℂ = ((‖v‖ ^ 2 / μ.real A : ℝ) : ℂ) := by
    have hn : ‖c‖ ^ 2 = ‖v‖ ^ 2 / μ.real A := by
      simp only [c, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity), div_pow, Real.sq_sqrt hApos.le]
    rw [inner_self_eq_norm_sq_to_K, ← hn]; norm_cast
  rw [hc, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have hle : μ.real ((fun x => g⁻¹ * x) ⁻¹' A ∩ A) ≤ μ.real A :=
    measureReal_mono Set.inter_subset_right hAt
  have hlo := hFA g hg
  have key : μ.real ((fun x => g⁻¹ * x) ⁻¹' A ∩ A) * (‖v‖ ^ 2 / μ.real A) ≤ ‖v‖ ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hApos]; nlinarith
  rw [abs_of_nonneg (by linarith)]
  have hεv : ε / (‖v‖ ^ 2 + 1) * ‖v‖ ^ 2 < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have : ‖v‖ ^ 2 - μ.real ((fun x => g⁻¹ * x) ⁻¹' A ∩ A) * (‖v‖ ^ 2 / μ.real A)
      ≤ ε / (‖v‖ ^ 2 + 1) * ‖v‖ ^ 2 := by
    have e : μ.real ((fun x => g⁻¹ * x) ⁻¹' A ∩ A) * (‖v‖ ^ 2 / μ.real A) =
        (μ.real ((fun x => g⁻¹ * x) ⁻¹' A ∩ A) / μ.real A) * ‖v‖ ^ 2 := by ring
    rw [e]
    have : 1 - ε / (‖v‖ ^ 2 + 1) ≤ μ.real ((fun x => g⁻¹ * x) ⁻¹' A ∩ A) / μ.real A := by
      rw [le_div_iff₀ hApos]; linarith
    nlinarith
  linarith

end WeakContainment

/-! ## Commutative groups -/

/-- Exponential growth beats polynomial growth: `r^n ≤ (n+1)^k` fails for some `n` if `r > 1`. -/
lemma not_forall_pow_le_pow (k : ℕ) {r : ℝ} (hr : 1 < r) :
    ¬ ∀ n : ℕ, r ^ n ≤ ((n : ℝ) + 1) ^ k := by
  intro h
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k hr).comp (tendsto_add_atTop_nat 1)
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (inv_pos.mpr hr0))).exists
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at hn
  have h1 := h n
  rw [div_lt_iff₀ (pow_pos hr0 _)] at hn
  have he : r⁻¹ * r ^ (n + 1) = r ^ n := by
    rw [pow_succ, mul_comm, mul_assoc, mul_inv_cancel₀ hr0.ne', mul_one]
  linarith

section Foelner

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- **Følner sets** for a commutative locally compact group with a compact open subgroup `C`:
uniformly on each compact `K`, there are sets `A` of finite positive Haar measure with
`μ(gA ∩ A) ≥ (1 - ε) μ(A)` (`A = ⋃_{a ∈ [0,n]^k} t^a C`, polynomial growth). -/
theorem foelner_of_compactOpenSubgroup (C : Subgroup G) (hCc : IsCompact (C : Set G))
    (hCo : IsOpen (C : Set G)) :
    ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ A : Set G, MeasurableSet A ∧
      (Measure.haar : Measure G) A ≠ 0 ∧ (Measure.haar : Measure G) A ≠ ∞ ∧
      ∀ g ∈ K, (1 - ε) * (Measure.haar : Measure G).real A ≤
        (Measure.haar : Measure G).real ((fun x => g⁻¹ * x) ⁻¹' A ∩ A) := by
  classical
  intro K hK ε hε
  set μ : Measure G := Measure.haar
  -- cover `K` by finitely many cosets `x C`
  obtain ⟨s, -, hKs⟩ := hK.elim_nhds_subcover (fun x => x • (C : Set G)) fun x _ =>
    (hCo.smul x).mem_nhds ⟨1, C.one_mem, mul_one x⟩
  -- the sets `A n = ⋃_{a ∈ [0,n]^s} t^a C`
  let pw : (s → ℕ) → G := fun a => ∏ i : s, (i : G) ^ a i
  let box : ℕ → Finset (s → ℕ) := fun n => Fintype.piFinset fun _ => Finset.range (n + 1)
  let A : ℕ → Set G := fun n => ⋃ a ∈ box n, pw a • (C : Set G)
  have hAo : ∀ n, IsOpen (A n) := fun n => isOpen_biUnion fun a _ => hCo.smul _
  have hAc : ∀ n, IsCompact (A n) := fun n => (box n).isCompact_biUnion fun a _ => hCc.smul _
  have hAt : ∀ n, μ (A n) ≠ ∞ := fun n => (hAc n).measure_lt_top.ne
  have hC_A : ∀ n, (C : Set G) ⊆ A n := by
    intro n x hx
    refine Set.mem_iUnion₂.mpr ⟨0, ?_, ?_⟩
    · simp [box]
    · simpa [pw] using hx
  have hCpos : 0 < μ.real (C : Set G) :=
    ENNReal.toReal_pos (hCo.measure_pos μ ⟨1, C.one_mem⟩).ne' hCc.measure_lt_top.ne
  have hAlow : ∀ n, μ.real (C : Set G) ≤ μ.real (A n) := fun n =>
    measureReal_mono (hC_A n) (hAt n)
  have hAup : ∀ n, μ.real (A n) ≤ ((n : ℝ) + 1) ^ Fintype.card s * μ.real (C : Set G) := by
    intro n
    calc μ.real (A n) ≤ ∑ a ∈ box n, μ.real (pw a • (C : Set G)) :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ a ∈ box n, μ.real (C : Set G) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Measure.real, measure_smul]
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp [box]
  -- translation by `g ∈ K` maps `A n` into `A (n+1)` (uses commutativity)
  have hshift : ∀ n, ∀ g ∈ K, g • A n ⊆ A (n + 1) := by
    intro n g hg
    obtain ⟨i, his, hgi⟩ := Set.mem_iUnion₂.mp (hKs hg)
    obtain ⟨c', hc', rfl⟩ := hgi
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, hya⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨c, hc, rfl⟩ := hya
    refine Set.mem_iUnion₂.mpr ⟨a + Pi.single ⟨i, his⟩ 1, ?_, c' * c, C.mul_mem hc' hc, ?_⟩
    · simp only [box, Fintype.mem_piFinset, Finset.mem_range] at ha ⊢
      intro j
      have := ha j
      simp only [Pi.add_apply]
      by_cases hj : j = ⟨i, his⟩
      · subst hj; simp; omega
      · rw [Pi.single_eq_of_ne hj]; omega
    · have hprod : ∏ j : s, (j : G) ^ (Pi.single (⟨i, his⟩ : s) 1 : s → ℕ) j = i := by
        rw [Finset.prod_eq_single (⟨i, his⟩ : s)
          (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero]) (by simp)]
        simp
      simp only [pw, smul_eq_mul, Pi.add_apply, pow_add, Finset.prod_mul_distrib, hprod]
      ac_rfl
  -- some `n` has small growth
  have hgrow : ∃ n, μ.real (A (n + 1)) ≤ (1 + ε) * μ.real (A n) := by
    by_contra hcon
    push Not at hcon
    apply not_forall_pow_le_pow (Fintype.card s) (show 1 < 1 + ε by linarith)
    intro n
    have hexp : ∀ n, (1 + ε) ^ n * μ.real (C : Set G) ≤ μ.real (A n) := by
      intro n
      induction n with
      | zero => simpa using hAlow 0
      | succ n ih =>
        rw [pow_succ]
        nlinarith [hcon n]
    have := (hexp n).trans (hAup n)
    exact le_of_mul_le_mul_right this hCpos
  obtain ⟨n, hn⟩ := hgrow
  refine ⟨A n, (hAo n).measurableSet, ?_, hAt n, fun g hg => ?_⟩
  · exact (hAo n).measure_ne_zero μ ⟨1, hC_A n C.one_mem⟩
  · have hpre : (fun x => g⁻¹ * x) ⁻¹' A n = g • A n := Set.preimage_smul_inv g (A n)
    have hgA : μ (g • A n) ≠ ∞ := by rw [measure_smul]; exact hAt n
    have hmeas : μ.real (g • A n) = μ.real (A n) := by simp only [Measure.real, measure_smul]
    have hU : μ.real (g • A n ∪ A n) ≤ μ.real (A (n + 1)) :=
      measureReal_mono (Set.union_subset (hshift n g hg) (fun x hx => by
        obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
        refine Set.mem_iUnion₂.mpr ⟨a, ?_, hxa⟩
        simp only [box, Fintype.mem_piFinset, Finset.mem_range] at ha ⊢
        exact fun j => Nat.lt_succ_of_lt (ha j))) (hAt _)
    have hui := measureReal_union_add_inter (μ := μ) (s := g • A n) (hAo n).measurableSet hgA
      (hAt n)
    rw [hpre]
    nlinarith

end Foelner

/-- **Commutative groups are amenable** (for a locally compact group with a compact open subgroup
`C`): every representation acting trivially is weakly contained in `L²(G)`.  The
topological-group, local-compactness and Hausdorff instances are implicit, so that they unify with
those of the goal. -/
theorem weaklyContainedIn_leftRegular_of_comm {G : Type*} [Group G] [TopologicalSpace G]
    (hcomm : ∀ a b : G, a * b = b * a) {_ : IsTopologicalGroup G} {_ : LocallyCompactSpace G}
    {_ : T2Space G} [MeasurableSpace G] [BorelSpace G] (C : Subgroup G)
    (hCc : IsCompact (C : Set G)) (hCo : IsOpen (C : Set G)) (π : UnitaryRep G)
    (hπ : ∀ g v, π.ρ g v = v) : WeaklyContainedIn π (leftRegular G) := by
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  exact weaklyContainedIn_leftRegular_of_foelner π hπ (foelner_of_compactOpenSubgroup C hCc hCo)

end GSpinGGP
