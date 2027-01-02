/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.UnitarySchur

/-!
# The trivial representation, and its weak containment in `L²(G)` for commutative `G`

* `trivialRep G`: the trivial representation on `ℂ`; it is irreducible.
* `weaklyContainedIn_leftRegular_of_foelner`: the Følner criterion for `1 ≺ λ_G`.
* `weaklyContainedIn_leftRegular_of_compactSpace`: a compact group satisfies it.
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
    (v : (trivialRep G).H) : (trivialRep G).ρ g v = v := rfl

theorem trivialRep_comap {G H : Type} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (f : H →* G) (hf : Continuous f) :
    (trivialRep G).comap f hf = trivialRep H := rfl

theorem trivialRep_isIrreducible (G : Type) [Group G] [TopologicalSpace G] :
    (trivialRep G).IsIrreducible :=
  isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)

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
  refine (congrArg (fun z : ℂ => ‖((‖v‖ ^ 2 : ℝ) : ℂ) - z‖) h3).trans_lt ?_
  have hc : ⟪c, c⟫_ℂ = ((‖v‖ ^ 2 / μ.real A : ℝ) : ℂ) := by
    have hn : ‖c‖ ^ 2 = ‖v‖ ^ 2 / μ.real A := by
      simp only [c, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity), div_pow, Real.sq_sqrt hApos.le]
    rw [inner_self_eq_norm_sq_to_K, ← hn]; norm_cast
  have hreal : ((‖v‖ ^ 2 : ℝ) : ℂ) - μ.real ((fun x => g⁻¹ * x) ⁻¹' A ∩ A) • ⟪c, c⟫_ℂ =
      ((‖v‖ ^ 2 - μ.real ((fun x => g⁻¹ * x) ⁻¹' A ∩ A) * (‖v‖ ^ 2 / μ.real A) : ℝ) : ℂ) := by
    rw [hc, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  rw [hreal, Complex.norm_real, Real.norm_eq_abs]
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

/-- **A compact group**: a representation acting trivially is weakly contained in `L²(G)`. -/
theorem weaklyContainedIn_leftRegular_of_compactSpace [CompactSpace G] (π : UnitaryRep G)
    (hπ : ∀ g v, π.ρ g v = v) : WeaklyContainedIn π (leftRegular G) :=
  weaklyContainedIn_leftRegular_of_foelner π hπ fun _ _ ε hε =>
    ⟨Set.univ, .univ, isOpen_univ.measure_ne_zero _ Set.univ_nonempty,
      isCompact_univ.measure_lt_top.ne, fun g _ => by
        rw [Set.preimage_univ, Set.univ_inter]
        nlinarith [measureReal_nonneg (μ := (Measure.haar : Measure G)) (s := Set.univ)]⟩

end WeakContainment

/-! ## Commutative groups -/

/-- Exponential growth beats polynomial growth: `r^n ≤ (n+1)^k` fails for some `n` if `r > 1`. -/
private theorem not_forall_pow_le_pow (k : ℕ) {r : ℝ} (hr : 1 < r) :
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

/-- The product `t^a = ∏ t_i^{a_i}` over a finite set `s`. -/
private def boxPow (s : Finset G) (a : s → ℕ) : G := ∏ i : s, (i : G) ^ a i

/-- The exponents `a ∈ [0, n]^s`. -/
private def box (s : Finset G) (n : ℕ) : Finset (s → ℕ) :=
  letI := Classical.decEq s
  Fintype.piFinset fun _ => Finset.range (n + 1)

/-- The set `A_n = ⋃_{a ∈ [0,n]^s} t^a C`. -/
private def boxSet (C : Subgroup G) (s : Finset G) (n : ℕ) : Set G :=
  ⋃ a ∈ box s n, boxPow s a • (C : Set G)

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem mem_box {s : Finset G} {n : ℕ} {a : s → ℕ} : a ∈ box s n ↔ ∀ i, a i ≤ n := by
  simp [box]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem subset_boxSet (C : Subgroup G) (s : Finset G) (n : ℕ) :
    (C : Set G) ⊆ boxSet C s n := fun x hx =>
  Set.mem_iUnion₂.mpr ⟨0, mem_box.2 fun _ => n.zero_le, by simpa [boxPow] using hx⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem boxSet_subset_succ (C : Subgroup G) (s : Finset G) (n : ℕ) :
    boxSet C s n ⊆ boxSet C s (n + 1) :=
  Set.biUnion_subset_biUnion_left fun _ ha => mem_box.2 fun i => (mem_box.1 ha i).trans n.le_succ

omit [T2Space G] in
/-- Polynomial growth: `μ(A_n) ≤ (n+1)^|s| μ(C)`. -/
private theorem measureReal_boxSet_le (C : Subgroup G) (s : Finset G) (n : ℕ) :
    (Measure.haar : Measure G).real (boxSet C s n) ≤
      ((n : ℝ) + 1) ^ Fintype.card s * (Measure.haar : Measure G).real (C : Set G) := by
  calc (Measure.haar : Measure G).real (boxSet C s n)
      ≤ ∑ a ∈ box s n, (Measure.haar : Measure G).real (boxPow s a • (C : Set G)) :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ a ∈ box s n, (Measure.haar : Measure G).real (C : Set G) :=
        Finset.sum_congr rfl fun a _ => by simp only [Measure.real, measure_smul]
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [box]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Translation by an element of `t_i C` maps `A_n` into `A_{n+1}`; this uses commutativity. -/
private theorem smul_boxSet_subset {C : Subgroup G} {s : Finset G} {g : G}
    (hg : g ∈ ⋃ x ∈ s, x • (C : Set G)) (n : ℕ) : g • boxSet C s n ⊆ boxSet C s (n + 1) := by
  classical
  obtain ⟨i, his, c', hc', rfl⟩ := Set.mem_iUnion₂.mp hg
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨a, ha, c, hc, rfl⟩ := Set.mem_iUnion₂.mp hy
  refine Set.mem_iUnion₂.mpr ⟨a + Pi.single ⟨i, his⟩ 1, mem_box.2 fun j => ?_, c' * c,
    C.mul_mem hc' hc, ?_⟩
  · refine add_le_add (mem_box.1 ha j) ?_
    by_cases hj : j = ⟨i, his⟩
    · rw [hj, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj]; exact zero_le_one
  · have hprod : ∏ j : s, (j : G) ^ (Pi.single (⟨i, his⟩ : s) 1 : s → ℕ) j = i := by
      rw [Finset.prod_eq_single (⟨i, his⟩ : s)
        (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero]) (by simp)]
      simp
    simp only [boxPow, smul_eq_mul, Pi.add_apply, pow_add, Finset.prod_mul_distrib, hprod]
    ac_rfl

/-- A sequence `m` with `c ≤ m 0`, `c > 0` and `m n ≤ (n+1)^k c` has `m (n+1) ≤ (1+ε) m n` for some
`n`. -/
private theorem exists_le_mul_of_le_pow {m : ℕ → ℝ} {c : ℝ} {k : ℕ} (hc : 0 < c) (h0 : c ≤ m 0)
    (hm : ∀ n : ℕ, m n ≤ ((n : ℝ) + 1) ^ k * c) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, m (n + 1) ≤ (1 + ε) * m n := by
  by_contra! hcon
  refine not_forall_pow_le_pow k (show 1 < 1 + ε by linarith) fun n => ?_
  have hexp : ∀ n, (1 + ε) ^ n * c ≤ m n := fun n => by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [pow_succ]
      nlinarith [hcon n]
  exact le_of_mul_le_mul_right ((hexp n).trans (hm n)) hc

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
  intro K hK ε hε
  set μ : Measure G := Measure.haar
  -- cover `K` by finitely many cosets `x C`
  obtain ⟨s, -, hKs⟩ := hK.elim_nhds_subcover (fun x => x • (C : Set G)) fun x _ =>
    (hCo.smul x).mem_nhds ⟨1, C.one_mem, mul_one x⟩
  have hAo : ∀ n, IsOpen (boxSet C s n) := fun n => isOpen_biUnion fun a _ => hCo.smul _
  have hAt : ∀ n, μ (boxSet C s n) ≠ ∞ := fun n =>
    ((box s n).isCompact_biUnion fun a _ => hCc.smul _).measure_lt_top.ne
  have hCpos : 0 < μ.real (C : Set G) :=
    ENNReal.toReal_pos (hCo.measure_pos μ ⟨1, C.one_mem⟩).ne' hCc.measure_lt_top.ne
  obtain ⟨n, hn⟩ := exists_le_mul_of_le_pow (m := fun n => μ.real (boxSet C s n)) hCpos
    (measureReal_mono (subset_boxSet C s 0) (hAt 0)) (measureReal_boxSet_le C s) hε
  refine ⟨boxSet C s n, (hAo n).measurableSet,
    (hAo n).measure_ne_zero μ ⟨1, subset_boxSet C s n C.one_mem⟩, hAt n, fun g hg => ?_⟩
  have hgA : μ (g • boxSet C s n) ≠ ∞ := by rw [measure_smul]; exact hAt n
  have hmeas : μ.real (g • boxSet C s n) = μ.real (boxSet C s n) := by
    simp only [Measure.real, measure_smul]
  have hU : μ.real (g • boxSet C s n ∪ boxSet C s n) ≤ μ.real (boxSet C s (n + 1)) :=
    measureReal_mono (Set.union_subset (smul_boxSet_subset (hKs hg) n) (boxSet_subset_succ C s n))
      (hAt _)
  have hui := measureReal_union_add_inter (μ := μ) (s := g • boxSet C s n) (hAo n).measurableSet hgA
    (hAt n)
  rw [show (fun x => g⁻¹ * x) ⁻¹' boxSet C s n = g • boxSet C s n from Set.preimage_smul_inv g _]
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
