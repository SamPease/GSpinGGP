/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.SmoothRepresentations

/-!
# The operators `π(f)` for bi-`K`-invariant test functions `f`

`G` is a locally compact group, `K` a compact open subgroup, `π` a unitary representation.

* `opOf_eq_sum_comp`: for `f ∈ C_c^∞(G)` right `K`-invariant, `π(f)` is the finite sum
  `∑_{gK} f(g) π(g) π(1_K)`;
* `opOf_comp_rho_of_rightInvariant`, `comp_opOf_of_intertwines`: `π(f) π(k) = π(f)` for `k ∈ K`, and
  `A π(f) = π'(f) A` for a bounded `G`-map `A : π → π'`;
* `exists_opOf_eq_of_commute` (**density**): if `π^K` is finite-dimensional, a bi-`K`-invariant
  operator that commutes with all bounded `G`-endomorphisms of `π` is `π(f)` for a bi-`K`-invariant
  `f ∈ C_c^∞(G)`.

The last statement is the double commutant theorem on the finite-dimensional space `π^K`.  Let
`x ∈ (π^K)ⁿ` be a basis.  The projection of `πⁿ` to the closed span `M` of `G x` has entries that
commute with `G`, so `A x ∈ M`; the projection to the `K`-fixed vectors maps `M` into the space of the
`π(f) x`, which is closed because it is finite-dimensional.
-/

noncomputable section

open MeasureTheory Topology
open scoped InnerProductSpace

namespace GSpinGGP

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

section Basic

variable {π π' : UnitaryRep G} {K : Subgroup G}

omit [T2Space G] in
/-- If `ρ(g) v` has the constant value `w` under a bounded map `B` on the support of `f`, then
`B π(f) v = (∫ f) w`. -/
theorem apply_opOf_eq_of_forall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : G → ℂ} (hf : f ∈ testFunctions G) (B : π.H →L[ℂ] E) {v : π.H} {w : E}
    (h : ∀ g, f g ≠ 0 → B (π.ρ g v) = w) :
    B (opOf π f v) = (∫ g, f g ∂(Measure.haar : Measure G)) • w := by
  have hint := opIntegrable_of_mem_testFunctions π hf
  rw [opOf_apply π hint, ← B.integral_comp_comm (hint v), ← integral_smul_const]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [map_smul]
  by_cases h0 : f g = 0
  · rw [h0, zero_smul, zero_smul]
  · rw [h g h0]

omit [T2Space G] in
/-- `A π(f) = π'(f) A` for a bounded `G`-map `A : π → π'`. -/
theorem comp_opOf_of_intertwines {f : G → ℂ} (hf : f ∈ testFunctions G) (A : π.H →L[ℂ] π'.H)
    (hA : ∀ g v, A (π.ρ g v) = π'.ρ g (A v)) : A ∘L opOf π f = opOf π' f ∘L A := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hint := opIntegrable_of_mem_testFunctions π hf
  change A (opOf π f v) = opOf π' f (A v)
  rw [opOf_apply π hint, opOf_apply π' (opIntegrable_of_mem_testFunctions π' hf),
    ← A.integral_comp_comm (hint v)]
  exact integral_congr_ae (.of_forall fun g => by simp only [map_smul, hA])

omit [T2Space G] in
/-- `π(f) π(k) = π(f)` for `f` right `K`-invariant and `k ∈ K`. -/
theorem opOf_comp_rho_of_rightInvariant [(Measure.haar : Measure G).IsMulRightInvariant]
    {f : G → ℂ} (hf : f ∈ testFunctions G) (hfK : ∀ k ∈ K, ∀ g, f (g * k) = f g) {k : G}
    (hk : k ∈ K) : opOf π f ∘L π.ρ k = opOf π f := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hint := opIntegrable_of_mem_testFunctions π hf
  change opOf π f (π.ρ k v) = opOf π f v
  rw [opOf_apply π hint, opOf_apply π hint,
    ← integral_mul_right_eq_self (fun g => f g • π.ρ g v) k]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [hfK k hk, map_mul]
  rfl

variable (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
include hKo hKc

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- `1_K ∈ C_c^∞(G)` for `K` compact open. -/
theorem indicator_mem_testFunctions_of_isOpen :
    (K : Set G).indicator (1 : G → ℂ) ∈ testFunctions G :=
  indicator_mem_testFunctions hKc ⟨Subgroup.isClosed_of_isOpen _ hKo, hKo⟩

omit [T2Space G] in
theorem integral_indicator_subgroup_ne_zero :
    ∫ g, (K : Set G).indicator (1 : G → ℂ) g ∂(Measure.haar : Measure G) ≠ 0 := by
  rw [integral_indicator hKo.measurableSet]
  simp only [Pi.one_apply, integral_const, measureReal_restrict_apply_univ, Complex.real_smul,
    mul_one, ne_eq, Complex.ofReal_eq_zero]
  exact (ENNReal.toReal_pos (hKo.measure_pos _ ⟨1, K.one_mem⟩).ne' hKc.measure_lt_top.ne).ne'

/-- `B π(1_K) = vol(K) B` if `B π(k) = B` for `k ∈ K`. -/
theorem apply_opOf_indicator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (B : π.H →L[ℂ] E) {v : π.H} (h : ∀ k ∈ K, B (π.ρ k v) = B v) :
    B (opOf π ((K : Set G).indicator 1) v) =
      (∫ g, (K : Set G).indicator (1 : G → ℂ) g ∂(Measure.haar : Measure G)) • B v :=
  apply_opOf_eq_of_forall (indicator_mem_testFunctions_of_isOpen hKo hKc) B fun k hk =>
    h k (Set.mem_of_indicator_ne_zero hk)

/-- **`π(f) = ∑_{gK} f(g) π(g) π(1_K)`** for `f ∈ C_c^∞(G)` right `K`-invariant; the sum is over any
finite set of cosets containing those on which `f` is not zero. -/
theorem opOf_eq_sum_comp {f : G → ℂ} (hf : f ∈ testFunctions G)
    (hfK : ∀ k ∈ K, ∀ g, f (g * k) = f g) {s : Finset (G ⧸ K)}
    (hs : ∀ c : G ⧸ K, f c.out ≠ 0 → c ∈ s) :
    opOf π f = ∑ c ∈ s, f c.out • (π.ρ c.out ∘L opOf π ((K : Set G).indicator 1)) := by
  classical
  refine ContinuousLinearMap.ext fun v => ?_
  have h1K := opIntegrable_of_mem_testFunctions π (indicator_mem_testFunctions_of_isOpen hKo hKc)
  -- the translate of the integrand of `π(1_K)`
  let Φ (x g : G) : π.H := (K : Set G).indicator (1 : G → ℂ) (x⁻¹ * g) • π.ρ g v
  have hΦ (x : G) : Integrable (Φ x) (Measure.haar : Measure G) ∧
      ∫ g, Φ x g ∂(Measure.haar : Measure G) =
        π.ρ x (opOf π ((K : Set G).indicator 1) v) := by
    have h2 : Φ x = fun g => (fun y => π.ρ x ((K : Set G).indicator (1 : G → ℂ) y • π.ρ y v))
        (x⁻¹ * g) := by
      funext g
      have h3 : π.ρ x (π.ρ (x⁻¹ * g) v) = π.ρ g v := by
        change (π.ρ x * π.ρ (x⁻¹ * g)) v = _
        rw [← map_mul, mul_inv_cancel_left]
      simp only [map_smul, h3, Φ]
    rw [h2]
    refine ⟨((π.ρ x).integrable_comp (h1K v)).comp_mul_left _, ?_⟩
    rw [integral_mul_left_eq_self (fun y => π.ρ x ((K : Set G).indicator (1 : G → ℂ) y • π.ρ y v)),
      (π.ρ x).integral_comp_comm (h1K v), opOf_apply π h1K]
  have hsum : (∑ c ∈ s, f c.out • (π.ρ c.out ∘L opOf π ((K : Set G).indicator 1))) v =
      ∑ c ∈ s, f c.out • ∫ g, Φ c.out g ∂(Measure.haar : Measure G) := by
    rw [sum_apply]
    exact Finset.sum_congr rfl fun c _ => congrArg (f c.out • ·) (hΦ _).2.symm
  rw [hsum, opOf_apply π (opIntegrable_of_mem_testFunctions π hf)]
  simp only [← integral_smul]
  rw [← integral_finsetSum s (f := fun c g => f c.out • Φ c.out g) fun c _ => (hΦ _).1.smul _]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  -- only the coset of `g` contributes
  have hmem (c : G ⧸ K) : c.out⁻¹ * g ∈ K ↔ c = QuotientGroup.mk g := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  have hfg : f (QuotientGroup.mk g : G ⧸ K).out = f g := by
    have h3 := hfK _ ((hmem (QuotientGroup.mk g)).2 rfl) (QuotientGroup.mk g : G ⧸ K).out
    rw [mul_inv_cancel_left] at h3
    exact h3.symm
  rw [Finset.sum_eq_single (QuotientGroup.mk g : G ⧸ K)]
  · change _ = f _ • ((K : Set G).indicator (1 : G → ℂ) _ • π.ρ g v)
    rw [Set.indicator_of_mem (show _ ∈ (K : Set G) from (hmem _).2 rfl), hfg, Pi.one_apply, one_smul]
  · intro c _ hc
    change f _ • ((K : Set G).indicator (1 : G → ℂ) _ • π.ρ g v) = 0
    rw [Set.indicator_of_notMem (show _ ∉ (K : Set G) from fun h => hc ((hmem c).1 h)), zero_smul,
      smul_zero]
  · intro hc
    rw [not_not.1 (mt (hs _) hc), zero_smul]

end Basic

section Density

variable (π : UnitaryRep G) {K : Subgroup G}

/-- The bi-`K`-invariant test functions. -/
def biInvariantTestFunctions (K : Subgroup G) : Submodule ℂ (G → ℂ) where
  carrier := {f | f ∈ testFunctions G ∧ IsBiInvariant K f}
  zero_mem' := ⟨zero_mem _, fun _ _ _ => ⟨rfl, rfl⟩⟩
  add_mem' := fun hf hg => ⟨add_mem hf.1 hg.1, fun k hk x =>
    ⟨congrArg₂ (· + ·) (hf.2 k hk x).1 (hg.2 k hk x).1,
      congrArg₂ (· + ·) (hf.2 k hk x).2 (hg.2 k hk x).2⟩⟩
  smul_mem' := fun c _ hf => ⟨Submodule.smul_mem _ c hf.1, fun k hk x =>
    ⟨congrArg (c • ·) (hf.2 k hk x).1, congrArg (c • ·) (hf.2 k hk x).2⟩⟩

/-- `f ↦ (π(f) xᵢ)ᵢ` on bi-`K`-invariant test functions, as a linear map. -/
def opOfFamily {ι : Type*} (x : ι → π.H) : ↥(biInvariantTestFunctions K) →ₗ[ℂ] (ι → π.H) where
  toFun f i := opOf π f (x i)
  map_add' f g := funext fun i => by
    have hf := opIntegrable_of_mem_testFunctions π f.2.1
    have hg := opIntegrable_of_mem_testFunctions π g.2.1
    have hfg := opIntegrable_of_mem_testFunctions π (f + g).2.1
    change opOf π _ (x i) = opOf π _ (x i) + opOf π _ (x i)
    rw [opOf_apply π hf, opOf_apply π hg, opOf_apply π hfg, ← integral_add (hf _) (hg _)]
    exact integral_congr_ae (.of_forall fun y => add_smul _ _ _)
  map_smul' c f := funext fun i => by
    have hf := opIntegrable_of_mem_testFunctions π f.2.1
    have hcf := opIntegrable_of_mem_testFunctions π (c • f).2.1
    change opOf π _ (x i) = c • opOf π _ (x i)
    rw [opOf_apply π hf, opOf_apply π hcf, ← integral_smul]
    exact integral_congr_ae (.of_forall fun y => mul_smul _ _ _)

variable {π}

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- `1_{K g K}` is a bi-`K`-invariant test function. -/
theorem indicator_doubleCoset_mem (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (g : G) :
    (DoubleCoset.doubleCoset g (K : Set G) K).indicator (1 : G → ℂ) ∈
      biInvariantTestFunctions K := by
  have ho : IsOpen (DoubleCoset.doubleCoset g (K : Set G) K) := hKo.mul_left
  have hc : IsCompact (DoubleCoset.doubleCoset g (K : Set G) K) :=
    (hKc.mul isCompact_singleton).mul hKc
  refine ⟨indicator_mem_testFunctions hc ⟨hc.isClosed, ho⟩, fun k hk x => ⟨?_, ?_⟩⟩
  · refine Set.indicator_eq_indicator ?_ rfl
    simp only [DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      exact ⟨k⁻¹ * a, K.mul_mem (K.inv_mem hk) ha, b, hb, by
        rw [mul_assoc k⁻¹, mul_assoc k⁻¹, ← h, inv_mul_cancel_left]⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨k * a, K.mul_mem hk ha, b, hb, by simp only [mul_assoc]⟩
  · refine Set.indicator_eq_indicator ?_ rfl
    simp only [DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      exact ⟨a, ha, b * k⁻¹, K.mul_mem hb (K.inv_mem hk), by
        rw [← mul_assoc, ← h, mul_inv_cancel_right]⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b * k, K.mul_mem hb hk, by simp only [mul_assoc]⟩

/-- `π(1_K) π(g) v` is a multiple of `π(1_{K g K}) v` for `v ∈ π^K`, with a factor that does not
depend on `v`. -/
theorem exists_opOf_indicator_rho_eq [(Measure.haar : Measure G).IsMulRightInvariant]
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (g : G) :
    ∃ c : ℂ, ∀ v ∈ fixedSpace π K, opOf π ((K : Set G).indicator 1) (π.ρ g v) =
      c • opOf π ((DoubleCoset.doubleCoset g (K : Set G) K).indicator 1) v := by
  obtain ⟨ht, hbi⟩ := indicator_doubleCoset_mem hKo hKc g
  set E := opOf π ((K : Set G).indicator 1)
  set φ : G → ℂ := (DoubleCoset.doubleCoset g (K : Set G) K).indicator 1
  set vK := ∫ g, (K : Set G).indicator (1 : G → ℂ) g ∂(Measure.haar : Measure G)
  set vφ := ∫ g, φ g ∂(Measure.haar : Measure G)
  have hvK : vK ≠ 0 := integral_indicator_subgroup_ne_zero hKo hKc
  have hvφ : vφ ≠ 0 := by
    have ho : IsOpen (DoubleCoset.doubleCoset g (K : Set G) K) := hKo.mul_left
    have hc : IsCompact (DoubleCoset.doubleCoset g (K : Set G) K) :=
      (hKc.mul isCompact_singleton).mul hKc
    simp only [vφ, φ]
    rw [integral_indicator ho.measurableSet]
    simp only [Pi.one_apply, integral_const, measureReal_restrict_apply_univ, Complex.real_smul,
      mul_one, ne_eq, Complex.ofReal_eq_zero]
    exact (ENNReal.toReal_pos (ho.measure_pos _
      ⟨g, DoubleCoset.mem_doubleCoset_self (K : Subgroup G) K g⟩).ne' hc.measure_lt_top.ne).ne'
  refine ⟨vφ⁻¹ * vK, fun v hv => ?_⟩
  -- `E π(φ) v = vol(K) π(φ) v`
  have h1 : E (opOf π φ v) = vK • opOf π φ v :=
    apply_opOf_indicator (v := opOf π φ v) hKo hKc (ContinuousLinearMap.id ℂ π.H) fun k hk =>
      rho_opOf_of_leftInvariant π (fun k hk x => (hbi k hk x).1) hk v
  -- `E π(φ) v = vol(K g K) E π(g) v`
  have h2 : E (opOf π φ v) = vφ • E (π.ρ g v) := by
    refine apply_opOf_eq_of_forall ht E fun y hy => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.1 (Set.mem_of_indicator_ne_zero hy)
    have h3 : π.ρ (a * g * b) v = π.ρ a (π.ρ g v) := by
      rw [map_mul, map_mul]
      change π.ρ a (π.ρ g (π.ρ b v)) = _
      rw [hv b hb]
    rw [h3]
    exact congrArg (fun S => S (π.ρ g v)) (opOf_comp_rho_of_rightInvariant (π := π)
      (indicator_mem_testFunctions_of_isOpen hKo hKc)
      (fun k hk x => indicator_subgroup_mul_right hk x) ha)
  rw [mul_smul, ← h1, h2, inv_smul_smul₀ hvφ]

/-- `gⁿ` on the Hilbert sum of `n` copies of `π`. -/
private def copies (π : UnitaryRep G) (ι : Type) [Fintype ι] (g : G) :
    PiLp 2 (fun _ : ι => π.H) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : ι => π.H) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ => π.isUnitary.toLinearIsometryEquiv g

/-- The closed `G`-span of `x` in the Hilbert sum of `n` copies of `π`. -/
private def closedSpan {ι : Type} [Fintype ι] (x : PiLp 2 (fun _ : ι => π.H)) :
    Submodule ℂ (PiLp 2 (fun _ : ι => π.H)) :=
  (Submodule.span ℂ (Set.range fun g => copies π ι g x)).topologicalClosure

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
private theorem copies_mul {ι : Type} [Fintype ι] (g h : G) (y : PiLp 2 (fun _ : ι => π.H)) :
    copies π ι g (copies π ι h y) = copies π ι (g * h) y := by
  refine PiLp.ext fun i => ?_
  change π.ρ g (π.ρ h (y i)) = π.ρ (g * h) (y i)
  rw [map_mul]; rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
private theorem copies_mem_closedSpan {ι : Type} [Fintype ι] (x : PiLp 2 (fun _ : ι => π.H)) (g : G)
    {y : PiLp 2 (fun _ : ι => π.H)} (hy : y ∈ closedSpan x) : copies π ι g y ∈ closedSpan x := by
  have h : closedSpan x ≤ (closedSpan x).comap (copies π ι g).toLinearEquiv.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage (copies π ι g).continuous)
    rintro _ ⟨h, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g * h, (copies_mul g h x).symm⟩)
  exact h hy

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- An operator that commutes with the `G`-endomorphisms of `π` maps `x ∈ πⁿ` into the closed
`G`-span of `x`: it commutes with the entries of the projection to that span. -/
private theorem apply_mem_closedSpan {A : π.H →L[ℂ] π.H}
    (hcomm : ∀ B : π.H →L[ℂ] π.H, (∀ g, B ∘L π.ρ g = π.ρ g ∘L B) → B ∘L A = A ∘L B)
    {ι : Type} [Fintype ι] (x : PiLp 2 (fun _ : ι => π.H)) :
    WithLp.toLp 2 (fun i => A (x i)) ∈ closedSpan x := by
  classical
  have : CompleteSpace ↥(closedSpan x) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set P := (closedSpan x).starProjection
  -- `P` commutes with `G`
  have hP (g : G) (y : PiLp 2 (fun _ : ι => π.H)) : P (copies π ι g y) = copies π ι g (P y) := by
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (copies_mem_closedSpan x g (Submodule.starProjection_apply_mem _ y)) fun w hw => ?_)
    have h1 : w = copies π ι g (copies π ι g⁻¹ w) := by
      rw [copies_mul, mul_inv_cancel]
      refine PiLp.ext fun i => ?_
      change _ = π.ρ 1 (w i)
      rw [map_one]; rfl
    rw [h1, ← map_sub, LinearIsometryEquiv.inner_map_map]
    exact Submodule.starProjection_inner_eq_zero y _ (copies_mem_closedSpan x g⁻¹ hw)
  -- the entries of `P`
  let sg (j : ι) : π.H →L[ℂ] PiLp 2 (fun _ : ι => π.H) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => π.H)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℂ (fun _ : ι => π.H) j
  let pr (i : ι) : PiLp 2 (fun _ : ι => π.H) →L[ℂ] π.H := PiLp.proj 2 (fun _ : ι => π.H) i
  have hsg (g : G) (j : ι) (v : π.H) : sg j (π.ρ g v) = copies π ι g (sg j v) := by
    refine PiLp.ext fun i => ?_
    change (Pi.single j (π.ρ g v) : ι → π.H) i = π.ρ g ((Pi.single j v : ι → π.H) i)
    by_cases h : i = j
    · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]
  have hentry (i j : ι) : (pr i ∘L P ∘L sg j) ∘L A = A ∘L (pr i ∘L P ∘L sg j) :=
    hcomm _ fun g => ContinuousLinearMap.ext fun v => by
      change pr i (P (sg j (π.ρ g v))) = π.ρ g (pr i (P (sg j v)))
      rw [hsg, hP]; rfl
  have hdec (y : PiLp 2 (fun _ : ι => π.H)) : y = ∑ j, sg j (y j) := by
    refine (WithLp.ofLp_injective 2) ?_
    rw [WithLp.ofLp_sum]
    exact (Finset.univ_sum_single (WithLp.ofLp y)).symm
  have hx : P x = x := Submodule.starProjection_eq_self_iff.2
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, PiLp.ext fun i => by
      change π.ρ 1 (x i) = x i
      rw [map_one]; rfl⟩))
  refine Submodule.starProjection_eq_self_iff.1 (PiLp.ext fun i => ?_)
  change pr i (P _) = A (x i)
  rw [hdec (WithLp.toLp 2 fun i => A (x i)), map_sum, map_sum]
  calc ∑ j, pr i (P (sg j (A (x j)))) = ∑ j, A (pr i (P (sg j (x j)))) :=
        Finset.sum_congr rfl fun j _ => congrArg (fun S => S (x j)) (hentry i j)
    _ = A (pr i (P (∑ j, sg j (x j)))) := by simp only [map_sum]
    _ = A (x i) := by rw [← hdec x, hx]; rfl

/-- **Density**: let `π^K` be finite-dimensional, and let `A` be a bi-`K`-invariant operator that
commutes with every bounded `G`-endomorphism of `π`.  Then `A = π(f)` for a bi-`K`-invariant
`f ∈ C_c^∞(G)`. -/
theorem exists_opOf_eq_of_commute [(Measure.haar : Measure G).IsMulRightInvariant]
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    [FiniteDimensional ℂ ↥(fixedSpace π K)] {A : π.H →L[ℂ] π.H}
    (hA : ∀ k ∈ K, π.ρ k ∘L A = A ∧ A ∘L π.ρ k = A)
    (hcomm : ∀ B : π.H →L[ℂ] π.H, (∀ g, B ∘L π.ρ g = π.ρ g ∘L B) → B ∘L A = A ∘L B) :
    ∃ f ∈ testFunctions G, IsBiInvariant K f ∧ opOf π f = A := by
  let b := Module.finBasis ℂ ↥(fixedSpace π K)
  let x : Fin (Module.finrank ℂ ↥(fixedSpace π K)) → π.H := fun i => b i
  set E := opOf π ((K : Set G).indicator 1)
  set vK := ∫ g, (K : Set G).indicator (1 : G → ℂ) g ∂(Measure.haar : Measure G)
  have hvK : vK ≠ 0 := integral_indicator_subgroup_ne_zero hKo hKc
  -- `W` is the space of the `(π(f) xᵢ)ᵢ`; it is closed
  let W := LinearMap.range (opOfFamily π (K := K) x)
  have hWfin : FiniteDimensional ℂ ↥W := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := LinearMap.range ((fixedSpace π K).subtype.compLeft (Fin _))) ?_
    rintro _ ⟨f, rfl⟩
    exact ⟨fun i => ⟨opOf π f (x i), fun k hk =>
      rho_opOf_of_leftInvariant π (fun k hk g => (f.2.2 k hk g).1) hk _⟩, rfl⟩
  have hWcl := W.isClosed_of_finiteDimensional
  -- `y ↦ (E yᵢ)ᵢ` maps the closed span of `G x` into `W`
  let Φ : PiLp 2 (fun _ : Fin (Module.finrank ℂ ↥(fixedSpace π K)) => π.H) →L[ℂ]
      (Fin (Module.finrank ℂ ↥(fixedSpace π K)) → π.H) :=
    ContinuousLinearMap.pi fun i => E ∘L PiLp.proj 2 (fun _ => π.H) i
  have hΦ : closedSpan (WithLp.toLp 2 x) ≤ W.comap Φ.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (hWcl.preimage Φ.continuous)
    rintro _ ⟨g, rfl⟩
    obtain ⟨c, hc⟩ := exists_opOf_indicator_rho_eq (π := π) hKo hKc g
    exact ⟨c • ⟨_, indicator_doubleCoset_mem hKo hKc g⟩, (map_smul _ _ _).trans
      (funext fun i => (hc (x i) (b i).2).symm)⟩
  obtain ⟨f, hf⟩ := hΦ (apply_mem_closedSpan hcomm (WithLp.toLp 2 x))
  have hEA (v : π.H) : E (A v) = vK • A v :=
    apply_opOf_indicator hKo hKc (ContinuousLinearMap.id ℂ π.H) fun k hk =>
      congrArg (fun S => S v) (hA k hk).1
  have hfx (i) : opOf π f (x i) = vK • A (x i) := (congrFun hf i).trans (hEA (x i))
  refine ⟨vK⁻¹ • (f : G → ℂ), (vK⁻¹ • f).2.1, (vK⁻¹ • f).2.2, ?_⟩
  have hsm : opOf π (vK⁻¹ • (f : G → ℂ)) = vK⁻¹ • opOf π f := ContinuousLinearMap.ext fun v =>
    congrFun (map_smul (opOfFamily π (K := K) fun _ : Unit => v) vK⁻¹ f) ()
  -- the two operators agree on `π^K`, hence everywhere
  have hV (v : ↥(fixedSpace π K)) : opOf π f v = vK • A v := by
    have h : (opOf π f).toLinearMap ∘ₗ (fixedSpace π K).subtype =
        vK • (A.toLinearMap ∘ₗ (fixedSpace π K).subtype) := b.ext hfx
    exact LinearMap.congr_fun h v
  rw [hsm]
  refine ContinuousLinearMap.ext fun v => ?_
  have hEv : E v ∈ fixedSpace π K := fun k hk =>
    rho_opOf_of_leftInvariant π (fun k hk g => indicator_subgroup_mul_left hk g) hk v
  have h1 : opOf π f (E v) = vK • opOf π f v := apply_opOf_indicator hKo hKc _ fun k hk =>
    congrArg (fun S => S v) (opOf_comp_rho_of_rightInvariant f.2.1
      (fun k hk g => (f.2.2 k hk g).2) hk)
  have h2 : A (E v) = vK • A v := apply_opOf_indicator hKo hKc _ fun k hk =>
    congrArg (fun S => S v) (hA k hk).2
  have h3 := hV ⟨E v, hEv⟩
  simp only [h1, h2] at h3
  change vK⁻¹ • opOf π f v = A v
  rw [smul_right_injective π.H hvK h3, inv_smul_smul₀ hvK]

end Density

end GSpinGGP
