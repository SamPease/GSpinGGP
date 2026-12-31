/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CharacterIndependence
import TauCeti.Analysis.VonNeumannAlgebra.Density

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

The last statement follows from von Neumann's density theorem: if `x` is a basis of `π^K`, then
`A x` is a limit of the `a x`, `a` a linear combination of the `π(g)`.  The projection to the
`K`-fixed vectors maps these into the space of the `π(f) x`, which is closed because it is
finite-dimensional.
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
  exact haar_toReal_ne_zero_of_isOpen_isCompact hKo hKc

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
    rw [Set.indicator_of_mem (show _ ∈ (K : Set G) from (hmem _).2 rfl), hfg, Pi.one_apply,
      one_smul]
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

/-- `π(1_K) π(g) v` is a multiple of `π(1_{K g K}) v` for `v ∈ π^K`, with a factor that does not
depend on `v`. -/
theorem exists_opOf_indicator_rho_eq [(Measure.haar : Measure G).IsMulRightInvariant]
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (g : G) :
    ∃ c : ℂ, ∀ v ∈ fixedSpace π K, opOf π ((K : Set G).indicator 1) (π.ρ g v) =
      c • opOf π ((DoubleCoset.doubleCoset g (K : Set G) K).indicator 1) v := by
  obtain ⟨ht, hbi⟩ := indicator_doubleCoset_mem hKo hKc g 1
  rw [one_smul] at ht hbi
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

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The star algebra generated by the `π(g)` is their linear span. -/
private theorem mem_span_of_mem_adjoin {a : π.H →L[ℂ] π.H}
    (ha : a ∈ StarAlgebra.adjoin ℂ (Set.range π.ρ)) : a ∈ Submodule.span ℂ (Set.range π.ρ) := by
  induction ha using StarAlgebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, map_one π.ρ⟩)
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
    exact ⟨g * h, map_mul _ _ _⟩
  | star x h0 hx =>
    clear h0
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact Submodule.subset_span ⟨g⁻¹, (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => by
        have h := π.isUnitary.inner_map_map g (π.ρ g⁻¹ v) w
        have h1 : π.ρ g (π.ρ g⁻¹ v) = v := by
          change (π.ρ g * π.ρ g⁻¹) v = v
          rw [← map_mul, mul_inv_cancel, map_one]; rfl
        exact h.symm.trans (congrArg (⟪·, π.ρ g w⟫_ℂ) h1)⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- An operator that commutes with the `G`-endomorphisms of `π` is a limit, at finitely many vectors
at a time, of linear combinations of the `π(g)` (von Neumann's density theorem). -/
private theorem apply_mem_closure_span {A : π.H →L[ℂ] π.H}
    (hcomm : ∀ B : π.H →L[ℂ] π.H, (∀ g, B ∘L π.ρ g = π.ρ g ∘L B) → B ∘L A = A ∘L B)
    {ι : Type} [Finite ι] (x : ι → π.H) :
    (fun i => A (x i)) ∈ closure ((fun (a : π.H →L[ℂ] π.H) i => a (x i)) ''
      (Submodule.span ℂ (Set.range π.ρ) : Set (π.H →L[ℂ] π.H))) := by
  have hA : A ∈ (StarAlgebra.adjoin ℂ (Set.range π.ρ) :
      Set (π.H →L[ℂ] π.H)).centralizer.centralizer := fun B hB =>
    hcomm B fun g => (hB _ (StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩)).symm
  have := Fintype.ofFinite ι
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨a, ha, h⟩ :=
    StarSubalgebra.exists_forall_norm_sub_apply_lt_of_mem_centralizer_centralizer _ hA x hε
  exact ⟨_, ⟨a, mem_span_of_mem_adjoin ha, rfl⟩,
    (dist_pi_lt_iff hε).2 fun i => (dist_eq_norm _ _).trans_lt (h i)⟩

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
  -- `y ↦ (E yᵢ)ᵢ` maps the `(a xᵢ)ᵢ`, `a` in the span of the `π(g)`, into `W`
  have hmaps : ∀ a ∈ Submodule.span ℂ (Set.range π.ρ), (fun i => E (a (x i))) ∈ W := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨g, rfl⟩ := ha
      obtain ⟨c, hc⟩ := exists_opOf_indicator_rho_eq (π := π) hKo hKc g
      have hmem := indicator_doubleCoset_mem hKo hKc g 1
      rw [one_smul] at hmem
      exact ⟨c • ⟨_, hmem⟩, (map_smul _ _ _).trans (funext fun i => (hc (x i) (b i).2).symm)⟩
    | zero =>
      have h0 : (fun i => E ((0 : π.H →L[ℂ] π.H) (x i))) = 0 := funext fun i => map_zero E
      rw [h0]; exact W.zero_mem
    | add a a' _ _ h h' =>
      have h0 : (fun i => E ((a + a') (x i))) = (fun i => E (a (x i))) + fun i => E (a' (x i)) :=
        funext fun i => map_add E _ _
      rw [h0]; exact W.add_mem h h'
    | smul c a _ h =>
      have h0 : (fun i => E ((c • a) (x i))) = c • fun i => E (a (x i)) :=
        funext fun i => map_smul E _ _
      rw [h0]; exact W.smul_mem c h
  have hΦ : Continuous fun (y : Fin (Module.finrank ℂ ↥(fixedSpace π K)) → π.H) i => E (y i) :=
    continuous_pi fun i => E.continuous.comp (continuous_apply i)
  obtain ⟨f, hf⟩ : (fun i => E (A (x i))) ∈ W := hWcl.closure_subset
    (map_mem_closure hΦ (apply_mem_closure_span hcomm x) (by
      rintro _ ⟨a, ha, rfl⟩
      exact hmaps a ha))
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
