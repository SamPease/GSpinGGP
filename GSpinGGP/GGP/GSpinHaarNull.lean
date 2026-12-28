/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.HaarNullParam
import GSpinGGP.Foundations.LocalGroups
import GSpinGGP.GGP.GSpinRegular
import GSpinGGP.Literature.GSpin

/-!
# Zero sets of polynomials on `GSpin(V)(F)` are Haar-null

Let `Q` be a nondegenerate quadratic form over a local field `F` (`p`-adic, `ℝ` or `ℂ`) and `f` a
polynomial in the matrix entries of `P : GSpin(V) → SO(V)` with `f(1) ≠ 0`. Then
`{x ∈ GSpin(V)(F) | f(P(x)) = 0}` has Haar measure `0`. This is the usual fact that a proper
Zariski-closed subset of a connected group is null, for functions pulled back from `SO(V)`.

The proof uses no manifold structure, so it is the same over the three kinds of fields. By
Cartan–Dieudonné every element of `SO(V)` is a product of `m = dim V` pairs of reflections, so the
map `φ : (V × V)^m → GSpin(V)`, `(uᵢ, wᵢ) ↦ ∏ uᵢ wᵢ`, is onto modulo scalars. For every `g` the
function `y ↦ f(P(g φ(y)))` is rational in `y`, and it is regular and nonzero at a `y₀` with
`P(φ(y₀)) = P(g)⁻¹`; so its zeros are null in `(V × V)^m`. By Fubini
(`measure_eq_zero_of_forall_param`) the zeros of `f ∘ P` are null in `GSpin(V)`.

The result (`measure_preimage_compl_eq_zero_of_mem_genericAt`) is stated for a group `G` with maps
`π : G → GSpin(V)` and `j : GSpin(V) → G` such that `π(g j(s)) = π(g) s`: this covers `GSpin(V)`
itself, and `G = GSpin(W) × GSpin(V)` with `π(g) = g_W⁻¹ g_V`.
-/

noncomputable section

open MeasureTheory Module QuadraticMap

namespace GSpinGGP

section Word

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]

open Classical in
/-- `ι(u) ι(w) ∈ GSpin(V)` for anisotropic `u, w`, and `1` otherwise. -/
def gspinPairD (Q : QuadraticForm K V) (p : V × V) : GSpin Q :=
  if h : Q p.1 ≠ 0 ∧ Q p.2 ≠ 0 then gspinPair Q h.1 h.2 else 1

theorem specP_gspinPairD (Q : QuadraticForm K V) {p : V × V} (h1 : Q p.1 ≠ 0) (h2 : Q p.2 ≠ 0)
    (v : V) : specP Q (gspinPairD Q p) v = quadReflection Q p.1 (quadReflection Q p.2 v) := by
  rw [gspinPairD, dite_eq_left ⟨h1, h2⟩]
  exact LinearMap.congr_fun (specP_gspinPair Q h1 h2) v

/-- The product `∏ᵢ uᵢ wᵢ` of a word of `m` pairs of vectors. -/
def gspinWord (Q : QuadraticForm K V) : (m : ℕ) → (Fin m → V × V) → GSpin Q
  | 0, _ => 1
  | m + 1, y => gspinPairD Q (y 0) * gspinWord Q m fun i => y i.succ

variable [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- **Cartan–Dieudonné for words of fixed length**: for `V ≠ 0`, the elements of `SO(V)` are the
products of exactly `dim V` pairs of reflections in anisotropic vectors. -/
theorem exists_specP_gspinWord_eq (hQ : IsNondeg Q) (x : GSpin Q) :
    ∃ y : Fin (finrank K V) → V × V, (∀ i, Q (y i).1 ≠ 0 ∧ Q (y i).2 ≠ 0) ∧
      specP Q (gspinWord Q _ y) = specP Q x := by
  classical
  have hQ' : Q.Nondegenerate := (isNondeg_iff_nondegenerate Q).1 hQ
  let R : ℕ → (V ≃ₗ[K] V) → Prop := fun m σ => ∃ y : Fin m → V × V,
    (∀ i, Q (y i).1 ≠ 0 ∧ Q (y i).2 ≠ 0) ∧ specP Q (gspinWord Q m y) = σ
  have hcons : ∀ m σ (p : V × V), Q p.1 ≠ 0 → Q p.2 ≠ 0 → R m σ →
      R (m + 1) (specP Q (gspinPairD Q p) * σ) := by
    rintro m _ p h1 h2 ⟨y, hy, rfl⟩
    exact ⟨Fin.cons p y, Fin.cases ⟨h1, h2⟩ hy, by simp [gspinWord]⟩
  -- a word of reflections of length `2 m`
  have hlist : ∀ (m : ℕ) (l : List (TauCeti.QuadraticMap.orthogonalGroup Q)), l.length = 2 * m →
      (∀ r ∈ l, ∃ (v : V) (_ : Invertible (Q v)),
        TauCeti.QuadraticMap.reflectionOrthogonal Q v = r) →
      R m (l.prod : TauCeti.QuadraticMap.orthogonalGroup Q) := by
    intro m
    induction m with
    | zero =>
      intro l hl _
      obtain rfl : l = [] := List.length_eq_zero_iff.1 (by simpa using hl)
      exact ⟨Fin.elim0, fun i => i.elim0, by simp [gspinWord]⟩
    | succ m ih =>
      intro l hl h
      match l, hl, h with
      | r :: r' :: t, hl, h =>
        obtain ⟨u, iu, rfl⟩ := h r (by simp)
        obtain ⟨w, iw, rfl⟩ := h r' (by simp)
        have := hcons m _ (u, w) (isUnit_of_invertible (Q u)).ne_zero
          (isUnit_of_invertible (Q w)).ne_zero
          (ih t (by simp only [List.length_cons] at hl; omega) fun r hr => h r (by simp [hr]))
        convert this using 1
        refine LinearEquiv.ext fun v => ?_
        rw [List.prod_cons, List.prod_cons, Subgroup.coe_mul, Subgroup.coe_mul,
          mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
          specP_gspinPairD Q (isUnit_of_invertible (Q u)).ne_zero
            (isUnit_of_invertible (Q w)).ne_zero, ← quadReflection_eq, ← quadReflection_eq]
        rfl
  have hS : specP Q x ∈ TauCeti.QuadraticMap.specialOrthogonalGroup Q := by
    refine TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.2 ⟨fun v => specP_isometry x v, ?_⟩
    ext
    simpa [LinearEquiv.coe_det] using det_specP x
  obtain ⟨l, hl, hlen, ⟨m, hm⟩, hprod⟩ :=
    TauCeti.QuadraticMap.exists_even_reflectionOrthogonal_list_prod_eq Q hQ' ⟨_, hS⟩
  have h0 : R m (specP Q x) := by
    have := hlist m l (by omega) hl
    rwa [hprod] at this
  -- pad with `s_v s_v = 1`
  rcases Nat.eq_zero_or_pos (finrank K V) with hV | hV
  · obtain rfl : m = finrank K V := by omega
    exact h0
  · have : Nontrivial V := finrank_pos_iff.1 hV
    obtain ⟨v, hv⟩ : ∃ v, Q v ≠ 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨w, hw⟩ := exists_ne (0 : V)
      refine hw ((isNondeg_iff Q).1 hQ w fun u => ?_)
      have := polar_eq_two_mul_bform Q w u
      rw [QuadraticMap.polar, hne, hne, hne, sub_zero, sub_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (Invertible.ne_zero 2)
    have hpad : ∀ n, m ≤ n → R n (specP Q x) := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => exact h0
      | succ n _ ih =>
        convert hcons n _ (v, v) hv hv ih using 1
        have : specP Q (gspinPairD Q (v, v)) = 1 := LinearEquiv.ext fun z => by
          have := invertibleOfNonzero hv
          rw [specP_gspinPairD Q hv hv, ← quadReflection_eq]
          exact LinearEquiv.congr_fun (TauCeti.QuadraticMap.reflection_mul_self Q v) z
        rw [this, one_mul]
    exact hpad _ (by omega)

section Regular

variable {X : Type*} {A : Subalgebra K (X → K)} {x₀ : X}

theorem IsRegularVecAt.quadReflection {u v : X → V} (hu : IsRegularVecAt A x₀ u)
    (hv : IsRegularVecAt A x₀ v) (h0 : Q (u x₀) ≠ 0) :
    IsRegularVecAt A x₀ fun x => quadReflection Q (u x) (v x) := by
  simp only [quadReflection_apply, polar_eq_two_mul_bform]
  exact hv.sub (.smul ((hu.quad Q).inv h0)
    (.smul ((IsRegularAt.const 2).mul (hu.bilin (bform Q) hv)) hu))

theorem isRegularFam_gspinPairD {u w : X → V} (hu : IsRegularVecAt A x₀ u)
    (hw : IsRegularVecAt A x₀ w) (h1 : Q (u x₀) ≠ 0) (h2 : Q (w x₀) ≠ 0) :
    IsRegularFam A x₀ fun x => gspinPairD Q (u x, w x) := fun v => by
  refine (hu.quadReflection (hw.quadReflection (.const v) h2) h1).congr' ?_
  filter_upwards [(hu.quad Q).eventually_ne_zero h1, (hw.quad Q).eventually_ne_zero h2]
    with x hx hx'
  exact (specP_gspinPairD Q (p := (u x, w x)) hx hx' v).symm

theorem isRegularFam_gspinWord : ∀ (m : ℕ) {y : X → Fin m → V × V},
    (∀ i, IsRegularVecAt A x₀ fun x => (y x i).1) → (∀ i, IsRegularVecAt A x₀ fun x => (y x i).2) →
    (∀ i, Q (y x₀ i).1 ≠ 0 ∧ Q (y x₀ i).2 ≠ 0) → IsRegularFam A x₀ fun x => gspinWord Q m (y x)
  | 0, _, _, _, _ => .const 1
  | m + 1, _, h1, h2, h0 =>
    (isRegularFam_gspinPairD (h1 0) (h2 0) (h0 0).1 (h0 0).2).mul
      (isRegularFam_gspinWord m (fun i => h1 i.succ) (fun i => h2 i.succ) fun i => h0 i.succ)

end Regular

end Word

section Null

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] {V : Type*} [AddCommGroup V]
  [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V}

/-- Polynomials in the matrix entries of `P` are continuous on `GSpin(V)(F)`. -/
theorem continuous_of_mem_entryAlg {f : GSpin Q → F} (hf : f ∈ entryAlg Q) : Continuous f := by
  let _ : TopologicalSpace V := moduleTopology F V
  have : IsModuleTopology F V := ⟨rfl⟩
  induction hf using Algebra.adjoin_induction with
  | mem s hs =>
    obtain ⟨φ, v, rfl⟩ := hs
    exact (IsModuleTopology.continuous_of_linearMap φ).comp
      (continuous_specP_apply continuous_id v)
  | algebraMap c => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | mul f g _ _ hf hg => exact hf.mul hg

/-- **Generic subsets of `GSpin(V)(F)` are neighbourhoods of the base point.** -/
theorem mem_nhds_of_mem_genericAt {x₀ : GSpin Q} {S : Set (GSpin Q)}
    (hS : S ∈ genericAt (entryAlg Q) x₀) : S ∈ nhds x₀ := by
  obtain ⟨q, hq, h0, h⟩ := hS
  exact Filter.mem_of_superset ((continuous_of_mem_entryAlg hq).continuousAt.eventually_ne h0) h

/-- A word of pairs depending continuously on a parameter gives a Borel map to `GSpin(V)(F)`: it is
continuous on the open set where the pair is anisotropic, and constant elsewhere. -/
theorem measurable_gspinPairD {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [MeasurableSpace (GSpin Q)] [BorelSpace (GSpin Q)] [TopologicalSpace V]
    [IsModuleTopology F V] {u w : Y → V} (hu : Continuous u) (hw : Continuous w) :
    Measurable fun y => gspinPairD Q (u y, w y) := by
  classical
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup F V
  have : ContinuousSMul F V := IsModuleTopology.toContinuousSMul F V
  have hq : Continuous Q := by
    have : (Q : V → F) = fun v => bform Q v v := funext fun v =>
      (QuadraticMap.associated_eq_self_apply F Q v).symm
    rw [this]
    exact (IsModuleTopology.continuous_bilinear_of_finite_left (bform Q)).comp
      (continuous_id.prodMk continuous_id)
  have hι : Continuous (CliffordAlgebra.ι Q) := IsModuleTopology.continuous_of_linearMap _
  have hU : IsOpen {y | Q (u y) ≠ 0 ∧ Q (w y) ≠ 0} :=
    ((hq.comp hu).isOpen_preimage _ isOpen_ne).inter ((hq.comp hw).isOpen_preimage _ isOpen_ne)
  refine measurable_of_restrict_of_restrict_compl hU.measurableSet ?_ ?_
  · refine Continuous.measurable ?_
    have e : Set.domRestrict {y | Q (u y) ≠ 0 ∧ Q (w y) ≠ 0} (fun y => gspinPairD Q (u y, w y)) =
        fun y => gspinPair Q y.2.1 y.2.2 := funext fun y => dite_eq_left y.2
    rw [e]
    have hu' : Continuous fun y : {y | Q (u y) ≠ 0 ∧ Q (w y) ≠ 0} => u y :=
      hu.comp continuous_subtypeVal
    have hw' : Continuous fun y : {y | Q (u y) ≠ 0 ∧ Q (w y) ≠ 0} => w y :=
      hw.comp continuous_subtypeVal
    refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
    · exact (hι.comp hu').mul (hι.comp hw')
    · exact (((hq.comp hu').mul (hq.comp hw')).inv₀ fun y => mul_ne_zero y.2.1 y.2.2).smul
        ((hι.comp hw').mul (hι.comp hu'))
  · have e : Set.domRestrict {y | Q (u y) ≠ 0 ∧ Q (w y) ≠ 0}ᶜ (fun y => gspinPairD Q (u y, w y)) =
        fun _ => 1 := funext fun y => dite_eq_right y.2
    rw [e]
    exact measurable_const

theorem measurable_gspinWord {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [MeasurableSpace (GSpin Q)] [BorelSpace (GSpin Q)] [TopologicalSpace V]
    [IsModuleTopology F V] [MeasurableMul₂ (GSpin Q)] :
    ∀ (m : ℕ) {y : Y → Fin m → V × V}, Continuous y → Measurable fun t => gspinWord Q m (y t)
  | 0, _, _ => measurable_const
  | m + 1, y, hy =>
    (measurable_gspinPairD (u := fun t => (y t 0).1) (w := fun t => (y t 0).2) (by fun_prop)
      (by fun_prop)).mul (measurable_gspinWord m (y := fun t i => y t i.succ) (by fun_prop))

/-- **A proper Zariski-closed subset is Haar-null**: if `S ⊆ GSpin(V)(F)` contains `{q ≠ 0}` for a
polynomial `q` in the matrix entries of `P` with `q(1) ≠ 0`, then `π⁻¹(S)` has null complement in
`G`, for every group `G` with continuous maps `π : G → GSpin(V)`, `j : GSpin(V) → G` satisfying
`π(g j(s)) = π(g) s`, and every left-invariant measure. Unified: `F` is any local field. -/
theorem measure_preimage_compl_eq_zero_of_mem_genericAt (hQ : IsNondeg Q) {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] {π : G → GSpin Q}
    {j : GSpin Q → G} (hπ : Continuous π) (hj : Continuous j) (hπj : ∀ g s, π (g * j s) = π g * s)
    {S : Set (GSpin Q)} (hS : S ∈ genericAt (entryAlg Q) 1) : μ (π ⁻¹' S)ᶜ = 0 := by
  obtain ⟨q, hq, hq1, hqS⟩ := hS
  let _ : TopologicalSpace V := moduleTopology F V
  have : IsModuleTopology F V := ⟨rfl⟩
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup F V
  have : ContinuousSMul F V := IsModuleTopology.toContinuousSMul F V
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let _ : MeasurableSpace (GSpin Q) := borel (GSpin Q)
  have : BorelSpace (GSpin Q) := ⟨rfl⟩
  have : SecondCountableTopology (GSpin Q) :=
    subgroup_secondCountableTopology F (CliffordAlgebra Q) (GSpin Q)
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  -- the parameter space: coordinates of `dim V` pairs of vectors
  let m := finrank F V
  let b := finBasis F V
  let y : (Fin m × Fin 2 × Fin m → F) → Fin m → V × V := fun c i =>
    (∑ k, c (i, 0, k) • b k, ∑ k, c (i, 1, k) • b k)
  have hy : Continuous y := by fun_prop
  have hyr : ∀ (c₀ : Fin m × Fin 2 × Fin m → F) i s,
      IsRegularVecAt (polyFun F _) c₀ fun c => ∑ k, c (i, s, k) • b k := fun c₀ i s φ => by
    simp only [map_sum, map_smul, smul_eq_mul]
    exact .sum _ fun k _ => (IsRegularAt.of_mem (coord_mem_polyFun _)).mul (.const _)
  refine measure_mono_null (t := {g | q (π g) = 0}) (fun g hg => ?_)
    (measure_eq_zero_of_forall_param μ (Measure.addHaar : Measure (Fin m × Fin 2 × Fin m → F))
      (φ := fun c => j (gspinWord Q m (y c))) (hj.measurable.comp (measurable_gspinWord m hy))
      ((isClosed_eq ((continuous_of_mem_entryAlg hq).comp hπ) continuous_const).measurableSet)
      fun g => ?_)
  · by_contra hne
    exact hg (hqS _ hne)
  · -- a parameter `c₀` with `P(φ(c₀)) = P(π(g))⁻¹`
    obtain ⟨y₀, hy₀, hy₀g⟩ := exists_specP_gspinWord_eq hQ (π g)⁻¹
    let c₀ : Fin m × Fin 2 × Fin m → F := fun p =>
      if p.2.1 = 0 then b.repr (y₀ p.1).1 p.2.2 else b.repr (y₀ p.1).2 p.2.2
    have hc₀ : y c₀ = y₀ := funext fun i => Prod.ext
      (by simp [y, c₀]) (by simp [y, c₀])
    have hreg : IsRegularFam (polyFun F _) c₀ fun c => π g * gspinWord Q m (y c) :=
      (IsRegularFam.const (π g)).mul (isRegularFam_gspinWord m (fun i => hyr c₀ i 0)
        (fun i => hyr c₀ i 1) (by rw [hc₀]; exact hy₀))
    have hne : q (π g * gspinWord Q m (y c₀)) ≠ 0 := by
      rw [entryAlg_congr hq (y := 1) (by
        rw [map_mul, hc₀, hy₀g, map_inv, mul_inv_cancel, map_one])]
      exact hq1
    have := measure_compl_eq_zero_of_mem_genericAt
      (Measure.addHaar : Measure (Fin m × Fin 2 × Fin m → F))
      ((hreg.comp_mem hq).eventually_ne_zero hne)
    refine measure_mono_null (fun c hc => ?_) this
    simp only [Set.mem_ofPred_eq, hπj] at hc
    exact fun h => h hc

end Null

end GSpinGGP
