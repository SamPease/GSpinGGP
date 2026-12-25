/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.Representations

/-!
# Restriction of the regular representation along a proper homomorphism

For a proper continuous homomorphism `ι : H → M` of locally compact Hausdorff groups (for example
the inclusion of a closed subgroup), where `M` has arbitrarily small compact open subgroups, the
restriction `λ_M ∘ ι` of the left regular representation of `M` is weakly contained in the left
regular representation of `H` (`weaklyContainedIn_comap_leftRegular`).  Only left Haar measures
are used: no unimodularity, no quotient measure on `ι(H)\M`.  By transitivity, `π ∘ ι` is weakly
contained in `λ_H` for every `π` weakly contained in `λ_M` (`WeaklyContainedIn.comap_leftRegular`).

* (private) for `G` acting on a set `X` and `q₀ ∈ X` with open stabilizer `S`,
  `∫_G F(g • q₀) dg = vol(S) · Σ_{q ∈ G • q₀} F(q)` for `F` finitely supported.
* (private) for `φ ∈ L²(M)` right-invariant under a compact open
  `K` and compactly supported, `⟨λ_M(ι g) φ, φ⟩` is exactly a finite sum of diagonal coefficients
  of `λ_H` (split `M/K` into `ι(H)`-orbits; the orbit of `yK` is `H/ι⁻¹(yKy⁻¹)`).
* `exists_mem_testFunctions_eLpNorm_sub_le`: test functions are dense in `L²(M)`; each is right
  invariant under a compact open subgroup (`exists_biInvariant`).
-/

open MeasureTheory Topology Filter MulAction
open scoped Pointwise ENNReal

namespace GSpinGGP

section OrbitFun

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

/-- The elements moving `q₀` to `g₀ • q₀` form the left coset `g₀ • Stab(q₀)`. -/
private theorem setOf_smul_eq_smul (q₀ : X) (g₀ : G) :
    {g : G | g • q₀ = g₀ • q₀} = g₀ • (stabilizer G q₀ : Set G) := by
  ext g
  rw [Set.mem_ofPred_eq, mem_leftCoset_iff, SetLike.mem_coe, mem_stabilizer_iff, mul_smul,
    inv_smul_eq_iff]

/-- No element moves `q₀` to a point outside its orbit. -/
private theorem setOf_smul_eq_of_notMem {q₀ q : X} (hq : q ∉ orbit G q₀) :
    {g : G | g • q₀ = q} = ∅ := by
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro rfl
  exact hq (mem_orbit q₀ g)

/-- `{g | g • q₀ = q}` is open when the stabilizer of `q₀` is open. -/
private theorem isOpen_setOf_smul_eq [TopologicalSpace G] [IsTopologicalGroup G] {q₀ : X} (hS : IsOpen
    (stabilizer G q₀ : Set G)) (q : X) :
    IsOpen {g : G | g • q₀ = q} := by
  by_cases hq : q ∈ orbit G q₀
  · obtain ⟨g₀, rfl⟩ := hq
    rw [setOf_smul_eq_smul]
    exact hS.smul g₀
  · rw [setOf_smul_eq_of_notMem hq]
    exact isOpen_empty

open scoped Classical in
/-- An orbit function `g ↦ F(g • q₀)` with `F` supported in `T` is a finite sum of indicators
of the sets `{g | g • q₀ = q}`. -/
private theorem orbitFun_eq_sum {E : Type*} [AddCommMonoid E] (q₀ : X) (F : X → E) {T : Finset X}
    (hT : Function.support F ⊆ T) :
    (fun g : G => F (g • q₀)) = fun g => ∑ q ∈ T, {g : G | g • q₀ = q}.indicator (fun _ => F q) g
        := by
  funext g
  simp only [Set.indicator, Set.mem_ofPred_eq]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact Function.notMem_support.1 fun h' => h (hT h')

variable [MeasurableSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]

/-- For a left-invariant measure, `{g | g • q₀ = q}` has the measure of the stabilizer when `q`
is in the orbit of `q₀`. -/
private theorem measure_setOf_smul_eq [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (q₀ : X)
    {q : X} (hq : q ∈ orbit G q₀) :
    μ {g : G | g • q₀ = q} = μ (stabilizer G q₀ : Set G) := by
  obtain ⟨g₀, rfl⟩ := hq
  have : MeasurableMul G := inferInstance
  rw [setOf_smul_eq_smul, measure_smul]


/-- An orbit function of a finitely supported `F` is in `Lᵖ` when the stabilizer is open of
finite measure. -/
private theorem memLp_orbitFun [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    {E : Type*} [NormedAddCommGroup E] (p : ℝ≥0∞) {q₀ : X}
    (hS : IsOpen (stabilizer G q₀ : Set G)) (hSf : μ (stabilizer G q₀ : Set G) ≠ ∞)
    (F : X → E) (hF : (Function.support F).Finite) :
    MemLp (fun g : G => F (g • q₀)) p μ := by
  classical
  rw [orbitFun_eq_sum q₀ F (T := hF.toFinset) (by simp)]
  refine memLp_finsetSum _ fun q _ => memLp_indicator_const p
    (isOpen_setOf_smul_eq hS q).measurableSet.nullMeasurableSet _ (Or.inr ?_)
  by_cases hq : q ∈ orbit G q₀
  · rw [measure_setOf_smul_eq μ q₀ hq]; exact hSf
  · rw [setOf_smul_eq_of_notMem hq]; simp

open scoped Classical in
/-- **Integral of an orbit function**: `∫_G F(g • q₀) dμ = μ(Stab q₀) · Σ_{q ∈ T ∩ G • q₀} F(q)`
for `F` supported in the finite set `T`, `μ` left-invariant, the stabilizer open of finite
measure. -/
private theorem integral_orbitFun [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q₀ : X} (hS : IsOpen (stabilizer G q₀ : Set G)) (hSf : μ (stabilizer G q₀ : Set G) ≠ ∞)
    (F : X → E) {T : Finset X} (hT : Function.support F ⊆ T) :
    ∫ g, F (g • q₀) ∂μ =
      (μ (stabilizer G q₀ : Set G)).toReal • ∑ q ∈ T with q ∈ orbit G q₀, F q := by
  rw [orbitFun_eq_sum q₀ F hT, integral_finsetSum, Finset.smul_sum, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_indicator_const _ (isOpen_setOf_smul_eq hS q).measurableSet]
    split_ifs with hq
    · rw [measureReal_def, measure_setOf_smul_eq μ q₀ hq]
    · rw [setOf_smul_eq_of_notMem hq]; simp
  · intro q _
    refine (integrable_indicator_iff (isOpen_setOf_smul_eq hS q).measurableSet).2 ?_
    refine integrableOn_const ?_
    by_cases hq : q ∈ orbit G q₀
    · rw [measure_setOf_smul_eq μ q₀ hq]; exact hSf
    · rw [setOf_smul_eq_of_notMem hq]; simp

end OrbitFun

section Coeff

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] {X : Type*} [MulAction G X]

open scoped InnerProductSpace

/-- The vector of `L²(G)` given by `g ↦ F(g • q₀)` for `F` finitely supported, when the stabilizer
of `q₀` is compact open. -/
private noncomputable def orbitVec {q₀ : X} (hS : IsOpen (stabilizer G q₀ : Set G))
    (hSc : IsCompact (stabilizer G q₀ : Set G)) (F : X → ℂ) (hF : (Function.support F).Finite) :
    (leftRegular G).H :=
  (memLp_orbitFun (Measure.haar : Measure G) 2 hS hSc.measure_lt_top.ne F hF).toLp _

open scoped Classical in
/-- Diagonal coefficients of the left regular representation at an orbit vector:
`⟨λ(g₁) F(· • q₀), F(· • q₀)⟩ = vol(Stab q₀) · Σ_{q ∈ T ∩ G • q₀} ⟨F(g₁⁻¹ • q), F(q)⟩`. -/
private theorem inner_leftRegular_orbitVec {q₀ : X} (hS : IsOpen (stabilizer G q₀ : Set G))
    (hSc : IsCompact (stabilizer G q₀ : Set G)) (F : X → ℂ) (hF : (Function.support F).Finite)
    {T : Finset X} (hT : Function.support F ⊆ T) (g₁ : G) :
    ⟪(leftRegular G).ρ g₁ (orbitVec hS hSc F hF), orbitVec hS hSc F hF⟫_ℂ =
      ((Measure.haar : Measure G) (stabilizer G q₀ : Set G)).toReal •
        ∑ q ∈ T with q ∈ orbit G q₀, ⟪F (g₁⁻¹ • q), F q⟫_ℂ := by
  let w : Lp ℂ 2 (Measure.haar : Measure G) := orbitVec hS hSc F hF
  have hw : (w : G → ℂ) =ᵐ[Measure.haar] fun x => F (x • q₀) :=
    (memLp_orbitFun (Measure.haar : Measure G) 2 hS hSc.measure_lt_top.ne F hF).coeFn_toLp
  have hmp : MeasurePreserving (fun x : G => g₁⁻¹ * x) Measure.haar Measure.haar :=
    measurePreserving_mul_left _ g₁⁻¹
  have hL : ((Measure.haar : Measure G).leftRegular ℂ ℂ 2 g₁ w : G → ℂ) =ᵐ[Measure.haar]
      fun x => F (g₁⁻¹ • (x • q₀)) := by
    have a1 := Measure.coeFn_leftRegular (Measure.haar : Measure G) (𝕜 := ℂ) (E := ℂ) 2 g₁ w
    have a2 := hmp.quasiMeasurePreserving.ae_eq_comp hw
    filter_upwards [a1, a2] with x h1 h2
    rw [h1, show (w : G → ℂ) (g₁⁻¹ * x) = _ from h2]
    simp [mul_smul]
  change ⟪(Measure.haar : Measure G).leftRegular ℂ ℂ 2 g₁ w, w⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  have : ∫ x, ⟪((Measure.haar : Measure G).leftRegular ℂ ℂ 2 g₁ w : G → ℂ) x, (w : G → ℂ) x⟫_ℂ
      ∂Measure.haar = ∫ x : G, (fun q => ⟪F (g₁⁻¹ • q), F q⟫_ℂ) (x • q₀) ∂Measure.haar := by
    refine integral_congr_ae ?_
    filter_upwards [hL, hw] with x h1 h2
    rw [h1, h2]
  rw [this]
  refine integral_orbitFun (Measure.haar : Measure G) hS hSc.measure_lt_top.ne
    (fun q => ⟪F (g₁⁻¹ • q), F q⟫_ℂ) (T := T) ?_
  intro q hq
  refine hT ?_
  intro hFq
  exact hq (by simp [hFq])

end Coeff

section Stabilizer

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

/-- The stabilizer of `m • q₀` is the conjugate `m Stab(q₀) m⁻¹`. -/
private theorem mem_stabilizer_smul_iff (q₀ : X) (m x : G) :
    x ∈ stabilizer G (m • q₀) ↔ m⁻¹ * x * m ∈ stabilizer G q₀ := by
  simp only [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Stabilizers along an orbit are compact open when one of them is. -/
private theorem isOpen_isCompact_stabilizer_smul {q₀ : X} (hS : IsOpen (stabilizer G q₀ : Set G))
    (hSc : IsCompact (stabilizer G q₀ : Set G)) (m : G) :
    IsOpen (stabilizer G (m • q₀) : Set G) ∧ IsCompact (stabilizer G (m • q₀) : Set G) := by
  have hset : (stabilizer G (m • q₀) : Set G) = (fun x => m⁻¹ * x * m) ⁻¹' stabilizer G q₀ := by
    ext x; exact mem_stabilizer_smul_iff q₀ m x
  refine ⟨hset ▸ hS.preimage (by fun_prop), ?_⟩
  have himg : (stabilizer G (m • q₀) : Set G) = (fun x => m * x * m⁻¹) '' stabilizer G q₀ := by
    rw [hset]
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun h => ⟨_, h, by group⟩, by rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy⟩
  rw [himg]
  exact hSc.image (by fun_prop)

end Stabilizer

section Restriction

universe u

open scoped InnerProductSpace

variable {H M : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H]
  [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- **Exact formula**: for `K ≤ M` compact open and `φ ∈ L²(M)` right `K`-invariant and compactly
supported (`φ(x) = a(xK)` with `a` finitely supported), the coefficient `⟨λ_M(ι g) φ, φ⟩` is a
finite sum of diagonal coefficients of `λ_H`, for a proper continuous homomorphism `ι : H → M`. -/
private theorem exists_inner_leftRegular_comap_eq_sum (ι : H →* M) (hι : IsProperMap ι) (K : Subgroup M)
    (hKo : IsOpen (K : Set M)) (hKc : IsCompact (K : Set M)) (a : M ⧸ K → ℂ)
    (ha : (Function.support a).Finite) :
    ∃ (n : ℕ) (w : Fin n → (leftRegular H).H), ∀ g : H,
      ⟪(leftRegular M).ρ (ι g)
          (orbitVec (q₀ := ((1 : M) : M ⧸ K)) (by rwa [stabilizer_quotient])
            (by rwa [stabilizer_quotient]) a ha),
        orbitVec (q₀ := ((1 : M) : M ⧸ K)) (by rwa [stabilizer_quotient])
            (by rwa [stabilizer_quotient]) a ha⟫_ℂ =
        ∑ i, ⟪(leftRegular H).ρ g (w i), w i⟫_ℂ := by
  classical
  set q₀ : M ⧸ K := ((1 : M) : M ⧸ K)
  let act : MulAction H (M ⧸ K) := MulAction.compHom (M ⧸ K) ι
  have hsmul : ∀ (h : H) (q : (M ⧸ K)), h • q = ι h • q := fun _ _ => rfl
  -- stabilizers in `H` are compact open
  have hstab : ∀ r : M ⧸ K, IsOpen (stabilizer H r : Set H) ∧ IsCompact (stabilizer H r : Set H)
      := by
    intro r
    obtain ⟨m, rfl⟩ := MulAction.exists_smul_eq M q₀ r
    have hM := isOpen_isCompact_stabilizer_smul (q₀ := q₀) (by rwa [stabilizer_quotient])
      (by rwa [stabilizer_quotient]) m
    have hset : (stabilizer H (m • q₀) : Set H) = ι ⁻¹' (stabilizer M (m • q₀) : Set M) := rfl
    rw [hset]
    exact ⟨hM.1.preimage hι.continuous, hι.isCompact_preimage hM.2⟩
  set T := ha.toFinset
  have hT : Function.support a ⊆ T := by intro q hq; simpa [T] using hq
  -- orbit representatives
  let rep : (M ⧸ K) → (M ⧸ K) := fun q => Quotient.out (Quotient.mk (orbitRel H (M ⧸ K)) q)
  have hrep : ∀ q q' : M ⧸ K, rep q = rep q' ↔ q ∈ orbit H q' := by
    intro q q'
    rw [← orbitRel_apply]
    exact ⟨fun h => Quotient.exact (Quotient.out_injective h),
      fun h => congrArg Quotient.out (Quotient.sound h)⟩
  have hrep_mem : ∀ q : M ⧸ K, rep q ∈ orbit H q := by
    intro q
    rw [← orbitRel_apply]
    exact Quotient.exact (Quotient.out_eq _)
  set R := T.image rep
  -- the coefficient of each orbit
  let c : (M ⧸ K) → ℝ := fun r =>
    (((Measure.haar : Measure M) (K : Set M)).toReal /
      ((Measure.haar : Measure H) (stabilizer H r : Set H)).toReal)
  let W : (M ⧸ K) → (leftRegular H).H := fun r =>
    ((Real.sqrt (c r) : ℝ) : ℂ) • orbitVec (hstab r).1 (hstab r).2 a ha
  refine ⟨R.card, fun i => W (R.equivFin.symm i), fun g => ?_⟩
  -- the orbit sums
  let f : M ⧸ K → ℂ := fun q => ⟪a ((ι g)⁻¹ • q), a q⟫_ℂ
  have hHr : ∀ r : M ⧸ K, ⟪(leftRegular H).ρ g (W r), W r⟫_ℂ =
      (c r * ((Measure.haar : Measure H) (stabilizer H r : Set H)).toReal : ℝ) •
        ∑ q ∈ T with q ∈ orbit H r, f q := by
    intro r
    simp only [W, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [inner_leftRegular_orbitVec (hstab r).1 (hstab r).2 a ha hT g, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.real_smul,
      Complex.real_smul, Complex.ofReal_mul, mul_assoc]
    simp only [f, hsmul, map_inv]
  have hc : ∀ r : M ⧸ K,
      c r * ((Measure.haar : Measure H) (stabilizer H r : Set H)).toReal =
        ((Measure.haar : Measure M) (K : Set M)).toReal := by
    intro r
    have hpos : 0 < ((Measure.haar : Measure H) (stabilizer H r : Set H)).toReal :=
      ENNReal.toReal_pos ((hstab r).1.measure_ne_zero _ ⟨1, (stabilizer H r).one_mem⟩)
        (hstab r).2.measure_lt_top.ne
    simp only [c]
    field_simp
  have hRHS : ∑ i : Fin R.card, ⟪(leftRegular H).ρ g (W (R.equivFin.symm i)),
      W (R.equivFin.symm i)⟫_ℂ = ∑ r ∈ R, ⟪(leftRegular H).ρ g (W r), W r⟫_ℂ := by
    rw [Equiv.sum_comp R.equivFin.symm (fun x : R => ⟪(leftRegular H).ρ g (W x), W x⟫_ℂ),
      Finset.sum_coe_sort R (fun r => ⟪(leftRegular H).ρ g (W r), W r⟫_ℂ)]
  rw [hRHS, Finset.sum_congr rfl fun r _ => hHr r]
  simp only [hc]
  rw [← Finset.smul_sum, inner_leftRegular_orbitVec _ _ a ha hT (ι g)]
  congr 1
  · rw [stabilizer_quotient]
  rw [Finset.filter_true_of_mem fun q _ => by
    rw [orbit_eq_univ M q₀]; exact Set.mem_univ q]
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := R) (g := rep)
    (fun q hq => Finset.mem_image_of_mem rep hq)]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hr
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext q
  simp only [Finset.mem_filter]
  rw [hrep, ← orbit_eq_iff.2 (hrep_mem q')]

end Restriction

section Density

variable {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]

/-- A compact open set between a compact set and an open neighbourhood of it, invariant under
right translation by a compact open subgroup, when `M` has arbitrarily small compact open
subgroups. -/
private theorem exists_isCompact_isOpen_rightInvariant_between
    (hvd : ∀ U ∈ 𝓝 (1 : M), ∃ K : Subgroup M,
      IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ (K : Set M) ⊆ U)
    {C U : Set M} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ V : Set M, ∃ K : Subgroup M, IsCompact V ∧ IsOpen V ∧ C ⊆ V ∧ V ⊆ U ∧
      IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ ∀ x, ∀ k ∈ K, (x * k ∈ V ↔ x ∈ V) := by
  have hloc : ∀ x ∈ C, ∃ L : Subgroup M, IsOpen (L : Set M) ∧ IsCompact (L : Set M) ∧
      x • (L : Set M) ⊆ U := by
    intro x hx
    have : (fun y => x * y) ⁻¹' U ∈ 𝓝 (1 : M) :=
      (hU.preimage (by fun_prop : Continuous fun y : M => x * y)).mem_nhds (by simpa using hCU hx)
    obtain ⟨L, hLo, hLc, hLU⟩ := hvd _ this
    refine ⟨L, hLo, hLc, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hLU hy
  choose! L hLo hLc hLU using hloc
  obtain ⟨t, htC, hcover⟩ := hC.elim_nhds_subcover (fun x => x • (L x : Set M))
    (fun x hx => ((hLo x hx).smul x).mem_nhds ⟨1, (L x).one_mem, mul_one x⟩)
  obtain ⟨K₀, hK₀o, hK₀c, -⟩ := hvd Set.univ Filter.univ_mem
  let K : Subgroup M := K₀ ⊓ ⨅ x : t, L x
  have hKL : ∀ x ∈ t, K ≤ L x := fun x hx =>
    inf_le_right.trans (iInf_le (fun x : t => L x) ⟨x, hx⟩)
  have hKo : IsOpen (K : Set M) := by
    have : (K : Set M) = (K₀ : Set M) ∩ ⋂ x : t, (L x : Set M) := by
      simp [K, Subgroup.coe_inf, Subgroup.coe_iInf]
    rw [this]
    exact hK₀o.inter (isOpen_iInter_of_finite fun x : t => hLo x (htC x x.property))
  refine ⟨⋃ x ∈ t, x • (L x : Set M), K,
    t.isCompact_biUnion fun x hx => (hLc x (htC x hx)).smul x,
    isOpen_biUnion fun x hx => (hLo x (htC x hx)).smul x, hcover,
    Set.iUnion₂_subset fun x hx => hLU x (htC x hx), hKo,
    hK₀c.of_isClosed_subset (Subgroup.isClosed_of_isOpen K hKo) inf_le_left, ?_⟩
  intro y k hk
  simp only [Set.mem_iUnion, mem_leftCoset_iff, exists_prop]
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    have := (L x).mul_mem h ((L x).inv_mem (hKL x hx hk))
    simpa [mul_assoc] using this
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    simpa [mul_assoc] using (L x).mul_mem h (hKL x hx hk)

/-- A test function (locally constant, compactly supported) is a finitely supported function on
`M/K` for some compact open subgroup `K`. -/
private theorem exists_eq_orbitFun_of_mem_testFunctions [T2Space M]
    (hvd : ∀ U ∈ 𝓝 (1 : M), ∃ K : Subgroup M,
      IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ (K : Set M) ⊆ U)
    {f : M → ℂ} (hf : f ∈ testFunctions M) :
    ∃ K : Subgroup M, ∃ (_ : IsOpen (K : Set M)) (_ : IsCompact (K : Set M)) (a : M ⧸ K → ℂ),
      (Function.support a).Finite ∧ f = fun x => a (x • ((1 : M) : M ⧸ K)) := by
  obtain ⟨K, hKo, hKc, hinv⟩ := exists_biInvariant hvd hf
  have hcs := hf.2
  have : DiscreteTopology (M ⧸ K) := QuotientGroup.discreteTopology hKo
  refine ⟨K, hKo, hKc, fun q => f q.out, ?_, ?_⟩
  · refine ((hcs.image (continuous_quotient_mk' (s := QuotientGroup.leftRel
      K))).finite_of_discrete).subset ?_
    intro q hq
    refine ⟨q.out, subset_tsupport _ hq, ?_⟩
    exact Quotient.out_eq q
  · funext x
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K x
    have hx : x • ((1 : M) : M ⧸ K) = (x : M ⧸ K) := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    change f x = f (x • ((1 : M) : M ⧸ K)).out
    rw [hx, hk, (hinv k k.property x).2]

/-- **Density of test functions in `L²`**, for a regular measure on a locally compact group with
arbitrarily small compact open subgroups. -/
theorem exists_mem_testFunctions_eLpNorm_sub_le [LocallyCompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    (hvd : ∀ U ∈ 𝓝 (1 : M), ∃ K : Subgroup M,
      IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ (K : Set M) ⊆ U)
    (μ : Measure M) [μ.Regular] {f : M → ℂ} (hf : MemLp f 2 μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : M → ℂ, eLpNorm (f - g) 2 μ ≤ ε ∧ g ∈ testFunctions M := by
  refine hf.induction_dense (by norm_num) (· ∈ testFunctions M) ?_
    (fun f g hf hg => add_mem hf hg) hε
  intro c s hs hμs ε hε
  by_cases hc : c = 0
  · refine ⟨0, ?_, zero_mem _⟩
    simp [hc]
  obtain ⟨η, hη, hηs⟩ := exists_eLpNorm_indicator_le (μ := μ) (p := 2) (by norm_num) c hε
  have hη2 : ((η : ℝ≥0∞) / 2) ≠ 0 := by simpa using hη.ne'
  obtain ⟨U, hsU, hUo, hU⟩ := s.exists_isOpen_lt_add (μ := μ) hμs.ne hη2
  obtain ⟨C, hCs, hCc, hC⟩ := hs.exists_isCompact_lt_add (μ := μ) hμs.ne hη2
  obtain ⟨V, -, hVc, hVo, hCV, hVU, -⟩ :=
    exists_isCompact_isOpen_rightInvariant_between hvd hCc hUo (hCs.trans hsU)
  refine ⟨V.indicator fun _ => c, ?_, ?_,
    HasCompactSupport.intro hVc fun x hx => Set.indicator_of_notMem hx _⟩
  · have hmeas : μ (U \ C) ≤ η := by
      rw [measure_sdiff (hCs.trans hsU) hCc.measurableSet.nullMeasurableSet
        (hCc.measure_lt_top.ne), tsub_le_iff_right]
      calc μ U ≤ μ s + η / 2 := hU.le
        _ ≤ μ C + η / 2 + η / 2 := by gcongr
        _ = η + μ C := by rw [add_assoc, ENNReal.add_halves, add_comm]
    refine le_trans (eLpNorm_mono ?_ fun x => ?_)
      (hηs _ hmeas (hUo.measurableSet.diff hCc.measurableSet).nullMeasurableSet)
    · exact ((stronglyMeasurable_const.indicator hVo.measurableSet).sub
        (stronglyMeasurable_const.indicator hs)).aestronglyMeasurable
    · by_cases hxC : x ∈ C
      · simp [Set.indicator_of_mem (hCV hxC), Set.indicator_of_mem (hCs hxC)]
      by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem (⟨hxU, hxC⟩ : x ∈ U \ C)]
        by_cases hxV : x ∈ V <;> by_cases hxs : x ∈ s <;> simp [hxV, hxs]
      · have hxV : x ∉ V := fun h => hxU (hVU h)
        have hxs : x ∉ s := fun h => hxU (hsU h)
        simp [hxV, hxs]
  · refine IsLocallyConstant.iff_exists_open _ |>.2 fun x => ?_
    by_cases hx : x ∈ V
    · exact ⟨V, hVo, hx, fun y hy => by rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]⟩
    · exact ⟨Vᶜ, hVc.isClosed.isOpen_compl, hx, fun y hy => by
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]⟩

end Density

section Main

universe v

open scoped InnerProductSpace

/-- Coefficients of a unitary operator depend continuously on the vector, uniformly in the
operator. -/
theorem norm_inner_map_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E →L[ℂ] E) (hU : ∀ x, ‖U x‖ = ‖x‖) (v φ : E) :
    ‖⟪U v, v⟫_ℂ - ⟪U φ, φ⟫_ℂ‖ ≤ ‖v - φ‖ * (2 * ‖v‖ + ‖v - φ‖) := by
  have h : ⟪U v, v⟫_ℂ - ⟪U φ, φ⟫_ℂ = ⟪U (v - φ), v⟫_ℂ + ⟪U φ, v - φ⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  have hφ : ‖φ‖ ≤ ‖v‖ + ‖v - φ‖ := by
    calc ‖φ‖ = ‖v - (v - φ)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖v‖ + ‖v - φ‖ := norm_sub_le _ _
  rw [h]
  calc ‖⟪U (v - φ), v⟫_ℂ + ⟪U φ, v - φ⟫_ℂ‖
      ≤ ‖U (v - φ)‖ * ‖v‖ + ‖U φ‖ * ‖v - φ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ = ‖v - φ‖ * ‖v‖ + ‖φ‖ * ‖v - φ‖ := by rw [hU, hU]
    _ ≤ ‖v - φ‖ * ‖v‖ + (‖v‖ + ‖v - φ‖) * ‖v - φ‖ := by gcongr
    _ = ‖v - φ‖ * (2 * ‖v‖ + ‖v - φ‖) := by ring

variable {H M : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- **Restriction of the regular representation to a closed subgroup**: for a proper continuous
homomorphism `ι : H → M` of locally compact groups (e.g. the inclusion of a closed subgroup), where
`M` has arbitrarily small compact open subgroups, `λ_M ∘ ι` is weakly contained in `λ_H`.

Proof: for `φ` right-invariant under a compact open `K ≤ M` and compactly supported, splitting
`M/K` into `ι(H)`-orbits gives `⟨λ_M(ι g)φ, φ⟩ = Σ_y c_y ⟨λ_H(g) φ_y, φ_y⟩` exactly, with
`φ_y(h) = φ(ι(h) y)` and `c_y = vol(K)/vol(ι⁻¹(yKy⁻¹))`
(an exact orbit computation); test functions are such `φ` (`exists_biInvariant`) and are dense
in `L²(M)` (`exists_mem_testFunctions_eLpNorm_sub_le`), and coefficients depend continuously on
the vector, uniformly in `g`.

The hypothesis that `M` has arbitrarily small compact open subgroups restricts the lemma to
totally disconnected `M` (e.g. groups of points over a non-archimedean local field). -/
theorem weaklyContainedIn_comap_leftRegular
    (hvd : ∀ U ∈ 𝓝 (1 : M), ∃ K : Subgroup M,
      IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ (K : Set M) ⊆ U)
    (ι : H →* M) (hι : IsProperMap ι) :
    WeaklyContainedIn ((leftRegular M).comap ι hι.continuous) (leftRegular H) := by
  intro v _ _ ε hε
  let V : Lp ℂ 2 (Measure.haar : Measure M) := v
  set δ : ℝ := min 1 (ε / (2 * (2 * ‖V‖ + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨f, hf, hfr⟩ := exists_mem_testFunctions_eLpNorm_sub_le hvd (Measure.haar : Measure M)
    (Lp.memLp V) (ε := ENNReal.ofReal δ) (by simpa using hδ0)
  obtain ⟨K, hKo, hKc, a, ha, rfl⟩ := exists_eq_orbitFun_of_mem_testFunctions hvd hfr
  obtain ⟨n, w, hw⟩ := exists_inner_leftRegular_comap_eq_sum ι hι K hKo hKc a ha
  refine ⟨n, w, fun g _ => ?_⟩
  rw [← hw g]
  set φ : Lp ℂ 2 (Measure.haar : Measure M) := orbitVec (q₀ := ((1 : M) : M ⧸ K))
    (by rwa [stabilizer_quotient]) (by rwa [stabilizer_quotient]) a ha
  have hdist : ‖V - φ‖ ≤ δ := by
    have hm := memLp_orbitFun (Measure.haar : Measure M) 2 (q₀ := ((1 : M) : M ⧸ K))
      (by rwa [stabilizer_quotient]) (by rw [stabilizer_quotient]; exact hKc.measure_lt_top.ne)
      a ha
    have : V - φ = ((Lp.memLp V).sub hm).toLp _ := by
      rw [MemLp.toLp_sub (Lp.memLp V) hm, Lp.toLp_coeFn]
      rfl
    rw [this, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hδ0.le hf
  have key := norm_inner_map_sub_le ((leftRegular M).ρ (ι g))
    ((leftRegular M).isUnitary.norm_map (ι g)) V φ
  calc _ ≤ ‖V - φ‖ * (2 * ‖V‖ + ‖V - φ‖) := key
    _ ≤ δ * (2 * ‖V‖ + 1) := by
        gcongr
        exact hdist.trans (min_le_left _ _)
    _ ≤ ε / (2 * (2 * ‖V‖ + 1)) * (2 * ‖V‖ + 1) := by gcongr; exact min_le_right _ _
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- **Restriction along a proper homomorphism preserves weak containment in the regular
representation**: if `M` has arbitrarily small compact open subgroups, `π ≺ λ_M` and `ι : H → M`
is proper, then `π ∘ ι ≺ λ_H` (`weaklyContainedIn_comap_leftRegular` and transitivity). -/
theorem WeaklyContainedIn.comap_leftRegular
    (hvd : ∀ U ∈ 𝓝 (1 : M), ∃ K : Subgroup M,
      IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ (K : Set M) ⊆ U)
    {π : UnitaryRep M} (hπ : WeaklyContainedIn π (leftRegular M)) (ι : H →* M)
    (hι : IsProperMap ι) :
    WeaklyContainedIn (π.comap ι hι.continuous) (leftRegular H) :=
  (hπ.comap ι hι.continuous).trans (weaklyContainedIn_comap_leftRegular hvd ι hι)

end Main

end GSpinGGP

