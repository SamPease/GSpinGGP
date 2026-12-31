/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.RegularRestriction
import GSpinGGP.Foundations.ModularCharacterNormal
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Weak containment in the regular representation: from a closed subgroup to the group

`IsCoeffLimit σ θ` says that the function `θ` on `G` is a limit, uniformly on compact sets, of
finite sums of diagonal coefficients of `σ`; `π` is weakly contained in `σ` if and only if all its
diagonal coefficients are of this kind.  Let `H` be a closed subgroup of a locally compact Hausdorff
group `L`.

## Main result

`IsCoeffLimit.integral_subgroup`: if `θ` is continuous and is such a limit for `λ_H`, then for every
`φ ∈ C_c(L)`
`g ↦ ∫_H (Δ_H(h)/Δ_L(h))^{1/2} (∫_L conj φ(g⁻¹ x h) φ(x) dx) θ(h) dh`
is such a limit for `λ_L`.  For `θ(h) = ⟨σ(h) v, v⟩` these functions are diagonal coefficients of
the representation of `L` induced from `σ`.

## Method

If `θ` is the coefficient `regCoeff u` of `u ∈ C_c(H)`, the integral is the coefficient of the
function `subgroupConv` of `φ` and `u` in `C_c(L)` (`regCoeff_subgroupConv`).  In general `θ` is a
limit of finite sums of such coefficients, uniformly on the compact set of the `h` that contribute
for `g` in a given compact set.
-/

open MeasureTheory Filter Topology
open scoped Pointwise InnerProductSpace

namespace GSpinGGP

universe u

section CoeffLimit

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- `θ : G → ℂ` is a limit, uniformly on compact sets, of finite sums of diagonal coefficients of
`σ`.  So `π` is weakly contained in `σ` if and only if every diagonal coefficient of `π` is such a
limit (`weaklyContainedIn_iff_isCoeffLimit`). -/
def IsCoeffLimit (σ : UnitaryRep G) (θ : G → ℂ) : Prop :=
  ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (w : Fin n → σ.H), ∀ g ∈ K, ‖θ g - ∑ i, ⟪σ.ρ g (w i), w i⟫_ℂ‖ < ε

theorem weaklyContainedIn_iff_isCoeffLimit {π σ : UnitaryRep G} :
    WeaklyContainedIn π σ ↔ ∀ v : π.H, IsCoeffLimit σ fun g => ⟪π.ρ g v, v⟫_ℂ := Iff.rfl

namespace IsCoeffLimit

variable {σ : UnitaryRep G} {θ θ' : G → ℂ}

theorem add (h : IsCoeffLimit σ θ) (h' : IsCoeffLimit σ θ') : IsCoeffLimit σ (θ + θ') := by
  intro K hK ε hε
  obtain ⟨n, w, hw⟩ := h K hK _ (half_pos hε)
  obtain ⟨m, z, hz⟩ := h' K hK _ (half_pos hε)
  refine ⟨n + m, Fin.append w z, fun g hg => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.add_apply]
  calc _ = ‖(θ g - ∑ i, ⟪σ.ρ g (w i), w i⟫_ℂ) + (θ' g - ∑ i, ⟪σ.ρ g (z i), z i⟫_ℂ)‖ := by
        congr 1; ring
    _ < ε / 2 + ε / 2 := (norm_add_le _ _).trans_lt (add_lt_add (hw g hg) (hz g hg))
    _ = ε := add_halves ε

theorem smul (h : IsCoeffLimit σ θ) {t : ℝ} (ht : 0 ≤ t) : IsCoeffLimit σ (t • θ) := by
  intro K hK ε hε
  obtain ⟨n, w, hw⟩ := h K hK (ε / (t + 1)) (by positivity)
  refine ⟨n, fun i => (√t : ℂ) • w i, fun g hg => ?_⟩
  simp only [inner_sqrt_smul σ ht, Pi.smul_apply, ← Finset.smul_sum, ← smul_sub, norm_smul,
    Real.norm_of_nonneg ht]
  calc t * _ ≤ t * (ε / (t + 1)) := by gcongr; exact (hw g hg).le
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- Limits, uniform on compact sets, of such limits. -/
theorem of_forall_exists
    (h : ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ θ', IsCoeffLimit σ θ' ∧
      ∀ g ∈ K, ‖θ g - θ' g‖ ≤ ε) : IsCoeffLimit σ θ := by
  intro K hK ε hε
  obtain ⟨θ', hθ', hle⟩ := h K hK _ (half_pos hε)
  obtain ⟨n, w, hw⟩ := hθ' K hK _ (half_pos hε)
  refine ⟨n, w, fun g hg => (norm_sub_le_norm_sub_add_norm_sub _ (θ' g) _).trans_lt ?_⟩
  linarith [hle g hg, hw g hg]

theorem sum {ι : Type*} (s : Finset ι) {θ : ι → G → ℂ} (h : ∀ i ∈ s, IsCoeffLimit σ (θ i)) :
    IsCoeffLimit σ (∑ i ∈ s, θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun K _ ε hε => ⟨0, Fin.elim0, fun g _ => by simpa using hε⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- The coefficient of a vector in the closure of a set of vectors whose coefficients are
limits. -/
theorem of_mem_closure {π : UnitaryRep G} {S : Set π.H}
    (hS : ∀ v ∈ S, IsCoeffLimit σ fun g => ⟪π.ρ g v, v⟫_ℂ) {v : π.H} (hv : v ∈ closure S) :
    IsCoeffLimit σ fun g => ⟪π.ρ g v, v⟫_ℂ := by
  refine of_forall_exists fun K _ ε hε => ?_
  set δ : ℝ := min 1 (ε / (2 * ‖v‖ + 1))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.1 hv δ hδ
  rw [dist_eq_norm] at hvw
  refine ⟨_, hS w hw, fun g _ => ?_⟩
  calc _ ≤ ‖v - w‖ * (2 * ‖v‖ + ‖v - w‖) :=
        norm_inner_map_sub_le (π.ρ g) (π.isUnitary.norm_map g) v w
    _ ≤ δ * (2 * ‖v‖ + 1) := by gcongr; exact hvw.le.trans (min_le_left _ _)
    _ ≤ ε / (2 * ‖v‖ + 1) * (2 * ‖v‖ + 1) := by gcongr; exact min_le_right _ _
    _ = ε := by field_simp

end IsCoeffLimit

/-- Diagonal coefficients of the regular representation are such limits. -/
theorem isCoeffLimit_regCoeff [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {f : G → ℂ} (hf : MemLp f 2 (Measure.haar : Measure G)) :
    IsCoeffLimit (leftRegular G) (regCoeff f) := fun _ _ ε hε =>
  ⟨1, fun _ => hf.toLp f, fun g _ => by
    rw [Fin.sum_univ_one, show ⟪(leftRegular G).ρ g (hf.toLp f), hf.toLp f⟫_ℂ = regCoeff f g from
      inner_leftRegular_toLp hf g, sub_self, norm_zero]
    exact hε⟩

end CoeffLimit

section Subgroup

variable {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L] [MeasurableSpace L] [BorelSpace L]
  (H : Subgroup L) [LocallyCompactSpace H]

/-- The weight `(Δ_H / Δ_L)^{1/2}` on a subgroup `H` of `L`. -/
noncomputable def subgroupWeight (h : H) : ℝ :=
  √((Measure.modularCharacter h : ℝ) / (Measure.modularCharacter (h : L) : ℝ))

omit [T2Space L] [MeasurableSpace L] [BorelSpace L] in
theorem continuous_subgroupWeight : Continuous (subgroupWeight H) := by
  refine Real.continuous_sqrt.comp (Continuous.div₀ ?_ ?_ fun h => ?_)
  · exact NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter
  · exact NNReal.continuous_coe.comp
      (TauCeti.continuous_modularCharacter.comp continuous_subtypeVal)
  · exact_mod_cast (Measure.modularCharacterFun_pos (h : L)).ne'

omit [T2Space L] [MeasurableSpace L] [BorelSpace L] in
theorem subgroupWeight_mul (h k : H) :
    subgroupWeight H (h * k) = subgroupWeight H h * subgroupWeight H k := by
  rw [subgroupWeight, subgroupWeight, subgroupWeight, ← Real.sqrt_mul (by positivity)]
  congr 1
  push_cast [map_mul]
  exact mul_div_mul_comm _ _ _ _

omit [T2Space L] [MeasurableSpace L] [BorelSpace L] in
theorem subgroupWeight_sq_mul (h : H) :
    subgroupWeight H h * subgroupWeight H h * (Measure.modularCharacter (h : L) : ℝ) =
      Measure.modularCharacter h := by
  rw [subgroupWeight, Real.mul_self_sqrt (by positivity)]
  have : (Measure.modularCharacter (h : L) : ℝ) ≠ 0 := by
    exact_mod_cast (Measure.modularCharacterFun_pos (h : L)).ne'
  field_simp

/-- The kernel `Θ_g(h) = ∫_L conj φ(g⁻¹ x h) φ(x) dx`. -/
noncomputable def twoSidedCoeff (φ : L → ℂ) (g : L) (h : L) : ℂ :=
  ∫ x, star (φ (g⁻¹ * x * h)) * φ x ∂(Measure.haar : Measure L)

variable {H}

omit [T2Space L] in
theorem continuous_twoSidedCoeff {φ : L → ℂ} (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    {X : Type*} [TopologicalSpace X] {a b : X → L} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun p => twoSidedCoeff φ (a p) (b p) := by
  refine continuousOn_univ.1 (continuousOn_integral_of_compact_support
    (f := fun (p : X) x => star (φ ((a p)⁻¹ * x * b p)) * φ x) hφs
    (Continuous.continuousOn (by fun_prop)) fun p x _ hx => ?_)
  simp [image_eq_zero_of_notMem_tsupport hx]

/-- The function `x ↦ ∫_H φ(x h) c(h) dh`, `φ ∈ C_c(L)`, `c ∈ C_c(H)`. -/
noncomputable def subgroupConv (φ : L → ℂ) (c : H → ℂ) (x : L) : ℂ :=
  ∫ h : H, φ (x * h) * c h ∂Measure.haar

omit [LocallyCompactSpace L] [T2Space L] in
theorem continuous_subgroupConv {φ : L → ℂ} (hφ : Continuous φ) {c : H → ℂ} (hc : Continuous c)
    (hcs : HasCompactSupport c) : Continuous (subgroupConv φ c) := by
  refine continuousOn_univ.1 (continuousOn_integral_of_compact_support
    (f := fun (x : L) (h : H) => φ (x * h) * c h) hcs
    (Continuous.continuousOn (by fun_prop)) fun p x _ hx => ?_)
  simp [image_eq_zero_of_notMem_tsupport hx]

omit [LocallyCompactSpace L] [T2Space L] in
theorem hasCompactSupport_subgroupConv {φ : L → ℂ} (hφs : HasCompactSupport φ) {c : H → ℂ}
    (hcs : HasCompactSupport c) : HasCompactSupport (subgroupConv φ c) := by
  refine HasCompactSupport.intro (hφs.isCompact.mul (hcs.isCompact.image continuous_subtypeVal).inv)
    fun x hx => ?_
  refine integral_eq_zero_of_ae (.of_forall fun h => ?_)
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  exact hx ⟨_, subset_tsupport _ h1, _, Set.inv_mem_inv.2 ⟨h, subset_tsupport _ h2, rfl⟩, by simp⟩

omit [T2Space L] in
/-- Step 1 of `regCoeff_subgroupConv`: unfold one factor and translate the variable
by `k⁻¹`. -/
private theorem integral_star_mul_subgroupConv {φ : L → ℂ} (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) {c : H → ℂ} (hc : Continuous c) (hcs : HasCompactSupport c)
    {V : L → ℂ} (hV : Continuous V) :
    ∫ x, star (V x) * subgroupConv φ c x ∂Measure.haar =
      ∫ k : H, (Measure.modularCharacter (k : L) : ℝ) •
        ∫ x, star (V (x * (k : L)⁻¹)) * (φ x * c k) ∂Measure.haar ∂Measure.haar := by
  have hS : IsCompact ((Subtype.val : H → L) '' tsupport c) :=
    hcs.isCompact.image continuous_subtypeVal
  simp only [subgroupConv, ← integral_const_mul]
  rw [integral_integral_swap_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.intro ((hφs.isCompact.mul hS.inv).prod hcs.isCompact) ?_)]
  · refine integral_congr_ae (.of_forall fun k => ?_)
    have h1 := TauCeti.integral_mul_right_eq_modularCharacter_smul
      (μ := (Measure.haar : Measure L)) (f := fun x => star (V (x * (k : L)⁻¹)) * (φ x * c k))
      (by fun_prop) (hφs.mul_right.mul_left) (k : L)
    simpa only [mul_inv_cancel_right] using h1
  · rintro ⟨x, k⟩ hxk
    contrapose! hxk
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hxk)
    have hk := subset_tsupport _ h2
    exact ⟨⟨_, subset_tsupport _ h1, _, Set.inv_mem_inv.2 ⟨k, hk, rfl⟩, by simp⟩, hk⟩

omit [T2Space L] in
/-- Step 2: unfold the other factor. -/
private theorem integral_star_subgroupConv_mul {φ : L → ℂ} (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) {b u : H → ℂ} (hb : Continuous b)
    (hbm : ∀ h k, b (h * k) = b h * b k) (hbs : ∀ h, star (b h) = b h) (hu : Continuous u)
    (hus : HasCompactSupport u) (g : L) (k : H) :
    ∫ x, star (subgroupConv φ (fun h : H => b h * u h⁻¹) (g⁻¹ * (x * (k : L)⁻¹))) *
        (φ x * (b k * u k⁻¹)) ∂Measure.haar =
      ∫ h : H, b k * b k * (b h * twoSidedCoeff φ g h * (star (u (h⁻¹ * k⁻¹)) * u k⁻¹))
        ∂Measure.haar := by
  have hVk : ∀ y : L, star (subgroupConv φ (fun h : H => b h * u h⁻¹) (y * (k : L)⁻¹)) =
      ∫ h : H, star (φ (y * h)) * (b k * b h * star (u (h⁻¹ * k⁻¹))) ∂Measure.haar := fun y => by
    rw [subgroupConv, ← integral_mul_left_eq_self _ k, Complex.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun h => ?_)
    have e1 : (starRingEnd ℂ) (b k) = b k := hbs k
    have e2 : (starRingEnd ℂ) (b h) = b h := hbs h
    simp only [hbm, mul_inv_rev, Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left, map_mul, e1, e2]
  simp only [← mul_assoc g⁻¹, hVk, ← integral_mul_const]
  rw [integral_integral_swap_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.intro (hφs.isCompact.prod
      ((hus.isCompact.mul (isCompact_singleton (x := k))).inv)) ?_)]
  · refine integral_congr_ae (.of_forall fun h => ?_)
    simp only [twoSidedCoeff, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only; ring
  · rintro ⟨x, h⟩ hxh
    contrapose! hxh
    have h1 := left_ne_zero_of_mul (right_ne_zero_of_mul hxh)
    have h2 : u (h⁻¹ * k⁻¹) ≠ 0 := fun h0 => hxh (by simp [h0])
    refine ⟨subset_tsupport _ h1, _, subset_tsupport _ h2, k, rfl, by simp⟩

omit [LocallyCompactSpace L] [T2Space L] in
/-- Step 3: exchange `h` and `k` and invert `k`. -/
private theorem integral_integral_modularCharacter_mul {T u : H → ℂ} (hT : Continuous T)
    (hu : Continuous u) (hus : HasCompactSupport u) :
    ∫ k : H, ∫ h : H, (Measure.modularCharacter k : ℂ) *
        (T h * (star (u (h⁻¹ * k⁻¹)) * u k⁻¹)) ∂Measure.haar ∂Measure.haar =
      ∫ h : H, T h * regCoeff u h ∂Measure.haar := by
  have hm : Continuous fun k : H => (Measure.modularCharacter k : ℂ) :=
    Complex.continuous_ofReal.comp
      (NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter)
  have husi : HasCompactSupport fun h : H => u h⁻¹ := hus.comp_homeomorph (Homeomorph.inv H)
  rw [integral_integral_swap_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.intro (hus.isCompact.inv.prod
      (hus.isCompact.mul hus.isCompact.inv).inv) ?_)]
  · refine integral_congr_ae (.of_forall fun h => ?_)
    have h1 := TauCeti.integral_inv_eq_integral_modularCharacter_smul
      (μ := (Measure.haar : Measure H)) (f := fun k => star (u (h⁻¹ * k⁻¹)) * u k⁻¹)
      (by fun_prop) husi.mul_left
    simp only [inv_inv] at h1
    simp only [regCoeff]
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [Complex.real_smul]; ring
  · rintro ⟨k, h⟩ hkh
    contrapose! hkh
    have h1 := right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hkh))
    have h2 : u (h⁻¹ * k⁻¹) ≠ 0 := fun h0 => hkh (by simp [h0])
    exact ⟨subset_tsupport _ h1, _, subset_tsupport _ h2, k,
      by simpa using subset_tsupport _ h1, by simp⟩

omit [T2Space L] in
/-- The coefficient identity for any continuous multiplicative `b : H → ℝ` with
`b² Δ_L = Δ_H`. -/
private theorem integral_twoSidedCoeff_mul_regCoeff_aux {φ : L → ℂ} (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) {b u : H → ℂ} (hb : Continuous b)
    (hbm : ∀ h k, b (h * k) = b h * b k) (hbs : ∀ h, star (b h) = b h)
    (hbD : ∀ h : H, b h * b h * ((Measure.modularCharacter (h : L) : ℝ) : ℂ) =
      (Measure.modularCharacter h : ℂ))
    (hu : Continuous u) (hus : HasCompactSupport u) (g : L) :
    regCoeff (subgroupConv φ fun h : H => b h * u h⁻¹) g =
      ∫ h : H, b h * twoSidedCoeff φ g h * regCoeff u h ∂Measure.haar := by
  have husi : HasCompactSupport fun h : H => u h⁻¹ := hus.comp_homeomorph (Homeomorph.inv H)
  have hc : Continuous fun h : H => b h * u h⁻¹ := by fun_prop
  have hΘ : Continuous fun h : H => b h * twoSidedCoeff φ g h :=
    hb.mul (continuous_twoSidedCoeff hφ hφs continuous_const continuous_subtypeVal)
  have hV : Continuous fun x => subgroupConv φ (fun h : H => b h * u h⁻¹) (g⁻¹ * x) :=
    (continuous_subgroupConv hφ hc husi.mul_left).comp (continuous_const.mul continuous_id)
  have h1 := integral_star_mul_subgroupConv hφ hφs hc husi.mul_left hV
  rw [← integral_integral_modularCharacter_mul hΘ hu hus]
  refine h1.trans (integral_congr_ae (.of_forall fun k => ?_))
  have h2 := integral_star_subgroupConv_mul hφ hφs hb hbm hbs hu hus g k
  have h3 := congrArg (fun z : ℂ => (Measure.modularCharacter (k : L) : ℝ) • z) h2
  refine h3.trans ?_
  simp only
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun h => ?_)
  simp only [Complex.real_smul, ← hbD k]
  ring

omit [T2Space L] in
/-- **The coefficient identity**: for `φ ∈ C_c(L)`, `u ∈ C_c(H)` and `b = (Δ_H / Δ_L)^{1/2}`,
`∫_H b(h) Θ_g(h) ⟨λ_H(h) u, u⟩ dh = ⟨λ_L(g) V, V⟩` with `V(x) = ∫_H φ(x h) b(h) u(h⁻¹) dh`. -/
theorem regCoeff_subgroupConv {φ : L → ℂ} (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) {u : H → ℂ} (hu : Continuous u) (hus : HasCompactSupport u)
    (g : L) :
    regCoeff (subgroupConv φ fun h : H => (subgroupWeight H h : ℂ) * u h⁻¹) g =
      ∫ h : H, (subgroupWeight H h : ℂ) * twoSidedCoeff φ g h * regCoeff u h ∂Measure.haar :=
  integral_twoSidedCoeff_mul_regCoeff_aux (b := fun h => (subgroupWeight H h : ℂ)) hφ hφs
    (Complex.continuous_ofReal.comp (continuous_subgroupWeight H))
    (fun h k => by rw [subgroupWeight_mul, Complex.ofReal_mul]) (fun h => Complex.conj_ofReal _)
    (fun h => by exact_mod_cast subgroupWeight_sq_mul H h) hu hus g

omit [T2Space L] in
/-- `Θ_g(h) = 0` unless `h ∈ (supp φ)⁻¹ g (supp φ)`. -/
theorem twoSidedCoeff_eq_zero {φ : L → ℂ} {C : Set L} {g h : L} (hg : g ∈ C)
    (hh : h ∉ (tsupport φ)⁻¹ * C * tsupport φ) : twoSidedCoeff φ g h = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  refine hh ⟨x⁻¹ * g, ⟨x⁻¹, Set.inv_mem_inv.2 (subset_tsupport _ h2), g, hg, rfl⟩, _,
    subset_tsupport _ (star_ne_zero.1 h1), ?_⟩
  simp [mul_assoc]

/-- The case of a function `u ∈ C_c(H)` in `IsCoeffLimit.integral_subgroup`. -/
private theorem isCoeffLimit_integral_regCoeff {φ : L → ℂ} (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) {u : H → ℂ} (hu : Continuous u) (hus : HasCompactSupport u) :
    IsCoeffLimit (leftRegular L) fun g =>
      ∫ h : H, (subgroupWeight H h : ℂ) * twoSidedCoeff φ g h * regCoeff u h ∂Measure.haar := by
  have hc : Continuous fun h : H => (subgroupWeight H h : ℂ) * u h⁻¹ :=
    (Complex.continuous_ofReal.comp (continuous_subgroupWeight H)).mul (hu.comp continuous_inv)
  have hcs : HasCompactSupport fun h : H => (subgroupWeight H h : ℂ) * u h⁻¹ :=
    (hus.comp_homeomorph (Homeomorph.inv H)).mul_left
  have h := isCoeffLimit_regCoeff ((continuous_subgroupConv hφ hc hcs).memLp_of_hasCompactSupport
    (p := 2) (μ := Measure.haar) (hasCompactSupport_subgroupConv hφs hcs))
  rwa [funext fun g => regCoeff_subgroupConv hφ hφs hu hus g] at h

/-- A limit of sums of coefficients of `λ_H` is uniformly close on a compact set to a finite sum of
coefficients of functions in `C_c(H)`. -/
private theorem IsCoeffLimit.exists_sum_regCoeff {H : Type u} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] {θ : H → ℂ}
    (hθ : IsCoeffLimit (leftRegular H) θ) {S : Set H} (hS : IsCompact S)
    {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (u : Fin n → H → ℂ), (∀ i, Continuous (u i)) ∧ (∀ i, HasCompactSupport (u i)) ∧
      ∀ h ∈ S, ‖θ h - ∑ i, regCoeff (u i) h‖ ≤ η := by
  obtain ⟨n, w, hw⟩ := hθ S hS (η / 2) (half_pos hη)
  choose u hu hus huw using fun i => exists_norm_inner_leftRegular_sub_regCoeff_le (G := H) (w i)
    (ε := η / 2 / (n + 1)) (by positivity)
  refine ⟨n, u, hu, hus, fun h hh => ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ i, ⟪(leftRegular H).ρ h (w i), w i⟫_ℂ) _).trans ?_
  have h2 : ‖∑ i, ⟪(leftRegular H).ρ h (w i), w i⟫_ℂ - ∑ i, regCoeff (u i) h‖ ≤ η / 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ fun i _ => huw i h).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc',
      div_le_iff₀ (by positivity)]
    nlinarith
  linarith [(hw h hh).le]

/-- Integrals against a kernel `T` supported in a compact set `S`, for two functions close on
`S`. -/
private theorem norm_integral_mul_sub_integral_mul_le {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {T f f' : X → ℂ} (hT : Continuous T) (hf : Continuous f) (hf' : Continuous f') {S : Set X}
    (hS : IsCompact S) (hTS : ∀ x ∉ S, T x = 0) {B η : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ S, ‖T x‖ ≤ B) (hη : ∀ x ∈ S, ‖f x - f' x‖ ≤ η) :
    ‖∫ x, T x * f x ∂μ - ∫ x, T x * f' x ∂μ‖ ≤ B * η * μ.real S := by
  have hint : ∀ {f : X → ℂ}, Continuous f → Integrable (fun x => T x * f x) μ := fun hf =>
    (hT.mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hS fun x hx => by simp [hTS x hx])
  rw [← integral_sub (hint hf) (hint hf'), ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := S) fun x hx => by simp [hTS x hx]]
  refine norm_setIntegral_le_of_norm_le_const hS.measure_lt_top fun x hx => ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (hB x hx) (hη x hx) (norm_nonneg _) hB0

variable (H) in
/-- **Weak containment and integration over a subgroup.**  Let `H` be a closed subgroup of `L` and
`θ` a continuous function on `H` that is a limit, uniformly on compact sets, of sums of diagonal
coefficients of `λ_H` (e.g. a diagonal coefficient of some `τ ≺ λ_H`).  For `φ ∈ C_c(L)`, the
function `g ↦ ∫_H (Δ_H/Δ_L)^{1/2}(h) (∫_L conj φ(g⁻¹ x h) φ(x) dx) θ(h) dh` is such a limit for
`λ_L`.

Only `h` in a fixed compact set contribute when `g` stays in a compact set; there `θ` is
uniformly close to a sum of coefficients of functions in `C_c(H)`, for which the integral is a
coefficient of `λ_L` (`regCoeff_subgroupConv`). -/
theorem IsCoeffLimit.integral_subgroup (hH : IsClosed (H : Set L)) {θ : H → ℂ}
    (hθ : IsCoeffLimit (leftRegular H) θ) (hθc : Continuous θ) {φ : L → ℂ}
    (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    IsCoeffLimit (leftRegular L) fun g =>
      ∫ h : H, (subgroupWeight H h : ℂ) * twoSidedCoeff φ g h * θ h ∂Measure.haar := by
  refine IsCoeffLimit.of_forall_exists fun C hC ε hε => ?_
  -- the `h` that contribute lie in a compact set `S`, where the kernel is bounded by `B`
  have hb : Continuous fun h : H => (subgroupWeight H h : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_subgroupWeight H)
  obtain ⟨S, hS, hTS⟩ : ∃ S : Set H, IsCompact S ∧ ∀ g ∈ C, ∀ h ∉ S,
      (subgroupWeight H h : ℂ) * twoSidedCoeff φ g h = 0 := by
    refine ⟨Subtype.val ⁻¹' ((tsupport φ)⁻¹ * C * tsupport φ),
      hH.isClosedEmbedding_subtypeVal.isCompact_preimage
        ((hφs.isCompact.inv.mul hC).mul hφs.isCompact), fun g hg h hh => ?_⟩
    rw [twoSidedCoeff_eq_zero (φ := φ) (C := C) (h := (h : L)) hg hh, mul_zero]
  have hT : Continuous fun p : L × H => (subgroupWeight H p.2 : ℂ) * twoSidedCoeff φ p.1 p.2 :=
    (hb.comp continuous_snd).mul (continuous_twoSidedCoeff hφ hφs continuous_fst
      (continuous_subtypeVal.comp continuous_snd))
  obtain ⟨B, hB⟩ := (hC.prod hS).exists_bound_of_continuousOn hT.continuousOn
  set m : ℝ := (Measure.haar : Measure H).real S
  have hm : 0 ≤ m := measureReal_nonneg
  obtain ⟨n, u, hu, hus, huv⟩ := hθ.exists_sum_regCoeff hS
    (η := ε / ((|B| + 1) * (m + 1))) (by positivity)
  have hcu : ∀ i, Continuous (regCoeff (u i)) := fun i =>
    continuous_regCoeff ((hu i).memLp_of_hasCompactSupport (hus i))
  refine ⟨_, IsCoeffLimit.sum Finset.univ fun i _ =>
    isCoeffLimit_integral_regCoeff (H := H) hφ hφs (hu i) (hus i), fun g hg => ?_⟩
  have hTg : Continuous fun h : H => (subgroupWeight H h : ℂ) * twoSidedCoeff φ g h :=
    hb.mul (continuous_twoSidedCoeff hφ hφs continuous_const continuous_subtypeVal)
  have hsum := integral_finsetSum (μ := (Measure.haar : Measure H)) Finset.univ
    (f := fun i h => (subgroupWeight H h : ℂ) * twoSidedCoeff φ g h * regCoeff (u i) h)
    fun i _ => (hTg.mul (hcu i)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hS fun h hh => by simp [hTS g hg h hh])
  simp only [← Finset.mul_sum] at hsum
  rw [Finset.sum_apply, ← hsum]
  refine (norm_integral_mul_sub_integral_mul_le hTg hθc
    (continuous_finsetSum _ fun i _ => hcu i) hS (hTS g hg) (abs_nonneg B)
    (fun h hh => (hB (g, h) ⟨hg, hh⟩).trans (le_abs_self B)) huv).trans ?_
  calc |B| * (ε / ((|B| + 1) * (m + 1))) * m
      ≤ (|B| + 1) * (ε / ((|B| + 1) * (m + 1))) * (m + 1) := by gcongr <;> linarith
    _ = ε := by field_simp

end Subgroup

end GSpinGGP
