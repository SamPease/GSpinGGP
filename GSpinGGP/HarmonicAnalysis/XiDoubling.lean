/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CosetSpaceMeasurable
import GSpinGGP.HarmonicAnalysis.HarishChandraXi
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# Integrals of `Ξ(u h g)` over a subgroup

`IwasawaDecomp.exists_lintegral_xi_quotient_mul_le`:
`∫_{H/S} Ξ(u h g) dh ≤ C Ξ(g) ∫_{H/S} Ξ(u h) dh` for a subgroup `H` of `G`, a central subgroup `S`
of `H`, and the `g` such that the `g⁻¹ h⁻¹ k g` stay in a fixed compact set for `k ∈ K` close to `1`
and suitable `h = h(k) ∈ H`. When `H` is spherical this holds uniformly for `g` in a cone: the
argument of the proof of BP, Prop. 6.7.1(v), Astérisque 418, p. 152.

The integral `J(y) = ∫_{H/S} Ξ(u h y) dh` is left `H`-invariant, so `J(g) ≤ C J(k g)` for `k` close
to `1`; then integrate over `K` and use `∫_K Ξ(x k g) dk = Ξ(x) Ξ(g)`. Nothing here is special to
non-archimedean groups.

`IwasawaDecomp.lintegral_xi_mul_mul_le_mul`:
`∫_G Ξ(x g y) φ(g) dg ≤ A² Ξ(x) Ξ(y) ∫_G Ξ(g) φ(g) dg` when translation by `K` on either side
multiplies `φ` by at most `A`, by the same averaging over `K`.
-/

open MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal

namespace GSpinGGP

namespace IwasawaDecomp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (I : IwasawaDecomp G)

/-- `∫_K Ξ(x k g) dk = vol(K) Ξ(x) Ξ(g)`, for the lower integral. -/
theorem lintegral_xi_mul_mul (x g : G) : ∫⁻ k : ↥I.K, ENNReal.ofReal (I.xi (x * k * g)) ∂haar =
    (haar : Measure ↥I.K) Set.univ * (ENNReal.ofReal (I.xi x) * ENNReal.ofReal (I.xi g)) := by
  have hc : Continuous fun k : ↥I.K => I.xi (x * k * g) :=
    I.continuous_xi.comp ((continuous_const.mul continuous_subtypeVal).mul continuous_const)
  have hv := I.haar_K_toReal_pos
  have h := I.integral_xi_mul_mul x g
  rw [inv_mul_eq_iff_eq_mul₀ hv.ne'] at h
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (.of_forall fun _ => I.xi_nonneg _), h, ENNReal.ofReal_mul hv.le,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_mul (I.xi_nonneg _)]

/-- **`∫_G Ξ(x g y) φ(g) dg ≤ A Ξ(y) ∫_G Ξ(x g) φ(g) dg`** for a right-invariant measure, when
`φ(g k) ≤ A φ(g)` for `k ∈ K`: average over `g ↦ g k` and use the doubling principle. -/
theorem lintegral_xi_mul_mul_le [SecondCountableTopology G] (μ : Measure G) [SFinite μ]
    [μ.IsMulRightInvariant] {φ : G → ℝ≥0∞} (hφ : Measurable φ) {A : ℝ≥0∞}
    (hA : ∀ g, ∀ k ∈ I.K, φ (g * k) ≤ A * φ g) (x y : G) :
    ∫⁻ g, ENNReal.ofReal (I.xi (x * g * y)) * φ g ∂μ ≤
      A * ENNReal.ofReal (I.xi y) * ∫⁻ g, ENNReal.ofReal (I.xi (x * g)) * φ g ∂μ := by
  have hm (y : G) : Measurable fun g => ENNReal.ofReal (I.xi (x * g * y)) :=
    (I.continuous_xi.comp (by fun_prop)).measurable.ennreal_ofReal
  have hm' : Measurable fun g => ENNReal.ofReal (I.xi (x * g)) * φ g := by
    have := (hm 1).mul hφ
    simp only [mul_one] at this
    exact this
  set v := (haar : Measure ↥I.K) Set.univ
  have hv : v ≠ 0 := NeZero.ne _
  refine (ENNReal.mul_le_mul_iff_right hv (measure_ne_top _ _)).1 ?_
  calc v * ∫⁻ g, ENNReal.ofReal (I.xi (x * g * y)) * φ g ∂μ
      = ∫⁻ g, ∫⁻ k : ↥I.K, ENNReal.ofReal (I.xi (x * (g * k) * y)) * φ (g * k) ∂haar ∂μ :=
        (TauCeti.lintegral_lintegral_mul_right ((hm y).mul hφ).aemeasurable
          measurable_subtypeVal.aemeasurable).symm
    _ ≤ ∫⁻ g, (A * φ g) * ∫⁻ k : ↥I.K, ENNReal.ofReal (I.xi (x * g * k * y)) ∂haar ∂μ := by
        refine lintegral_mono fun g => ?_
        have hk : Measurable fun k : ↥I.K => ENNReal.ofReal (I.xi (x * g * k * y)) :=
          (I.continuous_xi.comp (by fun_prop)).measurable.ennreal_ofReal
        rw [← lintegral_const_mul _ hk]
        refine lintegral_mono fun k => ?_
        rw [mul_comm, ← mul_assoc x]
        exact mul_le_mul_left (hA g k k.property) _
    _ = ∫⁻ g, (v * (A * ENNReal.ofReal (I.xi y))) * (ENNReal.ofReal (I.xi (x * g)) * φ g) ∂μ :=
        lintegral_congr fun g => by rw [I.lintegral_xi_mul_mul]; ring
    _ = _ := by rw [lintegral_const_mul _ hm']; ring

/-- **`∫_G Ξ(x g y) φ(g) dg ≤ A² Ξ(x) Ξ(y) ∫_G Ξ(g) φ(g) dg`** on a unimodular group, when
`φ(k g) ≤ A φ(g)` and `φ(g k) ≤ A φ(g)` for `k ∈ K`. With `φ = Ξ σ^{-D}` this bounds convolutions of
Harish-Chandra Schwartz functions. -/
theorem lintegral_xi_mul_mul_le_mul [T2Space G] [SecondCountableTopology G]
    [(haar : Measure G).IsMulRightInvariant] {φ : G → ℝ≥0∞} (hφ : Measurable φ) {A : ℝ≥0∞}
    (hA : ∀ g, ∀ k ∈ I.K, φ (g * k) ≤ A * φ g) (hA' : ∀ g, ∀ k ∈ I.K, φ (k * g) ≤ A * φ g)
    (x y : G) :
    ∫⁻ g, ENNReal.ofReal (I.xi (x * g * y)) * φ g ∂(haar : Measure G) ≤
      A ^ 2 * (ENNReal.ofReal (I.xi x) * ENNReal.ofReal (I.xi y)) *
        ∫⁻ g, ENNReal.ofReal (I.xi g) * φ g ∂(haar : Measure G) := by
  have : (haar : Measure G).IsInvInvariant :=
    Measure.isInvInvariant_of_isMulRightInvariant _
  -- the left factor: substitute `g ↦ g⁻¹` in `lintegral_xi_mul_mul_le`
  have h : ∫⁻ g, ENNReal.ofReal (I.xi (x * g)) * φ g ∂(haar : Measure G) ≤
      A * ENNReal.ofReal (I.xi x) *
        ∫⁻ g, ENNReal.ofReal (I.xi g) * φ g ∂(haar : Measure G) := by
    calc ∫⁻ g, ENNReal.ofReal (I.xi (x * g)) * φ g ∂(haar : Measure G)
        = ∫⁻ g, ENNReal.ofReal (I.xi (1 * g * x⁻¹)) * φ g⁻¹ ∂(haar : Measure G) := by
          rw [← lintegral_inv_eq_self]
          refine lintegral_congr fun g => ?_
          rw [one_mul, ← I.xi_inv (g * x⁻¹), mul_inv_rev, inv_inv]
      _ ≤ A * ENNReal.ofReal (I.xi x⁻¹) *
            ∫⁻ g, ENNReal.ofReal (I.xi (1 * g)) * φ g⁻¹ ∂(haar : Measure G) :=
          I.lintegral_xi_mul_mul_le haar (hφ.comp measurable_inv) (fun g k hk => by
            simpa only [Function.comp_apply, mul_inv_rev] using hA' g⁻¹ k⁻¹ (inv_mem hk)) 1 x⁻¹
      _ = _ := by
          rw [I.xi_inv, ← lintegral_inv_eq_self fun g => ENNReal.ofReal (I.xi g) * φ g]
          simp only [one_mul, I.xi_inv]
  calc _ ≤ _ := I.lintegral_xi_mul_mul_le haar hφ hA x y
    _ ≤ A * ENNReal.ofReal (I.xi y) * _ := mul_le_mul_right h _
    _ = _ := by ring

variable {H : Subgroup G} {S : Subgroup ↥H} [S.Normal]
  [MeasurableSpace (↥H ⧸ S)] [BorelSpace (↥H ⧸ S)] [SecondCountableTopology (↥H ⧸ S)]

omit [S.Normal] [MeasurableSpace (↥H ⧸ S)] [BorelSpace (↥H ⧸ S)]
  [SecondCountableTopology (↥H ⧸ S)] in
private theorem xi_mul_of_mem (hS : ∀ s ∈ S, (s : G) ∈ I.P ∧ (s : G) ∈ Subgroup.center G) (u y : G)
    (h s : ↥H) (hs : s ∈ S) : I.xi (u * ((h * s : ↥H) : G) * y) = I.xi (u * h * y) := by
  obtain ⟨hP, hc⟩ := hS s hs
  have hc' := Subgroup.mem_center_iff.1 hc
  rw [show u * ((h * s : ↥H) : G) * y = s * (u * h * y) by
    rw [Subgroup.coe_mul, ← mul_assoc, hc', mul_assoc]]
  exact I.xi_mul_left_of_central hP hc' _

variable (μ : Measure (↥H ⧸ S)) [SFinite μ] [μ.IsMulRightInvariant]

/-- **`∫_{H/S} Ξ(u h g) dh ≤ C Ξ(g) ∫_{H/S} Ξ(u h) dh`** when, for all `k` in a neighbourhood `W` of
`1`, `k ∈ H p` with `g⁻¹ p g` in a fixed compact set `D`; `C` depends only on `W` and `D`. -/
theorem exists_lintegral_xi_quotient_mul_le
    (hS : ∀ s ∈ S, (s : G) ∈ I.P ∧ (s : G) ∈ Subgroup.center G) {W : Set G} (hW : W ∈ 𝓝 1)
    {D : Set G} (hD : IsCompact D) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u g : G,
      (∀ k ∈ W, ∃ h ∈ H, g⁻¹ * (h⁻¹ * k) * g ∈ D) →
      ∫⁻ q : ↥H ⧸ S, ENNReal.ofReal (I.xi (u * (Quotient.out q : ↥H) * g)) ∂μ ≤
        C * ENNReal.ofReal (I.xi g) *
          ∫⁻ q : ↥H ⧸ S, ENNReal.ofReal (I.xi (u * (Quotient.out q : ↥H))) ∂μ := by
  obtain ⟨C, hC, hle⟩ := I.exists_xi_mul_le hD.inv
  obtain ⟨W₁, hW₁, hWo, h1⟩ := mem_nhds_iff.1 hW
  set W' : Set ↥I.K := Subtype.val ⁻¹' W₁
  have hWo' : IsOpen W' := hWo.preimage continuous_subtypeVal
  have hWm : MeasurableSet W' := hWo'.measurableSet
  have hW' : W' ∈ 𝓝 (1 : ↥I.K) := hWo'.mem_nhds h1
  have hW0 : (haar : Measure ↥I.K) W' ≠ 0 := (measure_pos_of_mem_nhds _ hW').ne'
  refine ⟨((haar : Measure ↥I.K) W')⁻¹ * (ENNReal.ofReal C * (haar : Measure ↥I.K) Set.univ),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hW0)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), fun u g hg => ?_⟩
  set J : G → ℝ≥0∞ := fun y =>
    ∫⁻ q : ↥H ⧸ S, ENNReal.ofReal (I.xi (u * (Quotient.out q : ↥H) * y)) ∂μ with hJ
  -- `J` is left `H`-invariant
  have hJH : ∀ (h : ↥H) (y : G), J (h * y) = J y := fun h y => by
    refine Eq.trans (lintegral_congr fun q => ?_) (lintegral_out_mul_right_of_invariant μ
      (f := fun h : ↥H => ENNReal.ofReal (I.xi (u * h * y)))
      (fun h s hs => congrArg _ (I.xi_mul_of_mem hS u y h s hs)) h)
    simp only [Subgroup.coe_mul, mul_assoc]
  have hJk : ∀ k ∈ W', J g ≤ ENNReal.ofReal C * J (k * g) := fun k hk => by
    obtain ⟨h, hh, hd⟩ := hg k (hW₁ hk)
    have e : J (k * g) = J (h⁻¹ * k * g) := by
      rw [mul_assoc]; exact (hJH ⟨h⁻¹, inv_mem hh⟩ _).symm
    rw [e, hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun q => ?_
    dsimp only
    rw [← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hle (u * (Quotient.out q : ↥H) * (h⁻¹ * k * g)) _ (Set.inv_mem_inv.2 hd)
    refine le_trans (le_of_eq (congrArg I.xi ?_)) this
    group
  -- measurability of `(k, q) ↦ Ξ(u q k g)`
  have hm : Measurable fun p : ↥I.K × (↥H ⧸ S) =>
      ENNReal.ofReal (I.xi (u * (Quotient.out p.2 : ↥H) * (p.1 * g))) := by
    refine (Continuous.measurable ?_).ennreal_ofReal
    refine ((IsOpenQuotientMap.id (X := ↥I.K)).prodMap
      (QuotientGroup.isOpenQuotientMap_mk (N := S))).isQuotientMap.continuous_iff.2 ?_
    refine Continuous.congr (f := fun p : ↥I.K × ↥H => I.xi (u * p.2 * (p.1 * g)))
      (I.continuous_xi.comp (by fun_prop)) fun p =>
        (comp_out_mk_of_invariant S (f := fun h : ↥H => I.xi (u * h * (p.1 * g)))
          (I.xi_mul_of_mem hS _ _) p.2).symm
  have key : J g * haar W' ≤ ENNReal.ofReal C * (haar (Set.univ : Set ↥I.K) *
      (ENNReal.ofReal (I.xi g) *
        ∫⁻ q : ↥H ⧸ S, ENNReal.ofReal (I.xi (u * (Quotient.out q : ↥H))) ∂μ)) :=
    calc J g * haar W' = ∫⁻ _ in W', J g ∂haar := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ k in W', ENNReal.ofReal C * J (k * g) ∂haar := setLIntegral_mono' hWm hJk
      _ ≤ ∫⁻ k : ↥I.K, ENNReal.ofReal C * J (k * g) ∂haar := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal C * ∫⁻ q : ↥H ⧸ S, ∫⁻ k : ↥I.K,
            ENNReal.ofReal (I.xi (u * (Quotient.out q : ↥H) * (k * g))) ∂haar ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_lintegral_swap hm.aemeasurable]
      _ = _ := by
          congr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
          refine lintegral_congr fun q => ?_
          simp only [← mul_assoc]
          rw [I.lintegral_xi_mul_mul]
          ring
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hW0) (Or.inl (measure_ne_top _ _)), div_eq_mul_inv] at key
  refine key.trans_eq ?_
  ring

end IwasawaDecomp

end GSpinGGP
