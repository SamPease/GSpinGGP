/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.HarmonicAnalysis.HarishChandraXi

/-!
# Integrals of `Ξ(u h g)` over a subgroup

`IwasawaDecomp.exists_lintegral_xi_quotient_mul_le`: `∫_{H/S} Ξ(u h g) dh ≤ C Ξ(g) ∫_{H/S} Ξ(u h)
dh`
for a subgroup `H` of `G`, a central subgroup `S` of `H`, and the `g` such that the `g⁻¹ h⁻¹ k g`
stay in a fixed compact set for `k ∈ K` close to `1` and suitable `h = h(k) ∈ H`. When `H` is
spherical this holds uniformly for `g` in a cone: the argument of the proof of
BP, Prop. 6.7.1(v), Astérisque 418, p. 152.

The integral `J(y) = ∫_{H/S} Ξ(u h y) dh` is left `H`-invariant, so `J(g) ≤ C J(k g)` for `k` close
to `1`; then integrate over `K` and use `∫_K Ξ(x k g) dk = Ξ(x) Ξ(g)`. Nothing here is special to
non-archimedean groups.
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

variable {H : Subgroup G} {S : Subgroup ↥H} [S.Normal]
  [MeasurableSpace (↥H ⧸ S)] [BorelSpace (↥H ⧸ S)] [SecondCountableTopology (↥H ⧸ S)]

omit [S.Normal] [MeasurableSpace (↥H ⧸ S)] [BorelSpace (↥H ⧸ S)]
  [SecondCountableTopology (↥H ⧸ S)] in
private theorem xi_out_mk (hS : ∀ s ∈ S, (s : G) ∈ I.P ∧ (s : G) ∈ Subgroup.center G) (u y : G)
    (h : ↥H) : I.xi (u * (Quotient.out (QuotientGroup.mk h : ↥H ⧸ S) : ↥H) * y) =
      I.xi (u * h * y) := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul S h
  obtain ⟨hP, hc⟩ := hS s s.2
  have hc' := Subgroup.mem_center_iff.1 hc
  rw [hs, show u * ((h * s : ↥H) : G) * y = (s : ↥H) * (u * h * y) by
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
    refine Eq.trans (lintegral_congr fun q => ?_) (lintegral_mul_right_eq_self
      (fun q : ↥H ⧸ S => ENNReal.ofReal (I.xi (u * (Quotient.out q : ↥H) * y)))
      (QuotientGroup.mk h : ↥H ⧸ S))
    induction q using QuotientGroup.induction_on with
    | H h' =>
      rw [← QuotientGroup.mk_mul, I.xi_out_mk hS, I.xi_out_mk hS, Subgroup.coe_mul]
      simp only [mul_assoc]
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
      (I.continuous_xi.comp (by fun_prop)) fun p => (I.xi_out_mk hS _ _ _).symm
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
