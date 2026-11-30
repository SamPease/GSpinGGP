/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HypPlaneMeasH0
import GSpinGGP.TraceFormula.LogAG

/-!
# `H(F) ∩ A_G(F)·exp(slice)` near `1` when `W` is a hyperbolic plane

* `exists_toSOV_eq_of_lmulPi_sub_one_le`: every element of `U(F)SO(W)(F)` near `1` is `P(e^X)` for
  a small `X ∈ 𝔥⁰` (the `exp` chart of `H(F)/A_{G,H}(F)`, `exists_expA_chart_H`).
* `eventually_exists_lieH0_snd_eq_of_mul_AG`: for `B ∈ 𝔤⁰` near `0`, `a ∈ A_G(F)` and
  `a e^B ∈ H(F)`, `B_V` is the `V`-component of an element of `𝔥⁰` (push to `SO(V)(F)`, where
  `A_G(F)` acts trivially, and compare the two exponentials).
* `exists_nhds_exists_lieH0_of_mul_AG_slice`: the same for `B` conjugate to a small element
  (`e^{nB} = (e^B)^n` with `nB → 0`).
* `kernelK_eq_Ig_of_hypW`: **the kernel identity** `K(f, x) = I(1, f_ω ∘ σ, P(x))`;
  `distribJ_eq_integral_Ig_of_hypW`: `J(f) = ∫ I(1, f_ω ∘ σ, g) dm(g)` and the integrability
  transfer (conclusions (i), (ii) of `exists_hypW_descent`).
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **Points of `U(F)SO(W)(F)` near `1` come from small elements of `𝔥⁰`**: for an isomorphism
`j : H(F)/A_{G,H}(F) ≅ U(F)SO(W)(F)` induced by `P`, and every neighbourhood `W` of `0` in `𝔥⁰`,
there is `s > 0` such that every `x ∈ U(F)SO(W)(F)` with `‖x − 1‖ ≤ s` is `P(h)` for some
`h = e^X ∈ H(F)` with `X ∈ W`. -/
theorem exists_toSOV_eq_of_lmulPi_sub_one_le (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar)
    (hj : ∀ h : ↥d.H,
      ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G))
    {W : Set ↥d.lieH0} (hW : W ∈ 𝓝 (0 : ↥d.lieH0)) :
    ∃ s : ℝ, 0 < s ∧ ∀ x : ↥d.luoOf.UHbar,
      ‖lmulPi F ((((x : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) - 1)‖ ≤ s →
      ∃ X ∈ W, ∃ h : ↥d.H, (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X : d.ambient) ∧
        (x : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G) := by
  obtain ⟨-, -, Φ, UΦ, hUΦo, hUΦ0, -, hΦn, hΦX, -⟩ := d.exists_expA_chart_H
  have hW' : W ∩ UΦ ∈ 𝓝 (0 : ↥d.lieH0) := inter_mem hW (hUΦo.mem_nhds hUΦ0)
  have hN1 : j '' (Φ '' (W ∩ UΦ)) ∈ 𝓝 (1 : ↥d.luoOf.UHbar) := by
    have := j.toHomeomorph.isOpenMap.image_mem_nhds (hΦn _ hW')
    simpa using this
  obtain ⟨s, hs, hsO⟩ := exists_lmulPi_sub_one_le_subset (F := F) (A := d.luoOf.EndV)
    (f := fun x : ↥d.luoOf.UHbar => ((x : ↥d.luoOf.SOV) : d.luoOf.EndVˣ))
    (IsInducing.subtypeVal.comp IsInducing.subtypeVal) rfl hN1
  refine ⟨s, hs, fun x hx => ?_⟩
  obtain ⟨_, ⟨X, hXW, rfl⟩, hxj⟩ := hsO x hx
  obtain ⟨h, hh, hΦ⟩ := hΦX X hXW.2
  refine ⟨X, hXW.1, h, hh, ?_⟩
  rw [← hxj, hΦ, hj]

/-- The isomorphism `H(F)/A_{G,H}(F) ≅ U(F)SO(W)(F)` induced by `P` (`W` a hyperbolic plane). -/
theorem exists_continuousMulEquiv_HmodAGH_UHbar_toSOV (hW : IsHypPlane d.QW) :
    ∃ j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar, ∀ h : ↥d.H,
      ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G) := by
  obtain ⟨eG, heG⟩ := d.exists_continuousMulEquiv_toSOV hW
  obtain ⟨j, hj0⟩ := d.exists_continuousMulEquiv_HmodAGH_UHbar hW eG heG
  refine ⟨j, fun h => ?_⟩
  rw [hj0, toGmodAG_mk, heG]
  exact d.toSOV_out_mk_of_hypW hW _

/-- **The logarithm of `A_G(F)·H(F)` near `1`, `V`-component** (`W` a hyperbolic plane): for
`B ∈ 𝔤⁰` near `0`, `a ∈ A_G(F)` and `g = e^B` with `a g ∈ H(F)`, there is `X ∈ 𝔥⁰` with
`X_V = B_V`.  `P(a g) = P(g) = e^{ad B_V}` (`toSOV_eq_one_iff`, `eventually_toSOV_eq_expA`) is a
point of `U(F)SO(W)(F)` near `1`, hence `P(e^X)` with `X ∈ 𝔥⁰` small
(`exists_toSOV_eq_of_lmulPi_sub_one_le`); `exp` is injective near `0`, so `ad X_V = ad B_V`. -/
theorem eventually_exists_lieH0_snd_eq_of_mul_AG (hW : IsHypPlane d.QW) :
    ∀ᶠ B in 𝓝 (0 : d.ambient), B ∈ d.lie0 → ∀ a ∈ d.AG, ∀ g : ↥d.G,
      ((g : d.ambientˣ) : d.ambient) = expA F B → a * g ∈ d.H →
      ∃ X ∈ d.lieH0, X.2 = B.2 := by
  classical
  obtain ⟨j, hj⟩ := d.exists_continuousMulEquiv_HmodAGH_UHbar_toSOV hW
  obtain ⟨r, hr0, hr1, -, hiso, -⟩ :=
    exists_expA_isometry F (A := d.luoOf.EndV) Filter.univ_mem
  have hε0 : ∀ X : d.luoOf.EndV, ‖lmulPi F X‖ = 0 → X = 0 := fun X hX => by
    rw [← lmulPiInv_lmulPi F X, norm_eq_zero.1 hX, map_zero]
  have hexp1 : ∀ X : d.luoOf.EndV, ‖lmulPi F X‖ ≤ r →
      ‖lmulPi F (expA F X - 1)‖ = ‖lmulPi F X‖ := fun X hX => by
    have := hiso X 0 hX (by simpa [lmulPi_zero] using hr0.le)
    rwa [expA_zero_eq_one, sub_zero] at this
  -- `B ↦ ad B_V` and the conditions on `X ∈ 𝔥⁰`
  have hadc : Continuous fun X : d.ambient => (adV d.QV X.2 : d.luoOf.EndV) :=
    IsModuleTopology.continuous_of_linearMap
      (adV d.QV ∘ₗ LinearMap.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
  have hball : ∀ t : ℝ, 0 < t → ∀ᶠ X in 𝓝 (0 : d.ambient),
      ‖lmulPi F (adV d.QV X.2 : d.luoOf.EndV)‖ ≤ t := fun t ht =>
    (hadc.tendsto' 0 0 (by simp)).eventually (lmulPi_ball_mem_nhds F (A := d.luoOf.EndV) ht)
  have hG1 := d.eventually_toSOV_eq_expA
  set W : Set ↥d.lieH0 := {X | (X : d.ambient) ∈ {Y : d.ambient | Y ∈ d.lie → ∀ g : ↥d.G,
      ((g : d.ambientˣ) : d.ambient) = expA F Y →
        (((d.toSOV g : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) =
          expA F (adV d.QV Y.2 : d.luoOf.EndV)} ∧
      ‖lmulPi F (adV d.QV (X : d.ambient).2 : d.luoOf.EndV)‖ ≤ r} with hWdef
  have hWn : W ∈ 𝓝 (0 : ↥d.lieH0) :=
    (continuous_subtypeVal.tendsto' (0 : ↥d.lieH0) 0 rfl).eventually (hG1.and (hball r hr0))
  obtain ⟨s, hs, hsW⟩ := d.exists_toSOV_eq_of_lmulPi_sub_one_le j hj hWn
  filter_upwards [hG1, hball _ (lt_min hr0 hs)] with B hB1 hBs hB0 a ha g hg hag
  set x : ↥d.luoOf.UHbar := ⟨d.toSOV (a * g), d.toSOV_mem_UHbar ⟨a * g, hag⟩⟩ with hxdef
  obtain ⟨MB, hMB⟩ : ∃ M : d.luoOf.EndV, M = adV d.QV B.2 := ⟨_, rfl⟩
  have hxv : ((((x : ↥d.luoOf.SOV) : d.luoOf.EndVˣ)) : d.luoOf.EndV) = expA F MB := by
    rw [hxdef, hMB]
    show (((d.toSOV (a * g) : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) = _
    rw [map_mul, (d.toSOV_eq_one_iff hW).2 ha, one_mul]
    exact hB1 (d.lie0_le_lie hB0) g hg
  have hBs' : ‖lmulPi F MB‖ ≤ min r s := by rw [hMB]; exact hBs
  clear hBs
  have hBs := hBs'
  have hBr : ‖lmulPi F MB‖ ≤ r := hBs.trans (min_le_left _ _)
  obtain ⟨X, hXW, h, hh, hxh⟩ := hsW x (by
    rw [hxv, hexp1 _ hBr]; exact hBs.trans (min_le_right _ _))
  obtain ⟨MX, hMX⟩ : ∃ M : d.luoOf.EndV, M = adV d.QV (X : d.ambient).2 := ⟨_, rfl⟩
  have hXr : ‖lmulPi F MX‖ ≤ r := by rw [hMX]; exact hXW.2
  have he : expA F MX = expA F MB := by
    rw [← hxv, hxh, hMX]
    exact (hXW.1 (d.lie0_le_lie X.2.1) h hh).symm
  have had : MX = MB := by
    have := hiso _ _ hXr hBr
    rw [he, sub_self, lmulPi_zero, norm_zero] at this
    exact sub_eq_zero.1 (hε0 _ this.symm)
  rw [hMX, hMB] at had
  refine ⟨X, X.2, ?_⟩
  have hm1 : (((0 : CliffordAlgebra d.QW), (X : d.ambient).2) : d.ambient) ∈ d.lieZero :=
    ⟨(soSub d.QW).zero_mem, X.2.1.2⟩
  have hm2 : (((0 : CliffordAlgebra d.QW), B.2) : d.ambient) ∈ d.lieZero :=
    ⟨(soSub d.QW).zero_mem, hB0.2⟩
  have := d.toSO_bijective.1 (a₁ := ⟨_, hm1⟩) (a₂ := ⟨_, hm2⟩) (Subtype.ext (Prod.ext rfl had))
  exact congrArg (fun Z : ↥d.lieZero => (Z : d.ambient).2) this

/-- **`H(F) ∩ A_G(F)·exp(slice)` on conjugates of small elements** (`W` a hyperbolic plane): if
`a e^B ∈ H(F)` with `a ∈ A_G(F)` and `B ∈ 𝔤⁰` conjugate to a small element, then `B_V` is the
`V`-component of an element of `𝔥⁰`.  With `‖m‖ < 1` and `n = m^k`,
`e^{nB} = (e^B)^n = a^{-n} (a e^B)^n` (`exists_nhds_expA_nsmul_conj`; `a` is central) and
`nB → 0`, so `eventually_exists_lieH0_snd_eq_of_mul_AG` applies to `nB`; divide by `n`. -/
theorem exists_nhds_exists_lieH0_of_mul_AG_slice (hW : IsHypPlane d.QW) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ B ∈ d.lie0, B.1 = 0 →
      (∃ (g₀ : ↥d.G), ∃ Y ∈ ω₀,
        B = ((g₀ : d.ambientˣ) : d.ambient) * Y * ((g₀⁻¹ : d.ambientˣ) : d.ambient)) →
      ∀ a ∈ d.AG, ∀ g : ↥d.G, ((g : d.ambientˣ) : d.ambient) = expA F B → a * g ∈ d.H →
      ∃ X ∈ d.lieH0, X.2 = B.2 := by
  obtain ⟨U, hU, hpow⟩ := exists_nhds_expA_nsmul_conj F (A := d.ambient)
  obtain ⟨U₁, hU₁, hlog⟩ := (d.eventually_exists_lieH0_snd_eq_of_mul_AG hW).exists_mem
  refine ⟨U, hU, fun B hB0 _ ⟨g₀, Y, hY, hBY⟩ a ha g hg hag => ?_⟩
  obtain ⟨m, hm0, hm1⟩ := exists_natCast_norm_lt_one F
  have ht : Tendsto (fun k : ℕ => ((m : F) ^ k) • B) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hm1).smul_const B
    rwa [zero_smul] at this
  obtain ⟨k, hk⟩ := (ht.eventually_mem hU₁).exists
  have hn : ((m : F) ^ k) • B = (m ^ k : ℕ) • B := by
    rw [← Nat.cast_smul_eq_nsmul F, Nat.cast_pow]
  rw [hn] at hk
  have hcomm : Commute a g := Subgroup.mem_center_iff.mp (d.AG_le_center ha) g |>.symm
  have hval : (((g ^ (m ^ k) : ↥d.G)) : d.ambientˣ) = expA F ((m ^ k : ℕ) • B) := by
    rw [hBY, hpow (g₀ : d.ambientˣ) Y hY, ← hBY, ← hg]
    simp
  have hnB : (m ^ k : ℕ) • B ∈ d.lie0 := d.lie0.smul_of_tower_mem _ hB0
  obtain ⟨X', hX'h, hX'2⟩ := hlog _ hk hnB (a ^ (m ^ k)) (d.AG.pow_mem ha _) (g ^ (m ^ k))
    (by rw [hval]) (by rw [← hcomm.mul_pow]; exact d.H.pow_mem hag _)
  have hne : ((m : F) ^ k) ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp hm0)
  refine ⟨((m : F) ^ k)⁻¹ • X', d.lieH0.smul_mem _ hX'h, ?_⟩
  rw [Prod.smul_snd, hX'2, ← hn, Prod.smul_snd, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- **The kernel identity** `K(f, x) = I(1, φ, P(x))` for `W` a hyperbolic plane (Thesis
Prop 12.4.1(i) for this case; Waldspurger 2010 §7.9), with `φ = f_ω ∘ σ` for a small slice
neighbourhood `ω` and the data `I` of `exists_w1Input_of_hypW`:
`kernelK_eq_kernelLie_sliceV_of_log` with `exists_nhds_exists_lieH0_of_mul_AG_slice`, then
`kernelLie_sliceV_eq_Ig`. -/
theorem kernelK_eq_Ig_of_hypW (ψ : NontrivialAddChar F) (hW : IsHypPlane d.QW)
    (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      (∀ X ∈ ω, ((X : ↥d.lieZero) : d.ambient).1 = 0) → IsClosed ω →
      (∀ (g : ↥d.G) (X : ↥d.lieZero), X ∈ ω → d.adLie0 g X ∈ ω) →
      (∃ e : ↥ω ≃ₜ ↥Ω₀, ∀ X : ↥ω,
        ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
          expA F ((X : ↥d.lieZero) : d.ambient)) →
      IsInvariantClopen d ((d.AG : Set ↥d.G) * Ω₀) →
      d.IsConjSmall ω₀ ω →
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ (d.AG : Set ↥d.G) * Ω₀ →
      IsTestFn (fun Z : ↥d.luoOf.soV => d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩)) →
      ∀ (I : d.luoOf.W1Input ψ) (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar),
        (∀ h : ↥d.H,
          ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G)) →
        I.μUH = Measure.map j Measure.haar → I.ξc = (fun _ => 1) →
        ∀ x : ↥d.G, kernelK d ψ f x =
          I.Ig (fun _ => 1) (fun Z => d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩))
            (d.toSOV x) := by
  obtain ⟨ω₀, hω₀, hK⟩ :=
    d.kernelK_eq_kernelLie_sliceV_of_log ψ hW χ (d.exists_nhds_exists_lieH0_of_mul_AG_slice hW)
  refine ⟨ω₀, hω₀, fun ω Ω₀ h1 h2 h3 h4 h5 h6 f hf hs hφ I j hj hμ hξ x => ?_⟩
  rw [hK ω Ω₀ h1 h2 h3 h4 h5 h6 f hf hs x]
  exact d.kernelLie_sliceV_eq_Ig ψ I j hj hμ hξ _ hφ x

/-- **Conclusions (i) and (ii) of `exists_hypW_descent`**, in a form whose smallness condition can
be intersected with others: for a small slice neighbourhood `ω`, `f ∈ 𝒞_scusp` supported in
`A_G(F)·exp(ω)` and the data of `exists_w1Input_of_hypW`, `J(f) = ∫ I(1, φ, g) dm(g)` with
`φ = f_ω ∘ σ`, and integrability transfers (`kernelK_eq_Ig_of_hypW`,
`distribJ_eq_integral_of_kernelK_eq`). -/
theorem distribJ_eq_integral_Ig_of_hypW (ψ : NontrivialAddChar F) (hW : IsHypPlane d.QW)
    (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      (∀ X ∈ ω, ((X : ↥d.lieZero) : d.ambient).1 = 0) → IsClosed ω →
      (∀ (g : ↥d.G) (X : ↥d.lieZero), X ∈ ω → d.adLie0 g X ∈ ω) →
      (∃ e : ↥ω ≃ₜ ↥Ω₀, ∀ X : ↥ω,
        ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
          expA F ((X : ↥d.lieZero) : d.ambient)) →
      IsInvariantClopen d ((d.AG : Set ↥d.G) * Ω₀) →
      d.IsConjSmall ω₀ ω →
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ (d.AG : Set ↥d.G) * Ω₀ →
      IsTestFn (fun Z : ↥d.luoOf.soV => d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩)) →
      ∀ (I : d.luoOf.W1Input ψ) (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar)
        (E : d.HGQuot ≃ₜ CosetSpace d.luoOf.UHbar.subtype),
        I.ξc = (fun _ => 1) →
        (∀ h : ↥d.H,
          ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G)) →
        I.μUH = Measure.map j Measure.haar → I.m = Measure.map E d.weilMeasureHG →
        (∀ K : ↥d.luoOf.SOV → ℂ, (∀ s ∈ d.luoOf.UHbar, ∀ x, K (s * x) = K x) →
          ∀ q, K (CosetSpace.out d.luoOf.UHbar.subtype (E q)) = K (d.toSOV (d.repHG q))) →
        distribJ d ψ f = ∫ q, I.Ig (fun _ => 1)
            (fun Z => d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩))
            (CosetSpace.out d.luoOf.UHbar.subtype q) ∂I.m ∧
          (Integrable (fun q : d.HGQuot => kernelK d ψ f (d.repHG q)) d.weilMeasureHG →
            Integrable (fun q => I.Ig (fun _ => 1)
              (fun Z => d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩))
              (CosetSpace.out d.luoOf.UHbar.subtype q)) I.m) := by
  obtain ⟨ω₀, hω₀, hK⟩ := d.kernelK_eq_Ig_of_hypW ψ hW χ
  refine ⟨ω₀, hω₀, fun ω Ω₀ h1 h2 h3 h4 h5 h6 f hf hs hφ I j E hξ hj hμ hm hE => ?_⟩
  rw [hm]
  exact d.distribJ_eq_integral_of_kernelK_eq ψ χ hf.2.1 E hE _
    (hK ω Ω₀ h1 h2 h3 h4 h5 h6 f hf hs hφ I j hj hμ hξ)

end GGPData

end GSpinGGP
