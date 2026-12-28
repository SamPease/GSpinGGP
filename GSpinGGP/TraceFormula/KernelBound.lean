/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LogNormBase
import GSpinGGP.TraceFormula.XiConeIntegral
import GSpinGGP.TraceFormula.XiQuotientBounds

/-!
# The bound for `K(f, x)`

* `prop_8_4_1_v`, `prop_8_4_1_vi`: Thesis Prop. 8.4.1(v), (vi) (BP, Prop. 6.7.1(v), (vi),
  Astérisque 418, p. 147): the integrals over `H/A_{G,H}` of `Ξ^G(x⁻¹hx) σ(x⁻¹hx)^{-D}` and
  `Ξ^G(hx) σ(hx)^{-D}` in terms of `Ξ^{H\G}(x)` and `σ_{H\G}(x)`.
* `exists_norm_kernelK_le`, `kernelK_bound_of_hasLIntegralHmodAGH`: the resulting bound for
  `K(f, x)` (Thesis Thm 10.1.1(i), BP, Thm 8.1.1(i)).

By the weak Cartan decomposition and invariance, `x` may be taken in the cone, where these are
`exists_lintegralH_conj_cone_le`, `exists_lintegralH_mul_cone_le` and `prop_8_4_1_ii_a_lower`. All
results assume the decomposition `HasLIntegralHmodAGH` of the Haar measure of `H/A_{G,H}`, for the
data `(W, V)` and `(W, V₀)`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure QuadraticMap Topology
open scoped ENNReal Topology Pointwise

namespace GSpinGGP

namespace GGPData

open WeakCartan

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- `Ξ^G(k₁ y k₂) σ(k₁ y k₂)^{-D} ≤ C Ξ^G(y) σ(y)^{-D}` for `k₁`, `k₂` in compact sets. -/
theorem IwasawaDatum.exists_weight_mul_mul_le (IW : d.IwasawaDatum) (D : ℕ) {K₁ K₂ : Set ↥d.G}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ k₁ ∈ K₁, ∀ k₂ ∈ K₂, ∀ y,
      IW.weight D (k₁ * y * k₂) ≤ C * IW.weight D y := by
  obtain ⟨C₁, hC₁, h₁⟩ := IW.toIwasawaDecomp.exists_xi_mul_le hK₁.inv
  obtain ⟨C₂, hC₂, h₂⟩ := IW.toIwasawaDecomp.exists_xi_mul_le hK₂
  obtain ⟨B₁, hB₁⟩ := d.isLogNorm_logNormModAG.bddAbove_image _ hK₁
  obtain ⟨B₂, hB₂⟩ := d.isLogNorm_logNormModAG.bddAbove_image _ hK₂
  set B := 1 + |B₁| + |B₂|
  refine ⟨C₂ * C₁ * B ^ D, by positivity, fun k₁ hk₁ k₂ hk₂ y => ?_⟩
  have hσ := d.isLogNorm_logNormModAG
  have hxi : IW.xiHC (k₁ * y * k₂) ≤ C₂ * C₁ * IW.xiHC y := by
    have e1 : IW.xiHC (k₁ * y) = IW.xiHC (y⁻¹ * k₁⁻¹) := by
      rw [← mul_inv_rev]; exact (IW.toIwasawaDecomp.xi_inv _).symm
    have e2 : IW.xiHC y⁻¹ = IW.xiHC y := IW.toIwasawaDecomp.xi_inv _
    calc _ ≤ C₂ * IW.xiHC (k₁ * y) := h₂ _ _ hk₂
      _ ≤ C₂ * (C₁ * IW.xiHC y⁻¹) := by
          rw [e1]; exact mul_le_mul_of_nonneg_left (h₁ _ _ (Set.inv_mem_inv.2 hk₁)) hC₂.le
      _ = _ := by rw [e2, mul_assoc]
  have hlog : d.logNormModAG y ≤ B * d.logNormModAG (k₁ * y * k₂) := by
    have h3 := hσ.mul_le k₁⁻¹ (k₁ * y * k₂ * k₂⁻¹)
    have h4 := hσ.mul_le (k₁ * y * k₂) k₂⁻¹
    rw [show k₁⁻¹ * (k₁ * y * k₂ * k₂⁻¹) = y by group, hσ.inv_eq] at h3
    rw [hσ.inv_eq] at h4
    have h5 := (hB₁ (Set.mem_image_of_mem _ hk₁)).trans (le_abs_self _)
    have h6 := (hB₂ (Set.mem_image_of_mem _ hk₂)).trans (le_abs_self _)
    have h7 := hσ.one_le (k₁ * y * k₂)
    have h8 := mul_nonneg (add_nonneg (abs_nonneg B₁) (abs_nonneg B₂)) (sub_nonneg.2 h7)
    simp only [B]
    nlinarith
  have h9 := inv_pow_le_of_le_mul (hσ.pos (k₁ * y * k₂)) (hσ.pos y) hlog D
  have h10 : 0 ≤ IW.xiHC y := IW.toIwasawaDecomp.xi_nonneg _
  have h11 : 0 ≤ (d.logNormModAG (k₁ * y * k₂) ^ D)⁻¹ := inv_nonneg.2 (pow_nonneg (hσ.nonneg _) _)
  calc _ ≤ C₂ * C₁ * IW.xiHC y * (B ^ D * (d.logNormModAG y ^ D)⁻¹) :=
        mul_le_mul hxi h9 h11 (by positivity)
    _ = _ := by unfold weight; ring

section Cone

variable {n l : ℕ} {b : Module.Basis (Fin n) F d.V0} (hb : IsOrthoBasis d.Q0 b)
  (hf : IsFrame d.Q0 b (d.Q0 d.z00) l)

private theorem specP_mul_inv_eq {V' : Type*} [AddCommGroup V'] [Module F V']
    {Q : QuadraticForm F V'} {G' : Type*} [Group G'] (p : G' →* GSpin Q) (x y : G')
    {τ u : V' ≃ₗ[F] V'} (hx : specP Q (p x) = τ * u) (hy : specP Q (p y) = u) :
    specP Q (p (x * y⁻¹)) = τ := by
  rw [map_mul, map_mul, map_inv, map_inv, hy]
  exact mul_inv_eq_of_eq_mul hx

/-- `G₀(F)` maps onto `SO(W) × SO(V₀)`. -/
private theorem exists_specP_baseToG (w : ↥d.G) (t : List Fˣ) :
    ∃ g₀ : ↥d.base.G, specP d.QW (d.fst (d.baseToG g₀)) = specP d.QW (d.fst w) ∧
      specP d.QV (d.snd (d.baseToG g₀)) = d.extV0 (multiTorus hb hf 0 t)⁻¹ := by
  obtain ⟨g₀, hg₀⟩ := d.base.Pbar_surjective (d.coneBase hb hf (d.Pbar w).1 t)
  have h1 : (d.base.Pbar g₀).1 = (d.Pbar w).1 := (Prod.ext_iff.1 hg₀).1
  have h2 := congrArg Subtype.val (Prod.ext_iff.1 hg₀).2
  exact ⟨g₀, congrArg Subtype.val h1, (d.specP_inclV0 _).trans (congrArg d.extV0 h2)⟩

/-- A point of the cone is `a g₀` with `a ∈ A(F)` and `g₀ ∈ G₀(F)`. -/
theorem exists_eq_mul_baseToG_of_mem_cone {x : ↥d.G} (hx : x ∈ d.cone hb hf) :
    ∃ (a : ↥d.flagLeviZ.M) (g₀ : ↥d.base.G) (τ : Fin d.r → Fˣ), (d.Pbar (a : ↥d.G)).1 = 1 ∧
      ((d.Pbar (a : ↥d.G)).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ ∧ x = a * d.baseToG g₀ := by
  obtain ⟨s, t, τ, -, -, -, h⟩ := hx
  obtain ⟨g₀, h1, h2⟩ := exists_specP_baseToG hb hf x t
  have ha₁ := specP_mul_inv_eq d.fst x (d.baseToG g₀) (one_mul _).symm h1
  have ha₂ := specP_mul_inv_eq d.snd x (d.baseToG g₀) h h2
  exact ⟨⟨x * (d.baseToG g₀)⁻¹, mem_flagLeviZ_of_torusZ ha₂⟩, g₀, τ, Subtype.ext ha₁, ha₂,
    (inv_mul_cancel_right _ _).symm⟩

end Cone

/-- **Reduction to the cone**: `x = h y k` with `h ∈ H`, `k` in a compact set and `y = a g₀` in the
cone, and `Ξ^{G₀}(g₀) δ_P(a)^{1/2} ≤ C σ_{H\G}(x)^D Ξ^{H\G}(x)` (BP, Prop. 6.7.1(i), (ii)). -/
theorem exists_cone_decomposition (C₀ : Set ↥d.G) (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (IW₀ : d.base.IwasawaDatum) {n l : ℕ}
    {b : Module.Basis (Fin n) F d.V0} (hb : IsOrthoBasis d.Q0 b)
    (hf : IsFrame d.Q0 b (d.Q0 d.z00) l) (h0 : ∀ h, b ⟨0, h⟩ = d.z00) :
    ∃ (K : Set ↥d.G) (D : ℕ) (C : ℝ), IsCompact K ∧ 0 < C ∧ ∀ x : ↥d.G, ∃ h : ↥d.H,
      ∃ y ∈ d.cone hb hf, ∃ k ∈ K, ∃ (a : ↥d.flagLeviZ.M) (g₀ : ↥d.base.G) (τ : Fin d.r → Fˣ),
        (d.Pbar (a : ↥d.G)).1 = 1 ∧ ((d.Pbar (a : ↥d.G)).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ ∧
        y = a * d.baseToG g₀ ∧ x = h * y * k ∧
        IW₀.xiHC g₀ * Real.sqrt (modularCharacter
          (⟨(a : ↥d.G), d.flagLeviZ.isLevi.le a.2⟩ : ↥d.flagLeviZ.P) : ℝ) ≤
        C * d.logNormHG (d.mkHG x) ^ D * d.xiHG C₀ (d.mkHG x) := by
  have hb0 : ∀ i : Fin n, (i : ℕ) = 0 → (b i).1 = 0 := fun i hi => by
    rw [show i = ⟨0, (Nat.zero_le l).trans_lt hf.lt⟩ from Fin.ext hi, h0]; rfl
  obtain ⟨K, hK, hKd⟩ := d.exists_weakCartan hb hf hb0
  obtain ⟨D, C₁, hC₁, h₁⟩ := prop_8_4_1_ii_a_lower hb hf h0 C₀ hC₀ hC₀' IW₀
  obtain ⟨C₂, hC₂, h₂⟩ := d.exists_logNormModAG_base_le
  obtain ⟨C₃, hC₃, h₃⟩ := d.logNormModAG_le_fiberInf_of_cone hb hf hb0
  obtain ⟨C₄, hC₄, h₄⟩ := d.exists_logNormHG_mul_le_add hK
  obtain ⟨C₅, hC₅, h₅⟩ := d.prop_8_4_1_i_a C₀ hC₀ hC₀' hK
  refine ⟨K, D, C₁ * (C₂ * C₃ * (1 + C₄) + 1) ^ D * C₅, hK, by positivity, fun x => ?_⟩
  obtain ⟨h, hh, y, hy, k, hk, hx⟩ := hKd x
  obtain ⟨a, g₀, τ, ha₁, ha₂, hya⟩ := exists_eq_mul_baseToG_of_mem_cone hb hf hy
  refine ⟨⟨h, hh⟩, y, hy, k, hk, a, g₀, τ, ha₁, ha₂, hya, hx, ?_⟩
  have e : d.mkHG (y * k) = d.mkHG x :=
    (d.mkHG_eq_mkHG_iff _ _).2 ⟨h, hh, 1, one_mem _, by rw [hx, mul_one, mul_assoc]⟩
  have hσ₁ : 1 ≤ d.logNormHG (d.mkHG x) :=
    d.isLogNorm_logNormG.one_le_fiberInf_of_surjective _ d.mkHG_surjective _
  have hξ : 0 ≤ d.xiHG C₀ (d.mkHG x) := by rw [xiHG_mkHG]; exact relXi_nonneg _ _
  have h₆ : d.logNormHG (d.mkHG y) ≤ (1 + C₄) * d.logNormHG (d.mkHG x) := by
    have := (h₄ y k hk).2
    rw [e] at this
    nlinarith
  have h₇ : d.logNormModAG y ≤ C₃ * d.logNormHG (d.mkHG y) := by
    obtain ⟨_, t, τ', -, ht, -, h'⟩ := hy
    rw [d.logNormHG_eq_fiberInf_logNormModAG]
    exact h₃ y τ' t ht h'
  have h₈ : d.base.logNormModAG g₀ ≤
      (C₂ * C₃ * (1 + C₄) + 1) * d.logNormHG (d.mkHG x) := by
    calc _ ≤ C₂ * d.logNormModAG y := hya ▸ h₂ a τ g₀ ha₁ ha₂
      _ ≤ C₂ * (C₃ * ((1 + C₄) * d.logNormHG (d.mkHG x))) := by
          gcongr; exact h₇.trans (by gcongr)
      _ ≤ _ := by nlinarith
  have h₉ := d.base.isLogNorm_logNormModAG.nonneg g₀
  have h₁₀ : d.xiHG C₀ (d.mkHG y) ≤ C₅ * d.xiHG C₀ (d.mkHG x) := e ▸ (h₅ y k hk).2
  calc _ ≤ C₁ * d.base.logNormModAG g₀ ^ D * d.xiHG C₀ (d.mkHG y) := h₁ y hy a g₀ τ ha₁ ha₂ hya
    _ ≤ C₁ * ((C₂ * C₃ * (1 + C₄) + 1) * d.logNormHG (d.mkHG x)) ^ D *
        (C₅ * d.xiHG C₀ (d.mkHG x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₉ h₈ D) hC₁.le) h₁₀
            (by rw [xiHG_mkHG]; exact relXi_nonneg _ _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- A function `h ↦ φ(u h v)`, `φ` left `A_G`-invariant, is `A_{G,H}`-invariant and its integral
over `H/A_{G,H}` is unchanged if `h` is replaced by `h₁ h h₂`. -/
theorem lintegralH_translate {φ : ↥d.G → ℝ≥0∞} (hφ : ∀ z ∈ d.AG, ∀ y, φ (z * y) = φ y)
    (u v : ↥d.G) (h₁ h₂ : ↥d.H) :
    d.lintegralH (fun h => φ (u * h₁ * h * (h₂ * v))) = d.lintegralH (fun h => φ (u * h * v)) := by
  have hL := lintegralH_mul_left (f := fun h : ↥d.H => φ (u * h * (h₂ * v)))
    (invariant_AGHinH hφ _ _) h₁
  have hR := lintegralH_mul_right (f := fun h : ↥d.H => φ (u * h * v))
    (invariant_AGHinH hφ _ _) h₂
  refine Eq.trans ?_ (hL.trans (Eq.trans ?_ hR)) <;>
  · refine congrArg d.lintegralH (funext fun h => congrArg φ ?_)
    rw [Subgroup.coe_mul]; group

theorem lintegralH_mono {f g : ↥d.H → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    d.lintegralH f ≤ d.lintegralH g := lintegral_mono fun _ => h _

variable (h : d.HasLIntegralHmodAGH) (h₀ : d.base.HasLIntegralHmodAGH)
include h h₀

/-- Thesis Prop. 8.4.1(v), for the lower integral. -/
theorem exists_lintegralH_conj_le (C₀ : Set ↥d.G) (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (IW : d.IwasawaDatum) :
    ∃ (D : ℕ) (C d' : ℝ), 0 < C ∧ 0 < d' ∧ ∀ x : ↥d.G,
      d.lintegralH (fun h => ENNReal.ofReal (IW.weight D (x⁻¹ * h * x))) ≤
        ENNReal.ofReal (C * d.xiHG C₀ (d.mkHG x) ^ 2 * d.logNormHG (d.mkHG x) ^ d') := by
  obtain ⟨n, l, b, hb, hf, h0⟩ := d.exists_isFrame_z00
  obtain ⟨FV₀, hFV₀⟩ := IsotropicFlag.exists_isFull d.base.QV
  obtain ⟨IW₀, -, -⟩ := exists_iwasawaDatum_of_isFull (d := d.base) IW.fullW hFV₀
  obtain ⟨K, D₁, C₁, hK, hC₁, h₁⟩ := exists_cone_decomposition C₀ hC₀ hC₀' IW₀ hb hf h0
  obtain ⟨D, C₂, hC₂, h₂⟩ := exists_lintegralH_conj_cone_le hb hf h0 h h₀ IW IW₀
  obtain ⟨C₃, hC₃, h₃⟩ := IW.exists_weight_mul_mul_le D hK.inv hK
  refine ⟨D, C₃ * C₂ * C₁ ^ 2, ((2 * D₁ + 1 : ℕ) : ℝ), by positivity, by positivity, fun x => ?_⟩
  obtain ⟨h', y, hy, k, hk, a, g₀, τ, ha₁, ha₂, hya, rfl, hle⟩ := h₁ x
  set x := (h' : ↥d.G) * y * k
  have hσ₁ : 1 ≤ d.logNormHG (d.mkHG x) :=
    d.isLogNorm_logNormG.one_le_fiberInf_of_surjective _ d.mkHG_surjective _
  have hξ₀ : 0 ≤ IW₀.xiHC g₀ := IW₀.toIwasawaDecomp.xi_nonneg _
  have e : d.lintegralH (fun h => ENNReal.ofReal
      (IW.weight D (y⁻¹ * (h'⁻¹ : ↥d.H) * h * (h' * y)))) =
      d.lintegralH (fun h => ENNReal.ofReal (IW.weight D (y⁻¹ * h * y))) :=
    lintegralH_translate (φ := fun z => ENNReal.ofReal (IW.weight D z))
      (fun z hz y => congrArg _ (IW.weight_mul_left D hz y)) _ _ _ _
  calc _ ≤ d.lintegralH (fun h => ENNReal.ofReal C₃ * ENNReal.ofReal
        (IW.weight D (y⁻¹ * (h'⁻¹ : ↥d.H) * h * (h' * y)))) := lintegralH_mono fun h => by
        rw [← ENNReal.ofReal_mul hC₃.le]
        refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (congrArg _ ?_))
          (h₃ _ (Set.inv_mem_inv.2 hk) _ hk _))
        simp only [x, Subgroup.coe_inv]
        group
    _ = ENNReal.ofReal C₃ * d.lintegralH (fun h => ENNReal.ofReal (IW.weight D (y⁻¹ * h * y))) := by
        rw [← e]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C₃ * ENNReal.ofReal _ :=
        mul_le_mul' le_rfl (h₂ y hy a g₀ τ ha₁ ha₂ hya)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hC₃.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ C₃ * (C₂ * (C₁ * d.logNormHG (d.mkHG x) ^ D₁ * d.xiHG C₀ (d.mkHG x)) ^ 2) := by
              gcongr
          _ = C₃ * C₂ * C₁ ^ 2 * d.xiHG C₀ (d.mkHG x) ^ 2 * d.logNormHG (d.mkHG x) ^ (2 * D₁) := by
              ring
          _ ≤ _ := by
              rw [Real.rpow_natCast]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hσ₁ (Nat.le_succ _))
                (by positivity)

/-- Thesis Prop. 8.4.1(vi), for the lower integral. -/
theorem exists_lintegralH_mul_le (C₀ : Set ↥d.G) (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (IW : d.IwasawaDatum) (k : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ x : ↥d.G,
      d.lintegralH (fun h => ENNReal.ofReal (IW.weight D (h * x))) ≤
        ENNReal.ofReal (C * d.xiHG C₀ (d.mkHG x) * (d.logNormHG (d.mkHG x) ^ k)⁻¹) := by
  obtain ⟨n, l, b, hb, hf, h0⟩ := d.exists_isFrame_z00
  obtain ⟨FV₀, hFV₀⟩ := IsotropicFlag.exists_isFull d.base.QV
  obtain ⟨IW₀, -, -⟩ := exists_iwasawaDatum_of_isFull (d := d.base) IW.fullW hFV₀
  obtain ⟨K, D₁, C₁, hK, hC₁, h₁⟩ := exists_cone_decomposition C₀ hC₀ hC₀' IW₀ hb hf h0
  obtain ⟨D, C₂, hC₂, h₂⟩ := exists_lintegralH_mul_cone_le hb hf h0 h h₀ IW IW₀
  obtain ⟨C₃, hC₃, h₃⟩ := IW.exists_weight_mul_mul_le D (isCompact_singleton (x := 1)) hK
  refine ⟨D + (k + D₁), C₃ * C₂ * C₁, by positivity, fun x => ?_⟩
  obtain ⟨h', y, hy, k', hk, a, g₀, τ, ha₁, ha₂, hya, rfl, hle⟩ := h₁ x
  set x := (h' : ↥d.G) * y * k'
  have hσ₁ : 1 ≤ d.logNormHG (d.mkHG x) :=
    d.isLogNorm_logNormG.one_le_fiberInf_of_surjective _ d.mkHG_surjective _
  have hσ₀ : 0 < d.logNormHG (d.mkHG x) := zero_lt_one.trans_le hσ₁
  set s := (d.logNormHG (d.mkHG x) ^ (k + D₁))⁻¹
  have hs : 0 ≤ s := by positivity
  -- `σ_{A_G\G}(h x) ≥ σ_{H\G}(x)`
  have hw : ∀ h : ↥d.H, IW.weight (D + (k + D₁)) (h * x) ≤ s * IW.weight D (h * x) := fun h => by
    have h4 : d.logNormHG (d.mkHG x) ≤ d.logNormModAG (h * x) := by
      rw [(d.mkHG_eq_mkHG_iff x (h * x)).2 ⟨h, h.2, 1, one_mem _, (mul_one _).symm⟩]
      exact d.logNormHG_mkHG_le_logNormModAG _
    have h5 : (d.logNormModAG (h * x) ^ (k + D₁))⁻¹ ≤ s :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hσ₀.le h4 _)
    calc _ = (d.logNormModAG (h * x) ^ (k + D₁))⁻¹ * IW.weight D (h * x) := by
          unfold IwasawaDatum.weight; rw [pow_add, mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (IW.weight_nonneg D _)
  have e : d.lintegralH (fun h => ENNReal.ofReal
      (IW.weight D (1 * (1 : ↥d.H) * h * (h' * y)))) =
      d.lintegralH (fun h => ENNReal.ofReal (IW.weight D (1 * h * y))) :=
    lintegralH_translate (φ := fun z => ENNReal.ofReal (IW.weight D z))
      (fun z hz y => congrArg _ (IW.weight_mul_left D hz y)) _ _ _ _
  simp only [Subgroup.coe_one, one_mul] at e
  calc _ ≤ d.lintegralH (fun h => ENNReal.ofReal (s * C₃) * ENNReal.ofReal
        (IW.weight D (h * (h' * y)))) := lintegralH_mono fun h => by
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
        refine ENNReal.ofReal_le_ofReal ((hw h).trans (mul_le_mul_of_nonneg_left ?_ hs))
        refine le_trans (le_of_eq (congrArg _ ?_)) (h₃ 1 rfl _ hk _)
        simp only [x]
        group
    _ = ENNReal.ofReal (s * C₃) * d.lintegralH (fun h => ENNReal.ofReal (IW.weight D (h * y))) := by
        rw [← e]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (s * C₃) * ENNReal.ofReal _ :=
        mul_le_mul' le_rfl (h₂ y hy a g₀ τ ha₁ ha₂ hya)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ s * C₃ * (C₂ * (C₁ * d.logNormHG (d.mkHG x) ^ D₁ * d.xiHG C₀ (d.mkHG x))) := by
              gcongr
          _ = _ := by
              simp only [s]
              rw [pow_add]
              field_simp

omit h h₀ in
/-- An `A_{G,H}`-invariant measurable function on `H` is measurable on `H/A_{G,H}`. -/
theorem measurable_out_of_invariant {f : ↥d.H → ℝ} (hf : Measurable f)
    (hfs : ∀ s ∈ d.AGHinH, ∀ h, f (s * h) = f h) :
    Measurable fun q : d.HmodAGH => f (Quotient.out q) := by
  have := d.isClosed_AGHinH
  exact measurable_comp_out_of_invariant d.AGHinH hf fun h s hs => by
    rw [Subgroup.mem_center_iff.1 (d.AGHinH_le_center hs) h, hfs s hs]

omit h h₀ in
private theorem integrable_and_integral_le {f : ↥d.H → ℝ} (hf : Measurable f)
    (hfs : ∀ s ∈ d.AGHinH, ∀ h, f (s * h) = f h) (hf0 : ∀ h, 0 ≤ f h) {M : ℝ} (hM : 0 ≤ M)
    (hle : d.lintegralH (fun h => ENNReal.ofReal (f h)) ≤ ENNReal.ofReal M) :
    Integrable (fun q : d.HmodAGH => f (Quotient.out q)) haar ∧
      ∫ q : d.HmodAGH, f (Quotient.out q) ∂haar ≤ M := by
  have hm := (measurable_out_of_invariant hf hfs).aestronglyMeasurable (μ := haar)
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => hf0 _)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => hf0 _) hm]
    exact ENNReal.toReal_le_of_le_ofReal hM hle

/-- **Thesis Prop. 8.4.1(v)** (BP, Prop. 6.7.1(v)): for suitable `D` and `d'`,
`∫_{H/A_{G,H}} Ξ^G(x⁻¹hx) σ(x⁻¹hx)^{-D} dh ≤ C Ξ^{H\G}(x)² σ_{H\G}(x)^{d'}`. -/
theorem prop_8_4_1_v (C₀ : Set ↥d.G) (hC₀ : IsCompact C₀) (hC₀' : (interior C₀).Nonempty)
    (IW : d.IwasawaDatum) :
    ∃ (D : ℕ) (C d' : ℝ), 0 < C ∧ 0 < d' ∧ ∀ x : ↥d.G,
      Integrable (fun q : d.HmodAGH => IW.xiHC (x⁻¹ * (Quotient.out q : ↥d.H) * x) *
        (d.logNormModAG (x⁻¹ * (Quotient.out q : ↥d.H) * x) ^ D)⁻¹) haar ∧
      ∫ q : d.HmodAGH, IW.xiHC (x⁻¹ * (Quotient.out q : ↥d.H) * x) *
        (d.logNormModAG (x⁻¹ * (Quotient.out q : ↥d.H) * x) ^ D)⁻¹ ∂haar ≤
        C * d.xiHG C₀ (d.mkHG x) ^ 2 * d.logNormHG (d.mkHG x) ^ d' := by
  obtain ⟨D, C, d', hC, hd', hle⟩ := exists_lintegralH_conj_le h h₀ C₀ hC₀ hC₀' IW
  refine ⟨D, C, d', hC, hd', fun x => integrable_and_integral_le
    (f := fun h : ↥d.H => IW.weight D (x⁻¹ * h * x)) ((IW.measurable_weight D).comp
      ((continuous_const.mul continuous_subtypeVal).mul continuous_const).measurable)
    (invariant_AGHinH (fun _ hz => IW.weight_mul_left D hz) _ _)
    (fun _ => IW.weight_nonneg D _) ?_ (hle x)⟩
  have : 0 ≤ d.logNormHG (d.mkHG x) := zero_le_one.trans
    (d.isLogNorm_logNormG.one_le_fiberInf_of_surjective _ d.mkHG_surjective _)
  positivity

/-- **Thesis Prop. 8.4.1(vi)** (BP, Prop. 6.7.1(vi)): for every `k` there is `D` with
`∫_{H/A_{G,H}} Ξ^G(hx) σ(hx)^{-D} dh ≤ C Ξ^{H\G}(x) σ_{H\G}(x)^{-k}`. -/
theorem prop_8_4_1_vi (C₀ : Set ↥d.G) (hC₀ : IsCompact C₀) (hC₀' : (interior C₀).Nonempty)
    (IW : d.IwasawaDatum) (k : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ x : ↥d.G,
      Integrable (fun q : d.HmodAGH => IW.xiHC ((Quotient.out q : ↥d.H) * x) *
        (d.logNormModAG ((Quotient.out q : ↥d.H) * x) ^ D)⁻¹) haar ∧
      ∫ q : d.HmodAGH, IW.xiHC ((Quotient.out q : ↥d.H) * x) *
        (d.logNormModAG ((Quotient.out q : ↥d.H) * x) ^ D)⁻¹ ∂haar ≤
        C * d.xiHG C₀ (d.mkHG x) * (d.logNormHG (d.mkHG x) ^ k)⁻¹ := by
  obtain ⟨D, C, hC, hle⟩ := exists_lintegralH_mul_le h h₀ C₀ hC₀ hC₀' IW k
  refine ⟨D, C, hC, fun x => integrable_and_integral_le
    (f := fun h : ↥d.H => IW.weight D (h * x)) ((IW.measurable_weight D).comp
      (continuous_subtypeVal.mul continuous_const).measurable)
    (fun s hs h => ?_) (fun _ => IW.weight_nonneg D _) ?_ (hle x)⟩
  · simpa only [one_mul] using
      invariant_AGHinH (φ := IW.weight D) (fun _ hz => IW.weight_mul_left D hz) 1 x s hs h
  · have h1 : 0 ≤ d.logNormHG (d.mkHG x) := zero_le_one.trans
      (d.isLogNorm_logNormG.one_le_fiberInf_of_surjective _ d.mkHG_surjective _)
    have h2 : 0 ≤ d.xiHG C₀ (d.mkHG x) := by rw [xiHG_mkHG]; exact relXi_nonneg _ _
    positivity

/-- **The bound for `K(f, x)`** (BP, proof of Thm 8.1.1(i)): if `|f| ≤ M Ξ^G σ_{A_G\G}^{-D}` then
`|K(f, x)| ≤ C M Ξ^{H\G}(x)² σ_{H\G}(x)^{d'}`; `f` need not be measurable. -/
theorem exists_norm_kernelK_le (ψ : NontrivialAddChar F) (C₀ : Set ↥d.G) (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (IW : d.IwasawaDatum) :
    ∃ (D : ℕ) (C d' : ℝ), 0 < C ∧ 0 < d' ∧ ∀ (f : ↥d.G → ℂ) (M : ℝ), 0 ≤ M →
      (∀ g, ‖f g‖ ≤ M * IW.xiHC g * (d.logNormModAG g ^ D)⁻¹) → ∀ x : ↥d.G,
        ‖kernelK d ψ f x‖ ≤
          C * M * d.xiHG C₀ (d.mkHG x) ^ 2 * d.logNormHG (d.mkHG x) ^ d' := by
  obtain ⟨D, C, d', hC, hd', hle⟩ := prop_8_4_1_v h h₀ C₀ hC₀ hC₀' IW
  refine ⟨D, C, d', hC, hd', fun f M hM hf x => ?_⟩
  obtain ⟨hint, hle⟩ := hle x
  calc _ ≤ ∫ q : d.HmodAGH, M * (IW.xiHC (x⁻¹ * (Quotient.out q : ↥d.H) * x) *
        (d.logNormModAG (x⁻¹ * (Quotient.out q : ↥d.H) * x) ^ D)⁻¹) ∂haar := by
        refine norm_integral_le_of_norm_le (hint.const_mul M) (.of_forall fun q => ?_)
        rw [kernelIntegrand, norm_mul, show ‖d.xi ψ.toAddChar _‖ = 1 from
          Circle.norm_coe _, mul_one,
          ← mul_assoc]
        exact hf _
    _ ≤ M * (C * d.xiHG C₀ (d.mkHG x) ^ 2 * d.logNormHG (d.mkHG x) ^ d') := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hle hM
    _ = _ := by ring

/-- **Thesis Thm 10.1.1(i)** (BP, Thm 8.1.1(i)): the statement of `kernelK_bound`, under the
hypothesis `HasLIntegralHmodAGH` for `(W, V)` and `(W, V₀)`. The seminorm is a multiple of
`schwartzSeminorm IW D`, the same for all `K'`. -/
theorem kernelK_bound_of_hasLIntegralHmodAGH (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (C₀ : Set ↥d.G) (hC₀ : IsCompact C₀) (hC₀' : (interior C₀).Nonempty) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) → IsCompact (K' : Set ↥d.G) →
      ∃ (C : ℝ) (n : ℕ), ∀ f ∈ d.HCSchwartzChi χ IW, IsBiInvariant K' f → ∀ x : ↥d.G,
        ‖kernelK d ψ f x‖ ≤
          C * d.schwartzSeminorm IW n f * d.xiHG C₀ (d.mkHG x) ^ 2 *
            d.logNormHG (d.mkHG x) ^ d₀ := by
  obtain ⟨D, C, d', -, hd', hle⟩ := exists_norm_kernelK_le h h₀ ψ C₀ hC₀ hC₀' IW
  refine ⟨d', hd', fun K' _ _ => ⟨C, D, fun f hf _ x => ?_⟩⟩
  have hb := ((d.mem_HCSchwartzChi_iff χ).1 hf).2.2 D
  have hs : ∀ g, ‖f g‖ * (IW.xiHC g)⁻¹ * d.logNormModAG g ^ D ≤ d.schwartzSeminorm IW D f :=
    fun g => le_ciSup hb g
  have hxi : ∀ g, 0 < IW.xiHC g := IW.toIwasawaDecomp.xi_pos
  have hσ := d.isLogNorm_logNormModAG.pos
  refine hle f _ ((by have := hxi 1; have := hσ 1; positivity : (0 : ℝ) ≤ _).trans (hs 1))
    (fun g => ?_) x
  have h1 := hxi g
  have h2 := hσ g
  have h3 := hs g
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_le_iff₀ h1]
  calc _ = ‖f g‖ * (IW.xiHC g)⁻¹ * d.logNormModAG g ^ D := by ring
    _ ≤ _ := h3

end GGPData

end GSpinGGP
