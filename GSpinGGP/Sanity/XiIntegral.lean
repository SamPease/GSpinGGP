/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.XiIntegral
import GSpinGGP.TraceFormula.CentralCharKer
import TauCeti.Topology.Algebra.AddChar

/-!
# Sanity checks for the weak Harish-Chandra–Schwartz space and the `ξ`-integral

* `xiIntegral_eq_integral_of_r_eq_zero`: in codimension one (`r = 0`, `ξ = 1`) the `ξ`-integral is
  the integral over `H(F)/A_{G,H}(F)`.
* `exists_xiIntegral_ne_zero`: for every GGP datum and every `χ` there is
  `f ∈ 𝒞^w(A_G(F)\G(F), χ⁻¹)` with `𝒫_{H,ξ}(f) ≠ 0`, namely the `χ⁻¹`-equivariant function supported
  on `A_G(F) K'` for a small compact open subgroup `K'`.  So neither the space nor the functional is
  zero.  No estimate is used.
-/

open MeasureTheory Topology Filter
open scoped Pointwise

noncomputable section

namespace GSpinGGP.Sanity

open GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}
  (ψ : NontrivialAddChar F)

/-- For `r = 0` the `ξ`-integral is the integral over `H(F)/A_{G,H}(F)`. -/
theorem xiIntegral_eq_integral_of_r_eq_zero (hr : d.r = 0) (f : ↥d.G → ℂ) :
    d.xiIntegral ψ f = ∫ q : d.HmodAGH, f (Quotient.out q : ↥d.H) ∂Measure.haar := by
  have : IsEmpty (Fin d.r) := by rw [hr]; infer_instance
  have hlam : ∀ h : ↥d.H, d.lam h = 0 := fun h => Finset.sum_of_isEmpty _
  refine (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun c hc => ?_)).limUnder_eq
  simp only [xiTrunc, xi, hlam, norm_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
  rw [show {q : d.HmodAGH | (0 : ℝ) ≤ c} = Set.univ from Set.eq_univ_of_forall fun _ => hc,
    Measure.restrict_univ]

variable (χ : CentralCharOn d)

/-- There is a compact open subgroup `K₁` of `G(F)` on which `χ` and `ξ` are trivial. -/
private theorem exists_subgroup_trivial : ∃ K₁ : Subgroup ↥d.G, IsOpen (K₁ : Set ↥d.G) ∧
    IsCompact (K₁ : Set ↥d.G) ∧ (∀ a : ↥d.AG, (a : ↥d.G) ∈ K₁ → χ.toHom a = 1) ∧
      ∀ h : ↥d.H, (h : ↥d.G) ∈ K₁ → d.xi ψ.toAddChar h = 1 := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨U, hU, hUχ⟩ := mem_nhds_subtype _ _ _ |>.1 χ.eventually_eq_one
  have hξ : ∀ᶠ h in 𝓝 (1 : ↥d.H), ψ.toAddChar (d.lam h) = 1 :=
    (d.continuous_lam.tendsto' 1 0 d.lam_one).eventually
      (AddChar.setOf_eq_one_mem_nhds_zero ψ.continuous)
  obtain ⟨U', hU', hUξ⟩ := mem_nhds_subtype _ _ _ |>.1 hξ
  obtain ⟨K₁, ho, hc, hsub⟩ := exists_compactOpenSubgroup_subset _ (inter_mem hU hU')
  exact ⟨K₁, ho, hc, fun a ha => hUχ (hsub ha).1, fun h hh => by
    rw [xi, show ψ.toAddChar (d.lam h) = 1 from hUξ (hsub hh).2, Circle.coe_one]⟩

/-- For a compact open subgroup `K'` such that `χ` is trivial on `A_G(F) ∩ K'`, the function
supported on `A_G(F) K'` with value `χ(a)⁻¹` at `a k` is in `𝒞^w(A_G(F)\G(F), χ⁻¹)`. -/
private theorem exists_weakSchwartzChi_on_AG_mul (IW : d.IwasawaDatum) {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G))
    (hK'χ : ∀ a : ↥d.AG, (a : ↥d.G) ∈ K' → χ.toHom a = 1) :
    ∃ f ∈ d.WeakSchwartzChi χ IW,
      (∀ (a : ↥d.AG) g, (a : ↥d.G)⁻¹ * g ∈ K' → f g = (((χ.toHom a)⁻¹ : Circle) : ℂ)) ∧
      ∀ g, (¬ ∃ a : ↥d.AG, (a : ↥d.G)⁻¹ * g ∈ K') → f g = 0 := by
  classical
  have hcent : ∀ (a : ↥d.AG) (y : ↥d.G), y * a = a * y :=
    fun a => Subgroup.mem_center_iff.1 (d.AG_le_center a.2)
  let f : ↥d.G → ℂ := fun g =>
    if h : ∃ a : ↥d.AG, (a : ↥d.G)⁻¹ * g ∈ K' then (((χ.toHom h.choose)⁻¹ : Circle) : ℂ) else 0
  -- its values are well defined because `χ` is trivial on `A_G(F) ∩ K'`
  have hf : ∀ (a : ↥d.AG) g, (a : ↥d.G)⁻¹ * g ∈ K' → f g = (((χ.toHom a)⁻¹ : Circle) : ℂ) := by
    intro a g hg
    have h : ∃ a : ↥d.AG, (a : ↥d.G)⁻¹ * g ∈ K' := ⟨a, hg⟩
    have h1 : χ.toHom (h.choose⁻¹ * a) = 1 := hK'χ _ (by
      have := K'.mul_mem h.choose_spec (K'.inv_mem hg)
      rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this)
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    simp only [f, dite_eq_left h, h1]
  have hf0 : ∀ g, (¬ ∃ a : ↥d.AG, (a : ↥d.G)⁻¹ * g ∈ K') → f g = 0 := fun g h => dite_eq_right h
  have hsupp : Function.support f ⊆ (d.AG : Set ↥d.G) * (K' : Set ↥d.G) := fun g hg => by
    obtain ⟨a, ha⟩ := not_not.1 fun h => hg (hf0 g h)
    exact ⟨a, a.2, _, ha, mul_inv_cancel_left _ _⟩
  -- bi-invariance under `K'` and equivariance under `A_G(F)`
  have hbi : IsBiInvariant K' f := by
    refine isBiInvariant_iff_mul_mul.2 fun k hk k' hk' g => ?_
    have hiff : ∀ a : ↥d.AG, (a : ↥d.G)⁻¹ * (k * g * k') ∈ K' ↔ (a : ↥d.G)⁻¹ * g ∈ K' := fun a => by
      have e : (a : ↥d.G)⁻¹ * (k * g * k') = k * ((a : ↥d.G)⁻¹ * g) * k' := by
        have := hcent a⁻¹ k
        rw [Subgroup.coe_inv] at this
        rw [← mul_assoc k, this]
        group
      rw [e, K'.mul_mem_cancel_right hk', K'.mul_mem_cancel_left hk]
    by_cases h : ∃ a : ↥d.AG, (a : ↥d.G)⁻¹ * g ∈ K'
    · obtain ⟨a, ha⟩ := h
      rw [hf a g ha, hf a _ ((hiff a).2 ha)]
    · rw [hf0 g h, hf0 _ (by simpa only [hiff] using h)]
  have hχ : IsChiEquivariant d χ f := by
    intro b g
    by_cases h : ∃ a : ↥d.AG, (a : ↥d.G)⁻¹ * g ∈ K'
    · obtain ⟨a, ha⟩ := h
      rw [hf a g ha, hf (b * a) (b * g) (by simpa [mul_assoc] using ha), map_mul, mul_inv,
        Circle.coe_mul]
    · rw [hf0 g h, hf0, mul_zero]
      rintro ⟨a, ha⟩
      exact h ⟨b⁻¹ * a, by simpa [mul_assoc] using ha⟩
  -- growth: `|f| ≤ 1`, and `Ξ^G` is bounded below on `A_G(F) K'`
  have hf1 : ∀ g, ‖f g‖ ≤ 1 := fun g => by
    by_cases h : ∃ a : ↥d.AG, (a : ↥d.G)⁻¹ * g ∈ K'
    · obtain ⟨a, ha⟩ := h
      rw [hf a g ha, Circle.norm_coe]
    · rw [hf0 g h, norm_zero]; exact zero_le_one
  have hmem : f ∈ d.WeakSchwartzChi χ IW := by
    obtain ⟨B, hB0, hB⟩ := IW.exists_xiHC_inv_le K' hK'c
    refine mem_weakSchwartzChi_of_isOpen hK'o hbi hχ (n := 0) (hasWeakGrowth_iff.2 ⟨B, fun g => ?_⟩)
    have hξ := IW.toIwasawaDecomp.xi_pos g
    rw [pow_zero, mul_one]
    by_cases hg : f g = 0
    · rw [hg, norm_zero]; exact mul_nonneg hB0 hξ.le
    · exact (hf1 g).trans ((inv_le_iff_one_le_mul₀ hξ).1 (hB g (hsupp hg)))
  exact ⟨f, hmem, hf, hf0⟩

/-- If `h = h₁ b` with `h₁ ∈ K₁ ∩ H(F)`, `b ∈ A_{G,H}(F)`, and `h ∈ a K₁` with `a ∈ A_G(F)`, then
`χ(a)⁻¹ ξ(h) = 1`. -/
private theorem chi_inv_mul_xi_eq_one {K₁ : Subgroup ↥d.G}
    (hK₁χ : ∀ a : ↥d.AG, (a : ↥d.G) ∈ K₁ → χ.toHom a = 1)
    (hK₁ξ : ∀ h : ↥d.H, (h : ↥d.G) ∈ K₁ → d.xi ψ.toAddChar h = 1) {h h₁ : ↥d.H}
    (hh₁ : (h₁ : ↥d.G) ∈ K₁) (hb : h₁⁻¹ * h ∈ d.AGHinH) {a : ↥d.AG}
    (ha : (a : ↥d.G)⁻¹ * h ∈ K₁) :
    (((χ.toHom a)⁻¹ : Circle) : ℂ) * d.xi ψ.toAddChar h = 1 := by
  have hb' := Subgroup.mem_subgroupOf.1 hb
  have hξ : d.xi ψ.toAddChar h = 1 := by
    rw [show h = h₁ * (h₁⁻¹ * h) by group, d.xi_mul, hK₁ξ h₁ hh₁,
      d.xi_eq_one_of_mem_AGH' _ _ hb', one_mul]
  let b : ↥d.AG := ⟨((h₁⁻¹ * h : ↥d.H) : ↥d.G), d.AGH_le_AG hb'⟩
  have hab : χ.toHom (a * b⁻¹) = 1 := hK₁χ _ (by
    have e : ((a * b⁻¹ : ↥d.AG) : ↥d.G) = ((a : ↥d.G)⁻¹ * h)⁻¹ * h₁ := by
      simp only [b, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]
      rw [← mul_assoc, Subgroup.mem_center_iff.1 (d.AG_le_center a.2) (h : ↥d.G)⁻¹]
    rw [e]
    exact K₁.mul_mem (K₁.inv_mem ha) hh₁)
  rw [map_mul, map_inv, χ.trivial_AGH _ hb', inv_one, mul_one] at hab
  rw [hab, hξ, inv_one, Circle.coe_one, one_mul]

/-- **The `ξ`-integral is not zero**, for every GGP datum and every `χ`. -/
theorem exists_xiIntegral_ne_zero (IW : d.IwasawaDatum) :
    ∃ f ∈ d.WeakSchwartzChi χ IW, d.xiIntegral ψ f ≠ 0 := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have hcent : ∀ (a : ↥d.AG) (y : ↥d.G), y * a = a * y :=
    fun a => Subgroup.mem_center_iff.1 (d.AG_le_center a.2)
  obtain ⟨K₁, hK₁o, hK₁c, hK₁χ, hK₁ξ⟩ := exists_subgroup_trivial ψ χ
  -- `K' ⊆ K₁` such that `H ∩ A_G K' ⊆ (H ∩ K₁) A_{G,H}`
  let L : Set d.HmodAGH := QuotientGroup.mk '' (Subtype.val ⁻¹' (K₁ : Set ↥d.G))
  have hLc : IsCompact L := (d.isClosed_H_in_G.isClosedEmbedding_subtypeVal.isCompact_preimage
    hK₁c).image QuotientGroup.continuous_mk
  have hLo : IsOpen L := QuotientGroup.isOpenMap_coe _ (hK₁o.preimage continuous_subtypeVal)
  have hL1 : L ∈ 𝓝 (1 : d.HmodAGH) := hLo.mem_nhds ⟨1, K₁.one_mem, rfl⟩
  rw [d.isClosedEmbedding_toGmodAG.isEmbedding.nhds_eq_comap, mem_comap, map_one] at hL1
  obtain ⟨V, hV, hVL⟩ := hL1
  obtain ⟨K', hK'o, hK'c, hK'⟩ := exists_compactOpenSubgroup_subset _
    (inter_mem (hK₁o.mem_nhds K₁.one_mem)
      ((QuotientGroup.continuous_mk (N := d.AG)).tendsto' 1 1 rfl hV))
  obtain ⟨f, hmem, hf, hf0⟩ := exists_weakSchwartzChi_on_AG_mul χ IW hK'o hK'c
    fun a ha => hK₁χ a (hK' ha).1
  refine ⟨f, hmem, ?_⟩
  -- on `H(F)/A_{G,H}(F)` the function `f ξ` is the indicator of an open set with compact closure
  let E : Set d.HmodAGH := d.toGmodAG ⁻¹' (QuotientGroup.mk '' (K' : Set ↥d.G))
  have hEo : IsOpen E := (QuotientGroup.isOpenMap_coe _ hK'o).preimage d.continuous_toGmodAG
  have hEL : E ⊆ L := fun q ⟨k, hk, hkq⟩ => hVL (by
    rw [Set.mem_preimage, ← hkq]; exact (hK' hk).2)
  have hval : (fun q : d.HmodAGH => f (Quotient.out q : ↥d.H) *
      d.xi ψ.toAddChar (Quotient.out q)) = E.indicator fun _ => 1 := by
    funext q
    have hq : d.toGmodAG q = QuotientGroup.mk ((Quotient.out q : ↥d.H) : ↥d.G) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      exact d.toGmodAG_mk _
    set h : ↥d.H := Quotient.out q
    by_cases hqE : q ∈ E
    · rw [Set.indicator_of_mem hqE]
      obtain ⟨h₁, hh₁, hh₁q⟩ := hEL hqE
      obtain ⟨k, hk, hkq⟩ := hqE
      have hb : h₁⁻¹ * h ∈ d.AGHinH :=
        QuotientGroup.eq.1 (hh₁q.trans (QuotientGroup.out_eq' q).symm)
      let a : ↥d.AG := ⟨k⁻¹ * h, QuotientGroup.eq.1 (hkq.trans hq)⟩
      have hak : (a : ↥d.G)⁻¹ * h = k := by
        rw [inv_mul_eq_iff_eq_mul, ← hcent a k]; exact (mul_inv_cancel_left _ _).symm
      rw [hf a h (hak ▸ hk)]
      exact chi_inv_mul_xi_eq_one ψ χ hK₁χ hK₁ξ hh₁ hb (hak ▸ (hK' hk).1)
    · rw [Set.indicator_of_notMem hqE, hf0, zero_mul]
      rintro ⟨a, ha⟩
      refine hqE ⟨_, ha, ?_⟩
      rw [hq, QuotientGroup.eq]
      have : ((a : ↥d.G)⁻¹ * h)⁻¹ * h = a := by
        rw [mul_inv_rev, inv_inv, mul_assoc, ← hcent a, inv_mul_cancel_left]
      rw [this]; exact a.2
  have hEfin : (Measure.haar : Measure d.HmodAGH) E ≠ ⊤ :=
    ((measure_mono hEL).trans_lt hLc.measure_lt_top).ne
  have hEpos : (Measure.haar : Measure d.HmodAGH) E ≠ 0 :=
    (hEo.measure_pos _ ⟨1, by
      rw [Set.mem_preimage, map_one]; exact ⟨1, K'.one_mem, rfl⟩⟩).ne'
  rw [d.xiIntegral_eq_integral ψ (by
    rw [hval]
    exact (integrable_indicator_iff hEo.measurableSet).2 (integrableOn_const hEfin)), hval,
    integral_indicator_const _ hEo.measurableSet, Complex.real_smul, mul_one]
  exact Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos hEpos hEfin).ne'

end GSpinGGP.Sanity
