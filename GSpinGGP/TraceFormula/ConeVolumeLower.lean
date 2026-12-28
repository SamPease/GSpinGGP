/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ConeFibre
import GSpinGGP.TraceFormula.ConeVolume
import GSpinGGP.TraceFormula.XiDiagonal

/-!
# The upper bound for `Ξ^{H\G}` on the cone

For `x = a g₀` in the cone of the weak Cartan decomposition, `a ∈ A(F)` and `g₀ ∈ G₀(F)`:

* `exists_modularCharacter_le_relVol`: `δ_{P̄₁}(x) ≤ c vol_{H\G}(x C)`, `P̄₁` being the minimal
  parabolic subgroup of `G` of the frame of the cone.
* `prop_8_4_1_ii_a_upper`: `Ξ^{H\G}(x) ≤ C Ξ^{G₀}(g₀) δ_P(a)^{1/2}`.
* `prop_8_4_1_ii_a`: both bounds of BP, Prop. 6.7.1(ii)(a), Astérisque 418, p. 147 (Thesis
  Prop. 8.4.1(ii)).

The volume is estimated on `B x D ⊆ H x D`, `B ⊆ H` and `D ⊆ P̄₁` compact neighbourhoods of `1`. The
integration formula on the open set `H P̄₁` gives `δ_{P̄₁}(x) ≪ vol_G(B x D)`, and the fibres of
`B x D → H\G` are bounded, by `exists_mul_scalar_mem_of_conj_mem`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure QuadraticMap Topology
open scoped ENNReal Topology Pointwise

namespace GSpinGGP

namespace GGPData

open WeakCartan

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- `x⁻¹ v x = g₀⁻¹ v g₀` for `x = a g₀` and `v ∈ G₀(F)`. -/
theorem conj_baseToG_eq {x a : ↥d.G} {g₀ : ↥d.base.G} {τ : Fin d.r → Fˣ} (ha₁ : (d.Pbar a).1 = 1)
    (ha₂ : ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ) (hxa : x = a * d.baseToG g₀)
    (v : ↥d.base.G) : x⁻¹ * d.baseToG v * x = d.baseToG (g₀⁻¹ * v * g₀) := by
  rw [hxa, map_mul, map_mul, map_inv, mul_inv_rev]
  calc _ = (d.baseToG g₀)⁻¹ * a⁻¹ * (d.baseToG v * a) * d.baseToG g₀ := by group
    _ = _ := by rw [← (commute_baseToG ha₁ ha₂ v).eq]; group

private theorem coe_modularCharacter_inv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {P : Subgroup G} [LocallyCompactSpace ↥P] {g : G} (hP : g ∈ P)
    (hP' : g⁻¹ ∈ P) : (modularCharacter (⟨g⁻¹, hP'⟩ : ↥P) : ℝ) =
      (modularCharacter (⟨g, hP⟩ : ↥P) : ℝ)⁻¹ :=
  (congrArg ((↑) : NNReal → ℝ) (map_inv modularCharacter (⟨g, hP⟩ : ↥P))).trans
    (NNReal.coe_inv _)

/-- `δ_{P₀}(g)^{-1/2} ≤ c Ξ^G(g)` if `g⁻¹` lies in the closed positive chamber. -/
private theorem exists_sqrt_modularCharacter_inv_le_xiHC (L : d.FlagLeviDatum) (hLW : L.FW.IsFull)
    (hLV : L.FV.IsFull) (IW : d.IwasawaDatum) [LocallyCompactSpace ↥L.P] :
    ∃ c : ℝ, 0 < c ∧ ∀ (g : ↥d.G) (hM : g⁻¹ ∈ L.M) (hP : g ∈ L.P), L.InChamber ⟨g⁻¹, hM⟩ →
      Real.sqrt (modularCharacter (⟨g, hP⟩ : ↥L.P) : ℝ)⁻¹ ≤ c * IW.xiHC g := by
  obtain ⟨c, hc, h⟩ := FlagLeviDatum.exists_sqrt_modularCharacter_le_xiHC d L hLW hLV IW
  refine ⟨c⁻¹, inv_pos.2 hc, fun g hM hP hch => ?_⟩
  rw [le_inv_mul_iff₀ hc]
  have e1 : IW.xiHC g⁻¹ = IW.xiHC g := IW.toIwasawaDecomp.xi_inv _
  exact (congrArg (fun r : ℝ => c * Real.sqrt r)
    (coe_modularCharacter_inv hP (L.isLevi.le hM)).symm).trans_le ((h ⟨g⁻¹, hM⟩ hch).trans_eq e1)

/-- `x ≤ s (y t)` and `y ≤ c z` give `x ≤ (s c + 1) (z t)`. -/
private theorem le_add_one_mul {x y z s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (h : x ≤ s * (y * t)) (h' : y ≤ c * z) : x ≤ (s * c + 1) * (z * t) :=
  calc x ≤ s * (c * z * t) :=
        h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' ht) hs)
    _ ≤ s * (c * z * t) + z * t := le_add_of_nonneg_right (mul_nonneg hz ht)
    _ = _ := by ring

section Cone

variable {n l : ℕ} {b : Module.Basis (Fin n) F d.V0} (hb : IsOrthoBasis d.Q0 b)
  (hf : IsFrame d.Q0 b (d.Q0 d.z00) l) (h0 : ∀ h, b ⟨0, h⟩ = d.z00)

local notation "P₁" => jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0)

/-- If `h x D ∩ x D A_G ≠ ∅` with `h ∈ H` and `D ⊆ P̄₁`, then `h ∈ H₀`. -/
private theorem eq_baseToG_diag_of_mul_eq {x h y y' z : ↥d.G} (hx : x ∈ P₁) (hh : h ∈ d.H)
    (hy : y ∈ P₁) (hy' : y' ∈ P₁) (hz : z ∈ d.AG) (e : h * (x * y) = x * y' * z) :
    h = d.baseToG (d.base.diag (d.fst h)) := by
  have hP : h ∈ P₁ := by
    rw [eq_mul_inv_of_mul_eq e]
    exact mul_mem (mul_mem (mul_mem hx hy') (d.AG_le_whittB _ _ hz)) (inv_mem (mul_mem hx hy))
  rw [d.baseToG_diag]
  exact eq_diag_of_mul_mem_flagLeviZ _ _ hh (inv_mem hP)
    (by rw [mul_inv_cancel]; exact one_mem _)

/-- **`vol_G(B x D) ≤ c vol_{G/A_G}(B x D)`** on the cone, for a small compact neighbourhood `B` of
`1` in `H`. -/
private theorem exists_haar_le_haar_mk {D : Set ↥d.G} (hD : IsCompact D) (hDP : D ⊆ P₁) :
    ∃ B : Set ↥d.H, IsCompact B ∧ B ∈ 𝓝 1 ∧ ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ x ∈ d.cone hb hf,
      ∀ (a : ↥d.G) (g₀ : ↥d.base.G) (τ : Fin d.r → Fˣ), (d.Pbar a).1 = 1 →
      ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ → x = a * d.baseToG g₀ → x ∈ P₁ →
        (haar : Measure ↥d.G) ((Subtype.val '' B) * ((x * ·) '' D)) ≤
          c * (haar : Measure d.GmodAG)
            (QuotientGroup.mk '' ((Subtype.val '' B) * ((x * ·) '' D))) := by
  have := d.isClosed_H_in_G.locallyCompactSpace
  obtain ⟨V₀, hV₀, D₀, hD₀, -, h₂⟩ := exists_conj_mem_of_mem_cone hb hf h0
  -- `B` with `diag(W-component of B⁻¹ B) ⊆ V₀`
  have hcont : Continuous fun s : ↥d.H => d.base.diag (d.fst s) :=
    (continuous_diag d.base).comp (d.continuous_fst.comp continuous_subtypeVal)
  obtain ⟨U, hU, hUV⟩ := exists_nhds_split_inv (hcont.continuousAt.preimage_mem_nhds
    (x := (1 : ↥d.H)) (t := V₀) (by simpa using hV₀))
  obtain ⟨S, hS, hSU, hSc⟩ := local_compact_nhds hU
  refine ⟨S⁻¹, hSc.inv, inv_mem_nhds_one _ hS, ?_⟩
  set Z : Set ↥d.AG := Subtype.val ⁻¹' (D⁻¹ * (d.baseToG '' D₀) * D)
  have hZ : IsCompact Z := d.isClosed_AG.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((hD.inv.mul (hD₀.image d.isClosedEmbedding_baseToG.continuous)).mul hD)
  obtain ⟨c, hc, h⟩ := exists_haar_le_haar_image_mk d.AG d.isClosed_AG d.AG_le_center hZ
  refine ⟨c, hc, fun x hx a g₀ τ ha₁ ha₂ hxa hxP => h _ ((hSc.inv.image continuous_subtypeVal).mul
    (hD.image (continuous_const.mul continuous_id))) ?_⟩
  rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ z ⟨_, ⟨s', hs', rfl⟩, _, ⟨y', hy', rfl⟩, e⟩
  -- `s' x y' = s x y z`, so `s'⁻¹ s = v ∈ G₀` and `z = y⁻¹ (x⁻¹ v x)⁻¹ y'`
  have e : (s' : ↥d.G) * (x * y') = s * (x * y) * z := e
  have e1 : ((s⁻¹ * s' : ↥d.H) : ↥d.G) * (x * y') = x * y * z := by
    change (s : ↥d.G)⁻¹ * s' * (x * y') = _
    rw [mul_assoc, e]; group
  have e2 := eq_baseToG_diag_of_mul_eq hb hf h0 hxP (s⁻¹ * s').2 (hDP hy') (hDP hy) z.2 e1
  have hv : d.base.diag (d.fst (s⁻¹ * s' : ↥d.H)) ∈ V₀ := by
    have := hUV _ (hSU hs) _ (hSU hs')
    rwa [div_eq_mul_inv, inv_inv] at this
  have hvP : d.base.diag (d.fst (s⁻¹ * s' : ↥d.H)) ∈
      baseP (isHypFrame_coneV hb hf) (coneFW hb hf h0) := by
    refine (baseToG_mem_jointP_iff _ _ _).1 (e2 ▸ ?_)
    rw [eq_mul_inv_of_mul_eq e1]
    exact mul_mem (mul_mem (mul_mem hxP (hDP hy)) (d.AG_le_whittB _ _ z.2))
      (inv_mem (mul_mem hxP (hDP hy')))
  refine ⟨_, ⟨y⁻¹, Set.inv_mem_inv.2 hy, _, ⟨_, h₂ x hx a g₀ τ ha₁ ha₂ hxa _ hvP hv, rfl⟩, rfl⟩,
    y', hy', ?_⟩
  change y⁻¹ * d.baseToG _ * y' = z
  rw [← conj_baseToG_eq ha₁ ha₂ hxa, ← e2, eq_mul_inv_of_mul_eq e1]
  group

/-- **`vol_{G/A_G}(B x D) ≤ c vol_{H\G}(x D)`** on the cone, for `B ⊆ H` and `D ⊆ P̄₁` compact. -/
private theorem exists_measGmodAG_le_relVol {D : Set ↥d.G} (hD : IsCompact D) (hDP : D ⊆ P₁)
    {B : Set ↥d.H} (hB : IsCompact B) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ x ∈ d.cone hb hf,
      ∀ (a : ↥d.G) (g₀ : ↥d.base.G) (τ : Fin d.r → Fˣ), (d.Pbar a).1 = 1 →
      ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ → x = a * d.baseToG g₀ → x ∈ P₁ →
        d.measGmodAG (QuotientGroup.mk '' ((Subtype.val '' B) * ((x * ·) '' D))) ≤
          c * relVol d.mkHG d.weilMeasureHG D x := by
  have := d.isMulRightInvariant_haar_HmodAGH
  obtain ⟨E, hE, h⟩ := exists_mul_scalar_mem_of_conj_mem hb hf h0
    (d.isClosedEmbedding_baseToG.isCompact_preimage (hD.mul hD.inv))
  set A : Set d.HmodAGH := QuotientGroup.mk '' (B * (d.diagToH '' E))
  have hA : IsCompact A := (hB.mul (hE.image ((continuous_diag d).subtype_mk _))).image
    QuotientGroup.continuous_mk
  refine ⟨haar A, hA.measure_ne_top, fun x hx a g₀ τ ha₁ ha₂ hxa hxP => ?_⟩
  have hY : IsCompact ((x * ·) '' D) := hD.image (continuous_const.mul continuous_id)
  have hπ : Continuous (CosetSpace.mk d.toGmodAG) :=
    (CosetSpace.isOpenQuotientMap_mk d.toGmodAG).continuous
  rw [relVol, image_mkHG]
  refine d.weilMeasureHG_spec.measure_le_mul_measure_image d.isClosedEmbedding_toGmodAG
    (((hB.image continuous_subtypeVal).mul hY).image QuotientGroup.continuous_mk).measurableSet
    ((hY.image QuotientGroup.continuous_mk).image hπ).measurableSet ?_ ?_
  · rintro _ ⟨_, ⟨_, ⟨s, -, rfl⟩, y, hy, rfl⟩, rfl⟩
    refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
    exact (d.mkHG_eq_mkHG_iff _ _).2 ⟨s, s.2, 1, one_mem _, (mul_one _).symm⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ q ⟨_, ⟨_, ⟨s, hs, rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩, e⟩
    induction q using QuotientGroup.induction_on with
    | H u =>
    -- `u x y = s x y' z`, so `s⁻¹ u = v ∈ H₀` and `x⁻¹ v x = y' y⁻¹ z`
    obtain ⟨z, hz, e⟩ : ∃ z ∈ d.AG, (u : ↥d.G) * (x * y) = s * (x * y') * z :=
      ⟨_, QuotientGroup.eq.1 e, (mul_inv_cancel_left _ _).symm⟩
    have e1 : ((s⁻¹ * u : ↥d.H) : ↥d.G) * (x * y) = x * y' * z := by
      change (s : ↥d.G)⁻¹ * u * (x * y) = _
      rw [mul_assoc, e]; group
    have e2 := eq_baseToG_diag_of_mul_eq hb hf h0 hxP (s⁻¹ * u).2 (hDP hy) (hDP hy') hz e1
    obtain ⟨z₀, -, rfl⟩ := d.exists_baseToG_eq_of_mem_AG hz
    set w := d.fst (s⁻¹ * u : ↥d.H)
    have hzc : ∀ g, d.baseToG z₀ * g = g * d.baseToG z₀ := fun g =>
      (Subgroup.mem_center_iff.1 (d.AG_le_center hz) g).symm
    have e3 : d.baseToG (g₀⁻¹ * d.base.diag w * g₀ * z₀⁻¹) = y' * y⁻¹ := by
      rw [map_mul, ← conj_baseToG_eq ha₁ ha₂ hxa, ← e2, eq_mul_inv_of_mul_eq e1, map_inv,
        mul_inv_eq_iff_eq_mul]
      calc _ = y' * (d.baseToG z₀ * y⁻¹) := by group
        _ = _ := by rw [hzc]; group
    obtain ⟨c, hc⟩ := h x hx a g₀ τ ha₁ ha₂ hxa w (g₀⁻¹ * d.base.diag w * g₀ * z₀⁻¹)
      (Set.mem_preimage.2 (e3 ▸ Set.mul_mem_mul hy' (Set.inv_mem_inv.2 hy))) z₀ hz
      (inv_mul_cancel_right _ _).symm
    refine ⟨s * d.diagToH (scalarGSpin d.QW c * w), Set.mul_mem_mul hs ⟨_, hc, rfl⟩, ?_⟩
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ⟨c⁻¹, ?_⟩)
    have e4 : (u : ↥d.G) = s * d.diag w := by
      rw [← d.baseToG_diag, ← e2]
      change (u : ↥d.G) = s * ((s : ↥d.G)⁻¹ * u)
      group
    change d.diag (scalarGSpin d.QW c⁻¹) = (s * d.diag (scalarGSpin d.QW c * w) : ↥d.G)⁻¹ * u
    have e5 : scalarGSpin d.QW c * w = w * scalarGSpin d.QW c :=
      (Subgroup.mem_center_iff.1 (scalarGSpin_mem_center d.QW c) w).symm
    rw [e4, e5, map_mul, map_inv, map_inv]
    group

/-- **`δ_{P̄₁}(x) ≤ c vol_{H\G}(x C)`** on the cone. -/
theorem exists_modularCharacter_le_relVol {C : Set ↥d.G} (hC : (interior C).Nonempty)
    [LocallyCompactSpace ↥(P₁)] :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ x ∈ d.cone hb hf, ∀ (a : ↥d.G) (g₀ : ↥d.base.G) (τ : Fin d.r → Fˣ),
      (d.Pbar a).1 = 1 → ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ → x = a * d.baseToG g₀ →
      ∀ hx : x ∈ P₁, (modularCharacter (⟨x, hx⟩ : ↥(P₁)) : ℝ≥0∞) ≤
        c * relVol d.mkHG d.weilMeasureHG C x := by
  have := d.isMulRightInvariant_haar_H
  have hPc : IsClosed ((P₁ : Subgroup ↥d.G) : Set ↥d.G) := d.isClosed_whittB _ _
  have := (d.isClosed_H_in_G.inter hPc).locallyCompactSpace
  have := d.isClosed_H_in_G.locallyCompactSpace
  obtain ⟨D, hD, hD1⟩ := exists_compact_mem_nhds (1 : ↥(P₁))
  have hDG : IsCompact (Subtype.val '' D : Set ↥d.G) := hD.image continuous_subtypeVal
  have hDP : (Subtype.val '' D : Set ↥d.G) ⊆ P₁ := by rintro _ ⟨y, -, rfl⟩; exact y.2
  obtain ⟨B, hB, hB1, c₂, hc₂, h₂⟩ := exists_haar_le_haar_mk hb hf h0 hDG hDP
  obtain ⟨c₃, hc₃, h₃⟩ := exists_measGmodAG_le_relVol hb hf h0 hDG hDP hB
  obtain ⟨c₁, hc₁, h₁⟩ := exists_modularCharacter_le_haar_mul_mul P₁ d.H hPc d.isClosed_H_in_G
    (isOpen_H_mul_jointP hb hf h0) hB (measure_pos_of_mem_nhds _ hB1).ne' hD
    (measure_pos_of_mem_nhds _ (inv_mem_nhds_one _ hD1)).ne'
  obtain ⟨n, -, h₄⟩ := d.isInvariantQuotient_mkHG.exists_relVol_le hDG hC
  refine ⟨c₁ * (c₂ * (d.dcScaleAG⁻¹ * (c₃ * n))), ENNReal.mul_ne_top hc₁ (ENNReal.mul_ne_top hc₂
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 d.dcScaleAG_ne_zero)
      (ENNReal.mul_ne_top hc₃ (ENNReal.natCast_ne_top n)))),
    fun x hx a g₀ τ ha₁ ha₂ hxa hxP => ?_⟩
  set Y : Set d.GmodAG := QuotientGroup.mk '' ((Subtype.val '' B) * ((x * ·) '' (Subtype.val '' D)))
  have h₅ : haar Y ≤ d.dcScaleAG⁻¹ * d.measGmodAG Y := by
    rw [measGmodAG, smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel d.dcScaleAG_ne_zero d.dcScaleAG_ne_top, one_mul]
  calc _ ≤ c₁ * haar ((Subtype.val '' B) * ((x * ·) '' (Subtype.val '' D))) := h₁ ⟨x, hxP⟩
    _ ≤ c₁ * (c₂ * haar Y) := mul_le_mul' le_rfl (h₂ x hx a g₀ τ ha₁ ha₂ hxa hxP)
    _ ≤ c₁ * (c₂ * (d.dcScaleAG⁻¹ * (c₃ * (n * relVol d.mkHG d.weilMeasureHG C x)))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (h₅.trans (mul_le_mul' le_rfl
          ((h₃ x hx a g₀ τ ha₁ ha₂ hxa hxP).trans (mul_le_mul' le_rfl (h₄ x))))))
    _ = _ := by ring

/-- `Ξ^{H\G}(x) ≤ √c δ₀^{-1/2} δ^{1/2}` if `δ₀ δ⁻¹ ≤ c vol_{H\G}(x C)`. -/
private theorem xiHG_le_mul_sqrt {C : Set ↥d.G} {x : ↥d.G} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {δ δ₀ : NNReal} (hδ : 0 < δ) (hδ₀ : 0 < δ₀)
    (h : ((δ₀ * δ⁻¹ : NNReal) : ℝ≥0∞) ≤ c * relVol d.mkHG d.weilMeasureHG C x) :
    d.xiHG C (d.mkHG x) ≤ Real.sqrt c.toReal * (Real.sqrt (δ₀ : ℝ)⁻¹ * Real.sqrt δ) := by
  have hξ : 0 ≤ d.xiHG C (d.mkHG x) := by rw [xiHG_mkHG]; exact relXi_nonneg _ _
  have hδ' : (0 : ℝ) < δ := hδ
  have hδ₀' : (0 : ℝ) < δ₀ := hδ₀
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul ENNReal.toReal_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [xiHG_mkHG, relXi_sq, ENNReal.toReal_inv]
  rcases eq_or_ne (relVol d.mkHG d.weilMeasureHG C x) ⊤ with hv | hv
  · rw [hv, ENNReal.toReal_top, inv_zero]; positivity
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hc hv) h
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_inv] at h'
  set v := (relVol d.mkHG d.weilMeasureHG C x).toReal
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have h1 : 0 < c.toReal * v := lt_of_lt_of_le (by positivity) h'
  have hv1 : 0 < v := pos_of_mul_pos_right h1 ENNReal.toReal_nonneg
  rw [inv_le_iff_one_le_mul₀ hv1]
  calc 1 = (δ₀ : ℝ)⁻¹ * δ * (δ₀ * (δ : ℝ)⁻¹) := by field_simp
    _ ≤ (δ₀ : ℝ)⁻¹ * δ * (c.toReal * v) := by gcongr
    _ = _ := by ring

include h0 in
/-- **BP, Prop. 6.7.1(ii)(a)**, Astérisque 418, p. 147 (Thesis Prop. 8.4.1(ii)), the upper bound for
`Ξ^{H\G}`: for `x = a g₀` in the cone, `Ξ^{H\G}(x) ≤ C Ξ^{G₀}(g₀) δ_P(a)^{1/2}`. -/
theorem prop_8_4_1_ii_a_upper (C₀ : Set ↥d.G) (hC₀' : (interior C₀).Nonempty)
    (IW₀ : d.base.IwasawaDatum) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ d.cone hb hf, ∀ (a : ↥d.flagLeviZ.M) (g₀ : ↥d.base.G)
      (τ : Fin d.r → Fˣ), (d.Pbar (a : ↥d.G)).1 = 1 →
      ((d.Pbar (a : ↥d.G)).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ → x = a * d.baseToG g₀ →
      d.xiHG C₀ (d.mkHG x) ≤ C * (IW₀.xiHC g₀ * Real.sqrt (modularCharacter
          (⟨(a : ↥d.G), d.flagLeviZ.isLevi.le a.2⟩ : ↥d.flagLeviZ.P) : ℝ)) := by
  have : LocallyCompactSpace ↥(P₁) := (d.isClosed_whittB _ _).locallyCompactSpace
  have : LocallyCompactSpace ↥(baseP (isHypFrame_coneV hb hf) (coneFW hb hf h0)) :=
    (d.base.isClosed_whittB _ _).locallyCompactSpace
  have : LocallyCompactSpace ↥(coneLevi hb hf h0).P := this
  have : SecondCountableTopology ↥d.base.G := secondCountableTopology_G_localField d.base
  obtain ⟨c₁, hc₁, h₁⟩ := exists_sqrt_modularCharacter_inv_le_xiHC (coneLevi hb hf h0)
    (isFull_coneLevi_FW hb hf h0) (isFull_coneLevi_FV hb hf h0) IW₀
  obtain ⟨c, hc, h₂⟩ := exists_modularCharacter_le_relVol hb hf h0 hC₀'
  refine ⟨Real.sqrt c.toReal * c₁ + 1, by positivity, fun x hx a g₀ τ ha₁ ha₂ hxa => ?_⟩
  obtain ⟨hg, hch⟩ := inChamber_of_mem_cone h0 hx ha₁ ha₂ hxa
  have hg₀ : g₀ ∈ baseP (isHypFrame_coneV hb hf) (coneFW hb hf h0) :=
    inv_mem_iff.1 ((coneLevi hb hf h0).isLevi.le hg)
  have hxP : a * d.baseToG g₀ ∈ P₁ :=
    mul_mem (mem_jointP_of_torusZ ha₁ ha₂ _ _) ((baseToG_mem_jointP_iff _ _ _).2 hg₀)
  subst hxa
  have h₃ := (congrArg ((↑) : NNReal → ℝ≥0∞) (modularCharacter_jointP _ (isFull_coneFW hb hf h0)
    (anisotropic_pairCompl hb hf) ha₁ ha₂ a.2 hg₀ hxP)).symm.trans_le
      (h₂ _ hx a g₀ τ ha₁ ha₂ rfl hxP)
  have h₄ := xiHG_le_mul_sqrt hc (modularCharacterFun_pos _) (modularCharacterFun_pos _) h₃
  exact le_add_one_mul (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (IW₀.toIwasawaDecomp.xi_nonneg g₀) h₄ (h₁ g₀ hg hg₀ hch)

include h0 in
/-- **BP, Prop. 6.7.1(ii)(a)**, Astérisque 418, p. 147 (Thesis Prop. 8.4.1(ii)): for `x = a g₀` in
the cone, `Ξ^{G₀}(g₀) δ_P(a)^{1/2} σ(g₀)^{-D} ≪ Ξ^{H\G}(x) ≪ Ξ^{G₀}(g₀) δ_P(a)^{1/2}`. -/
theorem prop_8_4_1_ii_a (C₀ : Set ↥d.G) (hC₀ : IsCompact C₀) (hC₀' : (interior C₀).Nonempty)
    (IW₀ : d.base.IwasawaDatum) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ x ∈ d.cone hb hf, ∀ (a : ↥d.flagLeviZ.M) (g₀ : ↥d.base.G)
      (τ : Fin d.r → Fˣ), (d.Pbar (a : ↥d.G)).1 = 1 →
      ((d.Pbar (a : ↥d.G)).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ → x = a * d.baseToG g₀ →
      IW₀.xiHC g₀ * Real.sqrt (modularCharacter
          (⟨(a : ↥d.G), d.flagLeviZ.isLevi.le a.2⟩ : ↥d.flagLeviZ.P) : ℝ) ≤
        C * d.base.logNormModAG g₀ ^ D * d.xiHG C₀ (d.mkHG x) ∧
      d.xiHG C₀ (d.mkHG x) ≤ C * (IW₀.xiHC g₀ * Real.sqrt (modularCharacter
          (⟨(a : ↥d.G), d.flagLeviZ.isLevi.le a.2⟩ : ↥d.flagLeviZ.P) : ℝ)) := by
  obtain ⟨D, C₁, hC₁, h₁⟩ := prop_8_4_1_ii_a_lower hb hf h0 C₀ hC₀ hC₀' IW₀
  obtain ⟨C₂, hC₂, h₂⟩ := prop_8_4_1_ii_a_upper hb hf h0 C₀ hC₀' IW₀
  refine ⟨D, max C₁ C₂, lt_max_of_lt_left hC₁, fun x hx a g₀ τ ha₁ ha₂ hxa =>
    ⟨(h₁ x hx a g₀ τ ha₁ ha₂ hxa).trans ?_, (h₂ x hx a g₀ τ ha₁ ha₂ hxa).trans ?_⟩⟩
  · have hσ := pow_nonneg (d.base.isLogNorm_logNormModAG.nonneg g₀) D
    have hξ : 0 ≤ d.xiHG C₀ (d.mkHG x) := by rw [xiHG_mkHG]; exact relXi_nonneg _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ) hξ
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (IW₀.toIwasawaDecomp.xi_nonneg g₀) (Real.sqrt_nonneg _))

end Cone

end GGPData

end GSpinGGP
