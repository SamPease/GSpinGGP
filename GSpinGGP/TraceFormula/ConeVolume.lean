/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OpenProductVolume
import GSpinGGP.Foundations.WeilVolume
import GSpinGGP.TraceFormula.ConeOrbit

/-!
# The lower bound for `Ξ^{H\G}` on the cone

For `x = a g₀` in the cone of the weak Cartan decomposition, `a ∈ A(F)` and `g₀ ∈ G₀(F)`:

* `modularCharacter_jointP`: `δ_{P̄₁}(x) = δ_{P̄₀}(g₀) δ_P(a)⁻¹`, `P̄₁` and `P̄₀` being the minimal
  parabolic subgroups of `G` and `G₀` of the frame of the cone.
* `exists_relVol_le_modularCharacter`: `vol_{H\G}(x C) ≤ c δ_{P̄₁}(x)`.
* `prop_8_4_1_ii_a_lower`: `Ξ^{G₀}(g₀) δ_P(a)^{1/2} ≤ C σ_{A_{G₀}\G₀}(g₀)^D Ξ^{H\G}(x)`, the first
  inequality of BP, Prop. 6.7.1(ii)(a), Astérisque 418, p. 147 (Thesis Prop. 8.4.1(ii)).

The volume is estimated on `H x D ⊇ x V` (`exists_mul_eq_mul_of_mem_cone`), `D ⊆ P̄₁` compact, by
the integration formula on the open set `H P̄₁`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure QuadraticMap Topology
open scoped ENNReal Topology Pointwise

namespace GSpinGGP

namespace GGPData

open WeakCartan

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

section Modulus

variable {n : ℕ} {W' : Submodule F d.V0} {e f : Fin n → d.V0}
  (hF : IsHypFrame d.Q0 W' e f) {FW : IsotropicFlag d.QW}

private theorem modularCharacter_subgroupOf_congr {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {P M M' : Subgroup G} [LocallyCompactSpace ↥(P.subgroupOf M)]
    [LocallyCompactSpace ↥(P.subgroupOf M')] (h : M = M') {x : G} (hM : x ∈ M) (hM' : x ∈ M')
    (hP : x ∈ P) : modularCharacter (⟨⟨x, hM⟩, hP⟩ : ↥(P.subgroupOf M)) =
      modularCharacter (⟨⟨x, hM'⟩, hP⟩ : ↥(P.subgroupOf M')) := by
  subst h; rfl

/-- **`δ_{P̄₁}(a g₀) = δ_{P̄₀}(g₀) δ_P(a)⁻¹`** for `a ∈ A(F)` and `g₀ ∈ P̄₀`. -/
theorem modularCharacter_jointP (hFW : FW.IsFull) (hW' : (d.Q0.restrict W').Anisotropic)
    {a : ↥d.G} {τ : Fin d.r → Fˣ} {g₀ : ↥d.base.G} (ha₁ : (d.Pbar a).1 = 1)
    (ha₂ : ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ) (haM : a ∈ d.flagLeviZ.M)
    (hg : g₀ ∈ baseP hF FW) (hx : a * d.baseToG g₀ ∈ jointP hF FW)
    [LocallyCompactSpace ↥(jointP hF FW)] [LocallyCompactSpace ↥(baseP hF FW)] :
    modularCharacter (⟨a * d.baseToG g₀, hx⟩ : ↥(jointP hF FW)) =
      modularCharacter (⟨g₀, hg⟩ : ↥(baseP hF FW)) *
        (modularCharacter (⟨a, d.flagLeviZ.isLevi.le haM⟩ : ↥d.flagLeviZ.P))⁻¹ := by
  have hPc : IsClosed (jointP hF FW : Set ↥d.G) := d.isClosed_whittB _ _
  have hPM : ∀ M : Subgroup ↥d.G, IsClosed (((jointP hF FW).subgroupOf M : Subgroup ↥M) : Set ↥M) :=
    fun M => hPc.preimage continuous_subtypeVal
  have hlc : ∀ M : Subgroup ↥d.G, IsClosed (M : Set ↥d.G) →
      LocallyCompactSpace ↥((jointP hF FW).subgroupOf M) := fun M hM => by
    have := hM.locallyCompactSpace
    exact (hPM M).locallyCompactSpace
  have := hlc _ d.flagLeviZ.isLevi.isClosed
  have := hlc _ d.flagLeviZ.opp.isLevi.isClosed
  have hle := jointP_le (d := d) hF FW
  have hU := d.flagLeviZ.opp.U_le_whittB_of_le hFW
    ((isHypFrame_joint hF).isFull_flag d.nondeg_QV (anisotropic_joint hW')) hle
  have hgM := d.baseToG_mem g₀
  have hxM : a * d.baseToG g₀ ∈ d.flagLeviZ.M := mul_mem haM hgM
  have haP := mem_jointP_of_torusZ ha₁ ha₂ hF FW
  refine (d.flagLeviZ.opp.modularCharacter_le_eq_mul hU hle
    ⟨⟨_, d.flagLeviZ.opp_M.symm ▸ hxM⟩, hx⟩).trans ?_
  congr 1
  · -- on `P̄₁ ∩ M`: `a²` is central in `M`
    refine (modularCharacter_subgroupOf_congr d.flagLeviZ.opp_M _ hxM hx).trans ?_
    rw [show (⟨⟨_, hxM⟩, hx⟩ : ↥((jointP hF FW).subgroupOf d.flagLeviZ.M)) =
        ⟨⟨a, haM⟩, haP⟩ * ⟨d.baseToM g₀, (baseToG_mem_jointP_iff hF FW g₀).2 hg⟩ from rfl, map_mul,
      d.modularCharacter_baseToM (d.base.isClosed_whittB _ _) (hPM _)
        (baseToG_mem_jointP_iff hF FW) ⟨g₀, hg⟩,
      modularCharacter_eq_one_of_mul_self_mem_center, one_mul]
    refine mul_self_mem_center_of_sign fun g => ?_
    obtain ⟨c, hc1, h⟩ := exists_mul_eq_scalarPair_mul ha₁ ha₂ g.1.2
    have hcA := d.scalarPair_mem_AG 1 c
    refine ⟨⟨⟨_, d.AG_le_flagLeviZ_M hcA⟩, d.AG_le_whittB _ _ hcA⟩,
      Subgroup.mem_center_iff.2 fun y => Subtype.ext (Subtype.ext
        (Subgroup.mem_center_iff.1 (d.AG_le_center hcA) y)),
      Subtype.ext (Subtype.ext ?_), Subtype.ext (Subtype.ext h)⟩
    change d.scalarPair 1 c * d.scalarPair 1 c = 1
    rw [scalarPair_mul_scalarPair, one_mul, ← pow_two, hc1, scalarPair_one_one]
  · refine (d.flagLeviZ.modularCharacter_oppP_eq_inv ⟨_, hxM⟩).trans (congrArg _ ?_)
    rw [show (⟨_, d.flagLeviZ.isLevi.le hxM⟩ : ↥d.flagLeviZ.P) =
      ⟨a, d.flagLeviZ.isLevi.le haM⟩ * ⟨d.baseToG g₀, d.flagLeviZ.isLevi.le hgM⟩ from rfl, map_mul,
      d.modularCharacter_flagLeviZ_baseToG, mul_one]

end Modulus

/-- `mkHG` as the composite `G → G/A_G → H\G/A_G`, on sets. -/
theorem image_mkHG (S : Set ↥d.G) : d.mkHG '' S =
    CosetSpace.mk d.toGmodAG '' ((QuotientGroup.mk : ↥d.G → d.GmodAG) '' S) :=
  Set.image_comp (CosetSpace.mk d.toGmodAG) (QuotientGroup.mk : ↥d.G → d.GmodAG) S

/-- **`Ξ^G(p) ≤ C δ₀(p)^{1/2} σ_{A_G\G}(p)^D`** on `P₀` (BP, Prop. 1.5.1(ii), modulo `A_G`). -/
theorem IwasawaDatum.exists_xiHC_le_sqrt_delta_modAG (IW : d.IwasawaDatum) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ p : ↥IW.P0, IW.xiHC (p : ↥d.G) ≤
      C * Real.sqrt (IW.toIwasawaDecomp.delta p) * d.logNormModAG (p : ↥d.G) ^ D := by
  obtain ⟨C, D, hC, h⟩ := IW.exists_xiHC_le_sqrt_delta
  refine ⟨C * 2 ^ D, D, by positivity, fun p => ?_⟩
  -- `z ∈ A_G` with `σ_G(z p) ≤ σ_{A_G\G}(p) + 1`
  obtain ⟨z, hz, hzp⟩ : ∃ z ∈ d.AG, d.logNormG (z * p) < d.logNormModAG p + 1 :=
    exists_mem_lt_infLeft_add_one _ _ _
  have hzc := Subgroup.mem_center_iff.1 (d.AG_le_center hz)
  let z' : ↥IW.P0 := ⟨z, IW.AG_le_P0 hz⟩
  have hδ : IW.toIwasawaDecomp.delta (z' * p) = IW.toIwasawaDecomp.delta p :=
    (IW.toIwasawaDecomp.delta_mul z' p).trans ((congrArg (· * _)
      (IW.toIwasawaDecomp.delta_eq_one_of_central z' fun y => Subtype.ext (hzc y))).trans
        (one_mul _))
  have h1 : IW.xiHC (z * p) ≤ C * Real.sqrt (IW.toIwasawaDecomp.delta p) *
      d.logNormG (z * p) ^ D := hδ ▸ h (z' * p)
  have h2 : d.logNormG (z * p) ≤ 2 * d.logNormModAG p := by
    have := d.isLogNorm_logNormModAG.one_le (p : ↥d.G)
    linarith
  have h3 : IW.xiHC (z * p) = IW.xiHC p :=
    IW.toIwasawaDecomp.xi_mul_left_of_central (IW.AG_le_P0 hz) hzc _
  have h4 := zero_le_one.trans (d.one_le_logNormG (z * p))
  calc IW.xiHC p ≤ C * Real.sqrt (IW.toIwasawaDecomp.delta p) * d.logNormG (z * p) ^ D :=
        h3.symm.trans_le h1
    _ ≤ C * Real.sqrt (IW.toIwasawaDecomp.delta p) * (2 * d.logNormModAG p) ^ D := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- `Ξ^G(p) ≤ C δ(p)^{-1/2} σ_{A_G\G}(p)^D` on every minimal parabolic subgroup. -/
theorem exists_xiHC_le_sqrt_modularCharacter_inv (IW : d.IwasawaDatum) {FW : IsotropicFlag d.QW}
    {FV : IsotropicFlag d.QV} (hW : FW.IsFull) (hV : FV.IsFull)
    [LocallyCompactSpace ↥(d.whittB FW FV)] :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ p : ↥(d.whittB FW FV), IW.xiHC (p : ↥d.G) ≤
      C * Real.sqrt (modularCharacter p : ℝ)⁻¹ * d.logNormModAG (p : ↥d.G) ^ D := by
  obtain ⟨I, rfl, rfl⟩ := exists_iwasawaDatum_of_isFull (d := d) hW hV
  obtain ⟨_, C₁, _, hC₁, h₁⟩ := IW.exists_xiHC_equiv_of_isFull I
  obtain ⟨C₂, D, hC₂, h₂⟩ := I.exists_xiHC_le_sqrt_delta_modAG
  refine ⟨C₁ * C₂, D, by positivity, fun p => (h₁ p).2.trans ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_assoc C₂]
  refine mul_le_mul_of_nonneg_left ?_ hC₁.le
  have h := h₂ p⁻¹
  have e1 : I.toIwasawaDecomp.delta p⁻¹ = (modularCharacter p : ℝ)⁻¹ :=
    I.toIwasawaDecomp.delta_inv p
  have e2 : I.xiHC ((p⁻¹ : ↥I.P0) : ↥d.G) = I.xiHC p := I.toIwasawaDecomp.xi_inv _
  have e3 : d.logNormModAG ((p⁻¹ : ↥I.P0) : ↥d.G) = d.logNormModAG p :=
    d.isLogNorm_logNormModAG.inv_eq _
  exact e2 ▸ e3 ▸ h.trans_eq (by rw [← e1]; rfl)

/-- `0 < vol_{H\G}(x C)` for `C` with nonempty interior. -/
theorem relVol_mkHG_pos {C : Set ↥d.G} (hC : (interior C).Nonempty) (x : ↥d.G) :
    0 < relVol d.mkHG d.weilMeasureHG C x := by
  have := d.isMulRightInvariant_haar_HmodAGH
  rw [relVol, image_mkHG]
  refine d.weilMeasureHG_spec.measure_image_pos d.isClosedEmbedding_toGmodAG ?_
  have ho : IsOpen ((QuotientGroup.mk : ↥d.G → d.GmodAG) '' ((x * ·) '' interior C)) :=
    QuotientGroup.isOpenMap_coe _ (isOpenMap_mul_left x _ isOpen_interior)
  exact ((hC.image _).image _).mono (interior_maximal
    (Set.image_mono (Set.image_mono interior_subset)) ho)

/-- `√c δ₀^{-1/2} δ^{1/2} = √(c (δ₀ δ⁻¹)⁻¹)`. -/
private theorem sqrt_mul_sqrt_eq {c : ℝ≥0∞} (δ δ₀ : NNReal) :
    √c.toReal * (√(δ₀ : ℝ)⁻¹ * √δ) = √(c * ((δ₀ * δ⁻¹ : NNReal)⁻¹ : NNReal)).toReal := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul ENNReal.toReal_nonneg]
  simp [mul_comm]

/-- `Ξ^{H\G}(x) ≤ √c δ₀^{-1/2} δ^{1/2}` if `δ₀ δ⁻¹ ≤ c vol_{H\G}(x C)`. -/
theorem xiHG_le_mul_sqrt {C : Set ↥d.G} {x : ↥d.G} {c : ℝ≥0∞} (hc : c ≠ ⊤) {δ δ₀ : NNReal}
    (hδ : 0 < δ) (hδ₀ : 0 < δ₀)
    (h : ((δ₀ * δ⁻¹ : NNReal) : ℝ≥0∞) ≤ c * relVol d.mkHG d.weilMeasureHG C x) :
    d.xiHG C (d.mkHG x) ≤ √c.toReal * (√(δ₀ : ℝ)⁻¹ * √δ) := by
  have h0 : (δ₀ * δ⁻¹ : NNReal) ≠ 0 := (mul_pos hδ₀ (inv_pos.2 hδ)).ne'
  have h0' : ((δ₀ * δ⁻¹ : NNReal) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 h0
  rw [xiHG_mkHG, relXi_eq_sqrt, sqrt_mul_sqrt_eq]
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono (ENNReal.mul_ne_top hc ENNReal.coe_ne_top) ?_)
  rw [ENNReal.coe_inv h0, ENNReal.inv_le_iff_inv_le,
    ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2 h0')) (Or.inl hc), inv_inv, mul_comm,
    ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul' h

/-- `δ₀^{-1/2} δ^{1/2} ≤ √c Ξ^{H\G}(x)` if `vol_{H\G}(x C) ≤ c δ₀ δ⁻¹`. -/
private theorem sqrt_le_mul_xiHG {C : Set ↥d.G} (hC : (interior C).Nonempty) {x : ↥d.G}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) {δ δ₀ : NNReal} (hδ : 0 < δ) (hδ₀ : 0 < δ₀)
    (h : relVol d.mkHG d.weilMeasureHG C x ≤ c * (δ₀ * δ⁻¹ : NNReal)) :
    √(δ₀ : ℝ)⁻¹ * √δ ≤ √c.toReal * d.xiHG C (d.mkHG x) := by
  have h0 : (δ₀ * δ⁻¹ : NNReal) ≠ 0 := (mul_pos hδ₀ (inv_pos.2 hδ)).ne'
  have hv := (relVol_mkHG_pos hC x).ne'
  rw [xiHG_mkHG, relXi_eq_sqrt, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul ENNReal.toReal_nonneg]
  have h1 : (((δ₀ * δ⁻¹ : NNReal)⁻¹ : NNReal) : ℝ≥0∞) ≤
      c * (relVol d.mkHG d.weilMeasureHG C x)⁻¹ := by
    rw [ENNReal.coe_inv h0, ENNReal.inv_le_iff_inv_le,
      ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2 hv)) (Or.inl hc), inv_inv, mul_comm,
      ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul' h
  refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) ((ENNReal.toReal_mono
    (ENNReal.mul_ne_top hc (ENNReal.inv_ne_top.2 hv)) h1).trans_eq ENNReal.toReal_mul))
  simp [mul_comm]

private theorem mul_le_mul_of_le_mul {x y z s t C C' : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : x ≤ C * y * s) (h' : y * t ≤ C' * z) : x * t ≤ C * C' * s * z :=
  calc x * t ≤ C * y * s * t := mul_le_mul_of_nonneg_right h ht
    _ = C * s * (y * t) := by ring
    _ ≤ C * s * (C' * z) := mul_le_mul_of_nonneg_left h' (mul_nonneg hC hs)
    _ = _ := by ring

section Cone

variable {n l : ℕ} {b : Module.Basis (Fin n) F d.V0} (hb : IsOrthoBasis d.Q0 b)
  (hf : IsFrame d.Q0 b (d.Q0 d.z00) l) (h0 : ∀ h, b ⟨0, h⟩ = d.z00)

/-- **`vol_G(B x D Z) ≤ c δ_{P̄₁}(x)`** on the cone, for compact `B ⊆ H`, `D ⊆ P̄₁`, `Z ⊆ A_G`. -/
private theorem exists_haar_mul_mul_le_modularCharacter {B : Set ↥d.H} (hB : IsCompact B)
    {D : Set ↥d.G} (hD : IsCompact D)
    (hDP : D ⊆ jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0)) {Z : Set ↥d.AG}
    (hZ : IsCompact Z)
    [LocallyCompactSpace ↥(jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0))] :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ x ∈ d.cone hb hf, ∀ (a : ↥d.G) (g₀ : ↥d.base.G) (τ : Fin d.r → Fˣ),
      (d.Pbar a).1 = 1 → ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ → x = a * d.baseToG g₀ →
      ∀ hx : x ∈ jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0),
        (haar : Measure ↥d.G) ((Subtype.val '' B) * ((x * ·) '' D) * (Subtype.val '' Z)) ≤
          c * modularCharacter
            (⟨x, hx⟩ : ↥(jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0))) := by
  have := d.isMulRightInvariant_haar_H
  set P := jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0)
  have hPc : IsClosed (P : Set ↥d.G) := d.isClosed_whittB _ _
  have hPe := hPc.isClosedEmbedding_subtypeVal
  obtain ⟨V₀, hV₀, D₀, hD₀, hD₀P, h₂⟩ := exists_conj_mem_of_mem_cone hb hf h0
  -- the compact subset `D Z` of `P̄₁`
  set D' : Set ↥P := Subtype.val ⁻¹' (D * (Subtype.val '' Z))
  have hD' : IsCompact D' := hPe.isCompact_preimage (hD.mul (hZ.image continuous_subtypeVal))
  have hD'v : Subtype.val '' D' = D * (Subtype.val '' Z) := by
    refine Set.image_preimage_eq_of_subset ?_
    rintro _ ⟨y, hy, _, ⟨z, -, rfl⟩, rfl⟩
    exact ⟨⟨_, mul_mem (hDP hy) (d.AG_le_whittB _ _ z.2)⟩, rfl⟩
  -- a compact neighbourhood of `1` in `H ∩ P̄₁ = H₀ ∩ P̄₀`
  have hHP : IsClosed ((d.H ⊓ P : Subgroup ↥d.G) : Set ↥d.G) := d.isClosed_H_in_G.inter hPc
  have := hHP.locallyCompactSpace
  have hcont : Continuous fun s : ↥(d.H ⊓ P) => d.base.diag (d.fst s) :=
    (continuous_diag d.base).comp (d.continuous_fst.comp continuous_subtypeVal)
  obtain ⟨S, hS, hSV, hSc⟩ := local_compact_nhds (hcont.continuousAt.preimage_mem_nhds
    (x := (1 : ↥(d.H ⊓ P))) (t := V₀) (by simpa using hV₀))
  have := d.isClosed_H_in_G.locallyCompactSpace
  set K : Set ↥P := Subtype.val ⁻¹' (d.baseToG '' D₀) * D'
  have hK : IsCompact K := (hPe.isCompact_preimage
    (hD₀.image d.isClosedEmbedding_baseToG.continuous)).mul hD'
  obtain ⟨c, hc, h₅⟩ := exists_haar_mul_mul_le P d.H hPc d.isClosed_H_in_G
    (isOpen_H_mul_jointP hb hf h0) hSc hS hB hK
  refine ⟨c, hc, fun x hx a g₀ τ ha₁ ha₂ hxa hxP => ?_⟩
  -- `x⁻¹ s x d` stays in `K`
  have hsK : ∀ s ∈ S, ∀ y ∈ D', (⟨x, hxP⟩ : ↥P)⁻¹ * ⟨s, s.2.2⟩ * ⟨x, hxP⟩ * y ∈ K := by
    intro s hs y hy
    refine Set.mul_mem_mul ?_ hy
    have e1 := eq_baseToG_diag_of_mem _ _ s.2.1 s.2.2
    have hwV : d.base.diag (d.fst s) ∈ V₀ := hSV hs
    generalize d.base.diag (d.fst s) = w at e1 hwV
    have e2 : w ∈ baseP (isHypFrame_coneV hb hf) (coneFW hb hf h0) :=
      (baseToG_mem_jointP_iff _ _ _).1 (e1 ▸ s.2.2)
    refine ⟨_, h₂ x hx a g₀ τ ha₁ ha₂ hxa _ e2 hwV, ?_⟩
    exact (conj_baseToG_eq ha₁ ha₂ hxa w).symm.trans (congrArg (fun y => x⁻¹ * y * x) e1.symm)
  refine (measure_mono ?_).trans (h₅ ⟨x, hxP⟩ D' hD' hsK)
  rw [mul_assoc]
  refine Set.mul_subset_mul_left ?_
  rintro _ ⟨_, ⟨y, hy, rfl⟩, z, hz, rfl⟩
  exact ⟨y * z, hD'v ▸ Set.mul_mem_mul hy hz, (mul_assoc _ _ _).symm⟩

/-- **`vol_{H\G}(x C) ≤ c δ_{P̄₁}(x)`** on the cone. -/
theorem exists_relVol_le_modularCharacter {C : Set ↥d.G} (hC : IsCompact C)
    [LocallyCompactSpace ↥(jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0))] :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ x ∈ d.cone hb hf, ∀ (a : ↥d.G) (g₀ : ↥d.base.G) (τ : Fin d.r → Fˣ),
      (d.Pbar a).1 = 1 → ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ → x = a * d.baseToG g₀ →
      ∀ hx : x ∈ jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0),
        relVol d.mkHG d.weilMeasureHG C x ≤ c * modularCharacter
          (⟨x, hx⟩ : ↥(jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0))) := by
  have := d.isMulRightInvariant_haar_HmodAGH
  obtain ⟨I, -⟩ := exists_iwasawaPair_xi_le_sqrt_rho d.base (coneFW hb hf h0) _
    (isFull_coneFW hb hf h0)
    (isFull_coneLevi_FV hb hf h0)
  obtain ⟨V, hV, D, hD, hDP, h₁⟩ := exists_mul_eq_mul_of_mem_cone hb hf h0 I
  obtain ⟨n, -, h₃⟩ := d.isInvariantQuotient_mkHG.exists_relVol_le hC
    ⟨1, mem_interior_iff_mem_nhds.2 hV⟩
  -- compact neighbourhoods of `1` in `H` and `A_G`
  have := d.isClosed_H_in_G.locallyCompactSpace
  obtain ⟨B, hBc, hB⟩ := exists_compact_mem_nhds (1 : ↥d.H)
  obtain ⟨Z, hZc, hZ⟩ := exists_compact_mem_nhds (1 : ↥d.AG)
  set B' : Set d.HmodAGH := QuotientGroup.mk '' B
  have hB'c : IsCompact B' := hBc.image QuotientGroup.continuous_mk
  have hB'0 : (haar : Measure d.HmodAGH) B' ≠ 0 :=
    (measure_pos_of_mem_nhds _ ((QuotientGroup.isOpenMap_coe).image_mem_nhds hB)).ne'
  obtain ⟨c₁, hc₁, h₄⟩ := exists_haar_image_mk_le_haar_mul d.AG d.isClosed_AG d.AG_le_center hZc hZ
  obtain ⟨c₂, hc₂, h₅⟩ := exists_haar_mul_mul_le_modularCharacter hb hf h0 hBc hD hDP hZc
  refine ⟨n * ((haar B')⁻¹ * (d.dcScaleAG * (c₁ * c₂))),
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hB'0)
      (ENNReal.mul_ne_top d.dcScaleAG_ne_top (ENNReal.mul_ne_top hc₁ hc₂))),
    fun x hx a g₀ τ ha₁ ha₂ hxa hxP => ?_⟩
  -- the volume of `H x D`
  set Y : Set ↥d.G := (x * ·) '' D
  set δ : NNReal := modularCharacter
    (⟨x, hxP⟩ : ↥(jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0)))
  have hBY : IsCompact ((Subtype.val '' B : Set ↥d.G) * Y) :=
    (hBc.image continuous_subtypeVal).mul (hD.image (continuous_const.mul continuous_id))
  have h₇ : haar B' * d.weilMeasureHG (d.mkHG '' Y) ≤ d.dcScaleAG * (c₁ * (c₂ * δ)) := by
    rw [image_mkHG]
    refine (d.weilMeasureHG_spec.measure_mul_measure_image_le d.isClosedEmbedding_toGmodAG
      (B := QuotientGroup.mk '' ((Subtype.val '' B : Set ↥d.G) * Y))
      (hBY.image QuotientGroup.continuous_mk).measurableSet ?_).trans
      (mul_le_mul' le_rfl ((h₄ _ hBY).trans
        (mul_le_mul' le_rfl (h₅ x hx a g₀ τ ha₁ ha₂ hxa hxP))))
    rintro _ ⟨s, hs, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨s * y, Set.mul_mem_mul (Set.mem_image_of_mem _ hs) hy, rfl⟩
  calc _ ≤ n * relVol d.mkHG d.weilMeasureHG V x := h₃ x
    _ ≤ n * d.weilMeasureHG (d.mkHG '' Y) := by
        refine mul_le_mul' le_rfl (measure_mono ?_)
        rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
        obtain ⟨h, hh, y, hy, e⟩ := h₁ x hx a g₀ τ ha₁ ha₂ hxa c hc
        refine ⟨x * y, ⟨y, hy, rfl⟩, ?_⟩
        change _ = d.mkHG (x * c)
        rw [e, mul_assoc]
        exact (d.mkHG_eq_mkHG_iff _ _).2 ⟨h, hh, 1, one_mem _, (mul_one _).symm⟩
    _ ≤ n * ((haar B')⁻¹ * (d.dcScaleAG * (c₁ * (c₂ * δ)))) := by
        refine mul_le_mul' le_rfl ?_
        rw [mul_comm (haar B')⁻¹, ← div_eq_mul_inv,
          ENNReal.le_div_iff_mul_le (Or.inl hB'0) (Or.inl hB'c.measure_ne_top), mul_comm]
        exact h₇
    _ = _ := by ring

include h0 in
/-- **BP, Prop. 6.7.1(ii)(a)**, Astérisque 418, p. 147 (Thesis Prop. 8.4.1(ii)), the lower bound for
`Ξ^{H\G}`: for `x = a g₀` in the cone,
`Ξ^{G₀}(g₀) δ_P(a)^{1/2} ≤ C σ_{A_{G₀}\G₀}(g₀)^D Ξ^{H\G}(x)`. -/
theorem prop_8_4_1_ii_a_lower (C₀ : Set ↥d.G) (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (IW₀ : d.base.IwasawaDatum) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ x ∈ d.cone hb hf, ∀ (a : ↥d.flagLeviZ.M) (g₀ : ↥d.base.G)
      (τ : Fin d.r → Fˣ), (d.Pbar (a : ↥d.G)).1 = 1 →
      ((d.Pbar (a : ↥d.G)).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ → x = a * d.baseToG g₀ →
      IW₀.xiHC g₀ * Real.sqrt (modularCharacter
          (⟨(a : ↥d.G), d.flagLeviZ.isLevi.le a.2⟩ : ↥d.flagLeviZ.P) : ℝ) ≤
        C * d.base.logNormModAG g₀ ^ D * d.xiHG C₀ (d.mkHG x) := by
  have : LocallyCompactSpace ↥(jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0)) :=
    (d.isClosed_whittB _ _).locallyCompactSpace
  have : LocallyCompactSpace ↥(baseP (isHypFrame_coneV hb hf) (coneFW hb hf h0)) :=
    (d.base.isClosed_whittB _ _).locallyCompactSpace
  obtain ⟨C₂, D, hC₂, h₂⟩ := exists_xiHC_le_sqrt_modularCharacter_inv IW₀
    (FV := (isHypFrame_coneV hb hf).flag d.base.nondeg_QV) (isFull_coneFW hb hf h0)
    (isFull_coneLevi_FV hb hf h0)
  obtain ⟨c, hc, h₃⟩ := exists_relVol_le_modularCharacter hb hf h0 hC₀
  refine ⟨D, C₂ * (Real.sqrt c.toReal + 1), by positivity,
    fun x hx a g₀ τ ha₁ ha₂ hxa => ?_⟩
  obtain ⟨hg, -⟩ := inChamber_of_mem_cone h0 hx ha₁ ha₂ hxa
  have hg₀ : g₀ ∈ baseP (isHypFrame_coneV hb hf) (coneFW hb hf h0) :=
    inv_mem_iff.1 ((coneLevi hb hf h0).isLevi.le hg)
  have hxP : a * d.baseToG g₀ ∈ jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0) :=
    mul_mem (mem_jointP_of_torusZ ha₁ ha₂ _ _) ((baseToG_mem_jointP_iff _ _ _).2 hg₀)
  subst hxa
  have h₄ := (h₃ _ hx a g₀ τ ha₁ ha₂ rfl hxP).trans_eq (congrArg (fun t : NNReal => c * t)
    (modularCharacter_jointP _ (isFull_coneFW hb hf h0) (anisotropic_pairCompl hb hf) ha₁ ha₂ a.2
      hg₀ hxP))
  have h₅ := (sqrt_le_mul_xiHG hC₀' hc (modularCharacterFun_pos _) (modularCharacterFun_pos _)
    h₄).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (d.xiHG_nonneg _ _))
  have hσ := pow_nonneg (d.base.isLogNorm_logNormModAG.nonneg g₀) D
  exact mul_le_mul_of_le_mul hC₂.le hσ (Real.sqrt_nonneg _) (h₂ ⟨g₀, hg₀⟩) h₅

end Cone

end GGPData

end GSpinGGP
