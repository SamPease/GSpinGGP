/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HypPlaneSliceIso
import GSpinGGP.TraceFormula.AGExpHaar

/-!
# The chart `(a, X) ↦ a e^{σ X}` on `A_G(F) × σ⁻¹(ω)` when `W` is a hyperbolic plane

When `W` is a hyperbolic plane, `𝔤 = Lie(A_G) ⊕ σ(so(V))` with `σ X = ad⁻¹(0, X)` the slice map
and `Lie(A_G) = gspin(W) ⊕ F·(0, 1)`.  For a slice neighbourhood `ω` (open in the slice
`{X ∈ 𝔤⁰ : X_W = 0}`, with `exp : ω ≃ Ω₀` injective modulo `A_G(F)`) whose elements are conjugate
into a small neighbourhood of `0`:

* `exists_nhds_isOpenEmbedding_AG_mul_exp_slice`: `(a, X) ↦ a e^{σ X}` is an open embedding of
  `A_G(F) × σ⁻¹(ω)` into `G(F)`;
* `exists_nhds_chart_slice`: moreover the Haar measure of `G(F)` restricted to `A_G(F)·Ω₀` is
  `c` times the image of `da × dX`, `dX` the self-dual measure of `(so(V), b_V)`, `0 < c < ∞`.

These are `exists_nhds_isOpenEmbedding_AG_mul_exp` and `exists_nhds_haar_restrict_AG_mul_exp_eq`
(`TraceFormula/AGExpChart.lean`, `TraceFormula/AGExpHaar.lean`) with the centre `𝔷 ≅ F²` replaced by
`Lie(A_G)`, with coordinates `Y ↦ (Y_W, t)` (`t` the `V`-scalar coordinate), and `𝔤⁰` replaced by
`so(V)`, with coordinate `Y ↦ ad_V(Y_V)`: `Y = (Y_W, t·1) + σ(ad_V(Y_V))`
(`toSO_symm_pair_zero_adV_snd`).
-/

noncomputable section

open MeasureTheory Topology Filter CliffordAlgebra
open scoped Pointwise

set_option linter.style.haveILetI false

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-! ## The coordinates of `𝔤 = Lie(A_G) ⊕ σ(so(V))` -/

section Coord

/-- `ad_V(Y_V) ∈ so(V)` for `Y ∈ 𝔤`. -/
theorem adV_snd_mem_soV {Y : d.ambient} (hY : Y ∈ d.lie) : adV d.QV Y.2 ∈ d.luoOf.soV :=
  adV_mem_skewAdjoint hY.2

/-- **`σ(ad_V(Y_V)) = (0, Y_V − t·1)`** for `Y ∈ 𝔤`, `t` the `V`-scalar coordinate of `Y`; so
`Y = (Y_W, t·1) + σ(ad_V(Y_V))` (`slice_decomp_of_mem_lie`). -/
theorem toSO_symm_pair_zero_adV_snd {Y : d.ambient} (hY : Y ∈ d.lie) :
    ((d.toSO.symm ⟨_, d.pair_zero_mem_lie ⟨adV d.QV Y.2, d.adV_snd_mem_soV hY⟩⟩ : ↥d.lieZero) :
        d.ambient) = ((0, Y.2 - algebraMap F _ (d.cenCoord Y).2) : d.ambient) := by
  refine d.eq_of_sliceVLin_eq (d.toSO_symm_pair_zero_mem_lieSliceV _)
    ⟨(d.slice_decomp_of_mem_lie hY).1, rfl⟩ ?_
  rw [d.sliceVLin_toSO_symm_pair_zero, sliceVLin_apply]
  show adV d.QV Y.2 = adV d.QV (Y.2 - algebraMap F _ (d.cenCoord Y).2)
  rw [map_sub, adV_algebraMap, sub_zero]

/-- `Y = (Y_W, t·1) + σ(ad_V(Y_V))` for `Y ∈ 𝔤`. -/
theorem eq_pair_add_toSO_symm_pair_zero {Y : d.ambient} (hY : Y ∈ d.lie) :
    Y = ((Y.1, algebraMap F _ (d.cenCoord Y).2) : d.ambient) +
      ((d.toSO.symm ⟨_, d.pair_zero_mem_lie ⟨adV d.QV Y.2, d.adV_snd_mem_soV hY⟩⟩ :
        ↥d.lieZero) : d.ambient) := by
  rw [d.toSO_symm_pair_zero_adV_snd hY]
  exact (d.slice_decomp_of_mem_lie hY).2

/-- `ad_V(((w, t·1) + σ X)_V) = X`. -/
theorem adV_snd_pair_add_toSO_symm (w : CliffordAlgebra d.QW) (t : F) (X : ↥d.luoOf.soV) :
    adV d.QV ((((w, algebraMap F _ t) : d.ambient) +
      ((d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ : ↥d.lieZero) : d.ambient)).2) =
      (X : d.luoOf.EndV) := by
  rw [Prod.snd_add, map_add, adV_algebraMap, zero_add, ← sliceVLin_apply,
    d.sliceVLin_toSO_symm_pair_zero]

/-- `((w, t·1) + σ X)_W = w`. -/
theorem fst_pair_add_toSO_symm (w : CliffordAlgebra d.QW) (t : F) (X : ↥d.luoOf.soV) :
    (((w, algebraMap F _ t) : d.ambient) +
      ((d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ : ↥d.lieZero) : d.ambient)).1 = w := by
  rw [Prod.fst_add, d.fst_toSO_symm_pair_zero, add_zero]

/-- The `V`-scalar coordinate of `(w, t·1) + σ X` is `t`. -/
theorem cenCoord_snd_pair_add_toSO_symm (w : CliffordAlgebra d.QW) (t : F) (X : ↥d.luoOf.soV) :
    (d.cenCoord (((w, algebraMap F _ t) : d.ambient) +
      ((d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ : ↥d.lieZero) : d.ambient))).2 = t :=
  d.cenCoord_snd_pair_algebraMap_add (d.mem_lieZero.1 (d.toSO.symm ⟨_, _⟩).2)

/-- `σ⁻¹(ω) = σ⁻¹(U)` is open in `so(V)` for `ω = {X_W = 0} ∩ U`, `U` open. -/
theorem isOpen_preimage_toSO_symm_pair_zero {ω : Set ↥d.lieZero}
    (hU : ∃ U : Set ↥d.lieZero, IsOpen U ∧ ω = {X | ((X : ↥d.lieZero) : d.ambient).1 = 0} ∩ U) :
    IsOpen ((fun X : ↥d.luoOf.soV => d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩) ⁻¹' ω) := by
  obtain ⟨U, hUo, rfl⟩ := hU
  have : ((fun X : ↥d.luoOf.soV => d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩) ⁻¹'
      ({X | ((X : ↥d.lieZero) : d.ambient).1 = 0} ∩ U)) =
      (fun X : ↥d.luoOf.soV => d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩) ⁻¹' U := by
    ext X
    exact ⟨fun h => h.2, fun h => ⟨d.fst_toSO_symm_pair_zero X, h⟩⟩
  rw [this]
  exact hUo.preimage d.continuous_toSO_symm_pair_zero

/-- `σ` maps `so(V)` onto the slice: every `X ∈ ω` (zero `W`-component) is `σ M`. -/
theorem exists_toSO_symm_pair_zero_eq {X : ↥d.lieZero} (hX : ((X : ↥d.lieZero) : d.ambient).1 = 0) :
    ∃ M : ↥d.luoOf.soV, d.toSO.symm ⟨_, d.pair_zero_mem_lie M⟩ = X := by
  have hs : ((X : ↥d.lieZero) : d.ambient) ∈ d.lieSliceV := ⟨X.2, hX⟩
  refine ⟨⟨_, d.sliceVLin_mem_soV hs⟩, Subtype.ext ?_⟩
  exact d.eq_of_sliceVLin_eq (d.toSO_symm_pair_zero_mem_lieSliceV _) hs
    (d.sliceVLin_toSO_symm_pair_zero _)

end Coord

/-! ## The open embedding -/

/-- **`(a, X) ↦ a e^{σ X}` is an open embedding of `A_G(F) × σ⁻¹(ω)` into `G(F)`** (`W` a
hyperbolic plane; Thesis §12.4, Waldspurger 2010 §3.1): there is a neighbourhood `ω₀` of `0` such
that this holds for every slice neighbourhood `ω` with `exp : ω ≃ Ω₀` injective modulo `A_G(F)`
whose elements are conjugate into `ω₀`.  As `exists_nhds_isOpenEmbedding_AG_mul_exp`, with the
decomposition `Y = (Y_W, t·1) + σ(ad_V(Y_V))` of `𝔤 = Lie(A_G) ⊕ σ(so(V))`. -/
theorem exists_nhds_isOpenEmbedding_AG_mul_exp_slice (hW : IsHypPlane d.QW) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      (∃ U : Set ↥d.lieZero, IsOpen U ∧ ω = {X | ((X : ↥d.lieZero) : d.ambient).1 = 0} ∩ U) →
      (∀ g ∈ Ω₀, ∀ g' ∈ Ω₀, ∀ a ∈ d.AG, g = a * g' → g = g') →
      d.IsConjSmall ω₀ ω → ∀ (e : ↥ω ≃ₜ ↥Ω₀),
      (∀ X : ↥ω, ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
        expA F ((X : ↥d.lieZero) : d.ambient)) →
      IsOpenEmbedding (fun p : ↥d.AG × ↥((fun X : ↥d.luoOf.soV =>
          d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩) ⁻¹' ω) =>
        (p.1 : ↥d.G) * ((e ⟨_, p.2.2⟩ : ↥Ω₀) : ↥d.G)) := by
  classical
  have := isTopologicalRing_of_moduleTopology F d.ambient
  obtain ⟨ω₁, Ω₁, hω₁lie, h0ω₁, hω₁o, -, hω₁inv, -, hΩ₁o, -, -, ⟨e₁, he₁⟩, -⟩ :=
    waldspurger_goodNbhd_one d Filter.univ_mem
  obtain ⟨O, hO, hOω₁⟩ := d.exists_nhds_of_isOpen_lie hω₁o h0ω₁
  obtain ⟨U', hU', hU'add⟩ := d.exists_nhds_expA_pair_algebraMap_add_conj hW
  refine ⟨O ∩ U', inter_mem hO hU', fun ω Ω₀ hU hinj hsmall e he => ?_⟩
  set σ : ↥d.luoOf.soV → ↥d.lieZero := fun X => d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ with hσ
  have hσc : Continuous σ := d.continuous_toSO_symm_pair_zero
  set Ψ : ↥d.AG × ↥(σ ⁻¹' ω) → ↥d.G := fun p => (p.1 : ↥d.G) * ((e ⟨_, p.2.2⟩ : ↥Ω₀) : ↥d.G)
    with hΨ
  have hΨc : Continuous Ψ :=
    (continuous_subtypeVal.comp _root_.continuous_fst).mul
      (continuous_subtypeVal.comp (e.continuous.comp
        ((hσc.comp (continuous_subtypeVal.comp _root_.continuous_snd)).subtype_mk _)))
  -- injectivity
  have hΨi : Function.Injective Ψ := by
    rintro ⟨a, X⟩ ⟨a', X'⟩ h
    have h0 : (a : ↥d.G) * ((e ⟨_, X.2⟩ : ↥Ω₀) : ↥d.G) =
        (a' : ↥d.G) * ((e ⟨_, X'.2⟩ : ↥Ω₀) : ↥d.G) := h
    have h' : ((e ⟨_, X.2⟩ : ↥Ω₀) : ↥d.G) =
        ((a⁻¹ * a' : ↥d.AG) : ↥d.G) * ((e ⟨_, X'.2⟩ : ↥Ω₀) : ↥d.G) := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, ← h0, ← mul_assoc, inv_mul_cancel,
        one_mul]
    have hXX := hinj _ (e _).2 _ (e _).2 _ (a⁻¹ * a').2 h'
    have hX : X = X' := Subtype.ext (d.toSO_symm_pair_zero_injective
      (congrArg Subtype.val (e.injective (Subtype.ext hXX))))
    subst hX
    have ha : a = a' := Subtype.ext (mul_right_cancel h0)
    rw [ha]
  -- openness
  have hemb : IsEmbedding fun a : ↥d.AG => (((a : ↥d.G) : d.ambientˣ) : d.ambient) :=
    (isEmbedding_units_val F).comp
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hω₁X : ∀ X ∈ ω, ((X : ↥d.lieZero) : d.ambient) ∈ ω₁ := by
    intro X hX
    obtain ⟨h, Y, hY, hXY⟩ := hsmall X hX
    have hYl : Y ∈ d.lie := by
      have := d.conj_mem_lie h⁻¹ (d.lieZero_le_lie X.2)
      rw [hXY] at this
      simpa [mul_assoc] using this
    rw [hXY]
    exact hω₁inv h _ (hOω₁ _ hY.1 hYl)
  have hPo : IsOpen (σ ⁻¹' ω) := d.isOpen_preimage_toSO_symm_pair_zero hU
  have hcaL : Continuous fun w : CliffordAlgebra d.QW × F =>
      ((w.1, algebraMap F (CliffordAlgebra d.QV) w.2) : d.ambient) :=
    _root_.continuous_fst.prodMk
      ((IsModuleTopology.continuous_of_linearMap
        (Algebra.linearMap F (CliffordAlgebra d.QV))).comp _root_.continuous_snd)
  have hcaL0 : Tendsto (fun w : CliffordAlgebra d.QW × F =>
      ((w.1, algebraMap F (CliffordAlgebra d.QV) w.2) : d.ambient)) (𝓝 0) (𝓝 0) := by
    convert hcaL.tendsto 0 using 2
    exact (Prod.ext (by simp) (by simp)).symm
  have hΨo : IsOpenMap Ψ := by
    refine IsOpenMap.of_nhds_le fun x => ?_
    obtain ⟨a₀, X₀⟩ := x
    intro s hs
    rw [Filter.mem_map] at hs
    obtain ⟨N', hN', P, hP, hNP⟩ := mem_nhds_prod_iff.mp hs
    have hN'' : (fun a : ↥d.AG => a₀ * a) ⁻¹' N' ∈ 𝓝 (1 : ↥d.AG) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hN')
    rw [hemb.isInducing.nhds_eq_comap] at hN''
    obtain ⟨O', hO'1, hO'⟩ := hN''
    have hO'1' : O' ∈ 𝓝 (1 : d.ambient) := by simpa using hO'1
    have hc : Tendsto (fun w : CliffordAlgebra d.QW × F =>
        expA F ((w.1, algebraMap F (CliffordAlgebra d.QV) w.2) : d.ambient)) (𝓝 0) (𝓝 1) := by
      have h := (continuousAt_expA_at_zero F (A := d.ambient)).tendsto.comp hcaL0
      rwa [expA_zero_eq_one] at h
    have hWF : {w : CliffordAlgebra d.QW × F | (w.1 ∈ gspin d.QW → ∃ a ∈ d.AG,
        ((a : d.ambientˣ) : d.ambient) = expA F ((w.1, algebraMap F _ w.2) : d.ambient)) ∧
        expA F ((w.1, algebraMap F _ w.2) : d.ambient) ∈ O' ∧
        ((w.1, algebraMap F _ w.2) : d.ambient) ∈ U'} ∈ 𝓝 0 := by
      filter_upwards [d.eventually_expA_pair_algebraMap_mem_AG hW, hc hO'1', hcaL0 hU']
        with w h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨WF', hWF'sub, hWF'o, hWF'0⟩ := mem_nhds_iff.mp hWF
    obtain ⟨u, hu, huP⟩ := (mem_nhds_subtype (σ ⁻¹' ω) X₀ P).mp hP
    set P₀ : Set ↥d.luoOf.soV := interior u ∩ σ ⁻¹' ω with hP₀
    have hP₀o : IsOpen P₀ := isOpen_interior.inter hPo
    have hX₀P₀ : (X₀ : ↥d.luoOf.soV) ∈ P₀ := ⟨mem_interior_iff_mem_nhds.mpr hu, X₀.2⟩
    -- the coordinates of `𝔤 = Lie(A_G) ⊕ σ(so(V))`
    let cw : ↥d.lie → CliffordAlgebra d.QW × F := fun Y =>
      ((Y : d.ambient).1, (d.cenCoord (Y : d.ambient)).2)
    have hcw : Continuous cw :=
      (_root_.continuous_fst.comp continuous_subtypeVal).prodMk
        (_root_.continuous_snd.comp (d.continuous_cenCoord.comp continuous_subtypeVal))
    let π : ↥d.lie → ↥d.luoOf.soV := fun Y => ⟨adV d.QV (Y : d.ambient).2, d.adV_snd_mem_soV Y.2⟩
    have hπc : Continuous π := by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous fun Y : d.ambient => adV d.QV Y.2 :=
        (IsModuleTopology.continuous_of_linearMap (adV d.QV)).comp
          _root_.continuous_snd
      exact h1.comp continuous_subtypeVal
    set W : Set ↥d.lie := (Subtype.val ⁻¹' ω₁) ∩ (cw ⁻¹' WF') ∩ π ⁻¹' P₀ with hWdef
    have hWo : IsOpen W := (hω₁o.inter (hWF'o.preimage hcw)).inter (hP₀o.preimage hπc)
    let ι₁ : ↥ω₁ → ↥d.lie := fun y => ⟨y, hω₁lie y.2⟩
    have hι₁c : Continuous ι₁ := continuous_subtypeVal.subtype_mk _
    set W₁ : Set ↥ω₁ := ι₁ ⁻¹' W with hW₁def
    have hW₁o : IsOpen W₁ := hWo.preimage hι₁c
    set G' : Set ↥d.G := (fun g => (a₀ : ↥d.G) * g) '' (Subtype.val '' (e₁ '' W₁)) with hG'
    have hG'o : IsOpen G' :=
      (Homeomorph.mulLeft (a₀ : ↥d.G)).isOpenMap _
        (hΩ₁o.isOpenMap_subtypeVal _ (e₁.isOpenMap _ hW₁o))
    refine Filter.mem_of_superset (hG'o.mem_nhds ?_) ?_
    · -- `a₀ e^{σ X₀} ∈ G'`
      have hX₀1 := hω₁X _ X₀.2
      have hσX₀l : ((σ X₀ : ↥d.lieZero) : d.ambient) ∈ d.lie := d.lieZero_le_lie (σ X₀).2
      have hcw0 : cw ⟨_, hσX₀l⟩ = 0 := by
        have h := d.cenCoord_snd_pair_add_toSO_symm 0 0 X₀
        simp only [map_zero, Prod.mk_zero_zero, zero_add] at h
        exact Prod.ext (d.fst_toSO_symm_pair_zero X₀) h
      have hπ0 : π ⟨_, hσX₀l⟩ = X₀ := by
        apply Subtype.ext
        show adV d.QV ((σ X₀ : ↥d.lieZero) : d.ambient).2 = _
        rw [← sliceVLin_apply, d.sliceVLin_toSO_symm_pair_zero]
      refine ⟨_, ⟨_, ⟨⟨_, hX₀1⟩, ⟨⟨hX₀1, ?_⟩, ?_⟩, rfl⟩, rfl⟩, ?_⟩
      · show cw ⟨_, hσX₀l⟩ ∈ WF'
        rw [hcw0]; exact hWF'0
      · show π ⟨_, hσX₀l⟩ ∈ P₀
        rw [hπ0]; exact hX₀P₀
      · show (a₀ : ↥d.G) * ((e₁ ⟨_, hX₀1⟩ : ↥Ω₁) : ↥d.G) =
          (a₀ : ↥d.G) * ((e ⟨_, X₀.2⟩ : ↥Ω₀) : ↥d.G)
        congr 1
        exact Subtype.ext (Units.ext (by rw [he₁, he]))
    · -- `G' ⊆ s`
      rintro _ ⟨_, ⟨_, ⟨y, hyW, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨⟨hy1, hyw⟩, hyπ⟩ := hyW
      set w := cw (ι₁ y) with hw
      obtain ⟨hwAG, haO', hwU⟩ := hWF'sub hyw
      have hyl : (y : d.ambient) ∈ d.lie := hω₁lie y.2
      obtain ⟨a, ha, hav⟩ := hwAG hyl.1
      set X : ↥d.luoOf.soV := π (ι₁ y) with hXdef
      have hXω : X ∈ σ ⁻¹' ω := hyπ.2
      have hXu : X ∈ u := interior_subset hyπ.1
      have haN : a₀ * ⟨a, ha⟩ ∈ N' := hO' (by simpa [hav] using haO')
      have hXP : (⟨X, hXω⟩ : ↥(σ ⁻¹' ω)) ∈ P := huP hXu
      have hmem := @hNP (a₀ * ⟨a, ha⟩, ⟨X, hXω⟩) ⟨haN, hXP⟩
      obtain ⟨h, Y, hY, hXY⟩ := hsmall _ hXω
      have hYl : Y ∈ d.lie := by
        have := d.conj_mem_lie h⁻¹ (d.lieZero_le_lie (σ X).2)
        rw [hXY] at this
        simpa [mul_assoc] using this
      have hyX : (y : d.ambient) = ((w.1, algebraMap F _ w.2) : d.ambient) +
          ((h : d.ambientˣ) : d.ambient) * Y * ((h⁻¹ : d.ambientˣ) : d.ambient) := by
        rw [← hXY]
        exact d.eq_pair_add_toSO_symm_pair_zero hyl
      have hval : ((((e₁ y : ↥Ω₁) : ↥d.G) : d.ambientˣ) : d.ambient) =
          (((a : d.ambientˣ) : d.ambient)) *
            ((((e ⟨_, hXω⟩ : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) := by
        rw [he₁, he, hyX, hU'add w (d.fst_mem_evenOdd_of_mem_lie hyl) hwU h Y hY.2 hYl, hav,
          ← hXY]
      have he₁y : ((e₁ y : ↥Ω₁) : ↥d.G) = (⟨a, ha⟩ : ↥d.AG) * ((e ⟨_, hXω⟩ : ↥Ω₀) : ↥d.G) :=
        Subtype.ext (Units.ext hval)
      show (a₀ : ↥d.G) * ((e₁ y : ↥Ω₁) : ↥d.G) ∈ s
      rw [he₁y, ← mul_assoc]
      exact hmem
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hΨc hΨi hΨo

/-! ## `dg = c · da dX` on `A_G(F)·Ω₀` -/

/-- **`dg = c · da dX` on `A_G(F)·Ω₀` for the slice chart** (`W` a hyperbolic plane; Thesis §12.4,
BP §3.3, Waldspurger 2010 §3.1): there is a neighbourhood `ω₀` of `0` such that for every closed
slice neighbourhood `ω ∋ 0` with `exp : ω ≃ Ω₀` injective modulo `A_G(F)` whose elements are
conjugate into `ω₀`, and every Haar measure `da` on `A_G(F)`, the Haar measure of `G(F)` restricted
to `A_G(F)·Ω₀` is `c` times the image of `da × dX|_{σ⁻¹(ω)}` under `(a, X) ↦ a e^{σ X}`, `dX` the
self-dual measure of `(so(V), b_V)`, for some `c ∈ (0, ∞)`.  As
`exists_nhds_haar_restrict_AG_mul_exp_eq`, with `𝔷` replaced by `Lie(A_G)` and `𝔤⁰` by `so(V)`. -/
theorem exists_nhds_haar_restrict_AG_mul_exp_slice (ψ : NontrivialAddChar F)
    (hW : IsHypPlane d.QW) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      (∀ X ∈ ω, ((X : ↥d.lieZero) : d.ambient).1 = 0) →
      (∃ U : Set ↥d.lieZero, IsOpen U ∧ ω = {X | ((X : ↥d.lieZero) : d.ambient).1 = 0} ∩ U) →
      IsClosed ω → (0 : ↥d.lieZero) ∈ ω →
      (∀ g ∈ Ω₀, ∀ g' ∈ Ω₀, ∀ a ∈ d.AG, g = a * g' → g = g') →
      d.IsConjSmall ω₀ ω → ∀ (e : ↥ω ≃ₜ ↥Ω₀),
      (∀ X : ↥ω, ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
        expA F ((X : ↥d.lieZero) : d.ambient)) →
      ∀ (μA : Measure ↥d.AG) [μA.IsHaarMeasure], ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧
        (Measure.haar : Measure ↥d.G).restrict ((d.AG : Set ↥d.G) * Ω₀) =
          c • Measure.map (fun p : ↥d.AG × ↥((fun X : ↥d.luoOf.soV =>
              d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩) ⁻¹' ω) =>
            (p.1 : ↥d.G) * ((e ⟨_, p.2.2⟩ : ↥Ω₀) : ↥d.G))
            (μA.prod ((selfDualHaar d.luoOf.soV d.luoOf.bV ψ).comap Subtype.val)) := by
  classical
  letI := isTopologicalRing_of_moduleTopology F d.ambient
  haveI := t2Space_of_moduleTopology F d.ambient
  haveI := isTopologicalAddGroup_lieSubalgebra d.lie
  haveI := isModuleTopology_lieSubalgebra (F := F) d.lie
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology d.lie
  haveI := t2Space_of_moduleTopology F d.luoOf.EndV
  haveI := isModuleTopology_lieSubalgebra (F := F) d.luoOf.soV
  haveI := isTopologicalAddGroup_lieSubalgebra d.luoOf.soV
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology d.luoOf.soV
  haveI := (isSelfDual_selfDualHaar_of_nondegenerate d.luoOf.soV
    (d.luoOf.restrictForm_soV_nondegenerate hW) ψ).1
  obtain ⟨ω₀T, hω₀T, hT1⟩ := d.exists_nhds_isOpenEmbedding_AG_mul_exp_slice hW
  obtain ⟨ν, hν, ω₀ν, hω₀ν, hνS⟩ := d.exists_isAddHaarMeasure_haar_expA_of_conj_small
  obtain ⟨U, hU, hUadd⟩ := d.exists_nhds_expA_pair_algebraMap_add_conj hW
  obtain ⟨V, hV0, hVV⟩ := exists_nhds_zero_half hω₀ν
  obtain ⟨r, hr0, -, -, hiso, -⟩ := exists_expA_isometry F (A := d.ambient) Filter.univ_mem
  obtain ⟨U6, hU6, -, hcont6⟩ := exists_nhds_continuousOn_expA F (A := d.ambient)
  refine ⟨ω₀T ∩ V ∩ U, inter_mem (inter_mem hω₀T hV0) hU,
    fun ω Ω₀ h1 hUω hωc h0 hinj hsmall e he μA _ => ?_⟩
  set μS := selfDualHaar d.luoOf.soV d.luoOf.bV ψ with hμSdef
  set σ : ↥d.luoOf.soV → ↥d.lieZero := fun X => d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ with hσ
  have hσc : Continuous σ := d.continuous_toSO_symm_pair_zero
  set P' : Set ↥d.luoOf.soV := σ ⁻¹' ω with hP'def
  set Ψ : ↥d.AG × ↥P' → ↥d.G := fun p => (p.1 : ↥d.G) * ((e ⟨_, p.2.2⟩ : ↥Ω₀) : ↥d.G)
    with hΨdef
  have hΨ : IsOpenEmbedding Ψ :=
    hT1 ω Ω₀ hUω hinj (IsConjSmall.mono d hsmall fun _ h => h.1.1) e he
  have hΨm : MeasurableEmbedding Ψ := hΨ.measurableEmbedding
  have hP'o : IsOpen P' := d.isOpen_preimage_toSO_symm_pair_zero hUω
  have hP'c : IsClosed P' := hωc.preimage hσc
  have hP'm : MeasurableSet P' := hP'o.measurableSet
  have hσ0 : σ 0 = 0 := by
    have h := d.toSO_symm_pair_zero_injective.eq_iff (a := 0) (b := 0)
    apply d.toSO.injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · show (0 : Module.End F d.luoOf.W) = (d.toSO 0 : d.luoOf.Amb).1
      rw [show d.toSO 0 = 0 from d.toSOLinEquiv.map_zero]; rfl
    · show ((0 : ↥d.luoOf.soV) : d.luoOf.EndV) = (d.toSO 0 : d.luoOf.Amb).2
      rw [show d.toSO 0 = 0 from d.toSOLinEquiv.map_zero]; rfl
  have h0P' : (0 : ↥d.luoOf.soV) ∈ P' := by
    show σ 0 ∈ ω
    rw [hσ0]; exact h0
  have hvalm : MeasurableEmbedding (Subtype.val : ↥P' → ↥d.luoOf.soV) :=
    MeasurableEmbedding.subtypeVal hP'm
  set ν₀ : Measure ↥P' := μS.comap Subtype.val with hν₀def
  have hν₀ : ∀ Q : Set ↥P', ν₀ Q = μS (Subtype.val '' Q) := fun Q => hvalm.comap_apply _ Q
  -- the coordinates `z(Y) = (Y_W, t·1)` and `π(Y) = ad_V(Y_V)` of `𝔤 = Lie(A_G) ⊕ σ(so(V))`
  have hzmem : ∀ Y : ↥d.lie, (((Y : d.ambient).1,
      algebraMap F (CliffordAlgebra d.QV) (d.cenCoord (Y : d.ambient)).2) : d.ambient) ∈ d.lie :=
    fun Y => ⟨Y.2.1, by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (gspin d.QV).smul_mem _ (one_mem_gspin d.QV)⟩
  let z : ↥d.lie → ↥d.lie := fun Y => ⟨_, hzmem Y⟩
  have hcaL : Continuous fun w : CliffordAlgebra d.QW × F =>
      ((w.1, algebraMap F (CliffordAlgebra d.QV) w.2) : d.ambient) :=
    _root_.continuous_fst.prodMk
      ((IsModuleTopology.continuous_of_linearMap
        (Algebra.linearMap F (CliffordAlgebra d.QV))).comp _root_.continuous_snd)
  have hzc : Continuous z := by
    refine Continuous.subtype_mk ?_ _
    exact hcaL.comp ((_root_.continuous_fst.comp continuous_subtypeVal).prodMk
      (_root_.continuous_snd.comp (d.continuous_cenCoord.comp continuous_subtypeVal)))
  have hz0 : z 0 = 0 := by
    apply Subtype.ext
    show (((0 : d.ambient).1, algebraMap F _ (d.cenCoord 0).2) : d.ambient) = 0
    rw [d.cenCoord_zero]; exact Prod.ext rfl (map_zero _)
  let π : ↥d.lie → ↥d.luoOf.soV := fun Y => ⟨adV d.QV (Y : d.ambient).2, d.adV_snd_mem_soV Y.2⟩
  have hπc : Continuous π := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun Y : d.ambient => adV d.QV Y.2 :=
      (IsModuleTopology.continuous_of_linearMap (adV d.QV)).comp _root_.continuous_snd
    exact h1.comp continuous_subtypeVal
  have hYzπ : ∀ Y : ↥d.lie, (Y : d.ambient) = ((z Y : ↥d.lie) : d.ambient) +
      ((σ (π Y) : ↥d.lieZero) : d.ambient) := fun Y =>
    d.eq_pair_add_toSO_symm_pair_zero Y.2
  have hσl : ∀ X : ↥d.luoOf.soV, ((σ X : ↥d.lieZero) : d.ambient) ∈ d.lie := fun X =>
    d.lieZero_le_lie (σ X).2
  -- `z` and `π` on `z Y₀ + σ X`
  have hzadd : ∀ (Y₀ : ↥d.lie) (X : ↥d.luoOf.soV)
      (h : ((z Y₀ : ↥d.lie) : d.ambient) + ((σ X : ↥d.lieZero) : d.ambient) ∈ d.lie),
      z ⟨_, h⟩ = z Y₀ ∧ π ⟨_, h⟩ = X := by
    intro Y₀ X h
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · show ((((z Y₀ : ↥d.lie) : d.ambient) + ((σ X : ↥d.lieZero) : d.ambient)).1,
        algebraMap F _ (d.cenCoord (((z Y₀ : ↥d.lie) : d.ambient) +
          ((σ X : ↥d.lieZero) : d.ambient))).2) = ((z Y₀ : ↥d.lie) : d.ambient)
      rw [d.fst_pair_add_toSO_symm, d.cenCoord_snd_pair_add_toSO_symm]
    · exact d.adV_snd_pair_add_toSO_symm _ _ X
  -- `z (σ X + Y) = z Y` and `π (σ X + Y) = X + π Y`
  have hcen0 : ∀ X : ↥d.luoOf.soV, d.cenCoord ((σ X : ↥d.lieZero) : d.ambient) = 0 := by
    intro X
    unfold cenCoord
    rw [d.trPair_eq_zero_of_mem_lie0 (d.mem_lieZero.1 (σ X).2), mul_zero]
  have hztr : ∀ (X : ↥d.luoOf.soV) (Y : ↥d.lie), z (⟨_, hσl X⟩ + Y) = z Y := by
    intro X Y
    apply Subtype.ext
    show (((((σ X : ↥d.lieZero) : d.ambient) + (Y : d.ambient)).1,
      algebraMap F _ (d.cenCoord (((σ X : ↥d.lieZero) : d.ambient) + (Y : d.ambient))).2) :
        d.ambient) = (((Y : d.ambient).1, algebraMap F _ (d.cenCoord (Y : d.ambient)).2))
    have hc : d.cenCoord (((σ X : ↥d.lieZero) : d.ambient) + (Y : d.ambient)) =
        d.cenCoord (Y : d.ambient) := by
      have := hcen0 X
      unfold cenCoord at this ⊢
      rw [trPair_add, mul_add, this, zero_add]
    rw [hc, Prod.fst_add, d.fst_toSO_symm_pair_zero, zero_add]
  have hπtr : ∀ (X : ↥d.luoOf.soV) (Y : ↥d.lie), π (⟨_, hσl X⟩ + Y) = X + π Y := by
    intro X Y
    apply Subtype.ext
    have h : adV d.QV (((σ X : ↥d.lieZero) : d.ambient) + (Y : d.ambient)).2 =
        adV d.QV ((σ X : ↥d.lieZero) : d.ambient).2 + adV d.QV (Y : d.ambient).2 := by
      rw [Prod.snd_add, map_add]
    rw [← sliceVLin_apply d ((σ X : ↥d.lieZero) : d.ambient), d.sliceVLin_toSO_symm_pair_zero] at h
    exact h
  -- the compact neighbourhood `B` of `0` in `𝔤` (for the coordinate `z`) and `E₀ = e^{z(B)}`
  have hcw : Continuous fun Y : ↥d.lie =>
      (((Y : d.ambient).1, (d.cenCoord (Y : d.ambient)).2) : CliffordAlgebra d.QW × F) :=
    (_root_.continuous_fst.comp continuous_subtypeVal).prodMk
      (_root_.continuous_snd.comp (d.continuous_cenCoord.comp continuous_subtypeVal))
  have hcw0 : Tendsto (fun Y : ↥d.lie =>
      (((Y : d.ambient).1, (d.cenCoord (Y : d.ambient)).2) : CliffordAlgebra d.QW × F))
      (𝓝 0) (𝓝 0) := by
    convert hcw.tendsto 0 using 2
    refine (Prod.ext ?_ ?_).symm
    · rfl
    · show (d.cenCoord 0).2 = 0
      rw [d.cenCoord_zero]; rfl
  have hz0' : Tendsto (fun Y : ↥d.lie => ((z Y : ↥d.lie) : d.ambient)) (𝓝 0) (𝓝 0) := by
    have := (continuous_subtypeVal.comp hzc).tendsto 0
    rw [Function.comp_apply, hz0, ZeroMemClass.coe_zero] at this
    exact this
  have hWF : {Y : ↥d.lie | ((z Y : ↥d.lie) : d.ambient) ∈ V ∩ U ∩ U6 ∩
      {Y' | ‖lmulPi F Y'‖ ≤ r} ∧ ∃ a ∈ d.AG, ((a : d.ambientˣ) : d.ambient) =
        expA F ((z Y : ↥d.lie) : d.ambient)} ∈ 𝓝 (0 : ↥d.lie) := by
    filter_upwards [hz0' (inter_mem (inter_mem (inter_mem hV0 hU) hU6)
      (lmulPi_ball_mem_nhds F hr0)), hcw0 (d.eventually_expA_pair_algebraMap_mem_AG hW)]
      with Y h1 h2
    exact ⟨h1, h2 Y.2.1⟩
  obtain ⟨B, hB0, hBWF, hBc⟩ := local_compact_nhds hWF
  have hemb : IsEmbedding fun a : ↥d.AG => (((a : ↥d.G) : d.ambientˣ) : d.ambient) :=
    (isEmbedding_units_val F).comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hzz : ∀ Y : ↥d.lie, z (z Y) = z Y := fun Y => by
    apply Subtype.ext
    have h := d.cenCoord_snd_pair_algebraMap_add (w := (Y : d.ambient).1)
      (t := (d.cenCoord (Y : d.ambient)).2) d.lie0.zero_mem
    rw [add_zero] at h
    refine Prod.ext rfl ?_
    show algebraMap F _ (d.cenCoord (((Y : d.ambient).1,
      algebraMap F _ (d.cenCoord (Y : d.ambient)).2) : d.ambient)).2 =
        algebraMap F _ (d.cenCoord (Y : d.ambient)).2
    rw [h]
  set Bz : Set ↥d.lie := B ∩ {Y | z Y = Y} with hBzdef
  have hBzc : IsCompact Bz := hBc.inter_right (isClosed_eq hzc continuous_id)
  set E₀ : Set ↥d.AG := {a | ∃ Y ∈ Bz, (((a : ↥d.G) : d.ambientˣ) : d.ambient) =
    expA F ((z Y : ↥d.lie) : d.ambient)} with hE₀def
  have hE₀c : IsCompact E₀ := by
    have himc : IsCompact ((fun Y => expA F ((z Y : ↥d.lie) : d.ambient)) '' Bz) :=
      hBzc.image_of_continuousOn (hcont6.comp (continuous_subtypeVal.comp hzc).continuousOn
        fun Y hY => (hBWF hY.1).1.1.2)
    have hsub : (fun Y => expA F ((z Y : ↥d.lie) : d.ambient)) '' Bz ⊆
        Set.range fun a : ↥d.AG => (((a : ↥d.G) : d.ambientˣ) : d.ambient) := by
      rintro _ ⟨Y, hY, rfl⟩
      obtain ⟨a, ha, hav⟩ := (hBWF hY.1).2
      exact ⟨⟨a, ha⟩, hav⟩
    have e0 : E₀ = (fun a : ↥d.AG => (((a : ↥d.G) : d.ambientˣ) : d.ambient)) ⁻¹'
        ((fun Y => expA F ((z Y : ↥d.lie) : d.ambient)) '' Bz) := by
      ext a
      simp only [hE₀def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨Y, hY, h⟩ => ⟨Y, hY, h.symm⟩, fun ⟨Y, hY, h⟩ => ⟨Y, hY, h.symm⟩⟩
    rw [e0]
    exact (hemb.isInducing.isCompact_preimage_iff hsub).2 himc
  -- `e^{z Y₀ + σ X} = e^{z Y₀} e^{σ X}` for `Y₀ ∈ B`, `X ∈ σ⁻¹(ω)`
  have hdec : ∀ Y₀ ∈ B, ∀ X : ↥P', expA F (((z Y₀ : ↥d.lie) : d.ambient) +
      ((σ X : ↥d.lieZero) : d.ambient)) =
      expA F ((z Y₀ : ↥d.lie) : d.ambient) * expA F ((σ X : ↥d.lieZero) : d.ambient) := by
    intro Y₀ hY₀ X
    obtain ⟨h, Y, hY, hXY⟩ := hsmall _ X.2
    have hYl : Y ∈ d.lie := by
      have := d.conj_mem_lie h⁻¹ (hσl X)
      rw [hXY] at this
      simpa [mul_assoc] using this
    rw [hXY]
    exact hUadd ((Y₀ : d.ambient).1, (d.cenCoord (Y₀ : d.ambient)).2)
      (d.fst_mem_evenOdd_of_mem_lie Y₀.2) (hBWF hY₀).1.1.1.2 h Y hY.2 hYl
  -- `SB = z⁻¹(B)` and `S Q = SB ∩ π⁻¹(Q)`
  set SB : Set ↥d.lie := z ⁻¹' B with hSBdef
  have hSBm : MeasurableSet SB := (hBc.isClosed.preimage hzc).measurableSet
  have hzB : ∀ Y ∈ SB, ((z Y : ↥d.lie) : d.ambient) ∈ V ∩ U ∩ U6 ∩ {Y' | ‖lmulPi F Y'‖ ≤ r} ∧
      ∃ a ∈ d.AG, ((a : d.ambientˣ) : d.ambient) = expA F ((z Y : ↥d.lie) : d.ambient) :=
    fun Y hY => hzz Y ▸ hBWF hY
  set S : Set ↥P' → Set ↥d.lie := fun Q => SB ∩ π ⁻¹' (Subtype.val '' Q) with hSdef
  set img : Set ↥d.lie → Set ↥d.G := fun S => {h : ↥d.G | ∃ Y ∈ S,
    ((h : d.ambientˣ) : d.ambient) = expA F (Y : d.ambient)} with himgdef
  have hpt : ∀ Y : ↥d.lie, Y ∈ SB → ∀ hX : π Y ∈ P', ∃ a : ↥d.AG, a ∈ E₀ ∧
      (((a : ↥d.G) : d.ambientˣ) : d.ambient) = expA F ((z Y : ↥d.lie) : d.ambient) ∧
      ((Ψ (a, ⟨π Y, hX⟩) : d.ambientˣ) : d.ambient) = expA F (Y : d.ambient) := by
    intro Y hY hX
    obtain ⟨a, ha, hav⟩ := (hzB Y hY).2
    refine ⟨⟨a, ha⟩, ⟨z Y, ⟨hY, hzz Y⟩, by rw [hzz]; exact hav⟩, hav, ?_⟩
    · show ((a : d.ambientˣ) : d.ambient) * ((((e ⟨_, hX⟩ : ↥Ω₀) : ↥d.G) : d.ambientˣ) :
        d.ambient) = _
      have h := hdec _ hY ⟨π Y, hX⟩
      rw [hzz] at h
      rw [he, hav, ← h, ← hYzπ]
  -- (I) `e^{E₀ × Q} = exp(S Q)`
  have himgP : ∀ Q : Set ↥P', Ψ '' (E₀ ×ˢ Q) = img (S Q) := by
    intro Q
    ext h
    constructor
    · rintro ⟨⟨a, X⟩, ⟨⟨Y₀, ⟨hY₀B, hY₀z⟩, haY⟩, hXQ⟩, rfl⟩
      have hYl : ((z Y₀ : ↥d.lie) : d.ambient) + ((σ X : ↥d.lieZero) : d.ambient) ∈ d.lie :=
        add_mem (z Y₀).2 (hσl X)
      obtain ⟨hz', hπ'⟩ := hzadd Y₀ X hYl
      refine ⟨⟨_, hYl⟩, ⟨?_, X, hXQ, hπ'.symm⟩, ?_⟩
      · show z ⟨_, hYl⟩ ∈ B
        rw [hz', hY₀z]; exact hY₀B
      · show ((a : d.ambientˣ) : d.ambient) * ((((e ⟨_, X.2⟩ : ↥Ω₀) : ↥d.G) : d.ambientˣ) :
          d.ambient) = _
        rw [he, haY, hdec Y₀ hY₀B X]
    · rintro ⟨Y, ⟨hYB, X, hXQ, hXπ⟩, hh⟩
      have hX : π Y ∈ P' := hXπ ▸ X.2
      obtain ⟨a, haE, -, ha⟩ := hpt Y hYB hX
      have hXX : (⟨π Y, hX⟩ : ↥P') = X := Subtype.ext hXπ.symm
      refine ⟨(a, X), ⟨haE, hXQ⟩, ?_⟩
      rw [← hXX]
      exact Subtype.ext (Units.ext (ha.trans hh.symm))
  -- (II) `dg(exp(S Q)) = ν(S Q)`
  have hSm : ∀ Q : Set ↥P', MeasurableSet Q → MeasurableSet (S Q) := fun Q hQ =>
    hSBm.inter ((hvalm.measurableSet_image.2 hQ).preimage hπc.measurable)
  have hνP : ∀ Q : Set ↥P', MeasurableSet Q →
      MeasurableSet (img (S Q)) ∧ ν (S Q) = (Measure.haar : Measure ↥d.G) (img (S Q)) := by
    intro Q hQ
    refine hνS (S Q) (hSm Q hQ) ?_ ?_
    · rintro Y ⟨hYB, X, -, hXπ⟩
      obtain ⟨h, Y', hY', hXY'⟩ := hsmall _ X.2
      refine ⟨h, ((z Y : ↥d.lie) : d.ambient) + Y', hVV _ (hzB Y hYB).1.1.1.1 _ hY'.1.2, ?_⟩
      rw [show ((z Y : ↥d.lie) : d.ambient) = ((Y : d.ambient).1,
          algebraMap F _ (d.cenCoord (Y : d.ambient)).2) from rfl,
        d.conj_pair_algebraMap_add hW h (d.fst_mem_evenOdd_of_mem_lie Y.2), ← hXY', hXπ]
      exact hYzπ Y
    · rintro Y ⟨hYB, X, -, hXπ⟩ Y' ⟨hY'B, X', -, hXπ'⟩ hYY
      have hX : π Y ∈ P' := hXπ ▸ X.2
      have hX' : π Y' ∈ P' := hXπ' ▸ X'.2
      obtain ⟨a, -, haw, ha⟩ := hpt Y hYB hX
      obtain ⟨a', -, haw', ha'⟩ := hpt Y' hY'B hX'
      have hΨeq := hΨ.injective (a₁ := (a, ⟨π Y, hX⟩)) (a₂ := (a', ⟨π Y', hX'⟩))
        (Subtype.ext (Units.ext (by rw [ha, ha', hYY])))
      simp only [Prod.mk.injEq] at hΨeq
      obtain ⟨haa, hXX⟩ := hΨeq
      have hexp : expA F ((z Y : ↥d.lie) : d.ambient) = expA F ((z Y' : ↥d.lie) : d.ambient) := by
        rw [← haw, ← haw', haa]
      have hzz' : ((z Y : ↥d.lie) : d.ambient) = ((z Y' : ↥d.lie) : d.ambient) := by
        have h0 := hiso _ _ (hzB Y hYB).1.2 (hzB Y' hY'B).1.2
        rw [hexp, sub_self, lmulPi_zero, norm_zero] at h0
        exact sub_eq_zero.mp (lmulPi_injective F (by
          rw [norm_eq_zero.mp h0.symm, lmulPi_zero]))
      have hππ : π Y = π Y' := congrArg Subtype.val hXX
      apply Subtype.ext
      rw [hYzπ Y, hYzπ Y', hzz', hππ]
  -- (III) `Q ↦ ν(S Q)` is translation invariant on `so(V)`, hence `c₁ · dX`
  set m' : Measure ↥d.luoOf.soV := Measure.map π (ν.restrict SB) with hm'def
  have hm'Q : ∀ Q : Set ↥d.luoOf.soV, MeasurableSet Q → m' Q = ν (SB ∩ π ⁻¹' Q) := by
    intro Q hQ
    rw [hm'def, Measure.map_apply hπc.measurable hQ,
      Measure.restrict_apply (hQ.preimage hπc.measurable), Set.inter_comm]
  haveI : m'.IsAddLeftInvariant := ⟨fun X => by
    ext Q hQ
    rw [Measure.map_apply (measurable_const_add X) hQ,
      hm'Q _ (hQ.preimage (measurable_const_add X)), hm'Q Q hQ]
    set ιX : ↥d.lie := ⟨_, hσl X⟩
    have e1 : SB ∩ π ⁻¹' ((fun Z => X + Z) ⁻¹' Q) = (fun Y => ιX + Y) ⁻¹' (SB ∩ π ⁻¹' Q) := by
      ext Y
      simp only [Set.mem_inter_iff, Set.mem_preimage, hSBdef, hztr X Y, hπtr X Y, ιX]
    rw [e1, measure_preimage_add]⟩
  have hL : Continuous fun p : ↥d.lie × ↥d.luoOf.soV =>
      (⟨((z p.1 : ↥d.lie) : d.ambient) + ((σ p.2 : ↥d.lieZero) : d.ambient),
        add_mem (z p.1).2 (hσl p.2)⟩ : ↥d.lie) :=
    (((continuous_subtypeVal.comp hzc).comp _root_.continuous_fst).add
      ((continuous_subtypeVal.comp hσc).comp _root_.continuous_snd)).subtype_mk _
  haveI : IsFiniteMeasureOnCompacts m' := ⟨fun K hK => by
    rw [hm'Q K hK.measurableSet]
    refine lt_of_le_of_lt (measure_mono ?_) ((hBc.prod hK).image hL).measure_lt_top
    rintro Y ⟨hYB, hYK⟩
    refine ⟨(z Y, π Y), ⟨hYB, hYK⟩, Subtype.ext ?_⟩
    show ((z (z Y) : ↥d.lie) : d.ambient) + ((σ (π Y) : ↥d.lieZero) : d.ambient) = Y
    rw [hzz, ← hYzπ]⟩
  set c₁ : NNReal := Measure.addHaarScalarFactor m' μS with hc₁def
  have hm'eq : m' = c₁ • μS := Measure.isAddLeftInvariant_eq_smul m' μS
  have hc₁0 : c₁ ≠ 0 := by
    intro h0
    have hm0 : m' Set.univ = 0 := by rw [hm'eq, h0, zero_smul]; rfl
    rw [hm'Q _ MeasurableSet.univ, Set.preimage_univ, Set.inter_univ] at hm0
    have hopen : IsOpen {Y : ↥d.lie | z Y ∈ interior B} := isOpen_interior.preimage hzc
    have h0mem : (0 : ↥d.lie) ∈ {Y : ↥d.lie | z Y ∈ interior B} := by
      show z 0 ∈ interior B
      rw [hz0]; exact mem_interior_iff_mem_nhds.mpr hB0
    exact (hopen.measure_pos ν ⟨0, h0mem⟩).ne'
      (measure_mono_null (fun Y (hY : z Y ∈ interior B) =>
        (show Y ∈ SB from interior_subset (s := B) hY)) hm0)
  have hνSQ : ∀ Q : Set ↥P', MeasurableSet Q → ν (S Q) = c₁ * ν₀ Q := by
    intro Q hQ
    have h := hm'Q _ (hvalm.measurableSet_image.2 hQ)
    rw [hm'eq, Measure.coe_nnreal_smul_apply] at h
    rw [hν₀, h]
  -- (IV) `dg(e^{E₀ × Q}) = c₁ dX(Q)`
  have hMP : ∀ Q : Set ↥P', MeasurableSet Q →
      (Measure.haar : Measure ↥d.G) (Ψ '' (E₀ ×ˢ Q)) = c₁ * ν₀ Q := fun Q hQ => by
    rw [himgP, ← (hνP Q hQ).2, hνSQ Q hQ]
  -- (V) the rectangles
  set M : Measure (↥d.AG × ↥P') := Measure.comap Ψ (Measure.haar : Measure ↥d.G) with hMdef
  have hM : ∀ T, M T = (Measure.haar : Measure ↥d.G) (Ψ '' T) := fun T => hΨm.comap_apply _ T
  set D : Set (Set ↥P') := {Q | MeasurableSet Q ∧ ∃ K : Set ↥d.luoOf.soV, IsCompact K ∧
    Q ⊆ Subtype.val ⁻¹' K} with hDdef
  have hcptP : ∀ K : Set ↥d.luoOf.soV, IsCompact K → IsCompact (Subtype.val ⁻¹' K : Set ↥P') :=
    fun K hK => hP'c.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hκ : ∀ Q ∈ D, ∃ κ : NNReal, ∀ E : Set ↥d.AG, MeasurableSet E →
      M (E ×ˢ Q) = κ * μA E := by
    rintro Q ⟨hQ, K, hK, hQK⟩
    set mP : Measure ↥d.AG := Measure.map Prod.fst (M.restrict (Set.univ ×ˢ Q)) with hmPdef
    have hmP : ∀ E, MeasurableSet E → mP E = M (E ×ˢ Q) := by
      intro E hE
      rw [hmPdef, Measure.map_apply measurable_fst hE, Measure.restrict_apply (measurable_fst hE)]
      congr 1
      ext x
      simp [Set.mem_prod]
    haveI : mP.IsMulLeftInvariant := ⟨fun a => by
      ext E hE
      rw [Measure.map_apply (measurable_const_mul a) hE,
        hmP _ (hE.preimage (measurable_const_mul a)), hmP E hE, hM, hM]
      have e1 : Ψ '' (((fun b => a * b) ⁻¹' E) ×ˢ Q) =
          (fun g => (a : ↥d.G) * g) ⁻¹' (Ψ '' (E ×ˢ Q)) := by
        ext g
        constructor
        · rintro ⟨⟨b, X⟩, ⟨hb, hX⟩, rfl⟩
          exact ⟨(a * b, X), ⟨hb, hX⟩, by simp [hΨdef, mul_assoc]⟩
        · rintro ⟨⟨b, X⟩, ⟨hb, hX⟩, hg⟩
          refine ⟨(a⁻¹ * b, X), ⟨by simpa using hb, hX⟩, ?_⟩
          simp only [hΨdef, Subgroup.coe_mul, Subgroup.coe_inv] at hg ⊢
          rw [mul_assoc, hg, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [e1, measure_preimage_mul]⟩
    haveI : IsFiniteMeasureOnCompacts mP := ⟨fun K' hK' => by
      rw [hmP K' hK'.measurableSet, hM]
      exact lt_of_le_of_lt (measure_mono (Set.image_mono (Set.prod_mono le_rfl hQK)))
        ((hK'.prod (hcptP K hK)).image hΨ.continuous).measure_lt_top⟩
    refine ⟨Measure.haarScalarFactor mP μA, fun E hE => ?_⟩
    have h := congrArg (fun m : Measure ↥d.AG => m E) (Measure.isMulLeftInvariant_eq_smul mP μA)
    rw [← hmP E hE, h, Measure.coe_nnreal_smul_apply]
  have hE₀m : MeasurableSet E₀ := hE₀c.isClosed.measurableSet
  have hE₀top : μA E₀ ≠ ⊤ := hE₀c.measure_lt_top.ne
  obtain ⟨K₁, hK₁c, hK₁0⟩ := exists_compact_mem_nhds (0 : ↥d.luoOf.soV)
  have hP₁D : (Subtype.val ⁻¹' K₁ : Set ↥P') ∈ D :=
    ⟨hK₁c.isClosed.measurableSet.preimage measurable_subtypeVal, K₁, hK₁c, le_rfl⟩
  have hν₀P₁ : ν₀ (Subtype.val ⁻¹' K₁) ≠ 0 := by
    rw [hν₀]
    have hsub : interior K₁ ∩ P' ⊆ Subtype.val '' (Subtype.val ⁻¹' K₁ : Set ↥P') :=
      fun X hX => ⟨⟨X, hX.2⟩, (interior_subset hX.1 : X ∈ K₁), rfl⟩
    intro h0
    exact ((isOpen_interior.inter hP'o).measure_pos μS
      ⟨0, mem_interior_iff_mem_nhds.mpr hK₁0, h0P'⟩).ne' (measure_mono_null hsub h0)
  have hE₀0 : μA E₀ ≠ 0 := by
    obtain ⟨κ, hκ1⟩ := hκ _ hP₁D
    have h := hκ1 E₀ hE₀m
    rw [hM, hMP _ hP₁D.1] at h
    intro h0
    rw [h0, mul_zero] at h
    exact mul_ne_zero (ENNReal.coe_ne_zero.2 hc₁0) hν₀P₁ h
  set c : ENNReal := (c₁ : ENNReal) * (μA E₀)⁻¹ with hcdef
  have hc0 : c ≠ 0 := mul_ne_zero (ENNReal.coe_ne_zero.2 hc₁0) (ENNReal.inv_ne_zero.2 hE₀top)
  have hctop : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.2 hE₀0)
  have hrect : ∀ E : Set ↥d.AG, MeasurableSet E → ∀ Q ∈ D, M (E ×ˢ Q) = μA E * (c • ν₀) Q := by
    intro E hE Q hQD
    obtain ⟨κ, hκQ⟩ := hκ Q hQD
    have h0 := hκQ E₀ hE₀m
    rw [hM, hMP Q hQD.1] at h0
    rw [hκQ E hE, smul_apply, smul_eq_mul, hcdef]
    have h1 : (c₁ : ENNReal) * (μA E₀)⁻¹ * ν₀ Q = κ := by
      rw [mul_right_comm, h0, mul_assoc, ENNReal.mul_inv_cancel hE₀0 hE₀top, mul_one]
    rw [h1, mul_comm]
  -- (VI) the rectangles determine the measure
  have hspan0 : ν₀.FiniteSpanningSetsIn D :=
    { set := fun n => Subtype.val ⁻¹' compactCovering ↥d.luoOf.soV n
      set_mem := fun n => ⟨(isCompact_compactCovering _ n).isClosed.measurableSet.preimage
        measurable_subtypeVal, _, isCompact_compactCovering _ n, le_rfl⟩
      finite := fun n => by
        rw [hν₀]
        exact lt_of_le_of_lt (measure_mono (Set.image_preimage_subset _ _))
          (isCompact_compactCovering _ n).measure_lt_top
      spanning := by rw [← Set.preimage_iUnion, iUnion_compactCovering, Set.preimage_univ] }
  haveI : SigmaFinite ν₀ := hspan0.sigmaFinite
  have hspan : (c • ν₀).FiniteSpanningSetsIn D :=
    { set := hspan0.set
      set_mem := hspan0.set_mem
      finite := fun n => by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hctop) (hspan0.finite n)
      spanning := hspan0.spanning }
  have hDpi : IsPiSystem D := by
    rintro Q ⟨hQ, K, hK, hQK⟩ Q' ⟨hQ', -, -, -⟩ -
    exact ⟨hQ.inter hQ', K, hK, Set.inter_subset_left.trans hQK⟩
  have hDgen : MeasurableSpace.generateFrom D = (inferInstance : MeasurableSpace ↥P') := by
    refine le_antisymm (MeasurableSpace.generateFrom_le fun Q hQ => hQ.1) fun Q hQ => ?_
    have e : Q = ⋃ n, Q ∩ Subtype.val ⁻¹' compactCovering ↥d.luoOf.soV n := by
      rw [← Set.inter_iUnion, ← Set.preimage_iUnion, iUnion_compactCovering, Set.preimage_univ,
        Set.inter_univ]
    rw [e]
    exact MeasurableSet.iUnion fun n => MeasurableSpace.measurableSet_generateFrom
      ⟨hQ.inter ((isCompact_compactCovering _ n).isClosed.measurableSet.preimage
        measurable_subtypeVal), _, isCompact_compactCovering _ n, Set.inter_subset_right⟩
  have hprod : μA.prod (c • ν₀) = M :=
    Measure.prod_eq_generateFrom MeasurableSpace.generateFrom_measurableSet hDgen
      MeasurableSpace.isPiSystem_measurableSet hDpi μA.toFiniteSpanningSetsIn hspan
      fun E hE Q hQ => hrect E hE Q hQ
  -- (VII) conclusion
  have hrange : Set.range Ψ = (d.AG : Set ↥d.G) * Ω₀ := by
    ext g
    constructor
    · rintro ⟨⟨a, X⟩, rfl⟩
      exact ⟨a, a.2, _, (e _).2, rfl⟩
    · rintro ⟨a, ha, y, hy, rfl⟩
      set X := e.symm ⟨y, hy⟩ with hXdef
      obtain ⟨M', hM'⟩ := d.exists_toSO_symm_pair_zero_eq (h1 _ X.2)
      have hM'P : M' ∈ P' := by
        show σ M' ∈ ω
        rw [show σ M' = _ from hM']; exact X.2
      refine ⟨(⟨a, ha⟩, ⟨M', hM'P⟩), ?_⟩
      show (a : ↥d.G) * ((e ⟨σ M', hM'P⟩ : ↥Ω₀) : ↥d.G) = a * y
      have : (⟨σ M', hM'P⟩ : ↥ω) = X := Subtype.ext hM'
      rw [this, hXdef, Homeomorph.apply_symm_apply]
  refine ⟨c, hc0, hctop, ?_⟩
  rw [← hrange, ← hΨm.map_comap, ← hMdef, ← hprod, Measure.prod_smul_right,
    Measure.map_smul _ hΨm.measurable.aemeasurable]

/-- **The slice chart** (`W` a hyperbolic plane; Thesis §12.4): `(a, X) ↦ a e^{σ X}` is an open
embedding of `A_G(F) × σ⁻¹(ω)` into `G(F)`, and `dg = c · da dX` on its image `A_G(F)·Ω₀`, `dX` the
self-dual measure of `(so(V), b_V)`, `0 < c < ∞`. -/
theorem exists_nhds_chart_slice (ψ : NontrivialAddChar F) (hW : IsHypPlane d.QW) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      (∀ X ∈ ω, ((X : ↥d.lieZero) : d.ambient).1 = 0) →
      (∃ U : Set ↥d.lieZero, IsOpen U ∧ ω = {X | ((X : ↥d.lieZero) : d.ambient).1 = 0} ∩ U) →
      IsClosed ω → (0 : ↥d.lieZero) ∈ ω →
      (∀ g ∈ Ω₀, ∀ g' ∈ Ω₀, ∀ a ∈ d.AG, g = a * g' → g = g') →
      d.IsConjSmall ω₀ ω → ∀ (e : ↥ω ≃ₜ ↥Ω₀),
      (∀ X : ↥ω, ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
        expA F ((X : ↥d.lieZero) : d.ambient)) →
      IsOpenEmbedding (fun p : ↥d.AG × ↥((fun X : ↥d.luoOf.soV =>
          d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩) ⁻¹' ω) =>
        (p.1 : ↥d.G) * ((e ⟨_, p.2.2⟩ : ↥Ω₀) : ↥d.G)) ∧
      ∀ (μA : Measure ↥d.AG) [μA.IsHaarMeasure], ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧
        (Measure.haar : Measure ↥d.G).restrict ((d.AG : Set ↥d.G) * Ω₀) =
          c • Measure.map (fun p : ↥d.AG × ↥((fun X : ↥d.luoOf.soV =>
              d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩) ⁻¹' ω) =>
            (p.1 : ↥d.G) * ((e ⟨_, p.2.2⟩ : ↥Ω₀) : ↥d.G))
            (μA.prod ((selfDualHaar d.luoOf.soV d.luoOf.bV ψ).comap Subtype.val)) := by
  obtain ⟨ω₁, hω₁, h₁⟩ := d.exists_nhds_isOpenEmbedding_AG_mul_exp_slice hW
  obtain ⟨ω₂, hω₂, h₂⟩ := d.exists_nhds_haar_restrict_AG_mul_exp_slice ψ hW
  exact ⟨ω₁ ∩ ω₂, inter_mem hω₁ hω₂, fun ω Ω₀ h1 hU hc h0 hinj hs e he =>
    ⟨h₁ ω Ω₀ hU hinj hs.of_inter_left e he,
      fun μA _ => h₂ ω Ω₀ h1 hU hc h0 hinj hs.of_inter_right e he μA⟩⟩

end GGPData

end GSpinGGP
