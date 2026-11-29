/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentNbhd

/-!
# `A_G(F) × ω → A_G(F)·Ω₀`, `(a, X) ↦ a e^X`, on a descent neighbourhood

For a descent neighbourhood `ω ⊆ 𝔤⁰(F)` with `exp : ω ≃ Ω₀` (`IsLieDescentNbhd`), the map
`(a, X) ↦ a e^X` from `A_G(F) × ω` to `G(F)` is an open embedding (onto `A_G(F)·Ω₀`), as soon as
the elements of `ω` are conjugate into a fixed small neighbourhood of `0`:

* `exists_nhds_isOpenEmbedding_AG_mul_exp`: injectivity is the field `eq_of_mul_AG`; openness at
  `(a₀, X₀)` comes from the `exp` chart of `G(F)` on a good neighbourhood `ω₁` of `0` in `𝔤(F)`
  (`waldspurger_goodNbhd_one`): for `Y ∈ ω₁` near `X₀` write `Y = z + X` with `z ∈ 𝔷` and
  `X ∈ 𝔤⁰` (`sub_cenAlg_cenCoord_mem_lie0`), so that `e^Y = e^z e^X` with `e^z ∈ A_G(F)` near `1`
  (`z` is central and `X` is conjugate to a small element); hence `a₀ e^{ω₁ ∩ (near X₀)}`, an open
  set, lies in the image of a given neighbourhood of `(a₀, X₀)`.
-/

noncomputable section

open Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- **`(a, X) ↦ a e^X` is an open embedding of `A_G(F) × ω` into `G(F)`** (Thesis §12.4,
`Ω = A_G(F)·exp(ω)`; Waldspurger 2010 §3.1): there is a neighbourhood `ω₀` of `0` such that for
every descent neighbourhood `ω` with `exp : ω ≃ Ω₀` whose elements are conjugate into `ω₀`, the map
`A_G(F) × ω → G(F)`, `(a, X) ↦ a e^X` is an open embedding. -/
theorem exists_nhds_isOpenEmbedding_AG_mul_exp :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω → ∀ (e : ↥ω ≃ₜ ↥Ω₀),
      (∀ X : ↥ω, ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
        expA F ((X : ↥d.lieZero) : d.ambient)) →
      IsOpenEmbedding fun p : ↥d.AG × ↥ω => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G) := by
  classical
  have := isTopologicalRing_of_moduleTopology F d.ambient
  -- a good neighbourhood `ω₁` with `exp : ω₁ ≃ Ω₁`, `Ω₁` open
  obtain ⟨ω₁, Ω₁, hω₁lie, h0ω₁, hω₁o, -, hω₁inv, -, hΩ₁o, -, -, ⟨e₁, he₁⟩, -⟩ :=
    waldspurger_goodNbhd_one d Filter.univ_mem
  obtain ⟨O, hO, hOω₁⟩ := d.exists_nhds_of_isOpen_lie hω₁o h0ω₁
  obtain ⟨U, hU, hUadd⟩ := d.exists_nhds_expA_cenAlg_add_conj
  refine ⟨O ∩ U, inter_mem hO hU, fun ω Ω₀ hω hsmall e he => ?_⟩
  set Ψ : ↥d.AG × ↥ω → ↥d.G := fun p => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G) with hΨ
  have hΨc : Continuous Ψ :=
    (continuous_subtypeVal.comp _root_.continuous_fst).mul
      (continuous_subtypeVal.comp (e.continuous.comp _root_.continuous_snd))
  -- injectivity
  have hΨi : Function.Injective Ψ := by
    rintro ⟨a, X⟩ ⟨a', X'⟩ h
    have h0 : (a : ↥d.G) * ((e X : ↥Ω₀) : ↥d.G) = (a' : ↥d.G) * ((e X' : ↥Ω₀) : ↥d.G) := h
    have h' : ((e X : ↥Ω₀) : ↥d.G) = ((a⁻¹ * a' : ↥d.AG) : ↥d.G) * ((e X' : ↥Ω₀) : ↥d.G) := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, ← h0, ← mul_assoc, inv_mul_cancel,
        one_mul]
    have hXX := hω.eq_of_mul_AG _ (e X).2 _ (e X').2 _ (a⁻¹ * a').2 h'
    have hX : X = X' := e.injective (Subtype.ext hXX)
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
  have hΨo : IsOpenMap Ψ := by
    refine IsOpenMap.of_nhds_le fun x => ?_
    obtain ⟨a₀, X₀⟩ := x
    intro s hs
    rw [Filter.mem_map] at hs
    obtain ⟨N', hN', P, hP, hNP⟩ := mem_nhds_prod_iff.mp hs
    -- an open set `O'` of the ambient algebra cutting out `a₀⁻¹ N'` near `1`
    have hN'' : (fun a : ↥d.AG => a₀ * a) ⁻¹' N' ∈ 𝓝 (1 : ↥d.AG) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hN')
    rw [hemb.isInducing.nhds_eq_comap] at hN''
    obtain ⟨O', hO'1, hO'⟩ := hN''
    have hO'1' : O' ∈ 𝓝 (1 : d.ambient) := by simpa using hO'1
    -- small central coordinates
    have hc' : Tendsto d.cenAlg (𝓝 (0 : F × F)) (𝓝 0) := by
      have := d.continuous_cenAlg.tendsto (0 : F × F)
      rwa [map_zero] at this
    have hc : Tendsto (fun w : F × F => expA F (d.cenAlg w)) (𝓝 0) (𝓝 1) := by
      have h := (continuousAt_expA_at_zero F (A := d.ambient)).tendsto.comp hc'
      rwa [expA_zero_eq_one] at h
    have hWF : {w : F × F | (∃ a ∈ d.AG, ((a : d.ambientˣ) : d.ambient) = expA F (d.cenAlg w)) ∧
        expA F (d.cenAlg w) ∈ O' ∧ d.cenAlg w ∈ U} ∈ 𝓝 (0 : F × F) := by
      filter_upwards [d.eventually_expA_cenAlg, hc hO'1', hc' hU] with w h1 h2 h3
      exact ⟨h1.2, h2, h3⟩
    obtain ⟨WF', hWF'sub, hWF'o, hWF'0⟩ := mem_nhds_iff.mp hWF
    -- the neighbourhood `P` of `X₀` comes from an open set `P₀ ⊆ ω` of `𝔤⁰`
    obtain ⟨u, hu, huP⟩ := (mem_nhds_subtype ω X₀ P).mp hP
    set P₀ : Set ↥d.lieZero := interior u ∩ ω with hP₀
    have hP₀o : IsOpen P₀ := isOpen_interior.inter hω.isOpen
    have hX₀P₀ : (X₀ : ↥d.lieZero) ∈ P₀ := ⟨mem_interior_iff_mem_nhds.mpr hu, X₀.2⟩
    -- the projection `𝔤 → 𝔤⁰` along `𝔷`
    let π : ↥d.lie → ↥d.lieZero := fun Y =>
      ⟨(Y : d.ambient) - d.cenAlg (d.cenCoord Y), d.sub_cenAlg_cenCoord_mem_lie0 Y.2⟩
    have hπc : Continuous π :=
      (continuous_subtypeVal.sub
        (d.continuous_cenAlg.comp (d.continuous_cenCoord.comp continuous_subtypeVal))).subtype_mk _
    set W : Set ↥d.lie := (Subtype.val ⁻¹' ω₁) ∩
      ((fun Y : ↥d.lie => d.cenCoord Y) ⁻¹' WF') ∩ π ⁻¹' P₀ with hWdef
    have hWo : IsOpen W :=
      (hω₁o.inter (hWF'o.preimage (d.continuous_cenCoord.comp continuous_subtypeVal))).inter
        (hP₀o.preimage hπc)
    let ι₁ : ↥ω₁ → ↥d.lie := fun y => ⟨y, hω₁lie y.2⟩
    have hι₁c : Continuous ι₁ := continuous_subtypeVal.subtype_mk _
    set W₁ : Set ↥ω₁ := ι₁ ⁻¹' W with hW₁def
    have hW₁o : IsOpen W₁ := hWo.preimage hι₁c
    set G' : Set ↥d.G := (fun g => (a₀ : ↥d.G) * g) '' (Subtype.val '' (e₁ '' W₁)) with hG'
    have hG'o : IsOpen G' :=
      (Homeomorph.mulLeft (a₀ : ↥d.G)).isOpenMap _
        (hΩ₁o.isOpenMap_subtypeVal _ (e₁.isOpenMap _ hW₁o))
    refine Filter.mem_of_superset (hG'o.mem_nhds ?_) ?_
    · -- `a₀ e^{X₀} ∈ G'`
      have hX₀1 := hω₁X X₀ X₀.2
      have hcc : d.cenCoord ((X₀ : ↥d.lieZero) : d.ambient) = 0 := by
        have := d.cenCoord_cenAlg_add (w := 0) (d.mem_lieZero.1 (X₀ : ↥d.lieZero).2)
        rwa [map_zero, zero_add] at this
      have hπX : π ⟨_, d.lieZero_le_lie (X₀ : ↥d.lieZero).2⟩ = X₀ := by
        apply Subtype.ext
        show _ - d.cenAlg (d.cenCoord _) = _
        rw [hcc, map_zero, sub_zero]
      refine ⟨_, ⟨_, ⟨⟨_, hX₀1⟩, ⟨⟨hX₀1, ?_⟩, ?_⟩, rfl⟩, rfl⟩, ?_⟩
      · show d.cenCoord ((X₀ : ↥d.lieZero) : d.ambient) ∈ WF'
        rw [hcc]; exact hWF'0
      · show π ⟨_, d.lieZero_le_lie (X₀ : ↥d.lieZero).2⟩ ∈ P₀
        rw [hπX]; exact hX₀P₀
      · show (a₀ : ↥d.G) * ((e₁ ⟨_, hX₀1⟩ : ↥Ω₁) : ↥d.G) = (a₀ : ↥d.G) * ((e X₀ : ↥Ω₀) : ↥d.G)
        congr 1
        exact Subtype.ext (Units.ext (by rw [he₁, he]))
    · -- `G' ⊆ s`
      rintro _ ⟨_, ⟨_, ⟨y, hyW, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨⟨hy1, hyw⟩, hyπ⟩ := hyW
      set w := d.cenCoord (y : d.ambient) with hw
      obtain ⟨⟨a, ha, hav⟩, haO', hwU⟩ := hWF'sub hyw
      set X : ↥d.lieZero := π (ι₁ y) with hXdef
      have hXω : X ∈ ω := hyπ.2
      have hXu : X ∈ u := interior_subset hyπ.1
      have haN : a₀ * ⟨a, ha⟩ ∈ N' := hO' (by simpa [hav] using haO')
      have hXP : (⟨X, hXω⟩ : ↥ω) ∈ P := huP hXu
      have hmem := @hNP (a₀ * ⟨a, ha⟩, ⟨X, hXω⟩) ⟨haN, hXP⟩
      obtain ⟨h, Y, hY, hXY⟩ := hsmall X hXω
      have hyX : (y : d.ambient) = d.cenAlg w + ((h : d.ambientˣ) : d.ambient) * Y *
          ((h⁻¹ : d.ambientˣ) : d.ambient) := by
        rw [← hXY]
        show (y : d.ambient) = d.cenAlg w + ((y : d.ambient) - d.cenAlg (d.cenCoord (y : d.ambient)))
        rw [← hw]; abel
      have hval : ((((e₁ y : ↥Ω₁) : ↥d.G) : d.ambientˣ) : d.ambient) =
          (((a : d.ambientˣ) : d.ambient)) * ((((e ⟨X, hXω⟩ : ↥Ω₀) : ↥d.G) : d.ambientˣ) :
            d.ambient) := by
        rw [he₁, he, hyX, hUadd w hwU h Y hY.2, hav, ← hXY]
      have he₁y : ((e₁ y : ↥Ω₁) : ↥d.G) = (⟨a, ha⟩ : ↥d.AG) * ((e ⟨X, hXω⟩ : ↥Ω₀) : ↥d.G) :=
        Subtype.ext (Units.ext hval)
      show (a₀ : ↥d.G) * ((e₁ y : ↥Ω₁) : ↥d.G) ∈ s
      rw [he₁y, ← mul_assoc]
      exact hmem
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hΨc hΨi hΨo

end GGPData

end GSpinGGP
