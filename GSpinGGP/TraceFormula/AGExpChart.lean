/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentNbhd
import GSpinGGP.Foundations.ExpHaarScalarFree
import GSpinGGP.TraceFormula.JHatSelfDual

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

It also proves the measure statement behind `A_G(F)·Ω₀` (used in `TraceFormula/AGExpHaar.lean`):

* `exists_isAddHaarMeasure_haar_expA_of_conj_mem`: an additive Haar measure `ν` on `𝔤(F)` with
  `ν(S) = dg(e^S)` for `S` conjugate into a fixed small ball by one `g ∈ G(F)` (the explicit-radius
  chart `exists_expA_chart_of_dual_scalarFree` for `G(F)` embedded by `h ↦ (g⁻¹ h g, 1)` in
  `C(W) × C(V) × F`, which needs no quotient by scalars);
* `exists_isAddHaarMeasure_haar_expA_of_conj_small`: the same for `S` conjugate into the ball element
  by element, with `exp` injective on `S` (countable gluing).
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.style.haveILetI false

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

/-! ## `exp` carries an additive Haar measure of `𝔤(F)` to `dg` -/

/-- **`exp` carries an additive Haar measure of `𝔤(F)` to the Haar measure of `G(F)` on conjugates of
a small ball** (`p`-adic case, Jacobian `1`; BP §1.6, Waldspurger 2010 §3.1): there are an additive
Haar measure `ν` on `𝔤(F)` and a neighbourhood `ω₀` of `0` such that for every `g ∈ G(F)` and every
measurable `S ⊆ 𝔤(F)` with `g⁻¹ X g ∈ ω₀` for `X ∈ S`, the set `e^S ⊆ G(F)` is measurable and
`ν(S) = dg(e^S)`.

Proof: the explicit-radius chart `exists_expA_chart_of_dual_scalarFree` in `C(W) × C(V) × F`, for
`G(F)` embedded by `h ↦ (g⁻¹ h g, 1)`, with Lie algebra `𝔤 × 0` and the linear form
`(Y, t) ↦ t` (the radius does not depend on `g`); transported to `𝔤` along `Y ↦ (g⁻¹ Y g, 0)`, it
gives an additive Haar measure `ν_g` with `ν_g(S) = dg(e^S)` on the conjugate ball, and `ν_g = ν_1`
(they agree on a neighbourhood of `0`). Only the left-invariant Haar measure of `G(F)` enters, so no
modulus appears. -/
theorem exists_isAddHaarMeasure_haar_expA_of_conj_mem :
    ∃ ν : Measure ↥d.lie, ν.IsAddHaarMeasure ∧ ∃ ω₀ ∈ 𝓝 (0 : d.ambient),
      ∀ (g : ↥d.G) (S : Set ↥d.lie), MeasurableSet S →
        (∀ X ∈ S, ((g⁻¹ : d.ambientˣ) : d.ambient) * (X : d.ambient) *
          ((g : d.ambientˣ) : d.ambient) ∈ ω₀) →
        MeasurableSet {h : ↥d.G | ∃ X ∈ S,
          ((h : d.ambientˣ) : d.ambient) = expA F (X : d.ambient)} ∧
        ν S = (Measure.haar : Measure ↥d.G)
          {h | ∃ X ∈ S, ((h : d.ambientˣ) : d.ambient) = expA F (X : d.ambient)} := by
  classical
  letI := isTopologicalRing_of_moduleTopology F d.ambient
  haveI := t2Space_of_moduleTopology F d.ambient
  haveI := isTopologicalAddGroup_lieSubalgebra d.lie
  haveI := isModuleTopology_lieSubalgebra (F := F) d.lie
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology d.lie
  letI := isTopologicalRing_of_moduleTopology F (d.ambient × F)
  haveI := t2Space_of_moduleTopology F (d.ambient × F)
  set p : d.ambient × F →ₗ[F] F := LinearMap.snd F d.ambient F with hpdef
  have hp : ∀ t : F, p (algebraMap F (d.ambient × F) t) = t := fun t => rfl
  -- the neighbourhood `U₀`
  obtain ⟨U4, hU4, hadd⟩ := expA_add_of_commute F (A := d.ambient)
  obtain ⟨U7, hU7, hneg⟩ := expA_mul_expA_neg F (A := F)
  set q : d.ambient × F →ₗ[F] d.ambient := LinearMap.fst F d.ambient F -
    (Algebra.linearMap F d.ambient) ∘ₗ LinearMap.snd F d.ambient F with hqdef
  have hq : ∀ W : d.ambient × F, q W = W.1 - algebraMap F d.ambient W.2 := fun W => rfl
  have hqc : Continuous q := IsModuleTopology.continuous_of_linearMap q
  set Ucomp : Set (d.ambient × F) :=
    {W | (expA F W).1 = expA F W.1 ∧ (expA F W).2 = expA F W.2} with hUcomp
  have hUcomp0 : Ucomp ∈ 𝓝 (0 : d.ambient × F) := by
    filter_upwards [eventually_map_expA (F := F) (A := d.ambient × F) (B := d.ambient)
      (LinearMap.fst F d.ambient F) (fun X n => Prod.pow_fst X n),
      eventually_map_expA (F := F) (A := d.ambient × F) (B := F)
      (LinearMap.snd F d.ambient F) (fun X n => Prod.pow_snd X n)] with W h1 h2
    exact ⟨h1, h2⟩
  set U₀ : Set (d.ambient × F) := Ucomp ∩
    q ⁻¹' ({Y | ∀ g : ↥d.G, ((g : d.ambientˣ) : d.ambient) = expA F Y → Y ∈ d.lie} ∩ U4) ∩
    Prod.fst ⁻¹' {X | X ∈ d.lie → ∃ g : ↥d.G, ((g : d.ambientˣ) : d.ambient) = expA F X} ∩
    (fun W : d.ambient × F => algebraMap F d.ambient W.2) ⁻¹' U4 ∩
    Prod.snd ⁻¹' ({t | expA F (algebraMap F d.ambient t) = algebraMap F d.ambient (expA F t)} ∩
      U7) with hU₀def
  have hU₀ : U₀ ∈ 𝓝 (0 : d.ambient × F) := by
    refine inter_mem (inter_mem (inter_mem (inter_mem hUcomp0 ?_) ?_) ?_) ?_
    · exact hqc.continuousAt.preimage_mem_nhds
        (by rw [map_zero]; exact inter_mem (eventually_mem_lie_of_expA_mem d) hU4)
    · exact _root_.continuous_fst.continuousAt.preimage_mem_nhds (eventually_expA_mem_G d)
    · exact ((continuous_algebraMap F d.ambient).comp
        _root_.continuous_snd).continuousAt.preimage_mem_nhds (by
          show U4 ∈ 𝓝 (algebraMap F d.ambient (0 : d.ambient × F).2)
          rw [Prod.snd_zero, map_zero]; exact hU4)
    · exact _root_.continuous_snd.continuousAt.preimage_mem_nhds
        (inter_mem (eventually_expA_algebraMap F (A := d.ambient)) hU7)
  obtain ⟨r, hr, hchart⟩ := exists_expA_chart_of_dual_scalarFree.{0} p hp hU₀
  set ω₀ : Set d.ambient := (fun Y : d.ambient => ((Y, (0 : F)) : d.ambient × F)) ⁻¹'
    ({W | ‖lmulPi F W‖ ≤ r} ∩ Ucomp) with hω₀def
  have hω₀ : ω₀ ∈ 𝓝 (0 : d.ambient) :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (inter_mem (lmulPi_ball_mem_nhds F hr) hUcomp0)
  -- the Lie algebra `𝔤 × 0`
  set 𝔤' : Submodule F (d.ambient × F) := d.lie.toSubmodule.prod ⊥ with h𝔤'
  haveI := submodule_isTopologicalAddGroup 𝔤'
  haveI := submodule_isModuleTopology (F := F) 𝔤'
  obtain ⟨_, _, _, _, _⟩ := submodule_topology 𝔤'
  letI : MeasurableSpace ↥𝔤' := borel _
  haveI : BorelSpace ↥𝔤' := ⟨rfl⟩
  have h𝔤p : ∀ X ∈ 𝔤', p X = 0 := fun X hX =>
    (Submodule.mem_bot F).1 (Submodule.mem_prod.1 hX).2
  -- `𝔤 ≃ 𝔤 × 0`
  let E : ↥d.lie ≃L[F] ↥𝔤' :=
    { toLinearEquiv :=
        { toFun := fun Y => ⟨((Y : d.ambient), 0),
            Submodule.mem_prod.2 ⟨Y.2, Submodule.zero_mem _⟩⟩
          invFun := fun X => ⟨(X : d.ambient × F).1, (Submodule.mem_prod.1 X.2).1⟩
          map_add' := fun Y Y' => Subtype.ext (by simp)
          map_smul' := fun c Y => Subtype.ext (by simp)
          left_inv := fun Y => rfl
          right_inv := fun X => Subtype.ext (Prod.ext rfl
            ((Submodule.mem_bot F).1 (Submodule.mem_prod.1 X.2).2).symm) }
      continuous_toFun := (continuous_subtypeVal.prodMk continuous_const).subtype_mk _
      continuous_invFun := (_root_.continuous_fst.comp continuous_subtypeVal).subtype_mk _ }
  have hE : ∀ Y : ↥d.lie, ((E Y : ↥𝔤') : d.ambient × F) = ((Y : d.ambient), 0) := fun Y => rfl
  have hEs : ∀ X : ↥𝔤', ((E.symm X : ↥d.lie) : d.ambient) = (X : d.ambient × F).1 :=
    fun X => rfl
  have hemb : IsEmbedding fun h : ↥d.G => ((h : d.ambientˣ) : d.ambient) :=
    (isEmbedding_units_val F).comp IsEmbedding.subtypeVal
  -- the identity for one `g`
  have key : ∀ g : ↥d.G, ∃ μg : Measure ↥d.lie, μg.IsAddHaarMeasure ∧
      ∀ S : Set ↥d.lie, MeasurableSet S →
        (∀ X ∈ S, ((g⁻¹ : d.ambientˣ) : d.ambient) * (X : d.ambient) *
          ((g : d.ambientˣ) : d.ambient) ∈ ω₀) →
        MeasurableSet {h : ↥d.G | ∃ X ∈ S,
          ((h : d.ambientˣ) : d.ambient) = expA F (X : d.ambient)} ∧
        μg S = (Measure.haar : Measure ↥d.G)
          {h | ∃ X ∈ S, ((h : d.ambientˣ) : d.ambient) = expA F (X : d.ambient)} := by
    intro g
    -- the embedding `h ↦ (g⁻¹ h g, 1)`
    let jg : ↥d.G →* (d.ambient × F)ˣ := MulEquiv.prodUnits.symm.toMonoidHom.comp
      ((d.G.subtype.comp (MulAut.conj g⁻¹).toMonoidHom).prod 1)
    have hjg : ∀ h : ↥d.G, ((jg h : (d.ambient × F)ˣ) : d.ambient × F) =
        ((((g⁻¹ * h * g : ↥d.G) : d.ambientˣ) : d.ambient), 1) := fun h => by
      simp [jg]
      rfl
    have hjgE : IsEmbedding fun h : ↥d.G => ((jg h : (d.ambient × F)ˣ) : d.ambient × F) := by
      have e : (fun h : ↥d.G => ((jg h : (d.ambient × F)ˣ) : d.ambient × F)) =
          (fun x : d.ambient => (x, (1 : F))) ∘ (fun h : ↥d.G => ((h : d.ambientˣ) : d.ambient)) ∘
            ((Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g)) := by
        funext h; rw [hjg]; rfl
      rw [e]
      exact (isEmbedding_prodMkLeft 1).comp (hemb.comp
        ((Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g)).isEmbedding)
    have hℓ : ∀ h, p ((jg h : (d.ambient × F)ˣ) : d.ambient × F) = 1 := fun h => by
      rw [hjg]; rfl
    have hexp : ∀ X ∈ U₀, X ∈ 𝔤' →
        ∃ h, ((jg h : (d.ambient × F)ˣ) : d.ambient × F) = expA F X := by
      intro X hX hX𝔤
      obtain ⟨⟨⟨⟨hXc, -⟩, hXe⟩, -⟩, -⟩ := hX
      obtain ⟨hX1, hX2⟩ := Submodule.mem_prod.1 hX𝔤
      have hX2' : X.2 = 0 := (Submodule.mem_bot F).1 hX2
      obtain ⟨k, hk⟩ := hXe hX1
      refine ⟨g * k * g⁻¹, ?_⟩
      rw [hjg]
      refine Prod.ext ?_ ?_
      · rw [hXc.1, ← hk]
        group
      · rw [hXc.2, hX2', expA_zero_eq_one]
    have hlog : ∀ W ∈ U₀, ∀ (c : F) (h : ↥d.G),
        c • ((jg h : (d.ambient × F)ˣ) : d.ambient × F) = expA F W →
        ∃ t : F, W - algebraMap F (d.ambient × F) t ∈ 𝔤' := by
      intro W hW c h hcW
      obtain ⟨⟨⟨⟨hWc, hWl, hWq4⟩, -⟩, hWa4⟩, hWae, hW7⟩ := hW
      rw [hjg] at hcW
      have h1 : c • (((g⁻¹ * h * g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F W.1 := by
        rw [← hWc.1, ← hcW]; rfl
      have h2 : c = expA F W.2 := by
        rw [← hWc.2, ← hcW]; simp
      have hc0 : c ≠ 0 := by
        rw [h2]; exact left_ne_zero_of_mul_eq_one (hneg _ hW7)
      have hsplit : expA F W.1 = c • expA F (q W) := by
        have eW : W.1 = algebraMap F d.ambient W.2 + q W := by rw [hq]; abel
        rw [eW, hadd _ hWa4 _ hWq4 (Algebra.commutes _ _), hWae, ← h2, ← Algebra.smul_def]
      have hk : (((g⁻¹ * h * g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (q W) :=
        smul_right_injective _ hc0 (h1.trans hsplit)
      refine ⟨W.2, Submodule.mem_prod.2 ⟨?_, ?_⟩⟩
      · exact hWl _ hk
      · show W.2 - W.2 ∈ (⊥ : Submodule F F)
        rw [sub_self]; exact Submodule.zero_mem _
    obtain ⟨μ', hμ', hμ'S⟩ := hchart jg hjgE hℓ 𝔤' h𝔤p hexp hlog (Measure.haar : Measure ↥d.G)
    -- conjugation by `g` on `𝔤`
    let cg : ↥d.lie ≃L[F] ↥d.lie :=
      { toLinearEquiv :=
          { toFun := fun Y => ⟨((g : d.ambientˣ) : d.ambient) * Y *
              ((g⁻¹ : d.ambientˣ) : d.ambient), d.conj_mem_lie g Y.2⟩
            invFun := fun Y => ⟨((g⁻¹ : d.ambientˣ) : d.ambient) * Y *
              ((g : d.ambientˣ) : d.ambient), by simpa using d.conj_mem_lie g⁻¹ Y.2⟩
            map_add' := fun Y Y' => Subtype.ext (by simp [mul_add, add_mul])
            map_smul' := fun c Y => Subtype.ext (by simp)
            left_inv := fun Y => Subtype.ext (by simp [mul_assoc])
            right_inv := fun Y => Subtype.ext (by simp [mul_assoc]) }
        continuous_toFun :=
          ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk
            fun Y => d.conj_mem_lie g Y.2
        continuous_invFun :=
          ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk
            fun Y => by simpa using d.conj_mem_lie g⁻¹ Y.2 }
    have hcg : ∀ Y : ↥d.lie, ((cg Y : ↥d.lie) : d.ambient) =
        ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) := fun Y => rfl
    have hcgs : ∀ Y : ↥d.lie, ((cg.symm Y : ↥d.lie) : d.ambient) =
        ((g⁻¹ : d.ambientˣ) : d.ambient) * Y * ((g : d.ambientˣ) : d.ambient) := fun Y => rfl
    refine ⟨(μ'.map E.symm).map cg, inferInstance, fun S hS hSr => ?_⟩
    set S' : Set ↥𝔤' := E.symm ⁻¹' (cg ⁻¹' S) with hS'
    have hS'm : MeasurableSet S' := (hS.preimage cg.continuous.measurable).preimage
      E.symm.continuous.measurable
    have hX2 : ∀ X : ↥𝔤', ((X : d.ambient × F)) = ((X : d.ambient × F).1, 0) := fun X =>
      Prod.ext rfl ((Submodule.mem_bot F).1 (Submodule.mem_prod.1 X.2).2)
    have hsm : ∀ X ∈ S', ((X : d.ambient × F).1, (0 : F)) ∈ {W : d.ambient × F |
        ‖lmulPi F W‖ ≤ r} ∩ Ucomp := by
      intro X hX
      have h := hSr _ hX
      rw [hcg, hEs] at h
      have hY : ((g⁻¹ : d.ambientˣ) : d.ambient) * (((g : d.ambientˣ) : d.ambient) *
          (X : d.ambient × F).1 * ((g⁻¹ : d.ambientˣ) : d.ambient)) *
          ((g : d.ambientˣ) : d.ambient) = (X : d.ambient × F).1 := by simp [mul_assoc]
      rw [hY] at h
      exact h
    have hS'r : S' ⊆ (scalarBall 𝔤' hr.le : Set ↥𝔤') := by
      intro X hX
      refine ⟨0, ?_⟩
      rw [map_zero, add_zero, hX2]
      exact (hsm X hX).1
    have himg : {h : ↥d.G | ∃ X ∈ S', ((jg h : (d.ambient × F)ˣ) : d.ambient × F) =
        expA F (X : d.ambient × F)} =
        {h : ↥d.G | ∃ X ∈ S, ((h : d.ambientˣ) : d.ambient) = expA F (X : d.ambient)} := by
      ext h
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨X, hX, hh⟩
        refine ⟨cg (E.symm X), hX, ?_⟩
        have h1 := congrArg Prod.fst hh
        rw [hjg, hX2, (hsm X hX).2.1] at h1
        simp only at h1
        rw [hcg, hEs, expA_conj_G d g, ← h1]
        simp [mul_assoc]
      · rintro ⟨X, hX, hh⟩
        have hXS' : E (cg.symm X) ∈ S' := by simpa [hS'] using hX
        refine ⟨E (cg.symm X), hXS', ?_⟩
        have hc := (hsm _ hXS').2
        rw [hjg, hX2 (E (cg.symm X))]
        refine Prod.ext ?_ ?_
        · rw [hc.1, hE, hcgs]
          show (((g⁻¹ * h * g : ↥d.G) : d.ambientˣ) : d.ambient) =
            expA F ((((g : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) * X *
              ((g : d.ambientˣ) : d.ambient))
          have := expA_units_conj F ((g : d.ambientˣ)⁻¹) (X : d.ambient)
          rw [inv_inv] at this
          rw [this, ← hh]
          simp [mul_assoc]
        · rw [hc.2]; simp [expA_zero_eq_one]
    obtain ⟨hm, hμ⟩ := hμ'S S' hS'r hS'm
    rw [himg] at hm hμ
    refine ⟨hm, ?_⟩
    rw [Measure.map_apply cg.continuous.measurable hS,
      Measure.map_apply E.symm.continuous.measurable (hS.preimage cg.continuous.measurable)]
    exact hμ
  -- all the `μ_g` coincide
  obtain ⟨ν, hν, hνS⟩ := key 1
  refine ⟨ν, hν, ω₀, hω₀, fun g S hS hSr => ?_⟩
  obtain ⟨μg, hμg, hμgS⟩ := key g
  obtain ⟨hm, hS1⟩ := hμgS S hS hSr
  refine ⟨hm, ?_⟩
  suffices hνg : μg = ν by rw [← hνg]; exact hS1
  have hκ := Measure.isAddLeftInvariant_eq_smul μg ν
  have hB1 : (fun X : ↥d.lie => (X : d.ambient)) ⁻¹' ω₀ ∈ 𝓝 (0 : ↥d.lie) :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds hω₀
  have hBg : (fun X : ↥d.lie => ((g⁻¹ : d.ambientˣ) : d.ambient) * (X : d.ambient) *
      ((g : d.ambientˣ) : d.ambient)) ⁻¹' ω₀ ∈ 𝓝 (0 : ↥d.lie) :=
    ((continuous_const.mul continuous_subtypeVal).mul
      continuous_const).continuousAt.preimage_mem_nhds (by simpa using hω₀)
  obtain ⟨K, hK, hK0⟩ := exists_compact_mem_nhds (0 : ↥d.lie)
  set V := interior (((fun X : ↥d.lie => (X : d.ambient)) ⁻¹' ω₀) ∩
    ((fun X : ↥d.lie => ((g⁻¹ : d.ambientˣ) : d.ambient) * (X : d.ambient) *
      ((g : d.ambientˣ) : d.ambient)) ⁻¹' ω₀) ∩ K) with hVdef
  have hV0 : (0 : ↥d.lie) ∈ V :=
    mem_interior_iff_mem_nhds.mpr (inter_mem (inter_mem hB1 hBg) hK0)
  have hVo : IsOpen V := isOpen_interior
  have hVpos : ν V ≠ 0 := (hVo.measure_pos _ ⟨0, hV0⟩).ne'
  have hVfin : ν V ≠ ⊤ :=
    ((measure_mono (interior_subset.trans Set.inter_subset_right)).trans_lt
      hK.measure_lt_top).ne
  have hVeq : μg V = ν V := by
    rw [(hμgS V hVo.measurableSet fun X hX => (interior_subset hX).1.2).2,
      (hνS V hVo.measurableSet fun X hX => by simpa using (interior_subset hX).1.1).2]
  have hfac : Measure.addHaarScalarFactor μg ν = 1 := by
    have h := hVeq
    rw [hκ, smul_apply, ENNReal.smul_def, smul_eq_mul] at h
    have h' : ((Measure.addHaarScalarFactor μg ν : ENNReal)) * ν V = 1 * ν V := by
      rw [one_mul]; exact h
    exact ENNReal.coe_eq_one.mp ((ENNReal.mul_left_inj hVpos hVfin).mp h')
  rw [hκ, hfac, one_smul]

/-- **`exp` carries an additive Haar measure of `𝔤(F)` to `dg` on sets conjugate into a small
ball element by element** (the gluing of `exists_isAddHaarMeasure_haar_expA_of_conj_mem`): there are
an additive Haar measure `ν` on `𝔤(F)` and a neighbourhood `ω₀` of `0` such that for every
measurable `S ⊆ 𝔤(F)` whose elements are `G(F)`-conjugate into `ω₀` and on which `exp` is
injective, `e^S` is measurable and `ν(S) = dg(e^S)`. `S` is covered by countably many of the open
sets `{X : g⁻¹ X g ∈ ω₀}` (`𝔤(F)` is second countable); the images of disjoint pieces are disjoint
by injectivity. -/
theorem exists_isAddHaarMeasure_haar_expA_of_conj_small :
    ∃ ν : Measure ↥d.lie, ν.IsAddHaarMeasure ∧ ∃ ω₀ ∈ 𝓝 (0 : d.ambient),
      ∀ S : Set ↥d.lie, MeasurableSet S →
        (∀ X ∈ S, ∃ g : ↥d.G, ∃ Y ∈ ω₀,
          (X : d.ambient) = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
        (∀ X ∈ S, ∀ X' ∈ S, expA F (X : d.ambient) = expA F (X' : d.ambient) → X = X') →
        MeasurableSet {h : ↥d.G | ∃ X ∈ S,
          ((h : d.ambientˣ) : d.ambient) = expA F (X : d.ambient)} ∧
        ν S = (Measure.haar : Measure ↥d.G)
          {h | ∃ X ∈ S, ((h : d.ambientˣ) : d.ambient) = expA F (X : d.ambient)} := by
  classical
  obtain ⟨ν, hν, ω₁, hω₁, hmeas⟩ := d.exists_isAddHaarMeasure_haar_expA_of_conj_mem
  letI := isTopologicalRing_of_moduleTopology F d.ambient
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology d.lie
  refine ⟨ν, hν, interior ω₁, interior_mem_nhds.mpr hω₁, fun S hS hSc hinj => ?_⟩
  set ω := interior ω₁ with hωdef
  set img : Set ↥d.lie → Set ↥d.G := fun S => {h : ↥d.G | ∃ X ∈ S,
      ((h : d.ambientˣ) : d.ambient) = expA F (X : d.ambient)} with himgdef
  change MeasurableSet (img S) ∧ ν S = (Measure.haar : Measure ↥d.G) (img S)
  -- the open pieces `O g = {X : g⁻¹ X g ∈ ω}`
  let O : ↥d.G → Set ↥d.lie := fun g => {X | ((g⁻¹ : d.ambientˣ) : d.ambient) * (X : d.ambient) *
    ((g : d.ambientˣ) : d.ambient) ∈ ω}
  have hO : ∀ g, IsOpen (O g) := fun g =>
    isOpen_interior.preimage
      ((continuous_const.mul continuous_subtypeVal).mul continuous_const)
  have hSO : S ⊆ ⋃ g, O g := by
    intro X hX
    obtain ⟨g, Y, hY, hXY⟩ := hSc X hX
    refine Set.mem_iUnion.mpr ⟨g, ?_⟩
    show ((g⁻¹ : d.ambientˣ) : d.ambient) * (X : d.ambient) * ((g : d.ambientˣ) : d.ambient) ∈ ω
    rw [hXY]
    simpa [mul_assoc] using hY
  rcases S.eq_empty_or_nonempty with rfl | ⟨X₀, hX₀⟩
  · have : img ∅ = ∅ := by
      ext q; simp [himgdef]
    rw [this, measure_empty, measure_empty]
    exact ⟨MeasurableSet.empty, rfl⟩
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  have hTne : T.Nonempty := by
    have := hSO hX₀
    rw [← hTU] at this
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp this
    exact ⟨g, (Set.mem_iUnion.mp hg).1⟩
  obtain ⟨gs, rfl⟩ := hTc.exists_eq_range hTne
  have hSO' : S ⊆ ⋃ n, O (gs n) := by
    intro X hX
    have := hSO hX
    rw [← hTU] at this
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp this
    obtain ⟨⟨n, rfl⟩, hX'⟩ := Set.mem_iUnion.mp hg
    exact Set.mem_iUnion.mpr ⟨n, hX'⟩
  -- disjoint measurable pieces
  set D := disjointed fun n => O (gs n) with hDdef
  have hDm : ∀ n, MeasurableSet (D n) :=
    MeasurableSet.disjointed fun n => (hO (gs n)).measurableSet
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed _
  set P : ℕ → Set ↥d.lie := fun n => S ∩ D n with hPdef
  have hPm : ∀ n, MeasurableSet (P n) := fun n => hS.inter (hDm n)
  have hPd : Pairwise (Function.onFun Disjoint P) := fun m n hmn =>
    (hDd hmn).mono Set.inter_subset_right Set.inter_subset_right
  have hSP : S = ⋃ n, P n := by
    rw [← Set.inter_iUnion, hDdef, iUnion_disjointed, Set.inter_eq_left.mpr hSO']
  have hPω : ∀ n, ∀ X ∈ P n, ((gs n)⁻¹ : d.ambientˣ) * (X : d.ambient) *
      ((gs n : d.ambientˣ) : d.ambient) ∈ ω₁ := fun n X hX =>
    interior_subset (disjointed_subset _ n hX.2)
  have hPimg : ∀ n, MeasurableSet (img (P n)) ∧ ν (P n) =
      (Measure.haar : Measure ↥d.G) (img (P n)) := fun n => hmeas (gs n) _ (hPm n) (hPω n)
  -- the images of the pieces are disjoint
  have hImgd : Pairwise (Function.onFun Disjoint fun n => img (P n)) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    rintro h ⟨X, hX, hh⟩ ⟨X', hX', hh'⟩
    have hXX := hinj X hX.1 X' hX'.1 (hh.symm.trans hh')
    exact Set.disjoint_left.mp (hPd hmn) hX (by rw [hXX]; exact hX')
  have hImgU : img S = ⋃ n, img (P n) := by
    ext h
    simp only [himgdef, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨X, hX, hh⟩
      rw [hSP] at hX
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hX
      exact ⟨n, X, hn, hh⟩
    · rintro ⟨n, X, hX, hh⟩
      exact ⟨X, hX.1, hh⟩
  rw [hImgU]
  refine ⟨MeasurableSet.iUnion fun n => (hPimg n).1, ?_⟩
  rw [measure_iUnion hImgd fun n => (hPimg n).1]
  conv_lhs => rw [hSP]
  rw [measure_iUnion hPd hPm]
  exact tsum_congr fun n => (hPimg n).2

end GGPData

end GSpinGGP
