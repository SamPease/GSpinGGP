/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ExpHaar

/-!
# `exp` carries an additive Haar measure to a Haar measure, for a group without scalars

`exists_isAddHaarMeasure_eq_expA_image` (`Foundations/ExpHaar.lean`) treats a group `𝓗 ⊆ Aˣ`
containing all the scalars, measured modulo them.  This file deduces the same statement for a
group `𝓗 ⊆ Aˣ` on which a linear form `ℓ` is identically `1` (so `𝓗` meets the scalars only in
`1`), by applying it to `Fˣ × 𝓗` embedded by `(c, h) ↦ c · h`, whose quotient by `Fˣ × 1` is `𝓗`.

* `exists_isAddHaarMeasure_eq_expA_image_of_dual`: for every Haar measure `μH` on `𝓗` some
  additive Haar measure `μ` on `𝔤` has `μ(S) = μH(e^S)` for measurable `S` near `0`, where `𝔤 ⊆ A`
  is a subspace with `e^X ∈ 𝓗` for `X ∈ 𝔤` near `0` and `c · h = e^W` (`W` near `0`, `c ∈ F`)
  forcing `W ∈ 𝔤 ⊕ F·1`.
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.style.haveILetI false

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F] {A : Type*} [Ring A]
  [Algebra F A] [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A]

/-- `(c, h) ↦ c · j h`, the embedding of `Fˣ × 𝓗` into `Aˣ`. -/
private def scalarMulHom {𝓗 : Type*} [Group 𝓗] (j : 𝓗 →* Aˣ) : Fˣ × 𝓗 →* Aˣ where
  toFun x := Units.map (algebraMap F A : F →* A) x.1 * j x.2
  map_one' := by simp
  map_mul' x y := by
    ext
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul, Units.coe_map,
      MonoidHom.coe_ofClass]
    rw [mul_assoc, mul_assoc, ← mul_assoc (j x.2 : A), ← Algebra.commutes (y.1 : F) (j x.2 : A),
      mul_assoc]

omit [PAdicField F] [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A] in
private theorem val_scalarMulHom {𝓗 : Type*} [Group 𝓗] (j : 𝓗 →* Aˣ) (x : Fˣ × 𝓗) :
    ((scalarMulHom (F := F) j x : Aˣ) : A) = (x.1 : F) • ((j x.2 : Aˣ) : A) := by
  simp [scalarMulHom, Algebra.smul_def]

/-- **`exp` carries an additive Haar measure to a Haar measure near `0`** (`p`-adic case), for a
group `𝓗` embedded in `Aˣ` on which a linear form `ℓ` is `1`: for every Haar measure `μH` on `𝓗`
there is an additive Haar measure `μ` on `𝔤` with `μ(S) = μH(e^S)` for measurable `S` near `0`.
Hypotheses: `𝔤` meets the scalars only in `0`, `e^X ∈ 𝓗` for `X ∈ 𝔤` near `0`, and `c · h = e^W`
with `W` near `0` forces `W ∈ 𝔤 ⊕ F·1`.  (`exists_isAddHaarMeasure_eq_expA_image` applied to
`Fˣ × 𝓗`.) -/
theorem exists_isAddHaarMeasure_eq_expA_image_of_dual
    {𝓗 : Type*} [Group 𝓗] [TopologicalSpace 𝓗] [IsTopologicalGroup 𝓗] [MeasurableSpace 𝓗]
    [BorelSpace 𝓗] (j : 𝓗 →* Aˣ) (hj : IsEmbedding fun h => ((j h : Aˣ) : A))
    (ℓ : A →ₗ[F] F) (hℓ : ∀ h, ℓ ((j h : Aˣ) : A) = 1)
    (𝔤 : Submodule F A) (h𝔤 : ∀ t : F, algebraMap F A t ∈ 𝔤 → t = 0)
    (hexp : ∀ᶠ X in 𝓝 (0 : A), X ∈ 𝔤 → ∃ h, ((j h : Aˣ) : A) = expA F X)
    (hlog : ∀ᶠ W in 𝓝 (0 : A), ∀ (c : F) (h : 𝓗), c • ((j h : Aˣ) : A) = expA F W →
      ∃ t : F, W - algebraMap F A t ∈ 𝔤)
    (μH : Measure 𝓗) [μH.IsHaarMeasure]
    [MeasurableSpace 𝔤] [BorelSpace 𝔤] [SecondCountableTopology 𝔤] [LocallyCompactSpace 𝔤] :
    ∃ μ : Measure 𝔤, μ.IsAddHaarMeasure ∧ ∃ U ∈ 𝓝 (0 : 𝔤), ∀ S : Set 𝔤, MeasurableSet S →
      S ⊆ U → μ S = μH {h | ∃ X ∈ S, ((j h : Aˣ) : A) = expA F (X : A)} := by
  classical
  letI := isTopologicalRing_of_moduleTopology F A
  haveI := t2Space_of_moduleTopology F A
  haveI : ContinuousSMul F A := IsModuleTopology.toContinuousSMul F A
  set J : Fˣ × 𝓗 →* Aˣ := scalarMulHom (F := F) j
  have hJv : ∀ x, ((J x : Aˣ) : A) = (x.1 : F) • ((j x.2 : Aˣ) : A) := val_scalarMulHom j
  have hℓc : Continuous ℓ := IsModuleTopology.continuous_of_linearMap ℓ
  have hℓ1 : ℓ 1 = 1 := by simpa using hℓ 1
  have hℓJ : ∀ x : Fˣ × 𝓗, ℓ ((J x : Aˣ) : A) = x.1 := fun x => by
    rw [hJv, map_smul, hℓ, smul_eq_mul, mul_one]
  ------------------------------------------------------------------
  -- `J` is an embedding
  have hJ : IsEmbedding fun x => ((J x : Aˣ) : A) := by
    set f : Fˣ × 𝓗 → {a : A // ℓ a ≠ 0} := fun x =>
      ⟨((J x : Aˣ) : A), by rw [hℓJ]; exact Units.ne_zero _⟩
    set g : {a : A // ℓ a ≠ 0} → F × A := fun a => (ℓ a, (ℓ a)⁻¹ • (a : A))
    have hfc : Continuous f := by
      refine Continuous.subtype_mk ?_ _
      simp only [hJv]
      exact (Units.continuous_val.comp continuous_fst).smul (hj.continuous.comp continuous_snd)
    have hgc : Continuous g := by
      have h1 : Continuous fun a : {a : A // ℓ a ≠ 0} => ℓ a := hℓc.comp continuous_subtypeVal
      exact h1.prodMk ((h1.inv₀ fun a => a.2).smul continuous_subtypeVal)
    have hgf : g ∘ f = fun x => ((x.1 : F), ((j x.2 : Aˣ) : A)) := by
      funext x
      have h1 : ℓ ((J x : Aˣ) : A) = x.1 := hℓJ x
      change (ℓ ((J x : Aˣ) : A), (ℓ ((J x : Aˣ) : A))⁻¹ • ((J x : Aˣ) : A)) = _
      rw [h1, hJv, smul_smul, inv_mul_cancel₀ (Units.ne_zero x.1), one_smul]
    have hP : IsEmbedding fun x : Fˣ × 𝓗 => ((x.1 : F), ((j x.2 : Aˣ) : A)) :=
      Units.isEmbedding_val₀.prodMap hj
    have hfi : IsInducing f := IsInducing.of_comp hfc hgc (by rw [hgf]; exact hP.isInducing)
    have hind : IsInducing (Subtype.val ∘ f) :=
      (⟨rfl⟩ : IsInducing (Subtype.val : {a : A // ℓ a ≠ 0} → A)).comp hfi
    refine ⟨hind, fun x y hxy => hP.injective ?_⟩
    have := congrArg g (Subtype.ext hxy : f x = f y)
    have e1 := congrFun hgf x
    have e2 := congrFun hgf y
    simp only [Function.comp_apply] at e1 e2
    rw [← e1, ← e2]
    exact this
  ------------------------------------------------------------------
  -- the scalars
  set Z : Subgroup (Fˣ × 𝓗) := (MonoidHom.snd Fˣ 𝓗).ker
  have hZ : ∀ x, x ∈ Z ↔ ((J x : Aˣ) : A) ∈ Set.range (algebraMap F A) := by
    intro x
    constructor
    · intro hx
      have hx2 : x.2 = 1 := hx
      exact ⟨x.1, by rw [hJv, hx2, map_one, Units.val_one, Algebra.algebraMap_eq_smul_one]⟩
    · rintro ⟨t, ht⟩
      have hct : (x.1 : F) = t := by
        rw [← hℓJ, ← ht, Algebra.algebraMap_eq_smul_one, map_smul, hℓ1, smul_eq_mul, mul_one]
      have h1 : ((j x.2 : Aˣ) : A) = ((j 1 : Aˣ) : A) := by
        have := congrArg (fun a => (x.1⁻¹ : F) • a) (ht.trans (hJv x))
        simp only [smul_smul, inv_mul_cancel₀ (Units.ne_zero x.1), one_smul] at this
        rw [← this, ← hct, Algebra.algebraMap_eq_smul_one, smul_smul,
          inv_mul_cancel₀ (Units.ne_zero x.1), one_smul, map_one, Units.val_one]
      exact hj.injective h1
  have hscal : ∀ c : F, c ≠ 0 → ∃ x, ((J x : Aˣ) : A) = algebraMap F A c := fun c hc =>
    ⟨(Units.mk0 c hc, 1), by rw [hJv, map_one, Units.val_one, Units.val_mk0,
      Algebra.algebraMap_eq_smul_one]⟩
  have hexp' : ∀ᶠ X in 𝓝 (0 : A), X ∈ 𝔤 → ∃ x, ((J x : Aˣ) : A) = expA F X := by
    filter_upwards [hexp] with X hX hX𝔤
    obtain ⟨h, hh⟩ := hX hX𝔤
    exact ⟨(1, h), by rw [hJv, Units.val_one, one_smul, hh]⟩
  have hlog' : ∀ᶠ W in 𝓝 (0 : A), ∀ x, ((J x : Aˣ) : A) = expA F W →
      ∃ t : F, W - algebraMap F A t ∈ 𝔤 := by
    filter_upwards [hlog] with W hW x hx
    exact hW x.1 x.2 (by rw [← hJv]; exact hx)
  ------------------------------------------------------------------
  -- `𝓗 ≅ (Fˣ × 𝓗)/Z`
  haveI : T2Space 𝓗 := hj.t2Space
  set Q := (Fˣ × 𝓗) ⧸ Z
  have hmk : ∀ x : Fˣ × 𝓗, ((x : Q) = ((1, x.2) : Fˣ × 𝓗)) := fun x => by
    rw [QuotientGroup.eq]
    change (x⁻¹ * (1, x.2)).2 = 1
    simp
  set ι0 : 𝓗 →* Q := (QuotientGroup.mk' Z).comp (MonoidHom.inr Fˣ 𝓗)
  have hι0 : ∀ h, ι0 h = (((1, h) : Fˣ × 𝓗) : Q) := fun h => rfl
  have hinj : Function.Injective ι0 := fun h h' hh => by
    rw [hι0, hι0, QuotientGroup.eq] at hh
    have : (((1, h) : Fˣ × 𝓗)⁻¹ * (1, h')).2 = 1 := hh
    simpa [inv_mul_eq_one] using this
  have hsurj : Function.Surjective ι0 := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨x.2, by rw [hι0]; exact (hmk x).symm⟩
  set ι : 𝓗 ≃* Q := MulEquiv.ofBijective ι0 ⟨hinj, hsurj⟩
  have hιc : Continuous ι :=
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
  have hιs : Continuous ι.symm := by
    rw [(QuotientGroup.isQuotientMap_mk Z).continuous_iff]
    have : (ι.symm ∘ fun x : Fˣ × 𝓗 => (x : Q)) = Prod.snd := by
      funext x
      apply ι.injective
      rw [Function.comp_apply, MulEquiv.apply_symm_apply]
      change (x : Q) = ι0 x.2
      rw [hι0]; exact hmk x
    rw [this]; exact continuous_snd
  set ιh : 𝓗 ≃ₜ Q := { ι.toEquiv with continuous_toFun := hιc, continuous_invFun := hιs }
  haveI : T2Space Q := ιh.symm.isEmbedding.t2Space
  letI : MeasurableSpace Q := borel Q
  haveI : BorelSpace Q := ⟨rfl⟩
  haveI : (μH.map ι).IsHaarMeasure := MulEquiv.isHaarMeasure_map μH ι hιc hιs
  ------------------------------------------------------------------
  obtain ⟨μ, hμ, U, hU, hμU⟩ := exists_isAddHaarMeasure_eq_expA_image J hJ Z hZ hscal 𝔤 h𝔤 hexp'
    hlog' (μH.map ι)
  have hU2 : (Subtype.val : 𝔤 → A) ⁻¹' {X | X ∈ 𝔤 → ∃ h, ((j h : Aˣ) : A) = expA F X} ∈
      𝓝 (0 : 𝔤) := continuous_subtypeVal.continuousAt.preimage_mem_nhds
        (by rw [ZeroMemClass.coe_zero]; exact hexp)
  refine ⟨μ, hμ, U ∩ _, inter_mem hU hU2, fun S hS hSU => ?_⟩
  rw [hμU S hS (hSU.trans Set.inter_subset_left)]
  have hmap : μH.map ι = μH.map ιh.toMeasurableEquiv := rfl
  rw [hmap, MeasurableEquiv.map_apply]
  congr 1
  ext h
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨X, hXS, x, hx, hq⟩
    have hq' : (((1, h) : Fˣ × 𝓗) : Q) = (x : Q) := hq
    rw [hmk x, QuotientGroup.eq] at hq'
    have hx2 : x.2 = h := by
      have : (((1, h) : Fˣ × 𝓗)⁻¹ * (1, x.2)).2 = 1 := hq'
      exact (by simpa [inv_mul_eq_one] using this : h = x.2).symm
    obtain ⟨h₀, hh₀⟩ := (hSU hXS).2 X.2
    have hx1 : (x.1 : F) = 1 := by rw [← hℓJ, hx, ← hh₀, hℓ]
    exact ⟨X, hXS, by rw [← hx, hJv, hx1, one_smul, hx2]⟩
  · rintro ⟨X, hXS, hX⟩
    exact ⟨X, hXS, (1, h), by rw [hJv, Units.val_one, one_smul, hX], rfl⟩

end GSpinGGP
