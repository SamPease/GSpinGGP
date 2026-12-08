/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.IsometryConj
import GSpinGGP.GGP.QuadClassify
import GSpinGGP.TraceFormula.AlgEquivTransport
import GSpinGGP.TraceFormula.CThetaTransport
import GSpinGGP.TraceFormula.JHatLieZeroExists
import GSpinGGP.TraceFormula.SOLieProductGerm
import GSpinGGP.TraceFormula.SOLieRegularOpen
import GSpinGGP.TraceFormula.W1KappaDecomp

/-!
# Orbit measures and `ĵ` on centralizers in `so(W) ⊕ so(V)`

For `X ∈ so(W) ⊕ so(V)` semisimple (neither `W` nor `V` a hyperbolic plane), every nilpotent
orbit of `𝔤_X` under `Ḡ_X` carries an orbit measure and a function `ĵ` for Luo's trace form.

* `GGPData.exists_isOrbitMeasure_isJHat_luoOf`: for the Luo datum `d.luoOf` of a GGP datum.  With
  `X = ad D`, `D ∈ 𝔤⁰` semisimple, `ad` is an isomorphism of descent data from `(Z_G(D), 𝔤⁰_D)`
  with `bilin` to `(Ḡ_X, 𝔤_X)` with the rescaled trace form `B(c ·, ·)` (`adCentralizerIso`,
  `scaleForm_traceForm_toSOLin`); Harish-Chandra's existence statement on `𝔤⁰_D`
  (`GGPData.exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero`) is transported by
  `CentralizerIso.exists_isOrbitMeasure_isJHat_iff`, and the scaling by `c` by
  `isOrbitMeasure_scale_iff` and `isJHat_scale_iff`.
* `LuoDatum.exists_isOrbitMeasure_isJHat_lie`: for every Luo datum `L`, from `L.toGGP.luoOf` by
  `toGGPAlgEquivData` (the identity on `End W`, conjugation by `L.toGGPIso⁻¹` on `End V`).
* `LuoDatum.jHat_nilOrbitSum_of_not_isHypPlane`,
  `isLieQuasiCharacter_pureTensorLie_of_not_isHypPlane`,
  `germLie_pureTensorLie_of_not_isHypPlane`, `germLie_unique_SOV_of_isRegularSS_of_not_isHypPlane`,
  `germLie_unique_SOW_of_isRegularSS_of_not_isHypPlane`,
  `germLie_unique_SOV_of_not_isHypPlane`, `germLie_unique_SOW_of_not_isHypPlane`: the product
  formulas of `SOLieProductGerm` with their hypotheses on openness (`SOLieRegularOpen`), on orbit
  measures and `ĵ`, and (for the last two) on the regular semisimple partner discharged.
-/

noncomputable section

open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

section Generic

variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A]
  [IsModuleTopology F A]
  {A' : Type*} [Ring A'] [Algebra F A'] [TopologicalSpace A'] [Module.Finite F A']
  [IsModuleTopology F A']

/-- Existence of orbit measures and `ĵ` on every nilpotent orbit only depends on `(G, 𝔤)`. -/
theorem forall_exists_isOrbitMeasure_isJHat_of_eq {G₁ G₂ : Subgroup Aˣ}
    {𝔤₁ 𝔤₂ : LieSubalgebra F A} (hG : G₁ = G₂) (h𝔤 : 𝔤₁ = 𝔤₂) (b : LinearMap.BilinForm F A)
    (ψ : NontrivialAddChar F)
    (h : ∀ O : NilOrbit G₁ 𝔤₁, (∃ μ, IsOrbitMeasure G₁ 𝔤₁ b ψ O μ) ∧ ∃ j, IsJHat G₁ 𝔤₁ b ψ O j) :
    ∀ O : NilOrbit G₂ 𝔤₂, (∃ μ, IsOrbitMeasure G₂ 𝔤₂ b ψ O μ) ∧ ∃ j, IsJHat G₂ 𝔤₂ b ψ O j := by
  subst hG h𝔤
  exact h

/-- **Orbit measures and `ĵ` on every nilpotent orbit pass along an isomorphism of descent
data** (`CentralizerIso.exists_isOrbitMeasure_isJHat_iff`; `ι` is onto on orbits), when orbit
measures on the target are unique. -/
theorem CentralizerIso.forall_exists_isOrbitMeasure_isJHat {G : Subgroup Aˣ}
    {𝔤 : LieSubalgebra F A} {b : LinearMap.BilinForm F A} {G' : Subgroup A'ˣ}
    {𝔤' : LieSubalgebra F A'} {b' : LinearMap.BilinForm F A'} {x : Aˣ} {y : A'ˣ}
    (ι : CentralizerIso G 𝔤 b G' 𝔤' b' x y)
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) (ψ : NontrivialAddChar F)
    (hu' : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' μ →
      IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' ν → μ = ν)
    (h : ∀ O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)),
      (∃ μ, IsOrbitMeasure (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O μ) ∧
        ∃ j, IsJHat (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O j) :
    ∀ O' : NilOrbit (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')),
      (∃ μ, IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' μ) ∧
        ∃ j, IsJHat (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' j := by
  intro O'
  obtain ⟨O, rfl⟩ := (ι.nilOrbitEquiv hG).surjective O'
  exact (ι.exists_isOrbitMeasure_isJHat_iff hG ψ hu' O).mpr (h O)

end Generic

namespace GGPData

variable (d : GGPData F) (ψ : NontrivialAddChar F)

/-- **Orbit measures and `ĵ` exist on `(Ḡ_X, 𝔤_X)` for Luo's trace form**, for `d.luoOf` and
`X ∈ so(W) ⊕ so(V)` semisimple (neither `W` nor `V` a hyperbolic plane). -/
theorem exists_isOrbitMeasure_isJHat_luoOf (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {X : d.luoOf.Amb} (hX : X ∈ d.luoOf.lie) (hss : IsSS F X)
    (O : NilOrbit (lieGrpCentralizer d.luoOf.Gbar X) (lieCentralizer d.luoOf.lie X)) :
    (∃ μ, IsOrbitMeasure (lieGrpCentralizer d.luoOf.Gbar X) (lieCentralizer d.luoOf.lie X)
        d.luoOf.traceForm ψ O μ) ∧
      ∃ j, IsJHat (lieGrpCentralizer d.luoOf.Gbar X) (lieCentralizer d.luoOf.lie X)
        d.luoOf.traceForm ψ O j := by
  obtain ⟨D, hD, rfl⟩ := d.exists_toSOLin_eq hX
  have hssD : IsSS F D := (d.isSS_toSOLin_iff hD).mp hss
  have ha := formConst_ne_zero (F := F) (Module.finrank F (Fin d.m → F))
  have hb := formConst_ne_zero (F := F) (Module.finrank F d.V)
  set c := d.luoOf.scalarUnit ha hb
  have hform : ∀ Y ∈ d.lieZero, ∀ Z ∈ d.lieZero,
      scaleForm d.luoOf.traceForm (c : d.luoOf.Amb) (d.toSOLin Y) (d.toSOLin Z) =
        d.bilin Y Z := fun _ hY _ hZ => d.scaleForm_traceForm_toSOLin hY hZ
  set ι := d.adCentralizerIso hW hV hD c hform
  have hG₀ : ∀ g ∈ lieGrpCentralizer d.G D, ∀ Y ∈ lieCentralizer d.lieZero D,
      (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ lieCentralizer d.lieZero D :=
    fun _ hg _ hY => d.conj_mem_lieCentralizer_lieZero hg hY
  have e𝔤₀ : lieCentralizer (lieCentralizer d.lieZero D) ((1 : d.ambientˣ) : d.ambient)
      = lieCentralizer d.lieZero D := by rw [Units.val_one, lieCentralizer_one]
  have e𝔤₁ : lieCentralizer (lieCentralizer d.luoOf.lie (d.toSOLin D))
      ((1 : d.luoOf.Ambˣ) : d.luoOf.Amb) = lieCentralizer d.luoOf.lie (d.toSOLin D) := by
    rw [Units.val_one, lieCentralizer_one]
  have eG₀ := grpCentralizer_one (lieGrpCentralizer d.G D)
  have eG₁ := grpCentralizer_one (lieGrpCentralizer d.luoOf.Gbar (d.toSOLin D))
  -- uniqueness of orbit measures on `𝔤_X`, for any form
  have hu' : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer (lieGrpCentralizer d.luoOf.Gbar
      (d.toSOLin D)) 1) (lieCentralizer (lieCentralizer d.luoOf.lie
        (d.toSOLin D)) ((1 : d.luoOf.Ambˣ) : d.luoOf.Amb))
        (scaleForm d.luoOf.traceForm (c : d.luoOf.Amb)) ψ O' μ →
      IsOrbitMeasure (grpCentralizer (lieGrpCentralizer d.luoOf.Gbar
      (d.toSOLin D)) 1) (lieCentralizer (lieCentralizer d.luoOf.lie
        (d.toSOLin D)) ((1 : d.luoOf.Ambˣ) : d.luoOf.Amb))
        (scaleForm d.luoOf.traceForm (c : d.luoOf.Amb)) ψ O' ν → μ = ν := by
    rw [eG₁, e𝔤₁]
    exact fun _ _ _ h1 h2 => d.isOrbitMeasure_unique_luo _ h1 h2
  -- Harish-Chandra on `𝔤⁰_D`, transported by `ad` to `B(c ·, ·)` on `𝔤_X`
  have hsc := forall_exists_isOrbitMeasure_isJHat_of_eq eG₁ e𝔤₁ _ ψ
    (ι.forall_exists_isOrbitMeasure_isJHat hG₀ ψ hu'
      (forall_exists_isOrbitMeasure_isJHat_of_eq eG₀.symm e𝔤₀.symm _ ψ
        (d.exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero ψ hD hssD)))
  -- remove the scaling
  have hXm : d.toSOLin D ∈ d.luoOf.lie := d.toSO_mem ⟨_, hD⟩
  have hss' : IsSS F (d.toSOLin D) := d.isSS_toSOLin hD hssD
  have hc : ∀ a' : d.luoOf.Amb, (c : d.luoOf.Amb) * a' = a' * c :=
    LuoDatum.scalarUnit_central ha hb
  have hc𝔤 : ∀ Y ∈ lieCentralizer d.luoOf.lie (d.toSOLin D),
      (c : d.luoOf.Amb) * Y ∈ lieCentralizer d.luoOf.lie (d.toSOLin D) :=
    fun _ hY => (LuoDatum.scalarUnit_mul_mem_lieCentralizer ha hb hY).1
  have hc𝔤' : ∀ Y ∈ lieCentralizer d.luoOf.lie (d.toSOLin D),
      ((c⁻¹ : d.luoOf.Ambˣ) : d.luoOf.Amb) * Y ∈ lieCentralizer d.luoOf.lie (d.toSOLin D) :=
    fun _ hY => (LuoDatum.scalarUnit_mul_mem_lieCentralizer ha hb hY).2
  have hbc : ∀ Y Z : d.luoOf.Amb, d.luoOf.traceForm ((c : d.luoOf.Amb) * Y) Z =
      d.luoOf.traceForm Y ((c : d.luoOf.Amb) * Z) := LuoDatum.traceForm_scalarUnit ha hb
  have hnd₁ : (restrictForm (lieCentralizer d.luoOf.lie (d.toSOLin D))
      d.luoOf.traceForm).Nondegenerate :=
    restrictForm_lieCentralizer_nondegenerate_of_isSS
      (d.luoOf.restrictForm_lie_traceForm_nondegenerate d.nondeg_QV)
      d.luoOf.traceForm_invariant hXm (LieAlgebra.ad_isSemisimple_of_isSemisimple_mulLeft hss')
  obtain ⟨O₀, rfl⟩ := (nilScaleEquiv (G := lieGrpCentralizer d.luoOf.Gbar (d.toSOLin D)) c hc
    hc𝔤 hc𝔤').surjective O
  obtain ⟨⟨μ₀, hμ₀⟩, ⟨j₀, hj₀⟩⟩ := hsc O₀
  exact ⟨⟨_, (isOrbitMeasure_scale_iff ψ c hc hc𝔤 hc𝔤' hbc O₀ μ₀).mpr hμ₀⟩,
    ⟨j₀, (isJHat_scale_iff ψ c hc hc𝔤 hc𝔤' hbc hnd₁
      (fun _ _ _ h1 h2 => d.isOrbitMeasure_unique_luo _ h1 h2) O₀ j₀).mp hj₀⟩⟩

end GGPData

/-! ## From `L.toGGP.luoOf` to `L` -/

namespace LuoDatum

variable (L : LuoDatum F)

/-- `End W × End V'` of `L.toGGP.luoOf` is `End W × End V`: the identity on `End W` and
conjugation by `L.toGGPIso⁻¹ : V' ≅ V` on `End V'`. -/
def toGGPAlgEquiv : L.toGGP.luoOf.Amb ≃ₐ[F] L.Amb :=
  AlgEquiv.prodCongr ((QuadraticMap.IsometryEquiv.refl L.QW).toLinearEquiv.conjAlgEquiv F)
    (L.toGGPIso.symm.toLinearEquiv.conjAlgEquiv F)

/-- **`L.toGGPAlgEquiv` matches `(Ḡ, 𝔤, B)` of `L.toGGP.luoOf` with that of `L`.** -/
def toGGPAlgEquivData : AlgEquivData L.toGGP.luoOf.Gbar L.toGGP.luoOf.lie
    L.toGGP.luoOf.traceForm L.Gbar L.lie L.traceForm where
  Ψ := L.toGGPAlgEquiv
  mem_G_iff u v h := by
    have h1 : ((L.unitFst v : (Module.End F L.W)ˣ) : Module.End F L.W) =
        (QuadraticMap.IsometryEquiv.refl L.QW).toLinearEquiv.conjAlgEquiv F
          ((L.toGGP.luoOf.unitFst u : (Module.End F L.toGGP.luoOf.W)ˣ) :
            Module.End F L.toGGP.luoOf.W) := by
      have := congrArg Prod.fst h
      exact this
    have h2 : ((L.unitSnd v : (Module.End F L.V)ˣ) : Module.End F L.V) =
        L.toGGPIso.symm.toLinearEquiv.conjAlgEquiv F
          ((L.toGGP.luoOf.unitSnd u : (Module.End F L.toGGP.luoOf.V)ˣ) :
            Module.End F L.toGGP.luoOf.V) := by
      have := congrArg Prod.snd h
      exact this
    exact and_congr (conjAlgEquiv_mem_SOu_iff _ h1) (conjAlgEquiv_mem_SOu_iff _ h2)
  mem_𝔤_iff Y := by
    change L.fstA (L.toGGPAlgEquiv Y) ∈ (bform L.QW).skewAdjointSubmodule ∧
        L.sndA (L.toGGPAlgEquiv Y) ∈ (bform L.QV).skewAdjointSubmodule ↔
      L.toGGP.luoOf.fstA Y ∈ (bform L.toGGP.luoOf.QW).skewAdjointSubmodule ∧
        L.toGGP.luoOf.sndA Y ∈ (bform L.toGGP.luoOf.QV).skewAdjointSubmodule
    simp only [LinearMap.mem_skewAdjointSubmodule]
    exact and_congr (isSkewAdjoint_conjAlgEquiv_iff _ _) (isSkewAdjoint_conjAlgEquiv_iff _ _)
  map_b Y Z := by
    change ⅟(2 : F) * (LinearMap.trace F L.W
        ((QuadraticMap.IsometryEquiv.refl L.QW).toLinearEquiv.conjAlgEquiv F
          (L.toGGP.luoOf.fstA Y) *
        (QuadraticMap.IsometryEquiv.refl L.QW).toLinearEquiv.conjAlgEquiv F
          (L.toGGP.luoOf.fstA Z)) +
      LinearMap.trace F L.V (L.toGGPIso.symm.toLinearEquiv.conjAlgEquiv F (L.toGGP.luoOf.sndA Y) *
        L.toGGPIso.symm.toLinearEquiv.conjAlgEquiv F (L.toGGP.luoOf.sndA Z))) =
      ⅟(2 : F) * (LinearMap.trace F L.toGGP.luoOf.W (L.toGGP.luoOf.fstA Y * L.toGGP.luoOf.fstA Z) +
        LinearMap.trace F L.toGGP.luoOf.V (L.toGGP.luoOf.sndA Y * L.toGGP.luoOf.sndA Z))
    congr 2
    exact trace_conjAlgEquiv_mul L.toGGPIso.symm.toLinearEquiv _ _

theorem not_isHypPlane_toGGP_QV (hV : ¬ IsHypPlane L.QV) : ¬ IsHypPlane L.toGGP.QV := fun h =>
  hV ⟨by rw [L.toGGPIso.toLinearEquiv.finrank_eq]; exact h.1,
    LeviAux.isNondeg_of_isometryEquiv L.toGGPIso.symm h.2.1,
    by rw [QuadClassify.wittIndex_eq_of_isometryEquiv L.toGGPIso]; exact h.2.2⟩

/-- **Orbit measures and `ĵ` exist on `(Ḡ_X, 𝔤_X)` for the trace form**, for every Luo datum and
every semisimple `X ∈ so(W) ⊕ so(V)` (neither `W` nor `V` a hyperbolic plane): Harish-Chandra's
existence statement (`hc_exists_isOrbitMeasure_isJHat`) through
`GGPData.exists_isOrbitMeasure_isJHat_luoOf` for `L.toGGP`, transported to `L` by
`toGGPAlgEquivData`. -/
theorem exists_isOrbitMeasure_isJHat_lie (ψ : NontrivialAddChar F) (hW : ¬ IsHypPlane L.QW)
    (hV : ¬ IsHypPlane L.QV) {X : L.Amb} (hX : X ∈ L.lie) (hss : IsSS F X)
    (O : NilOrbit (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X)) :
    (∃ μ, IsOrbitMeasure (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ O
        μ) ∧
      ∃ j, IsJHat (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ O j := by
  set D := L.toGGPAlgEquivData
  set d := L.toGGP
  obtain ⟨X', rfl⟩ := D.Ψ.surjective X
  have hX' : X' ∈ d.luoOf.lie := (D.mem_𝔤_iff X').mp hX
  have hss' : IsSS F (D.Ψ.symm (D.Ψ X')) := isSS_algHom D.Ψ.symm.toAlgHom hss
  rw [AlgEquiv.symm_apply_apply] at hss'
  set ι := D.centralizerIso X'
  have e𝔤₀ : lieCentralizer (lieCentralizer L.lie (D.Ψ X')) ((1 : L.Ambˣ) : L.Amb)
      = lieCentralizer L.lie (D.Ψ X') := by rw [Units.val_one, lieCentralizer_one]
  have e𝔤₁ : lieCentralizer (lieCentralizer d.luoOf.lie X') ((1 : d.luoOf.Ambˣ) : d.luoOf.Amb)
      = lieCentralizer d.luoOf.lie X' := by rw [Units.val_one, lieCentralizer_one]
  have eG₀ := grpCentralizer_one (lieGrpCentralizer L.Gbar (D.Ψ X'))
  have eG₁ := grpCentralizer_one (lieGrpCentralizer d.luoOf.Gbar X')
  have hG₀ := conj_mem_lieCentralizer_of_mem_lieGrpCentralizer L.conj_mem_lie_of_mem_Gbar
    (D.Ψ X')
  have hu' : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer (lieGrpCentralizer d.luoOf.Gbar X') 1)
      (lieCentralizer (lieCentralizer d.luoOf.lie X') ((1 : d.luoOf.Ambˣ) : d.luoOf.Amb))
        d.luoOf.traceForm ψ O' μ →
      IsOrbitMeasure (grpCentralizer (lieGrpCentralizer d.luoOf.Gbar X') 1)
      (lieCentralizer (lieCentralizer d.luoOf.lie X') ((1 : d.luoOf.Ambˣ) : d.luoOf.Amb))
        d.luoOf.traceForm ψ O' ν → μ = ν := by
    rw [eG₁, e𝔤₁]
    exact fun _ _ _ h1 h2 => d.isOrbitMeasure_unique_luo _ h1 h2
  have htarget := forall_exists_isOrbitMeasure_isJHat_of_eq eG₁.symm e𝔤₁.symm _ ψ
    (d.exists_isOrbitMeasure_isJHat_luoOf ψ hW (L.not_isHypPlane_toGGP_QV hV) hX' hss')
  have hsource : ∀ O₀ : NilOrbit (grpCentralizer (lieGrpCentralizer L.Gbar (D.Ψ X')) 1)
      (lieCentralizer (lieCentralizer L.lie (D.Ψ X')) ((1 : L.Ambˣ) : L.Amb)),
      (∃ μ, IsOrbitMeasure _ _ L.traceForm ψ O₀ μ) ∧ ∃ j, IsJHat _ _ L.traceForm ψ O₀ j :=
    fun O₀ => (ι.exists_isOrbitMeasure_isJHat_iff hG₀ ψ hu' O₀).mp (htarget _)
  exact forall_exists_isOrbitMeasure_isJHat_of_eq eG₀ e𝔤₀ _ ψ hsource O

/-! ## The product formulas without the hypotheses on openness and on `ĵ` -/

section Corollaries

variable (ψ : NontrivialAddChar F)

/-- **`jHat_nilOrbitSum` for every Luo datum** (neither `W` nor `V` a hyperbolic plane): the
openness hypotheses are `isOpen_setOf_isRegularSS_lieCentralizer_soW/soV`, the existence of orbit
measures and `ĵ` is `exists_isOrbitMeasure_isJHat_lie`. -/
theorem jHat_nilOrbitSum_of_not_isHypPlane (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    {X : L.Amb} (hX : X ∈ L.lie) (hss : IsSS F X)
    (O : NilOrbit (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)) ×
        NilOrbit (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)))
    {Y : L.Amb} (hY : Y ∈ lieCentralizer L.lie X)
    (hYr : IsRegularSS (lieCentralizer L.lie X) Y) :
    jHat (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ (L.nilOrbitSum X O) Y =
      jHat (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)) L.bW ψ O.1
          (L.ofW (L.fstA Y)) *
        jHat (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)) L.bV ψ O.2
          (L.ofV (L.sndA Y)) :=
  L.jHat_nilOrbitSum ψ hX hss
    (L.isOpen_setOf_isRegularSS_lieCentralizer_soW hX.1 (isSS_algHom L.fstA hss))
    (L.isOpen_setOf_isRegularSS_lieCentralizer_soV hX.2 (isSS_algHom L.sndA hss))
    (L.exists_isOrbitMeasure_isJHat_lie ψ hW hV hX hss) O hY hYr

/-- **`θ_W ⊗ θ_V` is a quasi-character on `𝔤(F)`** for quasi-characters `θ_W` on `so(W)(F)` and
`θ_V` on `so(V)(F)`, for every Luo datum (neither `W` nor `V` a hyperbolic plane):
`isLieQuasiCharacter_pureTensorLie` with its hypotheses discharged. -/
theorem isLieQuasiCharacter_pureTensorLie_of_not_isHypPlane (hW : ¬ IsHypPlane L.QW)
    (hV : ¬ IsHypPlane L.QV) {θW : ↥L.soW → ℂ} {θV : ↥L.soV → ℂ}
    (hθW : IsLieQuasiCharacter L.SOW L.soW L.bW ψ θW)
    (hθV : IsLieQuasiCharacter L.SOV L.soV L.bV ψ θV) :
    IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ (L.pureTensorLie θW θV) :=
  L.isLieQuasiCharacter_pureTensorLie ψ hθW hθV
    (fun _ hY hss => L.isOpen_setOf_isRegularSS_lieCentralizer_soW hY hss)
    (fun _ hY hss => L.isOpen_setOf_isRegularSS_lieCentralizer_soV hY hss)
    (fun _ hX hss => L.exists_isOrbitMeasure_isJHat_lie ψ hW hV hX hss)

/-- **The regular germs of `θ_W ⊗ θ_V` are the products of those of `θ_W` and `θ_V`**, for every
Luo datum (neither `W` nor `V` a hyperbolic plane): `germLie_pureTensorLie` with its hypotheses on
openness and on `ĵ` discharged. -/
theorem germLie_pureTensorLie_of_not_isHypPlane (hW : ¬ IsHypPlane L.QW)
    (hV : ¬ IsHypPlane L.QV) (θW : ↥L.soW → ℂ) (θV : ↥L.soV → ℂ) {X : L.Amb} (hX : X ∈ L.lie)
    (hss : IsSS F X)
    (hexW : ∃ c, HasGermExpansionLie L.SOW L.soW L.bW ψ θW (L.compW X) c)
    (hexV : ∃ c, HasGermExpansionLie L.SOV L.soV L.bV ψ θV (L.compV X) c)
    (O : NilOrbit (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)) ×
        NilOrbit (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)))
    (hO : O.1 ∈ NilReg _ _ ∧ O.2 ∈ NilReg _ _) :
    germLie L.Gbar L.lie L.traceForm ψ (L.pureTensorLie θW θV) X (L.nilOrbitSum X O) =
      germLie L.SOW L.soW L.bW ψ θW (L.compW X) O.1 *
        germLie L.SOV L.soV L.bV ψ θV (L.compV X) O.2 :=
  L.germLie_pureTensorLie ψ θW θV hX hss
    (L.isOpen_setOf_isRegularSS_lieCentralizer_soW hX.1 (isSS_algHom L.fstA hss))
    (L.isOpen_setOf_isRegularSS_lieCentralizer_soV hX.2 (isSS_algHom L.sndA hss))
    (L.exists_isOrbitMeasure_isJHat_lie ψ hW hV hX hss) hexW hexV O hO

/-- **Uniqueness of regular germs on `so(V)`** at `X_V`, given a regular semisimple partner `X_W`
in `so(W)` (`X = (X_W, X_V)`), for every Luo datum (neither `W` nor `V` a hyperbolic plane):
`germLie_unique_SOV_of_isRegularSS` with its hypotheses on openness and on `ĵ` discharged. -/
theorem germLie_unique_SOV_of_isRegularSS_of_not_isHypPlane (hW : ¬ IsHypPlane L.QW)
    (hV : ¬ IsHypPlane L.QV) (τ : ↥L.soV → ℂ) {X : L.Amb} (hX : X ∈ L.lie) (hss : IsSS F X)
    (hXW : IsRegularSS L.soW (L.compW X))
    (c c' : NilOrbit (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)) → ℂ)
    (hc : HasGermExpansionLie L.SOV L.soV L.bV ψ τ (L.compV X) c)
    (hc' : HasGermExpansionLie L.SOV L.soV L.bV ψ τ (L.compV X) c') :
    ∀ O ∈ NilReg (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)),
      c O = c' O :=
  L.germLie_unique_SOV_of_isRegularSS ψ τ hX hss hXW
    (L.isOpen_setOf_isRegularSS_lieCentralizer_soW hX.1 (isSS_algHom L.fstA hss))
    (L.isOpen_setOf_isRegularSS_lieCentralizer_soV hX.2 (isSS_algHom L.sndA hss))
    (L.exists_isOrbitMeasure_isJHat_lie ψ hW hV hX hss) c c' hc hc'

/-- **Uniqueness of regular germs on `so(W)`** at `X_W`, given a regular semisimple partner `X_V`
in `so(V)`, for every Luo datum (neither `W` nor `V` a hyperbolic plane):
`germLie_unique_SOW_of_isRegularSS` with its hypotheses on openness and on `ĵ` discharged. -/
theorem germLie_unique_SOW_of_isRegularSS_of_not_isHypPlane (hW : ¬ IsHypPlane L.QW)
    (hV : ¬ IsHypPlane L.QV) (τ : ↥L.soW → ℂ) {X : L.Amb} (hX : X ∈ L.lie) (hss : IsSS F X)
    (hXV : IsRegularSS L.soV (L.compV X))
    (c c' : NilOrbit (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)) → ℂ)
    (hc : HasGermExpansionLie L.SOW L.soW L.bW ψ τ (L.compW X) c)
    (hc' : HasGermExpansionLie L.SOW L.soW L.bW ψ τ (L.compW X) c') :
    ∀ O ∈ NilReg (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)),
      c O = c' O :=
  L.germLie_unique_SOW_of_isRegularSS ψ τ hX hss hXV
    (L.isOpen_setOf_isRegularSS_lieCentralizer_soW hX.1 (isSS_algHom L.fstA hss))
    (L.isOpen_setOf_isRegularSS_lieCentralizer_soV hX.2 (isSS_algHom L.sndA hss))
    (L.exists_isOrbitMeasure_isJHat_lie ψ hW hV hX hss) c c' hc hc'

/-- **Uniqueness of regular germs on `so(V)`** at any semisimple `X_V ∈ so(V)`, for every Luo
datum (neither `W` nor `V` a hyperbolic plane): pair `X_V` with a regular semisimple element of
`so(W)` (`exists_isRegularSS_soW`) and apply
`germLie_unique_SOV_of_isRegularSS_of_not_isHypPlane`. -/
theorem germLie_unique_SOV_of_not_isHypPlane (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    (τ : ↥L.soV → ℂ) {XV : L.EndV} (hXV : XV ∈ L.soV) (hss : IsSS F XV)
    (c c' : NilOrbit (lieGrpCentralizer L.SOV XV) (lieCentralizer L.soV XV) → ℂ)
    (hc : HasGermExpansionLie L.SOV L.soV L.bV ψ τ XV c)
    (hc' : HasGermExpansionLie L.SOV L.soV L.bV ψ τ XV c') :
    ∀ O ∈ NilReg (lieGrpCentralizer L.SOV XV) (lieCentralizer L.soV XV), c O = c' O := by
  obtain ⟨XW, hXW, hregW⟩ := L.exists_isRegularSS_soW
  have hX : L.pair XW XV ∈ L.lie := ⟨hXW, hXV⟩
  have hssX : IsSS F (L.pair XW XV) := isSS_prod hregW.1 hss
  exact L.germLie_unique_SOV_of_isRegularSS_of_not_isHypPlane ψ hW hV τ hX hssX hregW c c' hc hc'

/-- **Uniqueness of regular germs on `so(W)`** at any semisimple `X_W ∈ so(W)`, for every Luo
datum (neither `W` nor `V` a hyperbolic plane): pair `X_W` with a regular semisimple element of
`so(V)` (`exists_isRegularSS_soV`) and apply
`germLie_unique_SOW_of_isRegularSS_of_not_isHypPlane`. -/
theorem germLie_unique_SOW_of_not_isHypPlane (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    (τ : ↥L.soW → ℂ) {XW : L.EndW} (hXW : XW ∈ L.soW) (hss : IsSS F XW)
    (c c' : NilOrbit (lieGrpCentralizer L.SOW XW) (lieCentralizer L.soW XW) → ℂ)
    (hc : HasGermExpansionLie L.SOW L.soW L.bW ψ τ XW c)
    (hc' : HasGermExpansionLie L.SOW L.soW L.bW ψ τ XW c') :
    ∀ O ∈ NilReg (lieGrpCentralizer L.SOW XW) (lieCentralizer L.soW XW), c O = c' O := by
  obtain ⟨XV, hXV, hregV⟩ := L.exists_isRegularSS_soV
  have hX : L.pair XW XV ∈ L.lie := ⟨hXW, hXV⟩
  have hssX : IsSS F (L.pair XW XV) := isSS_prod hss hregV.1
  exact L.germLie_unique_SOW_of_isRegularSS_of_not_isHypPlane ψ hW hV τ hX hssX hregV c c' hc hc'

end Corollaries

end LuoDatum

end GSpinGGP
