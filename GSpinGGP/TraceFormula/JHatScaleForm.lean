/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviGLPart
import GSpinGGP.Literature.KottwitzClay
import GSpinGGP.TraceFormula.JHatScale

/-!
# `ĵ` under rescaling of the two factors of the trace form by squares

* `GGPData.scalarPairUnit`: the central unit `(a, c)` of `C(W) × C(V)`;
* `GGPData.nilScale_pair_sq_eq`: `(α², β²) O = O` for the nilpotent orbits of `𝔤_x`, from
  `kottwitz_nilpotent_sq_smul`;
* `GGPData.jHat_scaleForm_sq`: hence on `𝔤_x`, multiplying the two factors of the trace form of
  `C(W) × C(V)` by squares `α²`, `β²` does not change `ĵ` (Beuzart-Plessis, Astérisque 418, §1.8;
  Thesis §4.1.1).
-/

noncomputable section

open Topology MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

section Scalars

variable {K : Type*} [Field K] [Invertible (2 : K)] (d : GGPData K)

/-- The central unit `(a, c)` of `C(W) × C(V)`. -/
def scalarPairUnit {a c : K} (ha : a ≠ 0) (hc : c ≠ 0) : d.ambientˣ where
  val := (algebraMap K _ a, algebraMap K _ c)
  inv := (algebraMap K _ a⁻¹, algebraMap K _ c⁻¹)
  val_inv := Prod.ext (by change algebraMap K _ a * algebraMap K _ a⁻¹ = 1
                          rw [← map_mul, mul_inv_cancel₀ ha, map_one])
    (by change algebraMap K _ c * algebraMap K _ c⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hc, map_one])
  inv_val := Prod.ext (by change algebraMap K _ a⁻¹ * algebraMap K _ a = 1
                          rw [← map_mul, inv_mul_cancel₀ ha, map_one])
    (by change algebraMap K _ c⁻¹ * algebraMap K _ c = 1
        rw [← map_mul, inv_mul_cancel₀ hc, map_one])

theorem scalar_mul_mem_lieCentralizer (a c : K) (x : d.ambient) {Y : d.ambient}
    (hY : Y ∈ lieCentralizer d.lie x) :
    ((algebraMap K _ a, algebraMap K _ c) : d.ambient) * Y ∈ lieCentralizer d.lie x := by
  obtain ⟨⟨h1, h2⟩, hYx⟩ := mem_lieCentralizer.mp hY
  refine mem_lieCentralizer.mpr ⟨⟨?_, ?_⟩, ?_⟩
  · change algebraMap K _ a * Y.1 ∈ gspin d.QW
    rw [← Algebra.smul_def]; exact (gspin d.QW).smul_mem a h1
  · change algebraMap K _ c * Y.2 ∈ gspin d.QV
    rw [← Algebra.smul_def]; exact (gspin d.QV).smul_mem c h2
  · exact ((d.commute_scalar a c x).symm.mul_right hYx).eq

/-- The trace form is balanced over the scalars `F × F`. -/
theorem bilin_scalar_mul (a c : K) (Y Z : d.ambient) :
    d.bilin (((algebraMap K _ a, algebraMap K _ c) : d.ambient) * Y) Z =
      d.bilin Y (((algebraMap K _ a, algebraMap K _ c) : d.ambient) * Z) := by
  rw [bilin_apply, bilin_apply, (d.commute_scalar a c Y).eq, mul_assoc]

end Scalars

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **Nilpotent orbits of `𝔤_x` are stable under `(α², β²)`**: apply `kottwitz_nilpotent_sq_smul` to
`α` and `β`, and take the first component of one conjugating element and the second of the other. -/
theorem nilScale_pair_sq_eq (x : ↥d.G) (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) {α β : F}
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hc : ∀ a : d.ambient, ((algebraMap F _ (α ^ 2), algebraMap F _ (β ^ 2)) : d.ambient) * a =
      a * (algebraMap F _ (α ^ 2), algebraMap F _ (β ^ 2)))
    (hc𝔤 : ∀ Y ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient),
      ((algebraMap F _ (α ^ 2), algebraMap F _ (β ^ 2)) : d.ambient) * Y ∈
        lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
    (O : NilOrbit (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) :
    nilScale _ hc hc𝔤 O = O := by
  induction O using Quotient.inductionOn with | h N => ?_
  rw [nilScale_mk]
  obtain ⟨h₁, hx₁, hN₁⟩ := kottwitz_nilpotent_sq_smul d x hx N.2.1 N.2.2 hα
  obtain ⟨h₂, hx₂, hN₂⟩ := kottwitz_nilpotent_sq_smul d x hx N.2.1 N.2.2 hβ
  set h : ↥d.G := d.pair (d.fst h₁, d.snd h₂)
  refine Eq.symm (Quotient.sound (show ∃ g ∈ grpCentralizer d.G x, _ from
    ⟨(h : d.ambientˣ), Subgroup.mem_inf.mpr ⟨h.2,
      Subgroup.mem_centralizer_singleton_iff.mpr (Units.ext (Prod.ext ?_ ?_))⟩, ?_⟩))
  · exact congrArg (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient).1) hx₁
  · exact congrArg (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient).2) hx₂
  · refine Prod.ext ?_ ?_
    · refine (congrArg Prod.fst hN₁).trans ?_
      exact Algebra.smul_def _ _
    · refine (congrArg Prod.snd hN₂).trans ?_
      exact Algebra.smul_def _ _

/-- Orbit measures on `(G_x, 𝔤_x)` for the form `b((a, c) ·, ·)` are unique. -/
theorem isOrbitMeasure_unique_scaleForm (ψ : NontrivialAddChar F) (x : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0)
    (O : NilOrbit (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)))
    (μ ν : Measure ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)))
    (hμ : IsOrbitMeasure _ _ (scaleForm d.bilin (algebraMap F _ a, algebraMap F _ c)) ψ O μ)
    (hν : IsOrbitMeasure _ _ (scaleForm d.bilin (algebraMap F _ a, algebraMap F _ c)) ψ O ν) :
    μ = ν := by
  let v := d.scalarPairUnit ha hc
  have hvc : ∀ z : d.ambient, (v : d.ambient) * z = z * v := fun z => (d.commute_scalar a c z).eq
  have hv := fun Y hY =>
    d.scalar_mul_mem_lieCentralizer a c ((x : d.ambientˣ) : d.ambient) (Y := Y) hY
  have hv' := fun Y hY =>
    d.scalar_mul_mem_lieCentralizer a⁻¹ c⁻¹ ((x : d.ambientˣ) : d.ambient) (Y := Y) hY
  have key := isOrbitMeasure_scale_iff (G := grpCentralizer d.G x) (b := d.bilin) ψ v hvc hv hv'
    (d.bilin_scalar_mul a c) O
  have hinj : ∀ ρ : Measure ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)),
      (ρ.map (scaleEquiv v hv hv')).map (scaleEquiv v hv hv').symm = ρ := fun ρ => by
    rw [Measure.map_map (continuous_scaleEquiv_symm v hv hv').measurable
      (continuous_scaleEquiv v hv hv').measurable,
      show (⇑(scaleEquiv v hv hv').symm ∘ ⇑(scaleEquiv v hv hv')) = id from
        funext (scaleEquiv v hv hv').symm_apply_apply, Measure.map_id]
  rw [← hinj μ, ← hinj ν, isOrbitMeasure_unique d ψ x hx _ _ _ ((key μ).mpr hμ) ((key ν).mpr hν)]

/-- **`ĵ` on `(G_x, 𝔤_x)` does not change when the two factors of the trace form are multiplied by
squares** `α²`, `β²` (`jHat_scale` and `nilScale_pair_sq_eq`). -/
theorem jHat_scaleForm_sq (ψ : NontrivialAddChar F) (x : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) {α β : F} (hα : α ≠ 0) (hβ : β ≠ 0)
    (O : NilOrbit (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)))
    {X : d.ambient} (hX : X ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
    (hXr : IsRegularSS (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) X) :
    jHat (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
        (scaleForm d.bilin (algebraMap F _ (α ^ 2), algebraMap F _ (β ^ 2))) ψ O X =
      jHat (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
        d.bilin ψ O X := by
  have hα2 := pow_ne_zero 2 hα
  have hβ2 := pow_ne_zero 2 hβ
  let v := d.scalarPairUnit hα2 hβ2
  have hvc : ∀ z : d.ambient, (v : d.ambient) * z = z * v := fun z =>
    (d.commute_scalar (α ^ 2) (β ^ 2) z).eq
  have hv := fun Y hY =>
    d.scalar_mul_mem_lieCentralizer (α ^ 2) (β ^ 2) ((x : d.ambientˣ) : d.ambient) (Y := Y) hY
  have hv' := fun Y hY => d.scalar_mul_mem_lieCentralizer (α ^ 2)⁻¹ (β ^ 2)⁻¹
    ((x : d.ambientˣ) : d.ambient) (Y := Y) hY
  refine (jHat_scale ψ v hvc hv hv' (d.bilin_scalar_mul _ _)
    (restrictForm_lieCentralizer_nondegenerate d x hx)
    (isOpen_setOf_isRegularSS_lieCentralizer d x hx)
    (fun O' μ ν hμ hν => isOrbitMeasure_unique d ψ x hx O' μ ν hμ hν) O X hX hXr).trans ?_
  exact congrArg (fun O => jHat _ _ _ ψ O X) (d.nilScale_pair_sq_eq x hx hα hβ hvc hv O)

end GGPData

end GSpinGGP
