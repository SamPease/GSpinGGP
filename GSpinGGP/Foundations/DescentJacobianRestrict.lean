/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.DescentJacobian

/-!
# Non-vanishing of the descent Jacobian under change of Lie algebra and central translation

For a finite-dimensional algebra `A` over a local field `F`, a Lie subalgebra `𝔤 ⊆ A` and units
`x, y` of `A`, `η_x^𝔤(y) = |det(1 − Ad y)|_{𝔤/𝔤_x}|` (`descentJac`).

* `descentJac_ne_zero_of_le`: if `𝔥 ⊆ 𝔤` is a Lie subalgebra stable under `Ad y`, then
  `η_x^𝔤(y) ≠ 0` implies `η_x^𝔥(y) ≠ 0`: the inclusion `𝔥/𝔥_x → 𝔤/𝔤_x` is injective (as
  `𝔥_x = 𝔥 ∩ 𝔤_x`) and `Ad y`-equivariant, so injectivity of `1 − Ad y` on `𝔤/𝔤_x` passes to
  `𝔥/𝔥_x`.
* `descentJac_central_mul_ne_zero_iff`: `η_x^𝔤(c y) ≠ 0 ↔ η_x^𝔤(y) ≠ 0` for a central unit `c`
  (`Ad (c y) = Ad y`).
-/

noncomputable section

namespace GSpinGGP

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] {A : Type*} [Ring A]
  [Algebra F A]

/-- `η_x^𝔤(y) ≠ 0` forces `Ad y` to preserve `𝔤` and `y` to commute with `x` (otherwise
`descentJac` is `0` by definition). -/
theorem descentJac_ne_zero_imp {𝔤 : LieSubalgebra F A} {x y : Aˣ} (h : descentJac 𝔤 x y ≠ 0) :
    (∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) ∧ Commute (y : A) x := by
  classical
  by_contra hc
  exact h (by unfold descentJac; split_ifs; rfl)

variable [FiniteDimensional F A]

/-- **`η_x^𝔤(y) ≠ 0` implies `η_x^𝔥(y) ≠ 0` for a sub-Lie algebra `𝔥 ⊆ 𝔤` stable under
`Ad y`.** -/
theorem descentJac_ne_zero_of_le {𝔥 𝔤 : LieSubalgebra F A} (hle : 𝔥 ≤ 𝔤) {x y : Aˣ}
    (h𝔥 : ∀ X ∈ 𝔥.toSubmodule, conjAd F y X ∈ 𝔥.toSubmodule) (h : descentJac 𝔤 x y ≠ 0) :
    descentJac 𝔥 x y ≠ 0 := by
  obtain ⟨h𝔤, hxy⟩ := descentJac_ne_zero_imp h
  rw [descentJac_ne_zero_iff h𝔤 hxy] at h
  rw [descentJac_ne_zero_iff h𝔥 hxy]
  exact fun Y hY => h Y (hle hY)

/-- **`η_x^𝔤(c y) ≠ 0 ↔ η_x^𝔤(y) ≠ 0` for a central unit `c`.** -/
theorem descentJac_central_mul_ne_zero_iff {𝔤 : LieSubalgebra F A} {c : Aˣ}
    (hc : ∀ a : A, (c : A) * a = a * c) {x y : Aˣ} :
    descentJac 𝔤 x (c * y) ≠ 0 ↔ descentJac 𝔤 x y ≠ 0 := by
  have hcomm : Commute ((c * y : Aˣ) : A) x ↔ Commute (y : A) x := by
    constructor
    · intro h
      have : (y : A) = ((c⁻¹ : Aˣ) : A) * ((c * y : Aˣ) : A) := by
        rw [Units.val_mul, ← mul_assoc, Units.inv_mul, one_mul]
      rw [this]
      refine Commute.mul_left ?_ h
      exact (Commute.units_inv_left (show Commute (c : A) x from hc x))
    · intro h
      rw [Units.val_mul]
      exact Commute.mul_left (hc x) h
  have hAd : ∀ X, conjAd F (c * y) X = conjAd F y X := fun X => by rw [conjAd_central_mul c y hc]
  constructor
  · intro h
    obtain ⟨h𝔤, hxy⟩ := descentJac_ne_zero_imp h
    have h𝔤' : ∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule := fun X hX => by
      rw [← hAd]; exact h𝔤 X hX
    rw [descentJac_ne_zero_iff h𝔤 hxy] at h
    rw [descentJac_ne_zero_iff h𝔤' (hcomm.mp hxy)]
    intro Y hY hZ
    refine h Y hY ?_
    have e := hAd Y
    simp only [conjAd_apply] at e
    rw [e]; exact hZ
  · intro h
    obtain ⟨h𝔤, hxy⟩ := descentJac_ne_zero_imp h
    have h𝔤' : ∀ X ∈ 𝔤.toSubmodule, conjAd F (c * y) X ∈ 𝔤.toSubmodule := fun X hX => by
      rw [hAd]; exact h𝔤 X hX
    rw [descentJac_ne_zero_iff h𝔤 hxy] at h
    rw [descentJac_ne_zero_iff h𝔤' (hcomm.mpr hxy)]
    intro Y hY hZ
    refine h Y hY ?_
    have e := hAd Y
    simp only [conjAd_apply] at e
    rw [← e]; exact hZ

end GSpinGGP
