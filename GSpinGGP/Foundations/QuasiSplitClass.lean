/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.QuadraticForms

/-!
# Quasi-splitness through form classes

`GSpin(V)` is quasi-split iff `dim V ≤ 2 w(V) + 2` (`IsQuasiSplitQF`).  In terms of Tau Ceti's
monoid of isometry classes of nondegenerate forms: adding `m` hyperbolic planes raises the Witt
index by `m` and the dimension by `2m`, so it does not change quasi-splitness
(`isQuasiSplitQF_iff_of_formClass_eq`).
Also: the class of our hyperbolic space `Hᵐ` is `m` hyperbolic planes (`formClass_hypForm`).
-/

open Module TauCeti

namespace GSpinGGP

section QuasiSplit

variable {F : Type*} [Field F] [Invertible (2 : F)]

/-- `Hᵐ` is nondegenerate. -/
theorem nondegenerate_hypForm (m : ℕ) : (hypForm F m).Nondegenerate := by
  obtain ⟨e⟩ := hypForm_equivalent_hyperbolicPresentation (K := F) m
  exact e.nondegenerate_iff.mpr (nondegenerate_presentedForm _)

/-- The class of `Hᵐ` is `m` hyperbolic planes. -/
theorem formClass_hypForm (m : ℕ) :
    formClass (hypForm F m) (nondegenerate_hypForm m) = m • hyperbolicClass F := by
  rw [← mk_hyperbolicPresentation, ← formClass_presentedForm,
    formClass_eq_iff]
  exact hypForm_equivalent_hyperbolicPresentation m

/-- Quasi-splitness through form classes: if the class of `Q` is that of `R` plus `m` hyperbolic
planes, `Q` is quasi-split iff `R` is. -/
theorem isQuasiSplitQF_iff_of_formClass_eq {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [FiniteDimensional F V₁] [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
    {Q : QuadraticForm F V₁} {R : QuadraticForm F V₂} (hQ : Q.Nondegenerate) (hR : R.Nondegenerate)
    {m : ℕ} (h : formClass Q hQ = m • hyperbolicClass F + formClass R hR) :
    IsQuasiSplitQF Q ↔ IsQuasiSplitQF R := by
  unfold IsQuasiSplitQF
  rw [wittIndex_eq_regularFormClass_wittIndex _ hQ, wittIndex_eq_regularFormClass_wittIndex _ hR,
    ← rank_formClass _ hQ, ← rank_formClass _ hR, h,
    RegularFormClass.wittIndex_nsmul_hyperbolicClass_add, RegularFormClass.rank_add,
    rank_nsmul_hyperbolicClass]
  omega

end QuasiSplit

end GSpinGGP
