/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalFieldBridge
import TauCeti.NumberTheory.LocalField.SquareClass

/-!
# Square classes of a `p`-adic field

A `p`-adic field has finitely many square classes (`TauCeti.finite_squareClassGroup`, through the
valuative relation of the norm, `NormValuativeRel.isNonarchimedeanLocalField`).
-/

namespace GSpinGGP

/-- `F^×/F^{×2}` is finite for a `p`-adic field `F`. -/
instance finite_squareClassGroup_of_pAdicField (F : Type*) [NontriviallyNormedField F]
    [PAdicField F] : Finite (TauCeti.SquareClassGroup F) := by
  let := normValuativeRel F
  have := NormValuativeRel.isNonarchimedeanLocalField F
  exact TauCeti.finite_squareClassGroup two_ne_zero

end GSpinGGP
