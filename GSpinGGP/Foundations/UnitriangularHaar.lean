/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups

/-!
# Topology of `GL_n(F)` and Haar measure of the upper unitriangular group

* `secondCountableTopology_GL`: `GL_n(F)` is second countable, `F` a local field.
-/

noncomputable section

namespace GSpinGGP

/-- `GL_n(F)` is second countable. -/
theorem secondCountableTopology_GL (F ι : Type*) [NontriviallyNormedField F] [LocalField F]
    [Fintype ι] [DecidableEq ι] : SecondCountableTopology (Matrix.GeneralLinearGroup ι F) := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : SecondCountableTopology (Matrix ι ι F) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → F))
  have : SecondCountableTopology (Matrix ι ι F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

end GSpinGGP
