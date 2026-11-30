/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.SOVGermUnique

/-!
# Functions representing a distribution on `so(V)` agree on `so(V)_reg`

When `W` is a hyperbolic plane, two locally integrable functions on `so(V)(F)`, continuous on the
regular semisimple set and with the same integrals against test functions (for the self-dual
measure of `b_V`), agree on `so(V)_reg(F)` (`LuoDatum.eqOn_regular_soV_of_integral_eq`): they agree
almost everywhere (`ae_eq_zero_of_integral_isLocallyConstant`), `so(V)_reg` is open
(`isOpen_setOf_isRegularSS_soV`) and the self-dual measure charges nonempty open sets
(`b_V` is nondegenerate on `so(V)`, `restrictForm_soV_nondegenerate`).  This pins down
Waldspurger's `θ_φ` (`IsThetaFW1`) on `so(V)_reg(F)`.
-/

noncomputable section

open MeasureTheory Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {L : LuoDatum F}

/-- **Uniqueness on `so(V)_reg`** of a function representing a distribution on `so(V)(F)`, `W` a
hyperbolic plane (as `GGPData.isThetaFLie_eqOn_regular` on `𝔤⁰`). -/
theorem eqOn_regular_soV_of_integral_eq (hW : IsHypPlane L.QW) (ψ : NontrivialAddChar F)
    {τ τ' : ↥L.soV → ℂ}
    (hτ : LocallyIntegrable τ (selfDualHaar L.soV L.bV ψ))
    (hτc : ContinuousOn τ {X : ↥L.soV | IsRegularSS L.soV (X : L.EndV)})
    (hτ' : LocallyIntegrable τ' (selfDualHaar L.soV L.bV ψ))
    (hτ'c : ContinuousOn τ' {X : ↥L.soV | IsRegularSS L.soV (X : L.EndV)})
    (h : ∀ f' : ↥L.soV → ℂ, IsTestFn f' →
      ∫ X, τ X * f' X ∂selfDualHaar L.soV L.bV ψ = ∫ X, τ' X * f' X ∂selfDualHaar L.soV L.bV ψ) :
    Set.EqOn τ τ' {X : ↥L.soV | IsRegularSS L.soV (X : L.EndV)} := by
  have := t2Space_of_moduleTopology F L.EndV
  have := isModuleTopology_lieSubalgebra (F := F) L.soV
  have := isTopologicalAddGroup_lieSubalgebra L.soV
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology L.soV
  have hsd := isSelfDual_selfDualHaar_of_nondegenerate L.soV (L.restrictForm_soV_nondegenerate hW) ψ
  have := hsd.1
  set μ := selfDualHaar L.soV L.bV ψ
  have hint : ∀ {φ : ↥L.soV → ℂ}, LocallyIntegrable φ μ → ∀ f' : ↥L.soV → ℂ, IsTestFn f' →
      Integrable (fun X => φ X * f' X) μ := by
    intro φ hφ f' hf'
    simpa [mul_comm] using hφ.integrable_smul_left_of_hasCompactSupport hf'.1.continuous hf'.2
  have hae : (τ - τ') =ᵐ[μ] 0 :=
    ae_eq_zero_of_integral_isLocallyConstant (hτ.sub hτ') fun f' hf hcs => by
      simp only [Pi.sub_apply, sub_mul]
      rw [integral_sub (hint hτ f' ⟨hf, hcs⟩) (hint hτ' f' ⟨hf, hcs⟩), h f' ⟨hf, hcs⟩, sub_self]
  have hae' : τ =ᵐ[μ] τ' := by
    filter_upwards [hae] with X hX
    exact sub_eq_zero.mp hX
  have h0 : lieCentralizer L.soV (0 : L.EndV) = L.soV := by
    ext X
    rw [mem_lieCentralizer, zero_mul, mul_zero]; exact and_iff_left rfl
  have hopen : IsOpen {X : ↥L.soV | IsRegularSS L.soV (X : L.EndV)} :=
    h0 ▸ L.isOpen_setOf_isRegularSS_soV (X := (0 : L.EndV)) rfl
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae') hopen hτc hτ'c

end LuoDatum

end GSpinGGP
