/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.TxMeasure

/-!
# Elliptic maximal tori of `T_x` and the integrand of the elliptic Weyl formula on `T_x`

Let `x ∈ GSpin(W)(F)` be semisimple and `T_x = torusOf x` (`TraceFormula/TxHarmonic.lean`), a
connected reductive group.  Beuzart-Plessis (Astérisque 418, §1.7, p. 32) writes integrals over
`Γ(G)` as `Σ_{T ∈ 𝒯(G)} |W(G,T)|⁻¹ ∫_{T(F)}`, `𝒯(G)` a set of representatives of the
`G(F)`-conjugacy classes of maximal tori.  For `G = T_x` and strongly cuspidal functions only the
elliptic maximal tori contribute (BP Lemma 5.2.1(iii), p. 109).  This file names them and the
integrand.

* `TxEllTorus x`: the subgroups `T_x(F) ∩ Z(t)`, `t ∈ txEllRegSet x`, i.e. the `F`-points of the
  centralizers in `T_x` of the elliptic regular elements (these centralizers are the elliptic
  maximal tori of `T_x` when `x` is semisimple and `A_{T_x} = G_m`, i.e. `txEllRegSet x` is
  nonempty: the centralizer of a regular semisimple element is a maximal torus, connected because
  the derived group of `T_x` is simply connected).
* `TxEllTorusConj`, `TxEllTorusClass`: `T_x(F)`-conjugacy and its classes.
* `txExt`: extension by zero from `T_x(F)` to `GSpin(W)(F)`.
* `txEllIntegrand f₁ f₂`: `t ↦ D^{T_x}(t) θ_{f₁}(t) θ_{f₂}(t)` (`weylDisc` for `𝔱_x`,
  `txThetaEll`).

No statement about these objects is made here; they are used by the axiom
`bp_thm_5_5_1_iv_tx_ell` (`Literature/TxHarmonic.lean`).
-/

noncomputable section

open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) (x : ↥(GSpin d.QW))

/-- **Elliptic maximal tori of `T_x`**: the subgroups `T_x(F) ∩ Z(t)` of `GSpin(W)(F)` for
`t ∈ txEllRegSet x` (the centralizer in `T_x(F)` of an elliptic regular element). -/
def TxEllTorus : Type :=
  {S : Subgroup ↥(GSpin d.QW) // ∃ t ∈ d.txEllRegSet x,
    S = d.torusOf x ⊓ Subgroup.centralizer {((t : ↥(d.torusOf x)) : ↥(GSpin d.QW))}}

/-- `T_x(F)`-conjugacy of elliptic maximal tori: `S₂ = t S₁ t⁻¹` for some `t ∈ T_x(F)`. -/
def TxEllTorusConj (S₁ S₂ : d.TxEllTorus x) : Prop :=
  ∃ t : ↥(d.torusOf x), S₂.val = S₁.val.map (MulAut.conj (t : ↥(GSpin d.QW))).toMonoidHom

/-- `𝒯_ell(T_x)`: the `T_x(F)`-conjugacy classes of elliptic maximal tori of `T_x`. -/
def TxEllTorusClass : Type := Quot (d.TxEllTorusConj x)

variable {d x} in
theorem le_torusOf_of_txEllTorus (S : d.TxEllTorus x) : S.val ≤ d.torusOf x := by
  obtain ⟨t, -, h⟩ := S.property
  rw [h]
  exact inf_le_left

open Classical in
/-- Extension by zero of a function on `T_x(F)` to `GSpin(W)(F)`. -/
def txExt (φ : ↥(d.torusOf x) → ℂ) (g : ↥(GSpin d.QW)) : ℂ :=
  if h : g ∈ d.torusOf x then φ ⟨g, h⟩ else 0

variable {d x} in
@[simp] theorem txExt_of_mem (φ : ↥(d.torusOf x) → ℂ) (t : ↥(d.torusOf x)) :
    d.txExt x φ t = φ t := by
  classical
  simp [txExt]

section Ultrametric

variable [IsUltrametricDist F]

/-- `t ↦ D^{T_x}(t) θ_{f₁}(t) θ_{f₂}(t)` on `T_x(F)`, with `D^{T_x} = weylDisc` for `𝔱_x` and
`θ_{fᵢ} = txThetaEll` (Beuzart-Plessis' `θ_f` at elliptic regular points). -/
def txEllIntegrand (f₁ f₂ : ↥(d.torusOf x) → ℂ) (t : ↥(d.torusOf x)) : ℂ :=
  (weylDisc (d.lieTx x) ((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) : ℂ) *
    d.txThetaEll x f₁ t * d.txThetaEll x f₂ t

variable {d x} in
theorem txEllIntegrand_zero_left (f₂ : ↥(d.torusOf x) → ℂ) :
    d.txEllIntegrand x 0 f₂ = 0 := by
  funext t
  simp [txEllIntegrand, txThetaEll_zero]

end Ultrametric

end GGPData

end GSpinGGP
