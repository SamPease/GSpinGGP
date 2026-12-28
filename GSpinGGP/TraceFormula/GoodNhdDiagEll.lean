/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.MGeomLinear

/-!
# Good neighbourhoods at elliptic diagonal points

The geometric expansion near `diag x`, `x ∈ GSpin(W)(F)` semisimple and elliptic with `x̄ ≠ 1`
(Thesis Prop 12.3.1; Beuzart-Plessis, Astérisque 418, Prop. 11.6.1).
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (ψ : NontrivialAddChar F) (d : GGPData F)

variable (χ : CentralCharOn d)

/-- **Thesis Prop 12.3.1, the elliptic diagonal case** (BP Prop 11.6.1).  Assume (HYP).  Let
`x ∈ GSpin(W)(F)` be semisimple with `x̄ = P(x) ≠ 1` and `diag x` in the closure of
`G(F)_{ell,reg}`, with `W`, `V` and the descended spaces `W'_x`, `V'_x` (`restrictFix`) not
hyperbolic planes.  Then `diag x` has an invariant clopen neighbourhood `Ω` on which the geometric
expansion holds.  (The other points away from `A_G(F)` are reduced to this case in
`exists_good_nhd_of_not_nearCentral`, `TraceFormula/GoodNhdAwayH.lean`; the hypotheses on
`W'_x`, `V'_x` follow from the others, `not_isHypPlane_restrictFix_of_mem_closure_ellRegSet`.)

Proof sketch.  Take `Ω = A_G(F) Ω_x^{G(F)}` for a small `G`-good compact open `Ω_x ∋ x` in
`G_x(F)`, so `1 ∉ Ω`.  `G_x = G'_x · G''_x` (`centralizer_diag_eq`) with `(G'_x, H'_x, ξ'_x)` the
GGP triple `restrictFix x` of the fixed space `W'_x`, of smaller dimension
(`dimG_restrictFix_lt`); **(HYP)** gives `J^{G'_x} = m_geom^{G'_x}` there.  On
`G''_x = H''_x × H''_x` (centre compact modulo `A_{G,H}`, as `x` is elliptic) the distribution is
Arthur's `J^{A,H''_x}` (Thesis Thm 4.7.1; Arthur, Publ. IHÉS 73 (1991); Waldspurger 1995),
computed by the elliptic integral.  The identity
`J(f) = J^{G'_x}(f'_x) J^{A,H''_x}((η_{x,G}^H)^{1/2} f''_{x,1}, f''_{x,2})` (Thesis (12.3.3)) uses
BP (3.2.5), (11.1.2), Prop 5.7.1 and Thesis Thm 10.1.1(ii); the density of tensor products uses
BP Cor 5.7.2(i) and Prop 4.4.1(v); the comparison with `m_geom` is Thesis Prop 12.1.1(ii).
Status: SORRY (own work; the analytic heart of Prop 12.3.1). -/
theorem exists_good_nhd_of_diag_ell (h : HYP ψ d) (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {x : ↥(GSpin d.QW)}
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hx1 : specP d.QW x ≠ 1) (hell : d.diag x ∈ closure d.ellRegSet)
    (hW' : ¬ IsHypPlane (d.restrictFix x (isNondeg_fixedSub_of_isSS d.nondeg x hxss)).QW)
    (hV' : ¬ IsHypPlane (d.restrictFix x (isNondeg_fixedSub_of_isSS d.nondeg x hxss)).QV) :
    ∃ Ω, IsInvariantClopen d Ω ∧ d.diag x ∈ Ω ∧ IsGeomGood ψ d χ Ω := by
  sorry

end GSpinGGP
