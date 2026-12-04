/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.MGeomInduction
import GSpinGGP.GGP.FixDescent

/-!
# Descent of `m_{geom,s}` to the centralizer of a non-central semisimple element

Towards step (S1) of `tendsto_mGeomS_of_mem_QC_of_steps` (Thesis Prop 12.1.1(i), proof of
(12.1.6)–(12.1.7) = BP Astérisque 418, Prop 11.2.1, (11.2.10)–(11.2.11), pp. 242–243), on top of
the group-theoretic input of `GGP/FixDescent.lean`:

* `mul_fixEmbed_of_mem_QC`: functions `g' ↦ θ(fixEmbed g' · v)` on the descended datum
  `d' = restrictFix x` transform under the central character `CentralCharOn.restrictFix χ`.
* `tendsto_mGeomS_restrictFix`: the induction hypothesis for `d'` gives the limit for every
  quasi-character of `d'` with central character `χ'`, and for every function on `d'` when
  `(W'_x, V'_x)` has a hyperbolic plane (`tendsto_mGeomS_of_isHypPlane_W`, `_V`).
-/

noncomputable section

open MeasureTheory Topology Filter

namespace GSpinGGP


variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **Descended functions transform by `χ'`**: if `θ ∈ QC d χ`, `v ∈ G(F)` and
`θ' (g') = θ (fixEmbed g' · v)`, then `θ'(a g') = χ'(a)⁻¹ θ'(g')` for `a ∈ A_{G'_x}(F)` whenever
`fixEmbed g' · v` is regular. -/
theorem mul_fixEmbed_of_mem_QC (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) (v : ↥d.G)
    (a : ↥(d.restrictFix x hx).AG) (g' : ↥(d.restrictFix x hx).G)
    (hreg : d.fixEmbed hx g' * v ∈ regularSet d.G d.lie) :
    θ (d.fixEmbed hx ((a : ↥(d.restrictFix x hx).G) * g') * v) =
      ((((χ.restrictFix hx hW' hV').toHom a)⁻¹ : Circle) : ℂ) * θ (d.fixEmbed hx g' * v) := by
  rw [map_mul, mul_assoc, CentralCharOn.restrictFix_apply]
  exact hθ.2 (d.fixEmbedAG hx hW' hV' a) _ hreg

/-! ## 3. The limit for functions on the descended datum -/

variable (ψ : NontrivialAddChar F)

/-- **The induction hypothesis applied to the descended datum** (the factor `G'_x` of Thesis
(12.1.6) only; the factor built from `T_x` is not treated here): given the limit
for every quasi-character of `d' = restrictFix x` (for all of its central characters), the limit
exists for every function `θ'` on `d'` that lies in `QC(G'_x(F), χ')` whenever `(W'_x, V'_x)` has
no hyperbolic plane; if `W'_x` or `V'_x` is a hyperbolic plane it exists for every function
(`tendsto_mGeomS_of_isHypPlane_W`, `_V`). -/
theorem tendsto_mGeomS_restrictFix (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hIH : ∀ (χ' : CentralCharOn (d.restrictFix x hx)) (θ' : ↥(d.restrictFix x hx).G → ℂ),
      θ' ∈ QC (d.restrictFix x hx) χ' →
      ∃ L : ℂ, Tendsto (mGeomS ψ (d.restrictFix x hx) θ') (𝓝[>] (0 : ℝ)) (𝓝 L))
    (χ : CentralCharOn d) {θ' : ↥(d.restrictFix x hx).G → ℂ}
    (hθ' : ∀ (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
      (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV),
      θ' ∈ QC (d.restrictFix x hx) (χ.restrictFix hx hW' hV')) :
    ∃ L : ℂ, Tendsto (mGeomS ψ (d.restrictFix x hx) θ') (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  by_cases hW' : IsHypPlane (d.restrictFix x hx).QW
  · exact tendsto_mGeomS_of_isHypPlane_W ψ _ hW' _
  by_cases hV' : IsHypPlane (d.restrictFix x hx).QV
  · exact tendsto_mGeomS_of_isHypPlane_V ψ _ hV' _
  exact hIH _ _ (hθ' hW' hV')

end GSpinGGP
