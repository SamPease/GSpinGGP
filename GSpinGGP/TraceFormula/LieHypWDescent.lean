/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieHypW
import GSpinGGP.TraceFormula.HypPlaneQuot
import GSpinGGP.TraceFormula.HypPlaneSoW

/-!
# The descent near `1` when `W` is a hyperbolic plane

`geomAt_near_hypW`: for `W` a hyperbolic plane, `J(f) = m_geom(θ_f)` for `f ∈ ScuspTestFn d χ`
supported near `A_G(F)`, from the descent to `(SO(V), SO(W))` on the Lie algebra
(`exists_hypW_descent`, SORRY, own work), Waldspurger 2010 Thm 7.9 untruncated
(`LuoDatum.integral_Ig_eq_Igeom`) and the geometric side for `W` a plane (`Igeom_of_isHypPlane`).
The route is described in `TraceFormula/LieHypW.lean`; the function `θ_φ` that the descent asks
for exists by the axiom `waldspurger2010_lemme_6_1_exists_thetaF` (`exists_isThetaFW1_of_hypW`).
This file sits below `TraceFormula/Lie.lean` and above the facts on `so(W)` for a hyperbolic plane
(`TraceFormula/HypPlaneSoW.lean`) and on `G(F)/A_G(F) ≅ SO(V)(F)`
(`TraceFormula/HypPlaneQuot.lean`) that the descent uses.
-/

open MeasureTheory Topology Filter

noncomputable section

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (ψ : NontrivialAddChar F)
  (d : GGPData F)

open LuoDatum

/-- **Descent near `1` to `(SO(V), SO(W))` when `W` is a hyperbolic plane** (Thesis
Prop 12.4.1(i) and Prop 12.1.1(iv), for this case; own work).  There is an invariant clopen
`Ω ∋ 1` such that for every `f ∈ ScuspTestFn d χ` supported in `Ω` there are data of
Waldspurger 2010 §7.2 for `d.luoOf` (`W1Input`), a quasi-character `θ` on `so(W)(F)` (the
indicator of a small lattice), a very cuspidal `φ` on `so(V)(F)` and its `θ_φ` (`τ`), with
* (i) `J(f) = ∫_{U(F)H(F)\SO(V)(F)} I(θ, φ, g) dg`;
* (ii) if `x ↦ K(f, x)` is integrable on `H(F)\G(F)/A_G(F)`, then `g ↦ I(θ, φ, g)` is
  integrable on `U(F)H(F)\SO(V)(F)`;
* (iii) `m_geom(θ_f) = c_θ(0) c_{θ_φ}(0)`.
Proof plan: `Φ(t, g) = t⁻¹ g` and Hilbert 90 (`quotHG_equiv`); shrink `ω` so that the Jacobians
of `exp` are `1` and `χ ∘ exp = 1` on `ω_W` (`F` is `p`-adic); then choose `ω_V` after `ω_W`, so
small that every `Y ∈ so(W)` with `Y + N ∈ Ad(g) ω_V` for some `N ∈ 𝔲`, `g ∈ SO(V)` lies in `ω_W`
(then `θ = 1_{ω_W}` acts as `1` in the kernel, which is needed to identify `K(f, ·)` with
`I(θ, φ_ω, ·)`); `H ∩ A_G exp(ω) = A_{G,H} exp(ω ∩ 𝔥⁰)` and `χ` is trivial on `A_{G,H}`; the kernel identity `K(f, x) = I(θ, φ_ω, Φ(x))` pointwise for
measures matched through `exp` and the Weil formula (no free constant); strong cuspidality of `f`
gives very cuspidality of `φ_ω`; the descent `(θ_f)_ω = θ_{φ_ω}` near `0` and the collapse of
`Γ(G, H)` to the class of `1` give (iii).  Obligations beyond the descent itself: a `W1Input` for
`d.luoOf` exists (W1 §7.2: a special lattice `R₀` of `V₀` and a lattice `R_Z` with `R₀ ⊕ R_Z`
special can be chosen; the measures exist), unproved here; and the regular germs of quasi-characters
on `so(V)` and `so(W)` are unique (Harish-Chandra 1999 Cor 5.10, as `germLie_unique_SO` for the
product), needed to match `c_θ(0) c_{θ_φ}(0)` with the germ of `θ_f` at `1`.  For `W` a plane,
`Γ(G, H)` is the class of `1`, so `m_geom(θ_f)` is the single regular germ of `θ_f` at `1`;
only its comparison with `c_θ(0) c_{θ_φ}(0)` uses Waldspurger's data.
Status: SORRY. -/
theorem exists_hypW_descent (hW : IsHypPlane d.QW) (χ : CentralCharOn d) :
    ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ Ω →
        ∃ (I : d.luoOf.W1Input ψ) (θ : ↥d.luoOf.soW → ℂ) (φ τ : ↥d.luoOf.soV → ℂ),
          IsLieQuasiCharacter d.luoOf.SOW d.luoOf.soW d.luoOf.bW ψ θ ∧
          d.luoOf.IsVeryCuspidal φ ∧ d.luoOf.IsThetaFW1 ψ I.μG φ τ ∧
          distribJ d ψ f = ∫ q, I.Ig θ φ (CosetSpace.out d.luoOf.UHbar.subtype q) ∂I.m ∧
          (Integrable (fun q : d.HGQuot => kernelK d ψ f (d.repHG q)) d.weilMeasureHG →
            Integrable (fun q => I.Ig θ φ (CosetSpace.out d.luoOf.UHbar.subtype q)) I.m) ∧
          mGeom ψ d (thetaF d f) = d.luoOf.cThetaW ψ θ 0 * d.luoOf.cFW ψ τ 0 := by
  sorry

/-- **The `θ_φ` that `exists_hypW_descent` asks for exists**: for `W` a hyperbolic plane, data `I`
of Waldspurger 2010 §7.2 for `d.luoOf` and a very cuspidal `φ` on `so(V)(F)`, there is `τ` with
`IsThetaFW1 ψ I.μG φ τ` (Waldspurger 2010 §6.1, `waldspurger2010_lemme_6_1_exists_thetaF`). -/
theorem exists_isThetaFW1_of_hypW (hW : IsHypPlane d.QW) (I : d.luoOf.W1Input ψ)
    {φ : ↥d.luoOf.soV → ℂ} (hφ : d.luoOf.IsVeryCuspidal φ) :
    ∃ τ : ↥d.luoOf.soV → ℂ, d.luoOf.IsThetaFW1 ψ I.μG φ τ :=
  waldspurger2010_lemme_6_1_exists_thetaF d.luoOf d.nondeg_QV (d.not_isHypPlane_luoOf_QV hW) ψ
    I.μG I.μG_haar φ hφ

/-- **`geomAt_near` when `W` is a hyperbolic plane**, from the descent (`exists_hypW_descent`),
Waldspurger 2010 Thm 7.9 untruncated (`integral_Ig_eq_Igeom`, with the convergence of `J`,
`distribJ_convergent`), and the geometric side for `W` a plane (`Igeom_of_isHypPlane`). -/
theorem geomAt_near_hypW (hW : IsHypPlane d.QW) (χ : CentralCharOn d) :
    ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ Ω →
        distribJ d ψ f = mGeom ψ d (thetaF d f) := by
  obtain ⟨Ω, hΩ, h1, hdesc⟩ := d.exists_hypW_descent ψ hW χ
  refine ⟨Ω, hΩ, h1, fun f hf hs => ?_⟩
  obtain ⟨I, θ, φ, τ, hθ, hφ, hτ, hJ, hint, hm⟩ := hdesc f hf hs
  have hW' : IsHypPlane d.luoOf.QW := hW
  have hV2 : ¬ IsHypPlane d.luoOf.QV := d.not_isHypPlane_luoOf_QV hW
  rw [hJ, hm,
    integral_Ig_eq_Igeom d.nondeg_QV hV2 I hθ hφ hτ (hint (d.distribJ_convergent χ ψ f hf)),
    Igeom_of_isHypPlane hW' I θ τ]

end GGPData

end GSpinGGP
