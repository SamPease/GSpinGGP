/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups
import GSpinGGP.GGP.NondegChar
import GSpinGGP.HarmonicAnalysis.HarishChandraXi
import GSpinGGP.HarmonicAnalysis.LogNorm

/-!
# The integral of `Ξ` over a unipotent radical against an additive character (Beuzart-Plessis)

* **axiom** `bp_unipotent_xi_integrable` (*derived*, identification steps only): for a
  non-degenerate additive character `λ` of the unipotent radical of a minimal parabolic subgroup
  `P_min` of `GSpin(V)`, a parabolic subgroup `P = M N ⊇ P_min` and `δ > 0`, there is `ε > 0` with
  `∫_{N(F)} Ξ(n) e^{ε σ(n)} (1 + |λ(n)|)^{-δ} dn < ∞` (Beuzart-Plessis, Astérisque 418,
  Cor. B.3.2, p. 291).

Non-archimedean, with a real counterpart: the source is printed for `F` `p`-adic or `ℝ`, and over
`ℝ` the same statement is the same corollary.  It is not printed for `F = ℂ`.  Checks:
`Sanity/AxiomRedTeam/UnipotentXi.lean`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]
  {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V}

/-- **Convergence of `∫_N Ξ e^{εσ} (1 + |λ|)^{-δ}`**, `F` a `p`-adic field.  A *derived* axiom
(identification steps only): a statement printed for every connected reductive group, applied to
`GSpin(V)`.

**Ingredient (printed).** R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad
conjecture for unitary groups: the Archimedean case*, Astérisque 418 (2020), Corollary B.3.2,
p. 291 (proof pp. 292–293; the proof of Proposition B.3.1, on which it rests, uses the holomorphic
continuation of the Jacquet integral, which is recalled on p. 285 without proof or reference):

"Let `P = MN ⊇ P_min = M_min N_min` be a parabolic subgroup of `G` containing `P_min`.  Then, for
all `δ > 0` there exists `ε > 0` such that the integral
`∫_{N(F)} Ξ^G(n) e^{εσ(n)} (1 + |λ_min(n)|)^{-δ} dn` is absolutely convergent."

Standing hypotheses.
* §1.1, p. 11: `F` "is either `p`-adic (i.e., a finite extension of `ℚ_p`) or `ℝ`"; `|·|` is the
  normalized absolute value.
* §B.3, p. 284: "`G` a connected reductive group over `F`"; "`P_min = M_min N_min` and
  `P̄_min = M_min N̄_min` two opposite minimal parabolic subgroups of `G`";
  "`λ_min : N_min → 𝔾_a` is a non-degenerate additive character"; "`K` is a maximal compact
  subgroup of `G(F)` that is special in the `p`-adic case".
* §1.5, p. 24: `Ξ^G` is defined from a minimal parabolic subgroup and such a `K` by
  `Ξ^G(g) = (i(1, g) e_K, e_K)`, and "different choices would yield equivalent functions".

**Steps (identifications).**
1. *Group.*  A `PAdicField` is a finite extension of some `ℚ_p`, and for a nondegenerate `Q` the
   group `GSpin(V)` is connected reductive (a central extension of `SO(V)` by `𝔾_m`; for `dim V ≤ 2`
   a torus).
2. *Parabolic subgroups.*  The parabolic subgroups of `GSpin(V)` are the stabilizers `flagStab` of
   isotropic flags (for `V` split of even dimension a parabolic subgroup containing `P_min` may be
   the stabilizer of a flag that is not a subflag of `Fl`; `IsNondegAddChar` quantifies over all
   flags), and `flagUnip` is the group of `F`-points of the unipotent radical: it acts
   trivially on the graded pieces, and `n - 1` is nilpotent in `C(V)`, which excludes the central
   scalars.  The stabilizer of a full flag (`IsFull`) is a minimal parabolic subgroup.  So
   `P_min = flagStab Fl`, `N = flagUnip Fl'`, and `P ⊇ P_min` is `hle` (`F`-points are Zariski
   dense).
3. *Character.*  `n ↦ φ(P(n) - 1)`, `φ` a linear form on `End(V)`, is a regular function on `N_min`,
   and is additive on `N_min(F)`, which is Zariski dense in `N_min`; so it is a homomorphism
   `N_min → 𝔾_a` of algebraic groups.
   *Non-degenerate.* The source does not define the word.  It uses it in the usual sense,
   nontrivial on the root space of every simple root of `A_min` in `N_min`: p. 283, for `GL_d`,
   "by the hypothesis that `ξ` is generic we have `dξ(u′_i) ≠ 0` for all `1 ≤ i ≤ d − 1`"; p. 141,
   where the corollary is applied to a unitary group whose minimal Levi subgroup need not be a
   torus, "since in this case `λ` is a generic additive character of `N`".  The same definition
   for a minimal parabolic subgroup of a real reductive group: N. Wallach, *Real Reductive Groups
   II*, §15.2.3, p. 371.  `IsNondegAddChar` is equivalent to it (see its docstring).  For
   `GSpin(V)` such a character also has a Zariski-open orbit under `M_min` (a nonzero vector of
   the anisotropic kernel is anisotropic), so the other meaning in use gives the same condition.
4. *`Ξ`.*  `I.xi` is the integral `∫_K δ(p(k g))^{1/2} dk`, which is the matrix coefficient above,
   for the minimal parabolic subgroup `flagStab Flo` and some compact `K` with `G = P K`.  Minimal
   parabolic subgroups are conjugate, and any compact `K` gives an equivalent function
   (`IwasawaDecomp.exists_xi_equiv`, `IwasawaDecomp.exists_xi_equiv_of_conj`), as on p. 24.
5. *Norms.*  `logNorm` is bounded above by a multiple of the `σ` of the source, which only changes
   `ε`.  The norm of `F` is a fixed positive power of `|·|`, so `(1 + ‖x‖)^{-δ}` is bounded by a
   multiple of `(1 + |x|)^{-δ'}`, and `δ` is arbitrary.
6. *Measure.*  Haar measures on `N(F)` are proportional. -/
axiom bp_unipotent_xi_integrable (hQ : IsNondeg Q) {Fl : IsotropicFlag Q} (hFl : Fl.IsFull)
    (I : IwasawaDecomp (GSpin Q)) {Flo : IsotropicFlag Q} (hFlo : Flo.IsFull)
    (hI : I.P = flagStab Flo)
    {φ : Module.End F V →ₗ[F] F} (hφ : IsNondegAddChar Fl φ)
    {Fl' : IsotropicFlag Q} (hle : flagStab Fl ≤ flagStab Fl')
    [LocallyCompactSpace (GSpin Q)] (μ : Measure ↥(flagUnip Fl')) [μ.IsHaarMeasure]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ Integrable (fun n : ↥(flagUnip Fl') =>
      I.xi (n : GSpin Q) * Real.exp (ε * logNorm F (GSpin Q) n) *
        (1 + ‖φ ((specP Q n : V →ₗ[F] V) - 1)‖) ^ (-δ)) μ

end GSpinGGP
