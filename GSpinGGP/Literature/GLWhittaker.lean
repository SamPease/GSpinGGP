/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups
import GSpinGGP.Foundations.Representations
import GSpinGGP.Foundations.UnitriangularHaar
import GSpinGGP.Foundations.WeilMeasure
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.RegularCharacter

/-!
# Whittaker and Kirillov models of tempered representations of `GL_k` (cited)

Let `F` be `p`-adic, `k ≥ 1`, `U_k ⊂ B_k ⊂ GL_k` the upper unitriangular and upper triangular
subgroups, `A_k` the diagonal torus, and `ξ(u) = ψ(∑ u_{i,i+1})`.  For an irreducible tempered
unitary representation `μ` of `GL_k(F)`, a *Whittaker functional* is a linear form `φ` on the
smooth vectors with `φ(μ(u)e) = ξ(u)φ(e)`.  This file states four results printed in

> J.-L. Waldspurger, *Une formule intégrale reliée à la conjecture locale de Gross–Prasad, 2ème
> partie : extension aux représentations tempérées*, arXiv:0904.0314 (page numbers are those of
> the arXiv version), cited below as [W10]:

* `waldspurger2010_whittaker_line`: the Whittaker functionals form a line (§3.5, p. 26);
* `waldspurger2010_lemme_3_7_i`: the bound for `φ(μ(a)e)` on the diagonal torus (p. 31);
* `waldspurger2010_lemme_3_7_ii_top`: the invariant inner product as an integral over
  `U_{k-1}\GL_{k-1}` (Lemme 3.7(ii), p. 31, for `h = k`, with the convergence of Lemme 3.6, p. 27);
* `waldspurger2010_kirillov`: the Kirillov model contains the functions with compact support modulo
  `U_{k-1}` (p. 73).

They are used for the Whittaker expansion of the inducing data in the proof of Thesis Prop. 9.3.7.

## Conventions

`k = n + 1`, so `GL_k(F) = GL (Fin (n + 1)) F`, and `GL_{k-1}(F) = GL (Fin n) F` is embedded by
`g ↦ leftCornerGL g 0 = diag(g, 1)`, the automorphisms of `⟨v_1, …, v_{k-1}⟩` extended by
`v_k ↦ v_k` ([W10] §3.6, p. 27).

*The representation.*  [W10] §1.1, pp. 5–6: `F` is a non-archimedean local field of characteristic
zero; `Temp(G)` is the set of classes of irreducible tempered representations; a tempered
representation is an admissible one on a complex space `E_μ` with an invariant scalar product, of
finite length, with `|(e', μ(g)e)| ≪ Ξ^G(g) σ(g)^D`.  Here `μ` is an irreducible unitary
representation on a Hilbert space, weakly contained in the regular representation
(`IsTempered μ`), and `E_μ = smoothVectors μ`:
* `E_μ` with the action of `GL_k(F)` is an irreducible admissible representation, by Bernstein's
  theorem (P. Cartier, *Representations of `p`-adic groups: a survey*, PSPUM 33.1 (1979), Cor. 2.3
  and Thm. 2.8), and
  the scalar product of the Hilbert space restricts to an invariant one;
* the bound on coefficients holds, with `D = 0`, by
  `IwasawaDecomp.exists_norm_coeff_le_of_mem_smoothVectors` (M. Cowling, U. Haagerup, R. Howe,
  *Almost `L²` matrix coefficients*, J. reine angew. Math. 387 (1988), Thm. 2).

*The additive character.*  `ψ` is continuous and nontrivial ([W10] §1.1, p. 6), here with values in
the unit circle (automatic: `F` is a union of compact subgroups).

*The three cases.*  `glWhittakerChar`, and `diagModulus` and `diagLogNorm` of
`Foundations/UnitriangularHaar.lean`, make sense over every local field.
`whittakerForms` and `whittakerFn` are non-archimedean, because `smoothVectors` consists of the
vectors with open stabilizer and all linear forms on it are allowed; over `ℝ` and `ℂ` their
counterparts use the continuous linear forms on the smooth vectors of
`Foundations/LieRepresentations.lean`.  The real counterpart of each axiom is named in its
docstring.
-/

noncomputable section

open MeasureTheory TauCeti Matrix
open scoped ComplexConjugate InnerProductSpace

namespace GSpinGGP

/-! ## Definitions -/

section Definitions

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-- The generic character `ξ(u) = ψ(∑ u_{i,i+1})` of the upper unitriangular subgroup of
`GL_{n+1}(F)` ([W10] §3.5, p. 26).  The other characters `ψ(c ∑ u_{i,i+1})` are obtained from
`ψ.scale c`. -/
def glWhittakerChar (ψ : NontrivialAddChar F) (n : ℕ) :
    ↥(upperUnitriangularGroup (Fin (n + 1)) F) →* Circle :=
  UpperUnitriangularGroup.adjacentChar ψ.toAddChar fun _ => 1

omit [LocalField F] in
/-- `ξ(u) = ψ(∑ u_{i,i+1})`. -/
theorem glWhittakerChar_apply (ψ : NontrivialAddChar F) (n : ℕ)
    (u : ↥(upperUnitriangularGroup (Fin (n + 1)) F)) :
    (glWhittakerChar ψ n u : ℂ) = ψ (∑ i : Fin n,
      ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i.castSucc i.succ) := by
  simp [glWhittakerChar, NontrivialAddChar.toFun]

/-- The space of Whittaker functionals `{φ | φ(μ(u)e) = ξ(u)φ(e)}` on the smooth vectors of a
unitary representation `μ` of `GL_{n+1}(F)`, `F` non-archimedean ([W10] §3.5, p. 26). -/
abbrev whittakerForms [IsUltrametricDist F] (ψ : NontrivialAddChar F) {n : ℕ}
    (μ : UnitaryRep (GL (Fin (n + 1)) F)) : Submodule ℂ (Module.Dual ℂ ↥(smoothVectors μ)) :=
  equivariantForms μ (upperUnitriangularGroup (Fin (n + 1)) F) fun u => (glWhittakerChar ψ n u : ℂ)

/-- The function `g ↦ φ(μ(g)e)` attached to a linear form `φ` and a smooth vector `e`; the
Whittaker function of `e` when `φ ∈ whittakerForms ψ μ`. -/
def whittakerFn [IsUltrametricDist F] {n : ℕ} {μ : UnitaryRep (GL (Fin (n + 1)) F)}
    (φ : Module.Dual ℂ ↥(smoothVectors μ)) (e : ↥(smoothVectors μ)) (g : GL (Fin (n + 1)) F) : ℂ :=
  φ (smoothAction μ g e)

end Definitions

/-! ## The cited results -/

section Axioms

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (ψ : NontrivialAddChar F) {n : ℕ}
  [MeasurableSpace (GL (Fin (n + 1)) F)] [BorelSpace (GL (Fin (n + 1)) F)]
  {μ : UnitaryRep (GL (Fin (n + 1)) F)}

/-- **The Whittaker functionals of a tempered representation of `GL_k` form a line** ([W10] §3.5,
p. 26): "Soit `µ ∈ Temp(G)`. On appelle fonctionnelle de Whittaker sur `E_µ` une application
linéaire `φ : E_µ → C` telle que `φ(µ(u)e) = ξ(u)φ(e)` pour tous `u ∈ U(F)` et `e ∈ E_µ`. Comme on
le sait, l'espace des fonctionnelles de Whittaker sur `E_µ` est une droite."

The source gives neither proof nor reference.  Existence is also in A. V. Zelevinsky, *Induced
representations of reductive `p`-adic groups II*, Ann. Sci. ÉNS (4) 13 (1980), Thm. 9.7(a), p. 199,
which applies to `μ` by his Thm. 9.3, p. 198, and J.-L. Waldspurger, *La formule de Plancherel pour
les groupes `p`-adiques*, J. Inst. Math. Jussieu 2 (2003), Prop. III.4.1(i), p. 269; the steps are
written in `Literature/RodierGLPart.lean`.

See also, for uniqueness (not consulted here): J. A. Shalika, *The multiplicity one theorem for
`GL_n`*, Ann. of Math. (2) 100 (1974), Thm. 5.9; I. M. Gelfand and D. A. Kazhdan, *Representations
of the group `GL(n, K)` where `K` is a local field*, in *Lie Groups and Their Representations*
(Budapest, 1971), 1975, Thm. 2.

Hypothesis and conclusion map: `hμ` is "`µ ∈ Temp(G)`" (see the module docstring); the space is
`whittakerForms ψ μ`, and "est une droite" is `multiplicity … = 1`, its dimension in `ℕ∞`.  For
`k = 1`, `U` is trivial and `μ` is a character.  The hypothesis `hμ` cannot be weakened to
irreducibility: the trivial representation of `GL_2(F)` has no nonzero Whittaker functional.

Real counterpart: existence for `GL_n` is remarked, without reference, in R. Beuzart-Plessis,
Astérisque 418 (2020), p. 175. -/
axiom waldspurger2010_whittaker_line (hμ : IsTempered μ) :
    multiplicity μ (upperUnitriangularGroup (Fin (n + 1)) F)
      (fun u => (glWhittakerChar ψ n u : ℂ)) = 1

/-- **The bound for Whittaker functions on the diagonal torus** ([W10] Lemme 3.7(i), p. 31):
"Soient `µ ∈ Temp(G)` et `φ` une fonctionnelle de Whittaker non nulle sur `E_µ`. (i) Il existe un
réel `R` et, pour tout `e ∈ E_µ`, il existe `c' ∈ N` tel que
`|φ(µ(a)e)| << ι_{c'}(a) δ_B(a)^{1/2} σ(a)^R` pour tout `a ∈ A(F)`."

Here (p. 27) "pour un entier `c' ∈ N`, notons `ι_{c'}` la fonction caractéristique du sous-ensemble
des `a ∈ A(F)` tels que `val_F(a_i) ≥ val_F(a_{i+1}) − c'` pour tout `i = 1, ..., k − 1`", and `<<`
(p. 5) means `≤ C · …` with `C > 0` independent of the variables, here of `a`.

Hypothesis and conclusion map:
* `hφ`, `hφ0`: `φ` is a nonzero Whittaker functional.
* `R` is chosen before `e`, and `c`, `C` after it.  Raising the real number `R` to a natural number
  weakens the bound, since `σ ≥ 1`.
* `c = q^{c'}`, `q` the residue cardinality: `val_F(a_i) ≥ val_F(a_{i+1}) − c'` is
  `|a_i| ≤ q^{c'} |a_{i+1}|`.
* `δ_B(a) = diagModulus a`; `σ(a) ≤ const · diagLogNorm a`, the constant being absorbed in `C`.

Real counterpart: Beuzart-Plessis, Astérisque 418, Lemma B.2.1, p. 282, of a different shape: for
`a_k = 1` and every `R > 0`, `|φ(μ(a)e)| ≤ ν_R(e) Ξ^G(a) ∏_{i<k} max(1, |a_i|)^{-R}` for a
continuous semi-norm `ν_R`. -/
axiom waldspurger2010_lemme_3_7_i (hμ : IsTempered μ) {φ : Module.Dual ℂ ↥(smoothVectors μ)}
    (hφ : φ ∈ whittakerForms ψ μ) (hφ0 : φ ≠ 0) :
    ∃ R : ℕ, ∀ e : ↥(smoothVectors μ), ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ a : Fin (n + 1) → Fˣ,
      ‖whittakerFn φ e (GeneralLinearGroup.diagonal a)‖ ≤
        (if ∀ i : Fin n, absF (a i.castSucc : F) ≤ c * absF (a i.succ : F) then 1 else 0) * C *
          √(diagModulus a) * diagLogNorm a ^ R

/-- **The inner product of a tempered representation of `GL_k` in its Whittaker model** ([W10]
Lemme 3.7(ii), p. 31, for `h = k`): "Soient `µ ∈ Temp(G)` et `φ` une fonctionnelle de Whittaker non
nulle sur `E_µ`. … (ii) Pour tout `h = 1, ..., k` et tout entier `c` tel que `c ≥ 1` et
`c + c_ψ ≥ 1`, il existe `C > 0` tel que l'on ait l'égalité
`∫_{ω_{[h,k−1]}(c+c_ψ)} ∫_{U_{h−1}(F)\GL_{h−1}(F)} conj(φ(µ(ag)e')) φ(µ(ag)e) |det(g)|_F^{h−k}`
`dg da = C ∫_{U^h(F)_c} (e', µ(u)e) conj(ξ(u)) du` pour tous `e, e' ∈ E_µ`."

Steps:
1. *`h = k`.*  By the definitions on p. 27, `ω_{[k,k−1]}(c)` is the group of the diagonal `γ` with
   `γ_1 = … = γ_{k−1} = 1` and `γ_k = 1`, which is trivial; `P^k` is the stabilizer of the flag
   `{V}`, so `U^k` is trivial; and `|det g|^{h−k} = 1`.  Taking any `c` large enough, the equality
   is `∫_{U_{k−1}(F)\GL_{k−1}(F)} conj(φ(µ(g)e')) φ(µ(g)e) dg = C (e', e)`.  The source makes the
   same specialization at the beginning of §3.7 (p. 31), for the form `L_µ` of step 2.
2. *Convergence.*  Lemme 3.6, p. 27: "Les intégrales ci-dessus sont absolument convergentes", for
   the integrals of `L_µ(µ(γg)e', µ(γg)e)`.  Since `L_µ(e', e) = C_µ conj(φ(e')) φ(e)` (p. 27) with
   `C_µ ≠ 0` (p. 31), this is the absolute convergence of the integral of step 1.

Hypothesis and conclusion map:
* `μU` is a Haar measure of `U_{k−1}(F)` and `m` the quotient measure on `U_{k−1}(F)\GL_{k−1}(F)`
  (`IsWeilMeasure`), unique up to a positive scalar, which changes `C` only.  `φ(μ(ug)e)` is
  `ξ(u) φ(μ(g)e)`, so the integrand does not depend on the representative `CosetSpace.out _ q`.
* `C` depends on `φ` and the measures, not on `e`, `e'`.
* `(e', e)` is linear in `e` and conjugate-linear in `e'` (p. 5), like Mathlib's `⟪e', e⟫`.
* `hφ0` is needed: for `φ = 0` the left side vanishes and the right side does not.

Real counterpart: E. M. Baruch, *A proof of Kirillov's conjecture*, Ann. of Math. 158 (2003),
Cor. 10.4, p. 251 (with a regularized integral); stated with a convergent integral over `ℝ` and `ℂ`
in A. Kemarsky, *A note on the Kirillov model for representations of `GL_n(ℂ)`*, C. R. Math. Acad.
Sci. Paris 353 (2015), p. 1 of arXiv:1412.0406. -/
axiom waldspurger2010_lemme_3_7_ii_top [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
    (hμ : IsTempered μ) {φ : Module.Dual ℂ ↥(smoothVectors μ)}
    (hφ : φ ∈ whittakerForms ψ μ) (hφ0 : φ ≠ 0)
    (μU : Measure ↥(upperUnitriangularGroup (Fin n) F)) [μU.IsHaarMeasure] [μU.IsMulRightInvariant]
    {m : Measure (CosetSpace (upperUnitriangularGroup (Fin n) F).subtype)}
    (hm : IsWeilMeasure (upperUnitriangularGroup (Fin n) F).subtype Measure.haar μU m) :
    ∃ C : ℝ, 0 < C ∧ ∀ e e' : ↥(smoothVectors μ),
      Integrable (fun q => whittakerFn φ e (leftCornerGL (CosetSpace.out _ q) 0) *
        conj (whittakerFn φ e' (leftCornerGL (CosetSpace.out _ q) 0))) m ∧
      ∫ q, whittakerFn φ e (leftCornerGL (CosetSpace.out _ q) 0) *
        conj (whittakerFn φ e' (leftCornerGL (CosetSpace.out _ q) 0)) ∂m =
          C * ⟪(e' : μ.H), (e : μ.H)⟫_ℂ

/-- **The Kirillov model contains the functions with compact support modulo `U_{k−1}`** ([W10],
p. 73, in the proof that `L_{π,ρ} ≠ 0` if and only if `L_{π̃,ρ} ≠ 0`, where `φ` is a nonzero
Whittaker functional on `E_µ`, fixed on p. 66):
"L'espace des fonctions `γ ↦ φµ(γ)η` sur `GL_{k−1}(F)`, quand `η` parcourt `E_µ`, est le modèle de
Kirillov de `µ`. Ce modèle contient toutes les fonctions localement constantes, se transformant à
gauche par `U_{k−1}(F)` selon le caractère `ξ` et de support d'image compacte dans
`U_{k−1}(F)\GL_{k−1}(F)`."

The source gives neither proof nor reference; A. Kemarsky, *A note on the Kirillov model for
representations of `GL_n(ℂ)`*, arXiv:1412.0406, p. 2, and others attribute the result to
I. M. Gelfand and D. A. Kazhdan.

See also (not consulted here): I. M. Gelfand and D. A. Kazhdan, *Representations of the group
`GL(n, K)` where `K` is a local field*, in *Lie Groups and Their Representations* (Budapest, 1971),
1975, Thm. 6; I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n, F)`, where
`F` is a non-archimedean local field*, Russian Math. Surveys 31:3 (1976), §5.21.

Hypothesis and conclusion map:
* `hf`: `f` is locally constant.
* `hfU`: `f(ug) = ξ(u) f(g)` for `u ∈ U_{k−1}(F)`; the condition `leftCornerGL u 0 ∈ U_k` is
  `u ∈ U_{k−1}`, and `ξ` is evaluated on `U_{k−1} ⊂ U_k`.
* `hfc`: the support of `f` is contained in `U_{k−1}(F) Ω` with `Ω` compact.
* conclusion: `f(γ) = φ(µ(γ)η)` on `GL_{k−1}(F)` for some `η ∈ E_µ`.
* `hφ0` is needed: for `φ = 0` only `f = 0` is obtained.

Real counterpart, with "smooth" for "locally constant": H. Jacquet, *Distinction by the quasi-split
unitary group*, Israel J. Math. 178 (2010), Prop. 5, p. 290, for `ℝ`; Kemarsky, op. cit., Thm. 1,
for `ℂ`. -/
axiom waldspurger2010_kirillov (hμ : IsTempered μ) {φ : Module.Dual ℂ ↥(smoothVectors μ)}
    (hφ : φ ∈ whittakerForms ψ μ) (hφ0 : φ ≠ 0) {f : GL (Fin n) F → ℂ}
    (hf : IsLocallyConstant f)
    (hfU : ∀ (u : GL (Fin n) F) (hu : leftCornerGL u 0 ∈ upperUnitriangularGroup (Fin (n + 1)) F)
      (g : GL (Fin n) F), f (u * g) = (glWhittakerChar ψ n ⟨_, hu⟩ : ℂ) * f g)
    (hfc : ∃ Ω : Set (GL (Fin n) F), IsCompact Ω ∧ ∀ g, f g ≠ 0 →
      ∃ u ∈ upperUnitriangularGroup (Fin n) F, ∃ k ∈ Ω, g = u * k) :
    ∃ e : ↥(smoothVectors μ), ∀ g, whittakerFn φ e (leftCornerGL g 0) = f g

end Axioms

end GSpinGGP
