/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.FrameFlag

/-!
# The Cartan decomposition (Bruhat–Tits, as recalled by Waldspurger)

* **axiom** `waldspurger2003_cartan` (*derived*, identification steps only): for a hyperbolic frame
  `(e, f)` of `(V, Q)` with anisotropic orthogonal complement `W`, there is a compact set
  `Γ ⊆ GSpin(V)(F)` such that every `g ∈ GSpin(V)(F)` is `γ₁ a γ₂` with `γ₁, γ₂ ∈ Γ` and `a` in the
  negative chamber of the split torus of the frame (Waldspurger 2003, §I.1 (4), p. 241, and
  p. 255).

Non-archimedean, with a real counterpart: for `F = ℝ, ℂ` the same statement is the decomposition
`G = K A K`, with `Γ` a maximal compact subgroup times a compact part of the centralizer of `A`; it
is not assumed here.  Checks: `Sanity/AxiomRedTeam/Cartan.lean`.
-/

noncomputable section

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **The Cartan decomposition of `GSpin(V)(F)`**, `F` a `p`-adic field.  A *derived* axiom
(identification steps only): a statement printed for every connected reductive group over a
non-archimedean local field, applied to `GSpin(V)`.

**Ingredients (printed).** J.-L. Waldspurger, *La formule de Plancherel pour les groupes
`p`-adiques, d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333.
* Setting, §I.1, pp. 238–240: `F` is a non-archimedean local field, `G` a connected reductive group
  over `F`, `A₀` a maximal split torus, `M₀` its centralizer, `P₀` a minimal parabolic subgroup with
  Levi factor `M₀`, `Δ₀` the simple roots;
  `ā₀⁺ = {H ; ∀ α ∈ Δ₀, ⟨α, H⟩ ≥ 0}` (p. 239), `q^{-⟨χ, H_G(g)⟩} = |χ|_F(g)` for a rational
  character `χ`, `M̄₀⁺ = H_{M₀}⁻¹(ā₀⁺)` and `Ā₀⁺ = M̄₀⁺ ∩ A₀` (p. 240); `K` (p. 240): "On fixe
  un sous-groupe compact maximal `K` de `G`, dont on suppose qu'il est le fixateur d'un point
  spécial de l'appartement associé à `A₀` dans l'immeuble de `G`."
* §I.1 (4), p. 241 (**recalled there without proof**): "Rappelons que le groupe `M₀¹` est compact et
  que l'on a la décomposition en union disjointe `G = ⋃_{m ∈ M̄₀⁺/M₀¹} K m K`."
* Proof of Lemme II.3.2, p. 255 (**the existence is asserted there without proof**): "Soit `Γ` un
  sous-ensemble compact de `M₀` tel que `M̄₀⁺ ⊂ Γ Ā₀⁺`."  The reason: `A₀ M₀¹` has finite index in
  `M₀`, with representatives `m_i`, and if `a₀ ∈ A₀` has `|α(a₀)|_F` small enough for all `α ∈ Δ₀`,
  then `Γ = ⋃ m_i M₀¹ a₀⁻¹` is such a set.

The existence of `K` and the decomposition (4) are also printed in J. Tits, *Reductive groups over
local fields*, Proc. Sympos. Pure Math. 33 (1979), Part 1, 29–69: §1.9, p. 35, "special points
always exist", and §3.3.3, p. 51, the Cartan decomposition (for the proofs Tits refers to
Bruhat–Tits); and in F. Bruhat and J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math.
IHÉS 41 (1972), Prop. (4.4.3)(2), p. 80.

**Steps (identifications).**
1. *Group.*  A `PAdicField` is a non-archimedean local field of characteristic `0`, and for a
   nondegenerate `Q` the group `GSpin(V)` is connected reductive (a central extension of `SO(V)` by
   `G_m`; for `dim V ≤ 2` a torus), so the setting covers it.
2. *Torus.*  Since `W` is anisotropic, the elements of `SO(V)` with `e_i ↦ t_i e_i`,
   `f_i ↦ t_i⁻¹ f_i`, trivial on `W`, form a maximal split torus of `SO(V)`.  Its preimage in
   `GSpin(V)` is an extension of `G_m^n` by `G_m`, hence a split torus, and is a maximal split torus
   `A₀` of `GSpin(V)`.  So `A₀(F)` is the set of all `a` satisfying `IsDiag Q W e f a t` for some
   `t`; every `t` occurs, by Hilbert's Theorem 90.
3. *Chamber.*  Take for `P₀` the stabilizer of the flag `⟨e_{n-1}⟩ ⊂ ⟨e_{n-1}, e_{n-2}⟩ ⊂ ⋯`
   (a minimal parabolic subgroup containing `A₀`).  The roots of `A₀` in its unipotent radical are
   the `t_j t_i⁻¹` and `t_i t_j` for `i < j`, and the `t_i` when `W ≠ 0`.  By p. 239 and p. 240,
   `a ∈ Ā₀⁺` means `|α(a)|_F ≤ 1` for the simple roots `α`, equivalently for all these roots.
   The norm of `F` is a fixed positive power of `|·|_F`, so `|x|_F ≤ 1` iff `‖x‖ ≤ 1`.
4. *Compact set.*  By (4) and p. 255, `G = K M̄₀⁺ K ⊆ (K Γ₀) Ā₀⁺ K` with `Γ₀` the compact set of
   p. 255; take `Γ = K Γ₀ ∪ K`, which is compact.

Only existence is stated: neither the disjointness of the union nor the group structure of `K` is
kept, so the statement is weaker than the source. -/
axiom waldspurger2003_cartan {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : QuadraticForm F V) (hQ : IsNondeg Q) {W : Submodule F V} {n : ℕ} {e f : Fin n → V}
    (hF : IsHypFrame Q W e f) (hW : (Q.restrict W).Anisotropic) :
    ∃ Γ : Set ↥(GSpin Q), IsCompact Γ ∧ ∀ g : ↥(GSpin Q), ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ,
      ∃ (a : ↥(GSpin Q)) (t : Fin n → Fˣ), IsHypFrame.IsDiag Q W e f a t ∧
        (∀ i j, i < j → ‖(t j : F)‖ ≤ ‖(t i : F)‖ ∧ ‖(t i : F)‖ * ‖(t j : F)‖ ≤ 1) ∧
        (W ≠ ⊥ → ∀ i, ‖(t i : F)‖ ≤ 1) ∧ g = γ₁ * a * γ₂

end GSpinGGP
