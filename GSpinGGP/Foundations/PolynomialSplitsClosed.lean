/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Splitting is a closed condition on monic polynomials of fixed degree

Over a proper nontrivially normed field `K` (for instance a non-archimedean local field), let
`x ↦ p x` be a family of monic polynomials of fixed degree `n` whose coefficients depend
continuously on `x`. Then the set of parameters `x` for which `p x` splits over `K` is closed
(`GSpinGGP.isClosed_setOf_splits`).

Proof: near a point `x₀` the coefficients are bounded, so by Cauchy's bound the roots of every split
`p x` lie in a fixed closed ball `B`. The set `Z` of pairs `(r, x) ∈ Bⁿ × X` with
`p x = ∏ (T - r i)` is closed, and its projection to `X` is closed because `Bⁿ` is compact; this
projection contains every split `p x` near `x₀` and consists of split polynomials.
-/

open Polynomial Topology Filter NNReal

namespace GSpinGGP

/-- For a continuous family of monic polynomials of fixed degree over a proper nontrivially
normed field, the parameters for which the polynomial splits form a closed set. -/
theorem isClosed_setOf_splits {K : Type*} [NontriviallyNormedField K] [ProperSpace K]
    {X : Type*} [TopologicalSpace X] {p : X → K[X]} {n : ℕ} (hm : ∀ x, (p x).Monic)
    (hn : ∀ x, (p x).natDegree = n) (hc : ∀ k, Continuous fun x => (p x).coeff k) :
    IsClosed {x | (p x).Splits} := by
  refine isClosed_of_closure_subset fun x₀ hx₀ => ?_
  -- a neighbourhood of `x₀` on which the coefficients are bounded
  set M : ℝ≥0 := ∑ i ∈ Finset.range n, (‖(p x₀).coeff i‖₊ + 1) with hM
  set V : Set X := {x | ∀ i ∈ Finset.range n, ‖(p x).coeff i‖ < ‖(p x₀).coeff i‖ + 1} with hV
  have hVo : IsOpen V := by
    simp only [hV, Set.ofPred_forall]
    exact isOpen_biInter_finset fun i _ => isOpen_lt (hc i).norm continuous_const
  have hx₀V : x₀ ∈ V := fun i _ => lt_add_one _
  -- the roots of `p x`, `x ∈ V`, lie in the closed ball of radius `M + 1`
  have hroot : ∀ x ∈ V, ∀ a, (p x).IsRoot a → ‖a‖ ≤ (M : ℝ) + 1 := by
    intro x hx a ha
    have h1 := ha.norm_lt_cauchyBound (hm x).ne_zero
    have h2 : cauchyBound (p x) ≤ M + 1 := by
      simp only [cauchyBound, (hm x).leadingCoeff, nnNorm_one, div_one, hn x]
      gcongr
      refine Finset.sup_le fun i hi => ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ‖(p x₀).coeff i‖₊ + 1)
        (fun _ _ => zero_le) hi)
      rw [← NNReal.coe_le_coe]
      push_cast
      exact (hx i hi).le
    have := lt_of_lt_of_le h1 h2
    rw [← NNReal.coe_lt_coe] at this
    push_cast at this
    exact this.le
  set R : ℝ := (M : ℝ) + 1
  set B := Metric.closedBall (0 : K) R
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  -- the closed set of factorizations
  set Z : Set ((Fin n → B) × X) :=
    {q | ∀ t : K, (p q.2).eval t = ∏ i, (t - (q.1 i : K))} with hZ
  have hZc : IsClosed Z := by
    simp only [hZ, Set.ofPred_forall]
    refine isClosed_iInter fun t => isClosed_eq ?_ ?_
    · have : (fun q : (Fin n → B) × X => (p q.2).eval t) =
          fun q => ∑ i ∈ Finset.range (n + 1), (p q.2).coeff i * t ^ i := by
        funext q
        exact eval_eq_sum_range' (by rw [hn]; omega) t
      rw [this]
      exact continuous_finsetSum _ fun i _ =>
        ((hc i).comp continuous_snd).mul continuous_const
    · exact continuous_finsetProd _ fun i _ => continuous_const.sub
        (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_fst))
  have hZp : IsClosed (Prod.snd '' Z) := isClosedMap_snd_of_compactSpace _ hZc
  -- every split `p x` with `x ∈ V` comes from `Z`
  have hsub : V ∩ {x | (p x).Splits} ⊆ Prod.snd '' Z := by
    rintro x ⟨hxV, hs⟩
    set l := (p x).roots.toList with hl
    have hlen : l.length = n := by
      rw [hl, Multiset.length_toList, ← hn x]
      exact (splits_iff_card_roots.mp hs)
    have hmem : ∀ j : Fin l.length, l[j.val] ∈ B := fun j => by
      have hj : l[j.val] ∈ (p x).roots := Multiset.mem_toList.mp (List.getElem_mem _)
      have := hroot x hxV _ ((mem_roots (hm x).ne_zero).mp hj)
      simpa [B, Metric.mem_closedBall, dist_zero_right] using this
    refine ⟨(fun i => ⟨l[(Fin.cast hlen.symm i).val], hmem _⟩, x), fun t => ?_, rfl⟩
    rw [hs.eval_eq_prod_roots_of_monic (hm x) t]
    have e1 : ((p x).roots.map (t - ·)).prod = (l.map (t - ·)).prod := by
      conv_lhs => rw [← Multiset.coe_toList (p x).roots]
      rw [Multiset.map_coe, Multiset.prod_coe]
    rw [e1, ← Fin.prod_univ_fun_getElem l (t - ·)]
    exact Fin.prod_congr' (fun i : Fin n => t - l[(Fin.cast hlen.symm i).val]) hlen
  have hx₀Z : x₀ ∈ Prod.snd '' Z :=
    closure_minimal hsub hZp (hVo.inter_closure ⟨hx₀V, hx₀⟩)
  obtain ⟨⟨r, x⟩, hq, hx⟩ := hx₀Z
  simp only at hx
  rw [Set.mem_ofPred_eq, ← hx]
  have hp : p x = ∏ i, (Polynomial.X - C (r i : K)) := by
    refine Polynomial.funext fun t => ?_
    rw [hq t, eval_prod]
    simp
  rw [hp]
  exact Splits.prod fun i _ => Splits.X_sub_C _

end GSpinGGP
