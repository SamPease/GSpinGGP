/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndCompact
import GSpinGGP.GGP.ParIndAdmissible
import GSpinGGP.GGP.WeightVM
import GSpinGGP.GGP.LeviParabolics
import GSpinGGP.GGP.LeviPresentation
import GSpinGGP.TraceFormula.XiLevi
import GSpinGGP.TraceFormula.XiDiagonal
import GSpinGGP.TraceFormula.ExplicitIntertwining
import GSpinGGP.TraceFormula.LogNormDescent
import GSpinGGP.Foundations.OscillatoryIntegral
import GSpinGGP.Foundations.NormDescent
import TauCeti.Analysis.Matrix.Ultra.Basic

/-!
# Compact-picture matrix coefficients and derivative bounds for `i_P^G(σ_{iν})`

Let `P = M U` be a parabolic subgroup of `G = GSpin(W) × GSpin(V)`, `K` a compact subgroup with
`G(F) = P(F) K`, `σ` a unitary representation of `P/U ≅ M(F)` weakly contained in the left regular
representation, and `π_ν = i_P^G(σ_{iν})` for `ν ∈ a*_M`, realized in the compact picture
(`ParIndData.twistEquiv`, `GGP/ParIndCompact.lean`).

This file proves the non-archimedean case of Beuzart-Plessis, Astérisque 418, Lemma 2.3.1(ii)
(pp. 45–48) and its matrix-coefficient derivative estimate (2.3.7), p. 47:

1. **Compact-picture coefficient formula** (`ParIndData.inner_twistEquiv_rho_coe`,
   `ParIndData.matCoeff_twistEquiv_coe`, `ParIndData.matCoeff_twistEquiv_of_mem_fixedSpace`):
   for `f, f' ∈ D.Pre` (and hence for `K'`-fixed vectors of `i_P^G(σ)` when `σ` is admissible),
   `⟪U_ν f, π_ν(g) U_ν f'⟫ = ∫_K e^{i⟨ν, H_P(k g)⟩} ⟪f(k), f'(k g)⟫ dk`,
   with the amplitude independent of `ν`.
2. **Bounds on `H_M` and `H_P` by the log-norm** (`ReducedLeviDatum.exists_norm_HM_le_logNormG`,
   `ReducedLeviDatum.exists_norm_hP_le_logNormG`, and on the central-character-preserving slice
   `ReducedLeviDatum.aMGDual = (a_M^G)^*` by `σ_{A_G\G}`).
3. **Uniform right-invariance of `H_P`** (`ParIndData.exists_compactOpen_hP_mul_right`,
   `ParIndData.exists_compactOpen_twistEquiv_mem_fixedSpace`): there is a compact open subgroup `K₀`
   independent of `ν` on which `H_P` is right invariant, so `U_ν` carries `K'`-fixed vectors into
   `(K' ∩ K₀)`-fixed vectors of `π_ν` uniformly in `ν`.
4. **Derivative bounds** (`ParIndData.contDiff_matCoeff_twistEquiv_coe`,
   `ParIndData.exists_norm_iteratedFDeriv_matCoeff_coe_le_logNormG`,
   `ParIndData.exists_norm_iteratedFDeriv_matCoeff_aMGDual_coe_le`, and their versions for
   `fixedSpace (d.parInd D) K'`): for every `n : ℕ`, the `n`-th Fréchet derivative in `ν` of the
   matrix coefficient is bounded by `C ‖e‖ ‖e'‖ Ξ^G(g) σ_G(g)^n` on `a*_M`, and by
   `C ‖e‖ ‖e'‖ Ξ^G(g) σ_{A_G\G}(g)^n` on `(a_M^G)^*`, uniformly in `ν`, `g`, and `e, e'`.

**Three cases.**  The file binds `[PAdicField F]` because `GGP/ParIndCompact.lean`,
`GGP/WeightVM.lean`, and `TraceFormula/XiLevi.lean` do.  By declaration:

* `ReducedLeviDatum.aMGDual`, `AG_le_M`, `exists_norm_HM_le_logNormG`,
  `exists_norm_hP_le_logNormG`, `inner_twistEquiv_rho_coe`, `matCoeff_twistEquiv_coe`: unified in
  statement (valid over `ℝ`, `ℂ`, and `p`-adic fields).
* `exists_compactOpen_hP_mul_right`, `exists_compactOpen_twistEquiv_mem_fixedSpace`,
  `exists_preFix_of_mem_fixedSpace`: non-archimedean by nature (discreteness of `H_M` and open
  stabilizers).
* `exists_norm_iteratedFDeriv_matCoeff_*`: non-archimedean; over `ℝ` and `ℂ`, `fixedSpace · K'`
  is replaced by `localSmoothVectors` with Sobolev norms (Beuzart-Plessis (2.2.5)–(2.2.6), (2.3.7),
  pp. 43, 47).
-/

open MeasureTheory Topology Filter Module
open scoped InnerProductSpace ContDiff

noncomputable section

namespace GSpinGGP

/-! ## 1. Refining an isotropic flag to a full isotropic flag -/

section FlagRefine

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [Invertible (2 : K)] in
/-- Given a monotone chain `0 = s 0 ≤ s 1 ≤ ⋯ ≤ s n` of subspaces of `V`, there is a linearly
independent family of size `dim (s n)` spanning `s n` whose initial segments span every `s i`. -/
private theorem exists_basis_adapted_chain {n : ℕ} (s : Fin (n + 1) → Submodule K V)
    (hs0 : s 0 = ⊥) (hmono : Monotone s) :
    ∃ v : Fin (finrank K (s (Fin.last n))) → V, LinearIndependent K v ∧
      ∀ i : Fin (n + 1), s i = Submodule.span K
        (Set.range (v ∘ Fin.castLE (Submodule.finrank_mono (hmono (Fin.le_last i))))) := by
  induction n with
  | zero =>
    have h0 : finrank K (s (Fin.last 0)) = 0 := by rw [Fin.last_zero, hs0, finrank_bot]
    have : IsEmpty (Fin (finrank K (s (Fin.last 0)))) := by rw [h0]; infer_instance
    refine ⟨fun i => (h0 ▸ i).elim0, linearIndependent_empty_type, fun i => ?_⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    refine hs0.trans (eq_comm.1 (Submodule.span_eq_bot.2 ?_))
    rintro _ ⟨j, rfl⟩
    exact isEmptyElim (Fin.castLE (Submodule.finrank_mono (hmono (Fin.le_last 0))) j)
  | succ n ih =>
    let s' : Fin (n + 1) → Submodule K V := s ∘ Fin.castSucc
    obtain ⟨v₀, hv₀, hspan₀⟩ := ih s' hs0
      (hmono.comp (Fin.strictMono_castSucc (n := n + 1)).monotone)
    set A : Submodule K V := s (Fin.castSucc (Fin.last n))
    set B : Submodule K V := s (Fin.last (n + 1))
    have hAB : A ≤ B := hmono (Fin.le_last _)
    set A' : Submodule K B := A.comap B.subtype
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl A'
    have hdimA : finrank K A' = finrank K A := by
      have e : A' ≃ₗ[K] A := LinearEquiv.ofBijective
        ((B.subtype.comp A'.subtype).codRestrict A fun x => x.property)
        ⟨fun x y h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥A → V) h)),
          fun x => ⟨⟨⟨x.val, hAB x.property⟩, x.property⟩, rfl⟩⟩
      exact e.finrank_eq
    have hdim : finrank K A + finrank K W' = finrank K B := by
      rw [← hdimA]
      exact Submodule.finrank_add_eq_of_isCompl hW'
    let bW : Basis (Fin (finrank K W')) K W' := Module.finBasis K W'
    let w : Fin (finrank K W') → V := fun j => ((bW j : B) : V)
    let v : Fin (finrank K B) → V := (Fin.append v₀ w) ∘ Fin.cast hdim.symm
    have hspan_v₀ : Submodule.span K (Set.range v₀) = A := by
      have h := hspan₀ (Fin.last n)
      simpa [s', A] using h.symm
    have hspan_w : Submodule.span K (Set.range w) = W'.map B.subtype := by
      rw [show Set.range w = B.subtype '' Set.range (fun j => (bW j : B)) by
        ext x; simp [w, Set.mem_range], ← Submodule.map_span]
      congr 1
      have h1 : Submodule.span K (Set.range (fun j => (bW j : B))) =
          (Submodule.span K (Set.range bW)).map W'.subtype := by
        rw [Submodule.map_span]
        congr 1
        ext x; simp
      rw [h1, bW.span_eq, Submodule.map_top, Submodule.range_subtype]
    have hli_w : LinearIndependent K w :=
      (bW.linearIndependent.map' W'.subtype (Submodule.ker_subtype _)).map'
        B.subtype (Submodule.ker_subtype _)
    have hdisj : Disjoint (Submodule.span K (Set.range v₀)) (Submodule.span K (Set.range w)) := by
      rw [hspan_v₀, hspan_w, Submodule.disjoint_def]
      rintro x hx ⟨y, hy, rfl⟩
      have hmem : y ∈ A' ⊓ W' := ⟨hx, hy⟩
      rw [hW'.inf_eq_bot] at hmem
      exact congrArg Subtype.val ((Submodule.mem_bot K).1 hmem)
    have hli_app : LinearIndependent K (Fin.append v₀ w) := by
      have hsum : LinearIndependent K (Sum.elim v₀ w) :=
        LinearIndependent.sum_type hv₀ hli_w hdisj
      have hcomp : Fin.append v₀ w = Sum.elim v₀ w ∘ finSumFinEquiv.symm := by
        funext k
        obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective k
        rcases x with i | j <;> simp [Fin.append_left, Fin.append_right]
      rw [hcomp]
      exact hsum.comp _ finSumFinEquiv.symm.injective
    have hli : LinearIndependent K v := hli_app.comp _ (Fin.cast_injective _)
    have hsup : Submodule.span K (Set.range v) = B := by
      have hr : Set.range v = Set.range v₀ ∪ Set.range w := by
        have hcomp : Fin.append v₀ w = Sum.elim v₀ w ∘ finSumFinEquiv.symm := by
          funext k
          obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective k
          rcases x with i | j <;> simp [Fin.append_left, Fin.append_right]
        ext x
        simp only [v, Set.mem_range, Function.comp_apply, Set.mem_union]
        constructor
        · rintro ⟨k, rfl⟩
          rw [hcomp]
          rcases h : finSumFinEquiv.symm (Fin.cast hdim.symm k) with i | j
          · exact Or.inl ⟨i, by simp [h]⟩
          · exact Or.inr ⟨j, by simp [h]⟩
        · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
          · refine ⟨Fin.cast hdim (finSumFinEquiv (Sum.inl i)), ?_⟩
            simp only [hcomp, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
              Equiv.symm_apply_apply, Sum.elim_inl]
          · refine ⟨Fin.cast hdim (finSumFinEquiv (Sum.inr j)), ?_⟩
            simp only [hcomp, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
              Equiv.symm_apply_apply, Sum.elim_inr]
      rw [hr, Submodule.span_union, hspan_v₀, hspan_w]
      refine le_antisymm (sup_le hAB (Submodule.map_subtype_le B W')) fun x hx => ?_
      have hmem : (⟨x, hx⟩ : B) ∈ A' ⊔ W' := by rw [hW'.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
      exact Submodule.mem_sup.2 ⟨a.val, ha, b.val, ⟨b, hb, rfl⟩, congrArg Subtype.val hab⟩
    refine ⟨v, hli, fun i => ?_⟩
    refine Fin.lastCases (motive := fun i => s i = Submodule.span K
        (Set.range (v ∘ Fin.castLE (Submodule.finrank_mono (hmono (Fin.le_last i)))))) ?_ ?_ i
    · simpa [B] using hsup.symm
    · intro j
      have hj := hspan₀ j
      have hcomp : v ∘ Fin.castLE (Submodule.finrank_mono (hmono (Fin.le_last j.castSucc))) =
          v₀ ∘ Fin.castLE (Submodule.finrank_mono (hmono.comp
            (Fin.strictMono_castSucc (n := n + 1)).monotone (Fin.le_last j))) := by
        funext k
        simp only [Function.comp_apply, v, Fin.cast_castLE]
        have hk : (k : ℕ) < finrank K A := lt_of_lt_of_le k.isLt
          (Submodule.finrank_mono (hmono (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j))))
        exact Fin.append_left v₀ w ⟨k, hk⟩
      rw [hcomp]
      exact hj

/-- **Refining an isotropic flag to a full isotropic flag**: for every isotropic flag `Fl` of a
nondegenerate quadratic space, there exists a full isotropic flag `Fl₀` with
`flagStab Fl₀ ≤ flagStab Fl`. -/
theorem IsotropicFlag.exists_isFull_flagStab_le {Q : QuadraticForm K V} (hQ : IsNondeg Q)
    (Fl : IsotropicFlag Q) :
    ∃ Fl₀ : IsotropicFlag Q, Fl₀.IsFull ∧ flagStab Fl₀ ≤ flagStab Fl := by
  have hQn : Q.Nondegenerate := (isNondeg_iff_nondegenerate Q).1 hQ
  obtain ⟨U, hFlU, hUiso, hUdim⟩ :=
    QuadraticMap.IsTotallyIsotropic.exists_le_finrank_eq_wittIndex (W := Fl.top) hQn
      (Fl.isotropic (Fin.last Fl.len))
  rw [← wittIndex_eq_regularFormClass_wittIndex Q hQn] at hUdim
  -- Build the chain `0 = Fl.sub 0 ≤ ⋯ ≤ Fl.sub Fl.len ≤ U`.
  let s : Fin (Fl.len + 1 + 1) → Submodule K V :=
    Fin.snoc Fl.sub U
  have hs0 : s 0 = ⊥ := by
    simp only [s, ← Fin.castSucc_zero, Fin.snoc_castSucc, Fl.sub_zero]
  have hmono : Monotone s := by
    intro i j hij
    refine Fin.lastCases (fun h => ?_) (fun i' h => ?_) i hij
    · obtain rfl : j = Fin.last _ := le_antisymm (Fin.le_last _) h
      exact le_rfl
    · refine Fin.lastCases (fun _ => ?_) (fun j' h' => ?_) j h
      · simpa [s] using (Fl.strictMono.monotone (Fin.le_last i')).trans hFlU
      · simpa [s] using Fl.strictMono.monotone (Fin.castSucc_le_castSucc_iff.1 h')
  obtain ⟨v, hv, hspan⟩ := exists_basis_adapted_chain s hs0 hmono
  have hs_last : s (Fin.last (Fl.len + 1)) = U := by simp [s]
  have hlast : finrank K (s (Fin.last (Fl.len + 1))) = wittIndex Q := by
    rw [hs_last]; exact hUdim
  let v' : Fin (wittIndex Q) → V := v ∘ Fin.cast hlast.symm
  have hv' : LinearIndependent K v' := hv.comp _ (Fin.cast_injective _)
  have hspan_v' : Submodule.span K (Set.range v') = U := by
    have h := hspan (Fin.last (Fl.len + 1))
    have hrange : Set.range v' = Set.range v := by
      ext x; constructor <;> rintro ⟨k, rfl⟩
      · exact ⟨Fin.cast hlast.symm k, rfl⟩
      · exact ⟨Fin.cast hlast k, by simp [v']⟩
    rw [hrange, ← hs_last]
    simpa using h.symm
  have hiso' : IsTotallyIsotropic Q (Submodule.span K (Set.range v')) := hspan_v' ▸ hUiso
  let Fl₀ := IsotropicFlag.ofFamily v' hv' hiso'
  refine ⟨Fl₀, IsotropicFlag.isFull_ofFamily rfl, fun g hg => ?_⟩
  intro i
  have hs_i : s i.castSucc = Fl.sub i := by simp [s]
  have hi_le : finrank K (Fl.sub i) ≤ wittIndex Q := by
    rw [← hs_i, ← hlast]
    exact Submodule.finrank_mono (hmono (Fin.le_last i.castSucc))
  let idx : Fin (Fl₀.len + 1) := ⟨finrank K (Fl.sub i), Nat.lt_succ_of_le hi_le⟩
  have hsub : Fl.sub i = Fl₀.sub idx := by
    rw [← hs_i, hspan i.castSucc]
    change Submodule.span K (Set.range (v ∘ Fin.castLE _)) =
      Submodule.span K (Set.range (v' ∘ Fin.castLE _))
    congr 1
    ext x
    simp only [Set.mem_range, Function.comp_apply, v', idx, Fin.cast_castLE]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨Fin.cast (congrArg (fun M : Submodule K V => finrank K M) hs_i) k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨Fin.cast (congrArg (fun M : Submodule K V => finrank K M) hs_i.symm) k,
        congrArg v (Fin.ext rfl)⟩
  rw [hsub]
  exact hg idx

end FlagRefine

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-! ## 2. The central-character-preserving slice `(a_M^G)^*` and `A_G ≤ M` -/

namespace ReducedLeviDatum

variable (L : d.ReducedLeviDatum)

/-- **`(a_M^G)^* = {ν ∈ a*_M | ⟨ν, H⟩ = 0 for all H ∈ a_G}`** (Thesis §9.2; Beuzart-Plessis §1.1,
§7.2): the subspace of `a*_M` annihilating `a_G = span H_M(A_G(F))`.  Twists by `ν ∈ aMGDual` are
trivial on `A_G(F)` and therefore preserve the central character `χ` on `A_G(F)`. -/
def aMGDual : Submodule ℝ L.aMDual where
  carrier := {ν | ∀ H ∈ L.aG, L.dualPair ν H = 0}
  zero_mem' _ _ := L.dualPair_zero_left _
  add_mem' h₁ h₂ H hH := by rw [L.dualPair_add_left, h₁ H hH, h₂ H hH, add_zero]
  smul_mem' a ν hν H hH := by
    have h : L.dualPair (a • ν) H = a * L.dualPair ν H := by
      simp only [dualPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [h, hν H hH, mul_zero]

/-- `ν ∈ (a_M^G)^*` iff `ν` vanishes on every central coordinate (`IsCentralCoord`). -/
theorem mem_aMGDual_iff {ν : L.aMDual} : ν ∈ L.aMGDual ↔ ∀ c, L.IsCentralCoord c → ν c = 0 := by
  constructor
  · intro h c hc
    rw [← L.dualPair_single ν c]
    exact h _ (L.single_mem_aG hc)
  · intro h H hH
    rw [dualPair]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : L.IsCentralCoord c
    · rw [h c hc, zero_mul]
    · rw [L.mem_aG_iff.1 hH c hc, mul_zero]

/-- `splitCentralGSpin Q ≤ flagLevi b wt` when the weight-`0` space is not a hyperbolic plane. -/
private theorem splitCentralGSpin_le_flagLevi {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ}
    (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt)
    (hred : ¬ IsHypPlane (Q.comp (wtSpan b wt 0).subtype)) :
    splitCentralGSpin Q ≤ flagLevi (Q := Q) b wt := by
  classical
  intro g hg
  unfold splitCentralGSpin at hg
  split_ifs at hg with hH
  · -- When `Q` is a hyperbolic plane, `wtSpan b wt 0` cannot be all of `V`; every basis vector has
    -- nonzero weight, hence is isotropic, so `specP Q g` scales every basis vector.
    have hne0 : ∀ j : ι, wt j ≠ 0 := by
      intro j hj
      have hsub : wtSpan b wt 0 = ⊤ := by
        have hpos : ∀ k : ι, wt k = 0 := by
          intro k
          by_contra hk
          have h1 : 1 ≤ Fintype.card {i // wt i = wt k} := Fintype.card_pos_iff.2 ⟨⟨k, rfl⟩⟩
          have h2 : 1 ≤ Fintype.card {i // wt i = -wt k} := by
            rw [hs.card_wt_neg hQ]; exact h1
          have h3 : 1 ≤ Fintype.card {i // wt i = 0} := Fintype.card_pos_iff.2 ⟨⟨j, hj⟩⟩
          have hcard : Fintype.card ι = 2 := by
            rw [← Module.finrank_eq_card_basis b]; exact hH.1
          have hdisj1 : Disjoint (Finset.univ.filter fun i => wt i = wt k)
              (Finset.univ.filter fun i => wt i = -wt k) :=
            Finset.disjoint_filter.2 fun _ _ h₁ h₂ => hk (by omega)
          have hdisj2 : Disjoint ((Finset.univ.filter fun i => wt i = wt k) ∪
              (Finset.univ.filter fun i => wt i = -wt k))
              (Finset.univ.filter fun i => wt i = 0) :=
            Finset.disjoint_left.2 fun i hi h0 => by
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi h0
              rcases hi with h | h <;> omega
          have hle := Finset.card_le_univ
            (((Finset.univ.filter fun i => wt i = wt k) ∪
              (Finset.univ.filter fun i => wt i = -wt k)) ∪
              (Finset.univ.filter fun i => wt i = 0))
          rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
            ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype, hcard] at hle
          omega
        rw [eq_top_iff, ← b.span_eq, wtSpan]
        exact Submodule.span_mono (Set.range_subset_iff.2 fun k => ⟨k, hpos k, rfl⟩)
      have hnd0 : IsNondeg (Q.comp (wtSpan b wt 0).subtype) :=
        ⟨fun x hx => Subtype.ext (hH.2.1.1 x.val fun y => hx ⟨y, hsub ▸ Submodule.mem_top⟩),
          fun y hy => Subtype.ext (hH.2.1.2 y.val fun x => hy ⟨x, hsub ▸ Submodule.mem_top⟩)⟩
      refine hred ⟨?_, hnd0, ?_⟩
      · rw [hsub, finrank_top]; exact hH.1
      · let e : (wtSpan b wt 0) ≃ₗ[F] V :=
          (LinearEquiv.ofEq _ _ hsub).trans Submodule.topEquiv
        have he_val : ∀ y : wtSpan b wt 0, e y = (y : V) := fun y => by simp [e]
        have h1 : wittIndex (Q.comp (wtSpan b wt 0).subtype) = wittIndex Q := by
          unfold wittIndex
          congr 1
          ext m
          constructor
          · rintro ⟨U, hU, rfl⟩
            refine ⟨U.map e.toLinearMap, ?_, (e.submoduleMap U).finrank_eq.symm⟩
            rintro _ ⟨x, hx, rfl⟩
            change Q (e x) = 0
            rw [he_val]; exact hU x hx
          · rintro ⟨U, hU, rfl⟩
            refine ⟨U.map e.symm.toLinearMap, ?_, (e.symm.submoduleMap U).finrank_eq.symm⟩
            rintro _ ⟨x, hx, rfl⟩
            change Q ((e.symm x : wtSpan b wt 0) : V) = 0
            rw [← he_val, e.apply_symm_apply]
            exact hU x hx
        rw [h1, hH.2.2]
    refine mem_flagLevi_iff.2 fun j => ?_
    have hiso : Q (b j) = 0 := by
      rw [← QuadraticMap.associated_eq_self_apply F Q]
      exact hs.orth j j (by have := hne0 j; omega)
    obtain ⟨t, ht⟩ := exists_specP_eq_smul_of_isHypPlane hH g hiso
    intro i hi
    have hji : j ≠ i := fun h => hi (h ▸ rfl)
    simp [ht, b.repr_self, hji]
  · obtain ⟨c, rfl⟩ := hg
    exact scalarGSpin_mem_flagLevi b wt c

/-- **`A_G(F) ≤ M(F)`** for every reduced Levi datum `L`. -/
theorem AG_le_M : d.AG ≤ L.M := by
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact ⟨splitCentralGSpin_le_flagLevi d.nondeg L.hsW L.reducedW hx,
    splitCentralGSpin_le_flagLevi d.nondeg_QV L.hsV L.reducedV hy⟩

/-- For `ν ∈ (a_M^G)^*` and `a ∈ A_G(F)`, `⟨ν, H_M(a)⟩ = 0`. -/
theorem dualPair_HM_eq_zero_of_mem_AG {ν : L.aMDual} (hν : ν ∈ L.aMGDual) {a : ↥L.M}
    (ha : (a : ↥d.G) ∈ d.AG) : L.dualPair ν (L.HM a) = 0 :=
  hν _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)

/-- For `ν ∈ (a_M^G)^*` and `a ∈ A_G(F)`, `χ_{iν}(a) = 1`. -/
theorem unitaryUnramChar_eq_one_of_mem_AG {ν : L.aMDual} (hν : ν ∈ L.aMGDual) {a : ↥L.M}
    (ha : (a : ↥d.G) ∈ d.AG) : L.unitaryUnramChar ν a = 1 := by
  rw [unitaryUnramChar_apply, L.dualPair_HM_eq_zero_of_mem_AG hν ha, Circle.exp_zero]

/-- For `ν ∈ (a_M^G)^*` and `a ∈ A_G(F)`, `⟨ν, H_P(a g)⟩ = ⟨ν, H_P(g)⟩`. -/
theorem dualPair_hP_mul_AG_left {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hL : d.IsLevi FW FV L.M) {K : Subgroup ↥d.G} (hKc : IsCompact (K : Set ↥d.G))
    (hPK : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K, g = p * k)
    {ν : L.aMDual} (hν : ν ∈ L.aMGDual) {a : ↥d.G} (ha : a ∈ d.AG) (g : ↥d.G) :
    L.dualPair ν (L.hP hL K hKc hPK (a * g)) = L.dualPair ν (L.hP hL K hKc hPK g) := by
  let aM : ↥L.M := ⟨a, L.AG_le_M ha⟩
  change L.dualPair ν (L.hP hL K hKc hPK ((aM : ↥d.G) * g)) = _
  rw [L.hP_mul_left_of_mem hL hKc hPK aM g, L.dualPair_add_right,
    L.dualPair_HM_eq_zero_of_mem_AG hν ha, zero_add]

/-- `ν ↦ ⟨ν, H⟩` as a continuous real linear functional on `a*_M`. -/
def dualPairCLM (H : L.aM) : L.aMDual →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ν => L.dualPair ν H
      map_add' := fun ν₁ ν₂ => L.dualPair_add_left ν₁ ν₂ H
      map_smul' := fun r ν => by
        simp only [dualPair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
          mul_assoc] }

@[simp] theorem dualPairCLM_apply (H : L.aM) (ν : L.aMDual) :
    L.dualPairCLM H ν = L.dualPair ν H := rfl

theorem norm_dualPairCLM_le (H : L.aM) :
    ‖L.dualPairCLM H‖ ≤ (Fintype.card L.Coord : ℝ) * ‖H‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ν => ?_
  rw [dualPairCLM_apply, dualPair]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ c : L.Coord, ‖ν c * H c‖
      ≤ ∑ _c : L.Coord, ‖ν‖ * ‖H‖ := Finset.sum_le_sum fun c _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm ν c) (norm_le_pi_norm H c) (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card L.Coord : ℝ) * ‖H‖ * ‖ν‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem continuous_dualPairCLM : Continuous L.dualPairCLM := by
  let Φ : L.aM →ₗ[ℝ] (L.aMDual →L[ℝ] ℝ) :=
    { toFun := L.dualPairCLM
      map_add' := fun H₁ H₂ => ContinuousLinearMap.ext fun ν => L.dualPair_add_right ν H₁ H₂
      map_smul' := fun r H => ContinuousLinearMap.ext fun ν => by
        change L.dualPair ν (r • H) = r * L.dualPair ν H
        simp only [dualPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm] }
  exact Φ.continuous_of_finiteDimensional

/-- `ν ↦ ⟨ν, H⟩` restricted to `(a_M^G)^*` as a continuous real linear functional. -/
def dualPairCLM_aMGDual (H : L.aM) : ↥L.aMGDual →L[ℝ] ℝ :=
  (L.dualPairCLM H).comp L.aMGDual.subtypeL

@[simp] theorem dualPairCLM_aMGDual_apply (H : L.aM) (ν : ↥L.aMGDual) :
    L.dualPairCLM_aMGDual H ν = L.dualPair ν H := rfl

theorem norm_dualPairCLM_aMGDual_le (H : L.aM) :
    ‖L.dualPairCLM_aMGDual H‖ ≤ (Fintype.card L.Coord : ℝ) * ‖H‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖L.aMGDual.subtypeL‖ ≤ 1 := Submodule.norm_subtypeL_le _
  exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans
    ((mul_one _).le.trans (L.norm_dualPairCLM_le H))

theorem continuous_dualPairCLM_aMGDual : Continuous L.dualPairCLM_aMGDual := by
  let Φ : L.aM →ₗ[ℝ] (↥L.aMGDual →L[ℝ] ℝ) :=
    { toFun := L.dualPairCLM_aMGDual
      map_add' := fun H₁ H₂ => ContinuousLinearMap.ext fun ν => L.dualPair_add_right ν H₁ H₂
      map_smul' := fun r H => ContinuousLinearMap.ext fun ν => by
        change L.dualPair ν (r • H) = r * L.dualPair ν H
        simp only [dualPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm] }
  exact Φ.continuous_of_finiteDimensional

/-! ## 3. Bounding `H_M` and `H_P` by the log-norm -/

/-- If `x` and `x⁻¹` are bounded by `C M^k` with `C, M ≥ 1`, then
`|log x| ≤ (log C + k)(1 + log M)`. -/
private theorem abs_log_le_of_le_mul_pow {x C M : ℝ} {k : ℕ} (hx : 0 < x) (hC : 1 ≤ C)
    (hM : 1 ≤ M) (h1 : x ≤ C * M ^ k) (h2 : x⁻¹ ≤ C * M ^ k) :
    |Real.log x| ≤ (Real.log C + k) * (1 + Real.log M) := by
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hstep : ∀ y, 0 < y → y ≤ C * M ^ k → Real.log y ≤ (Real.log C + k) * (1 + Real.log M) := by
    intro y hy hyle
    have hlog := Real.log_le_log hy hyle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    nlinarith
  rw [abs_le]
  refine ⟨?_, hstep x hx h1⟩
  have := hstep x⁻¹ (inv_pos.2 hx) h2
  rw [Real.log_inv] at this
  linarith

/-- Ultrametric determinant bound on `detChar`: `‖detChar Q g‖ ≤ (max 1 ‖lmulPi g‖) ^ d`. -/
private theorem exists_norm_detChar_le {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (Q : QuadraticForm F V) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : GSpin Q,
      ‖((detChar Q g : Fˣ) : F)‖ ≤
        C * max 1 ‖lmulPi F (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))‖ ^
          finrank F (CliffordAlgebra Q) := by
  classical
  set dA := finrank F (CliffordAlgebra Q)
  let b0 := Pi.basisFun F (Fin dA)
  refine ⟨1, le_rfl, fun g => ?_⟩
  rw [one_mul, detChar_apply, Algebra.norm_apply]
  set a : CliffordAlgebra Q := ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  have hdet : LinearMap.det (Algebra.lmul F (CliffordAlgebra Q) a) =
      LinearMap.det ((lmulPi F a : (Fin dA → F) →L[F] (Fin dA → F)) :
        (Fin dA → F) →ₗ[F] (Fin dA → F)) := by
    have hconj : ((lmulPi F a : (Fin dA → F) →L[F] (Fin dA → F)) :
        (Fin dA → F) →ₗ[F] (Fin dA → F)) =
        (toPiCLE F (CliffordAlgebra Q)).toLinearEquiv.conj
          (Algebra.lmul F (CliffordAlgebra Q) a) := rfl
    rw [hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
  rw [hdet, ← LinearMap.det_toMatrix b0]
  have hmat : ∀ i j : Fin dA,
      ‖LinearMap.toMatrix b0 b0 ((lmulPi F a : (Fin dA → F) →L[F] (Fin dA → F)) :
        (Fin dA → F) →ₗ[F] (Fin dA → F)) i j‖ ≤ max 1 ‖lmulPi F a‖ := by
    intro i j
    have he : LinearMap.toMatrix b0 b0 ((lmulPi F a : (Fin dA → F) →L[F] (Fin dA → F)) :
        (Fin dA → F) →ₗ[F] (Fin dA → F)) i j = lmulPi F a (Pi.single j 1) i := by
      simp [b0]
    rw [he]
    have h1 : ‖lmulPi F a (Pi.single j 1) i‖ ≤ ‖lmulPi F a (Pi.single j 1)‖ :=
      norm_le_pi_norm _ i
    have h2 : ‖lmulPi F a (Pi.single j 1)‖ ≤ ‖lmulPi F a‖ * ‖(Pi.single j (1 : F) : Fin dA → F)‖ :=
      (lmulPi F a).le_opNorm _
    rw [Pi.norm_single, norm_one, mul_one] at h2
    exact (h1.trans h2).trans (le_max_right _ _)
  refine (Matrix.norm_det_le_prod_of_norm_le (c := fun _ => max 1 ‖lmulPi F a‖) hmat).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Ultrametric determinant bound on `wtDet`:
`‖wtDet b wt w g‖ ≤ C (max 1 (max ‖g‖ ‖g⁻¹‖)) ^ (2 * dim V)`. -/
private theorem exists_norm_wtDet_le {V : Type*} [NormedAddCommGroup V] [NormedSpace F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} {ι : Type*} [Fintype ι]
    (b : Basis ι F V) (wt : ι → ℤ) (w : ℤ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : flagLevi (Q := Q) b wt,
      ‖((wtDet (Q := Q) b wt w g : Fˣ) : F)‖ ≤
        C * max 1 (max ‖lmulPi F (((g.val : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))‖
          ‖lmulPi F ((((g.val : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) :
            CliffordAlgebra Q))‖) ^ (2 * Fintype.card ι) := by
  classical
  obtain ⟨CP, hCP, hP⟩ := exists_norm_specP_le (F := F) (Q := Q)
  let e := Fintype.equivFin ι
  let bFin : Basis (Fin (Fintype.card ι)) F V := b.reindex e
  obtain ⟨C₂, hC₂, h₂⟩ := exists_basisOpNorm_le_norm_toContinuousLinearMap bFin
  let P_clm : V →L[F] V := LinearMap.toContinuousLinearMap (wtProj b wt w)
  let Q_clm : V →L[F] V := LinearMap.toContinuousLinearMap (LinearMap.id - wtProj b wt w)
  set K₀ := max 1 (C₂ * (‖P_clm‖ * CP + ‖Q_clm‖))
  have hK₀ : 1 ≤ K₀ := le_max_left _ _
  refine ⟨K₀ ^ Fintype.card ι, one_le_pow₀ hK₀, fun g => ?_⟩
  set M := max 1 (max ‖lmulPi F (((g.val : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))‖
    ‖lmulPi F ((((g.val : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q))‖)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMsq : 1 ≤ M ^ 2 := one_le_pow₀ hM1
  have hg1 : ‖lmulPi F (((g.val : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))‖ ≤ M :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hg2 : ‖lmulPi F ((((g.val : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q))‖ ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hspec : ‖LinearMap.toContinuousLinearMap (specP Q g.val : V →ₗ[F] V)‖ ≤ CP * M ^ 2 := by
    refine (hP g.val).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hg1 hg2 (norm_nonneg _) (zero_le_one.trans hM1)) hCP
  let B_lin : V →ₗ[F] V := wtBlock b wt w (specP Q g.val : V →ₗ[F] V)
  let B_clm : V →L[F] V := LinearMap.toContinuousLinearMap B_lin
  have hB_clm : B_clm = P_clm ∘L LinearMap.toContinuousLinearMap (specP Q g.val : V →ₗ[F] V) +
      Q_clm := by
    ext v; rfl
  have hB_norm : ‖B_clm‖ ≤ (‖P_clm‖ * CP + ‖Q_clm‖) * M ^ 2 := by
    rw [hB_clm]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖P_clm ∘L LinearMap.toContinuousLinearMap (specP Q g.val : V →ₗ[F] V)‖ ≤
        ‖P_clm‖ * (CP * M ^ 2) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hspec (norm_nonneg _))
    have h2 : ‖Q_clm‖ ≤ ‖Q_clm‖ * M ^ 2 := le_mul_of_one_le_right (norm_nonneg _) hMsq
    linarith
  have hentry : ∀ i j, ‖LinearMap.toMatrix b b B_lin i j‖ ≤ K₀ * M ^ 2 := by
    intro i j
    have heq : LinearMap.toMatrix b b B_lin i j =
        bFin.equivFun (B_lin (bFin (e j))) (e i) := by
      simp [LinearMap.toMatrix_apply, bFin]
    rw [heq]
    have h1 : ‖bFin.equivFun (B_lin (bFin (e j))) (e i)‖ ≤ basisOpNorm bFin B_lin :=
      (norm_le_pi_norm _ (e i)).trans
        (norm_le_pi_norm (fun k => bFin.equivFun (B_lin (bFin k))) (e j))
    have h3 : basisOpNorm bFin B_lin ≤ C₂ * ‖B_clm‖ := h₂ B_lin
    have h4 : C₂ * ((‖P_clm‖ * CP + ‖Q_clm‖) * M ^ 2) ≤ K₀ * M ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact h1.trans (h3.trans ((mul_le_mul_of_nonneg_left hB_norm hC₂).trans h4))
  rw [wtDet_apply, ← LinearMap.det_toMatrix b]
  refine (Matrix.norm_det_le_prod_of_norm_le (c := fun _ => K₀ * M ^ 2) hentry).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, mul_pow, ← pow_mul, mul_comm 2]

/-- **`‖H_M(m)‖ ≪ σ_G(m)`** for `m ∈ L.M` (Thesis §2.1–2.2; BP §1.2). -/
theorem exists_norm_HM_le_logNormG :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ↥L.M, ‖L.HM m‖ ≤ C * d.logNormG m := by
  classical
  obtain ⟨Cb, hCb, hb⟩ := d.exists_max_norm_lmulPi_le
  set Cb1 := max 1 Cb
  have hCb1 : 1 ≤ Cb1 := le_max_left _ _
  -- Helper: from `‖char c m‖ ≤ K * (maxNorm m)^k`, get `|log ‖char c m‖| ≤ C * logNormG m`.
  have hcoord : ∀ c : L.Coord, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ↥L.M, |L.HM m c| ≤ C * d.logNormG m := by
    intro c
    have hfac : ∀ m : ↥L.M,
        max 1 (max ‖lmulPi F (((d.fst m : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))‖
          ‖lmulPi F ((((d.fst m : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW))‖) ≤ Cb1 * maxNorm F d.G m ∧
        max 1 (max ‖lmulPi F (((d.snd m : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV))‖
          ‖lmulPi F ((((d.snd m : (CliffordAlgebra d.QV)ˣ)⁻¹ : (CliffordAlgebra d.QV)ˣ) :
            CliffordAlgebra d.QV))‖) ≤ Cb1 * maxNorm F d.G m := by
      intro m
      have hm1 := one_le_maxNorm (F := F) d.G m
      have hg : ‖lmulPi F (((m : ↥d.G) : d.ambientˣ) : d.ambient)‖ ≤ maxNorm F d.G m :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hgi : ‖lmulPi F ((((m : ↥d.G)⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient)‖ ≤ maxNorm F d.G m :=
        (le_max_right _ _).trans (le_max_right _ _)
      have b1 := hb (((m : ↥d.G) : d.ambientˣ) : d.ambient)
      have b2 := hb ((((m : ↥d.G)⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient)
      rw [d.val_fst, d.val_snd] at b1
      rw [d.val_inv_fst, d.val_inv_snd] at b2
      have hle1 : Cb * ‖lmulPi F (((m : ↥d.G) : d.ambientˣ) : d.ambient)‖ ≤ Cb1 * maxNorm F d.G m :=
        mul_le_mul (le_max_right _ _) hg (norm_nonneg _) (zero_le_one.trans hCb1)
      have hle2 : Cb * ‖lmulPi F ((((m : ↥d.G)⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient)‖ ≤
          Cb1 * maxNorm F d.G m :=
        mul_le_mul (le_max_right _ _) hgi (norm_nonneg _) (zero_le_one.trans hCb1)
      refine ⟨max_le (one_le_mul_of_one_le_of_one_le hCb1 hm1)
          (max_le ((le_max_left _ _).trans (b1.trans hle1))
            ((le_max_left _ _).trans (b2.trans hle2))),
        max_le (one_le_mul_of_one_le_of_one_le hCb1 hm1)
          (max_le ((le_max_right _ _).trans (b1.trans hle1))
            ((le_max_right _ _).trans (b2.trans hle2)))⟩
    have hfinish : ∀ {K : ℝ} {k : ℕ}, 1 ≤ K →
        (∀ m : ↥L.M, ‖((L.char c m : Fˣ) : F)‖ ≤ K * maxNorm F d.G m ^ k) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ↥L.M, |L.HM m c| ≤ C * d.logNormG m := fun {K k} hK hbd => by
      refine ⟨Real.log K + k, add_nonneg (Real.log_nonneg hK) (Nat.cast_nonneg _), fun m => ?_⟩
      have hinv : (‖((L.char c m : Fˣ) : F)‖)⁻¹ ≤ K * maxNorm F d.G m ^ k := by
        have h1 := hbd m⁻¹
        rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at h1
        simpa [maxNorm_inv] using h1
      exact abs_log_le_of_le_mul_pow (norm_pos_iff.2 (L.char c m).ne_zero) hK
        (one_le_maxNorm (F := F) d.G m) (hbd m) hinv
    rcases c with (i | _) | (i | _)
    · obtain ⟨C, hC, h⟩ := exists_norm_wtDet_le (Q := d.QW) L.bW L.wtW ((i : ℤ) + 1)
      refine hfinish (K := C * Cb1 ^ (2 * Fintype.card L.ιW)) (k := 2 * Fintype.card L.ιW)
        (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hCb1)) fun m => ?_
      refine (h ⟨d.fst m, m.property.1⟩).trans ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hfac m).1 _)
        (zero_le_one.trans hC)
    · obtain ⟨C, hC, h⟩ := exists_norm_detChar_le d.QW
      refine hfinish (K := C * Cb1 ^ finrank F (CliffordAlgebra d.QW))
        (k := finrank F (CliffordAlgebra d.QW))
        (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hCb1)) fun m => ?_
      refine (h (d.fst m)).trans ?_
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
        (zero_le_one.trans hC)
      exact (max_le_max le_rfl (le_max_left _ _)).trans (hfac m).1
    · obtain ⟨C, hC, h⟩ := exists_norm_wtDet_le (Q := d.QV) L.bV L.wtV ((i : ℤ) + 1)
      refine hfinish (K := C * Cb1 ^ (2 * Fintype.card L.ιV)) (k := 2 * Fintype.card L.ιV)
        (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hCb1)) fun m => ?_
      refine (h ⟨d.snd m, m.property.2⟩).trans ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hfac m).2 _)
        (zero_le_one.trans hC)
    · obtain ⟨C, hC, h⟩ := exists_norm_detChar_le d.QV
      refine hfinish (K := C * Cb1 ^ finrank F (CliffordAlgebra d.QV))
        (k := finrank F (CliffordAlgebra d.QV))
        (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hCb1)) fun m => ?_
      refine (h (d.snd m)).trans ?_
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
        (zero_le_one.trans hC)
      exact (max_le_max le_rfl (le_max_left _ _)).trans (hfac m).2
  choose Cc hCc0 hCc using hcoord
  refine ⟨∑ c : L.Coord, Cc c, Finset.sum_nonneg fun c _ => hCc0 c, fun m => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun c _ => hCc0 c)
    (d.isLogNorm_logNormG.nonneg m))]
  intro c
  rw [Real.norm_eq_abs]
  exact (hCc c m).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun c' _ => hCc0 c') (Finset.mem_univ c))
    (d.isLogNorm_logNormG.nonneg m))

/-- Given `hL : d.IsLevi FW FV L.M`, construct a `FlagLeviDatum` `L'` with `L'.M = L.M`,
`L'.P = d.whittB FW FV`, and `L'.U = d.whittU FW FV`. -/
private theorem exists_flagLeviDatum_eq_of_isLevi {FW : IsotropicFlag d.QW}
    {FV : IsotropicFlag d.QV} (hL : d.IsLevi FW FV L.M) :
    ∃ L' : d.FlagLeviDatum, L'.M = L.M ∧ L'.P = d.whittB FW FV ∧ L'.U = d.whittU FW FV := by
  have hτ : ∃ τ : F, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k) :=
    ⟨2, two_ne_zero, two_zpow_injective⟩
  obtain ⟨hWle, hVle⟩ := comap_fst_inf_comap_snd_le_iff.1 hL.le
  have hWmul : ∀ p ∈ flagStab FW, ∃ m ∈ flagLevi (Q := d.QW) L.bW L.wtW, ∃ u ∈ flagUnip FW,
      p = m * u := fun p hp => by
    obtain ⟨m, hm, u, hu, hmu⟩ := hL.exists_mul (p := d.pair (p, 1))
      ⟨by simpa [d.fst_pair] using hp, by simp [d.snd_pair]⟩
    refine ⟨d.fst m, hm.1, d.fst u, hu.1, ?_⟩
    have := congrArg d.fst hmu
    simpa [d.fst_pair, map_mul] using this
  have hVmul : ∀ p ∈ flagStab FV, ∃ m ∈ flagLevi (Q := d.QV) L.bV L.wtV, ∃ u ∈ flagUnip FV,
      p = m * u := fun p hp => by
    obtain ⟨m, hm, u, hu, hmu⟩ := hL.exists_mul (p := d.pair (1, p))
      ⟨by simp [d.fst_pair], by simpa [d.snd_pair] using hp⟩
    refine ⟨d.snd m, hm.2, d.snd u, hu.2, ?_⟩
    have := congrArg d.snd hmu
    simpa [d.snd_pair, map_mul] using this
  obtain ⟨wtW', hgW', hW1, hW2, _, hWstab, hWunip⟩ :=
    exists_isWtGrading_flagStab_eq_of_isLevi d.nondeg L.hsW L.reducedW hτ FW hWle hWmul
  obtain ⟨wtV', hgV', hV1, hV2, _, hVstab, hVunip⟩ :=
    exists_isWtGrading_flagStab_eq_of_isLevi d.nondeg_QV L.hsV L.reducedV hτ FV hVle hVmul
  let L' : d.FlagLeviDatum :=
    { FW := hgW'.flag d.nondeg
      FV := hgV'.flag d.nondeg_QV
      ιW := L.ιW
      ιV := L.ιV
      bW := L.bW
      wtW := wtW'
      hsW := hgW'.isFlagSplitting_flag d.nondeg
      bV := L.bV
      wtV := wtV'
      hsV := hgV'.isFlagSplitting_flag d.nondeg_QV }
  have hM : L'.M = L.M := by
    have hMW : flagLevi (Q := d.QW) L.bW wtW' = flagLevi (Q := d.QW) L.bW L.wtW :=
      flagLevi_eq_of_wtSpan_eq hW1 hW2
    have hMV : flagLevi (Q := d.QV) L.bV wtV' = flagLevi (Q := d.QV) L.bV L.wtV :=
      flagLevi_eq_of_wtSpan_eq hV1 hV2
    change d.flagLeviG L.bW wtW' L.bV wtV' = d.flagLeviG L.bW L.wtW L.bV L.wtV
    simp only [flagLeviG, hMW, hMV]
  refine ⟨L', hM, ?_, ?_⟩
  · change d.whittB (hgW'.flag d.nondeg) (hgV'.flag d.nondeg_QV) = d.whittB FW FV
    simp only [whittB, hWstab, hVstab]
  · change d.whittU (hgW'.flag d.nondeg) (hgV'.flag d.nondeg_QV) = d.whittU FW FV
    simp only [whittU, hWunip, hVunip]

/-- **`‖H_P(g)‖ ≪ σ_G(g)`** for every parabolic `P ∈ 𝒫(M)` and compact `K` with `G = P K`
(Beuzart-Plessis §2.3, p. 47). -/
theorem exists_norm_hP_le_logNormG {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hL : d.IsLevi FW FV L.M) {K : Subgroup ↥d.G} (hKc : IsCompact (K : Set ↥d.G))
    (hPK : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K, g = p * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ↥d.G, ‖L.hP hL K hKc hPK g‖ ≤ C * d.logNormG g := by
  obtain ⟨CM, hCM, hHM⟩ := L.exists_norm_HM_le_logNormG
  obtain ⟨L', hLM, _, hLU⟩ := L.exists_flagLeviDatum_eq_of_isLevi hL
  obtain ⟨c, _, hc, _, hlog⟩ := L'.logNorm_mul_equiv
  obtain ⟨CK, hCK0, hCK⟩ := d.isLogNorm_logNormG.exists_mul_le_add hKc.inv
  refine ⟨CM * c⁻¹ * (1 + CK), by positivity, fun g => ?_⟩
  obtain ⟨p, hp, k, hk, rfl⟩ := hPK g
  obtain ⟨m, hm, u, hu, rfl⟩ := hL.exists_mul hp
  rw [L.hP_mul hL hKc hPK ⟨m, hm⟩ hu hk]
  have h1 := hHM ⟨m, hm⟩
  have h2 : c * d.logNormG m ≤ d.logNormG (m * u) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le).trans
      ((hlog m (hLM.symm ▸ hm) u (hLU.symm ▸ hu)).1)
  have h3 : d.logNormG (m * u) ≤ d.logNormG (m * u * k) + CK := by
    simpa [mul_assoc] using (hCK (m * u * k) k⁻¹ (Set.inv_mem_inv.2 hk)).1
  have h4 : d.logNormG (m * u * k) + CK ≤ (1 + CK) * d.logNormG (m * u * k) :=
    d.isLogNorm_logNormG.add_le_mul hCK0 _
  have h5 : d.logNormG m ≤ c⁻¹ * ((1 + CK) * d.logNormG (m * u * k)) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact h2.trans (h3.trans h4)
  calc ‖L.HM ⟨m, hm⟩‖ ≤ CM * d.logNormG m := h1
    _ ≤ CM * (c⁻¹ * ((1 + CK) * d.logNormG (m * u * k))) := mul_le_mul_of_nonneg_left h5 hCM
    _ = CM * c⁻¹ * (1 + CK) * d.logNormG (m * u * k) := by ring

/-- Uniform bound for `‖H_P(k g)‖` over `k ∈ K`: `‖H_P(k g)‖ ≤ C σ_G(g)`. -/
theorem exists_norm_hP_mul_le_logNormG {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hL : d.IsLevi FW FV L.M) {K : Subgroup ↥d.G} (hKc : IsCompact (K : Set ↥d.G))
    (hPK : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K, g = p * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ↥K) (g : ↥d.G),
      ‖L.hP hL K hKc hPK ((k : ↥d.G) * g)‖ ≤ C * d.logNormG g := by
  obtain ⟨C, hC, h⟩ := L.exists_norm_hP_le_logNormG hL hKc hPK
  obtain ⟨CK, hCK0, hCK⟩ := d.isLogNorm_logNormG.exists_mul_le_add' hKc
  refine ⟨C * (1 + CK), by positivity, fun k g => ?_⟩
  calc ‖L.hP hL K hKc hPK ((k : ↥d.G) * g)‖
      ≤ C * d.logNormG ((k : ↥d.G) * g) := h _
    _ ≤ C * (d.logNormG g + CK) := mul_le_mul_of_nonneg_left (hCK g k k.property).1 hC
    _ ≤ C * ((1 + CK) * d.logNormG g) :=
        mul_le_mul_of_nonneg_left (d.isLogNorm_logNormG.add_le_mul hCK0 g) hC
    _ = C * (1 + CK) * d.logNormG g := by ring

/-- On the central-character-preserving slice `(a_M^G)^*`, the norm of `ν ↦ ⟨ν, H_P(k g)⟩` is
bounded by `C σ_{A_G\G}(g)` uniformly for `k ∈ K`. -/
theorem exists_norm_dualPairCLM_aMGDual_hP_le {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hL : d.IsLevi FW FV L.M) {K : Subgroup ↥d.G} (hKc : IsCompact (K : Set ↥d.G))
    (hPK : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K, g = p * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ↥K) (g : ↥d.G),
      ‖L.dualPairCLM_aMGDual (L.hP hL K hKc hPK ((k : ↥d.G) * g))‖ ≤ C * d.logNormModAG g := by
  obtain ⟨C, hC, h⟩ := L.exists_norm_hP_mul_le_logNormG hL hKc hPK
  refine ⟨(Fintype.card L.Coord : ℝ) * C, by positivity, fun k g => ?_⟩
  -- For every `a ∈ A_G(F)`, `dualPairCLM_aMGDual (hP (k (a g))) = dualPairCLM_aMGDual (hP (k g))`.
  have hinv : ∀ a : ↥d.AG,
      ‖L.dualPairCLM_aMGDual (L.hP hL K hKc hPK ((k : ↥d.G) * g))‖ ≤
        (Fintype.card L.Coord : ℝ) * C * d.logNormG ((a : ↥d.G) * g) := by
    intro a
    have heq : L.dualPairCLM_aMGDual (L.hP hL K hKc hPK ((k : ↥d.G) * g)) =
        L.dualPairCLM_aMGDual (L.hP hL K hKc hPK ((k : ↥d.G) * ((a : ↥d.G) * g))) := by
      ext ν
      simp only [dualPairCLM_aMGDual_apply]
      have hcomm : (k : ↥d.G) * ((a : ↥d.G) * g) = (a : ↥d.G) * ((k : ↥d.G) * g) := by
        rw [← mul_assoc, ← mul_assoc, Subgroup.mem_center_iff.1 (d.AG_le_center a.property) k]
      rw [hcomm, L.dualPair_hP_mul_AG_left hL hKc hPK ν.property a.property]
    rw [heq]
    exact (L.norm_dualPairCLM_aMGDual_le _).trans
      ((mul_le_mul_of_nonneg_left (h k ((a : ↥d.G) * g)) (Nat.cast_nonneg _)).trans_eq
        (mul_assoc _ _ _).symm)
  -- Take the infimum over `a : ↥d.AG`.
  by_cases hC0 : (Fintype.card L.Coord : ℝ) * C = 0
  · have := hinv 1
    rw [hC0, zero_mul] at this ⊢
    exact this
  · have hCpos : 0 < (Fintype.card L.Coord : ℝ) * C :=
      lt_of_le_of_ne (by positivity) (Ne.symm hC0)
    rw [← div_le_iff₀' hCpos]
    exact le_ciInf fun a => (div_le_iff₀' hCpos).2 (hinv a)

end ReducedLeviDatum

/-! ## 4. Uniform right-invariance of `H_P` and `twistEquiv` -/

namespace ParIndData

variable (D : d.ParIndData) (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-- Every value of `H_P` has coordinates in `ℤ ℓ` for a single `ℓ > 0`. -/
private theorem exists_hP_mem_zmultiples :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ (g : ↥d.G) (c : L.Coord),
      L.hP hL D.K D.isCompact_K D.mul_eq g c ∈ AddSubgroup.zmultiples ℓ := by
  obtain ⟨ℓ, hℓ, hZ⟩ := L.exists_HM_mem_zmultiples
  refine ⟨ℓ, hℓ, fun g c => ?_⟩
  obtain ⟨p, hp, k, hk, rfl⟩ := D.mul_eq g
  rw [L.hP_eq hL D.isCompact_K D.mul_eq ⟨p, hp⟩ hk]
  exact hZ (hL.proj ⟨p, hp⟩) c

/-- **Uniform right-invariance of `H_P`** (non-archimedean): there exists a compact open subgroup
`K₀ ≤ G(F)` such that `H_P(g u) = H_P(g)` for all `g ∈ G(F)` and `u ∈ K₀`.  No openness of `D.K`
is assumed. -/
theorem exists_compactOpen_hP_mul_right :
    ∃ K₀ : Subgroup ↥d.G, IsOpen (K₀ : Set ↥d.G) ∧ IsCompact (K₀ : Set ↥d.G) ∧
      ∀ g : ↥d.G, ∀ u ∈ K₀,
        L.hP hL D.K D.isCompact_K D.mul_eq (g * u) = L.hP hL D.K D.isCompact_K D.mul_eq g := by
  obtain ⟨ℓ, hℓ, hZ⟩ := D.exists_hP_mem_zmultiples L hL
  have hK0 : ∀ k ∈ (D.K : Set ↥d.G), L.hP hL D.K D.isCompact_K D.mul_eq k = 0 := fun k hk => by
    have h := L.hP_mul hL D.isCompact_K D.mul_eq 1 (d.whittU D.FW D.FV).one_mem hk
    simpa [L.HM_one] using h
  -- For `u` near `1`, `‖H_P(k u)‖ < ℓ` for all `k ∈ D.K`, forcing `H_P(k u) = 0`.
  have hev : ∀ᶠ u in 𝓝 (1 : ↥d.G), ∀ k ∈ (D.K : Set ↥d.G),
      ‖L.hP hL D.K D.isCompact_K D.mul_eq (k * u)‖ < ℓ := by
    apply D.isCompact_K.eventually_forall_of_forall_eventually
    intro k hk
    have hc : Continuous fun p : ↥d.G × ↥d.G =>
        ‖L.hP hL D.K D.isCompact_K D.mul_eq (p.2 * p.1)‖ :=
      (D.continuous_hP L hL).comp (_root_.continuous_snd.mul _root_.continuous_fst) |>.norm
    exact (hc.continuousAt (x := (1, k))).preimage_mem_nhds
      (by simpa [mul_one, hK0 k hk] using Iio_mem_nhds hℓ)
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨K₀, hK₀o, hK₀c, hK₀U⟩ := exists_compactOpenSubgroup_subset _ hev
  refine ⟨K₀, hK₀o, hK₀c, fun g u hu => ?_⟩
  obtain ⟨p, hp, k, hk, rfl⟩ := D.mul_eq g
  rw [mul_assoc, L.hP_mul_left hL D.isCompact_K D.mul_eq ⟨p, hp⟩ (k * u),
    L.hP_eq hL D.isCompact_K D.mul_eq ⟨p, hp⟩ hk]
  have hku : L.hP hL D.K D.isCompact_K D.mul_eq (k * u) = 0 := by
    funext c
    obtain ⟨n, hn⟩ := hZ (k * u) c
    have hlt : ‖L.hP hL D.K D.isCompact_K D.mul_eq (k * u) c‖ < ℓ :=
      (norm_le_pi_norm _ c).trans_lt (hK₀U hu k hk)
    rw [← hn] at hlt
    dsimp only at hlt
    rw [zsmul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hℓ] at hlt
    have hn1 : |(n : ℝ)| < 1 := by nlinarith
    have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hn1)
    rw [← hn]; dsimp only; rw [hn0, zero_zsmul]; rfl
  rw [hku, add_zero]

/-- If `H_P` is right invariant under `u`, then `twistEquiv L hL ν` commutes with `ρ u`. -/
theorem twistEquiv_ρ_of_hP_mul_right {u : ↥d.G}
    (hu : ∀ g : ↥d.G,
      L.hP hL D.K D.isCompact_K D.mul_eq (g * u) = L.hP hL D.K D.isCompact_K D.mul_eq g)
    (ν : L.aMDual) (v : (d.parInd D).H) :
    D.twistEquiv L hL ν ((d.parInd D).ρ u v) =
      (d.parInd (D.unramTwist L hL ν)).ρ u (D.twistEquiv L hL ν v) := by
  have hpre : ∀ f : D.Pre, D.twistPre L hL ν (D.rightTransLin u f) =
      (D.unramTwist L hL ν).rightTransLin u (D.twistPre L hL ν f) := fun f =>
    Subtype.ext (funext fun g => by
      change D.twistFun L hL ν g • D.toFun f (g * u) =
        D.twistFun L hL ν (g * u) • D.toFun f (g * u)
      rw [twistFun, twistFun, hu g])
  refine comm_rho_of_coe (D₂ := D.unramTwist L hL ν)
    (D.twistEquiv L hL ν).toContinuousLinearEquiv.toContinuousLinearMap u (fun f => ?_) v
  change D.twistEquiv L hL ν (D.rho u (f : D.Hil)) =
    (D.unramTwist L hL ν).rho u (D.twistEquiv L hL ν (f : D.Hil))
  rw [rho_coe, twistEquiv_coe, twistEquiv_coe, rho_coe, hpre f]

/-- For every open subgroup `K'`, there is a compact open subgroup `K'' ≤ K'` (independent of `ν`)
such that `twistEquiv L hL ν` maps `K'`-fixed vectors of `i_P^G(σ)` into `K''`-fixed vectors of
`i_P^G(σ_{iν})` for all `ν`. -/
theorem exists_compactOpen_twistEquiv_mem_fixedSpace {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) :
    ∃ K'' : Subgroup ↥d.G, IsOpen (K'' : Set ↥d.G) ∧ IsCompact (K'' : Set ↥d.G) ∧ K'' ≤ K' ∧
      (∀ ν u, u ∈ K'' → ∀ v, D.twistEquiv L hL ν ((d.parInd D).ρ u v) =
        (d.parInd (D.unramTwist L hL ν)).ρ u (D.twistEquiv L hL ν v)) ∧
      (∀ ν, ∀ e ∈ fixedSpace (d.parInd D) K',
        D.twistEquiv L hL ν e ∈ fixedSpace (d.parInd (D.unramTwist L hL ν)) K'') := by
  obtain ⟨K₀, hK₀o, hK₀c, hK₀⟩ := D.exists_compactOpen_hP_mul_right L hL
  refine ⟨K' ⊓ K₀, hK'o.inter hK₀o, ?_, inf_le_left,
    fun ν u hu v => D.twistEquiv_ρ_of_hP_mul_right L hL (fun g => hK₀ g u hu.2) ν v,
    fun ν e he u hu => ?_⟩
  · exact hK₀c.inter_left (Subgroup.isClosed_of_isOpen K' hK'o)
  · rw [← D.twistEquiv_ρ_of_hP_mul_right L hL (fun g => hK₀ g u hu.2) ν e, he u hu.1]

/-! ## 5. Coefficients in the compact picture -/

/-- **Matrix coefficient in the compact picture (Mathlib inner product order)**:
`⟪U_ν f, π_ν(g) U_ν f'⟫ = ∫_K e^{i⟨ν, H_P(k g)⟩} ⟪f(k), f'(k g)⟫ dk`. -/
theorem inner_twistEquiv_rho_coe (ν : L.aMDual) (f f' : D.Pre) (g : ↥d.G) :
    ⟪D.twistEquiv L hL ν (f : D.Hil),
      (d.parInd (D.unramTwist L hL ν)).ρ g (D.twistEquiv L hL ν (f' : D.Hil))⟫_ℂ =
    ∫ k : ↥D.K, (D.twistFun L hL ν ((k : ↥d.G) * g) : ℂ) *
      ⟪D.toFun f k, D.toFun f' ((k : ↥d.G) * g)⟫_ℂ ∂(Measure.haar : Measure ↥D.K) := by
  change ⟪D.twistEquiv L hL ν (f : D.Hil),
    (D.unramTwist L hL ν).rho g (D.twistEquiv L hL ν (f' : D.Hil))⟫_ℂ = _
  rw [D.twistEquiv_coe L hL ν f, D.twistEquiv_coe L hL ν f', rho_coe]
  change ⟪((D.twistPre L hL ν f : (D.unramTwist L hL ν).Pre) : (D.unramTwist L hL ν).Hil),
    (((D.unramTwist L hL ν).rightTransLin g (D.twistPre L hL ν f') :
      (D.unramTwist L hL ν).Pre) : (D.unramTwist L hL ν).Hil)⟫_ℂ = _
  rw [UniformSpace.Completion.inner_coe]
  change ∫ k : ↥D.K, ⟪(D.unramTwist L hL ν).toFun (D.twistPre L hL ν f) k,
    (D.unramTwist L hL ν).toFun ((D.unramTwist L hL ν).rightTransLin g
      (D.twistPre L hL ν f')) k⟫_ℂ ∂Measure.haar = _
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [D.toFun_twistPre_of_mem_K L hL ν f k.property, toFun_rightTransLin, D.toFun_twistPre,
    Circle.smul_def]
  exact @inner_smul_right ℂ D.σ.H _ _ _ _ _ _

/-- **Matrix coefficient in the compact picture (`GGPData.matCoeff` order, linear in `f`)**:
`(U_ν f, π_ν(g) U_ν f') = ∫_K e^{-i⟨ν, H_P(k g)⟩} (f(k), f'(k g)) dk`. -/
theorem matCoeff_twistEquiv_coe (ν : L.aMDual) (f f' : D.Pre) (g : ↥d.G) :
    d.matCoeff (d.parInd (D.unramTwist L hL ν))
      (D.twistEquiv L hL ν (f : D.Hil)) (D.twistEquiv L hL ν (f' : D.Hil)) g =
    ∫ k : ↥D.K,
      Complex.exp (-((L.dualPair ν (L.hP hL D.K D.isCompact_K D.mul_eq ((k : ↥d.G) * g)) : ℝ) : ℂ) *
        Complex.I) *
      ⟪D.toFun f' ((k : ↥d.G) * g), D.toFun f k⟫_ℂ ∂(Measure.haar : Measure ↥D.K) := by
  change ⟪(D.unramTwist L hL ν).rho g (D.twistEquiv L hL ν (f' : D.Hil)),
    D.twistEquiv L hL ν (f : D.Hil)⟫_ℂ = _
  rw [D.twistEquiv_coe L hL ν f, D.twistEquiv_coe L hL ν f', rho_coe]
  change ⟪(((D.unramTwist L hL ν).rightTransLin g (D.twistPre L hL ν f') :
      (D.unramTwist L hL ν).Pre) : (D.unramTwist L hL ν).Hil),
    ((D.twistPre L hL ν f : (D.unramTwist L hL ν).Pre) : (D.unramTwist L hL ν).Hil)⟫_ℂ = _
  rw [UniformSpace.Completion.inner_coe]
  change ∫ k : ↥D.K, ⟪(D.unramTwist L hL ν).toFun ((D.unramTwist L hL ν).rightTransLin g
      (D.twistPre L hL ν f')) k,
    (D.unramTwist L hL ν).toFun (D.twistPre L hL ν f) k⟫_ℂ ∂Measure.haar = _
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [D.toFun_twistPre_of_mem_K L hL ν f k.property, toFun_rightTransLin, D.toFun_twistPre,
    Circle.smul_def]
  trans (starRingEnd ℂ ((D.twistFun L hL ν ((k : ↥d.G) * g) : Circle) : ℂ) *
      ⟪D.toFun f' ((k : ↥d.G) * g), D.toFun f k⟫_ℂ)
  · exact @inner_smul_left ℂ D.σ.H _ _ _ _ _ _
  · rw [← Circle.coe_inv_eq_conj, twistFun, ← Circle.exp_neg, Circle.coe_exp, Complex.ofReal_neg]

/-- Every `K'`-fixed vector of `i_P^G(σ)` (with `K'` compact open and `σ` admissible) is
represented by a continuous `K'`-fixed induced function `f ∈ D.preFix K'`. -/
theorem exists_preFix_of_mem_fixedSpace (hσ : IsAdmissible D.σ) {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G))
    {e : (d.parInd D).H} (he : e ∈ fixedSpace (d.parInd D) K') :
    ∃ f ∈ D.preFix K', (f : D.Hil) = e := by
  have := D.finiteDimensional_preFix hσ hK'o hK'c
  have hle := D.fixedSpace_parInd_le hK'c
  rw [(Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq] at hle
  exact hle he

/-- Transport a property from pairs `(f, f')` in `D.preFix K'` to pairs `(e, e')` in
`fixedSpace (d.parInd D) K'`. -/
theorem of_preFix_pair (P : D.Hil → D.Hil → Prop)
    (hσ : IsAdmissible D.σ) {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G))
    (h : ∀ f ∈ D.preFix K', ∀ f' ∈ D.preFix K', P (f : D.Hil) (f' : D.Hil))
    {e e' : (d.parInd D).H} (he : e ∈ fixedSpace (d.parInd D) K')
    (he' : e' ∈ fixedSpace (d.parInd D) K') : P e e' := by
  have := D.finiteDimensional_preFix hσ hK'o hK'c
  have hle := D.fixedSpace_parInd_le hK'c
  rw [(Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq] at hle
  obtain ⟨f, hf, hfe⟩ := hle he
  obtain ⟨f', hf', hfe'⟩ := hle he'
  exact Eq.mp (congrArg₂ P hfe hfe') (h f hf f' hf')

/-- **Compact-picture coefficient formula for `K'`-fixed vectors**: for `e, e' ∈ π^{K'}`
there is a continuous function `φ` on `K × G`, independent of `ν`, such that
`(U_ν e, π_ν(g) U_ν e') = ∫_K e^{-i⟨ν, H_P(k g)⟩} φ(k, g) dk`. -/
theorem matCoeff_twistEquiv_of_mem_fixedSpace (hσ : IsAdmissible D.σ) {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G))
    {e e' : (d.parInd D).H} (he : e ∈ fixedSpace (d.parInd D) K')
    (he' : e' ∈ fixedSpace (d.parInd D) K') :
    ∃ φ : ↥D.K → ↥d.G → ℂ, (∀ g, Continuous fun k => φ k g) ∧
      ∀ (ν : L.aMDual) (g : ↥d.G),
        d.matCoeff (d.parInd (D.unramTwist L hL ν))
          (D.twistEquiv L hL ν e) (D.twistEquiv L hL ν e') g =
        ∫ k : ↥D.K,
          Complex.exp (-((L.dualPair ν (L.hP hL D.K D.isCompact_K D.mul_eq
            ((k : ↥d.G) * g)) : ℝ) : ℂ) * Complex.I) * φ k g
          ∂(Measure.haar : Measure ↥D.K) :=
  D.of_preFix_pair
    (fun (x y : D.Hil) =>
      ∃ φ : ↥D.K → ↥d.G → ℂ, (∀ g, Continuous fun k => φ k g) ∧
        ∀ (ν : L.aMDual) (g : ↥d.G),
          d.matCoeff (d.parInd (D.unramTwist L hL ν))
            (D.twistEquiv L hL ν x) (D.twistEquiv L hL ν y) g =
          ∫ k : ↥D.K,
            Complex.exp (-((L.dualPair ν (L.hP hL D.K D.isCompact_K D.mul_eq
              ((k : ↥d.G) * g)) : ℝ) : ℂ) * Complex.I) * φ k g
            ∂(Measure.haar : Measure ↥D.K))
    hσ hK'o hK'c
    (fun f _ f' _ =>
      ⟨fun k g => ⟪D.toFun f' ((k : ↥d.G) * g), D.toFun f k⟫_ℂ,
        fun _ => ((D.continuous_toFun f').comp (continuous_subtypeVal.mul continuous_const)).inner
          ((D.continuous_toFun f).comp continuous_subtypeVal),
        fun ν g => D.matCoeff_twistEquiv_coe L hL ν f f' g⟩)
    he he'

/-! ## 6. Uniform `Ξ`-bound for the `K`-integral of `|⟪f'(k g), f(k)⟫|` -/

/-- Pointwise bound on `D.K` from the `L²(D.K)` norm for `K'`-fixed induced functions, with constant
depending only on `D.K` and `K'`. -/
private theorem exists_norm_toFun_le_of_mem_preFix {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ D.preFix K', ∀ k : ↥D.K, ‖D.toFun f k‖ ≤ C * ‖f‖ := by
  let V : Set ↥D.K := Subtype.val ⁻¹' (K' : Set ↥d.G)
  have hVo : IsOpen V := hK'o.preimage continuous_subtypeVal
  set m := (Measure.haar : Measure ↥D.K).real V
  have hm : 0 < m := ENNReal.toReal_pos (hVo.measure_pos _ ⟨1, K'.one_mem⟩).ne' (measure_ne_top _ _)
  refine ⟨(Real.sqrt m)⁻¹, by positivity, fun f hf k₀ => ?_⟩
  have hconst : ∀ k ∈ (fun x : ↥D.K => k₀ * x) '' V, ‖D.toFun f k‖ ^ 2 = ‖D.toFun f k₀‖ ^ 2 := by
    rintro _ ⟨v, hv, rfl⟩
    change ‖D.toFun f ((k₀ : ↥d.G) * v)‖ ^ 2 = _
    rw [D.toFun_mul_of_mem_preFix hf k₀ hv]
  have hcont : Continuous fun k : ↥D.K => ‖D.toFun f k‖ ^ 2 :=
    ((D.continuous_toFun f).comp continuous_subtypeVal).norm.pow 2
  have hint : Integrable (fun k : ↥D.K => ‖D.toFun f k‖ ^ 2) Measure.haar :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hset : MeasurableSet ((fun x : ↥D.K => k₀ * x) '' V) :=
    ((Homeomorph.mulLeft k₀).isOpenMap _ hVo).measurableSet
  have hvol : (Measure.haar : Measure ↥D.K).real ((fun x : ↥D.K => k₀ * x) '' V) = m := by
    simp only [m, Measure.real]
    congr 1
    rw [show (fun x : ↥D.K => k₀ * x) '' V = (fun h : ↥D.K => k₀⁻¹ * h) ⁻¹' V by
      ext x
      exact ⟨fun ⟨y, hy, h⟩ => by subst h; simpa,
        fun hx => ⟨k₀⁻¹ * x, hx, mul_inv_cancel_left _ _⟩⟩]
    exact measure_preimage_mul Measure.haar k₀⁻¹ V
  have hle : m * ‖D.toFun f k₀‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have h1 := setIntegral_le_integral (s := (fun x : ↥D.K => k₀ * x) '' V) hint
      (Eventually.of_forall fun _ => sq_nonneg _)
    rw [setIntegral_congr_fun hset hconst, setIntegral_const, smul_eq_mul, hvol] at h1
    have hnorm : ‖f‖ ^ 2 = ∫ k : ↥D.K, ‖D.toFun f k‖ ^ 2 ∂Measure.haar := by
      rw [norm_def, Real.sq_sqrt (D.preInner_re_nonneg f)]
      unfold preInner
      rw [← integral_re (D.integrable_inner f f)]
      exact integral_congr_ae (Eventually.of_forall fun k => inner_self_eq_norm_sq _)
    exact hnorm ▸ h1
  have hsq : ‖D.toFun f k₀‖ ^ 2 ≤ ((Real.sqrt m)⁻¹ * ‖f‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hm.le, inv_mul_eq_div, le_div_iff₀' hm]
    exact hle
  exact le_of_sq_le_sq hsq (by positivity)

/-- Pointwise bound on any compact subset `S ⊆ G(F)` for `K'`-fixed induced functions. -/
private theorem exists_norm_toFun_le_of_isCompact {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) {S : Set ↥d.G} (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ D.preFix K', ∀ x ∈ S, ‖D.toFun f x‖ ≤ C * ‖f‖ := by
  obtain ⟨CK, hCK, hK⟩ := D.exists_norm_toFun_le_of_mem_preFix hK'o
  obtain ⟨M, hM⟩ := hS.bddAbove_image D.toIwasawaDecomp.continuous_rho.continuousOn
  set M₀ := max M 0
  refine ⟨Real.sqrt M₀ * CK, by positivity, fun f hf x hx => ?_⟩
  obtain ⟨p, hp, k, hk, rfl⟩ := D.mul_eq x
  change ‖D.toFun f ((⟨p, hp⟩ : ↥D.P) * k)‖ ≤ _
  rw [D.apply_mul_of_mem (D.toFun_mem f), norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hunit : ‖D.σ.ρ (QuotientGroup.mk ⟨p, hp⟩) (D.toFun f k)‖ = ‖D.toFun f k‖ :=
    D.σ.isUnitary.norm_map _ _
  rw [hunit]
  have hρ : D.toIwasawaDecomp.delta ⟨p, hp⟩ = D.toIwasawaDecomp.rho (p * k) :=
    (D.toIwasawaDecomp.rho_eq_delta hk rfl).symm
  have hρle : D.toIwasawaDecomp.delta ⟨p, hp⟩ ≤ M₀ :=
    hρ ▸ (hM ⟨p * k, hx, rfl⟩).trans (le_max_left _ _)
  calc Real.sqrt (D.toIwasawaDecomp.delta ⟨p, hp⟩) * ‖D.toFun f k‖
      ≤ Real.sqrt M₀ * (CK * ‖f‖) :=
        mul_le_mul (Real.sqrt_le_sqrt hρle) (hK f hf ⟨k, hk⟩) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt M₀ * CK * ‖f‖ := by ring

/-- Common open subgroup of `M = P/U` fixing all values `f(x)` (`x ∈ J`) of every
`f ∈ D.preFix K'`. -/
private theorem exists_open_leviFix_of_isCompact {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G))
    {J : Subgroup ↥d.G} (hJc : IsCompact (J : Set ↥d.G)) :
    ∃ KM : Subgroup (d.LeviQuot D.FW D.FV), IsOpen (KM : Set (d.LeviQuot D.FW D.FV)) ∧
      ∀ f ∈ D.preFix K', ∀ x : ↥J, D.toFun f x ∈ fixedSpace D.σ KM := by
  have : CompactSpace ↥J := isCompact_iff_compactSpace.1 hJc
  let Q : Subgroup ↥J := K'.subgroupOf J
  have hQ : IsOpen (Q : Set ↥J) := hK'o.preimage continuous_subtypeVal
  have : Finite (↥J ⧸ Q) := Q.quotient_finite_of_isOpen hQ
  let rep : ↥J ⧸ Q → ↥d.G := fun c => (c.out : ↥d.G)
  refine ⟨⨅ c : ↥J ⧸ Q, D.leviFix K' (rep c), ?_, fun f hf x => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun c => D.isOpen_leviFix hK'o (rep c)
  · obtain ⟨q, hq⟩ := QuotientGroup.mk_out_eq_mul Q x
    have hx : (x : ↥d.G) = rep (QuotientGroup.mk x) * ((q : ↥J) : ↥d.G)⁻¹ := by
      simp only [rep, hq, Subgroup.coe_mul, mul_inv_cancel_right]
    have hqK : ((q : ↥J) : ↥d.G)⁻¹ ∈ K' := K'.inv_mem q.property
    rw [hx, D.toFun_mul_of_mem_preFix hf (rep (QuotientGroup.mk x)) hqK]
    intro m hm
    exact D.toFun_mem_fixedSpace hK'o hK'c hf _ m (Subgroup.mem_iInf.1 hm _)

/-- Pointwise bound on `I.K` for `‖⟪f'(k g), f(k)⟫‖` via the Levi decomposition `k g = m u k'`
and the tempered coefficient bound `IM.xi` on `L'.M`. -/
private theorem norm_inner_toFun_le_of_mul_eq (L' : d.FlagLeviDatum)
    (hL' : d.IsLevi D.FW D.FV L'.M) (hLP : L'.P = D.P) (hLU : L'.U = d.whittU D.FW D.FV)
    (I : IwasawaPair ↥d.G) (IM : IwasawaPair ↥L'.M)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    {K₁ : Subgroup ↥d.G} {Csup CM : ℝ} (hCsup : 0 ≤ Csup) (hCM : 0 ≤ CM)
    {KM : Subgroup (d.LeviQuot D.FW D.FV)}
    (hsup : ∀ f ∈ D.preFix K₁, ∀ x ∈ (I.K : Set ↥d.G), ‖D.toFun f x‖ ≤ Csup * ‖f‖)
    (hKM : ∀ f ∈ D.preFix K₁, ∀ x : ↥I.K, D.toFun f x ∈ fixedSpace D.σ KM)
    (hcoeff : ∀ (π : UnitaryRep ↥L'.M), WeaklyContainedIn π (leftRegular ↥L'.M) →
      ∀ v ∈ fixedSpace π (KM.comap hL'.leviQuotContinuousMulEquiv.toMonoidHom),
      ∀ w ∈ fixedSpace π (KM.comap hL'.leviQuotContinuousMulEquiv.toMonoidHom),
      ∀ m : ↥L'.M, ‖⟪π.ρ m v, w⟫_ℂ‖ ≤ CM * ‖v‖ * ‖w‖ * IM.xi m)
    {f f' : D.Pre} (hf₁ : f ∈ D.preFix K₁) (hf'₁ : f' ∈ D.preFix K₁)
    (m : ↥L'.M) {u k' : ↥d.G} (hu : u ∈ L'.U) (hk' : k' ∈ I.K) (k : ↥I.K) (g : ↥d.G)
    (hkg : (k : ↥d.G) * g = (m : ↥d.G) * u * k') :
    ‖⟪D.toFun f' ((k : ↥d.G) * g), D.toFun f k⟫_ℂ‖ ≤
      CM * (Csup * ‖f'‖) * (Csup * ‖f‖) *
        (Real.sqrt (Measure.modularCharacter
          (⟨(m : ↥d.G), L'.isLevi.le m.property⟩ : ↥L'.P) : ℝ) * IM.xi m) := by
  let σM : UnitaryRep ↥L'.M := D.σ.comapCME hL'.leviQuotContinuousMulEquiv
  have : SecondCountableTopology ↥L'.M := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hσM : WeaklyContainedIn σM (leftRegular ↥L'.M) :=
    (weaklyContainedIn_comapCME_iff hL'.leviQuotContinuousMulEquiv D.σ).2 hσ
  have hp : (m : ↥d.G) * u ∈ D.P :=
    D.P.mul_mem (hL'.le m.property) (d.whittU_le_whittB D.FW D.FV (hLU ▸ hu))
  let pm : ↥D.toIwasawaDecomp.P := ⟨(m : ↥d.G), hL'.le m.property⟩
  let pu : ↥D.toIwasawaDecomp.P := ⟨u, d.whittU_le_whittB D.FW D.FV (hLU ▸ hu)⟩
  let pmu : ↥D.toIwasawaDecomp.P := ⟨(m : ↥d.G) * u, hp⟩
  have hδ_eq : D.toIwasawaDecomp.delta pm =
      (Measure.modularCharacter (⟨(m : ↥d.G), L'.isLevi.le m.property⟩ : ↥L'.P) : ℝ) := by
    have hsub : ∀ {P₁ P₂ : Subgroup ↥d.G} (h : P₁ = P₂)
        [LocallyCompactSpace ↥P₁] [LocallyCompactSpace ↥P₂] (x : ↥d.G) (hx : x ∈ P₁),
        Measure.modularCharacter (⟨x, hx⟩ : ↥P₁) =
          Measure.modularCharacter (⟨x, h ▸ hx⟩ : ↥P₂) := by
      rintro P₁ _ rfl _ _ _ _; rfl
    exact congrArg NNReal.toReal (hsub hLP.symm m (hL'.le m.property))
  have hδu : D.toIwasawaDecomp.delta pmu = D.toIwasawaDecomp.delta pm := by
    have h1 : pmu = pm * pu := rfl
    rw [h1, D.toIwasawaDecomp.delta_mul]
    have hu1 : D.toIwasawaDecomp.delta pu = 1 := by
      have h2 := L'.modularCharacter_P_eq_one_of_mem_U (d.isClosed_whittB D.FW D.FV)
        (hLU ▸ d.whittU_le_whittB D.FW D.FV) hu
      change (Measure.modularCharacter (⟨u, _⟩ : ↥(d.whittB D.FW D.FV)) : ℝ) = 1
      rw [h2, NNReal.coe_one]
    rw [hu1, mul_one]
  have hmk : (QuotientGroup.mk (⟨(m : ↥d.G) * u, hp⟩ : ↥D.P) : d.LeviQuot D.FW D.FV) =
      hL'.leviQuotContinuousMulEquiv m := by
    rw [show hL'.leviQuotContinuousMulEquiv m = hL'.leviQuotEquiv m from rfl,
      IsLevi.leviQuotEquiv_apply, QuotientGroup.eq]
    have hcalc : ((m : ↥d.G) * u)⁻¹ * (m : ↥d.G) = u⁻¹ := by group
    change ((m : ↥d.G) * u)⁻¹ * (m : ↥d.G) ∈ d.whittU D.FW D.FV
    rw [hcalc]
    exact (d.whittU D.FW D.FV).inv_mem (hLU ▸ hu)
  rw [hkg]
  change ‖⟪D.toFun f' ((⟨(m : ↥d.G) * u, hp⟩ : ↥D.P) * k'), D.toFun f k⟫_ℂ‖ ≤ _
  rw [D.apply_mul_of_mem (D.toFun_mem f')]
  change ‖⟪((Real.sqrt (D.toIwasawaDecomp.delta pmu) : ℝ) : ℂ) •
      D.σ.ρ (QuotientGroup.mk (⟨(m : ↥d.G) * u, hp⟩ : ↥D.P)) (D.toFun f' k'),
      D.toFun f k⟫_ℂ‖ ≤ _
  rw [hδu, hδ_eq, hmk, inner_smul_left, norm_mul,
    Complex.conj_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hv1 : D.toFun f' k' ∈ fixedSpace σM (KM.comap hL'.leviQuotContinuousMulEquiv.toMonoidHom) :=
    fun x hx => hKM f' hf'₁ ⟨k', hk'⟩ _ hx
  have hv2 : D.toFun f k ∈ fixedSpace σM (KM.comap hL'.leviQuotContinuousMulEquiv.toMonoidHom) :=
    fun x hx => hKM f hf₁ k _ hx
  have hc := hcoeff σM hσM _ hv1 _ hv2 m
  have hnorm1 : ‖D.toFun f' k'‖ ≤ Csup * ‖f'‖ := hsup f' hf'₁ k' hk'
  have hnorm2 : ‖D.toFun f k‖ ≤ Csup * ‖f‖ := hsup f hf₁ k k.property
  change Real.sqrt (Measure.modularCharacter _ : ℝ) * ‖⟪σM.ρ m (D.toFun f' k'), D.toFun f k⟫_ℂ‖ ≤ _
  calc Real.sqrt (Measure.modularCharacter _ : ℝ) * ‖⟪σM.ρ m (D.toFun f' k'), D.toFun f k⟫_ℂ‖
      ≤ Real.sqrt (Measure.modularCharacter _ : ℝ) *
          (CM * ‖D.toFun f' k'‖ * ‖D.toFun f k‖ * IM.xi m) :=
        mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (Measure.modularCharacter _ : ℝ) *
          (CM * (Csup * ‖f'‖) * (Csup * ‖f‖) * IM.xi m) := by
        have := IM.xi_nonneg m; gcongr
    _ = _ := by ring

include L hL in
/-- **Uniform `Ξ^G`-bound on the compact-picture amplitude integral** (BP §2.3, p. 47):
`∫_K |⟪f'(k g), f(k)⟫| dk ≤ C ‖f‖ ‖f'‖ Ξ^G(g)` for all `f, f' ∈ D.preFix K'` and all `g ∈ G(F)`,
assuming `D.σ` is weakly contained in the left regular representation of `P/U`. -/
theorem exists_integral_norm_inner_le_xiHC (IW : d.IwasawaDatum)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ D.preFix K', ∀ f' ∈ D.preFix K', ∀ g : ↥d.G,
      ∫ k : ↥D.K, ‖⟪D.toFun f' ((k : ↥d.G) * g), D.toFun f k⟫_ℂ‖ ∂(Measure.haar : Measure ↥D.K) ≤
        C * ‖f‖ * ‖f'‖ * IW.xiHC g := by
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨K₁, hK₁o, hK₁c, hK₁le⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _
    (hK'o.mem_nhds K'.one_mem)
  have hpre_le : D.preFix K' ≤ D.preFix K₁ := fun f hf k hk => hf k (hK₁le hk)
  -- Step 1: refine `D.P` to a minimal parabolic and pick compatible Iwasawa pairs `(I, IM)`.
  obtain ⟨L', hLM, hLP, hLU⟩ := L.exists_flagLeviDatum_eq_of_isLevi hL
  obtain ⟨FW0, hFW0, hFW0le⟩ := L'.FW.exists_isFull_flagStab_le d.nondeg
  obtain ⟨FV0, hFV0, hFV0le⟩ := L'.FV.exists_isFull_flagStab_le d.nondeg_QV
  have hP0le : d.whittB FW0 FV0 ≤ L'.P := fun g hg => ⟨hFW0le hg.1, hFV0le hg.2⟩
  obtain ⟨I, IM, hIP, hIMP, hIMK⟩ := L'.exists_compatible_iwasawaPairs FW0 FV0 hFW0 hFV0 hP0le
  obtain ⟨mP, hmP_cont, hmP⟩ := L'.exists_continuous_mP I (hIP.symm ▸ hP0le)
  -- Step 2: compare `I.xi` with `IW.xiHC` and `∫_{D.K}` with `∫_{I.K}`.
  obtain ⟨IW₀, hIW₀W, hIW₀V⟩ := exists_iwasawaDatum_of_isFull (d := d) hFW0 hFV0
  obtain ⟨_, C₁, _, hC₁, hξ₁⟩ := I.toIwasawaDecomp.exists_xi_equiv IW₀.toIwasawaDecomp
    (hIP.trans (by change d.whittB FW0 FV0 = d.whittB IW₀.FW IW₀.FV; rw [hIW₀W, hIW₀V]))
  obtain ⟨_, C₂, _, hC₂, hξ₂⟩ := IW₀.exists_xiHC_equiv_of_isFull IW
  have hIxi : ∀ g, I.xi g ≤ C₁ * C₂ * IW.xiHC g := fun g =>
    (hξ₁ g).2.trans ((mul_le_mul_of_nonneg_left (hξ₂ g).2 hC₁.le).trans_eq (mul_assoc _ _ _).symm)
  let J_iw : IwasawaDecomp ↥d.G :=
    { P := D.P, K := I.K, isClosed_P := d.isClosed_whittB D.FW D.FV, isCompact_K := I.isCompact_K,
      mul_eq := fun g => by
        obtain ⟨p, hp, k, hk, rfl⟩ := I.mul_eq g
        have hp' : p ∈ d.whittB D.FW D.FV := hLP ▸ hP0le (hIP ▸ hp)
        exact ⟨p, hp', k, hk, rfl⟩ }
  obtain ⟨cK, hcK, hKeq⟩ := D.toIwasawaDecomp.exists_integral_K_eq_mul J_iw rfl
  -- Step 3: uniform sup bound, common Levi stabilizer, and `IM.xi` coefficient bound on `L'.M`.
  obtain ⟨Csup, hCsup, hsup⟩ := D.exists_norm_toFun_le_of_isCompact hK₁o I.isCompact_K
  obtain ⟨KM, hKMo, hKM⟩ := D.exists_open_leviFix_of_isCompact hK₁o hK₁c I.isCompact_K
  have hL' : d.IsLevi D.FW D.FV L'.M := hLM.symm ▸ hL
  have hKMo' : IsOpen ((KM.comap hL'.leviQuotContinuousMulEquiv.toMonoidHom : Subgroup ↥L'.M) :
      Set ↥L'.M) := hKMo.preimage hL'.leviQuotContinuousMulEquiv.continuous
  have : SecondCountableTopology ↥L'.M := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨CM, hCM, hcoeff⟩ := IM.toIwasawaDecomp.exists_norm_coeff_le hKMo'
  -- Step 4: swap to `I.K`, apply the pointwise bound, and evaluate via `L'.xi_eq_integral_K`.
  set V := (Measure.haar : Measure ↥I.K).real Set.univ
  refine ⟨cK * (CM * Csup ^ 2 * V * (C₁ * C₂)), by positivity, fun f hf f' hf' g => ?_⟩
  have hswap : ∫ k : ↥D.K, ‖⟪D.toFun f' ((k : ↥d.G) * g), D.toFun f k⟫_ℂ‖ ∂Measure.haar =
      cK * ∫ k : ↥I.K, ‖⟪D.toFun f' ((k : ↥d.G) * g), D.toFun f k⟫_ℂ‖ ∂Measure.haar := by
    have hC := hKeq (fun x => (‖⟪D.toFun f' (x * g), D.toFun f x⟫_ℂ‖ : ℂ))
      (Complex.continuous_ofReal.comp ((((D.continuous_toFun f').comp
        (continuous_id.mul continuous_const)).inner (D.continuous_toFun f)).norm))
      (fun p x => by
        have hun : ⟪D.σ.ρ (QuotientGroup.mk p) (D.toFun f' (x * g)),
            D.σ.ρ (QuotientGroup.mk p) (D.toFun f x)⟫_ℂ = ⟪D.toFun f' (x * g), D.toFun f x⟫_ℂ :=
          D.σ.isUnitary.inner_map_map _ _ _
        rw [mul_assoc, D.apply_mul_of_mem (D.toFun_mem f') p (x * g),
          D.apply_mul_of_mem (D.toFun_mem f) p x, inner_smul_left, inner_smul_right,
          hun, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (D.toIwasawaDecomp.delta_pos p).le, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (D.toIwasawaDecomp.delta_pos p).le, Complex.ofReal_mul])
    simp only [integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj] at hC
    exact hC
  rw [hswap]
  have hpt : ∀ k : ↥I.K,
      ‖⟪D.toFun f' ((k : ↥d.G) * g), D.toFun f k⟫_ℂ‖ ≤
        CM * (Csup * ‖f'‖) * (Csup * ‖f‖) *
          (Real.sqrt (Measure.modularCharacter
            (⟨(mP ((k : ↥d.G) * g) : ↥d.G), L'.isLevi.le (mP _).property⟩ : ↥L'.P) : ℝ) *
            IM.xi (mP ((k : ↥d.G) * g))) := fun k => by
    obtain ⟨u, hu, k', hk', hkg⟩ := hmP ((k : ↥d.G) * g)
    exact D.norm_inner_toFun_le_of_mul_eq L' hL' hLP hLU I IM hσ hCsup hCM hsup hKM hcoeff
      (hpre_le hf) (hpre_le hf') _ hu hk' k g hkg
  have hcont_lhs : Continuous fun k : ↥I.K => ‖⟪D.toFun f' ((k : ↥d.G) * g), D.toFun f k⟫_ℂ‖ :=
    (((D.continuous_toFun f').comp (continuous_subtypeVal.mul continuous_const)).inner
      ((D.continuous_toFun f).comp continuous_subtypeVal)).norm
  have hmP_k : Continuous fun k : ↥I.K => mP ((k : ↥d.G) * g) :=
    hmP_cont.comp (continuous_subtypeVal.mul continuous_const)
  have hcont_rhs : Continuous fun k : ↥I.K =>
      Real.sqrt (Measure.modularCharacter
        (⟨(mP ((k : ↥d.G) * g) : ↥d.G), L'.isLevi.le (mP _).property⟩ : ↥L'.P) : ℝ) *
      IM.xi (mP ((k : ↥d.G) * g)) :=
    (Real.continuous_sqrt.comp (NNReal.continuous_coe.comp
      (TauCeti.continuous_modularCharacter.comp
        ((continuous_subtypeVal.comp hmP_k).subtype_mk _)))).mul (IM.continuous_xi.comp hmP_k)
  have hint_eq : ∫ k : ↥I.K,
        Real.sqrt (Measure.modularCharacter
          (⟨(mP ((k : ↥d.G) * g) : ↥d.G), L'.isLevi.le (mP _).property⟩ : ↥L'.P) : ℝ) *
        IM.xi (mP ((k : ↥d.G) * g)) ∂Measure.haar = V * I.xi g := by
    have hxi := L'.xi_eq_integral_K hFW0 hFV0 hP0le I hIP IM hIMP hIMK mP hmP g
    have hVpos : 0 < V := I.toIwasawaDecomp.haar_K_toReal_pos
    rw [hxi]; change _ = V * (V⁻¹ * _); field_simp [hVpos.ne']
  have hint_le := integral_mono
    (hcont_lhs.integrable_of_hasCompactSupport (.of_compactSpace _)
      (μ := (Measure.haar : Measure ↥I.K)))
    ((hcont_rhs.integrable_of_hasCompactSupport (.of_compactSpace _)
      (μ := (Measure.haar : Measure ↥I.K))).const_mul (CM * (Csup * ‖f'‖) * (Csup * ‖f‖))) hpt
  rw [integral_const_mul, hint_eq] at hint_le
  calc cK * ∫ k : ↥I.K, ‖⟪D.toFun f' ((k : ↥d.G) * g), D.toFun f k⟫_ℂ‖ ∂Measure.haar
      ≤ cK * (CM * (Csup * ‖f'‖) * (Csup * ‖f‖) * (V * I.xi g)) :=
        mul_le_mul_of_nonneg_left hint_le hcK.le
    _ ≤ cK * (CM * (Csup * ‖f'‖) * (Csup * ‖f‖) * (V * (C₁ * C₂ * IW.xiHC g))) := by
        gcongr; exact hIxi g
    _ = cK * (CM * Csup ^ 2 * V * (C₁ * C₂)) * ‖f‖ * ‖f'‖ * IW.xiHC g := by ring

/-! ## 7. Smoothness and derivative bounds for matrix coefficients -/

/-- **Smoothness of compact-picture matrix coefficients in `ν ∈ a*_M`**
(Beuzart-Plessis, Lemma 2.3.1(ii), pp. 45–47): for all `f, f' ∈ D.Pre` and `g ∈ G(F)`,
`ν ↦ (U_ν f, π_ν(g) U_ν f')` is `C^∞`. -/
theorem contDiff_matCoeff_twistEquiv_coe (f f' : D.Pre) (g : ↥d.G) :
    ContDiff ℝ ∞ fun ν : L.aMDual =>
      d.matCoeff (d.parInd (D.unramTwist L hL ν))
        (D.twistEquiv L hL ν (f : D.Hil)) (D.twistEquiv L hL ν (f' : D.Hil)) g := by
  let ℓ : ↥D.K → L.aMDual →L[ℝ] ℝ := fun k =>
    -(L.dualPairCLM (L.hP hL D.K D.isCompact_K D.mul_eq ((k : ↥d.G) * g)))
  let φ : ↥D.K → ℂ := fun k => ⟪D.toFun f' ((k : ↥d.G) * g), D.toFun f k⟫_ℂ
  have hℓ : Continuous ℓ :=
    (L.continuous_dualPairCLM.comp ((D.continuous_hP L hL).comp
      (continuous_subtypeVal.mul continuous_const))).neg
  have hφ : Continuous φ :=
    ((D.continuous_toFun f').comp (continuous_subtypeVal.mul continuous_const)).inner
      ((D.continuous_toFun f).comp continuous_subtypeVal)
  have heq : (fun ν : L.aMDual => d.matCoeff (d.parInd (D.unramTwist L hL ν))
      (D.twistEquiv L hL ν (f : D.Hil)) (D.twistEquiv L hL ν (f' : D.Hil)) g) =
      fun ν => ∫ k : ↥D.K, Complex.exp ((ℓ k ν : ℂ) * Complex.I) * φ k ∂Measure.haar := by
    funext ν
    rw [D.matCoeff_twistEquiv_coe L hL ν f f' g]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp [ℓ, φ]
  rw [heq]
  exact contDiff_integral_exp_linear
    (fun ν n => (continuous_expLinearTaylor hℓ hφ ν n).aestronglyMeasurable)
    (fun n => (hφ.norm.mul (hℓ.norm.pow n)).integrable_of_hasCompactSupport (.of_compactSpace _))

/-- **Derivative bound on `a*_M` (with `σ_G`)** (Beuzart-Plessis (2.3.7), p. 47): for every `n`,
there is `C ≥ 0` such that for all `f, f' ∈ D.preFix K'`, `ν ∈ a*_M`, and `g ∈ G(F)`,
`‖D_ν^n (U_ν f, π_ν(g) U_ν f')‖ ≤ C ‖f‖ ‖f'‖ Ξ^G(g) σ_G(g)^n`. -/
theorem exists_norm_iteratedFDeriv_matCoeff_coe_le_logNormG (IW : d.IwasawaDatum)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ D.preFix K', ∀ f' ∈ D.preFix K', ∀ (ν : L.aMDual) (g : ↥d.G),
      ‖iteratedFDeriv ℝ n (fun x : L.aMDual =>
        d.matCoeff (d.parInd (D.unramTwist L hL x))
          (D.twistEquiv L hL x (f : D.Hil)) (D.twistEquiv L hL x (f' : D.Hil)) g) ν‖ ≤
        C * ‖f‖ * ‖f'‖ * IW.xiHC g * d.logNormG g ^ n := by
  obtain ⟨CH, hCH, hH⟩ := L.exists_norm_hP_mul_le_logNormG hL D.isCompact_K D.mul_eq
  obtain ⟨CΞ, hCΞ, hΞ⟩ := D.exists_integral_norm_inner_le_xiHC L hL IW hσ hK'o
  set B := (Fintype.card L.Coord : ℝ) * CH
  refine ⟨CΞ * B ^ n, by positivity, fun f hf f' hf' ν g => ?_⟩
  let ℓ : ↥D.K → L.aMDual →L[ℝ] ℝ := fun k =>
    -(L.dualPairCLM (L.hP hL D.K D.isCompact_K D.mul_eq ((k : ↥d.G) * g)))
  let φ : ↥D.K → ℂ := fun k => ⟪D.toFun f' ((k : ↥d.G) * g), D.toFun f k⟫_ℂ
  have hℓ : Continuous ℓ :=
    (L.continuous_dualPairCLM.comp ((D.continuous_hP L hL).comp
      (continuous_subtypeVal.mul continuous_const))).neg
  have hφ : Continuous φ :=
    ((D.continuous_toFun f').comp (continuous_subtypeVal.mul continuous_const)).inner
      ((D.continuous_toFun f).comp continuous_subtypeVal)
  have heq : (fun x : L.aMDual => d.matCoeff (d.parInd (D.unramTwist L hL x))
      (D.twistEquiv L hL x (f : D.Hil)) (D.twistEquiv L hL x (f' : D.Hil)) g) =
      fun x => ∫ k : ↥D.K, Complex.exp ((ℓ k x : ℂ) * Complex.I) * φ k ∂Measure.haar := by
    funext x
    rw [D.matCoeff_twistEquiv_coe L hL x f f' g]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp [ℓ, φ]
  rw [heq]
  have hbound := norm_iteratedFDeriv_integral_exp_linear_le (μ := (Measure.haar : Measure ↥D.K))
    (fun x m => (continuous_expLinearTaylor hℓ hφ x m).aestronglyMeasurable)
    (fun m => (hφ.norm.mul (hℓ.norm.pow m)).integrable_of_hasCompactSupport (.of_compactSpace _))
    n ν
  have hℓ_le : ∀ k : ↥D.K, ‖ℓ k‖ ≤ B * d.logNormG g := fun k => by
    rw [norm_neg]
    exact (L.norm_dualPairCLM_le _).trans
      ((mul_le_mul_of_nonneg_left (hH k g) (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have hint_le : ∫ k : ↥D.K, ‖φ k‖ * ‖ℓ k‖ ^ n ∂Measure.haar ≤
      (B * d.logNormG g) ^ n * ∫ k : ↥D.K, ‖φ k‖ ∂Measure.haar := by
    rw [← integral_const_mul]
    refine integral_mono
      ((hφ.norm.mul (hℓ.norm.pow n)).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hφ.norm.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) fun k => ?_
    rw [mul_comm _ ‖φ k‖]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hℓ_le k) n) (norm_nonneg _)
  calc _ ≤ (B * d.logNormG g) ^ n * ∫ k : ↥D.K, ‖φ k‖ ∂Measure.haar := hbound.trans hint_le
    _ ≤ (B * d.logNormG g) ^ n * (CΞ * ‖f‖ * ‖f'‖ * IW.xiHC g) :=
        mul_le_mul_of_nonneg_left (hΞ f hf f' hf' g)
          (pow_nonneg (mul_nonneg (by positivity) (d.isLogNorm_logNormG.nonneg g)) n)
    _ = CΞ * B ^ n * ‖f‖ * ‖f'‖ * IW.xiHC g * d.logNormG g ^ n := by rw [mul_pow]; ring

/-- **Derivative bound on `(a_M^G)^*` (with `σ_{A_G\G}`)** (Beuzart-Plessis (2.3.7), p. 47, for
central-character-preserving twists): for every `n`, there is `C ≥ 0` such that for all
`f, f' ∈ D.preFix K'`, `ν ∈ (a_M^G)^*`, and `g ∈ G(F)`,
`‖D_ν^n (U_ν f, π_ν(g) U_ν f')‖ ≤ C ‖f‖ ‖f'‖ Ξ^G(g) σ_{A_G\G}(g)^n`. -/
theorem exists_norm_iteratedFDeriv_matCoeff_aMGDual_coe_le (IW : d.IwasawaDatum)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ D.preFix K', ∀ f' ∈ D.preFix K', ∀ (ν : ↥L.aMGDual) (g : ↥d.G),
      ‖iteratedFDeriv ℝ n (fun x : ↥L.aMGDual =>
        d.matCoeff (d.parInd (D.unramTwist L hL x))
          (D.twistEquiv L hL x (f : D.Hil)) (D.twistEquiv L hL x (f' : D.Hil)) g) ν‖ ≤
        C * ‖f‖ * ‖f'‖ * IW.xiHC g * d.logNormModAG g ^ n := by
  obtain ⟨CH, hCH, hH⟩ := L.exists_norm_dualPairCLM_aMGDual_hP_le hL D.isCompact_K D.mul_eq
  obtain ⟨CΞ, hCΞ, hΞ⟩ := D.exists_integral_norm_inner_le_xiHC L hL IW hσ hK'o
  refine ⟨CΞ * CH ^ n, by positivity, fun f hf f' hf' ν g => ?_⟩
  let negPair : L.aM →ₗ[ℝ] (↥L.aMGDual →L[ℝ] ℝ) :=
    { toFun := fun H => -(L.dualPairCLM_aMGDual H)
      map_add' := fun H₁ H₂ => ContinuousLinearMap.ext fun x => by
        simp [L.dualPair_add_right, add_comm]
      map_smul' := fun r H => ContinuousLinearMap.ext fun x => by
        change -L.dualPair x (r • H) = r * (-L.dualPair x H)
        simp only [ReducedLeviDatum.dualPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          mul_left_comm, mul_neg] }
  let ℓ : ↥D.K → ↥L.aMGDual →L[ℝ] ℝ := fun k =>
    negPair (L.hP hL D.K D.isCompact_K D.mul_eq ((k : ↥d.G) * g))
  let φ : ↥D.K → ℂ := fun k => ⟪D.toFun f' ((k : ↥d.G) * g), D.toFun f k⟫_ℂ
  have hℓ : Continuous ℓ :=
    negPair.continuous_of_finiteDimensional.comp ((D.continuous_hP L hL).comp
      (continuous_subtypeVal.mul continuous_const))
  have hφ : Continuous φ :=
    ((D.continuous_toFun f').comp (continuous_subtypeVal.mul continuous_const)).inner
      ((D.continuous_toFun f).comp continuous_subtypeVal)
  have heq : (fun x : ↥L.aMGDual => d.matCoeff (d.parInd (D.unramTwist L hL x))
      (D.twistEquiv L hL x (f : D.Hil)) (D.twistEquiv L hL x (f' : D.Hil)) g) =
      fun x => ∫ k : ↥D.K, Complex.exp ((ℓ k x : ℂ) * Complex.I) * φ k ∂Measure.haar := by
    funext x
    rw [D.matCoeff_twistEquiv_coe L hL x f f' g]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp [ℓ, negPair, φ]
  rw [heq]
  have hbound := norm_iteratedFDeriv_integral_exp_linear_le (μ := (Measure.haar : Measure ↥D.K))
    (fun x m => (continuous_expLinearTaylor hℓ hφ x m).aestronglyMeasurable)
    (fun m => (hφ.norm.mul (hℓ.norm.pow m)).integrable_of_hasCompactSupport (.of_compactSpace _))
    n ν
  have hint_le : ∫ k : ↥D.K, ‖φ k‖ * ‖ℓ k‖ ^ n ∂Measure.haar ≤
      (CH * d.logNormModAG g) ^ n * ∫ k : ↥D.K, ‖φ k‖ ∂Measure.haar := by
    rw [← integral_const_mul]
    refine integral_mono
      ((hφ.norm.mul (hℓ.norm.pow n)).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hφ.norm.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) fun k => ?_
    rw [mul_comm _ ‖φ k‖]
    have hℓk : ‖ℓ k‖ ≤ CH * d.logNormModAG g := by
      change ‖-(L.dualPairCLM_aMGDual _)‖ ≤ _
      rw [norm_neg]; exact hH k g
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hℓk n) (norm_nonneg _)
  calc _ ≤ (CH * d.logNormModAG g) ^ n * ∫ k : ↥D.K, ‖φ k‖ ∂Measure.haar := hbound.trans hint_le
    _ ≤ (CH * d.logNormModAG g) ^ n * (CΞ * ‖f‖ * ‖f'‖ * IW.xiHC g) :=
        mul_le_mul_of_nonneg_left (hΞ f hf f' hf' g)
          (pow_nonneg (mul_nonneg hCH (d.isLogNorm_logNormModAG.nonneg g)) n)
    _ = CΞ * CH ^ n * ‖f‖ * ‖f'‖ * IW.xiHC g * d.logNormModAG g ^ n := by rw [mul_pow]; ring

/-- **Smoothness of compact-picture matrix coefficients for `K'`-fixed vectors**
(`σ` admissible). -/
theorem contDiff_matCoeff_twistEquiv (hσ : IsAdmissible D.σ) {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G))
    {e e' : (d.parInd D).H} (he : e ∈ fixedSpace (d.parInd D) K')
    (he' : e' ∈ fixedSpace (d.parInd D) K') (g : ↥d.G) :
    ContDiff ℝ ∞ fun ν : L.aMDual =>
      d.matCoeff (d.parInd (D.unramTwist L hL ν))
        (D.twistEquiv L hL ν e) (D.twistEquiv L hL ν e') g :=
  D.of_preFix_pair
    (fun (x y : D.Hil) =>
      ContDiff ℝ ∞ fun ν : L.aMDual =>
        d.matCoeff (d.parInd (D.unramTwist L hL ν))
          (D.twistEquiv L hL ν x) (D.twistEquiv L hL ν y) g)
    hσ hK'o hK'c (fun f _ f' _ => D.contDiff_matCoeff_twistEquiv_coe L hL f f' g) he he'

/-- **Derivative bound on `a*_M` for `K'`-fixed vectors** (`σ` admissible and weakly contained in
the regular representation), uniformly in `e, e' ∈ (i_P^G(σ))^{K'}`. -/
theorem exists_norm_iteratedFDeriv_matCoeff_le_logNormG (IW : d.IwasawaDatum)
    (hσ_adm : IsAdmissible D.σ) (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G))
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ fixedSpace (d.parInd D) K', ∀ e' ∈ fixedSpace (d.parInd D) K',
      ∀ (ν : L.aMDual) (g : ↥d.G),
        ‖iteratedFDeriv ℝ n (fun x : L.aMDual =>
          d.matCoeff (d.parInd (D.unramTwist L hL x))
            (D.twistEquiv L hL x e) (D.twistEquiv L hL x e') g) ν‖ ≤
          C * ‖e‖ * ‖e'‖ * IW.xiHC g * d.logNormG g ^ n := by
  obtain ⟨C, hC, h⟩ := D.exists_norm_iteratedFDeriv_matCoeff_coe_le_logNormG L hL IW hσ hK'o n
  refine ⟨C, hC, fun e he e' he' => D.of_preFix_pair
    (fun (u v : D.Hil) => ∀ (ν : L.aMDual) (g : ↥d.G),
      ‖iteratedFDeriv ℝ n (fun x : L.aMDual =>
        d.matCoeff (d.parInd (D.unramTwist L hL x))
          (D.twistEquiv L hL x u) (D.twistEquiv L hL x v) g) ν‖ ≤
        C * ‖u‖ * ‖v‖ * IW.xiHC g * d.logNormG g ^ n)
    hσ_adm hK'o hK'c (fun f hf f' hf' ν g => ?_) he he'⟩
  rw [UniformSpace.Completion.norm_coe f, UniformSpace.Completion.norm_coe f']
  exact h f hf f' hf' ν g

/-- **Derivative bound on `(a_M^G)^*` for `K'`-fixed vectors** (`σ` admissible and weakly contained
in the regular representation), uniformly in `e, e' ∈ (i_P^G(σ))^{K'}`. -/
theorem exists_norm_iteratedFDeriv_matCoeff_aMGDual_le (IW : d.IwasawaDatum)
    (hσ_adm : IsAdmissible D.σ) (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G))
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ fixedSpace (d.parInd D) K', ∀ e' ∈ fixedSpace (d.parInd D) K',
      ∀ (ν : ↥L.aMGDual) (g : ↥d.G),
        ‖iteratedFDeriv ℝ n (fun x : ↥L.aMGDual =>
          d.matCoeff (d.parInd (D.unramTwist L hL x))
            (D.twistEquiv L hL x e) (D.twistEquiv L hL x e') g) ν‖ ≤
          C * ‖e‖ * ‖e'‖ * IW.xiHC g * d.logNormModAG g ^ n := by
  obtain ⟨C, hC, h⟩ := D.exists_norm_iteratedFDeriv_matCoeff_aMGDual_coe_le L hL IW hσ hK'o n
  refine ⟨C, hC, fun e he e' he' => D.of_preFix_pair
    (fun (u v : D.Hil) => ∀ (ν : ↥L.aMGDual) (g : ↥d.G),
      ‖iteratedFDeriv ℝ n (fun x : ↥L.aMGDual =>
        d.matCoeff (d.parInd (D.unramTwist L hL x))
          (D.twistEquiv L hL x u) (D.twistEquiv L hL x v) g) ν‖ ≤
        C * ‖u‖ * ‖v‖ * IW.xiHC g * d.logNormModAG g ^ n)
    hσ_adm hK'o hK'c (fun f hf f' hf' ν g => ?_) he he'⟩
  rw [UniformSpace.Completion.norm_coe f, UniformSpace.Completion.norm_coe f']
  exact h f hf f' hf' ν g

/-- **Derivative bound on `a*_M` in the Mathlib inner product order** `⟪U_ν e, π_ν(g) U_ν e'⟫`. -/
theorem exists_norm_iteratedFDeriv_inner_le_logNormG (IW : d.IwasawaDatum)
    (hσ_adm : IsAdmissible D.σ) (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G))
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ fixedSpace (d.parInd D) K', ∀ e' ∈ fixedSpace (d.parInd D) K',
      ∀ (ν : L.aMDual) (g : ↥d.G),
        ‖iteratedFDeriv ℝ n (fun x : L.aMDual =>
          ⟪D.twistEquiv L hL x e,
            (d.parInd (D.unramTwist L hL x)).ρ g (D.twistEquiv L hL x e')⟫_ℂ) ν‖ ≤
          C * ‖e‖ * ‖e'‖ * IW.xiHC g * d.logNormG g ^ n := by
  obtain ⟨C, hC, h⟩ :=
    D.exists_norm_iteratedFDeriv_matCoeff_le_logNormG L hL IW hσ_adm hσ hK'o hK'c n
  refine ⟨C, hC, fun e he e' he' ν g => ?_⟩
  let conjL : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have heq : (fun x : L.aMDual => ⟪D.twistEquiv L hL x e,
      (d.parInd (D.unramTwist L hL x)).ρ g (D.twistEquiv L hL x e')⟫_ℂ) =
      conjL ∘ fun x : L.aMDual => d.matCoeff (d.parInd (D.unramTwist L hL x))
        (D.twistEquiv L hL x e) (D.twistEquiv L hL x e') g := by
    funext x; exact (inner_conj_symm _ _).symm
  rw [heq, conjL.iteratedFDeriv_comp_left
    ((D.contDiff_matCoeff_twistEquiv L hL hσ_adm hK'o hK'c he he' g).contDiffAt.of_le (by simp))
    le_rfl]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  have h1 : ‖conjL‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [conjL]
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
    ((one_mul _).le.trans (h e he e' he' ν g))

end ParIndData

end GGPData

end GSpinGGP
