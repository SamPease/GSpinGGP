/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GLBlockTempered
import GSpinGGP.HarmonicAnalysis.GLTempered
import GSpinGGP.TraceFormula.FrameCommute
import GSpinGGP.TraceFormula.FrameStages
import GSpinGGP.TraceFormula.PairInduction

/-!
# Removing one frame from a pair of spaces

`PairInduction` compares `𝓛` for `i(μ ⊠ ρ)` and for `ρ` when the frame lies in the larger space and
`dim Y = dim X + 1`.  Here the restriction on the dimensions is removed
(`pairLpiNeZero_ind_iff`; Thesis §9.3, after Beuzart-Plessis, Astérisque 418, pp. 172–180):

* *the frame in the smaller space*, `dim X = dim Y + 2 r + 1`: add a frame of `r + 1` pairs to `Y`,
  with a tempered representation of `GL_{r+1}`; by induction in stages both sides are compared in
  codimension one;
* *the frame in the larger space*, `dim Y = dim X + 2 r + 1` with `r ≥ 1`: add a frame of `r` pairs
  to `X`; the two inductions commute, the frame of `Y` is removed in codimension one, and the added
  frame by induction on the dimension.

Non-archimedean, because `PairLpiNeZero` is.  Over `ℝ` and `ℂ` the statement and the argument are
the same.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Module QuadraticMap

namespace GSpinGGP

/-- **Adding hyperbolic planes**: `Q ⊥ H^n` has a hyperbolic frame of `n` pairs with complement `Q`.
Unified: any field with `2` invertible. -/
theorem exists_isHypFrame_prod_hypForm {K V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (Q : QuadraticForm K V) (n : ℕ) :
    ∃ e f : Fin n → V × (Fin (2 * n) → K), IsHypFrame (Q.prod (hypForm K n))
      (LinearMap.range (QuadraticMap.Isometry.inl Q (hypForm K n)).toLinearMap) e f := by
  let a : Fin n → Fin (2 * n) := fun i => ⟨i, by omega⟩
  let e : Fin n → V × (Fin (2 * n) → K) := fun i => (0, Pi.single (a i) 1)
  let f : Fin n → V × (Fin (2 * n) → K) := fun i => (0, (⅟2 : K) • Pi.single (a i).rev 1)
  have hp : ∀ x y : Fin (2 * n) → K, polar (Q.prod (hypForm K n)) (0, x) (0, y) =
      2 * bform (hypForm K n) x y := fun x y => by
    rw [← polar_eq_two_mul_bform]; simp [polar]
  have hF : IsHypFrame (Q.prod (hypForm K n)) (orthFrame (Q.prod (hypForm K n)) e f) e f := by
    refine isHypFrame_orthFrame (fun i l => ?_) (fun i l => ?_) fun i l => ?_
    · rw [hp, bform_hypForm_single, ite_eq_right (by simp only [a]; omega), mul_zero]
    · rw [hp, map_smul, map_smul, LinearMap.smul_apply, bform_hypForm_single,
        ite_eq_right (by simp only [a, Fin.val_rev]; omega)]
      simp
    · rw [hp, map_smul, bform_hypForm_single, smul_eq_mul, ← mul_assoc, mul_invOf_self, one_mul]
      refine if_congr ?_ rfl rfl
      simp only [a, Fin.val_rev, Fin.ext_iff]; omega
  refine ⟨e, f, ?_⟩
  have h : LinearMap.range (QuadraticMap.Isometry.inl Q (hypForm K n)).toLinearMap =
      orthFrame (Q.prod (hypForm K n)) e f := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩ i
      change polar _ (v, 0) (0, _) = 0 ∧ polar _ (v, 0) (0, _) = 0
      constructor <;> simp [polar]
    · have h1 := hF.finrank_add
      have h2 := LinearMap.finrank_range_of_inj
        (f := (QuadraticMap.Isometry.inl Q (hypForm K n)).toLinearMap)
        fun _ _ h => congrArg Prod.fst h
      rw [finrank_prod, finrank_fin_fun] at h1
      omega
  rw [h]
  exact hF

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

attribute [local instance] GSpin.locallyCompactSpace GSpin.isTopologicalGroup
  GSpin.secondCountableTopology GSpin.t2Space

section Frame

variable {X Y Y' : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  [AddCommGroup Y'] [Module F Y'] [FiniteDimensional F Y']
  {QX : QuadraticForm F X} {QY : QuadraticForm F Y} {QY' : QuadraticForm F Y'}

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
/-- The dimensions of the two spaces differ by an odd number. -/
theorem PairTempered.finrank_eq {ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY))}
    (hρ : PairTempered QX QY ρ) :
    ∃ r, finrank F Y = finrank F X + (2 * r + 1) ∨ finrank F X = finrank F Y + (2 * r + 1) := by
  obtain ⟨d, i, χ, hc, -⟩ := hρ
  have hd := d.finrank_V
  rcases hc with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> have h1 := a.toLinearEquiv.finrank_eq <;>
    have h2 := b.toLinearEquiv.finrank_eq
  · exact ⟨d.r, .inl (by omega)⟩
  · exact ⟨d.r, .inr (by omega)⟩

variable {hQY' : IsNondeg QY'} {j : QY' →qᵢ QY} {n : ℕ} {e f : Fin (n + 1) → Y}
  {hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f}

/-- **The frame in the smaller space.** -/
private theorem pairLpiNeZero_ind_iff_of_lt
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
    (hR : IsFrameProj hQY' hF R) {r : ℕ} (hd : finrank F X = finrank F Y + (2 * r + 1))
    [MeasurableSpace (GL (Fin (n + 1)) F)] [BorelSpace (GL (Fin (n + 1)) F)]
    {μ : UnitaryRep (GL (Fin (n + 1)) F)} (hμ : IsTempered μ)
    {ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY'))} (hρ : PairTempered QX QY' ρ)
    (ψ : NontrivialAddChar F) :
    PairLpiNeZero ψ QX QY (R.ind (μ.outerTensor ρ)) ↔ PairLpiNeZero ψ QX QY' ρ := by
  have hQY := hF.isNondeg hQY'
  have hQX : IsNondeg QX := by
    obtain ⟨d, i, χ, hc, -⟩ := id hρ
    exact hc.isNondeg.1
  -- `C = Y ⊥ H^{r+1}`
  obtain ⟨e₀, f₀, hFC⟩ := exists_isHypFrame_prod_hypForm QY (r + 1)
  have hdC : finrank F (Y × (Fin (2 * (r + 1)) → F)) = finrank F X + 1 := by
    rw [finrank_prod, finrank_fin_fun]; omega
  have hG := isHypFrame_append_succ hFC hF
  have hQC := hFC.isNondeg hQY
  have hh := GSpin.isMulRightInvariant_haar_prod hQX hQC
  have hs := secondCountableTopology_GL F (Fin (r + 1 + n + 1))
  borelize (GL (Fin (r + 1)) F) (GL (Fin (r + 1 + n + 1)) F)
  have hGL : (haar : Measure (GL (Fin (r + 1 + n + 1)) F)).IsMulRightInvariant :=
    isMulRightInvariant_haar_GL
  obtain ⟨μ₀, hμ₀⟩ := exists_isTempered_gl (F := F) (r + 1)
  obtain ⟨RC, hRC⟩ := exists_isFrameProj QX hQY hFC
  obtain ⟨R'', hR''⟩ := exists_isFrameProj (n := r + 1 + n) QX hQY' hG
  obtain ⟨B, hB⟩ := exists_isBlockProj (F := F) (r + 1) (n + 1)
  have h1 := pairLpiNeZero_ind_iff_of_finrank_eq hRC hdC hμ₀ (pairTempered_ind hR hμ hρ) ψ
  have h2 := pairLpiNeZero_congr (ψ := ψ) (ind_ind_frame_isEquivalent hRC hR hR'' hB μ₀ μ ρ)
  have h3 := pairLpiNeZero_ind_iff_of_finrank_eq (n := r + 1 + n) hR'' hdC
    (isTempered_blockInd (a := r + 1) (c := n + 1) hB hμ₀ hμ) hρ ψ
  exact h1.symm.trans (h2.trans h3)

end Frame

/-- The theorem for frames of spaces of dimension `N`. -/
private def FrameRemoval (ψ : NontrivialAddChar F) (N : ℕ) : Prop :=
  ∀ {X Y Y' : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [AddCommGroup Y'] [Module F Y'] [FiniteDimensional F Y']
    {QX : QuadraticForm F X} {QY : QuadraticForm F Y} {QY' : QuadraticForm F Y'}
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]
    {hQY' : IsNondeg QY'} {j : QY' →qᵢ QY} {n : ℕ} {e f : Fin (n + 1) → Y}
    {hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f}
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
    (_ : IsFrameProj hQY' hF R) [MeasurableSpace (GL (Fin (n + 1)) F)]
    [BorelSpace (GL (Fin (n + 1)) F)] {μ : UnitaryRep (GL (Fin (n + 1)) F)} (_ : IsTempered μ)
    {ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY'))} (_ : PairTempered QX QY' ρ),
    finrank F Y = N →
      (PairLpiNeZero ψ QX QY (R.ind (μ.outerTensor ρ)) ↔ PairLpiNeZero ψ QX QY' ρ)

section Frame

variable {X Y Y' : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  [AddCommGroup Y'] [Module F Y'] [FiniteDimensional F Y']
  {QX : QuadraticForm F X} {QY : QuadraticForm F Y} {QY' : QuadraticForm F Y'}
  {hQY' : IsNondeg QY'} {j : QY' →qᵢ QY} {n : ℕ} {e f : Fin (n + 1) → Y}
  {hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f}

/-- **The frame in the larger space**, in codimension `2 r + 3`. -/
private theorem pairLpiNeZero_ind_iff_of_gt
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
    (hR : IsFrameProj hQY' hF R) {r : ℕ} (hd : finrank F Y = finrank F X + (2 * (r + 1) + 1))
    [MeasurableSpace (GL (Fin (n + 1)) F)] [BorelSpace (GL (Fin (n + 1)) F)]
    {μ : UnitaryRep (GL (Fin (n + 1)) F)} (hμ : IsTempered μ)
    {ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY'))} (hρ : PairTempered QX QY' ρ)
    (ψ : NontrivialAddChar F) (IH : ∀ M < finrank F Y, FrameRemoval ψ M) :
    PairLpiNeZero ψ QX QY (R.ind (μ.outerTensor ρ)) ↔ PairLpiNeZero ψ QX QY' ρ := by
  have hQY := hF.isNondeg hQY'
  have hQX : IsNondeg QX := by
    obtain ⟨d, i, χ, hc, -⟩ := id hρ
    exact hc.isNondeg.1
  -- `C = X ⊥ H^{r+1}`
  obtain ⟨e₀, f₀, hFC⟩ := exists_isHypFrame_prod_hypForm QX (r + 1)
  have hdC : finrank F Y = finrank F (X × (Fin (2 * (r + 1)) → F)) + 1 := by
    rw [finrank_prod, finrank_fin_fun]; omega
  have hQC := hFC.isNondeg hQX
  have hh₁ := GSpin.isMulRightInvariant_haar_prod hQC hQY
  have hh₂ := GSpin.isMulRightInvariant_haar_prod hQY hQC
  have hh₃ := GSpin.isMulRightInvariant_haar_prod hQY' hQC
  borelize (GL (Fin (r + 1)) F)
  obtain ⟨μ₀, hμ₀⟩ := exists_isTempered_gl (F := F) (r + 1)
  obtain ⟨RY, hRY⟩ := exists_isFrameProj ((QX.prod (hypForm F (r + 1)))) hQY' hF
  obtain ⟨RX, hRX⟩ := exists_isFrameProj QY hQX hFC
  obtain ⟨RX', hRX'⟩ := exists_isFrameProj QY' hQX hFC
  have hρ' := pairTempered_ind hRX' hμ₀ hρ.swap
  -- add the frame of `C`, exchange, remove the frame of `Y`, remove the frame of `C`
  have h1 := pairLpiNeZero_ind_iff_of_lt (r := 0) hRX hdC hμ₀ (pairTempered_ind hR hμ hρ).swap ψ
  have h2 := pairLpiNeZero_congr (ψ := ψ) (ind_frame_comm hRY hRX' hRX hR μ μ₀ ρ)
  have h3 := pairLpiNeZero_ind_iff_of_finrank_eq hRY hdC hμ hρ'.swap ψ
  have h4 := IH _ (by omega) hRX' hμ₀ hρ.swap rfl
  exact pairLpiNeZero_swap_iff.symm.trans (h1.symm.trans (pairLpiNeZero_swap_iff.symm.trans
    (h2.symm.trans (h3.trans (pairLpiNeZero_swap_iff.trans (h4.trans pairLpiNeZero_swap_iff))))))

private theorem frameRemoval (ψ : NontrivialAddChar F) (N : ℕ) : FrameRemoval ψ N := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro X Y Y' _ _ _ _ _ _ _ _ _ QX QY QY' _ hQY' j n e f hF R hR _ _ μ hμ ρ hρ hN
    have hY := hF.finrank_add
    rw [LinearMap.finrank_range_of_inj (injective_of_isNondeg j hQY')] at hY
    obtain ⟨r, hr⟩ := (pairTempered_ind hR hμ hρ).finrank_eq
    subst hN
    rcases hr with hr | hr
    · cases r with
      | zero => exact pairLpiNeZero_ind_iff_of_finrank_eq hR hr hμ hρ ψ
      | succ r => exact pairLpiNeZero_ind_iff_of_gt hR hr hμ hρ ψ IH
    · exact pairLpiNeZero_ind_iff_of_lt hR hr hμ hρ ψ

/-- **Removing one frame**, in either space (Thesis §9.3; Beuzart-Plessis, Astérisque 418,
pp. 172–180): for `Y = Y' ⊥ H^{n+1}`, `μ` irreducible tempered on `GL_{n+1}` and `ρ` tempered with a
central character on `GSpin(X) × GSpin(Y')`, `𝓛_{i(μ ⊠ ρ)} ≠ 0` if and only if `𝓛_ρ ≠ 0`.  For a
frame of `X`, exchange the two spaces (`pairLpiNeZero_swap_iff`).

The representation `μ` is irreducible because the comparison in codimension one uses its Whittaker
functional.  `ρ` may be reducible, but its central character is needed: see
`pairLpiNeZero_ind_iff_of_finrank_eq`.

Non-archimedean, because `PairLpiNeZero` is; the statement over `ℝ` and `ℂ` is the same. -/
theorem pairLpiNeZero_ind_iff
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
    (hR : IsFrameProj hQY' hF R) [MeasurableSpace (GL (Fin (n + 1)) F)]
    [BorelSpace (GL (Fin (n + 1)) F)] {μ : UnitaryRep (GL (Fin (n + 1)) F)} (hμ : IsTempered μ)
    {ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY'))} (hρ : PairTempered QX QY' ρ)
    (ψ : NontrivialAddChar F) :
    PairLpiNeZero ψ QX QY (R.ind (μ.outerTensor ρ)) ↔ PairLpiNeZero ψ QX QY' ρ :=
  frameRemoval ψ _ hR hμ hρ rfl

end Frame

end GSpinGGP
