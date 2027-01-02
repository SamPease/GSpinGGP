/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GLLift
import GSpinGGP.GGP.GSpinIsomAut

/-!
# GGP data as unordered pairs of quadratic spaces

The group of a GGP datum `c = (W, V)` is `GSpin(W) × GSpin(V)` with `V = W ⊥ Z`, `Z` split of odd
dimension.  In an induction on parabolic subgroups the larger of the two spaces may become the
smaller one (Thesis §9.3: "admissible up to permutation").  So for two nondegenerate spaces `X`, `Y`
we say that `c` *presents* `{X, Y}` if `W`, `V` are isometric to `X`, `Y` in one of the two orders.

* `swapCME`, `UnitaryRep.swap`: exchange of two factors;
* `Presents c QX QY e`: `c` presents `{X, Y}`, and `e` is the isomorphism of groups given by the
  isometries;
* `exists_presents_iff`: `{X, Y}` is presented by some datum if and only if
  `H^a ⊥ Y ≅ H^b ⊥ X ⊥ ⟨ν⟩` for some `a, b` and `ν ≠ 0`, with `H` the hyperbolic plane;
* `exists_presents_of_frame`, `exists_presents_of_frame_symm`: for `Y = Y' ⊥ H^n`, the pair
  `{X, Y}` is presented by a datum if and only if `{X, Y'}` is.

Unified: everything holds over every local field.
-/

noncomputable section

open Module QuadraticMap Topology

namespace GSpinGGP

/-! ## 1. Exchange of two factors -/

/-- Exchange of the two factors. -/
def swapCME (A B : Type*) [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] :
    A × B ≃ₜ* B × A :=
  { MulEquiv.prodComm with
    continuous_toFun := continuous_swap
    continuous_invFun := continuous_swap }

/-- The representation `(b, a) ↦ ρ(a, b)` of `B × A`. -/
abbrev UnitaryRep.swap {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    (ρ : UnitaryRep (A × B)) : UnitaryRep (B × A) := ρ.comapCME (swapCME B A)

/-! ## 2. Pairs of spaces up to hyperbolic planes -/

section Algebra

open LeviAux

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {X Y Y' : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [AddCommGroup Y'] [Module K Y'] [FiniteDimensional K Y']

/-- `H^a ⊥ B ≅ H^b ⊥ A ⊥ ⟨ν⟩` for some `a, b` and `ν ≠ 0`. -/
def IsOddPair (A : QuadraticForm K X) (B : QuadraticForm K Y) : Prop :=
  ∃ (ν : K) (a b : ℕ), ν ≠ 0 ∧
    ((hypForm K a).prod B).Equivalent ((hypForm K b).prod (A.prod (splitOddForm 0 ν)))

omit [Invertible (2 : K)] [FiniteDimensional K X] [FiniteDimensional K Y] in
/-- `B ≅ A ⊥ Z_{s,ν}` gives an odd pair. -/
theorem IsOddPair.of_splitOdd {A : QuadraticForm K X} {B : QuadraticForm K Y} {s : ℕ} {ν : K}
    (hν : ν ≠ 0) (h : B.Equivalent (A.prod (splitOddForm s ν))) : IsOddPair A B := by
  refine ⟨ν, 1, 1 + s, hν, ?_⟩
  have z : (splitOddForm s ν).Equivalent ((hypForm K s).prod (splitOddForm 0 ν)) :=
    ⟨(splitOddIso s hν).symm⟩
  have c1 := h.trans (equiv_prod (.refl A) z)
  have c2 := (equiv_assoc A (hypForm K s) (splitOddForm 0 ν)).symm
  have c3 := equiv_prod (equiv_comm A (hypForm K s)) (Equivalent.refl (splitOddForm 0 ν))
  have c4 := equiv_assoc (hypForm K s) A (splitOddForm 0 ν)
  have c5 := equiv_prod (Equivalent.refl (hypForm K 1)) (c1.trans (c2.trans (c3.trans c4)))
  have c6 := (equiv_assoc (hypForm K 1) (hypForm K s) (A.prod (splitOddForm 0 ν))).symm
  exact c5.trans (c6.trans (equiv_prod (equiv_hypAdd 1 s).symm (.refl _)))

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
/-- Odd pairs are symmetric: add `⟨-ν⟩` on both sides. -/
theorem IsOddPair.symm {A : QuadraticForm K X} {B : QuadraticForm K Y} (h : IsOddPair A B) :
    IsOddPair B A := by
  obtain ⟨ν, a, b, hν, h⟩ := h
  refine ⟨-ν, b + 1, a, neg_ne_zero.2 hν, ?_⟩
  set z := splitOddForm 0 ν
  set z' := splitOddForm 0 (-ν)
  have hl : (hypForm K 1).Equivalent (z.prod z') := ⟨(hypLineIso hν).symm⟩
  have c1 := equiv_prod (equiv_hypAdd (K := K) b 1) (Equivalent.refl A)
  have c2 := equiv_assoc (hypForm K b) (hypForm K 1) A
  have c3 := (equiv_comm (hypForm K 1) A).trans (equiv_prod (.refl A) hl)
  have c4 := equiv_prod (Equivalent.refl (hypForm K b)) (c3.trans (equiv_assoc A z z').symm)
  have c5 := (equiv_assoc (hypForm K b) (A.prod z) z').symm
  have c6 := equiv_prod h.symm (Equivalent.refl z')
  exact c1.trans (c2.trans (c4.trans (c5.trans (c6.trans (equiv_assoc (hypForm K a) B z')))))

omit [Invertible (2 : K)] [FiniteDimensional K X] [FiniteDimensional K Y] [FiniteDimensional K Y'] in
/-- Whether `(A, B)` is an odd pair does not change when a hyperbolic space is added to `B`. -/
theorem isOddPair_hyp_iff {A : QuadraticForm K X} {B : QuadraticForm K Y} {B' : QuadraticForm K Y'}
    {n : ℕ} (hB : B.Equivalent ((hypForm K n).prod B')) : IsOddPair A B ↔ IsOddPair A B' := by
  constructor
  · rintro ⟨ν, a, b, hν, h⟩
    have c1 := equiv_prod (equiv_hypAdd (K := K) a n) (Equivalent.refl B')
    have c2 := equiv_assoc (hypForm K a) (hypForm K n) B'
    have c3 := equiv_prod (Equivalent.refl (hypForm K a)) hB.symm
    exact ⟨ν, a + n, b, hν, c1.trans (c2.trans (c3.trans h))⟩
  · rintro ⟨ν, a, b, hν, h⟩
    have c1 := equiv_prod (Equivalent.refl (hypForm K a)) hB
    have c2 := (equiv_assoc (hypForm K a) (hypForm K n) B').symm
    have c3 := equiv_prod (equiv_comm (hypForm K a) (hypForm K n)) (Equivalent.refl B')
    have c4 := equiv_assoc (hypForm K n) (hypForm K a) B'
    have c5 := equiv_prod (Equivalent.refl (hypForm K n)) h
    have c6 := (equiv_assoc (hypForm K n) (hypForm K b) (A.prod (splitOddForm 0 ν))).symm
    have c7 := equiv_prod (equiv_hypAdd (K := K) n b).symm
      (Equivalent.refl (A.prod (splitOddForm 0 ν)))
    exact ⟨ν, a, n + b, hν,
      c1.trans (c2.trans (c3.trans (c4.trans (c5.trans (c6.trans c7)))))⟩

omit [FiniteDimensional K Y'] in
/-- `V ≅ H^n ⊥ Ṽ` for a hyperbolic frame of `n` pairs with complement `Ṽ`. -/
theorem IsHypFrame.equivalent_hypForm_prod {Q : QuadraticForm K Y} {Q' : QuadraticForm K Y'}
    {j : Q' →qᵢ Q} {n : ℕ} {e f : Fin n → Y} (hQ : IsNondeg Q) (hQ' : IsNondeg Q')
    (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f) :
    Q.Equivalent ((hypForm K n).prod Q') := by
  have := FiniteDimensional.of_injective j.toLinearMap (injective_of_isNondeg j hQ')
  have hn : finrank K ↥(Submodule.span K (Set.range e)) = n := by
    rw [finrank_span_eq_card hF.linearIndependent_e, Fintype.card_fin]
  have h := equivalent_hypForm_prod_of_isometry_orthogonal Q hQ _ hF.isTotallyIsotropic_span_e hQ' j
    (fun x z hz => by
      rw [polar_comm, polar_eq_two_mul_bform, LinearMap.BilinForm.mem_orthogonal_iff.1
        (mem_orthogonal_span_range_iff.2 (hF.polar_map_e x)) z hz, mul_zero])
    (by rw [hn, ← hF.finrank_add,
      LinearMap.finrank_range_of_inj (injective_of_isNondeg j hQ')])
  rwa [hn] at h

omit [FiniteDimensional K Y] [FiniteDimensional K Y'] in
/-- The space of a hyperbolic frame is nondegenerate if the complement is. -/
theorem IsHypFrame.isNondeg {Q : QuadraticForm K Y} {Q' : QuadraticForm K Y'}
    {j : Q' →qᵢ Q} {n : ℕ} {e f : Fin n → Y}
    (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f) (hQ' : IsNondeg Q') : IsNondeg Q := by
  refine (isNondeg_iff Q).2 fun x hx => ?_
  have hp : ∀ y, polar Q x y = 0 := fun y => by rw [polar_eq_two_mul_bform, hx, mul_zero]
  obtain ⟨y, rfl⟩ := (hF.mem_iff x).2 fun i => ⟨hp _, hp _⟩
  change j y = 0
  rw [(isNondeg_iff Q').1 hQ' y fun z => by rw [← bform_isometry j]; exact hx _]
  exact map_zero j

end Algebra

/-! ## 3. Data presenting a pair of spaces -/

section Presents

open LeviAux

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {X Y Y' : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  [AddCommGroup Y'] [Module F Y'] [FiniteDimensional F Y']
  {QX : QuadraticForm F X} {QY : QuadraticForm F Y} {QY' : QuadraticForm F Y'}

/-- `e` identifies `G(F)` of the datum `c` with `GSpin(X) × GSpin(Y)` through isometries of the two
spaces of `c` with `X` and `Y`, in one of the two orders (as in `IsLeviEmbedding`).
Unified: every local field. -/
def Presents (c : GGPData F) (QX : QuadraticForm F X) (QY : QuadraticForm F Y)
    (e : ↥c.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY)) : Prop :=
  (∃ (a : c.QW.IsometryEquiv QX) (b : c.QV.IsometryEquiv QY), ∀ g, e g =
    (GSpin.map a.toIsometry c.nondeg (c.fst g), GSpin.map b.toIsometry c.nondeg_QV (c.snd g))) ∨
  (∃ (a : c.QV.IsometryEquiv QX) (b : c.QW.IsometryEquiv QY), ∀ g, e g =
    (GSpin.map a.toIsometry c.nondeg_QV (c.snd g), GSpin.map b.toIsometry c.nondeg (c.fst g)))

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
/-- The order of the two spaces does not matter. -/
theorem Presents.swap {c : GGPData F} {e : ↥c.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY)}
    (h : Presents c QX QY e) : Presents c QY QX (e.trans (swapCME _ _)) := by
  rcases h with ⟨a, b, h⟩ | ⟨a, b, h⟩
  · exact .inr ⟨b, a, fun g => congrArg Prod.swap (h g)⟩
  · exact .inl ⟨b, a, fun g => congrArg Prod.swap (h g)⟩

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
/-- The spaces of a presented pair are nondegenerate. -/
theorem Presents.isNondeg {c : GGPData F} {e : ↥c.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY)}
    (h : Presents c QX QY e) : IsNondeg QX ∧ IsNondeg QY := by
  rcases h with ⟨a, b, -⟩ | ⟨a, b, -⟩
  · exact ⟨isNondeg_of_isometryEquiv a c.nondeg, isNondeg_of_isometryEquiv b c.nondeg_QV⟩
  · exact ⟨isNondeg_of_isometryEquiv a c.nondeg_QV, isNondeg_of_isometryEquiv b c.nondeg⟩

/-- Isometries `W ≅ X`, `V ≅ Y` give an isomorphism `G(F) ≅ GSpin(X) × GSpin(Y)` of topological
groups.  With it, `c` presents `{X, Y}`. -/
theorem exists_continuousMulEquiv_of_isometryEquiv (c : GGPData F) (a : c.QW.IsometryEquiv QX)
    (b : c.QV.IsometryEquiv QY) : ∃ e : ↥c.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY), ∀ g, e g =
      (GSpin.map a.toIsometry c.nondeg (c.fst g), GSpin.map b.toIsometry c.nondeg_QV (c.snd g)) := by
  have hX := isNondeg_of_isometryEquiv a c.nondeg
  have hY := isNondeg_of_isometryEquiv b c.nondeg_QV
  let E := c.pairEquiv.toMulEquiv.symm.trans
    ((GSpin.mapEquiv c.nondeg hX a).prodCongr (GSpin.mapEquiv c.nondeg_QV hY b))
  refine ⟨{ E with
    continuous_toFun := ((GSpin.continuous_map a.toIsometry c.nondeg).comp c.continuous_fst).prodMk
      ((GSpin.continuous_map b.toIsometry c.nondeg_QV).comp c.continuous_snd)
    continuous_invFun := c.continuous_pair.comp
      ((GSpin.continuous_map a.symm.toIsometry hX).prodMap
        (GSpin.continuous_map b.symm.toIsometry hY)) }, fun _ => rfl⟩

/-- `{X, Y}` is presented by a datum if `Y ≅ X ⊥ Z_{s,ν}`. -/
theorem exists_presents_of_splitOdd (hX : IsNondeg QX) {s : ℕ} {ν : F} (hν : ν ≠ 0)
    (h : QY.Equivalent (QX.prod (splitOddForm s ν))) :
    ∃ (c : GGPData F) (e : ↥c.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY)), Presents c QX QY e := by
  let t := transportIso QX (Module.finBasis F X).equivFun
  obtain ⟨φ⟩ := h
  let c : GGPData F := ⟨_, _, isNondeg_of_isometryEquiv t hX, s, Units.mk0 ν hν⟩
  let b : c.QV.IsometryEquiv QY := (t.symm.prod (.refl (splitOddForm s ν))).trans φ.symm
  obtain ⟨e, he⟩ := exists_continuousMulEquiv_of_isometryEquiv c t.symm b
  exact ⟨c, e, .inl ⟨t.symm, b, he⟩⟩

/-- **`{X, Y}` is presented by a datum if and only if `H^a ⊥ Y ≅ H^b ⊥ X ⊥ ⟨ν⟩`** for some `a, b`
and `ν ≠ 0`.  Unified: every local field. -/
theorem exists_presents_iff (hX : IsNondeg QX) (hY : IsNondeg QY) :
    (∃ (c : GGPData F) (e : ↥c.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY)), Presents c QX QY e) ↔
      IsOddPair QX QY := by
  constructor
  · rintro ⟨c, e, ⟨a, b, -⟩ | ⟨a, b, -⟩⟩
    · exact .of_splitOdd c.ν.ne_zero ⟨b.symm.trans (a.prod (.refl c.QZ))⟩
    · exact (IsOddPair.of_splitOdd c.ν.ne_zero ⟨a.symm.trans (b.prod (.refl c.QZ))⟩).symm
  · rintro ⟨ν, a, b, hν, h⟩
    rcases equiv_splitOdd_or_of_equiv hν h with ⟨s, h⟩ | ⟨s, h⟩
    · exact exists_presents_of_splitOdd hX hν h
    · obtain ⟨c, e, he⟩ := exists_presents_of_splitOdd hY (neg_ne_zero.2 hν) h
      exact ⟨c, _, he.swap⟩

/-- **If `{X, Y'}` is presented by a datum, so is `{X, Y}`** for `Y = Y' ⊥ H^n`.  The order of the
two spaces may change; then `ν` changes sign.  Unified: every local field. -/
theorem exists_presents_of_frame {j : QY' →qᵢ QY} {n : ℕ} {e f : Fin n → Y}
    (hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f) {c' : GGPData F}
    {i' : ↥c'.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY')} (h : Presents c' QX QY' i') :
    ∃ (c : GGPData F) (i : ↥c.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY)), Presents c QX QY i := by
  obtain ⟨hX, hY'⟩ := h.isNondeg
  have hY := hF.isNondeg hY'
  exact (exists_presents_iff hX hY).2 ((isOddPair_hyp_iff (hF.equivalent_hypForm_prod hY hY')).2
    ((exists_presents_iff hX hY').1 ⟨_, _, h⟩))

/-- **If `{X, Y}` is presented by a datum, so is `{X, Y'}`** for `Y = Y' ⊥ H^n`: the converse of
`exists_presents_of_frame`.  `Y'` has to be assumed nondegenerate, because `j` is not assumed
injective.  Unified: every local field. -/
theorem exists_presents_of_frame_symm (hY' : IsNondeg QY') {j : QY' →qᵢ QY} {n : ℕ}
    {e f : Fin n → Y} (hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f) {c : GGPData F}
    {i : ↥c.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY)} (h : Presents c QX QY i) :
    ∃ (c' : GGPData F) (i' : ↥c'.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY')), Presents c' QX QY' i' := by
  obtain ⟨hX, hY⟩ := h.isNondeg
  exact (exists_presents_iff hX hY').2 ((isOddPair_hyp_iff (hF.equivalent_hypForm_prod hY hY')).1
    ((exists_presents_iff hX hY).1 ⟨_, _, h⟩))

end Presents

end GSpinGGP
