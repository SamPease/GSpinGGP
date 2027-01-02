import GSpinGGP.Foundations.GSpin
import GSpinGGP.Foundations.HypFrame
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Cancellation
import TauCeti.LinearAlgebra.QuadraticForm.Representation
import TauCeti.LinearAlgebra.QuadraticForm.Complex
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.Witt.TotallyIsotropic
import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.SpecialOrthogonal

/-!
# Witt cancellation and Cartan–Dieudonné, from Tau Ceti

Two classical facts about quadratic forms over a field `K` with `2` invertible, derived from
their proofs in the Tau Ceti library (`TauCeti.equivalent_of_equivalent_prod`,
`TauCeti.QuadraticMap.exists_even_reflectionOrthogonal_list_prod_eq`):

* `witt_cancellation`: `U ⊥ X ≅ U ⊥ Y` implies `X ≅ Y`, for arbitrary (possibly degenerate)
  finite-dimensional forms (Lam, *Introduction to Quadratic Forms over Fields*, Ch. I §4).
  Tau Ceti proves it for a nondegenerate `U`; the general case follows by splitting off radicals.
* `cartan_dieudonne_even`: an element of `SO(Q)` is a product of pairs of reflections in
  anisotropic vectors (E. Artin, *Geometric Algebra*, Ch. III).

Also `isNondeg_iff_nondegenerate`: `IsNondeg` is Mathlib's `QuadraticMap.Nondegenerate`, and
`IsHypFrame.bform_ee`, `bform_fe`, …: the values of `b` on a hyperbolic frame.

* `IsHypFrame.equivalent_hypForm_prod`, `IsHypFrame.exists_isometryEquiv_extend`: a space with a
  hyperbolic frame of `n` pairs is the complement plus `H^n`, and an isometry of the complements
  extends to one which carries one frame to the other.
-/

noncomputable section

open QuadraticMap Module

namespace GSpinGGP

/-! ## Hyperbolic spaces -/

section Hyperbolic

variable {K : Type*} [Field K]

/-- Gram matrix of the hyperbolic space `H^n` of dimension `2n`: `b(e_i, e_j) = [i + j = 2n-1]`
(an orthogonal sum of `n` hyperbolic planes, written with an antidiagonal Gram matrix). -/
def hypMatrix (K : Type*) [Field K] (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) K :=
  fun i j => if (i : ℕ) + (j : ℕ) + 1 = 2 * n then 1 else 0

/-- The hyperbolic quadratic space `H^n` on `K^{2n}` (Lam Ch. I §3), `q(v) = vᵀ (hypMatrix n) v`. -/
def hypForm (K : Type*) [Field K] (n : ℕ) : QuadraticForm K (Fin (2 * n) → K) :=
  Matrix.toQuadraticForm' (hypMatrix K n)

namespace LeviAux

theorem hypForm_apply (n : ℕ) (v : Fin (2 * n) → K) :
    hypForm K n v = ∑ i, v i * v i.rev := by
  unfold hypForm Matrix.toQuadraticForm'
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply', dotProduct,
    Matrix.mulVec, hypMatrix]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  rw [Finset.sum_eq_single i.rev]
  · have h : (i : ℕ) + (i.rev : ℕ) + 1 = 2 * n := by simp [Fin.val_rev]; omega
    simp only [h, ↓reduceIte, one_mul]
  · intro j _ hj
    have h : ¬ ((i : ℕ) + (j : ℕ) + 1 = 2 * n) := by
      intro h; apply hj; ext; simp [Fin.val_rev]; omega
    simp only [h, ↓reduceIte, zero_mul, mul_zero]
  · simp

/-- The block permutation `Fin (2a) ⊕ Fin (2b) → Fin (2(a+b))`: the outer block carries `H^a`,
the middle block `H^b`. -/
def hypBlock (a b : ℕ) : Fin (2 * a) ⊕ Fin (2 * b) → Fin (2 * (a + b))
  | Sum.inl i => ⟨if (i : ℕ) < a then i else i + 2 * b, by split_ifs <;> omega⟩
  | Sum.inr j => ⟨a + j, by omega⟩

theorem hypBlock_injective (a b : ℕ) : Function.Injective (hypBlock a b) := by
  rintro (i | i) (j | j) h <;> simp only [hypBlock, Fin.mk.injEq] at h
  · congr 1; ext; split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · congr 1; ext; omega

def hypBlockEquiv (a b : ℕ) : Fin (2 * a) ⊕ Fin (2 * b) ≃ Fin (2 * (a + b)) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨hypBlock_injective a b, by simp; ring⟩)

theorem hypBlock_rev (a b : ℕ) (s : Fin (2 * a) ⊕ Fin (2 * b)) :
    (hypBlock a b s).rev = hypBlock a b (Sum.map Fin.rev Fin.rev s) := by
  rcases s with i | j
  · ext; simp only [hypBlock, Fin.val_rev, Sum.map_inl]; split_ifs <;> omega
  · ext; simp only [hypBlock, Fin.val_rev, Sum.map_inr]; omega

/-- `H^{a+b} ≅ H^a ⊥ H^b`. -/
def hypAddEquiv (a b : ℕ) :
    ((hypForm K a).prod (hypForm K b)).IsometryEquiv (hypForm K (a + b)) where
  toLinearEquiv := (LinearEquiv.sumArrowLequivProdArrow _ _ K K).symm.trans
    (LinearEquiv.funCongrLeft K K (hypBlockEquiv a b).symm)
  map_app' v := by
    obtain ⟨v₁, v₂⟩ := v
    rw [hypForm_apply]
    simp only [QuadraticMap.prod_apply, hypForm_apply]
    rw [← (hypBlockEquiv a b).sum_comp, Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
      simp [LinearMap.funLeft, hypBlockEquiv, hypBlock_rev, LinearEquiv.sumArrowLequivProdArrow,
        Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]

end LeviAux

end Hyperbolic

variable {K : Type*} [Field K] [Invertible (2 : K)]

theorem isNondeg_iff_nondegenerate {V : Type*} [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    IsNondeg Q ↔ Q.Nondegenerate :=
  QuadraticMap.nondegenerate_associated_iff (Q := Q)

/-- The bilinear form of `H^n` on the standard basis: `b(e_i, e_j) = [i + j + 1 = 2n]`. -/
theorem bform_hypForm_single (n : ℕ) (i j : Fin (2 * n)) :
    bform (hypForm K n) (Pi.single i 1) (Pi.single j 1) =
      if (i : ℕ) + (j : ℕ) + 1 = 2 * n then 1 else 0 := by
  have hT : (hypMatrix K n).transpose = hypMatrix K n := by
    ext a b; simp only [Matrix.transpose_apply, hypMatrix]; congr 1; apply propext; omega
  unfold hypForm Matrix.toQuadraticForm'
  dsimp only [bform, QuadraticMap.associated]
  rw [QuadraticMap.associated_left_inverse]
  · simp [Matrix.toLinearMap₂'_apply', Matrix.mulVec_single, hypMatrix]
  · intro x y
    simp only [Matrix.toLinearMap₂'_apply']
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hT]

/-- **Adding hyperbolic planes**: `Q ⊥ H^n` has a hyperbolic frame of `n` pairs with complement
`Q`. -/
theorem exists_isHypFrame_prod_hypForm {V : Type*}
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

/-- An isometric embedding of a nondegenerate space into a space of the same dimension is an
isometry. -/
theorem exists_isometryEquiv_of_finrank_eq {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [FiniteDimensional K V₁] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} (hQ₁ : IsNondeg Q₁) (j : Q₁ →qᵢ Q₂)
    (h : finrank K V₁ = finrank K V₂) : ∃ a : Q₁.IsometryEquiv Q₂, a.toIsometry = j := by
  have hi := injective_of_isNondeg j hQ₁
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h (f := j.toLinearMap)).1 hi
  exact ⟨{ LinearEquiv.ofBijective j.toLinearMap ⟨hi, hs⟩ with map_app' := j.map_app' }, rfl⟩

section Witt

/-- The `N`-component `n ↦ e(0, n).2` of an isometry `Z₁ ⊥ N₁ ≅ Z₂ ⊥ N₂` between orthogonal sums
with zero forms `Z₁, Z₂` is an isometry `N₁ → N₂`. -/
def sndIsometryOfZeroProd {A₁ A₂ N₁ N₂ : Type*}
    [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
    [AddCommGroup N₁] [Module K N₁] [AddCommGroup N₂] [Module K N₂]
    {Z₁ : QuadraticForm K A₁} {Z₂ : QuadraticForm K A₂} (hZ₁ : ∀ a, Z₁ a = 0)
    (hZ₂ : ∀ a, Z₂ a = 0) {Q₁ : QuadraticForm K N₁} {Q₂ : QuadraticForm K N₂}
    (e : (Z₁.prod Q₁).IsometryEquiv (Z₂.prod Q₂)) : Q₁.Isometry Q₂ where
  toLinearMap := LinearMap.snd K A₂ N₂ ∘ₗ (e : A₁ × N₁ →ₗ[K] A₂ × N₂) ∘ₗ LinearMap.inr K A₁ N₁
  map_app' n := by
    have := e.map_app (0, n)
    simp only [QuadraticMap.prod_apply, hZ₁, hZ₂, zero_add] at this
    simpa using this

omit [Invertible (2 : K)] in
/-- If `Z₁ ⊥ N₁ ≅ Z₂ ⊥ N₂` with `Z₁, Z₂` zero forms and `N₁, N₂` nondegenerate and
finite-dimensional, then `N₁ ≅ N₂`: the component `n ↦ e(0, n).2` is an isometry with trivial
kernel in both directions. -/
theorem equivalent_of_zero_prod_equivalent {A₁ A₂ N₁ N₂ : Type*}
    [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
    [AddCommGroup N₁] [Module K N₁] [FiniteDimensional K N₁]
    [AddCommGroup N₂] [Module K N₂] [FiniteDimensional K N₂]
    {Z₁ : QuadraticForm K A₁} {Z₂ : QuadraticForm K A₂} (hZ₁ : ∀ a, Z₁ a = 0)
    (hZ₂ : ∀ a, Z₂ a = 0) {Q₁ : QuadraticForm K N₁} {Q₂ : QuadraticForm K N₂}
    (h₁ : Q₁.Nondegenerate) (h₂ : Q₂.Nondegenerate)
    (e : (Z₁.prod Q₁).Equivalent (Z₂.prod Q₂)) : Q₁.Equivalent Q₂ := by
  obtain ⟨e⟩ := e
  set f := sndIsometryOfZeroProd hZ₁ hZ₂ e
  set g := sndIsometryOfZeroProd hZ₂ hZ₁ e.symm
  have hf : Function.Injective f :=
    Isometry.injective_of_radical_eq_bot f h₁.radical_eq_bot
  have hg : Function.Injective g :=
    Isometry.injective_of_radical_eq_bot g h₂.radical_eq_bot
  have hdim : finrank K N₁ = finrank K N₂ :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hf)
      (LinearMap.finrank_le_finrank_of_injective (f := g.toLinearMap) hg)
  exact ⟨{ LinearEquiv.ofInjectiveOfFinrankEq f.toLinearMap hf hdim with
    map_app' := f.map_app }⟩

/-- **Witt cancellation** for arbitrary finite-dimensional forms: `U ⊥ X ≅ U ⊥ Y ⇒ X ≅ Y`
(Lam, *Introduction to Quadratic Forms over Fields*, Ch. I §4). Splitting each form as the zero
form on its radical plus its nondegenerate quotient (`QuadraticMap.IsometryEquiv.prodRadicalLift`)
reduces it to the nondegenerate case `TauCeti.equivalent_of_equivalent_prod`. -/
theorem witt_cancellation {U X Y : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (QU : QuadraticForm K U) (QX : QuadraticForm K X) (QY : QuadraticForm K Y)
    (h : Nonempty ((QU.prod QX).IsometryEquiv (QU.prod QY))) :
    Nonempty (QX.IsometryEquiv QY) := by
  classical
  obtain ⟨e⟩ := h
  set QU' := QU.lift QU.radical le_rfl
  set QX' := QX.lift QX.radical le_rfl
  set QY' := QY.lift QY.radical le_rfl
  have hU' : QU'.Nondegenerate := nondegenerate_lift_radical QU
  have hX' : QX'.Nondegenerate := nondegenerate_lift_radical QX
  have hY' : QY'.Nondegenerate := nondegenerate_lift_radical QY
  let sU := IsometryEquiv.prodRadicalLift QU
  let sX := IsometryEquiv.prodRadicalLift QX
  let sY := IsometryEquiv.prodRadicalLift QY
  have key : (((0 : QuadraticForm K QU.radical).prod (0 : QuadraticForm K QX.radical)).prod
      (QU'.prod QX')).Equivalent
      (((0 : QuadraticForm K QU.radical).prod (0 : QuadraticForm K QY.radical)).prod
      (QU'.prod QY')) :=
    ⟨(IsometryEquiv.prodProdProdComm _ _ _ _).symm.trans ((sU.prod sX).trans
      (e.trans ((sU.prod sY).symm.trans (IsometryEquiv.prodProdProdComm _ _ _ _))))⟩
  have hUX : (QU'.prod QX').Equivalent (QU'.prod QY') :=
    equivalent_of_zero_prod_equivalent (by simp) (by simp) (hU'.prod hX') (hU'.prod hY') key
  obtain ⟨eXY⟩ := TauCeti.equivalent_of_equivalent_prod hU' hUX
  have hXdim := sX.toLinearEquiv.finrank_eq
  have hYdim := sY.toLinearEquiv.finrank_eq
  have hUXY := e.toLinearEquiv.finrank_eq
  have hq := eXY.toLinearEquiv.finrank_eq
  simp only [Module.finrank_prod] at hXdim hYdim hUXY
  have hr : finrank K QX.radical = finrank K QY.radical := by omega
  let r : QX.radical ≃ₗ[K] QY.radical := LinearEquiv.ofFinrankEq _ _ hr
  let z : (0 : QuadraticForm K QX.radical).IsometryEquiv (0 : QuadraticForm K QY.radical) :=
    { r with map_app' := fun _ => rfl }
  exact ⟨sX.symm.trans ((z.prod eXY).trans sY)⟩

end Witt

section WittDecomposition

open TauCeti

/-- `H¹ ≅ ⟨1, -1⟩`: `2 u₀ u₁ = (u₀ + u₁/2)² - (u₀ - u₁/2)²`. -/
def hypOneIso : (hypForm K 1).IsometryEquiv
    (presentedForm (⟨2, ![1, -1]⟩ : RegularFormPresentation K)) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (Matrix.toLin' !![1, (2 : K)⁻¹; 1, -(2 : K)⁻¹])
    (Matrix.toLin' !![(2 : K)⁻¹, (2 : K)⁻¹; 1, -1])
    (by
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
        ring)
    (by
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
        ring)
  map_app' u := by
    rw [presentedForm_apply, LeviAux.hypForm_apply]
    simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Fin.rev]
    field_simp
    ring

/-- Our hyperbolic space `Hᵐ` is Tau Ceti's presentation of `m` hyperbolic planes. -/
theorem hypForm_equivalent_hyperbolicPresentation (m : ℕ) :
    (hypForm K m).Equivalent (presentedForm (hyperbolicPresentation K m)) := by
  induction m with
  | zero =>
    have h₁ := (QuadraticForm.equivalent_zero_iff_finrank_eq_zero (hypForm K 0)).2 (by simp)
    have h₂ := (QuadraticForm.equivalent_zero_iff_finrank_eq_zero
      (presentedForm (hyperbolicPresentation K 0))).2
      (by
        have : IsEmpty (Fin (hyperbolicPresentation K 0).1) := by
          change IsEmpty (Fin 0); infer_instance
        exact Module.finrank_zero_of_subsingleton)
    exact h₁.trans h₂.symm
  | succ m ih =>
    have h : (hypForm K (m + 1)).Equivalent ((hypForm K 1).prod (hypForm K m)) := by
      rw [Nat.add_comm m 1]
      exact ⟨(LeviAux.hypAddEquiv 1 m).symm⟩
    obtain ⟨e⟩ := ih
    obtain ⟨h⟩ := h
    exact ⟨h.trans ((hypOneIso.prod e).trans
      (equivalent_presentedForm_append_prod (⟨2, ![1, -1]⟩ : RegularFormPresentation K)
        (hyperbolicPresentation K m)).some.symm)⟩

/-- For a nondegenerate form, `wittIndex` (the largest dimension of a totally isotropic
subspace) is Tau Ceti's Witt index of the isometry class. -/
theorem wittIndex_eq_regularFormClass_wittIndex {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    wittIndex Q = RegularFormClass.wittIndex (formClass Q hQ) := by
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · obtain ⟨W, -, hW, hdim⟩ :=
      QuadraticMap.IsTotallyIsotropic.exists_le_finrank_eq_wittIndex (W := ⊥) hQ
        (fun v hv => by simp_all)
    exact ⟨W, hW, hdim⟩
  · rintro n ⟨U, hU, rfl⟩
    exact QuadraticMap.IsTotallyIsotropic.finrank_le_wittIndex hQ hU

/-- **The Witt index of a hyperbolic frame with anisotropic complement** is the number of its
pairs (`IsHypFrame.maximal_isTotallyIsotropic_span_e` and Tau Ceti's
`QuadraticForm.finrank_eq_wittIndex_of_maximal`, Lam I.4.4). -/
theorem IsHypFrame.wittIndex_eq {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} {W : Submodule K V} {n : ℕ} {e f : Fin n → V} (hQ : IsNondeg Q)
    (hF : IsHypFrame Q W e f) (hW : (Q.restrict W).Anisotropic) : wittIndex Q = n := by
  have hQ' := (isNondeg_iff_nondegenerate Q).1 hQ
  have hli : LinearIndependent K e := hF.linearIndependent.comp Sum.inl Sum.inl_injective
  have hfin : finrank K (Submodule.span K (Set.range e)) = n := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  rw [wittIndex_eq_regularFormClass_wittIndex Q hQ', ← hfin]
  exact (QuadraticForm.finrank_eq_wittIndex_of_maximal Q hQ'
    (hF.maximal_isTotallyIsotropic_span_e hW)).symm

/-- **Witt decomposition** (Lam, *Introduction to Quadratic Forms over Fields*, Ch. I §4;
Thesis §5.1.4): a nondegenerate finite-dimensional quadratic space is `H^w ⊥ V_an` with `V_an`
anisotropic, where `w = wittIndex Q`. From Tau Ceti's
`QuadraticForm.exists_equivalent_hyperbolicPresentation_prod`. -/
theorem witt_decomposition {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : IsNondeg Q) :
    ∃ (k : ℕ) (Qa : QuadraticForm K (Fin k → K)), Qa.Anisotropic ∧
      Nonempty (Q.IsometryEquiv ((hypForm K (wittIndex Q)).prod Qa)) ∧
      finrank K V = 2 * wittIndex Q + k := by
  have hQ' := (isNondeg_iff_nondegenerate Q).1 hQ
  obtain ⟨p, hani, hdim, ⟨e⟩⟩ := QuadraticForm.exists_equivalent_hyperbolicPresentation_prod Q hQ'
  rw [← wittIndex_eq_regularFormClass_wittIndex Q hQ'] at hdim e
  obtain ⟨h⟩ := hypForm_equivalent_hyperbolicPresentation (K := K) (wittIndex Q)
  exact ⟨p.1, presentedForm p, hani, ⟨e.trans (h.symm.prod (QuadraticMap.IsometryEquiv.refl _))⟩, hdim⟩

end WittDecomposition

/-! ## Hyperbolic splitting along a totally isotropic subspace

`exists_hypSplit`: a nondegenerate space with a totally isotropic subspace `U` is `H^{dim U} ⊥ Q'`;
`exists_isometry_orthogonal_of_equivalent_hypForm_prod`: the factor `Q'` then embeds isometrically
orthogonally to `U`. -/

section HypSplit

variable {K : Type*} [Field K]

namespace LeviAux

section Nondeg

variable [Invertible (2 : K)]
variable {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

theorem bform_isometryEquiv {Q : QuadraticForm K X} {Q' : QuadraticForm K Y}
    (e : Q.IsometryEquiv Q') (x y : X) : bform Q' (e x) (e y) = bform Q x y := by
  simp only [bform, QuadraticMap.associated_apply]
  rw [← map_add, e.map_app, e.map_app, e.map_app]

theorem isNondeg_of_isometryEquiv {Q : QuadraticForm K X} {Q' : QuadraticForm K Y}
    (e : Q.IsometryEquiv Q') (hQ : IsNondeg Q) : IsNondeg Q' := by
  rw [isNondeg_iff] at hQ ⊢
  intro y hy
  have : e.symm y = 0 := hQ _ fun x => by
    rw [← bform_isometryEquiv e, e.apply_symm_apply]; exact hy _
  simpa using congrArg e this

theorem isNondeg_prod_right {Q₁ : QuadraticForm K X} {Q₂ : QuadraticForm K Y}
    (h : IsNondeg (Q₁.prod Q₂)) : IsNondeg Q₂ := by
  rw [isNondeg_iff] at h ⊢
  intro y hy
  have := h (0, y) fun z => by
    rw [bform_prod]
    simp [hy z.2]
  exact congrArg Prod.snd this

end Nondeg

/-- `(Q₁ ⊥ Q₂) ⊥ Q₃ ≅ Q₁ ⊥ (Q₂ ⊥ Q₃)`. -/
def prodAssocIso {X Y Z : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] (Q₁ : QuadraticForm K X) (Q₂ : QuadraticForm K Y)
    (Q₃ : QuadraticForm K Z) : ((Q₁.prod Q₂).prod Q₃).IsometryEquiv (Q₁.prod (Q₂.prod Q₃)) where
  toLinearEquiv := LinearEquiv.prodAssoc K X Y Z
  map_app' x := by simp [add_assoc]

/-- Coordinates `F^m × F^n ≅ F^{m+n}`. -/
def appendEquiv (m n : ℕ) : ((Fin m → K) × (Fin n → K)) ≃ₗ[K] (Fin (m + n) → K) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ K K).symm.trans
    (LinearEquiv.funCongrLeft K K finSumFinEquiv.symm)

/-- A form on `X` transported to coordinates along a linear equivalence. -/
def transportIso {X : Type*} [AddCommGroup X] [Module K X] {k : ℕ} (Q : QuadraticForm K X)
    (e : X ≃ₗ[K] (Fin k → K)) : Q.IsometryEquiv (Q.comp (e.symm : (Fin k → K) →ₗ[K] X)) where
  toLinearEquiv := e
  map_app' x := by simp

section Split

variable [Invertible (2 : K)]

open QuadraticMap

omit [Invertible (2 : K)] in
theorem equiv_assoc {X Y Z : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] (Q₁ : QuadraticForm K X) (Q₂ : QuadraticForm K Y)
    (Q₃ : QuadraticForm K Z) : ((Q₁.prod Q₂).prod Q₃).Equivalent (Q₁.prod (Q₂.prod Q₃)) :=
  ⟨prodAssocIso Q₁ Q₂ Q₃⟩

omit [Invertible (2 : K)] in
theorem equiv_comm {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (Q₁ : QuadraticForm K X) (Q₂ : QuadraticForm K Y) : (Q₁.prod Q₂).Equivalent (Q₂.prod Q₁) :=
  ⟨IsometryEquiv.prodComm Q₁ Q₂⟩

omit [Invertible (2 : K)] in
theorem equiv_prod {X Y X' Y' : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup X'] [Module K X'] [AddCommGroup Y'] [Module K Y']
    {Q₁ : QuadraticForm K X} {Q₂ : QuadraticForm K Y} {Q₁' : QuadraticForm K X'}
    {Q₂' : QuadraticForm K Y'} (h₁ : Q₁.Equivalent Q₁') (h₂ : Q₂.Equivalent Q₂') :
    (Q₁.prod Q₂).Equivalent (Q₁'.prod Q₂') :=
  h₁.prod h₂

omit [Invertible (2 : K)] in
theorem equiv_hypAdd (a b : ℕ) :
    (hypForm K (a + b)).Equivalent ((hypForm K a).prod (hypForm K b)) :=
  ⟨(hypAddEquiv a b).symm⟩

omit [Invertible (2 : K)] in
theorem finrank_le_wittIndex {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (U : Submodule K V) (hU : IsTotallyIsotropic Q U) :
    Module.finrank K U ≤ wittIndex Q := by
  refine le_csSup ⟨Module.finrank K V, ?_⟩ ⟨U, hU, rfl⟩
  rintro n ⟨U', -, rfl⟩
  exact Submodule.finrank_le U'

/-- **Hyperbolic splitting off a totally isotropic subspace** (Lam Ch. I §3–4; Thesis §5.1.2:
`V = (Z ⊕ Z') ⊥ Ṽ` with `Z ⊕ Z' ≅ H^{dim Z}`): a nondegenerate `Q` with a totally isotropic `U` is
`H^{dim U} ⊥ Q'` with `Q'` nondegenerate (in coordinates).  From the Witt decomposition. -/
theorem exists_hypSplit {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : IsNondeg Q) (U : Submodule K V) (hU : IsTotallyIsotropic Q U) :
    ∃ (k : ℕ) (Q' : QuadraticForm K (Fin k → K)), IsNondeg Q' ∧
      Q.Equivalent ((hypForm K (Module.finrank K U)).prod Q') := by
  obtain ⟨k₀, Qa, -, he, -⟩ := witt_decomposition Q hQ
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (finrank_le_wittIndex Q U hU)
  rw [hc] at he
  let E := appendEquiv (K := K) (2 * c) k₀
  let Q' : QuadraticForm K (Fin (2 * c + k₀) → K) :=
    ((hypForm K c).prod Qa).comp (E.symm : (Fin (2 * c + k₀) → K) →ₗ[K] _)
  have hQ' : ((hypForm K c).prod Qa).Equivalent Q' := ⟨transportIso _ E⟩
  have key : Q.Equivalent ((hypForm K (Module.finrank K U)).prod Q') :=
    (Equivalent.trans (Q₁ := Q) he (equiv_prod (equiv_hypAdd _ _) (Equivalent.refl _))).trans
      ((equiv_assoc _ _ _).trans (equiv_prod (Equivalent.refl _) hQ'))
  obtain ⟨e⟩ := key
  exact ⟨_, Q', isNondeg_prod_right (isNondeg_of_isometryEquiv e hQ), ⟨e⟩⟩

/-- If `W̃ ⊆ U^⊥` is a nondegenerate subspace of dimension `dim V - 2 dim U` and `U` is totally
isotropic, then `Q ≅ H^{dim U} ⊥ Q|_W̃`. -/
theorem equivalent_hypForm_prod_restrict {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) (hQ : IsNondeg Q) (U : Submodule K V)
    (hU : IsTotallyIsotropic Q U) (Wt : Submodule K V) (hWn : (Q.restrict Wt).Nondegenerate)
    (horth : ∀ w ∈ Wt, ∀ u ∈ U, polar Q w u = 0)
    (hdim : finrank K Wt + 2 * finrank K U = finrank K V) :
    Q.Equivalent ((hypForm K (finrank K U)).prod (Q.restrict Wt)) := by
  have hQn : Q.Nondegenerate := (isNondeg_iff_nondegenerate Q).mp hQ
  set R := LinearMap.BilinForm.orthogonal (polarBilin Q) Wt
  have hRn : (Q.restrict R).Nondegenerate := hQn.nondegenerate_restrict_orthogonal hWn
  have hUR : U ≤ R := fun u hu =>
    LinearMap.BilinForm.mem_orthogonal_iff.2 fun w hw => horth w hw u hu
  have hU'dim : finrank K (U.comap R.subtype) = finrank K U := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.mpr hUR]
  obtain ⟨k, Q'', -, ⟨e2⟩⟩ := exists_hypSplit (Q.restrict R)
    ((isNondeg_iff_nondegenerate _).mpr hRn) (U.comap R.subtype) fun u hu => hU _ hu
  rw [hU'dim] at e2
  have dR : finrank K R = finrank K V - finrank K Wt :=
    LinearMap.BilinForm.finrank_orthogonal (nondegenerate_polar_iff.mpr hQn) Wt
  have de2 := e2.toLinearEquiv.finrank_eq
  simp only [finrank_prod, finrank_fin_fun] at de2
  obtain rfl : k = 0 := by omega
  obtain rfl : Q'' = 0 := by ext x; rw [Subsingleton.elim x 0, map_zero, zero_apply]
  let e0 : ((hypForm K (finrank K U)).prod (0 : QuadraticForm K (Fin 0 → K))).IsometryEquiv
      (hypForm K (finrank K U)) :=
    { LinearEquiv.prodUnique with map_app' := fun p => by simp }
  exact (Equivalent.trans ⟨(IsometryEquiv.prodRestrictOrthogonal Q Wt hWn.isCompl_orthogonal).symm⟩
    (equiv_prod (.refl _) ⟨e2.trans e0⟩)).trans (equiv_comm _ _)

/-- **The anisotropic-side factor sits orthogonally to a totally isotropic subspace** (Lam Ch. I
§3–4; Thesis §5.1.2: `V = (Z ⊕ Z') ⊥ Ṽ` with `Ṽ ⊆ Z^⊥`): if `Q` is nondegenerate, `U` is totally
isotropic and `Q ≅ H^{dim U} ⊥ Q'`, then `Q'` embeds isometrically into `Q` with image orthogonal to
`U`.  Proof: a complement `W̃` of `U` in `U^⊥` is nondegenerate (`U^⊥⊥ = U`), so
`Q ≅ H^{dim U} ⊥ Q|_W̃` (`equivalent_hypForm_prod_restrict`), and Witt cancellation gives
`Q' ≅ W̃`. -/
theorem exists_isometry_orthogonal_of_equivalent_hypForm_prod {V X : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (Q : QuadraticForm K V) (hQ : IsNondeg Q) (U : Submodule K V) (hU : IsTotallyIsotropic Q U)
    (Q' : QuadraticForm K X) (e : Q.Equivalent ((hypForm K (finrank K U)).prod Q')) :
    ∃ j : Q' →qᵢ Q, ∀ x, ∀ z ∈ U, polar Q (j x) z = 0 := by
  have hQn : Q.Nondegenerate := (isNondeg_iff_nondegenerate Q).mp hQ
  have hBn : LinearMap.BilinForm.Nondegenerate (polarBilin Q) := nondegenerate_polar_iff.mpr hQn
  have hBr : LinearMap.BilinForm.IsRefl (polarBilin Q) := (isSymm_polarBilin Q).isRefl
  set P := LinearMap.BilinForm.orthogonal (polarBilin Q) U with hP
  have hUP : U ≤ P := QuadraticMap.IsTotallyIsotropic.le_orthogonal_polarBilin hU
  -- a complement `W̃` of `U` in `U^⊥`
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  set Wt := C ⊓ P with hWt
  have hsup : U ⊔ Wt = P := by
    rw [hWt, ← sup_inf_assoc_of_le C hUP, hC.sup_eq_top, top_inf_eq]
  have hinf : U ⊓ Wt = ⊥ := by
    rw [eq_bot_iff, ← hC.inf_eq_bot]
    exact inf_le_inf_left _ inf_le_left
  have hWtP : Wt ≤ P := inf_le_right
  have hWn : (Q.restrict Wt).Nondegenerate := by
    apply nondegenerate_polar_iff.mp
    rw [polarBilin_restrict]
    refine (polarBilin Q).nondegenerate_restrict_of_disjoint_orthogonal hBr ?_
    rw [Submodule.disjoint_def]
    intro w hw hwo
    have h2 : w ∈ LinearMap.BilinForm.orthogonal (polarBilin Q) P := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro p hp
      rw [← hsup] at hp
      obtain ⟨u, hu, w', hw', rfl⟩ := Submodule.mem_sup.mp hp
      rw [map_add, LinearMap.add_apply,
        LinearMap.BilinForm.mem_orthogonal_iff.mp hwo w' hw', add_zero]
      exact LinearMap.BilinForm.mem_orthogonal_iff.mp (hWtP hw) u hu
    rw [hP, LinearMap.BilinForm.orthogonal_orthogonal hBn hBr] at h2
    have h3 : w ∈ U ⊓ Wt := ⟨h2, hw⟩
    rwa [hinf, Submodule.mem_bot] at h3
  have dP : finrank K P = finrank K V - finrank K U := LinearMap.BilinForm.finrank_orthogonal hBn U
  have dsum := Submodule.finrank_sup_add_finrank_inf_eq U Wt
  rw [hsup, hinf, finrank_bot] at dsum
  have dUP := Submodule.finrank_mono hUP
  have dPV := Submodule.finrank_le P
  -- `H^{dim U} ⊥ Q' ≅ Q ≅ H^{dim U} ⊥ W̃`; cancel
  have e3 := e.symm.trans (equivalent_hypForm_prod_restrict Q hQ U hU Wt hWn
    (fun w hw u hu => (polar_comm Q w u).trans
      (LinearMap.BilinForm.mem_orthogonal_iff.mp (hWtP hw) u hu)) (by omega))
  obtain ⟨c⟩ := witt_cancellation _ _ _ e3
  let ιW : (Q.restrict Wt) →qᵢ Q := ⟨Wt.subtype, fun _ => rfl⟩
  refine ⟨ιW.comp c.toIsometry, fun x z hz => ?_⟩
  change polar Q ((c x : Wt) : V) z = 0
  rw [polar_comm]
  exact LinearMap.BilinForm.mem_orthogonal_iff.mp (hWtP (c x).property) z hz

end Split

end LeviAux

/-- **Hyperbolic splitting from an orthogonal isometric embedding** (converse of
`LeviAux.exists_isometry_orthogonal_of_equivalent_hypForm_prod`): if `Q` and `Q'` are
nondegenerate, `U ≤ V` is totally isotropic, and `j : Q' →qᵢ Q` has image orthogonal to `U` with
`finrank K X + 2 * finrank K U = finrank K V`, then `Q` is isometric to
`(hypForm K (finrank K U)).prod Q'`. -/
theorem equivalent_hypForm_prod_of_isometry_orthogonal [Invertible (2 : K)] {V X : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup X] [Module K X]
    (Q : QuadraticForm K V) (hQ : IsNondeg Q)
    (U : Submodule K V) (hU : IsTotallyIsotropic Q U)
    {Q' : QuadraticForm K X} (hQ' : IsNondeg Q')
    (j : Q' →qᵢ Q) (hj : ∀ x, ∀ z ∈ U, polar Q (j x) z = 0)
    (hdim : finrank K X + 2 * finrank K U = finrank K V) :
    Q.Equivalent ((hypForm K (finrank K U)).prod Q') := by
  let eWt : Q'.IsometryEquiv (Q.restrict (LinearMap.range j.toLinearMap)) :=
    { toLinearEquiv := LinearEquiv.ofInjective j.toLinearMap (injective_of_isNondeg j hQ')
      map_app' := fun x => j.map_app x }
  have dWt := eWt.toLinearEquiv.finrank_eq
  refine (LeviAux.equivalent_hypForm_prod_restrict Q hQ U hU _
    (eWt.nondegenerate_iff.mp ((isNondeg_iff_nondegenerate Q').mp hQ')) ?_ (by omega)).trans
    (LeviAux.equiv_prod (.refl _) ⟨eWt.symm⟩)
  rintro _ ⟨x, rfl⟩ u hu
  exact hj x u hu

end HypSplit

section CartanDieudonne

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The reflection `s_w(v) = v − q(w)⁻¹ polar(w, v) w` of `V` in the vector `w` (E. Artin,
*Geometric Algebra*, Ch. III §3, "symmetry"; with `polar(w, v) = 2 b(w, v)` this is the usual
`v − 2 b(v,w)/q(w) · w`).  For `q(w) = 0` the formula degenerates to the identity; it is only used
for anisotropic `w`. -/
def quadReflection (Q : QuadraticForm K V) (w : V) : V →ₗ[K] V :=
  LinearMap.id - (Q w)⁻¹ • (QuadraticMap.polarBilin Q w).smulRight w

omit [Invertible (2 : K)] in
theorem quadReflection_apply (Q : QuadraticForm K V) (w v : V) :
    quadReflection Q w v = v - (Q w)⁻¹ • QuadraticMap.polar Q w v • w := by
  simp [quadReflection, smul_smul]

omit [Invertible (2 : K)] in
/-- Tau Ceti's reflection in a vector of invertible norm is `quadReflection`. -/
theorem quadReflection_eq (Q : QuadraticForm K V) (v : V) [Invertible (Q v)] :
    ((TauCeti.QuadraticMap.reflection Q v : V ≃ₗ[K] V) : V →ₗ[K] V) = quadReflection Q v := by
  ext y
  simp [quadReflection, TauCeti.QuadraticMap.reflection_apply, invOf_eq_inv, smul_smul]

/-- A totally isotropic nondegenerate space is zero. -/
theorem eq_zero_of_isNondeg_of_forall_eq_zero {Q : QuadraticForm K V} (hQ : IsNondeg Q)
    (h : ∀ v, Q v = 0) (v : V) : v = 0 :=
  hQ.1 v fun w => by
    have h2 := polar_eq_two_mul_bform Q v w
    rw [QuadraticMap.polar, h, h, h, sub_zero, sub_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (Invertible.ne_zero 2)

/-- Every nonzero nondegenerate quadratic space over a field of characteristic `≠ 2` contains an
anisotropic vector. -/
theorem exists_anisotropic_of_isNondeg {Q : QuadraticForm K V} (hQ : IsNondeg Q) [Nontrivial V] :
    ∃ u : V, Q u ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨x, hx0⟩ := exists_ne (0 : V)
  exact hx0 (eq_zero_of_isNondeg_of_forall_eq_zero hQ h x)

omit [Invertible (2 : K)] in
theorem quadReflection_mem {Q : QuadraticForm K V} {p : Submodule K V} {u v : V} (hu : u ∈ p)
    (hv : v ∈ p) : quadReflection Q u v ∈ p := by
  rw [quadReflection_apply]
  exact p.sub_mem hv (p.smul_mem _ (p.smul_mem _ hu))

omit [Invertible (2 : K)] in
theorem quadReflection_isometry {Q : QuadraticForm K V} {u : V} (hQu : Q u ≠ 0) (v : V) :
    Q (quadReflection Q u v) = Q v := by
  have := invertibleOfNonzero hQu
  rw [← quadReflection_eq]
  exact TauCeti.QuadraticMap.reflection_mem_orthogonalGroup Q u v

omit [Invertible (2 : K)] in
theorem det_quadReflection [FiniteDimensional K V] {Q : QuadraticForm K V} {u : V} (hQu : Q u ≠ 0) :
    LinearMap.det (quadReflection Q u) = -1 := by
  have := invertibleOfNonzero hQu
  rw [← quadReflection_eq, ← LinearEquiv.coe_det, TauCeti.QuadraticMap.det_reflection]
  rfl

omit [Invertible (2 : K)] in
/-- `s_u` fixes the vectors `polar`-orthogonal to `u`. -/
theorem quadReflection_apply_of_polar_eq_zero (Q : QuadraticForm K V) {u x : V}
    (h : QuadraticMap.polar Q u x = 0) : quadReflection Q u x = x := by
  simp [quadReflection_apply, h]

omit [Invertible (2 : K)] in
/-- **A reflection is an involution**: `s_u (s_u v) = v` for anisotropic `u`. -/
theorem quadReflection_quadReflection (Q : QuadraticForm K V) {u : V} (hu : Q u ≠ 0) (v : V) :
    quadReflection Q u (quadReflection Q u v) = v := by
  let := invertibleOfNonzero hu
  rw [← quadReflection_eq]
  exact LinearEquiv.congr_fun (TauCeti.QuadraticMap.reflection_mul_self Q u) v

omit [Invertible (2 : K)] in
/-- `q(x - y) = -polar(x, y)` for isotropic `x`, `y`. -/
theorem quadForm_sub_of_isotropic (Q : QuadraticForm K V) {x y : V} (hx : Q x = 0)
    (hy : Q y = 0) : Q (x - y) = -QuadraticMap.polar Q x y := by
  have h : QuadraticMap.polar Q x (-y) = -QuadraticMap.polar Q x y :=
    QuadraticMap.polar_neg_right Q x y
  rw [QuadraticMap.polar, QuadraticMap.map_neg, ← sub_eq_add_neg, hx, hy] at h
  linear_combination h

omit [Invertible (2 : K)] in
/-- **The reflection in `x - y` swaps isotropic `x` and `y`** when `polar(x, y) ≠ 0` (Tau Ceti's
`reflection_sub_apply_eq_of_map_eq`). -/
theorem quadReflection_sub_apply_self (Q : QuadraticForm K V) {x y : V} (hx : Q x = 0)
    (hy : Q y = 0) (hxy : QuadraticMap.polar Q x y ≠ 0) : quadReflection Q (x - y) x = y := by
  let := invertibleOfNonzero (show Q (x - y) ≠ 0 by
    rw [quadForm_sub_of_isotropic Q hx hy]; exact neg_ne_zero.2 hxy)
  rw [← quadReflection_eq]
  exact TauCeti.QuadraticMap.reflection_sub_apply_eq_of_map_eq Q x y (hx.trans hy.symm)

omit [Invertible (2 : K)] in
/-- The reflection in `e − b f`, for a hyperbolic pair `e, f` and `b ≠ 0`, exchanges `e` with `b f`
and `f` with `b⁻¹ e`. -/
theorem quadReflection_hypPair {Q : QuadraticForm K V} {e f : V} (he : Q e = 0) (hf : Q f = 0)
    (hef : QuadraticMap.polar Q e f = 1) {b : K} (hb : b ≠ 0) :
    Q (e - b • f) = -b ∧ quadReflection Q (e - b • f) e = b • f ∧
      quadReflection Q (e - b • f) f = b⁻¹ • e := by
  have hf' : Q (b • f) = 0 := by rw [QuadraticMap.map_smul, hf, smul_zero]
  have hp : QuadraticMap.polar Q e (b • f) = b := by
    rw [QuadraticMap.polar_smul_right, hef, smul_eq_mul, mul_one]
  have hQ : Q (e - b • f) = -b := by rw [quadForm_sub_of_isotropic Q he hf', hp]
  have h1 := quadReflection_sub_apply_self Q he hf' (by rwa [hp])
  refine ⟨hQ, h1, ?_⟩
  have h2 := quadReflection_quadReflection Q (hQ ▸ neg_ne_zero.2 hb) e
  rwa [h1, map_smul, ← eq_inv_smul_iff₀ hb] at h2

/-- Group an even-length product into consecutive pairs. -/
theorem exists_pairs_prod {M W : Type*} [Monoid M] (f : W → M) :
    ∀ (l : List M), Even l.length → (∀ x ∈ l, ∃ w, f w = x) →
    ∃ m : List (W × W), 2 * m.length = l.length ∧ l.prod = (m.map fun p => f p.1 * f p.2).prod
  | [], _, _ => ⟨[], by simp⟩
  | [a], h, _ => by simp at h
  | a :: b :: t, h, hw => by
    obtain ⟨wa, rfl⟩ := hw a (by simp)
    obtain ⟨wb, rfl⟩ := hw b (by simp)
    obtain ⟨m, hl, hm⟩ := exists_pairs_prod f t (by simpa [Nat.even_add_one] using h)
      (fun x hx => hw x (by simp [hx]))
    exact ⟨(wa, wb) :: m, by simp [← hl, mul_add], by simp [hm, mul_assoc]⟩

/-- **Cartan–Dieudonné, `SO` form** (E. Artin, *Geometric Algebra*, Interscience 1957, Ch. III;
Lam, *Introduction to Quadratic Forms over Fields*, Ch. I §7): for a nondegenerate `Q`, every
isometry of determinant `1` is a product `σ = ∏ᵢ s_{uᵢ} s_{wᵢ}` of at most `dim V / 2` pairs of
reflections in anisotropic vectors. From Tau Ceti's even reflection factorization, grouped in
pairs. -/
theorem cartan_dieudonne_even [FiniteDimensional K V] (Q : QuadraticForm K V)
    (hQ : IsNondeg Q) (σ : V ≃ₗ[K] V) (hσ : ∀ v, Q (σ v) = Q v)
    (hdet : LinearMap.det (σ : V →ₗ[K] V) = 1) :
    ∃ l : List (V × V), (∀ p ∈ l, Q p.1 ≠ 0 ∧ Q p.2 ≠ 0) ∧ 2 * l.length ≤ finrank K V ∧
      (σ : V →ₗ[K] V) = (l.map fun p => quadReflection Q p.1 * quadReflection Q p.2).prod := by
  classical
  have hQ' : Q.Nondegenerate := (isNondeg_iff_nondegenerate Q).1 hQ
  have hS : σ ∈ TauCeti.QuadraticMap.specialOrthogonalGroup Q := by
    refine TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.2 ⟨fun v => hσ v, ?_⟩
    ext
    simpa [LinearEquiv.coe_det] using hdet
  obtain ⟨l, hl, hlen, heven, hprod⟩ :=
    TauCeti.QuadraticMap.exists_even_reflectionOrthogonal_list_prod_eq Q hQ' ⟨σ, hS⟩
  let φ : TauCeti.QuadraticMap.orthogonalGroup Q →* Module.End K V :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (Subgroup.subtype _)
  have hσφ : (σ : V →ₗ[K] V) = (l.map φ).prod := by
    rw [← map_list_prod, hprod]; rfl
  obtain ⟨m, hml, hm⟩ := exists_pairs_prod (fun w : {v : V // Q v ≠ 0} => quadReflection Q w)
    (l.map φ) (by simpa using heven) (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      obtain ⟨v, _, rfl⟩ := hl r hr
      exact ⟨⟨v, (isUnit_of_invertible (Q v)).ne_zero⟩, (quadReflection_eq Q v).symm⟩)
  refine ⟨m.map fun p => (p.1.1, p.2.1), ?_, ?_, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨p, -, rfl⟩
    exact ⟨p.1.2, p.2.2⟩
  · simpa [hml] using hlen
  · rw [hσφ, hm, List.map_map]
    rfl

end CartanDieudonne


section MatrixForm

/-! ### Quadratic forms of matrices

Round trip between a form `Q` on `R^n` and its Gram matrix `Q.toMatrix'`, through Mathlib's
`Matrix.toQuadraticForm'` (`x ↦ xᵀ M x`). -/

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {n : Type*} [Fintype n] [DecidableEq n]

/-- The form of the Gram matrix of `Q` is `Q`. -/
theorem _root_.QuadraticForm.toMatrix'_toQuadraticForm' (Q : QuadraticForm R (n → R)) :
    Q.toMatrix'.toQuadraticForm' = Q := by
  rw [Matrix.toQuadraticForm', QuadraticForm.toMatrix', Matrix.toLinearMap₂'_toMatrix',
    QuadraticMap.toQuadraticMap_associated]

/-- A quadratic form on `R^n` is determined by its Gram matrix. -/
theorem _root_.QuadraticForm.toMatrix'_injective :
    Function.Injective (QuadraticForm.toMatrix' : QuadraticForm R (n → R) → Matrix n n R) :=
  fun Q₁ Q₂ h => by
    rw [← QuadraticForm.toMatrix'_toQuadraticForm' Q₁, h, QuadraticForm.toMatrix'_toQuadraticForm']

/-- The Gram matrix of the form of a symmetric matrix is the matrix. -/
theorem _root_.Matrix.toMatrix'_toQuadraticForm' {N : Matrix n n R} (hN : N.IsSymm) :
    N.toQuadraticForm'.toMatrix' = N := by
  have hsym : ∀ x y : n → R, Matrix.toLinearMap₂' R N x y = Matrix.toLinearMap₂' R N y x := by
    intro x y
    rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hN.eq, dotProduct_comm]
  rw [Matrix.toQuadraticForm', QuadraticForm.toMatrix', QuadraticMap.associated_left_inverse R hsym]
  exact (LinearMap.toMatrix₂' R).apply_symm_apply N

end MatrixForm

section HyperbolicPair

/-! ### Hyperbolic pairs and `SO` of a hyperbolic plane -/

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- A nondegenerate form with an isotropic vector `f ≠ 0` has a hyperbolic pair `f, f'` (Tau Ceti's
`QuadraticMap.exists_isotropic_polar_eq_one_of_radical_eq_bot`). -/
theorem exists_hyperbolicPair_of_isotropic (hQ : IsNondeg Q) {f : V} (hf0 : f ≠ 0) (hf : Q f = 0) :
    ∃ f', Q f' = 0 ∧ QuadraticMap.polar Q f f' = 1 :=
  QuadraticMap.exists_isotropic_polar_eq_one_of_radical_eq_bot
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.1 ((isNondeg_iff_nondegenerate Q).1 hQ)) hf0 hf

omit [Invertible (2 : K)] in
/-- A hyperbolic pair is linearly independent. -/
theorem linearIndependent_hyperbolicPair {f f' : V} (hf : Q f = 0) (hf' : Q f' = 0)
    (hp : QuadraticMap.polar Q f f' = 1) : LinearIndependent K ![f, f'] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hff : QuadraticMap.polar Q f f = 0 := by rw [QuadraticMap.polar_self, hf, smul_zero]
  have hff' : QuadraticMap.polar Q f' f' = 0 := by rw [QuadraticMap.polar_self, hf', smul_zero]
  have hp' : QuadraticMap.polar Q f' f = 1 := by rw [QuadraticMap.polar_comm]; exact hp
  have h1 := congrArg (QuadraticMap.polar Q f) hab
  have h2 := congrArg (QuadraticMap.polar Q f') hab
  simp only [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hff, hp, hff', hp',
    smul_eq_mul, QuadraticMap.polar_zero_right] at h1 h2
  exact ⟨by simpa using h2, by simpa using h1⟩

/-- **`SO` of a hyperbolic plane is a split torus**: an isometry of determinant `1` of a plane with
hyperbolic pair `f, f'` scales `f` and `f'` by inverse scalars (Tau Ceti's
`TauCeti.hyperbolicTorus_surjective` is the coordinate version). -/
theorem exists_smul_of_isometry_det_one [FiniteDimensional K V] (hdim : Module.finrank K V = 2)
    {f f' : V} (hf : Q f = 0) (hf' : Q f' = 0) (hp : QuadraticMap.polar Q f f' = 1)
    (R : V →ₗ[K] V) (hR : ∀ v, Q (R v) = Q v) (hdet : LinearMap.det R = 1) :
    ∃ t : Kˣ, R f = ((t⁻¹ : Kˣ) : K) • f ∧ R f' = (t : K) • f' := by
  have hli := linearIndependent_hyperbolicPair hf hf' hp
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb0 : b 0 = f := by simp [b]
  have hb1 : b 1 = f' := by simp [b]
  -- coordinates of `R f`, `R f'`
  set a := b.repr (R f) 0; set c := b.repr (R f) 1
  set a' := b.repr (R f') 0; set d := b.repr (R f') 1
  have hRf : R f = a • f + c • f' := by
    have := b.sum_repr (R f)
    rw [Fin.sum_univ_two, hb0, hb1] at this
    exact this.symm
  have hRf' : R f' = a' • f + d • f' := by
    have := b.sum_repr (R f')
    rw [Fin.sum_univ_two, hb0, hb1] at this
    exact this.symm
  have hff : QuadraticMap.polar Q f f = 0 := by rw [QuadraticMap.polar_self, hf, smul_zero]
  have hff' : QuadraticMap.polar Q f' f' = 0 := by rw [QuadraticMap.polar_self, hf', smul_zero]
  have hp' : QuadraticMap.polar Q f' f = 1 := by rw [QuadraticMap.polar_comm]; exact hp
  -- `Q(a f + c f') = a c`
  have hQ2 : ∀ x y : K, Q (x • f + y • f') = x * y := fun x y => by
    have h := QuadraticMap.polar Q (x • f) (y • f')
    have hpol : QuadraticMap.polar Q (x • f) (y • f') =
        Q (x • f + y • f') - Q (x • f) - Q (y • f') := rfl
    rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hp, QuadraticMap.map_smul,
      QuadraticMap.map_smul, hf, hf'] at hpol
    simp only [smul_eq_mul, mul_one, mul_zero, sub_zero] at hpol
    linear_combination -hpol
  have e1 : a * c = 0 := by rw [← hQ2, ← hRf, hR, hf]
  have e2 : a' * d = 0 := by rw [← hQ2, ← hRf', hR, hf']
  have e3 : a * d + c * a' = 1 := by
    have hpR : QuadraticMap.polar Q (R f) (R f') = QuadraticMap.polar Q f f' := by
      simp only [QuadraticMap.polar, ← map_add, hR]
    rw [hRf, hRf', hp] at hpR
    simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hff, hff', hp, hp',
      smul_eq_mul] at hpR
    linear_combination hpR
  have e4 : a * d - c * a' = 1 := by
    rw [← hdet, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, hb0, hb1, a, c, a', d]
    ring
  have h2ne : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have had : a * d = 1 := mul_left_cancel₀ h2ne (by linear_combination e3 + e4)
  have hc : c = 0 := by
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one had
    exact (mul_eq_zero.1 e1).resolve_left ha
  have ha' : a' = 0 := by
    have hd : d ≠ 0 := right_ne_zero_of_mul_eq_one had
    exact (mul_eq_zero.1 e2).resolve_right hd
  refine ⟨Units.mk0 d (right_ne_zero_of_mul_eq_one had), ?_, ?_⟩
  · rw [hRf, hc, zero_smul, add_zero, Units.val_inv_eq_inv_val, Units.val_mk0,
      eq_inv_of_mul_eq_one_left had]
  · rw [hRf', ha', zero_smul, zero_add, Units.val_mk0]

omit [Invertible (2 : K)] in
/-- On a plane with hyperbolic pair `f, f'`, a map scaling `f, f'` by `t⁻¹, t` is
`v ↦ v + (t⁻¹ − 1) polar(f', v) f + (t − 1) polar(f, v) f'`. -/
theorem apply_eq_of_smul_hyperbolicPair [FiniteDimensional K V] (hdim : Module.finrank K V = 2)
    {f f' : V} (hf : Q f = 0) (hf' : Q f' = 0) (hp : QuadraticMap.polar Q f f' = 1)
    (R : V →ₗ[K] V) {t : Kˣ} (hRf : R f = ((t⁻¹ : Kˣ) : K) • f) (hRf' : R f' = (t : K) • f')
    (v : V) : R v = v + (((t⁻¹ : Kˣ) : K) - 1) • (QuadraticMap.polar Q f' v • f) +
      ((t : K) - 1) • (QuadraticMap.polar Q f v • f') := by
  have hli := linearIndependent_hyperbolicPair hf hf' hp
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb0 : b 0 = f := by simp [b]
  have hb1 : b 1 = f' := by simp [b]
  have hff : QuadraticMap.polar Q f f = 0 := by rw [QuadraticMap.polar_self, hf, smul_zero]
  have hff' : QuadraticMap.polar Q f' f' = 0 := by rw [QuadraticMap.polar_self, hf', smul_zero]
  have hp' : QuadraticMap.polar Q f' f = 1 := by rw [QuadraticMap.polar_comm]; exact hp
  let L : V →ₗ[K] V := LinearMap.id + (((t⁻¹ : Kˣ) : K) - 1) •
      ((QuadraticMap.polarBilin Q f').smulRight f) +
    ((t : K) - 1) • ((QuadraticMap.polarBilin Q f).smulRight f')
  have hL : R = L := b.ext fun i => by
    fin_cases i
    · simp [L, hb0, hRf, hff, hp']; module
    · simp [L, hb1, hRf', hff', hp]; module
  rw [hL]
  simp [L, smul_smul]

omit [Invertible (2 : K)] in
/-- **A hyperbolic pair in a nondegenerate plane** `W` over an algebraically closed field (Tau
Ceti's `QuadraticMap.exists_isotropic_pair_of_radical_eq_bot` for `Q|_W`, which is isotropic by
`QuadraticForm.not_anisotropic_of_isAlgClosed`). -/
theorem exists_hypPair_of_finrank_eq_two [IsAlgClosed K] {W : Submodule K V}
    (hW : Module.finrank K W = 2)
    (hnd : ∀ u ∈ W, (∀ u' ∈ W, QuadraticMap.polar Q u u' = 0) → u = 0) :
    ∃ e ∈ W, ∃ f ∈ W, Q e = 0 ∧ Q f = 0 ∧ QuadraticMap.polar Q e f = 1 := by
  have hrad : (Q.restrict W).radical = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    exact Subtype.ext (hnd u u.2 fun u' hu' => by
      simpa [LinearMap.domRestrict₁₂_apply] using LinearMap.congr_fun hu.2 ⟨u', hu'⟩)
  obtain ⟨x, y, -, hx, hy, hxy⟩ := QuadraticMap.exists_isotropic_pair_of_radical_eq_bot hrad
    (QuadraticForm.not_anisotropic_of_isAlgClosed _ hW.ge)
  exact ⟨x, x.2, y, y.2, hx, hy, hxy⟩

omit [Invertible (2 : K)] in
/-- A plane `W` with a hyperbolic pair `e, f` is spanned by it (`linearIndependent_hyperbolicPair`
for `Q|_W`). -/
theorem exists_eq_smul_add_smul_of_hypPair {W : Submodule K V} (hW : Module.finrank K W = 2)
    {e f : V} (he : e ∈ W) (hf : f ∈ W) (hQe : Q e = 0) (hQf : Q f = 0)
    (hef : QuadraticMap.polar Q e f = 1) {w : V} (hw : w ∈ W) :
    ∃ a b : K, w = a • e + b • f := by
  have hli := linearIndependent_hyperbolicPair (Q := Q.restrict W) (f := ⟨e, he⟩) (f' := ⟨f, hf⟩)
    hQe hQf hef
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hW])
  refine ⟨b.repr ⟨w, hw⟩ 0, b.repr ⟨w, hw⟩ 1, ?_⟩
  have hb0 : (b 0 : V) = e := by simp [b]
  have hb1 : (b 1 : V) = f := by simp [b]
  have h := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
  rw [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, hb0, hb1] at h
  exact h.symm

section HypPairPlane

variable {f f' : V}

open QuadraticMap

omit [Invertible (2 : K)] in
/-- On a plane with hyperbolic pair `f, f'`, `w = polar(w, f') f + polar(w, f) f'`. -/
theorem eq_polar_smul_add_of_hypPair (hdim : Module.finrank K V = 2) (hf : Q f = 0)
    (hf' : Q f' = 0) (hp : polar Q f f' = 1) (w : V) :
    w = polar Q w f' • f + polar Q w f • f' := by
  obtain ⟨a, b, hw⟩ := exists_eq_smul_add_smul_of_hypPair (Q := Q) (W := ⊤) (w := w)
    (by rwa [finrank_top]) Submodule.mem_top Submodule.mem_top hf hf' hp Submodule.mem_top
  subst hw
  have hff : polar Q f f = 0 := by rw [polar_self, hf, smul_zero]
  have hff' : polar Q f' f' = 0 := by rw [polar_self, hf', smul_zero]
  have hp' : polar Q f' f = 1 := by rw [polar_comm]; exact hp
  simp [polar_add_left, polar_smul_left, hff, hff', hp, hp']

omit [Invertible (2 : K)] in
/-- Two endomorphisms of a plane with hyperbolic pair `f, f'` agreeing on `f` and `f'` are
equal. -/
theorem ext_hypPair (hdim : Module.finrank K V = 2) (hf : Q f = 0) (hf' : Q f' = 0)
    (hp : polar Q f f' = 1) {φ φ' : V →ₗ[K] V} (h1 : φ f = φ' f) (h2 : φ f' = φ' f') :
    φ = φ' :=
  LinearMap.ext fun w => by
    rw [eq_polar_smul_add_of_hypPair hdim hf hf' hp w]
    simp only [map_add, map_smul, h1, h2]

end HypPairPlane

/-- **Isometries of determinant `1` of a hyperbolic plane `W ⊆ V` are diagonal**: if `σ` preserves
`Q` and `W ∋ e, f` (a hyperbolic pair), with `det σ|_W = 1`, then `σ e = c e` and `σ f = c⁻¹ f`
(`exists_smul_of_isometry_det_one` for `Q|_W`). -/
theorem exists_smul_of_det_restrict_eq_one {σ : Module.End K V} (hσ : ∀ v, Q (σ v) = Q v)
    {W : Submodule K V} (hW2 : Module.finrank K W = 2) (hW : ∀ w ∈ W, σ w ∈ W) {e f : V}
    (he : e ∈ W) (hf : f ∈ W) (hQe : Q e = 0) (hQf : Q f = 0) (hef : QuadraticMap.polar Q e f = 1)
    (hdet : LinearMap.det (σ.restrict hW) = 1) :
    ∃ c : Kˣ, σ e = (c : K) • e ∧ σ f = ((c⁻¹ : Kˣ) : K) • f := by
  have : FiniteDimensional K W := Module.finite_of_finrank_eq_succ hW2
  obtain ⟨t, h1, h2⟩ := exists_smul_of_isometry_det_one (Q := Q.restrict W) hW2
    (f := ⟨e, he⟩) (f' := ⟨f, hf⟩) hQe hQf hef (σ.restrict hW) (fun v => hσ v) hdet
  exact ⟨t⁻¹, by simpa using congrArg Subtype.val h1, by simpa using congrArg Subtype.val h2⟩

end HyperbolicPair

/-- `A.toQuadraticForm' (P v) = (Pᵀ A P).toQuadraticForm' v` (pointwise
`QuadraticForm.toMatrix'_comp`). -/
theorem _root_.Matrix.toQuadraticForm'_mulVec {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (A P : Matrix n n R) (v : n → R) :
    A.toQuadraticForm' (P.mulVec v) = (P.transpose * A * P).toQuadraticForm' v := by
  rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v P.transpose, Matrix.vecMul_transpose]

section GramSum

variable {K : Type*} [Field K] [Invertible (2 : K)] {U : Type*} [AddCommGroup U] [Module K U]
  {Q : QuadraticForm K U}

/-- Two families with the same Gram matrix for the polar forms have the same values of the
quadratic forms on combinations. -/
theorem quadForm_sum_eq_of_polar_eq {U' : Type*} [AddCommGroup U']
    [Module K U'] {Q' : QuadraticForm K U'} {ι : Type*} [Fintype ι] {f : ι → U} {g : ι → U'}
    (h : ∀ i j, QuadraticMap.polar Q (f i) (f j) = QuadraticMap.polar Q' (g i) (g j))
    (c : ι → K) : Q (∑ i, c i • f i) = Q' (∑ i, c i • g i) := by
  have key : QuadraticMap.polar Q (∑ i, c i • f i) (∑ i, c i • f i) =
      QuadraticMap.polar Q' (∑ i, c i • g i) (∑ i, c i • g i) := by
    simp only [← QuadraticMap.polarBilin_apply_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply]
    simp only [QuadraticMap.polarBilin_apply_apply, h]
  rw [QuadraticMap.polar_self, QuadraticMap.polar_self, two_nsmul, two_nsmul] at key
  have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
  have : (2 : K) * Q (∑ i, c i • f i) = 2 * Q' (∑ i, c i • g i) := by
    rw [two_mul, two_mul]; exact key
  exact mul_left_cancel₀ h2 this

end GramSum

/-! ## Scaling a quadratic form -/

section Scale

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]

theorem bform_smul (c : K) (Q : QuadraticForm K V) (x y : V) :
    bform (c • Q) x y = c * bform Q x y := by
  unfold bform; rw [map_smul]; rfl

theorem isNondeg_smul {c : K} (hc : c ≠ 0) {Q : QuadraticForm K V} (hQ : IsNondeg Q) :
    IsNondeg (c • Q) := by
  rw [isNondeg_iff] at hQ ⊢
  intro x hx
  exact hQ x fun y => by
    have := hx y
    rw [bform_smul] at this
    exact (mul_eq_zero.1 this).resolve_left hc

omit [Invertible (2 : K)] in
theorem wittIndex_smul {c : K} (hc : c ≠ 0) (Q : QuadraticForm K V) :
    wittIndex (c • Q) = wittIndex Q := by
  unfold wittIndex IsTotallyIsotropic
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]

omit [Invertible (2 : K)] in
theorem isSplitQF_smul {c : K} (hc : c ≠ 0) {Q : QuadraticForm K V} (hQ : IsSplitQF Q) :
    IsSplitQF (c • Q) := by
  unfold IsSplitQF at hQ ⊢
  rwa [wittIndex_smul hc]

/-- The basis `(e)` of the line `K e`. -/
def lineBasis {e : V} (he : e ≠ 0) : Basis (Fin 1) K (K ∙ e) :=
  (Basis.singleton (Fin 1) K).map (LinearEquiv.toSpanNonzeroSingleton K V e he)

end Scale

section IsometryEquivHelpers

variable {K : Type*} [Field K]
variable {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- Restriction of an isometry equivalence `e : Q₁ ≃qᵢ Q₂` to a submodule `S` and its image
`S.map e`. -/
def _root_.QuadraticMap.IsometryEquiv.submoduleMap {Q₁ : QuadraticForm K X}
    {Q₂ : QuadraticForm K Y} (e : Q₁.IsometryEquiv Q₂) (S : Submodule K X) :
    (Q₁.comp S.subtype).IsometryEquiv
      (Q₂.comp (S.map (e.toLinearEquiv : X →ₗ[K] Y)).subtype) where
  toLinearEquiv := e.toLinearEquiv.submoduleMap S
  map_app' v := e.map_app v.val

/-- Induced isometry of `Q₁` pulled back along an injective isometric embedding `j : Q₁ →qᵢ Q₂`
from an isometry `ψ : Q₂ ≃qᵢ Q₂` preserving `range j` in both directions. -/
def _root_.QuadraticMap.IsometryEquiv.ofInjectiveIsometry {Q₁ : QuadraticForm K X}
    {Q₂ : QuadraticForm K Y} (j : Q₁ →qᵢ Q₂) (hj : Function.Injective j)
    (ψ : Q₂.IsometryEquiv Q₂)
    (hfwd : ∀ u : X, ψ (j u) ∈ LinearMap.range j.toLinearMap)
    (hbwd : ∀ u : X, ψ.symm (j u) ∈ LinearMap.range j.toLinearMap) :
    Q₁.IsometryEquiv Q₁ :=
  let eJ : X ≃ₗ[K] LinearMap.range j.toLinearMap := LinearEquiv.ofInjective j.toLinearMap hj
  let hmap : (LinearMap.range j.toLinearMap).map (ψ.toLinearEquiv : Y →ₗ[K] Y) =
      LinearMap.range j.toLinearMap := by
    ext y
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact hfwd u
    · rintro ⟨u, rfl⟩
      exact ⟨ψ.symm (j u), hbwd u, ψ.apply_symm_apply (j u)⟩
  let eR : LinearMap.range j.toLinearMap ≃ₗ[K] LinearMap.range j.toLinearMap :=
    (ψ.toLinearEquiv.submoduleMap (LinearMap.range j.toLinearMap)).trans (LinearEquiv.ofEq _ _ hmap)
  { toLinearEquiv := (eJ.trans eR).trans eJ.symm
    map_app' := fun u => by
      have h1 : j (((eJ.trans eR).trans eJ.symm) u) = ψ (j u) :=
        congrArg Subtype.val (eJ.apply_symm_apply (eR (eJ u)))
      change Q₁ (((eJ.trans eR).trans eJ.symm) u) = Q₁ u
      rw [← j.map_app, h1, ψ.map_app, j.map_app] }

theorem _root_.QuadraticMap.IsometryEquiv.apply_ofInjectiveIsometry {Q₁ : QuadraticForm K X}
    {Q₂ : QuadraticForm K Y} (j : Q₁ →qᵢ Q₂) (hj : Function.Injective j)
    (ψ : Q₂.IsometryEquiv Q₂)
    (hfwd : ∀ u : X, ψ (j u) ∈ LinearMap.range j.toLinearMap)
    (hbwd : ∀ u : X, ψ.symm (j u) ∈ LinearMap.range j.toLinearMap) (u : X) :
    j (QuadraticMap.IsometryEquiv.ofInjectiveIsometry j hj ψ hfwd hbwd u) = ψ (j u) := by
  let eJ : X ≃ₗ[K] LinearMap.range j.toLinearMap := LinearEquiv.ofInjective j.toLinearMap hj
  exact congrArg Subtype.val (eJ.apply_symm_apply _)

end IsometryEquivHelpers

/-! ## The values of `b` on a hyperbolic frame -/

namespace IsHypFrame

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} {W : Submodule K V} {n : ℕ} {e f : Fin n → V} (hF : IsHypFrame Q W e f)

include hF

theorem bform_ee (i j : Fin n) : bform Q (e i) (e j) = 0 := by
  have := hF.polar_ee i j
  rw [polar_eq_two_mul_bform] at this
  exact (mul_eq_zero.1 this).resolve_left (Invertible.ne_zero 2)

theorem bform_ff (i j : Fin n) : bform Q (f i) (f j) = 0 := hF.symm.bform_ee i j

theorem bform_fe (i j : Fin n) : bform Q (f i) (e j) = if j = i then ⅟2 else 0 := by
  have := hF.polar_fe i j
  rw [polar_eq_two_mul_bform] at this
  rw [← invOf_mul_cancel_left (2 : K) (bform Q (f i) (e j)), this]
  split_ifs <;> simp

theorem bform_e_mem {w : V} (hw : w ∈ W) (i : Fin n) : bform Q (e i) w = 0 := by
  have := ((hF.mem_iff w).1 hw i).1
  rw [polar_eq_two_mul_bform, bform_comm] at this
  exact (mul_eq_zero.1 this).resolve_left (Invertible.ne_zero 2)

theorem bform_f_mem {w : V} (hw : w ∈ W) (i : Fin n) : bform Q (f i) w = 0 :=
  hF.symm.bform_e_mem hw i

end IsHypFrame

/-! ## Frames with a given complement: nondegeneracy and isometries -/

namespace IsHypFrame

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V V' V₂ V₂' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₂'] [Module K V₂']
  {Q : QuadraticForm K V} {Q' : QuadraticForm K V'} {Q₂ : QuadraticForm K V₂}
  {Q₂' : QuadraticForm K V₂'} {j : Q' →qᵢ Q} {j₂ : Q₂' →qᵢ Q₂} {n : ℕ} {e f : Fin n → V}
  {e₂ f₂ : Fin n → V₂}

/-- The space of a hyperbolic frame is nondegenerate if the complement is. -/
theorem isNondeg (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f) (hQ' : IsNondeg Q') :
    IsNondeg Q := by
  refine (isNondeg_iff Q).2 fun x hx => ?_
  have hp : ∀ y, polar Q x y = 0 := fun y => by rw [polar_eq_two_mul_bform, hx, mul_zero]
  obtain ⟨y, rfl⟩ := (hF.mem_iff x).2 fun i => ⟨hp _, hp _⟩
  change j y = 0
  rw [(isNondeg_iff Q').1 hQ' y fun z => by rw [← bform_isometry j]; exact hx _]
  exact map_zero j

/-- `V ≅ H^n ⊥ Ṽ` for a hyperbolic frame of `n` pairs with complement `Ṽ`. -/
theorem equivalent_hypForm_prod [FiniteDimensional K V]
    (hQ : IsNondeg Q) (hQ' : IsNondeg Q')
    (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f) :
    Q.Equivalent ((hypForm K n).prod Q') := by
  have := FiniteDimensional.of_injective j.toLinearMap (injective_of_isNondeg j hQ')
  have hn : finrank K ↥(Submodule.span K (Set.range e)) = n := by
    rw [finrank_span_eq_card hF.linearIndependent_e, Fintype.card_fin]
  have h := equivalent_hypForm_prod_of_isometry_orthogonal Q hQ _ hF.isTotallyIsotropic_span_e hQ' j
    (fun x z hz => (Submodule.span_le (p := LinearMap.ker (polarBilin Q (j x)))).2
      (Set.range_subset_iff.2 (hF.polar_map_e x)) hz)
    (by rw [hn, ← hF.finrank_add,
      LinearMap.finrank_range_of_inj (injective_of_isNondeg j hQ')])
  rwa [hn] at h

/-- `(y, a, b) ↦ j y + ∑ aᵢ eᵢ + ∑ bᵢ fᵢ`. -/
private def frameMap (j : Q' →qᵢ Q) (e f : Fin n → V) : V' × (Fin n → K) × (Fin n → K) →ₗ[K] V :=
  j.toLinearMap.coprod ((Fintype.linearCombination K e).coprod (Fintype.linearCombination K f))

omit [Invertible (2 : K)] in
private theorem frameMap_apply (y : V') (a b : Fin n → K) :
    frameMap j e f (y, a, b) = j y + (∑ i, a i • e i + ∑ i, b i • f i) := rfl

omit [Invertible (2 : K)] in
private theorem polar_frameMap_e (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f)
    (y : V') (a b : Fin n → K) (i : Fin n) : polar Q (frameMap j e f (y, a, b)) (e i) = b i := by
  rw [frameMap_apply, polar_add_left, hF.polar_map_e, zero_add, ← Finset.sum_add_distrib,
    hF.polar_sum_e]

omit [Invertible (2 : K)] in
private theorem polar_frameMap_f (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f)
    (y : V') (a b : Fin n → K) (i : Fin n) : polar Q (frameMap j e f (y, a, b)) (f i) = a i := by
  rw [frameMap_apply, polar_add_left, hF.polar_map_f, zero_add, ← Finset.sum_add_distrib,
    hF.polar_sum_f]

private theorem frameMap_bijective (hQ' : IsNondeg Q')
    (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f) :
    Function.Bijective (frameMap j e f) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨y, a, b⟩ h
    have ha : a = 0 := funext fun i => by
      rw [← hF.polar_frameMap_f y a b i, h]; simp
    have hb : b = 0 := funext fun i => by
      rw [← hF.polar_frameMap_e y a b i, h]; simp
    subst ha hb
    have hy : j y = 0 := by simpa [frameMap_apply] using h
    rw [injective_of_isNondeg j hQ' (hy.trans (map_zero j).symm)]
    rfl
  · intro v
    obtain ⟨y, hy⟩ := hF.proj_mem v
    refine ⟨(y, fun i => polar Q v (f i), fun i => polar Q v (e i)), ?_⟩
    have hy' : j y = v - frameSum Q e f v := hy
    rw [frameMap_apply, ← Finset.sum_add_distrib, hy']
    exact sub_add_cancel _ _

/-- `Q(j y + ∑ aᵢ eᵢ + ∑ bᵢ fᵢ) = Q'(y) + ∑ aᵢ bᵢ`. -/
private theorem apply_frameMap (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f) (y : V')
    (a b : Fin n → K) : Q (frameMap j e f (y, a, b)) = Q' y + ∑ i, a i * b i := by
  refine mul_left_cancel₀ (Invertible.ne_zero (2 : K)) ?_
  have h1 : ∀ v, 2 * Q v = polar Q v v := fun v => by
    rw [polar_self, nsmul_eq_mul, Nat.cast_ofNat]
  have h2 : ∀ x : V, polar Q x (frameMap j e f (y, a, b)) =
      polar Q x (j y) + (∑ i, a i * polar Q x (e i) + ∑ i, b i * polar Q x (f i)) := fun x => by
    rw [frameMap_apply, polar_add_right, polar_add_right]
    simp only [← polarBilin_apply_apply, map_sum, map_smul, smul_eq_mul]
  have h3 : polar Q (frameMap j e f (y, a, b)) (j y) = 2 * Q' y := by
    rw [polar_comm, h2, ← j.map_app, h1 (j y)]
    simp [hF.polar_map_e, hF.polar_map_f]
  rw [h1, h2, h3]
  simp only [hF.polar_frameMap_e, hF.polar_frameMap_f]
  rw [mul_add, two_mul (∑ i, a i * b i)]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **An isometry of the complements extends to an isometry carrying one frame to the other.**
(`exists_isometryEquiv` is the case of two frames in one space, without control of the
complements.) -/
theorem exists_isometryEquiv_extend (hQ' : IsNondeg Q')
    (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f)
    (hF₂ : IsHypFrame Q₂ (LinearMap.range j₂.toLinearMap) e₂ f₂) (β : Q'.IsometryEquiv Q₂') :
    ∃ γ : Q.IsometryEquiv Q₂, (∀ y, γ (j y) = j₂ (β y)) ∧ (∀ i, γ (e i) = e₂ i) ∧
      ∀ i, γ (f i) = f₂ i := by
  have hQ₂' := LeviAux.isNondeg_of_isometryEquiv β hQ'
  let E := LinearEquiv.ofBijective _ (hF.frameMap_bijective hQ')
  let E₂ := LinearEquiv.ofBijective _ (hF₂.frameMap_bijective hQ₂')
  let L : V ≃ₗ[K] V₂ := E.symm.trans ((β.toLinearEquiv.prodCongr (.refl K _)).trans E₂)
  have hL : ∀ y a b, L (frameMap j e f (y, a, b)) = frameMap j₂ e₂ f₂ (β y, a, b) := fun y a b => by
    change E₂ ((β.toLinearEquiv.prodCongr (.refl K _)) (E.symm (E (y, a, b)))) = _
    rw [E.symm_apply_apply]
    rfl
  refine ⟨⟨L, fun v => ?_⟩, fun y => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨⟨y, a, b⟩, rfl⟩ := (hF.frameMap_bijective hQ').2 v
    change Q₂ (L _) = _
    rw [hL, hF₂.apply_frameMap, hF.apply_frameMap, β.map_app]
  · have h := hL y 0 0
    change L _ = _
    simpa [frameMap_apply] using h
  · have h := hL 0 (Pi.single i 1) 0
    change L _ = _
    simpa [frameMap_apply, Pi.single_apply, ite_smul] using h
  · have h := hL 0 0 (Pi.single i 1)
    change L _ = _
    simpa [frameMap_apply, Pi.single_apply, ite_smul] using h

end IsHypFrame

end GSpinGGP
