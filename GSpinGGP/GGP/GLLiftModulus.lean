/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.HaarCoordinates
import GSpinGGP.GGP.FlagUnipExp
import GSpinGGP.GGP.GLLift
import GSpinGGP.GGP.LeviModulus

/-!
# The modulus of the stabilizer of a totally isotropic space on its unipotent radical

Let `e, f` be a hyperbolic frame of the nondegenerate space `(V, Q)` with complement `W`,
`Z' = ⟨eᵢ⟩`, `Z'' = ⟨fᵢ⟩`, `n = dim Z'`.

* `IsHypFrame.exists_flag_splitting`: a flag with at most one step and top `Z'`, split by a basis
  with weights `1, 0, −1` on `Z', W, Z''`.
* `mulEquivHaarChar_conjFlagUnip`: over a local field, conjugation by `p` in the stabilizer of an
  isotropic flag multiplies the Haar measure of the unipotent radical by `|det Ad(p)|`.
* `mulEquivHaarChar_conjFlagUnip_eq`: for the stabilizer `P` of `Z'` this is
  `|det g|^{dim W + n − 1}`, `g` the component of `p` in `GL(Z')`: the Lie algebra of the radical is
  `(Z' ⊗ W) ⊕ ⋀² Z'`.
* `modularCharacter_eq_mul_conjFlagUnip`: the modular character of a closed group `D` between the
  unipotent radical and the stabilizer.

The algebra holds over any field with `2` invertible, the rest over every local field, so in the
non-archimedean, real and complex cases alike, and for the empty frame.
-/

noncomputable section

open CliffordAlgebra Module QuadraticMap MeasureTheory MeasureTheory.Measure Topology

namespace GSpinGGP

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace IsHypFrame

section Algebra

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
  {W : Submodule K V} {n : ℕ} {e f : Fin n → V}

/-- The basis of `V` made of a basis of `W` and the frame. -/
def frameBasis (hF : IsHypFrame Q W e f) :
    Basis (Fin (finrank K W) ⊕ (Fin n ⊕ Fin n)) K V :=
  ((finBasis K W).prod (Basis.span hF.linearIndependent)).map
    (Submodule.prodEquivOfIsCompl _ _ hF.isCompl)

/-- The weights `0, 1, −1` on `W, Z', Z''`. -/
def frameWt (k n : ℕ) : Fin k ⊕ (Fin n ⊕ Fin n) → ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => -1)

omit [Invertible (2 : K)] in
theorem frameBasis_inl (hF : IsHypFrame Q W e f) (i) :
    hF.frameBasis (Sum.inl i) = finBasis K W i := by simp [frameBasis]

omit [Invertible (2 : K)] in
theorem frameBasis_inr (hF : IsHypFrame Q W e f) (i) :
    hF.frameBasis (Sum.inr i) = Sum.elim e f i := by simp [frameBasis, Basis.span_apply]

omit [Invertible (2 : K)] in
private theorem wtSpan_one (hF : IsHypFrame Q W e f) :
    wtSpan hF.frameBasis (frameWt _ n) 1 = Submodule.span K (Set.range e) := by
  rw [wtSpan]; congr 1; ext v
  simp [frameWt, frameBasis_inr]

omit [Invertible (2 : K)] in
private theorem wtSpan_neg_one (hF : IsHypFrame Q W e f) :
    wtSpan hF.frameBasis (frameWt _ n) (-1) = Submodule.span K (Set.range f) := by
  rw [wtSpan]; congr 1; ext v
  simp [frameWt, frameBasis_inr]

omit [Invertible (2 : K)] in
private theorem wtSpan_zero (hF : IsHypFrame Q W e f) :
    wtSpan hF.frameBasis (frameWt _ n) 0 = W := by
  have h : hF.frameBasis '' {j | frameWt (finrank K W) n j = 0} =
      W.subtype '' Set.range (finBasis K W) := by
    ext v
    simp [frameWt, frameBasis_inl]
  rw [wtSpan, h, Submodule.span_image, (finBasis K W).span_eq, Submodule.map_top,
    Submodule.range_subtype]

private theorem isWtGrading (hF : IsHypFrame Q W e f) :
    IsWtGrading Q hF.frameBasis (frameWt _ n) (min n 1) where
  orth i j h := by
    have hW : ∀ k l, polar Q (finBasis K W k : V) (Sum.elim e f l) = 0 := fun k l => by
      have := (hF.mem_iff _).1 (finBasis K W k).2
      rcases l with l | l
      exacts [(this l).1, (this l).2]
    suffices polar Q (hF.frameBasis i) (hF.frameBasis j) = 0 by
      rw [polar_eq_two_mul_bform] at this
      exact (mul_eq_zero.1 this).resolve_left (Invertible.ne_zero 2)
    rcases i with i | i <;> rcases j with j | j
    · exact absurd (by simp [frameWt]) h
    · rw [frameBasis_inl, frameBasis_inr, hW]
    · rw [frameBasis_inl, frameBasis_inr, polar_comm, hW]
    · rw [frameBasis_inr, frameBasis_inr]
      rcases i with i | i <;> rcases j with j | j
      · exact hF.polar_ee i j
      · exact absurd (by simp [frameWt]) h
      · exact absurd (by simp [frameWt]) h
      · exact hF.polar_ff i j
  sum_wt := by simp [frameWt, Fintype.sum_sum_type]
  wt_le j := by
    rcases j with j | j | j
    · simp [frameWt]
    · have := j.pos
      simp only [frameWt, Sum.elim_inr, Sum.elim_inl]; omega
    · simp only [frameWt, Sum.elim_inr]; omega
  exists_wt_eq w h1 h2 := by
    refine ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), ?_⟩
    simp only [frameWt, Sum.elim_inr, Sum.elim_inl]; omega

/-- **A flag with at most one step and top `Z'`, with the splitting `frameBasis`, `frameWt`**: the
flag `0 ⊂ Z'` for a nonempty frame, the trivial flag for the empty one.
Unified: any field with `2` invertible. -/
theorem exists_flag_splitting (hQ : IsNondeg Q) (hF : IsHypFrame Q W e f) :
    ∃ FL : IsotropicFlag Q, FL.len = min n 1 ∧ FL.top = Submodule.span K (Set.range e) ∧
      IsFlagSplitting FL hF.frameBasis (frameWt _ n) := by
  refine ⟨hF.isWtGrading.flag hQ, rfl, ?_, hF.isWtGrading.isFlagSplitting_flag hQ⟩
  rw [IsotropicFlag.top, IsWtGrading.flag_sub, ← hF.wtSpan_one, wtSpan]
  congr 2
  ext j
  have := hF.isWtGrading.wt_le j
  change ((min n 1 : ℕ) : ℤ) + 1 - ((min n 1 : ℕ) : ℤ) ≤ frameWt _ n j ↔ frameWt _ n j = 1
  omega

/-- The complement `W` of a frame is nondegenerate. -/
theorem isNondeg_comp_subtype (hQ : IsNondeg Q) (hF : IsHypFrame Q W e f) :
    IsNondeg (Q.comp W.subtype) := by
  have := isNondeg_comp_wtSpan_zero hQ hF.isWtGrading.orth
  rwa [hF.wtSpan_zero] at this

/-- An element of `GSpin(V)` preserving `Z'` and `Z''` is in the Levi subgroup of `frameWt`. -/
theorem mem_flagLevi_of_mem_span (hQ : IsNondeg Q) (hF : IsHypFrame Q W e f) {m : GSpin Q}
    (he : ∀ i, specP Q m (e i) ∈ Submodule.span K (Set.range e))
    (hf : ∀ i, specP Q m (f i) ∈ Submodule.span K (Set.range f)) :
    m ∈ flagLevi (Q := Q) hF.frameBasis (frameWt _ n) := by
  let j : Q.comp W.subtype →qᵢ Q := ⟨W.subtype, fun _ => rfl⟩
  have hj : LinearMap.range j.toLinearMap = W := W.range_subtype
  have hW := hF.isNondeg_comp_subtype hQ
  have hF' : IsHypFrame Q (LinearMap.range j.toLinearMap) e f := hj.symm ▸ hF
  rw [← range_glLeviHom_eq_flagLevi hQ hW hF' (fun i => by
    rcases i with i | i | i <;> simp [frameWt]) hF.wtSpan_one (hF.wtSpan_zero.trans hj.symm)
    hF.wtSpan_neg_one]
  exact (mem_range_glLeviHom_iff hQ hW hF').2 ⟨he, hf⟩

/-- The indices of weight `0`. -/
private def zeroEquiv (k n : ℕ) : Fin k ≃ {i // frameWt k n i = 0} where
  toFun i := ⟨Sum.inl i, rfl⟩
  invFun i := match i with
    | ⟨Sum.inl i, _⟩ => i
  left_inv _ := rfl
  right_inv := by rintro ⟨i | i | i, h⟩ <;> simp [frameWt] at h ⊢

/-- The indices of weight `1`. -/
private def oneEquiv (k n : ℕ) : Fin n ≃ {i // frameWt k n i = 1} where
  toFun i := ⟨Sum.inr (Sum.inl i), rfl⟩
  invFun i := match i with
    | ⟨Sum.inr (Sum.inl i), _⟩ => i
  left_inv _ := rfl
  right_inv := by rintro ⟨i | i | i, h⟩ <;> simp [frameWt] at h ⊢

/-- The determinant on the weight-one space is that of the matrix on `Z'`. -/
theorem wtDet_one (hF : IsHypFrame Q W e f) (m : ↥(flagLevi (Q := Q) hF.frameBasis (frameWt _ n)))
    (g : Matrix (Fin n) (Fin n) K) (h : ∀ k, specP Q m (e k) = ∑ i, g i k • e i) :
    ((wtDet (Q := Q) hF.frameBasis (frameWt _ n) 1 m : Kˣ) : K) = g.det := by
  classical
  rw [wtDet_apply, det_wtBlock_eq_det_toSquareBlockProp m.2,
    ← Matrix.det_submatrix_equiv_self (oneEquiv _ n)]
  congr 1
  ext i k
  change LinearMap.toMatrix hF.frameBasis hF.frameBasis (specP Q (m : GSpin Q) : V →ₗ[K] V)
    (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl k)) = _
  have hb : ∀ l, e l = hF.frameBasis (Sum.inr (Sum.inl l)) := fun l =>
    (hF.frameBasis_inr (Sum.inl l)).symm
  rw [LinearMap.toMatrix_apply, frameBasis_inr]
  change hF.frameBasis.repr (specP Q (m : GSpin Q) (e k)) _ = _
  rw [h, _root_.map_sum, _root_.sum_apply]
  simp [hb, Finsupp.single_apply]

theorem wtModExp_frameWt_one (k n : ℕ) : wtModExp (frameWt k n) 1 = k + (n - 1) := by
  have h0 : Fintype.card {i // frameWt k n i = 0} = k :=
    (Fintype.card_congr (zeroEquiv k n)).symm.trans (Fintype.card_fin k)
  have h1 : Fintype.card {i // frameWt k n i = 1} = n :=
    (Fintype.card_congr (oneEquiv k n)).symm.trans (Fintype.card_fin n)
  have h2 : Fintype.card {i // 0 < frameWt k n i ∧ frameWt k n i < 1} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun i => by have := i.2; omega⟩
  rw [wtModExp, h0, h1, h2]; omega

end Algebra

end IsHypFrame

/-! ## 2. The adjoint action of the stabilizer of a flag on the Lie algebra of its radical -/

section Adjoint

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {FL : IsotropicFlag Q}

omit [Invertible (2 : K)] in
/-- Two flags with at most one step and the same top are equal. -/
theorem IsotropicFlag.eq_of_len_le_one {F₁ F₂ : IsotropicFlag Q} (h₁ : F₁.len ≤ 1)
    (h₂ : F₂.len ≤ 1) (h : F₁.top = F₂.top) : F₁ = F₂ := by
  obtain ⟨l₁, s₁, z₁, m₁, i₁⟩ := F₁
  obtain ⟨l₂, s₂, z₂, m₂, i₂⟩ := F₂
  simp only [IsotropicFlag.top] at h h₁ h₂
  interval_cases l₁ <;> interval_cases l₂
  · congr 1
    funext i
    rw [Fin.fin_one_eq_zero i, z₁, z₂]
  · exact absurd (h.symm.trans z₁) (z₂ ▸ (m₂ (Fin.zero_lt_one : (0 : Fin 2) < 1)).ne')
  · exact absurd (h.trans z₂) (z₁ ▸ (m₁ (Fin.zero_lt_one : (0 : Fin 2) < 1)).ne')
  · congr 1
    funext i
    fin_cases i
    exacts [z₁.trans z₂.symm, h]

variable [FiniteDimensional K V]

/-- `Ad(p)`, `X ↦ p X p⁻¹`, on the Lie algebra `𝔫_F` of the unipotent radical, for `p` in the
stabilizer of the flag; on a Levi subgroup it is `adFlagUnipEquiv`.
Unified: any field with `2` invertible. -/
def adFlagStab (p : ↥(flagStab FL)) : ↥(flagUnipLie Q FL) ≃ₗ[K] ↥(flagUnipLie Q FL) where
  toFun X := ⟨_, conj_mem_flagUnipLie p.2 X.2⟩
  map_add' X Y := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' c X := Subtype.ext (by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])
  invFun X := ⟨_, conj_mem_flagUnipLie (p⁻¹).2 X.2⟩
  left_inv X := Subtype.ext (by simp [mul_assoc])
  right_inv X := Subtype.ext (by simp [mul_assoc])

theorem coe_adFlagStab (p : ↥(flagStab FL)) (X : ↥(flagUnipLie Q FL)) :
    (adFlagStab p X : CliffordAlgebra Q) = (((p : GSpin Q) : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q) * X * ((((p : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹ :
        (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := rfl

theorem det_adFlagStab_mul (p q : ↥(flagStab FL)) :
    LinearMap.det (adFlagStab (p * q) : ↥(flagUnipLie Q FL) →ₗ[K] ↥(flagUnipLie Q FL)) =
      LinearMap.det (adFlagStab p : ↥(flagUnipLie Q FL) →ₗ[K] ↥(flagUnipLie Q FL)) *
        LinearMap.det (adFlagStab q : ↥(flagUnipLie Q FL) →ₗ[K] ↥(flagUnipLie Q FL)) := by
  rw [← LinearMap.det_comp]
  congr 1
  ext X
  simp [coe_adFlagStab, mul_assoc]

/-- **`det Ad(u) = 1` for `u` in the unipotent radical**: `Ad(u) − 1` raises the weight filtration
of `C(V)`, hence is nilpotent.  Unified: any field with `2` invertible. -/
theorem det_adFlagStab_of_mem_flagUnip (hQ : IsNondeg Q) {p : ↥(flagStab FL)}
    (hp : (p : GSpin Q) ∈ flagUnip FL) :
    LinearMap.det (adFlagStab p : ↥(flagUnipLie Q FL) →ₗ[K] ↥(flagUnipLie Q FL)) = 1 := by
  set A : ↥(flagUnipLie Q FL) →ₗ[K] ↥(flagUnipLie Q FL) := (adFlagStab p).toLinearMap with hA
  set u : CliffordAlgebra Q := (((p : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  set v : CliffordAlgebra Q :=
    ((((p : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  have hu : u - 1 ∈ wtFil Q (flagWt FL) 1 := sub_one_mem_wtFil_of_mem_flagUnip hQ hp
  have hv : v - 1 ∈ wtFil Q (flagWt FL) 1 :=
    sub_one_mem_wtFil_of_mem_flagUnip hQ ((flagUnip FL).inv_mem hp)
  have h1 : (1 : CliffordAlgebra Q) ∈ wtFil Q (flagWt FL) 0 := by
    simpa using algebraMap_mem_wtFil (Q := Q) (Vf := flagWt FL) (1 : K) le_rfl
  have hv0 : v ∈ wtFil Q (flagWt FL) 0 := by
    simpa using add_mem (wtFil_anti (show (0 : ℤ) ≤ 1 by norm_num) hv) h1
  -- `Ad(u) X − X = (u − 1) X u⁻¹ + X (u⁻¹ − 1)` has larger weight than `X`
  have hstep : ∀ (k : ℕ) (X : ↥(flagUnipLie Q FL)),
      (((A - 1) ^ k) X : CliffordAlgebra Q) ∈ wtFil Q (flagWt FL) k := by
    intro k
    induction k with
    | zero =>
      intro X
      exact wtFil_anti (by norm_num) (mem_wtFil_one_of_mem_flagUnipLie hQ X.2)
    | succ k ih =>
      intro X
      set Y := ((A - 1) ^ k) X
      have hY : (Y : CliffordAlgebra Q) ∈ wtFil Q (flagWt FL) k := ih X
      have he : (((A - 1) ^ (k + 1)) X : CliffordAlgebra Q) = (u - 1) * Y * v + Y * (v - 1) := by
        rw [pow_succ']
        change u * (Y : CliffordAlgebra Q) * v - Y = _
        noncomm_ring
      rw [he]
      refine add_mem ?_ ?_
      · have := mul_mem_wtFil (mul_mem_wtFil hu hY) hv0
        rwa [add_zero, add_comm, ← Nat.cast_succ] at this
      · have := mul_mem_wtFil hY hv
        rwa [← Nat.cast_succ] at this
  have hnil : IsNilpotent (A - 1) := by
    refine ⟨FL.len * finrank K V + 1, LinearMap.ext fun X => Subtype.ext ?_⟩
    have := hstep (FL.len * finrank K V + 1) X
    rwa [wtFil_eq_bot_of_isWtFil FL.isWtFil (by push_cast; omega), Submodule.mem_bot] at this
  have := LinearMap.det_id_add_of_isNilpotent hnil
  rwa [show LinearMap.id + (A - 1) = A from add_sub_cancel _ _] at this

end Adjoint

/-! ## 3. The modulus on the unipotent radical -/

section LocalField

variable {F : Type*} [NontriviallyNormedField F] [LocalField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V}
  {FL : IsotropicFlag Q}

/-- Conjugation by `p` in the stabilizer of a flag on the unipotent radical.
Unified: every local field. -/
def conjFlagUnip (p : ↥(flagStab FL)) : ↥(flagUnip FL) ≃ₜ* ↥(flagUnip FL) :=
  have : IsTopologicalGroup (GSpin Q) := subgroup_isTopologicalGroup F _ _
  { toFun := fun u => ⟨(p : GSpin Q) * u * (p : GSpin Q)⁻¹, flagUnip_conj p.2 u.2⟩
    invFun := fun u => ⟨((p⁻¹ : ↥(flagStab FL)) : GSpin Q) * u * ((p⁻¹ : ↥(flagStab FL)) :
      GSpin Q)⁻¹, flagUnip_conj (p⁻¹).2 u.2⟩
    left_inv := fun u => Subtype.ext (by simp [mul_assoc])
    right_inv := fun u => Subtype.ext (by simp [mul_assoc])
    map_mul' := fun u v => Subtype.ext (by simp [mul_assoc])
    continuous_toFun :=
      ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _
    continuous_invFun :=
      ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _ }

theorem coe_conjFlagUnip (p : ↥(flagStab FL)) (u : ↥(flagUnip FL)) :
    (conjFlagUnip p u : GSpin Q) = p * u * (p : GSpin Q)⁻¹ := rfl

/-- **The modulus of conjugation by `p` on the unipotent radical is `|det Ad(p)|`**: conjugation is
`Ad(p)` in exponential coordinates.  Unified: every local field. -/
theorem mulEquivHaarChar_conjFlagUnip (hQ : IsNondeg Q) [MeasurableSpace ↥(flagUnip FL)]
    [BorelSpace ↥(flagUnip FL)] [IsTopologicalGroup ↥(flagUnip FL)]
    [LocallyCompactSpace ↥(flagUnip FL)] (p : ↥(flagStab FL)) :
    (mulEquivHaarChar (conjFlagUnip p) : ℝ) = absF (LinearMap.det
      (adFlagStab p : ↥(flagUnipLie Q FL) →ₗ[F] ↥(flagUnipLie Q FL))) := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ F)
  have : IsScalarTower ℚ F V := ⟨fun q a v => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let 𝔫 := (flagUnipLie Q FL).toSubmodule
  have : IsModuleTopology F ↥𝔫 := submodule_isModuleTopology _
  have : IsTopologicalAddGroup ↥𝔫 := submodule_isTopologicalAddGroup _
  have : T2Space (CliffordAlgebra Q) := t2Space_of_moduleTopology F _
  have : ContinuousSMul F ↥𝔫 := IsModuleTopology.toContinuousSMul F _
  let c : ↥𝔫 ≃L[F] (Fin (finrank F ↥𝔫) → F) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have : SecondCountableTopology ↥𝔫 := c.toHomeomorph.secondCountableTopology
  have : LocallyCompactSpace ↥𝔫 := c.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  borelize ↥𝔫
  obtain ⟨E, hE, hμ⟩ := exists_homeomorph_flagUnipLie_flagUnip hQ FL
  have : SecondCountableTopology ↥(flagUnip FL) := E.symm.isEmbedding.secondCountableTopology
  have := hμ addHaar inferInstance
  let A : ↥𝔫 ≃ₗ[F] ↥𝔫 := adFlagStab p
  have hconj : ∀ N, conjFlagUnip p (E N) = E (A N) := fun N => by
    refine Subtype.ext (Subtype.ext (Units.ext ?_))
    rw [hE]
    change (((p : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      (((E N : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((((p : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = _
    rw [hE]
    exact IsNilpotent.map_exp (isNilpotent_of_mem_wtFil_one FL.isWtFil
      (mem_wtFil_one_of_mem_flagUnipLie hQ N.2))
      (MulSemiringAction.toRingHom (ConjAct (CliffordAlgebra Q)ˣ) (CliffordAlgebra Q)
        (ConjAct.toConjAct ((p : GSpin Q) : (CliffordAlgebra Q)ˣ)))
  rw [mulEquivHaarChar_eq_distribHaarChar_det E (μ := addHaar) _ A hconj]
  have hdet : ((LinearEquiv.det A : Fˣ) : F) = LinearMap.det
      (adFlagStab p : ↥(flagUnipLie Q FL) →ₗ[F] ↥(flagUnipLie Q FL)) := LinearEquiv.coe_det _
  rw [← hdet, absF_of_ne_zero (Units.ne_zero _)]
  congr 2
  exact Units.ext rfl

variable {V' : Type*} [AddCommGroup V'] [Module F V'] [FiniteDimensional F V']
  {Q' : QuadraticForm F V'} {j : Q' →qᵢ Q} {n : ℕ} {e f : Fin n → V}

/-- **The modulus of the stabilizer `P` of `Z'` on its unipotent radical `N`**: conjugation by
`p ∈ P` with component `g` in `GL(Z')` multiplies the Haar measure of `N` by
`|det g|^{dim Ṽ + n − 1}` (for `n = 0` both sides are `1`).  Unified: every local field. -/
theorem mulEquivHaarChar_conjFlagUnip_eq (hQ : IsNondeg Q) (hQ' : IsNondeg Q')
    (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f) (hlen : FL.len ≤ 1)
    (htop : FL.top = Submodule.span F (Set.range e)) [MeasurableSpace ↥(flagUnip FL)]
    [BorelSpace ↥(flagUnip FL)] [IsTopologicalGroup ↥(flagUnip FL)]
    [LocallyCompactSpace ↥(flagUnip FL)] (p : ↥(flagStab FL)) :
    (mulEquivHaarChar (conjFlagUnip p) : ℝ) =
      absF ((flagProj hQ hQ' hF hlen htop p).1 : Matrix (Fin n) (Fin n) F).det ^
        (finrank F V' + (n - 1)) := by
  obtain ⟨FL', hlen', htop', hs⟩ := hF.exists_flag_splitting hQ
  obtain rfl : FL = FL' := IsotropicFlag.eq_of_len_le_one hlen (hlen'.trans_le (min_le_right _ _))
    (htop.trans htop'.symm)
  -- Step 1: `p = m u` with `m` in the Levi subgroup and `u ∈ N`, and `det Ad(u) = 1`.
  set x := flagProj hQ hQ' hF hlen htop p with hx
  let m : ↥(flagStab FL) := ⟨_, glLeviHom_mem_flagStab hQ hQ' hF hlen htop x⟩
  have hu : ((m⁻¹ * p : ↥(flagStab FL)) : GSpin Q) ∈ flagUnip FL :=
    (flagProj_eq_iff hQ hQ' hF hlen htop).1 hx.symm
  have hme := (mem_range_glLeviHom_iff hQ hQ' hF).1 ⟨x, rfl⟩
  have hm := hF.mem_flagLevi_of_mem_span hQ hme.1 hme.2
  have hdet : LinearMap.det (adFlagStab p : ↥(flagUnipLie Q FL) →ₗ[F] ↥(flagUnipLie Q FL)) =
      LinearMap.det (adFlagUnipEquiv hs ⟨_, hm⟩ :
        ↥(flagUnipLie Q FL) →ₗ[F] ↥(flagUnipLie Q FL)) := by
    conv_lhs => rw [← mul_inv_cancel_left m p]
    rw [det_adFlagStab_mul, det_adFlagStab_of_mem_flagUnip hQ hu, mul_one]
    rfl
  -- Step 2: the determinant on the Levi subgroup.
  have hW : finrank F ↥(LinearMap.range j.toLinearMap) = finrank F V' :=
    LinearMap.finrank_range_of_inj (injective_of_isNondeg j hQ')
  rw [mulEquivHaarChar_conjFlagUnip hQ, hdet, det_adFlagUnipEquiv hQ hs, ← absF_pow, ← hW]
  congr 1
  rcases n.eq_zero_or_pos with rfl | hn
  · have : IsEmpty (Fin FL.len) := by rw [hlen']; exact Fin.isEmpty
    simp
  · have h1 : FL.len = 1 := by rw [hlen']; omega
    have : Unique (Fin FL.len) := by rw [h1]; infer_instance
    have h0 : ((default : Fin FL.len) : ℤ) + 1 = 1 := by have := (default : Fin FL.len).2; omega
    rw [Fintype.prod_unique, h0, IsHypFrame.wtModExp_frameWt_one,
      hF.wtDet_one ⟨_, hm⟩ (x.1 : Matrix (Fin n) (Fin n) F)
        fun k => specP_glLeviHom_e hQ hQ' hF x.1 x.2 k]

/-- **The modular character of a group between the unipotent radical and the stabilizer of a flag**:
for a closed subgroup `N ≤ D ≤ P` and an open quotient map `ψ : D → C` with kernel `N`,
`Δ_D(y) = Δ_C(ψ y)` times the modulus of conjugation by `y` on `N`.
Unified: every local field. -/
theorem modularCharacter_eq_mul_conjFlagUnip {D : Subgroup (GSpin Q)}
    [IsTopologicalGroup ↥D] [LocallyCompactSpace ↥D] [T2Space ↥D]
    (hN : flagUnip FL ≤ D) (hP : D ≤ flagStab FL)
    [MeasurableSpace ↥(flagUnip FL)] [BorelSpace ↥(flagUnip FL)]
    [IsTopologicalGroup ↥(flagUnip FL)] [LocallyCompactSpace ↥(flagUnip FL)]
    {C : Type*} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [LocallyCompactSpace C]
    {ψ : ↥D →* C} (hψ : IsOpenQuotientMap ψ)
    (hker : ∀ y, ψ y = 1 ↔ (y : GSpin Q) ∈ flagUnip FL) (y : ↥D) :
    modularCharacter y =
      modularCharacter (ψ y) * mulEquivHaarChar (conjFlagUnip ⟨y, hP y.2⟩) := by
  have hrange : Set.range (Subgroup.inclusion hN) =
      (Subtype.val : ↥D → GSpin Q) ⁻¹' (flagUnip FL : Set (GSpin Q)) := by
    ext x
    exact ⟨by rintro ⟨u, rfl⟩; exact u.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hSES : TopologicalGroup.IsSES (Subgroup.inclusion hN) ψ :=
    { isClosedEmbedding := ⟨⟨.of_comp (continuous_subtypeVal.subtype_mk _) continuous_subtypeVal
        Topology.IsInducing.subtypeVal, Subgroup.inclusion_injective hN⟩,
        hrange ▸ (isClosed_flagUnip FL).preimage continuous_subtypeVal⟩
      isOpenQuotientMap := hψ
      mulExact := fun x => (hker x).trans (Set.ext_iff.1 hrange x).symm }
  exact hSES.modularCharacter_eq_mul_mulEquivHaarChar y _ fun _ => rfl

end LocalField

end GSpinGGP
