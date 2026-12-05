/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.OrbitChoiceDescent
import GSpinGGP.GGP.RegularNilpotentConverse
import GSpinGGP.GGP.TorusEmbed
import GSpinGGP.GGP.LeviDiagConj

/-!
# The orbit `O_x` along a Levi embedding: the degenerate case

A step towards Thesis Lemma 7.3.1.  For a Levi datum `d'` of `d` (`LeviSpec`: `W ≅ H^a ⊥ W̃`,
`V ≅ H^b ⊥ Ṽ`, or the same with the two factors of `d'` exchanged) and an isometric embedding
`j : W̃ → W` (resp. `Ṽ → W`) whose image has a hyperbolic complement, the regular nilpotent orbit
`orbitChoice` exists at a `Γ`-element `t` of `d'` iff it exists at its image `μ(t)`,
`μ = GSpin.map j` (`orbitChoice_mem_nilReg_iff_of_leviSpec`,
`orbitChoice_mem_nilReg_iff_of_leviSpec_swap`).  So `orbitChoice d (μ t)` is the zero orbit
exactly when `orbitChoice d' t` is.

Proof: `orbitChoice d x` is regular iff `W'_x` and `V'_x` are quasi-split
(`orbitChoice_mem_nilReg_iff`, from `exists_orbitSpec_of_quasiSplit` and
`nilReg_centralizer_nonempty_imp`); the fixed spaces of `μ(t)` are those of `t` plus hyperbolic
spaces (`W'_{μ t} = j(W̃'_t) ⊥ j(W̃)^⊥`, Witt cancellation for the `V`-side), and adding a
hyperbolic space does not change quasi-splitness (`isQuasiSplitQF_prod_hypForm_iff`).
-/

noncomputable section

open Module CliffordAlgebra TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

section QuasiSplit

variable {F : Type*} [Field F] [Invertible (2 : F)]

/-- `Hᵐ` is nondegenerate. -/
theorem nondegenerate_hypForm (m : ℕ) : (hypForm F m).Nondegenerate := by
  obtain ⟨e⟩ := hypForm_equivalent_hyperbolicPresentation (K := F) m
  exact e.nondegenerate_iff.mpr (nondegenerate_presentedForm _)

/-- The class of `Hᵐ` is `m` hyperbolic planes. -/
theorem formClass_hypForm (m : ℕ) :
    formClass (hypForm F m) (nondegenerate_hypForm m) = m • hyperbolicClass F := by
  rw [← mk_hyperbolicPresentation, ← formClass_presentedForm,
    formClass_eq_iff]
  exact hypForm_equivalent_hyperbolicPresentation m

/-- **Adding a hyperbolic space does not change quasi-splitness**: `V ⊥ Hᵐ` is quasi-split iff
`V` is (its Witt index grows by `m`, its dimension by `2m`). -/
theorem isQuasiSplitQF_prod_hypForm_iff {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} (hQ : Q.Nondegenerate) (m : ℕ) :
    IsQuasiSplitQF (Q.prod (hypForm F m)) ↔ IsQuasiSplitQF Q := by
  have hH := nondegenerate_hypForm (F := F) m
  unfold IsQuasiSplitQF
  rw [wittIndex_eq_regularFormClass_wittIndex _ (hQ.prod hH),
    wittIndex_eq_regularFormClass_wittIndex _ hQ, ← rank_formClass _ (hQ.prod hH),
    ← rank_formClass _ hQ, formClass_prod _ hQ _ hH, formClass_hypForm, add_comm,
    RegularFormClass.wittIndex_nsmul_hyperbolicClass_add, RegularFormClass.rank_add,
    rank_nsmul_hyperbolicClass]
  omega

/-- Quasi-splitness through form classes: if the class of `Q` is that of `R` plus `m` hyperbolic
planes, `Q` is quasi-split iff `R` is. -/
theorem isQuasiSplitQF_iff_of_formClass_eq {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [FiniteDimensional F V₁] [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
    {Q : QuadraticForm F V₁} {R : QuadraticForm F V₂} (hQ : Q.Nondegenerate) (hR : R.Nondegenerate)
    {m : ℕ} (h : formClass Q hQ = m • hyperbolicClass F + formClass R hR) :
    IsQuasiSplitQF Q ↔ IsQuasiSplitQF R := by
  unfold IsQuasiSplitQF
  rw [wittIndex_eq_regularFormClass_wittIndex _ hQ, wittIndex_eq_regularFormClass_wittIndex _ hR,
    ← rank_formClass _ hQ, ← rank_formClass _ hR, h,
    RegularFormClass.wittIndex_nsmul_hyperbolicClass_add, RegularFormClass.rank_add,
    rank_nsmul_hyperbolicClass]
  omega

/-- Quasi-splitness only depends on the isometry class. -/
theorem isQuasiSplitQF_congr {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [FiniteDimensional F V₁] [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
    {Q₁ : QuadraticForm F V₁} {Q₂ : QuadraticForm F V₂} (h : Q₁.Equivalent Q₂) :
    IsQuasiSplitQF Q₁ ↔ IsQuasiSplitQF Q₂ := by
  obtain ⟨e⟩ := h
  exact ⟨QuadClassify.isQuasiSplitQF_of_isometryEquiv e,
    QuadClassify.isQuasiSplitQF_of_isometryEquiv e.symm⟩

end QuasiSplit

section Embedding

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂]
  {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}

omit [FiniteDimensional K V₁] in
theorem mem_orthogonal_range_iff (j : Q₁ →qᵢ Q₂) {u : V₂} :
    u ∈ (bform Q₂).orthogonal (LinearMap.range j.toLinearMap) ↔
      ∀ w, QuadraticMap.polar Q₂ (j w) u = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h w => ?_, fun h n hn => ?_⟩
  · rw [polar_eq_two_mul_bform, show bform Q₂ (j w) u = 0 from h _ ⟨w, rfl⟩, mul_zero]
  · obtain ⟨w, rfl⟩ := hn
    have := h w
    rw [polar_eq_two_mul_bform] at this
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero

omit [FiniteDimensional K V₁] in
theorem fixedSub_one_top {V : Type*} [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    fixedSub (1 : GSpin Q) = ⊤ := by
  ext v
  simp [fixedSub]

/-- **`W'_{μx} = j(W̃'_x) ⊕ j(W̃)^⊥`** for `μ = GSpin.map j`. -/
theorem fixedSub_map_eq (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) (x : GSpin Q₁) :
    fixedSub (GSpin.map j hj x) =
      (fixedSub x).map j.toLinearMap ⊔ (bform Q₂).orthogonal (LinearMap.range j.toLinearMap) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨w, u, rfl, hu⟩ := exists_orthogonal_decomp j hj v
    have hu' : u ∈ fixedSub (GSpin.map j hj x) := mem_fixedSub_map_of_orth j hj x hu
    have hw : j w ∈ fixedSub (GSpin.map j hj x) := by
      simpa using (fixedSub (GSpin.map j hj x)).sub_mem hv hu'
    exact Submodule.add_mem_sup ⟨w, (map_mem_fixedSub_map_iff j hj x w).1 hw, rfl⟩
      ((mem_orthogonal_range_iff j).2 hu)
  · refine sup_le ?_ fun u hu => mem_fixedSub_map_of_orth j hj x ((mem_orthogonal_range_iff j).1 hu)
    rintro _ ⟨w, hw, rfl⟩
    exact (map_mem_fixedSub_map_iff j hj x w).2 hw

omit [FiniteDimensional K V₁] in
theorem disjoint_map_orthogonal_range (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) (S : Submodule K V₁) :
    Disjoint (S.map j.toLinearMap) ((bform Q₂).orthogonal (LinearMap.range j.toLinearMap)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨w, -, rfl⟩ hu
  have h := (mem_orthogonal_range_iff j).1 hu
  have : w = 0 := hj.1 w fun w' => by
    have h2 : QuadraticMap.polar Q₁ w w' = 0 := by
      rw [QuadraticMap.polar_comm]
      simpa [QuadraticMap.polar, ← map_add] using h w'
    rw [polar_eq_two_mul_bform] at h2
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  simp [this]

omit [FiniteDimensional K V₁] in
theorem bform_map_orthogonal_range (j : Q₁ →qᵢ Q₂) (S : Submodule K V₁) :
    ∀ a ∈ S.map j.toLinearMap, ∀ b ∈ (bform Q₂).orthogonal (LinearMap.range j.toLinearMap),
      bform Q₂ a b = 0 := by
  rintro _ ⟨w, -, rfl⟩ b hb
  exact (LinearMap.BilinForm.mem_orthogonal_iff.1 hb) _ ⟨w, rfl⟩

omit [FiniteDimensional K V₁] in
/-- `j` restricted to `S` is an isometry onto `j(S)`. -/
def isoMap (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) (S : Submodule K V₁) :
    (Q₁.comp S.subtype).IsometryEquiv (Q₂.comp (S.map j.toLinearMap).subtype) where
  toLinearEquiv := Submodule.equivMapOfInjective j.toLinearMap (injective_of_isNondeg j hj) S
  map_app' w := j.map_app w

/-- **The fixed space of `μ x`**: `W'_{μx} ≅ W̃'_x ⊥ j(W̃)^⊥`. -/
theorem equivalent_fixedSub_map (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) (x : GSpin Q₁) :
    (Q₂.comp (fixedSub (GSpin.map j hj x)).subtype).Equivalent
      ((Q₁.comp (fixedSub x).subtype).prod
        (Q₂.comp ((bform Q₂).orthogonal (LinearMap.range j.toLinearMap)).subtype)) :=
  ⟨(isoOfEq (fixedSub_map_eq j hj x)).trans
    ((orthSupIso (disjoint_map_orthogonal_range j hj _)
      (bform_map_orthogonal_range j _)).symm.trans
      ((isoMap j hj _).symm.prod (QuadraticMap.IsometryEquiv.refl _)))⟩

/-- `W ≅ W̃ ⊥ j(W̃)^⊥`. -/
theorem equivalent_prod_orthogonal_range (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) :
    Q₂.Equivalent (Q₁.prod
      (Q₂.comp ((bform Q₂).orthogonal (LinearMap.range j.toLinearMap)).subtype)) := by
  have h := equivalent_fixedSub_map j hj 1
  rw [map_one, fixedSub_one_top, fixedSub_one_top] at h
  have hT₁ : (Q₁.comp (⊤ : Submodule K V₁).subtype).IsometryEquiv Q₁ :=
    { toLinearEquiv := Submodule.topEquiv, map_app' := fun _ => rfl }
  have hT₂ : (Q₂.comp (⊤ : Submodule K V₂).subtype).IsometryEquiv Q₂ :=
    { toLinearEquiv := Submodule.topEquiv, map_app' := fun _ => rfl }
  exact QuadraticMap.Equivalent.trans ⟨hT₂.symm⟩
    (h.trans ⟨hT₁.prod (QuadraticMap.IsometryEquiv.refl _)⟩)

/-- **The complement of a Levi embedding is hyperbolic** (Witt cancellation, Tau Ceti
`equivalent_of_equivalent_prod`): if `W ≅ Hᵐ ⊥ W̃` then `j(W̃)^⊥ ≅ Hᵐ`. -/
theorem equivalent_orthogonal_range_hypForm (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) {m : ℕ}
    (h : Q₂.Equivalent ((hypForm K m).prod Q₁)) :
    (Q₂.comp ((bform Q₂).orthogonal (LinearMap.range j.toLinearMap)).subtype).Equivalent
      (hypForm K m) :=
  equivalent_of_equivalent_prod ((isNondeg_iff_nondegenerate Q₁).1 hj)
    ((equivalent_prod_orthogonal_range j hj).symm.trans
      (h.trans ⟨QuadraticMap.IsometryEquiv.prodComm _ _⟩))

/-- `W'_{μx} ≅ W̃'_x ⊥ Hᵐ` when `W ≅ Hᵐ ⊥ W̃`. -/
theorem equivalent_fixedSub_map_hypForm (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) (x : GSpin Q₁)
    {m : ℕ} (h : Q₂.Equivalent ((hypForm K m).prod Q₁)) :
    (Q₂.comp (fixedSub (GSpin.map j hj x)).subtype).Equivalent
      ((Q₁.comp (fixedSub x).subtype).prod (hypForm K m)) := by
  obtain ⟨e⟩ := equivalent_orthogonal_range_hypForm j hj h
  exact (equivalent_fixedSub_map j hj x).trans ⟨(QuadraticMap.IsometryEquiv.refl _).prod e⟩

end Embedding

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

theorem nondegenerate_QWfix {x : GSpin d.QW}
    (hx : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (d.QWfix x).Nondegenerate :=
  (isNondeg_iff_nondegenerate _).1 (isNondeg_comp_subtype_of_isCompl
    (isCompl_fixedSub_orthogonal d.nondeg x (fixedSub_inf_movedSub_of_isSS x hx)))

theorem nondegenerate_QZ : d.QZ.Nondegenerate :=
  (isNondeg_iff_nondegenerate _).1 (isNondeg_splitOddForm d.r d.ν.ne_zero)

/-- **`O_x` is a genuine regular orbit iff `W'_x` and `V'_x` are quasi-split**, for
`x ∈ Γ(G,H)` (`exists_orbitSpec_of_quasiSplit`, `orbitChoice_eq_of_orbitSpec`; conversely
`nilReg_centralizer_nonempty_imp`).  Otherwise `orbitChoice d x` is the zero orbit and is not
regular. -/
theorem orbitChoice_mem_nilReg_iff {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    orbitChoice d x ∈ NilReg _ _ ↔ IsQuasiSplitQF (d.QWfix x) ∧ IsQuasiSplitQF (d.QVfix x) := by
  refine ⟨fun h => nilReg_centralizer_nonempty_imp d x hx.1 ⟨_, h⟩, fun ⟨hW, hV⟩ => ?_⟩
  obtain ⟨O, hO, hX⟩ := d.exists_orbitSpec_of_quasiSplit x hx.1
    (movedPartAbelian_of_isGammaElt d x hx) hW hV
  rw [d.orbitChoice_eq_of_orbitSpec hx hO hX]
  exact hO

/-- **The degenerate case of the orbit choice along a Levi embedding** (a step towards Thesis
Lemma 7.3.1): for `W ≅ Hᵃ ⊥ W̃`, `V ≅ Hᵇ ⊥ Ṽ` (first disjunct of `LeviSpec`), an isometric
embedding `j : W̃ → W` and `t ∈ Γ(G̃,H̃)`, `orbitChoice d' t` is regular iff
`orbitChoice d (μ t)` is, `μ = GSpin.map j`.  Here `W'_{μt} ≅ W̃'_t ⊥ Hᵃ`
(`equivalent_fixedSub_map_hypForm`) and `V'_{μt} ≅ Ṽ'_t ⊥ Hᵇ` (Witt cancellation of `W̃` in
`Hᵃ ⊥ W̃ ⊥ Z ≅ V ≅ Hᵇ ⊥ W̃ ⊥ Z̃`). -/
theorem orbitChoice_mem_nilReg_iff_of_leviSpec {d' : GGPData F} {a b : ℕ}
    (hW : Nonempty (d.QW.IsometryEquiv ((hypForm F a).prod d'.QW)))
    (hV : Nonempty (d.QV.IsometryEquiv ((hypForm F b).prod d'.QV)))
    (j : d'.QW →qᵢ d.QW) {t : ↥(GSpin d'.QW)} (ht : d'.IsGammaElt t) :
    orbitChoice d' t ∈ NilReg _ _ ↔ orbitChoice d (GSpin.map j d'.nondeg t) ∈ NilReg _ _ := by
  have hμ : d.IsGammaElt (GSpin.map j d'.nondeg t) := (isGammaElt_map_iff j t).2 ht
  rw [d'.orbitChoice_mem_nilReg_iff ht, d.orbitChoice_mem_nilReg_iff hμ]
  set x := GSpin.map j d'.nondeg t
  have n1 := d'.nondegenerate_QWfix ht.1
  have n2 := d.nondegenerate_QWfix hμ.1
  have nW := (isNondeg_iff_nondegenerate _).1 d.nondeg
  have nW' := (isNondeg_iff_nondegenerate _).1 d'.nondeg
  have nZ := d.nondegenerate_QZ
  have nZ' := d'.nondegenerate_QZ
  have cW : formClass (d.QWfix x) n2 = a • hyperbolicClass F + formClass (d'.QWfix t) n1 := by
    rw [add_comm, ← formClass_hypForm, ← formClass_prod _ n1 _ (nondegenerate_hypForm a),
      formClass_eq_iff]
    exact equivalent_fixedSub_map_hypForm j d'.nondeg t hW
  have cQW : formClass d.QW nW = a • hyperbolicClass F + formClass d'.QW nW' := by
    rw [← formClass_hypForm, ← formClass_prod _ (nondegenerate_hypForm a), formClass_eq_iff]
    exact hW
  have cQV : formClass d.QW nW + formClass d.QZ nZ =
      b • hyperbolicClass F + (formClass d'.QW nW' + formClass d'.QZ nZ') := by
    rw [← formClass_prod, ← formClass_prod, ← formClass_hypForm,
      ← formClass_prod _ (nondegenerate_hypForm b), formClass_eq_iff]
    exact hV
  have key : a • hyperbolicClass F + formClass d.QZ nZ =
      b • hyperbolicClass F + formClass d'.QZ nZ' := by
    apply add_left_cancel (a := formClass d'.QW nW')
    rw [show formClass d'.QW nW' + (a • hyperbolicClass F + formClass d.QZ nZ) =
      formClass d.QW nW + formClass d.QZ nZ by rw [cQW]; abel, cQV]
    abel
  have cV : formClass (d.QVfix x) (n2.prod nZ) =
      b • hyperbolicClass F + formClass (d'.QVfix t) (n1.prod nZ') := by
    rw [formClass_prod _ n2 _ nZ, formClass_prod _ n1 _ nZ', cW,
      show a • hyperbolicClass F + formClass (d'.QWfix t) n1 + formClass d.QZ nZ =
        formClass (d'.QWfix t) n1 + (a • hyperbolicClass F + formClass d.QZ nZ) by abel, key]
    abel
  exact and_congr (isQuasiSplitQF_iff_of_formClass_eq n2 n1 cW).symm
    (isQuasiSplitQF_iff_of_formClass_eq _ _ cV).symm

/-- **The degenerate case of the orbit choice along a swapped Levi embedding**: as
`orbitChoice_mem_nilReg_iff_of_leviSpec`, for the second disjunct of `LeviSpec`
(`W ≅ Hᵃ ⊥ Ṽ`, `V ≅ Hᵇ ⊥ W̃`), `j : Ṽ → W` and `μ = GSpin.map (j ∘ (W̃ ⊆ Ṽ))`.  Here
`W'_{μt} ≅ Ṽ'_t ⊥ Hᵃ` and `V'_{μt} ≅ W̃'_t ⊥ Hᵇ`. -/
theorem orbitChoice_mem_nilReg_iff_of_leviSpec_swap {d' : GGPData F} {a b : ℕ}
    (hW : Nonempty (d.QW.IsometryEquiv ((hypForm F a).prod d'.QV)))
    (hV : Nonempty (d.QV.IsometryEquiv ((hypForm F b).prod d'.QW)))
    (j : d'.QV →qᵢ d.QW) {t : ↥(GSpin d'.QW)} (ht : d'.IsGammaElt t) :
    orbitChoice d' t ∈ NilReg _ _ ↔
      orbitChoice d (GSpin.map (j.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) ∈
        NilReg _ _ := by
  have hμ : d.IsGammaElt (GSpin.map (j.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ))
      d'.nondeg t) := (isGammaElt_map_iff _ t).2 ht
  rw [d'.orbitChoice_mem_nilReg_iff ht, d.orbitChoice_mem_nilReg_iff hμ]
  set x := GSpin.map (j.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t
  have hx : x = GSpin.map j d'.nondeg_QV (d'.incl t) :=
    GSpin.map_comp j _ d'.nondeg d'.nondeg_QV t
  have n1 := d'.nondegenerate_QWfix ht.1
  have n2 := d.nondegenerate_QWfix hμ.1
  have nW := (isNondeg_iff_nondegenerate _).1 d.nondeg
  have nW' := (isNondeg_iff_nondegenerate _).1 d'.nondeg
  have nV' := (isNondeg_iff_nondegenerate _).1 d'.nondeg_QV
  have nZ := d.nondegenerate_QZ
  have nZ' := d'.nondegenerate_QZ
  have nI : (d'.QV.comp (fixedSub (d'.incl t)).subtype).Nondegenerate :=
    (d'.QVfixIso t).nondegenerate_iff.mp (n1.prod nZ')
  have cI : formClass (d'.QV.comp (fixedSub (d'.incl t)).subtype) nI =
      formClass (d'.QWfix t) n1 + formClass d'.QZ nZ' := by
    rw [← formClass_prod, formClass_eq_iff]
    exact ⟨(d'.QVfixIso t).symm⟩
  have cW : formClass (d.QWfix x) n2 = a • hyperbolicClass F +
      (formClass (d'.QWfix t) n1 + formClass d'.QZ nZ') := by
    rw [← cI, add_comm, ← formClass_hypForm, ← formClass_prod _ nI _ (nondegenerate_hypForm a),
      formClass_eq_iff]
    have h := equivalent_fixedSub_map_hypForm j d'.nondeg_QV (d'.incl t) hW
    rw [← hx] at h
    exact h
  have cQW : formClass d.QW nW =
      a • hyperbolicClass F + (formClass d'.QW nW' + formClass d'.QZ nZ') := by
    rw [← formClass_prod, ← formClass_hypForm, ← formClass_prod _ (nondegenerate_hypForm a),
      formClass_eq_iff]
    exact hW
  have cQV : formClass d.QW nW + formClass d.QZ nZ =
      b • hyperbolicClass F + formClass d'.QW nW' := by
    rw [← formClass_prod, ← formClass_hypForm, ← formClass_prod _ (nondegenerate_hypForm b),
      formClass_eq_iff]
    exact hV
  have key : a • hyperbolicClass F + formClass d'.QZ nZ' + formClass d.QZ nZ =
      b • hyperbolicClass F := by
    apply add_left_cancel (a := formClass d'.QW nW')
    rw [show formClass d'.QW nW' + (a • hyperbolicClass F + formClass d'.QZ nZ' +
      formClass d.QZ nZ) = formClass d.QW nW + formClass d.QZ nZ by rw [cQW]; abel, cQV]
    abel
  have cV : formClass (d.QVfix x) (n2.prod nZ) =
      b • hyperbolicClass F + formClass (d'.QWfix t) n1 := by
    rw [formClass_prod _ n2 _ nZ, cW, ← key]
    abel
  have e1 := isQuasiSplitQF_iff_of_formClass_eq _ _ cV
  have e2 := isQuasiSplitQF_iff_of_formClass_eq n2 (n1.prod nZ')
    (by rw [cW, formClass_prod _ n1 _ nZ'])
  exact ⟨fun ⟨h1, h2⟩ => ⟨e2.2 h2, e1.2 h1⟩, fun ⟨h1, h2⟩ => ⟨e1.1 h2, e2.1 h1⟩⟩

end GGPData

end GSpinGGP
