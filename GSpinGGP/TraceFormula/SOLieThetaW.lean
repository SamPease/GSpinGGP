/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.IsotropicFlagMap
import GSpinGGP.Foundations.QuadraticForms
import GSpinGGP.GGP.QuadClassify
import GSpinGGP.Literature.WaldspurgerLie
import GSpinGGP.TraceFormula.AlgEquivTransport
import GSpinGGP.TraceFormula.SOLieProductGerm
import GSpinGGP.TraceFormula.SOLieRegularOpen
import GSpinGGP.TraceFormula.SOLieTensor

/-!
# `θ_f` on `so(W)`

Waldspurger's Lemme 6.1 (Waldspurger 2010 §6.1, pp. 1204–1205) is assumed for the group
`G = SO(V)` of a Luo datum (`waldspurger2010_lemme_6_1_exists_thetaF`).  Here it is transported to
`H = SO(W)`: for `dim W ≥ 1` the quadratic space `W` is isometric to `V'` for the Luo datum
`auxDatum` with `W' = w₀^⊥`, `r' = 0` and `D' = F w₀` (`w₀` anisotropic), and conjugation by the
isometry `V' ≅ W` carries `(SO(V'), so(V'), ½ tr)` to `(SO(W), so(W), ½ tr)`
(`isometryAlgEquivData`), with the very cuspidal functions, the quasi-characters, the self-dual
measures, the Haar measures and the orbital pairing.  For `dim W = 0`, `so(W) = 0` and
`θ_f = vol(H) f(0)`.

* `exists_isThetaFW1_soW`: for `W` not a hyperbolic plane and `f` very cuspidal on `so(W)`, a
  function `θ_f` with `IsThetaFW1W` exists.
-/

noncomputable section

open MeasureTheory Topology Filter Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

/-! ## Conjugation by an isometry -/

section Isometry

variable {K : Type*} [Field K] [Invertible (2 : K)]
  {U U' : Type*} [AddCommGroup U] [Module K U] [AddCommGroup U'] [Module K U']
  {Q : QuadraticForm K U} {Q' : QuadraticForm K U'} (e : Q.IsometryEquiv Q')

theorem LuoDatum.mem_SOu_iff {u : (Module.End K U)ˣ} :
    u ∈ LuoDatum.SOu Q ↔
      (∀ x, Q ((u : Module.End K U) x) = Q x) ∧ LinearMap.det (u : Module.End K U) = 1 :=
  Iff.rfl

/-- Conjugation by an isometry `e : (U, Q) ≅ (U', Q')` matches `SO(Q)` with `SO(Q')`. -/
theorem conjAlgEquiv_mem_SOu_iff [FiniteDimensional K U]
    {u : (Module.End K U)ˣ} {v : (Module.End K U')ˣ}
    (h : (v : Module.End K U') = e.toLinearEquiv.conjAlgEquiv K (u : Module.End K U)) :
    v ∈ LuoDatum.SOu Q' ↔ u ∈ LuoDatum.SOu Q := by
  rw [LuoDatum.mem_SOu_iff, LuoDatum.mem_SOu_iff, h, LinearEquiv.conjAlgEquiv_apply,
    LinearMap.det_conj]
  refine and_congr_left fun _ => ⟨fun H x => ?_, fun H y => ?_⟩
  · have := H (e x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rwa [show e.toLinearEquiv.symm (e x) = x from e.symm_apply_apply x,
      show Q' (e.toLinearEquiv _) = Q _ from e.map_app _, e.map_app] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show Q' (e.toLinearEquiv _) = Q _ from e.map_app _, H]
    conv_rhs => rw [← e.apply_symm_apply y]
    exact (e.map_app _).symm

/-- Conjugation by an isometry matches `so(Q)` with `so(Q')`. -/
theorem isSkewAdjoint_conjAlgEquiv_iff (Y : Module.End K U) :
    (bform Q').IsSkewAdjoint (e.toLinearEquiv.conjAlgEquiv K Y) ↔ (bform Q).IsSkewAdjoint Y := by
  have hb : ∀ a b, bform Q' (e.toLinearEquiv a) (e.toLinearEquiv b) = bform Q a b :=
    LeviAux.bform_isometryEquiv e
  rw [LinearEquiv.conjAlgEquiv_apply]
  constructor
  · intro H x y
    have := H (e x) (e y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.neg_apply] at this
    rw [show e.toLinearEquiv.symm (e x) = x from e.symm_apply_apply x,
      show e.toLinearEquiv.symm (e y) = y from e.symm_apply_apply y,
      show e y = e.toLinearEquiv y from rfl, show e x = e.toLinearEquiv x from rfl,
      ← map_neg, hb, hb] at this
    exact this
  · intro H x y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.neg_apply]
    conv_lhs => rw [← e.toLinearEquiv.apply_symm_apply y]
    conv_rhs => rw [← e.toLinearEquiv.apply_symm_apply x]
    rw [← map_neg, hb, hb]
    exact H _ _

/-- Conjugation by an isometry preserves the trace form. -/
theorem trace_conjAlgEquiv_mul [FiniteDimensional K U] (Y Z : Module.End K U) :
    LinearMap.trace K U' (e.toLinearEquiv.conjAlgEquiv K Y * e.toLinearEquiv.conjAlgEquiv K Z) =
      LinearMap.trace K U (Y * Z) := by
  rw [← map_mul]
  exact LinearMap.trace_conj' (Y * Z) e.toLinearEquiv

omit [Invertible (2 : K)] in
theorem forall_mem_map_conjAlgEquiv_iff (S T : Submodule K U) (X : Module.End K U) :
    (∀ v ∈ S.map (e.toLinearEquiv : U →ₗ[K] U'),
      e.toLinearEquiv.conjAlgEquiv K X v ∈ T.map (e.toLinearEquiv : U →ₗ[K] U')) ↔
      ∀ v ∈ S, X v ∈ T := by
  simp only [Submodule.mem_map_equiv, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact ⟨fun H v hv => by simpa using H (e.toLinearEquiv v) (by simpa using hv),
    fun H v hv => H _ hv⟩

omit [Invertible (2 : K)] in
theorem map_le_map_conjAlgEquiv_iff (S : Submodule K U) (X : Module.End K U) :
    (S.map (e.toLinearEquiv : U →ₗ[K] U')).map (e.toLinearEquiv.conjAlgEquiv K X) ≤
      S.map (e.toLinearEquiv : U →ₗ[K] U') ↔ S.map X ≤ S := by
  rw [Submodule.map_le_iff_le_comap (f := e.toLinearEquiv.conjAlgEquiv K X),
    Submodule.map_le_iff_le_comap (f := X)]
  exact ⟨fun H v hv => (forall_mem_map_conjAlgEquiv_iff e S S X).mp (fun w hw => H hw) v hv,
    fun H w hw => (forall_mem_map_conjAlgEquiv_iff e S S X).mpr (fun v hv => H hv) w hw⟩

/-- The orthogonal of the image of `S` under an isometry is the image of its orthogonal. -/
theorem orthogonal_map_isometryEquiv (S : Submodule K U) :
    (bform Q').orthogonal (S.map (e.toLinearEquiv : U →ₗ[K] U')) =
      ((bform Q).orthogonal S).map (e.toLinearEquiv : U →ₗ[K] U') := by
  ext v
  rw [Submodule.mem_map_equiv, LinearMap.BilinForm.mem_orthogonal_iff,
    LinearMap.BilinForm.mem_orthogonal_iff]
  have hb : ∀ n, bform Q' (e.toLinearEquiv n) v = bform Q n (e.toLinearEquiv.symm v) := fun n => by
    conv_lhs => rw [← e.toLinearEquiv.apply_symm_apply v]
    exact LeviAux.bform_isometryEquiv e n _
  constructor
  · intro H n hn
    rw [← hb]
    exact H _ (Submodule.mem_map_of_mem hn)
  · rintro H _ ⟨n, hn, rfl⟩
    rw [LinearEquiv.coe_coe, hb]
    exact H n hn

/-- Conjugation by an isometry matches the stabilizers of a flag and of its image. -/
theorem conjAlgEquiv_mem_endFlagStab_iff (Fl : IsotropicFlag Q) (X : Module.End K U) :
    e.toLinearEquiv.conjAlgEquiv K X ∈ LuoDatum.endFlagStab (Fl.map e) ↔
      X ∈ LuoDatum.endFlagStab Fl :=
  forall_congr' fun _ => forall_mem_map_conjAlgEquiv_iff e _ _ X

/-- Conjugation by an isometry matches the nilpotent radicals of the stabilizers of a flag and
of its image. -/
theorem conjAlgEquiv_mem_endFlagUnip_iff (Fl : IsotropicFlag Q) (X : Module.End K U) :
    e.toLinearEquiv.conjAlgEquiv K X ∈ LuoDatum.endFlagUnip (Fl.map e) ↔
      X ∈ LuoDatum.endFlagUnip Fl := by
  change (∀ i : Fin Fl.len, _) ∧ (∀ v ∈ (bform Q').orthogonal (Fl.map e).top, _) ↔
    (∀ i : Fin Fl.len, _) ∧ _
  rw [IsotropicFlag.map_top, orthogonal_map_isometryEquiv]
  exact and_congr (forall_congr' fun _ => forall_mem_map_conjAlgEquiv_iff e _ _ X)
    (forall_mem_map_conjAlgEquiv_iff e _ _ X)

end Isometry

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## The auxiliary datum `V' = w₀^⊥ ⊕ F w₀ ≅ W` -/

section Aux

theorem exists_bform_self_ne_zero_W (hm : 0 < L.m) : ∃ w : L.W, bform L.QW w w ≠ 0 := by
  refine LinearMap.BilinForm.exists_bilinForm_self_ne_zero ?_ ?_
  · intro h0
    have : (Pi.single ⟨0, hm⟩ 1 : L.W) = 0 := L.nondeg.1 _ fun y => by
      change bform L.QW _ y = 0
      rw [h0]
      rfl
    simpa using congrFun this ⟨0, hm⟩
  · exact ⟨fun x y => QuadraticMap.associated_isSymm F L.QW x y⟩

/-- An anisotropic vector `w₀` of `W` (`dim W ≥ 1`, `W` nondegenerate). -/
def w0 (hm : 0 < L.m) : L.W := (L.exists_bform_self_ne_zero_W hm).choose

theorem bform_w0 (hm : 0 < L.m) : bform L.QW (L.w0 hm) (L.w0 hm) ≠ 0 :=
  (L.exists_bform_self_ne_zero_W hm).choose_spec

theorem w0_ne_zero (hm : 0 < L.m) : L.w0 hm ≠ 0 := fun h =>
  L.bform_w0 hm (by rw [h, map_zero])

/-- `w₀^⊥`. -/
def w0perp (hm : 0 < L.m) : Submodule F L.W := (bform L.QW).orthogonal (F ∙ L.w0 hm)

theorem isCompl_w0 (hm : 0 < L.m) : IsCompl (L.w0perp hm) (F ∙ L.w0 hm) :=
  (LinearMap.BilinForm.isCompl_span_singleton_orthogonal (L.bform_w0 hm)).symm

theorem finrank_w0perp (hm : 0 < L.m) : finrank F (L.w0perp hm) = L.m - 1 := by
  have h := Submodule.finrank_add_eq_of_isCompl (L.isCompl_w0 hm)
  rw [finrank_span_singleton (L.w0_ne_zero hm), Module.finrank_fin_fun] at h
  omega

/-- `F^{m-1} × F ≅ w₀^⊥ ⊕ F w₀ = W`. -/
def auxEquiv (hm : 0 < L.m) : ((Fin (L.m - 1) → F) × (Fin 1 → F)) ≃ₗ[F] L.W :=
  ((LinearEquiv.ofFinrankEq (Fin (L.m - 1) → F) (L.w0perp hm)
      (by rw [Module.finrank_fin_fun, L.finrank_w0perp hm])).prodCongr
    ((LinearEquiv.funUnique (Fin 1) F F).trans
      (LinearEquiv.toSpanNonzeroSingleton F L.W _ (L.w0_ne_zero hm)))).trans
    (Submodule.prodEquivOfIsCompl _ _ (L.isCompl_w0 hm))

theorem auxEquiv_inl_mem (hm : 0 < L.m) (a : Fin (L.m - 1) → F) :
    L.auxEquiv hm (a, 0) ∈ L.w0perp hm := by
  simp [auxEquiv, Submodule.coe_prodEquivOfIsCompl']

theorem auxEquiv_inr (hm : 0 < L.m) (b : Fin 1 → F) :
    L.auxEquiv hm (0, b) = b 0 • L.w0 hm := by
  simp [auxEquiv, Submodule.coe_prodEquivOfIsCompl']

theorem bform_auxEquiv_inl_inr (hm : 0 < L.m) (a : Fin (L.m - 1) → F) (b : Fin 1 → F) :
    bform L.QW (L.auxEquiv hm (0, b)) (L.auxEquiv hm (a, 0)) = 0 :=
  (LinearMap.BilinForm.mem_orthogonal_iff.mp (L.auxEquiv_inl_mem hm a)) _
    (by rw [L.auxEquiv_inr hm]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem QW_auxEquiv (hm : 0 < L.m) (x : (Fin (L.m - 1) → F) × (Fin 1 → F)) :
    L.QW (L.auxEquiv hm x) = L.QW (L.auxEquiv hm (x.1, 0)) + L.QW (L.auxEquiv hm (0, x.2)) := by
  have hx : x = (x.1, 0) + (0, x.2) := by simp
  have h1 := L.bform_auxEquiv_inl_inr hm x.1 x.2
  have h2 : bform L.QW (L.auxEquiv hm (x.1, 0)) (L.auxEquiv hm (0, x.2)) = 0 := by
    rw [bform_comm L.QW, h1]
  conv_lhs => rw [hx, map_add]
  rw [← bform_self, ← bform_self (L.auxEquiv hm (x.1, 0)), ← bform_self (L.auxEquiv hm (0, x.2)),
    map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h2]
  ring

/-- `q` on `F^{m-1} ≅ w₀^⊥`. -/
def auxQW (hm : 0 < L.m) : QuadraticForm F (Fin (L.m - 1) → F) :=
  L.QW.comp ((L.auxEquiv hm).toLinearMap ∘ₗ LinearMap.inl F _ _)

/-- `q` on `F ≅ F w₀`. -/
def auxQZ (hm : 0 < L.m) : QuadraticForm F (Fin 1 → F) :=
  L.QW.comp ((L.auxEquiv hm).toLinearMap ∘ₗ LinearMap.inr F _ _)

/-- `w₀^⊥ ⊕^⊥ F w₀ ≅ W` as quadratic spaces. -/
def auxIsoProd (hm : 0 < L.m) : ((L.auxQW hm).prod (L.auxQZ hm)).IsometryEquiv L.QW where
  toLinearEquiv := L.auxEquiv hm
  map_app' x := by
    change L.QW (L.auxEquiv hm x) = _
    rw [L.QW_auxEquiv hm x]
    rfl

theorem isNondeg_auxQW (hm : 0 < L.m) : IsNondeg (L.auxQW hm) :=
  LeviAux.isNondeg_prod_right (LeviAux.isNondeg_of_isometryEquiv
    (QuadraticMap.IsometryEquiv.prodComm _ _) (LeviAux.isNondeg_of_isometryEquiv
      (L.auxIsoProd hm).symm L.nondeg))

/-- **The auxiliary Luo datum** `W' = w₀^⊥`, `r' = 0`, `D' = F w₀` (`z'_0 = w₀`), so that
`V' = W' ⊕^⊥ D' ≅ W` (`auxIso`). -/
def auxDatum (hm : 0 < L.m) : LuoDatum F where
  m := L.m - 1
  QW := L.auxQW hm
  nondeg := L.isNondeg_auxQW hm
  r := 0
  QZ := L.auxQZ hm
  z _ := fun _ => 1
  gram i j hi hj := by
    have hi0 : i = 0 := abs_nonpos_iff.mp (by exact_mod_cast hi)
    have hj0 : j = 0 := abs_nonpos_iff.mp (by exact_mod_cast hj)
    subst hi0 hj0
    simp only [add_zero, ↓reduceIte]
    exact bform_self _
  aniso := by
    change L.QW (L.auxEquiv hm (0, fun _ => 1)) ≠ 0
    rw [L.auxEquiv_inr hm, one_smul, ← bform_self]
    exact L.bform_w0 hm

/-- `V' ≅ W` for the auxiliary datum. -/
def auxIso (hm : 0 < L.m) : (L.auxDatum hm).QV.IsometryEquiv L.QW := L.auxIsoProd hm

end Aux

/-! ## Conjugation by an isometry `V' ≅ W` -/

section Transport

variable {L} {L' : LuoDatum F}

/-- **Conjugation by an isometry `V' ≅ W` matches `(SO(V'), so(V'), ½ tr)` with
`(SO(W), so(W), ½ tr)`.** -/
def isometryAlgEquivData (e : L'.QV.IsometryEquiv L.QW) :
    AlgEquivData L'.SOV L'.soV L'.bV L.SOW L.soW L.bW where
  Ψ := e.toLinearEquiv.conjAlgEquiv F
  mem_G_iff _ _ h := conjAlgEquiv_mem_SOu_iff e h
  mem_𝔤_iff Y := by
    rw [mem_soW_iff_isSkewAdjoint, mem_soV_iff_isSkewAdjoint]
    exact isSkewAdjoint_conjAlgEquiv_iff e Y
  map_b Y Z := by
    change ⅟(2 : F) • LinearMap.trace F L.W (e.toLinearEquiv.conjAlgEquiv F (L'.asV Y) *
      e.toLinearEquiv.conjAlgEquiv F (L'.asV Z)) =
        ⅟(2 : F) • LinearMap.trace F L'.V (L'.asV Y * L'.asV Z)
    rw [trace_conjAlgEquiv_mul e]

theorem isometryAlgEquivData_Ψ (e : L'.QV.IsometryEquiv L.QW) (Y : L'.EndV) :
    (isometryAlgEquivData e).Ψ Y = e.toLinearEquiv.conjAlgEquiv F Y := rfl

variable (e : L'.QV.IsometryEquiv L.QW)

theorem Ψ_mem_lieParW_iff (FV : IsotropicFlag L'.QV) (X : L'.EndV) :
    (isometryAlgEquivData e).Ψ X ∈ L.lieParW (FV.map e) ↔ X ∈ L'.lieParV FV := by
  exact and_congr ((isometryAlgEquivData e).mem_𝔤_iff X)
    (conjAlgEquiv_mem_endFlagStab_iff e FV (L'.asV X))

theorem Ψ_mem_lieUnipW_iff (FV : IsotropicFlag L'.QV) (X : L'.EndV) :
    (isometryAlgEquivData e).Ψ X ∈ L.lieUnipW (FV.map e) ↔ X ∈ L'.lieUnipV FV := by
  exact and_congr ((isometryAlgEquivData e).mem_𝔤_iff X)
    (conjAlgEquiv_mem_endFlagUnip_iff e FV (L'.asV X))

/-- The image of a proper parabolic subgroup of `SO(V')` is a proper parabolic subgroup of
`SO(W)`. -/
theorem isProperFlagW_map {FV : IsotropicFlag L'.QV} (hFV : L'.IsProperFlagV FV) :
    L.IsProperFlagW (FV.map e) := by
  obtain ⟨g, hg, hng⟩ := hFV
  refine ⟨Units.map (isometryAlgEquivData e).Ψ.toAlgHom.toMonoidHom g,
    ((isometryAlgEquivData e).mem_G_iff g _ rfl).mpr hg, fun H => hng fun i => ?_⟩
  exact (map_le_map_conjAlgEquiv_iff e (FV.sub i) (L'.asV g)).mp (H i)

/-- `Ψ : 𝔲_{P'}(F) ≅ 𝔲_P(F)` for the image `P` of the parabolic subgroup `P'` of `SO(V')`. -/
def isometryLieUnipEquiv (FV : IsotropicFlag L'.QV) :
    ↥(L'.lieUnipV FV) ≃ₜ+ ↥(L.lieUnipW (FV.map e)) where
  toFun N := ⟨(isometryAlgEquivData e).Ψ N, (Ψ_mem_lieUnipW_iff e FV _).mpr N.2⟩
  invFun N := ⟨(isometryAlgEquivData e).Ψ.symm N, (Ψ_mem_lieUnipW_iff e FV _).mp (by
    rw [AlgEquiv.apply_symm_apply]; exact N.2)⟩
  left_inv N := Subtype.ext ((isometryAlgEquivData e).Ψ.symm_apply_apply _)
  right_inv N := Subtype.ext ((isometryAlgEquivData e).Ψ.apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add (isometryAlgEquivData e).Ψ _ _)
  continuous_toFun :=
    ((isometryAlgEquivData e).continuous_Ψ.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((isometryAlgEquivData e).continuous_Ψ_symm.comp continuous_subtypeVal).subtype_mk _

@[simp] theorem coe_isometryLieUnipEquiv (FV : IsotropicFlag L'.QV) (N : ↥(L'.lieUnipV FV)) :
    ((isometryLieUnipEquiv e FV N : ↥(L.lieUnipW (FV.map e))) : L.EndW) =
      (isometryAlgEquivData e).Ψ N := rfl

/-- **Very cuspidal functions correspond**: if `f` is very cuspidal on `so(W)`, then `f ∘ Ψ` is
very cuspidal on `so(V')` (the proper parabolic subgroups of `SO(V')` and of `SO(W)` correspond
through `IsotropicFlag.map`, with their Lie algebras `𝔭` and `𝔲` and the Haar measures on `𝔲`). -/
theorem isVeryCuspidal_comp_lieEquiv {f : ↥L.soW → ℂ} (hf : L.IsVeryCuspidalW f) :
    L'.IsVeryCuspidal (fun X => f ((isometryAlgEquivData e).lieEquiv X)) := by
  set D := isometryAlgEquivData e
  refine ⟨hf.1.comp_isClosedEmbedding D.lieHomeomorph.isClosedEmbedding,
    fun FV hFV X hX μ hμ => ?_⟩
  have hX' : ((D.lieEquiv X : ↥L.soW) : L.EndW) ∈ L.lieParW (FV.map e) :=
    (Ψ_mem_lieParW_iff e FV X).mpr hX
  obtain ⟨hint, hzero⟩ := hf.2 (FV.map e) (isProperFlagW_map e hFV) (D.lieEquiv X) hX'
    (μ.map (isometryLieUnipEquiv e FV)) inferInstance
  set E := (isometryLieUnipEquiv e FV).toHomeomorph.toMeasurableEquiv
  have hE : μ.map (isometryLieUnipEquiv e FV) = μ.map E := rfl
  rw [hE, integrable_map_equiv E] at hint
  rw [hE, integral_map_equiv E] at hzero
  have hfun : ∀ N : ↥(L'.lieUnipV FV),
      f ⟨((D.lieEquiv X : ↥L.soW) : L.EndW) + ((E N : ↥(L.lieUnipW (FV.map e))) : L.EndW),
        L.soW.add_mem (D.lieEquiv X).2 (Submodule.mem_inf.1 (E N).2).1⟩ =
      f (D.lieEquiv ⟨(X : L'.EndV) + N, L'.soV.add_mem X.2 (Submodule.mem_inf.1 N.2).1⟩) :=
    fun N => congrArg f (Subtype.ext (map_add D.Ψ _ _).symm)
  simp only [Function.comp_def, hfun] at hint hzero
  exact ⟨hint, hzero⟩

/-- `f ∘ Ψ` extended by `0` is `f` extended by `0`, composed with `Ψ`. -/
theorem extV_comp_lieEquiv (f : ↥L.soW → ℂ) (Z : L'.EndV) :
    L'.extV (fun X => f ((isometryAlgEquivData e).lieEquiv X)) Z =
      L.extW f ((isometryAlgEquivData e).Ψ Z) := by
  unfold extV extW
  by_cases hZ : Z ∈ L'.soV
  · rw [dite_eq_left hZ, dite_eq_left (((isometryAlgEquivData e).mem_𝔤_iff Z).mpr hZ)]
    rfl
  · rw [dite_eq_right hZ, dite_eq_right (fun h => hZ (((isometryAlgEquivData e).mem_𝔤_iff Z).mp h))]

/-- **`θ_f` corresponds**: if `θ` is `θ_{f ∘ Ψ}` on `so(V')` for the Haar measure `(Ψ⁻¹)_* μH`
on `SO(V')`, then `θ ∘ Ψ⁻¹` is `θ_f` on `so(W)` for `μH`. -/
theorem isThetaFW1W_of_isThetaFW1 (ψ : NontrivialAddChar F) (μH : Measure ↥L.SOW)
    (f : ↥L.soW → ℂ) {θ : ↥L'.soV → ℂ}
    (hθ : L'.IsThetaFW1 ψ (μH.map (isometryAlgEquivData e).grpEquiv.symm)
      (fun X => f ((isometryAlgEquivData e).lieEquiv X)) θ) :
    L.IsThetaFW1W ψ μH f (fun Y => θ ((isometryAlgEquivData e).toG Y)) := by
  set D := isometryAlgEquivData e
  obtain ⟨hqc, hli, hcont, hpair⟩ := hθ
  have hsd := D.selfDualHaar_map ψ
  set E := D.lieHomeomorph.toMeasurableEquiv
  have hE : (selfDualHaar L'.soV L'.bV ψ).map D.lieEquiv =
      (selfDualHaar L'.soV L'.bV ψ).map E := rfl
  refine ⟨D.isLieQuasiCharacter L.conj_mem_soW ψ (fun X hX hss =>
    ⟨L'.restrictForm_lieCentralizer_soV_nondegenerate' hX hss,
      L'.isOpen_setOf_isRegularSS_lieCentralizer_soV hX hss,
      fun _ _ _ hμ hν => L'.isOrbitMeasure_unique_soV X hμ hν⟩) hqc, ?_, ?_, fun f' hf' => ?_⟩
  · rw [hsd]
    refine (locallyIntegrable_map_homeomorph D.lieHomeomorph).mpr ?_
    convert hli using 1
    funext Y
    change θ (D.lieEquiv.symm (D.lieEquiv Y)) = θ Y
    rw [LinearEquiv.symm_apply_apply]
  · refine hcont.comp D.continuous_toG.continuousOn fun Y hY => ?_
    change IsRegularSS L'.soV (D.Ψ.symm (Y : L.EndW))
    rw [← D.isRegularSS_iff', AlgEquiv.apply_symm_apply]
    exact hY
  · have htest : IsTestFn (fun X => f' (D.lieEquiv X)) :=
      hf'.comp_isClosedEmbedding D.lieHomeomorph.isClosedEmbedding
    have h1 := hpair _ htest
    rw [hsd, hE, integral_map_equiv E]
    have hl : ∀ X : ↥L'.soV, θ (D.toG (E X)) * f' (E X) = θ X * f' (D.lieEquiv X) := fun X => by
      change θ (D.lieEquiv.symm (D.lieEquiv X)) * _ = _
      rw [LinearEquiv.symm_apply_apply]
      rfl
    simp only [hl]
    have hG : μH.map D.grpEquiv.symm = μH.map D.grpEquiv.symm.toHomeomorph.toMeasurableEquiv :=
      rfl
    rw [h1, hG, integral_map_equiv D.grpEquiv.symm.toHomeomorph.toMeasurableEquiv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    beta_reduce
    rw [integral_map_equiv E]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    change L'.extV _ _ * f' (E X) = L.extW f _ * f' (E X)
    rw [extV_comp_lieEquiv]
    congr 2
    obtain ⟨g, rfl⟩ := D.grpEquiv.surjective h
    change D.Ψ (((D.grpEquiv.symm (D.grpEquiv g))⁻¹ : ↥L'.SOV) * (X : L'.EndV) *
      (D.grpEquiv.symm (D.grpEquiv g) : ↥L'.SOV)) = _
    rw [ContinuousMulEquiv.symm_apply_apply, map_mul, map_mul, ← D.coe_grpEquiv_inv,
      ← D.coe_grpEquiv]
    rfl

end Transport

/-! ## `dim W = 0` -/

section Zero

theorem subsingleton_EndW_of_m_eq_zero (hm : L.m = 0) : Subsingleton L.EndW := by
  have : Subsingleton L.W := ⟨fun x y => funext fun i => absurd i.2 (by omega)⟩
  exact ⟨fun X Y => LinearMap.ext fun _ => Subsingleton.elim _ _⟩

/-- **`θ_f` for `dim W = 0`**: `so(W) = 0`, `SO(W) = 1`, and `θ_f = vol(H) f(0)`. -/
theorem isThetaFW1W_of_m_eq_zero (hm : L.m = 0) (ψ : NontrivialAddChar F) (μH : Measure ↥L.SOW)
    (f : ↥L.soW → ℂ) : L.IsThetaFW1W ψ μH f (fun _ => (μH.real Set.univ : ℂ) * f 0) := by
  have := L.subsingleton_EndW_of_m_eq_zero hm
  have : Subsingleton ↥L.soW := ⟨fun Y Z => Subtype.ext (Subsingleton.elim _ _)⟩
  have : Finite ↥L.soW := Finite.of_subsingleton
  have hext : ∀ Z : L.EndW, L.extW f Z = f 0 := fun Z => by
    have hZ : Z ∈ L.soW := (Subsingleton.elim Z 0) ▸ L.soW.zero_mem
    unfold extW
    rw [dite_eq_left hZ]
    exact congrArg f (Subsingleton.elim _ _)
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology L.soW
  have := isModuleTopology_lieSubalgebra L.soW
  have := isTopologicalAddGroup_lieSubalgebra L.soW
  have hsd := isSelfDual_selfDualHaar_of_nondegenerate L.soW L.restrictForm_bW_nondegenerate ψ
  have := hsd.1
  have : IsFiniteMeasure (selfDualHaar L.soW L.bW ψ) :=
    ⟨Set.finite_univ.isCompact.measure_lt_top⟩
  refine ⟨⟨fun _ _ _ _ _ _ => rfl, fun X hss => ⟨fun _ => (μH.real Set.univ : ℂ) * f 0, ?_⟩⟩,
    (integrable_const _).locallyIntegrable, continuousOn_const, fun f' _ => ?_⟩
  · have : Subsingleton (NilOrbit (lieGrpCentralizer L.SOW (X : L.EndW))
        (lieCentralizer L.soW (X : L.EndW))) :=
      ⟨fun a b => Quotient.inductionOn₂ a b fun x y => by rw [Subsingleton.elim x y]⟩
    have : Finite (NilOrbit (lieGrpCentralizer L.SOW (X : L.EndW))
        (lieCentralizer L.soW (X : L.EndW))) := Finite.of_subsingleton
    refine ⟨Set.toFinite _, Set.univ, Filter.univ_mem, fun Y _ hYc hYr _ _ => ?_⟩
    rw [finsum_eq_single _ (HypVAux.zeroOrbit _ _) (fun O hO => (hO (Subsingleton.elim _ _)).elim),
      jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen _ _ _ ψ
        (L.restrictForm_lieCentralizer_soW_nondegenerate X.2 hss)
        (L.isOpen_setOf_isRegularSS_lieCentralizer_soW X.2 hss) hYc hYr, mul_one]
  · simp only [hext]
    rw [integral_const, integral_const_mul, integral_const_mul, Complex.real_smul, mul_assoc]

end Zero

/-! ## `θ_f` on `so(W)` -/

theorem not_isHypPlane_auxDatum (hm : 0 < L.m) (hW : ¬ IsHypPlane L.QW) :
    ¬ IsHypPlane (L.auxDatum hm).QV := fun h =>
  hW ⟨by rw [← (L.auxIso hm).toLinearEquiv.finrank_eq]; exact h.1,
    LeviAux.isNondeg_of_isometryEquiv (L.auxIso hm) h.2.1,
    by rw [← QuadClassify.wittIndex_eq_of_isometryEquiv (L.auxIso hm)]; exact h.2.2⟩

/-- **`θ_f` exists on `so(W)`** (Waldspurger 2010 §6.1, Lemme, pp. 1204–1205, for the group
`H = SO(W)`): for `W` not a hyperbolic plane, a Haar measure `μH` on `SO(W)(F)` and `f` very
cuspidal on `so(W)(F)`, there is `θ_f` with `IsThetaFW1W`.  For `dim W ≥ 1` this is
`waldspurger2010_lemme_6_1_exists_thetaF` for the auxiliary datum `V' ≅ W` (`auxDatum`),
transported by conjugation with the isometry (`isThetaFW1W_of_isThetaFW1`,
`isVeryCuspidal_comp_lieEquiv`); for `dim W = 0`, `θ_f = vol(H) f(0)`
(`isThetaFW1W_of_m_eq_zero`).  (For `W` a hyperbolic plane `SO(W)(F) ≅ F^×` is a noncompact
torus centralizing `so(W)`, so the orbital pairing diverges unless `f = 0`.) -/
theorem exists_isThetaFW1_soW (hW : ¬ IsHypPlane L.QW) (ψ : NontrivialAddChar F)
    (μH : Measure ↥L.SOW) (hμH : μH.IsHaarMeasure) (f : ↥L.soW → ℂ)
    (hf : L.IsVeryCuspidalW f) : ∃ τ : ↥L.soW → ℂ, L.IsThetaFW1W ψ μH f τ := by
  rcases Nat.eq_zero_or_pos L.m with hm | hm
  · exact ⟨_, L.isThetaFW1W_of_m_eq_zero hm ψ μH f⟩
  · have := hμH
    set e := L.auxIso hm
    obtain ⟨θ, hθ⟩ := waldspurger2010_lemme_6_1_exists_thetaF (L.auxDatum hm)
      (L.auxDatum hm).isNondeg_QV (L.not_isHypPlane_auxDatum hm hW) ψ
      (μH.map (isometryAlgEquivData e).grpEquiv.symm) inferInstance _
      (isVeryCuspidal_comp_lieEquiv e hf)
    exact ⟨_, isThetaFW1W_of_isThetaFW1 e ψ μH f hθ⟩

end LuoDatum

end GSpinGGP
