/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieHypW
import GSpinGGP.TraceFormula.SOLieFacts
import GSpinGGP.Foundations.ReflectionCharacter

/-!
# The measures of Waldspurger 2010, §7.2 (`W1Input`)

Waldspurger (*Une formule intégrale reliée à la conjecture locale de Gross–Prasad*, Compositio
Math. 146 (2010), arXiv:0902.1875v1, §7.2) uses Haar measures on `U(F)`, `H(F)` and
`U(F)H(F)` with `d(uh) = du dh`, and the quotient measure on `U(F)H(F)\G(F)`.  This file
constructs them (the fields `μU`, `μH`, `μUH`, `μUH_prod`, `m` of `W1Input`):

* `isClosed_Ubar`, `isClosed_Hbar'`, `isClosed_UHbar`: `U(F)`, `H(F)` and `U(F)H(F)` are closed
  in `G(F)`, hence locally compact; `exists_homeomorph_Ubar_prod_Hbar'`: `U(F) × H(F) ≅ U(F)H(F)`.
* `exists_haar_UHbar_prod`: `d(uh) = du dh` is a Haar measure (conjugation by `H(F)` preserves
  `du`, by a reflection argument and Cartan–Dieudonné); `exists_haar_Hbar'_of_UHbar`: every Haar
  measure on `U(F)H(F)` is `du dh` for the Haar measure `du` and some Haar measure `dh`.
* `modularCharacter_SOV_eq_one`, `isMulRightInvariant_haar_UHbar`: `G(F)` and `U(F)H(F)` are
  unimodular.
* `exists_isWeilMeasure_UHbar`: the quotient measure (axiom `weil_quotient_radon`).
* `nonempty_w1Input_of_isHypPlane_of_lie`: a `W1Input` exists for `W` a hyperbolic plane once the
  Lie-algebra measures `μ𝔥`, `μ𝔲` are given.
* `modularCharacter_SOu_eq_one`: `SO(Q)` is unimodular for every nondegenerate quadratic form `Q`
  (used for `G(F) = SO(V)(F)` here, and for `SO(W)(F)`).
-/

noncomputable section

open MeasureTheory Topology Filter Module
open scoped Pointwise

namespace GSpinGGP

namespace LuoDatum

/-! ## Unimodularity of `SO(Q)` -/

section SOUnimodular

variable {K U : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup U] [Module K U]
  [FiniteDimensional K U]

/-- `SO(Q) → (End U)ˣ`, as a map into `SOu Q`. -/
private def psiSOu (Q : QuadraticForm K U) :
    TauCeti.QuadraticMap.specialOrthogonalGroup Q →* ↥(SOu Q) where
  toFun g := ⟨(LinearMap.GeneralLinearGroup.generalLinearEquiv K U).symm g, by
    change (LinearMap.GeneralLinearGroup.generalLinearEquiv K U)
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv K U).symm g) ∈ SOGrp Q
    rw [MulEquiv.apply_symm_apply, SOGrp_eq_specialOrthogonalGroup]
    exact g.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp)

/-- Conjugation by an isometry `s` of `U`, as an endomorphism of `SOu Q`. -/
private def conjSOu {Q : QuadraticForm K U} (s : (Module.End K U)ˣ)
    (hs : ∀ v, Q ((s : Module.End K U) v) = Q v) : ↥(SOu Q) →* ↥(SOu Q) where
  toFun x := ⟨s * x * s⁻¹, conj_mem_SOu_of_isometry hs x.2⟩
  map_one' := Subtype.ext (by change s * 1 * s⁻¹ = 1; group)
  map_mul' x y := Subtype.ext (by
    change s * ((x : (Module.End K U)ˣ) * (y : (Module.End K U)ˣ)) * s⁻¹ =
      s * (x : (Module.End K U)ˣ) * s⁻¹ * (s * (y : (Module.End K U)ˣ) * s⁻¹)
    group)

/-- **`SO(Q)` is unimodular** for a nondegenerate quadratic form `Q`, for any group topology on
`(End U)ˣ` coming from a ring topology on `End U` that makes `SO(Q)` locally compact, Hausdorff and
second countable: the modular character is invariant under the continuous involution "conjugation
by a reflection `r_v`", which carries `r_v r_w` to `r_w r_v`; so it is trivial
(`eq_one_of_map_reflectionPair_comm`, from Cartan–Dieudonné). -/
theorem modularCharacter_SOu_eq_one [τ : TopologicalSpace (Module.End K U)]
    [hτ : IsTopologicalRing (Module.End K U)] {Q : QuadraticForm K U} (hQ : Q.Nondegenerate)
    [hlc : LocallyCompactSpace ↥(SOu Q)] [ht2 : T2Space ↥(SOu Q)]
    [hsc : SecondCountableTopology ↥(SOu Q)] [mS : MeasurableSpace ↥(SOu Q)]
    [hb : BorelSpace ↥(SOu Q)] (x : ↥(SOu Q)) :
    Measure.modularCharacter x = 1 := by
  have h := eq_one_of_map_reflectionPair_comm Q hQ
    ((Measure.modularCharacter : ↥(SOu Q) →* NNReal).comp (psiSOu Q))
    (fun v w _ _ => by
      set ρ : (Module.End K U)ˣ := (LinearMap.GeneralLinearGroup.generalLinearEquiv K U).symm
        (TauCeti.QuadraticMap.reflection Q v)
      have hρ : ∀ x, Q ((ρ : Module.End K U) x) = Q x := fun x => by
        change Q (TauCeti.QuadraticMap.reflection Q v x) = Q x
        exact (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.1
          (TauCeti.QuadraticMap.reflection_mem_orthogonalGroup Q v)) x
      have hρinv : ρ⁻¹ = ρ := by
        rw [← map_inv, TauCeti.QuadraticMap.reflection_inv]
      set σ := conjSOu ρ hρ
      have hσσ : ∀ q, σ (σ q) = q := fun q => Subtype.ext (by
        change ρ * (ρ * (q : (Module.End K U)ˣ) * ρ⁻¹) * ρ⁻¹ = q
        rw [hρinv, ← mul_assoc, ← mul_assoc, ← map_mul,
          TauCeti.QuadraticMap.reflection_mul_self, map_one, one_mul, mul_assoc, ← map_mul,
          TauCeti.QuadraticMap.reflection_mul_self, map_one, mul_one])
      have hσc : Continuous σ := Continuous.subtype_mk
        ((continuous_const.mul continuous_subtypeVal).mul continuous_const) _
      have e : σ (psiSOu Q (QuadraticMap.reflectionPairSpecialOrthogonal Q v w)) =
          psiSOu Q (QuadraticMap.reflectionPairSpecialOrthogonal Q w v) := Subtype.ext (by
        change (LinearMap.GeneralLinearGroup.generalLinearEquiv K U).symm
              (TauCeti.QuadraticMap.reflection Q v) *
            (LinearMap.GeneralLinearGroup.generalLinearEquiv K U).symm
              (TauCeti.QuadraticMap.reflection Q v * TauCeti.QuadraticMap.reflection Q w) *
            ((LinearMap.GeneralLinearGroup.generalLinearEquiv K U).symm
              (TauCeti.QuadraticMap.reflection Q v))⁻¹ =
          (LinearMap.GeneralLinearGroup.generalLinearEquiv K U).symm
            (TauCeti.QuadraticMap.reflection Q w * TauCeti.QuadraticMap.reflection Q v)
        rw [← map_inv, ← map_mul, ← map_mul, TauCeti.QuadraticMap.reflection_inv, ← mul_assoc,
          TauCeti.QuadraticMap.reflection_mul_self, one_mul])
      change Measure.modularCharacter (psiSOu Q _) = Measure.modularCharacter (psiSOu Q _)
      rw [← e, modularCharacter_apply_of_involutive σ hσc hσσ])
  have hx : (LinearMap.GeneralLinearGroup.generalLinearEquiv K U) (x : (Module.End K U)ˣ) ∈
      TauCeti.QuadraticMap.specialOrthogonalGroup Q := by
    rw [← SOGrp_eq_specialOrthogonalGroup]; exact x.2
  have e : psiSOu Q ⟨_, hx⟩ = x :=
    Subtype.ext (MulEquiv.symm_apply_apply (LinearMap.GeneralLinearGroup.generalLinearEquiv K U)
      (x : (Module.End K U)ˣ))
  rw [← e]
  exact DFunLike.congr_fun h _

end SOUnimodular

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## Closedness of `U(F)`, `H(F)` and `U(F)H(F)` -/

section Closed

theorem continuous_apply_endV (v : L.V) :
    Continuous fun X : L.EndV => L.asV X v :=
  IsModuleTopology.continuous_of_linearMap (LinearMap.applyₗ v : Module.End F L.V →ₗ[F] L.V)

theorem continuous_apply_unitV (v : L.V) :
    Continuous fun x : L.EndVˣ => L.asV (x : L.EndV) v :=
  (L.continuous_apply_endV v).comp Units.continuous_val

theorem isClosed_flagSub (k : ℕ) : IsClosed (L.flagSub k : Set L.V) :=
  Submodule.isClosed_of_finiteDimensional _

/-- **`N(F)` is closed in `GL(V)`**: `SO(V)(F)` is closed and the conditions on the flag are
closed conditions on `n`. -/
theorem isClosed_Nset : IsClosed (L.Nset : Set L.EndVˣ) := by
  have h1 : IsClosed {n : L.EndVˣ | ∀ k : ℕ, k < L.r → ∀ v ∈ L.flagSub (k + 1),
      L.asV (n : L.EndV) v - v ∈ L.flagSub k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun v =>
      isClosed_iInter fun _ =>
        (L.isClosed_flagSub k).preimage ((L.continuous_apply_unitV v).sub continuous_const)
  have h2 : IsClosed {n : L.EndVˣ | ∀ v ∈ (bform L.QV).orthogonal (L.flagSub L.r),
      L.asV (n : L.EndV) v - v ∈ L.flagSub L.r} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      (L.isClosed_flagSub L.r).preimage ((L.continuous_apply_unitV v).sub continuous_const)
  have e : (L.Nset : Set L.EndVˣ) = (L.SOV : Set L.EndVˣ) ∩
      {n : L.EndVˣ | ∀ k : ℕ, k < L.r → ∀ v ∈ L.flagSub (k + 1),
        L.asV (n : L.EndV) v - v ∈ L.flagSub k} ∩
      {n : L.EndVˣ | ∀ v ∈ (bform L.QV).orthogonal (L.flagSub L.r),
        L.asV (n : L.EndV) v - v ∈ L.flagSub L.r} := by
    ext n
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  exact (L.isClosed_SOV.inter h1).inter h2

/-- `U = N` (the closure in `UV` only makes `N` a `Subgroup`). -/
theorem UV_eq_NsetSub : L.UV = L.NsetSub := Subgroup.closure_eq L.NsetSub

theorem isClosed_UV : IsClosed (L.UV : Set L.EndVˣ) := by
  rw [L.UV_eq_NsetSub]; exact L.isClosed_Nset

/-- **`U(F)` is closed in `G(F)`**. -/
theorem isClosed_Ubar : IsClosed (L.Ubar : Set ↥L.SOV) :=
  L.isClosed_UV.preimage continuous_subtypeVal

/-- **`H = SO(W)`, embedded in `GL(V)` by `g ↦ g ⊕ 1`, is the set of `u ∈ SO(V)` fixing `D ⊕ Z`
pointwise and preserving `W`.** -/
theorem mem_HV_iff {u : L.EndVˣ} : u ∈ L.HV ↔ u ∈ L.SOV ∧
    (∀ z : L.Zs, L.asV (u : L.EndV) (0, z) = (0, z)) ∧
    ∀ w : L.W, (L.asV (u : L.EndV) (w, 0)).2 = 0 := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨L.extU_mem_SOu hg, fun z => ?_, fun w => rfl⟩
    change L.extGrp (L.asW (g : L.EndW)) (0, z) = (0, z)
    rw [extGrp_apply, map_zero]
  · rintro ⟨hSO, hz, hw⟩
    set A : Module.End F L.W :=
      (LinearMap.fst F L.W L.Zs).comp ((L.asV (u : L.EndV)).comp (LinearMap.inl F L.W L.Zs))
    have hu : L.asV (u : L.EndV) = L.extGrp A := by
      refine LinearMap.ext fun v => ?_
      obtain ⟨w, z⟩ := v
      have e : ((w, z) : L.V) = (w, 0) + (0, z) := by simp
      rw [e, map_add, hz, extGrp_apply]
      refine Prod.ext ?_ ?_
      · simp [A]
      · simp [hw w]
    have hdet : LinearMap.det A = 1 := by
      have h := hSO.2
      change LinearMap.det (L.asV (u : L.EndV)) = 1 at h
      rw [hu, show L.extGrp A = LinearMap.prodMap A 1 from rfl, LinearMap.det_prodMap,
        map_one, mul_one] at h
      exact h
    have hA : IsUnit A := (LinearMap.isUnit_iff_isUnit_det A).2 (by rw [hdet]; exact isUnit_one)
    refine ⟨hA.unit, ⟨fun w => ?_, hdet⟩, Units.ext ?_⟩
    · have h := hSO.1 (w, 0)
      change L.QV (L.asV (u : L.EndV) (w, 0)) = L.QV (w, 0) at h
      rw [hu, extGrp_apply] at h
      simpa using h
    · change L.extGrp A = L.asV (u : L.EndV)
      exact hu.symm

/-- **`H(F)` is closed in `GL(V)`** (`mem_HV_iff`). -/
theorem isClosed_HV : IsClosed (L.HV : Set L.EndVˣ) := by
  have e : (L.HV : Set L.EndVˣ) = (L.SOV : Set L.EndVˣ) ∩
      {u : L.EndVˣ | ∀ z : L.Zs, L.asV (u : L.EndV) (0, z) = (0, z)} ∩
      {u : L.EndVˣ | ∀ w : L.W, (L.asV (u : L.EndV) (w, 0)).2 = 0} := by
    ext u
    rw [SetLike.mem_coe, L.mem_HV_iff]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  refine (L.isClosed_SOV.inter ?_).inter ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_eq (L.continuous_apply_unitV _) continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w =>
      isClosed_eq (continuous_snd.comp (L.continuous_apply_unitV _)) continuous_const

/-- **`H(F)` is closed in `G(F)`**. -/
theorem isClosed_Hbar' : IsClosed (L.Hbar' : Set ↥L.SOV) :=
  L.isClosed_HV.preimage continuous_subtypeVal

/-- `H` normalizes `U` (`extU_conj_mem_Nset`). -/
theorem HV_le_normalizer : L.HV ≤ Subgroup.normalizer (L.UV : Set L.EndVˣ) := by
  rintro _ ⟨g, hg, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  intro n
  rw [L.UV_eq_NsetSub]
  constructor
  · exact L.extU_conj_mem_Nset hg
  · intro h
    have h' : L.extU g⁻¹ * (L.extU g * n * (L.extU g)⁻¹) * (L.extU g⁻¹)⁻¹ ∈ L.NsetSub :=
      L.extU_conj_mem_Nset ((SOu L.QW).inv_mem hg) h
    have e : L.extU g⁻¹ * (L.extU g * n * (L.extU g)⁻¹) * (L.extU g⁻¹)⁻¹ = n := by
      rw [map_inv]; group
    rw [e] at h'
    exact h'

/-- **`U H = U · H`** as a set. -/
theorem coe_UHV : (L.UHV : Set L.EndVˣ) = (L.UV : Set L.EndVˣ) * (L.HV : Set L.EndVˣ) := by
  have e : L.UHV = L.UV ⊔ L.HV := by
    have e0 : L.UHV = Subgroup.closure ((L.HV : Set L.EndVˣ) ∪ (L.UV : Set L.EndVˣ)) := by
      rw [L.UV_eq_NsetSub]; rfl
    rw [e0, Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq, sup_comm]
  rw [e, Subgroup.coe_mul_of_right_le_normalizer_left _ _ L.HV_le_normalizer]

theorem mem_UHV_iff {x : L.EndVˣ} :
    x ∈ L.UHV ↔ ∃ n ∈ L.UV, ∃ g ∈ L.SOW, x = n * L.extU g := by
  rw [← SetLike.mem_coe, L.coe_UHV]
  constructor
  · rintro ⟨n, hn, _, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨n, hn, g, hg, rfl⟩
  · rintro ⟨n, hn, g, hg, rfl⟩
    exact ⟨n, hn, _, ⟨g, hg, rfl⟩, rfl⟩

private theorem continuous_comprLie : Continuous fun X : L.EndV => L.comprLie (L.asV X) :=
  IsModuleTopology.continuous_of_linearMap L.comprLie

/-- For `n ∈ U`, the compression of `n (A ⊕ 1)` to `W` is `A`. -/
theorem comprLie_mul_extGrp {n : L.EndVˣ} (hn : n ∈ L.UV) (A : Module.End F L.W) :
    L.comprLie (L.asV (n : L.EndV) * L.extGrp A) = A := by
  rw [L.UV_eq_NsetSub] at hn
  refine LinearMap.ext fun w => ?_
  rw [comprLie_apply, mul_apply_eq_comp, extGrp_apply]
  have h := hn.2.2 _ (L.inl_mem_orthogonal_flagSub (A w))
  have h0 := L.fst_eq_zero_of_mem_flagSub h
  rw [Prod.fst_sub, sub_eq_zero] at h0
  exact h0

/-- The inverse of `n (g ⊕ 1)` is `n' (g⁻¹ ⊕ 1)` with `n' ∈ U`. -/
private theorem inv_mul_extU_eq {n : L.EndVˣ} (hn : n ∈ L.UV) {g : L.EndWˣ} (hg : g ∈ L.SOW) :
    ∃ n' ∈ L.UV, (n * L.extU g)⁻¹ = n' * L.extU g⁻¹ := by
  refine ⟨L.extU g⁻¹ * n⁻¹ * (L.extU g⁻¹)⁻¹, ?_, ?_⟩
  · rw [L.UV_eq_NsetSub] at hn ⊢
    exact L.extU_conj_mem_Nset ((SOu L.QW).inv_mem hg) (L.NsetSub.inv_mem hn)
  · simp [mul_assoc]

/-- The closed conditions on endomorphisms of `V` cutting out `N`. -/
private def nEnd : Set (Module.End F L.V) :=
  {X | (∀ v, L.QV (X v) = L.QV v) ∧ LinearMap.det X = 1 ∧
    (∀ k : ℕ, k < L.r → ∀ v ∈ L.flagSub (k + 1), X v - v ∈ L.flagSub k) ∧
    ∀ v ∈ (bform L.QV).orthogonal (L.flagSub L.r), X v - v ∈ L.flagSub L.r}

/-- The closed conditions on endomorphisms of `W` cutting out `SO(W)`. -/
private def soEndW : Set (Module.End F L.W) :=
  {A | (∀ w, L.QW (A w) = L.QW w) ∧ LinearMap.det A = 1}

private theorem isClosed_nEnd : IsClosed (nEnd L) := by
  have hQ := L.QV.isClosed_setOfPred_forall_map_app L.QV.continuous
  have hdet : IsClosed {X : Module.End F L.V | LinearMap.det X = 1} :=
    isClosed_eq TauCeti.continuous_linearMap_det continuous_const
  have hev : ∀ v : L.V, Continuous fun X : Module.End F L.V => X v - v := fun v =>
    (IsModuleTopology.continuous_of_linearMap (LinearMap.applyₗ v :
      Module.End F L.V →ₗ[F] L.V)).sub continuous_const
  have h1 : IsClosed {X : Module.End F L.V | ∀ k : ℕ, k < L.r → ∀ v ∈ L.flagSub (k + 1),
      X v - v ∈ L.flagSub k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun v =>
      isClosed_iInter fun _ => (L.isClosed_flagSub k).preimage (hev v)
  have h2 : IsClosed {X : Module.End F L.V | ∀ v ∈ (bform L.QV).orthogonal (L.flagSub L.r),
      X v - v ∈ L.flagSub L.r} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      (L.isClosed_flagSub L.r).preimage (hev v)
  have e : nEnd L = {X | ∀ v, L.QV (X v) = L.QV v} ∩ {X | LinearMap.det X = 1} ∩
      {X : Module.End F L.V | ∀ k : ℕ, k < L.r → ∀ v ∈ L.flagSub (k + 1),
        X v - v ∈ L.flagSub k} ∩
      {X : Module.End F L.V | ∀ v ∈ (bform L.QV).orthogonal (L.flagSub L.r),
        X v - v ∈ L.flagSub L.r} := by
    ext X
    exact ⟨fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩,
      fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  exact ((hQ.inter hdet).inter h1).inter h2

private theorem isClosed_soEndW : IsClosed (soEndW L) :=
  (L.QW.isClosed_setOfPred_forall_map_app L.QW.continuous).inter
    (isClosed_eq TauCeti.continuous_linearMap_det continuous_const)

private theorem continuous_extGrp :
    Continuous (L.extGrp : Module.End F L.W → Module.End F L.V) := by
  have e : (L.extGrp : Module.End F L.W → Module.End F L.V) =
      fun A => L.extLie A + L.extGrp 0 := by
    funext A
    refine LinearMap.ext fun v => ?_
    simp [extGrp_apply, extLie_apply]
  rw [e]
  exact (IsModuleTopology.continuous_of_linearMap L.extLie).add continuous_const

/-- The compressions to `W` of `x` and `x⁻¹`. -/
private def cW (x : L.EndVˣ) : Module.End F L.W := L.comprLie (L.asV (x : L.EndV))

private def cW' (x : L.EndVˣ) : Module.End F L.W :=
  L.comprLie (L.asV ((x⁻¹ : L.EndVˣ) : L.EndV))

private theorem continuous_cW : Continuous (cW L) :=
  (continuous_comprLie L).comp Units.continuous_val

private theorem continuous_cW' : Continuous (cW' L) :=
  (continuous_comprLie L).comp (Units.continuous_coe_inv (M := L.EndV))

private theorem cW_mul_extU {n : L.EndVˣ} (hn : n ∈ L.UV) (g : L.EndWˣ) :
    cW L (n * L.extU g) = L.asW (g : L.EndW) :=
  comprLie_mul_extGrp L hn _

private theorem cW'_mul_extU {n : L.EndVˣ} (hn : n ∈ L.UV) {g : L.EndWˣ} (hg : g ∈ L.SOW) :
    cW' L (n * L.extU g) = L.asW ((g⁻¹ : L.EndWˣ) : L.EndW) := by
  obtain ⟨n', hn', hinv⟩ := L.inv_mul_extU_eq hn hg
  change L.comprLie (L.asV (((n * L.extU g)⁻¹ : L.EndVˣ) : L.EndV)) = _
  rw [hinv]
  exact comprLie_mul_extGrp L hn' _

/-- **`U(F)H(F)` is closed in `GL(V)`.**  For `x = n (g ⊕ 1)` with `n ∈ N`, `g ∈ SO(W)`, the
compression of `x` to `W` is `g` (`n` acts trivially on `Z_r^⊥ / Z_r ⊇ W`) and that of `x⁻¹`
is `g⁻¹`; so `U H` is the set of `x` with `pr_W x⁻¹ ι_W · pr_W x ι_W = 1`, `pr_W x ι_W ∈ SO(W)`
and `x (pr_W x⁻¹ ι_W ⊕ 1) ∈ N`, closed conditions on `x`. -/
theorem isClosed_UHV : IsClosed (L.UHV : Set L.EndVˣ) := by
  set c : L.EndVˣ → Module.End F L.W := cW L
  set c' : L.EndVˣ → Module.End F L.W := cW' L
  have hc : Continuous c := continuous_cW L
  have hc' : Continuous c' := continuous_cW' L
  set S : Set L.EndVˣ := {x | c' x * c x = 1} ∩ c ⁻¹' soEndW L ∩
    (fun x => L.asV (x : L.EndV) * L.extGrp (c' x)) ⁻¹' nEnd L
  have hS : IsClosed S := by
    refine ((isClosed_eq (hc'.mul hc) continuous_const).inter
      ((isClosed_soEndW L).preimage hc)).inter ((isClosed_nEnd L).preimage ?_)
    exact (Units.continuous_val (M := L.EndV)).mul ((continuous_extGrp L).comp hc')
  suffices h : (L.UHV : Set L.EndVˣ) = S by rw [h]; exact hS
  ext x
  rw [SetLike.mem_coe, L.mem_UHV_iff]
  constructor
  · rintro ⟨n, hn, g, hg, rfl⟩
    have hcx : c (n * L.extU g) = L.asW (g : L.EndW) := cW_mul_extU L hn g
    have hcx' : c' (n * L.extU g) = L.asW ((g⁻¹ : L.EndWˣ) : L.EndW) := cW'_mul_extU L hn hg
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change c' _ * c _ = 1
      rw [hcx, hcx']
      exact Units.inv_mul g
    · change c _ ∈ soEndW L
      rw [hcx]
      exact ⟨hg.1, hg.2⟩
    · change L.asV ((n * L.extU g : L.EndVˣ) : L.EndV) * L.extGrp (c' _) ∈ nEnd L
      rw [hcx']
      have e : L.asV ((n * L.extU g : L.EndVˣ) : L.EndV) *
          L.extGrp (L.asW ((g⁻¹ : L.EndWˣ) : L.EndW)) = L.asV (n : L.EndV) := by
        change L.asV (n : L.EndV) * L.extGrp (L.asW (g : L.EndW)) *
          L.extGrp (L.asW ((g⁻¹ : L.EndWˣ) : L.EndW)) = _
        rw [mul_assoc, ← map_mul, show L.asW (g : L.EndW) * L.asW ((g⁻¹ : L.EndWˣ) : L.EndW) = 1
          from Units.mul_inv g, map_one, mul_one]
      rw [e]
      rw [L.UV_eq_NsetSub] at hn
      exact ⟨hn.1.1, hn.1.2, hn.2.1, hn.2.2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨hQ, hdet, hf1, hf2⟩ := h3
    set X := L.asV (x : L.EndV) * L.extGrp (c' x) with hX
    have hXu : IsUnit X :=
      (LinearMap.isUnit_iff_isUnit_det X).2 (by rw [hdet]; exact isUnit_one)
    have hAu : IsUnit (c x) :=
      (LinearMap.isUnit_iff_isUnit_det _).2 (by rw [h2.2]; exact isUnit_one)
    refine ⟨hXu.unit, ?_, hAu.unit, ⟨h2.1, h2.2⟩, Units.ext ?_⟩
    · rw [L.UV_eq_NsetSub]
      exact ⟨⟨hQ, hdet⟩, hf1, hf2⟩
    change L.asV (x : L.EndV) = X * L.extGrp (c x)
    rw [hX, mul_assoc, ← map_mul, show c' x * c x = 1 from h1, map_one, mul_one]

/-- **`U(F)H(F)` is closed in `G(F)`**. -/
theorem isClosed_UHbar : IsClosed (L.UHbar : Set ↥L.SOV) :=
  L.isClosed_UHV.preimage continuous_subtypeVal

end Closed

/-! ## Topological instances -/

section Instances

instance instSecondCountableTopologySOV : SecondCountableTopology ↥L.SOV :=
  subgroup_secondCountableTopology F L.EndV L.SOV

instance instLocallyCompactSpaceUbar : LocallyCompactSpace ↥L.Ubar :=
  L.isClosed_Ubar.locallyCompactSpace

instance instLocallyCompactSpaceHbar' : LocallyCompactSpace ↥L.Hbar' :=
  L.isClosed_Hbar'.locallyCompactSpace

instance instLocallyCompactSpaceUHbar : LocallyCompactSpace ↥L.UHbar :=
  L.isClosed_UHbar.locallyCompactSpace

instance instSecondCountableTopologyUbar : SecondCountableTopology ↥L.Ubar :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance instSecondCountableTopologyHbar' : SecondCountableTopology ↥L.Hbar' :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance instSecondCountableTopologyUHbar : SecondCountableTopology ↥L.UHbar :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

example : IsTopologicalGroup ↥L.UHbar := inferInstance
example : T2Space ↥L.UHbar := inferInstance

end Instances

/-! ## `U(F) × H(F) ≅ U(F)H(F)` -/

section Decomp

private theorem decomp (x : ↥L.UHbar) :
    ∃ n ∈ L.UV, ∃ g ∈ L.SOW, ((x : ↥L.SOV) : L.EndVˣ) = n * L.extU g :=
  L.mem_UHV_iff.1 x.2

/-- The `SO(W)`-component of an element of `U(F)H(F)`. -/
private def gW (x : ↥L.UHbar) : L.EndWˣ where
  val := cW L ((x : ↥L.SOV) : L.EndVˣ)
  inv := cW' L ((x : ↥L.SOV) : L.EndVˣ)
  val_inv := by
    obtain ⟨n, hn, g, hg, hx⟩ := decomp L x
    change cW L ((x : ↥L.SOV) : L.EndVˣ) * cW' L ((x : ↥L.SOV) : L.EndVˣ) =
      (1 : Module.End F L.W)
    rw [hx, cW_mul_extU L hn, cW'_mul_extU L hn hg]
    exact Units.mul_inv g
  inv_val := by
    obtain ⟨n, hn, g, hg, hx⟩ := decomp L x
    change cW' L ((x : ↥L.SOV) : L.EndVˣ) * cW L ((x : ↥L.SOV) : L.EndVˣ) =
      (1 : Module.End F L.W)
    rw [hx, cW_mul_extU L hn, cW'_mul_extU L hn hg]
    exact Units.inv_mul g

private theorem gW_eq {x : ↥L.UHbar} {n : L.EndVˣ} (hn : n ∈ L.UV) {g : L.EndWˣ}
    (hx : ((x : ↥L.SOV) : L.EndVˣ) = n * L.extU g) : gW L x = g :=
  Units.ext (by change cW L _ = _; rw [hx, cW_mul_extU L hn]; rfl)

/-- **`(u, h) ↦ u h` is a homeomorphism `U(F) × H(F) ≅ U(F)H(F)`** (W1 §7.2: `H` normalizes `U`
and `U ∩ H = 1`): the `H`-component of `x = u h` is the compression of `x` to `W`, a continuous
function of `x` (`isClosed_UHV`). -/
theorem exists_homeomorph_Ubar_prod_Hbar' :
    ∃ e : ↥L.Ubar × ↥L.Hbar' ≃ₜ ↥L.UHbar, ∀ p, e p =
      Subgroup.inclusion L.Ubar_le_UHbar p.1 * Subgroup.inclusion L.Hbar'_le_UHbar p.2 := by
  have hgW : ∀ x : ↥L.UHbar, gW L x ∈ L.SOW := fun x => by
    obtain ⟨n, hn, g, hg, hx⟩ := decomp L x
    rw [gW_eq L hn hx]
    exact hg
  let hpart : ↥L.UHbar → ↥L.Hbar' := fun x =>
    ⟨⟨L.extU (gW L x), L.extU_mem_SOu (hgW x)⟩, ⟨gW L x, hgW x, rfl⟩⟩
  have hhpart : Continuous hpart := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    rw [Units.continuous_iff]
    exact ⟨(continuous_extGrp L).comp
        ((continuous_cW L).comp (continuous_subtypeVal.comp continuous_subtypeVal)),
      (continuous_extGrp L).comp
        ((continuous_cW' L).comp (continuous_subtypeVal.comp continuous_subtypeVal))⟩
  have hu : ∀ x : ↥L.UHbar, (x : ↥L.SOV) * ((hpart x : ↥L.SOV))⁻¹ ∈ L.Ubar := fun x => by
    obtain ⟨n, hn, g, hg, hx⟩ := decomp L x
    change ((x : ↥L.SOV) : L.EndVˣ) * (L.extU (gW L x))⁻¹ ∈ L.UV
    rw [gW_eq L hn hx, hx, mul_inv_cancel_right]
    exact hn
  let upart : ↥L.UHbar → ↥L.Ubar := fun x => ⟨(x : ↥L.SOV) * ((hpart x : ↥L.SOV))⁻¹, hu x⟩
  have hupart : Continuous upart :=
    Continuous.subtype_mk (continuous_subtypeVal.mul
      (continuous_subtypeVal.comp hhpart).inv) _
  have hpart_mul : ∀ p : ↥L.Ubar × ↥L.Hbar',
      hpart (Subgroup.inclusion L.Ubar_le_UHbar p.1 * Subgroup.inclusion L.Hbar'_le_UHbar p.2) =
        p.2 := by
    rintro ⟨u, h⟩
    obtain ⟨g, hg, hgh⟩ := h.2
    replace hgh : L.extU g = ((h : ↥L.SOV) : L.EndVˣ) := hgh
    have hx : (((Subgroup.inclusion L.Ubar_le_UHbar u * Subgroup.inclusion L.Hbar'_le_UHbar h :
        ↥L.UHbar) : ↥L.SOV) : L.EndVˣ) = ((u : ↥L.SOV) : L.EndVˣ) * L.extU g := by
      change ((u : ↥L.SOV) : L.EndVˣ) * ((h : ↥L.SOV) : L.EndVˣ) = _
      rw [← hgh]
    refine Subtype.ext (Subtype.ext ?_)
    change L.extU (gW L _) = ((h : ↥L.SOV) : L.EndVˣ)
    rw [gW_eq L u.2 hx, hgh]
  refine ⟨{ toFun := fun p => Subgroup.inclusion L.Ubar_le_UHbar p.1 *
              Subgroup.inclusion L.Hbar'_le_UHbar p.2
            invFun := fun x => (upart x, hpart x)
            left_inv := fun p => ?_
            right_inv := fun x => ?_
            continuous_toFun := ?_
            continuous_invFun := hupart.prodMk hhpart }, fun p => rfl⟩
  · refine Prod.ext ?_ (hpart_mul p)
    refine Subtype.ext ?_
    change (_ : ↥L.SOV) * ((hpart _ : ↥L.SOV))⁻¹ = (p.1 : ↥L.SOV)
    rw [hpart_mul p]
    change (p.1 : ↥L.SOV) * (p.2 : ↥L.SOV) * (p.2 : ↥L.SOV)⁻¹ = _
    rw [mul_inv_cancel_right]
  · refine Subtype.ext ?_
    change (x : ↥L.SOV) * ((hpart x : ↥L.SOV))⁻¹ * (hpart x : ↥L.SOV) = x
    rw [inv_mul_cancel_right]
  · exact ((Subgroup.continuous_inclusion _).comp continuous_fst).mul
      ((Subgroup.continuous_inclusion _).comp continuous_snd)

end Decomp

/-! ## Conjugation by `O(W)` -/

section Conj

/-- **`O(W)` normalizes `N`**: `extU_conj_mem_Nset` for any isometry `g` of `W`. -/
theorem extU_conj_mem_Nset_of_isometry {g : (Module.End F L.W)ˣ}
    (hg : ∀ w, L.QW ((g : Module.End F L.W) w) = L.QW w)
    {n : (Module.End F L.V)ˣ} (hn : n ∈ L.Nset) :
    Units.map L.extGrp g * n * (Units.map L.extGrp g)⁻¹ ∈ L.Nset := by
  set e := Units.map L.extGrp g with he_def
  -- `e n e⁻¹ v - v = e (n u - u)` with `u = e⁻¹ v`.
  have key : ∀ v : L.V, ((e * n * e⁻¹ : (Module.End F L.V)ˣ) : Module.End F L.V) v - v =
      (e : Module.End F L.V) ((n : Module.End F L.V)
          (((e⁻¹ : (Module.End F L.V)ˣ) : Module.End F L.V) v) -
        ((e⁻¹ : (Module.End F L.V)ˣ) : Module.End F L.V) v) := by
    intro v
    rw [map_sub, ← mul_apply_eq_comp (e : Module.End F L.V)
      ((e⁻¹ : (Module.End F L.V)ˣ) : Module.End F L.V), Units.mul_inv, one_apply_eq_self]
    rfl
  have he_val : (e : Module.End F L.V) = L.extGrp (g : Module.End F L.W) := rfl
  have heinv_val : ((e⁻¹ : (Module.End F L.V)ˣ) : Module.End F L.V) =
      L.extGrp ((g⁻¹ : (Module.End F L.W)ˣ) : Module.End F L.W) := by
    rw [he_def, ← map_inv]; rfl
  refine ⟨conj_mem_SOu_of_isometry (fun v => by
      change L.QV (L.extGrp (g : Module.End F L.W) v) = L.QV v
      rw [extGrp_apply]; simp [hg]) hn.1,
    fun k hk v hv => ?_, fun v hv => ?_⟩
  · rw [key, heinv_val, L.extGrp_apply_of_mem_flagSub _ hv, he_val]
    have h := hn.2.1 k hk v hv
    rw [L.extGrp_apply_of_mem_flagSub _ h]
    exact h
  · rw [key, heinv_val, he_val]
    have h := hn.2.2 _
      (L.extGrp_apply_mem_orthogonal ((g⁻¹ : (Module.End F L.W)ˣ) : Module.End F L.W) hv)
    rw [L.extGrp_apply_of_mem_flagSub _ h]
    exact h


/-- `O(W)` normalizes `U` (`extU_conj_mem_Nset_of_isometry`). -/
theorem extU_mem_normalizer_of_isometry {g : L.EndWˣ}
    (hg : ∀ w, L.QW (L.asW (g : L.EndW) w) = L.QW w) :
    L.extU g ∈ Subgroup.normalizer (L.UV : Set L.EndVˣ) := by
  have hg' : ∀ w, L.QW (L.asW ((g⁻¹ : L.EndWˣ) : L.EndW) w) = L.QW w := fun w => by
    have e : L.asW (g : L.EndW) (L.asW ((g⁻¹ : L.EndWˣ) : L.EndW) w) = w := by
      change L.asW ((g * g⁻¹ : L.EndWˣ) : L.EndW) w = w
      rw [mul_inv_cancel]; rfl
    conv_rhs => rw [← e]
    rw [hg]
  rw [Subgroup.mem_normalizer_iff]
  intro n
  rw [L.UV_eq_NsetSub]
  constructor
  · exact L.extU_conj_mem_Nset_of_isometry hg
  · intro h
    have h' : L.extU g⁻¹ * (L.extU g * n * (L.extU g)⁻¹) * (L.extU g⁻¹)⁻¹ ∈ L.NsetSub :=
      L.extU_conj_mem_Nset_of_isometry hg' h
    have e : L.extU g⁻¹ * (L.extU g * n * (L.extU g)⁻¹) * (L.extU g⁻¹)⁻¹ = n := by
      rw [map_inv]; group
    rw [e] at h'
    exact h'

end Conj

/-! ## Conjugation by `H(F)` preserves the Haar measures of `U(F)` -/

section HaarU

theorem UV_le_SOV : L.UV ≤ L.SOV := by
  rw [L.UV_eq_NsetSub]; exact fun _ hn => hn.1

private theorem conj_mem_UV (s : Subgroup.normalizer (L.UV : Set L.EndVˣ)) {x : L.EndVˣ}
    (hx : x ∈ L.UV) : (s : L.EndVˣ) * x * (s : L.EndVˣ)⁻¹ ∈ L.UV :=
  (Subgroup.mem_normalizer_iff.1 s.2 x).1 hx

/-- Conjugation by an element of the normalizer of `U` in `GL(V)`, as an automorphism of
`U(F)`. -/
private def conjUbar (s : Subgroup.normalizer (L.UV : Set L.EndVˣ)) : ↥L.Ubar ≃ₜ* ↥L.Ubar where
  toFun x := ⟨⟨(s : L.EndVˣ) * ((x : ↥L.SOV) : L.EndVˣ) * (s : L.EndVˣ)⁻¹,
    L.UV_le_SOV (conj_mem_UV L s x.2)⟩, conj_mem_UV L s x.2⟩
  invFun x := ⟨⟨((s⁻¹ : Subgroup.normalizer (L.UV : Set L.EndVˣ)) : L.EndVˣ) *
      ((x : ↥L.SOV) : L.EndVˣ) * ((s⁻¹ : Subgroup.normalizer (L.UV : Set L.EndVˣ)) : L.EndVˣ)⁻¹,
    L.UV_le_SOV (conj_mem_UV L s⁻¹ x.2)⟩, conj_mem_UV L s⁻¹ x.2⟩
  left_inv x := by
    refine Subtype.ext (Subtype.ext ?_)
    change ((s : L.EndVˣ))⁻¹ * ((s : L.EndVˣ) * _ * (s : L.EndVˣ)⁻¹) * ((s : L.EndVˣ))⁻¹⁻¹ = _
    group
  right_inv x := by
    refine Subtype.ext (Subtype.ext ?_)
    change (s : L.EndVˣ) * (((s : L.EndVˣ))⁻¹ * _ * ((s : L.EndVˣ))⁻¹⁻¹) * (s : L.EndVˣ)⁻¹ = _
    group
  map_mul' x y := by
    refine Subtype.ext (Subtype.ext ?_)
    change (s : L.EndVˣ) * (((x : ↥L.SOV) : L.EndVˣ) * ((y : ↥L.SOV) : L.EndVˣ)) *
      (s : L.EndVˣ)⁻¹ = (s : L.EndVˣ) * ((x : ↥L.SOV) : L.EndVˣ) * (s : L.EndVˣ)⁻¹ *
        ((s : L.EndVˣ) * ((y : ↥L.SOV) : L.EndVˣ) * (s : L.EndVˣ)⁻¹)
    group
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_const.mul (continuous_subtypeVal.comp continuous_subtypeVal)).mul
      continuous_const) _) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_const.mul (continuous_subtypeVal.comp continuous_subtypeVal)).mul
      continuous_const) _) _

/-- The factor by which conjugation by `s` scales the Haar measures of `U(F)`. -/
private def haarCharU : Subgroup.normalizer (L.UV : Set L.EndVˣ) →* NNReal where
  toFun s := mulEquivHaarChar (conjUbar L s)
  map_one' := by
    have e : conjUbar L 1 = ContinuousMulEquiv.refl _ := by
      refine ContinuousMulEquiv.ext fun x => Subtype.ext (Subtype.ext ?_)
      change (1 : L.EndVˣ) * _ * (1 : L.EndVˣ)⁻¹ = _
      group
      rfl
    rw [e, mulEquivHaarChar_refl]
  map_mul' s t := by
    have e : conjUbar L (s * t) = (conjUbar L t).trans (conjUbar L s) := by
      refine ContinuousMulEquiv.ext fun x => Subtype.ext (Subtype.ext ?_)
      change (s : L.EndVˣ) * (t : L.EndVˣ) * _ * ((s : L.EndVˣ) * (t : L.EndVˣ))⁻¹ =
        (s : L.EndVˣ) * ((t : L.EndVˣ) * _ * (t : L.EndVˣ)⁻¹) * (s : L.EndVˣ)⁻¹
      group
    rw [e, mulEquivHaarChar_trans, mul_comm]

private theorem haarCharU_conj (s t : Subgroup.normalizer (L.UV : Set L.EndVˣ)) :
    haarCharU L (s * t * s⁻¹) = haarCharU L t := by
  rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- `Aut(W) → GL(V)`, `g ↦ g ⊕ 1`. -/
private def extLE : (L.W ≃ₗ[F] L.W) →* L.EndVˣ :=
  L.extU.comp ((LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W).symm.toMonoidHom :
    (L.W ≃ₗ[F] L.W) →* L.EndWˣ)

/-- `SO(W) → GL(V)`, `g ↦ g ⊕ 1`, landing in the normalizer of `U`. -/
private def psiW : TauCeti.QuadraticMap.specialOrthogonalGroup L.QW →*
    Subgroup.normalizer (L.UV : Set L.EndVˣ) where
  toFun g := ⟨extLE L g, L.HV_le_normalizer ⟨_, by
      change (LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W)
        ((LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W).symm g) ∈ SOGrp L.QW
      rw [MulEquiv.apply_symm_apply, SOGrp_eq_specialOrthogonalGroup]
      exact g.2, rfl⟩⟩
  map_one' := Subtype.ext (by
    change extLE L ((1 : TauCeti.QuadraticMap.specialOrthogonalGroup L.QW) : L.W ≃ₗ[F] L.W) = 1
    rw [Subgroup.coe_one, map_one])
  map_mul' g h := Subtype.ext (by
    change extLE L ((g * h : TauCeti.QuadraticMap.specialOrthogonalGroup L.QW) :
      L.W ≃ₗ[F] L.W) = extLE L g * extLE L h
    rw [Subgroup.coe_mul, map_mul])

/-- **Conjugation by `H(F)` preserves the Haar measures of `U(F)`**, i.e. its scaling factor is
`1`: the factor is a homomorphism on the normalizer of `U` in `GL(V)`, which contains the
reflections `r ⊕ 1` of `O(W)` (`extU_mem_normalizer_of_isometry`), and conjugation by `r_v ⊕ 1`
carries `r_v r_w ⊕ 1` to `r_w r_v ⊕ 1`; so it is trivial on `SO(W)`
(`eq_one_of_map_reflectionPair_comm`, from Cartan–Dieudonné). -/
private theorem haarCharU_psiW (g : TauCeti.QuadraticMap.specialOrthogonalGroup L.QW) :
    haarCharU L (psiW L g) = 1 := by
  have h := eq_one_of_map_reflectionPair_comm L.QW ((isNondeg_iff_nondegenerate L.QW).1 L.nondeg)
    ((haarCharU L).comp (psiW L)) (fun v w _ _ => by
      set ρ : L.EndWˣ := (LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W).symm
        (TauCeti.QuadraticMap.reflection L.QW v)
      have hρ : ∀ x, L.QW (L.asW (ρ : L.EndW) x) = L.QW x := fun x => by
        change L.QW (TauCeti.QuadraticMap.reflection L.QW v x) = L.QW x
        exact (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.1
          (TauCeti.QuadraticMap.reflection_mem_orthogonalGroup L.QW v)) x
      set ρN : Subgroup.normalizer (L.UV : Set L.EndVˣ) :=
        ⟨L.extU ρ, L.extU_mem_normalizer_of_isometry hρ⟩
      have e : psiW L (QuadraticMap.reflectionPairSpecialOrthogonal L.QW w v) =
          ρN * psiW L (QuadraticMap.reflectionPairSpecialOrthogonal L.QW v w) * ρN⁻¹ := by
        refine Subtype.ext ?_
        change extLE L (TauCeti.QuadraticMap.reflection L.QW w *
            TauCeti.QuadraticMap.reflection L.QW v) =
          extLE L (TauCeti.QuadraticMap.reflection L.QW v) * extLE L
            (TauCeti.QuadraticMap.reflection L.QW v * TauCeti.QuadraticMap.reflection L.QW w) *
            (extLE L (TauCeti.QuadraticMap.reflection L.QW v))⁻¹
        rw [← map_inv, ← map_mul, ← map_mul,
          TauCeti.QuadraticMap.reflection_inv, ← mul_assoc,
          TauCeti.QuadraticMap.reflection_mul_self, one_mul]
      change haarCharU L _ = haarCharU L _
      rw [e, haarCharU_conj])
  exact DFunLike.congr_fun h g

/-- For `h ∈ H(F)`, conjugation by `h` preserves every Haar measure of `U(F)`. -/
private theorem map_conjUbar_eq (h : ↥L.Hbar') (μU : Measure ↥L.Ubar) [μU.IsHaarMeasure] :
    ∃ hN : ((h : ↥L.SOV) : L.EndVˣ) ∈ Subgroup.normalizer (L.UV : Set L.EndVˣ),
      μU.map (conjUbar L ⟨_, hN⟩) = μU := by
  obtain ⟨g, hg, hgh⟩ := h.2
  replace hgh : L.extU g = ((h : ↥L.SOV) : L.EndVˣ) := hgh
  have hg' : (LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W) g ∈
      TauCeti.QuadraticMap.specialOrthogonalGroup L.QW := by
    rw [← SOGrp_eq_specialOrthogonalGroup]; exact hg
  have hψ : (psiW L ⟨_, hg'⟩ : L.EndVˣ) = ((h : ↥L.SOV) : L.EndVˣ) := by
    change L.extU ((LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W).symm
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W) g)) = _
    exact (congrArg L.extU (MulEquiv.symm_apply_apply _ g)).trans hgh
  refine ⟨hψ ▸ (psiW L ⟨_, hg'⟩).2, ?_⟩
  have h1 : haarCharU L ⟨_, hψ ▸ (psiW L ⟨_, hg'⟩).2⟩ = 1 := by
    have : (⟨_, hψ ▸ (psiW L ⟨_, hg'⟩).2⟩ : Subgroup.normalizer (L.UV : Set L.EndVˣ)) =
        psiW L ⟨_, hg'⟩ := Subtype.ext hψ.symm
    rw [this]; exact haarCharU_psiW L _
  have h2 := mulEquivHaarChar_smul_map μU (conjUbar L ⟨_, hψ ▸ (psiW L ⟨_, hg'⟩).2⟩)
  change haarCharU L _ • _ = _ at h2
  rwa [h1, one_smul] at h2

end HaarU

/-! ## The Haar measure of `U(F)H(F)` with `d(uh) = du dh` -/

section HaarUH

/-- **The push-forward of `du ⊗ dh` under `(u, h) ↦ u h` is a Haar measure on `U(F)H(F)`**
(W1 §7.2), for any homeomorphism `e : U(F) × H(F) ≅ U(F)H(F)` given by multiplication
(`exists_homeomorph_Ubar_prod_Hbar'`).  Left translation by `u₀ h₀` acts on `(u, h)` by
`(u₀ h₀ u h₀⁻¹, h₀ h)`, which preserves `du ⊗ dh` because conjugation by `H(F)` preserves `du`
(`map_conjUbar_eq`). -/
theorem isHaarMeasure_map_prod (μU : Measure ↥L.Ubar) [μU.IsHaarMeasure]
    (μH : Measure ↥L.Hbar') [μH.IsHaarMeasure] (e : ↥L.Ubar × ↥L.Hbar' ≃ₜ ↥L.UHbar)
    (he : ∀ p, e p =
      Subgroup.inclusion L.Ubar_le_UHbar p.1 * Subgroup.inclusion L.Hbar'_le_UHbar p.2) :
    ((μU.prod μH).map e).IsHaarMeasure := by
  set ν : Measure (↥L.Ubar × ↥L.Hbar') := μU.prod μH
  have hlinv : (ν.map e).IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    obtain ⟨⟨u₀, h₀⟩, rfl⟩ := e.surjective g
    obtain ⟨hN, hmap⟩ := L.map_conjUbar_eq h₀ μU
    set c := conjUbar L ⟨_, hN⟩
    set T : ↥L.Ubar × ↥L.Hbar' → ↥L.Ubar × ↥L.Hbar' :=
      Prod.map (fun u => u₀ * c u) (fun h => h₀ * h)
    have hc : Measurable (c : ↥L.Ubar → ↥L.Ubar) := c.continuous.measurable
    have hm0 : Measurable (fun u : ↥L.Ubar => u₀ * u) :=
      (continuous_const.mul continuous_id : Continuous fun u : ↥L.Ubar => u₀ * u).measurable
    have hm1 : Measurable (fun u : ↥L.Ubar => u₀ * c u) := hm0.comp hc
    have hm2 : Measurable (fun h : ↥L.Hbar' => h₀ * h) :=
      (continuous_const.mul continuous_id : Continuous fun h : ↥L.Hbar' => h₀ * h).measurable
    have hme : Measurable (fun x : ↥L.UHbar => e (u₀, h₀) * x) :=
      (continuous_const.mul continuous_id :
        Continuous fun x : ↥L.UHbar => e (u₀, h₀) * x).measurable
    have hT : Measurable T := hm1.prodMap hm2
    have hcomp : (fun x => e (u₀, h₀) * x) ∘ e = e ∘ T := by
      funext ⟨u, h⟩
      rw [Function.comp_apply, Function.comp_apply, he, he, he]
      refine Subtype.ext (Subtype.ext ?_)
      change ((u₀ : ↥L.SOV) : L.EndVˣ) * ((h₀ : ↥L.SOV) : L.EndVˣ) *
          (((u : ↥L.SOV) : L.EndVˣ) * ((h : ↥L.SOV) : L.EndVˣ)) =
        ((u₀ : ↥L.SOV) : L.EndVˣ) * (((h₀ : ↥L.SOV) : L.EndVˣ) * ((u : ↥L.SOV) : L.EndVˣ) *
          ((h₀ : ↥L.SOV) : L.EndVˣ)⁻¹) * (((h₀ : ↥L.SOV) : L.EndVˣ) * ((h : ↥L.SOV) : L.EndVˣ))
      group
    have hνT : ν.map T = ν := by
      rw [← Measure.map_prod_map _ _ hm1 hm2]
      have h1 : μU.map (fun u => u₀ * c u) = μU := by
        have e1 : (fun u => u₀ * c u) = (fun u => u₀ * u) ∘ c := rfl
        rw [e1, ← Measure.map_map hm0 hc, hmap, map_mul_left_eq_self]
      have h2 : μH.map (fun h => h₀ * h) = μH := map_mul_left_eq_self μH h₀
      rw [h1, h2]
    rw [Measure.map_map hme e.continuous.measurable,
      hcomp, ← Measure.map_map e.continuous.measurable hT, hνT]
  have : IsFiniteMeasureOnCompacts (ν.map e) := Measure.IsFiniteMeasureOnCompacts.map ν e
  have : (ν.map e).IsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
  constructor

/-- **`d(uh) = du dh`** (W1 §7.2): for Haar measures `du` on `U(F)` and `dh` on `H(F)`, the
push-forward of `du ⊗ dh` under `(u, h) ↦ u h` (a homeomorphism,
`exists_homeomorph_Ubar_prod_Hbar'`) is a Haar measure on `U(F)H(F)` (`isHaarMeasure_map_prod`).
This gives the fields `μUH`, `μUH_haar`, `μUH_prod` of `W1Input`. -/
theorem exists_haar_UHbar_prod (μU : Measure ↥L.Ubar) [μU.IsHaarMeasure]
    (μH : Measure ↥L.Hbar') [μH.IsHaarMeasure] :
    ∃ μUH : Measure ↥L.UHbar, μUH.IsHaarMeasure ∧
      ∀ φ : ↥L.UHbar → ℝ, Continuous φ → HasCompactSupport φ →
        ∫ x, φ x ∂μUH = ∫ u, ∫ h, φ (Subgroup.inclusion L.Ubar_le_UHbar u *
          Subgroup.inclusion L.Hbar'_le_UHbar h) ∂μH ∂μU := by
  obtain ⟨e, he⟩ := L.exists_homeomorph_Ubar_prod_Hbar'
  set ν : Measure (↥L.Ubar × ↥L.Hbar') := μU.prod μH
  refine ⟨ν.map e, L.isHaarMeasure_map_prod μU μH e he, fun φ hφ hφc => ?_⟩
  · rw [e.measurableEmbedding.integral_map]
    rw [integral_prod (fun x => φ (e x))
      ((hφ.comp e.continuous).integrable_of_hasCompactSupport (hφc.comp_homeomorph e))]
    simp only [he]

/-- **`dh` from `d(uh)`**: for a Haar measure `d(uh)` on `U(F)H(F)` and the Haar measure `du` of
`U(F)` there is a Haar measure `dh` on `H(F)` with `d(uh) = du dh`: the measure of
`exists_haar_UHbar_prod` for `du` and any `dh` differs from `d(uh)` by a positive scalar, which is
absorbed into `dh`. -/
theorem exists_haar_Hbar'_of_UHbar (μUH : Measure ↥L.UHbar) [μUH.IsHaarMeasure] :
    ∃ μH : Measure ↥L.Hbar', μH.IsHaarMeasure ∧
      ∀ φ : ↥L.UHbar → ℝ, Continuous φ → HasCompactSupport φ →
        ∫ x, φ x ∂μUH = ∫ u, ∫ h, φ (Subgroup.inclusion L.Ubar_le_UHbar u *
          Subgroup.inclusion L.Hbar'_le_UHbar h) ∂μH ∂(Measure.haar : Measure ↥L.Ubar) := by
  obtain ⟨μUH₁, hμUH₁, hprod₁⟩ := L.exists_haar_UHbar_prod
    (Measure.haar : Measure ↥L.Ubar) (Measure.haar : Measure ↥L.Hbar')
  have := hμUH₁
  set c : NNReal := Measure.haarScalarFactor μUH μUH₁
  have hc : μUH = c • μUH₁ := Measure.isMulLeftInvariant_eq_smul μUH μUH₁
  have hc0 : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure μUH μUH₁).ne'
  refine ⟨(c : ENNReal) • Measure.haar,
    Measure.IsHaarMeasure.smul _ (by simpa using hc0) ENNReal.coe_ne_top, fun φ hφ hφc => ?_⟩
  rw [hc, integral_smul_nnreal_measure, hprod₁ φ hφ hφc, NNReal.smul_def, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [integral_smul_measure, ENNReal.coe_toReal]

end HaarUH

/-! ## Unimodularity of `G(F)` -/

section UnimodularG

/-- **`G(F) = SO(V)(F)` is unimodular** (`modularCharacter_SOu_eq_one`). -/
theorem modularCharacter_SOV_eq_one (x : ↥L.SOV) : Measure.modularCharacter x = 1 :=
  modularCharacter_SOu_eq_one (τ := L.instTopologicalSpaceEndV)
    (hτ := L.instIsTopologicalRingEndV) (hlc := L.instLocallyCompactSpaceSOV)
    (ht2 := L.instT2SpaceSOV) (hsc := L.instSecondCountableTopologySOV)
    (mS := L.instMeasurableSpaceSOV) (hb := L.instBorelSpaceSOV)
    ((isNondeg_iff_nondegenerate L.QV).1 L.isNondeg_QV) x

/-- The Haar measure of `G(F)` is right invariant (`modularCharacter_SOV_eq_one`). -/
instance isMulRightInvariant_haar_SOV : (Measure.haar : Measure ↥L.SOV).IsMulRightInvariant :=
  ⟨fun g =>
    map_mul_right_haar_eq_self_of_modularCharacter_eq_one (L.modularCharacter_SOV_eq_one g)⟩

end UnimodularG

/-! ## Unimodularity of `U(F)H(F)` -/

section UnimodularUH

/-- `n − 1` maps `Z_k^⊥` into `Z_{k+1}^⊥` for `n ∈ N`, `k < r` (`n` is an isometry). -/
theorem sub_apply_mem_orthogonal {n : (Module.End F L.V)ˣ} (hn : n ∈ L.Nset) {k : ℕ}
    (hk : k < L.r) {v : L.V} (hv : v ∈ (bform L.QV).orthogonal (L.flagSub k)) :
    (n : Module.End F L.V) v - v ∈ (bform L.QV).orthogonal (L.flagSub (k + 1)) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro z hz
  set z' := ((n⁻¹ : (Module.End F L.V)ˣ) : Module.End F L.V) z
  have hz' : z' ∈ L.flagSub (k + 1) := L.inv_apply_mem_flagSub_of_mem_Nset hn (by omega) hz
  have hnz' : (n : Module.End F L.V) z' = z := by
    rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  have hiso := isOrthogonal_of_mem_SOu hn.1
  have h0 : bform L.QV ((n : Module.End F L.V) z' - z') v = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff.1 hv) _ (hn.2.1 k hk z' hz')
  change bform L.QV z ((n : Module.End F L.V) v - v) = 0
  rw [map_sub, LinearMap.sub_apply] at h0
  rw [map_sub, ← hnz', hiso z' v]
  linear_combination -h0

/-- **Elements of `N` are unipotent**: `n − 1` lowers the flag
`0 ⊂ Z_1 ⊂ ⋯ ⊂ Z_r ⊂ Z_r^⊥ ⊂ ⋯ ⊂ Z_1^⊥ ⊂ V` (`sub_apply_mem_orthogonal` for the upper half),
so `(n − 1)^{2r+1} = 0`. -/
theorem isNilpotent_sub_one_of_mem_Nset {n : (Module.End F L.V)ˣ} (hn : n ∈ L.Nset) :
    IsNilpotent ((n : Module.End F L.V) - 1) := by
  set N := (n : Module.End F L.V) - 1
  have hN : ∀ v, N v = (n : Module.End F L.V) v - v := fun v => by
    simp [N]
  set G : ℕ → Submodule F L.V := fun j =>
    if j ≤ L.r then L.flagSub j else (bform L.QV).orthogonal (L.flagSub (2 * L.r + 1 - j))
  have hstep : ∀ j, j < 2 * L.r + 1 → ∀ v ∈ G (j + 1), N v ∈ G j := by
    intro j hj v hv
    rw [hN]
    by_cases h1 : j + 1 ≤ L.r
    · simp only [G, h1, (show j ≤ L.r by omega)] at hv ⊢
      exact hn.2.1 j (by omega) v hv
    · by_cases h2 : j = L.r
      · subst h2
        simp only [G, h1, le_rfl,
          show 2 * L.r + 1 - (L.r + 1) = L.r by omega] at hv ⊢
        exact hn.2.2 v hv
      · simp only [G, h1, (show ¬ j ≤ L.r by omega)] at hv ⊢
        rw [show 2 * L.r + 1 - (j + 1) = 2 * L.r - j by omega] at hv
        rw [show 2 * L.r + 1 - j = (2 * L.r - j) + 1 by omega]
        exact L.sub_apply_mem_orthogonal hn (by omega) hv
  have hind : ∀ m, m ≤ 2 * L.r + 1 → ∀ v, (N ^ m) v ∈ G (2 * L.r + 1 - m) := by
    intro m
    induction m with
    | zero =>
      intro _ v
      simp only [pow_zero, one_apply_eq_self, Nat.sub_zero, G,
        (show ¬ 2 * L.r + 1 ≤ L.r by omega), Nat.sub_self]
      rw [show L.flagSub 0 = ⊥ by rw [flagSub, Set.range_eq_empty, Submodule.span_empty],
        LinearMap.BilinForm.orthogonal_bot]
      exact Submodule.mem_top
    | succ m ih =>
      intro hm v
      rw [pow_succ', mul_apply_eq_comp]
      have := hstep (2 * L.r - m) (by omega) _
        (by rw [show 2 * L.r - m + 1 = 2 * L.r + 1 - m by omega]; exact ih (by omega) v)
      rwa [show 2 * L.r - m = 2 * L.r + 1 - (m + 1) by omega] at this
  refine ⟨2 * L.r + 1, LinearMap.ext fun v => ?_⟩
  have h := hind (2 * L.r + 1) le_rfl v
  simp only [Nat.sub_self, G, (Nat.zero_le _)] at h
  rw [show L.flagSub 0 = ⊥ by rw [flagSub, Set.range_eq_empty, Submodule.span_empty]] at h
  simp only [↓reduceIte, Submodule.mem_bot] at h
  exact h

/-- `g ⊕ 1` is an isometry of `V` for an isometry `g` of `W`. -/
theorem extU_isometry {g : L.EndWˣ} (hg : ∀ w, L.QW (L.asW (g : L.EndW) w) = L.QW w) :
    ∀ v, L.QV (L.asV (L.extU g : L.EndV) v) = L.QV v := fun v => by
  change L.QV (L.extGrp (L.asW (g : L.EndW)) v) = L.QV v
  rw [extGrp_apply]
  simp only [QuadraticMap.prod_apply]
  rw [hg]

/-- `O(W)` normalizes `U H`. -/
theorem extU_conj_mem_UHV {g : L.EndWˣ} (hg : ∀ w, L.QW (L.asW (g : L.EndW) w) = L.QW w)
    {x : L.EndVˣ} (hx : x ∈ L.UHV) : L.extU g * x * (L.extU g)⁻¹ ∈ L.UHV := by
  obtain ⟨n, hn, k, hk, rfl⟩ := L.mem_UHV_iff.1 hx
  refine L.mem_UHV_iff.2 ⟨L.extU g * n * (L.extU g)⁻¹,
    (Subgroup.mem_normalizer_iff.1 (L.extU_mem_normalizer_of_isometry hg) n).1 hn,
    g * k * g⁻¹, conj_mem_SOu_of_isometry hg hk, ?_⟩
  simp only [map_mul, map_inv]
  group

/-- Conjugation by `g ⊕ 1`, `g` an isometry of `W`, as an endomorphism of `U(F)H(F)`. -/
private def conjUHbar (g : L.EndWˣ) (hg : ∀ w, L.QW (L.asW (g : L.EndW) w) = L.QW w) :
    ↥L.UHbar →* ↥L.UHbar where
  toFun x := ⟨⟨L.extU g * ((x : ↥L.SOV) : L.EndVˣ) * (L.extU g)⁻¹,
    conj_mem_SOu_of_isometry (L.extU_isometry hg) (x : ↥L.SOV).2⟩, L.extU_conj_mem_UHV hg x.2⟩
  map_one' := Subtype.ext (Subtype.ext (by
    change L.extU g * 1 * (L.extU g)⁻¹ = 1
    group))
  map_mul' x y := Subtype.ext (Subtype.ext (by
    change L.extU g * (((x : ↥L.SOV) : L.EndVˣ) * ((y : ↥L.SOV) : L.EndVˣ)) * (L.extU g)⁻¹ =
      L.extU g * ((x : ↥L.SOV) : L.EndVˣ) * (L.extU g)⁻¹ *
        (L.extU g * ((y : ↥L.SOV) : L.EndVˣ) * (L.extU g)⁻¹)
    group))

/-- `SO(W) → U(F)H(F)`, `g ↦ g ⊕ 1`. -/
private def psiUH : TauCeti.QuadraticMap.specialOrthogonalGroup L.QW →* ↥L.UHbar where
  toFun g := ⟨⟨extLE L g, L.extU_mem_SOu (g := (LinearMap.GeneralLinearGroup.generalLinearEquiv
      F L.W).symm g) (by
      change (LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W)
        ((LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W).symm g) ∈ SOGrp L.QW
      rw [MulEquiv.apply_symm_apply, SOGrp_eq_specialOrthogonalGroup]
      exact g.2)⟩,
    Subgroup.subset_closure (Or.inl ⟨_, by
      change (LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W)
        ((LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W).symm g) ∈ SOGrp L.QW
      rw [MulEquiv.apply_symm_apply, SOGrp_eq_specialOrthogonalGroup]
      exact g.2, rfl⟩)⟩
  map_one' := Subtype.ext (Subtype.ext (by
    change extLE L ((1 : TauCeti.QuadraticMap.specialOrthogonalGroup L.QW) : L.W ≃ₗ[F] L.W) = 1
    rw [Subgroup.coe_one, map_one]))
  map_mul' g h := Subtype.ext (Subtype.ext (by
    change extLE L ((g * h : TauCeti.QuadraticMap.specialOrthogonalGroup L.QW) :
      L.W ≃ₗ[F] L.W) = extLE L g * extLE L h
    rw [Subgroup.coe_mul, map_mul]))

/-- **The modular character of `U(F)H(F)` is trivial on `H(F)`**: conjugation by `r_v ⊕ 1`
(`r_v` a reflection of `W`) is a continuous involution of `U(F)H(F)` carrying `r_v r_w ⊕ 1` to
`r_w r_v ⊕ 1` (`eq_one_of_map_reflectionPair_comm`). -/
private theorem modularCharacter_psiUH (g : TauCeti.QuadraticMap.specialOrthogonalGroup L.QW) :
    Measure.modularCharacter (psiUH L g) = 1 := by
  have h := eq_one_of_map_reflectionPair_comm L.QW ((isNondeg_iff_nondegenerate L.QW).1 L.nondeg)
    ((Measure.modularCharacter : ↥L.UHbar →* NNReal).comp (psiUH L)) (fun v w _ _ => by
      set ρ : L.EndWˣ := (LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W).symm
        (TauCeti.QuadraticMap.reflection L.QW v)
      have hρ : ∀ x, L.QW (L.asW (ρ : L.EndW) x) = L.QW x := fun x => by
        change L.QW (TauCeti.QuadraticMap.reflection L.QW v x) = L.QW x
        exact (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.1
          (TauCeti.QuadraticMap.reflection_mem_orthogonalGroup L.QW v)) x
      have hρe : L.extU ρ = extLE L (TauCeti.QuadraticMap.reflection L.QW v) := rfl
      have hρinv : (L.extU ρ)⁻¹ = L.extU ρ := by
        rw [hρe, ← map_inv, TauCeti.QuadraticMap.reflection_inv]
      set σ := conjUHbar L ρ hρ
      have hσσ : ∀ q, σ (σ q) = q := fun q => Subtype.ext (Subtype.ext (by
        change L.extU ρ * (L.extU ρ * ((q : ↥L.SOV) : L.EndVˣ) * (L.extU ρ)⁻¹) *
          (L.extU ρ)⁻¹ = _
        rw [hρinv, hρe, ← mul_assoc, ← mul_assoc, ← map_mul,
          TauCeti.QuadraticMap.reflection_mul_self, map_one, one_mul, mul_assoc, ← map_mul,
          TauCeti.QuadraticMap.reflection_mul_self, map_one, mul_one]))
      have hσc : Continuous σ := Continuous.subtype_mk (Continuous.subtype_mk
        ((continuous_const.mul (continuous_subtypeVal.comp continuous_subtypeVal)).mul
          continuous_const) _) _
      have e : σ (psiUH L (QuadraticMap.reflectionPairSpecialOrthogonal L.QW v w)) =
          psiUH L (QuadraticMap.reflectionPairSpecialOrthogonal L.QW w v) :=
        Subtype.ext (Subtype.ext (by
          change L.extU ρ * extLE L (TauCeti.QuadraticMap.reflection L.QW v *
              TauCeti.QuadraticMap.reflection L.QW w) * (L.extU ρ)⁻¹ =
            extLE L (TauCeti.QuadraticMap.reflection L.QW w *
              TauCeti.QuadraticMap.reflection L.QW v)
          rw [hρe, ← map_inv, ← map_mul, ← map_mul, TauCeti.QuadraticMap.reflection_inv,
            ← mul_assoc, TauCeti.QuadraticMap.reflection_mul_self, one_mul]))
      change Measure.modularCharacter (psiUH L _) = Measure.modularCharacter (psiUH L _)
      rw [← e, modularCharacter_apply_of_involutive σ hσc hσσ])
  exact DFunLike.congr_fun h g

/-- **`U(F)H(F)` is unimodular**: every `x = u h` (`u ∈ U(F)`, `h ∈ H(F)`); right translation by
`u` preserves the Haar measure because the powers of the unipotent `u` stay in a compact set
(`isNilpotent_sub_one_of_mem_Nset`, `exists_isCompact_zpow_of_isNilpotent`), and by `h` because
the modular character is trivial on `H(F)` (`modularCharacter_psiUH`). -/
instance isMulRightInvariant_haar_UHbar :
    (Measure.haar : Measure ↥L.UHbar).IsMulRightInvariant := by
  refine ⟨fun x => ?_⟩
  obtain ⟨n, hn, g, hg, hx⟩ := decomp L x
  have hnUH : n ∈ L.UHV := Subgroup.closure_mono Set.subset_union_right hn
  set xu : ↥L.UHbar := ⟨⟨n, L.UV_le_SOV hn⟩, hnUH⟩
  have hg' : (LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W) g ∈
      TauCeti.QuadraticMap.specialOrthogonalGroup L.QW := by
    rw [← SOGrp_eq_specialOrthogonalGroup]; exact hg
  set xh : ↥L.UHbar := psiUH L ⟨_, hg'⟩
  have hxe : x = xu * xh := by
    refine Subtype.ext (Subtype.ext ?_)
    rw [hx]
    change n * L.extU g = n * L.extU ((LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W).symm
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W) g))
    exact congrArg (n * ·) (congrArg L.extU (MulEquiv.symm_apply_apply _ g)).symm
  have hu : Measure.map (· * xu) (Measure.haar : Measure ↥L.UHbar) = Measure.haar := by
    have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    have : T2Space L.EndV := t2Space_of_moduleTopology F L.EndV
    have hnil : IsNilpotent ((n : L.EndV) - 1) := by
      rw [L.UV_eq_NsetSub] at hn
      exact L.isNilpotent_sub_one_of_mem_Nset hn
    obtain ⟨C, hC, hCn⟩ := exists_isCompact_zpow_of_isNilpotent (K := F) n hnil
    have hemb : Topology.IsClosedEmbedding (fun y : ↥L.UHbar => ((y : ↥L.SOV) : L.EndVˣ)) :=
      L.isClosed_SOV.isClosedEmbedding_subtypeVal.comp
        L.isClosed_UHbar.isClosedEmbedding_subtypeVal
    refine map_mul_right_haar_of_zpow_mem_compact (hemb.isCompact_preimage hC) fun k => ?_
    change (((xu ^ k : ↥L.UHbar) : ↥L.SOV) : L.EndVˣ) ∈ C
    rw [Subgroup.coe_zpow, Subgroup.coe_zpow]
    exact hCn k
  have hh : Measure.map (· * xh) (Measure.haar : Measure ↥L.UHbar) = Measure.haar :=
    map_mul_right_haar_eq_self_of_modularCharacter_eq_one (modularCharacter_psiUH L _)
  rw [hxe]
  exact map_mul_right_mul_eq hu hh

end UnimodularUH

/-! ## The quotient measure on `U(F)H(F)\G(F)` -/

section Quotient

/-- **The quotient measure on `U(F)H(F)\G(F)` exists** (the field `m` of `W1Input`), for any
Haar measures on `G(F)` and on `U(F)H(F)`: Weil's formula (the axiom `weil_quotient_radon`) applies
since `U(F)H(F)` is closed in `G(F)` (`isClosed_UHbar`) and both groups are unimodular
(`modularCharacter_SOV_eq_one`, `isMulRightInvariant_haar_UHbar`). -/
theorem exists_isWeilMeasure_UHbar (μG : Measure ↥L.SOV) [μG.IsHaarMeasure]
    (μUH : Measure ↥L.UHbar) [μUH.IsHaarMeasure] :
    ∃ m : Measure (CosetSpace L.UHbar.subtype), IsWeilMeasure L.UHbar.subtype μG μUH m := by
  have := isMulRightInvariant_of_haar μG
  have := isMulRightInvariant_of_haar μUH
  obtain ⟨m, hm, -⟩ := weil_quotient_radon L.UHbar.subtype continuous_subtypeVal
    L.isClosed_UHbar.isClosedEmbedding_subtypeVal μG μUH
  exact ⟨m, hm⟩

end Quotient

/-! ## Assembly, up to the Lie-algebra measures -/

section Assembly

/-- **`W1Input` exists for `W` a hyperbolic plane, given the Lie-algebra measures**: for every
Haar measure `μH` on `H(F)` an additive Haar measure on `𝔥(F)` matching it through `exp` near
`0`, and the same for `U(F)` and `𝔲(F)`.  Everything else is constructed here: `ξ_i = 1`, the
lattice data (`exists_lattice_data`), `μG`, `μU`, `μH` Haar, `μUH` with `d(uh) = du dh`
(`exists_haar_UHbar_prod`), the quotient measure (`exists_isWeilMeasure_UHbar`) and `ν(T) dY`
(`exists_muT_of_isHypPlane`). -/
theorem nonempty_w1Input_of_isHypPlane_of_lie (ψ : NontrivialAddChar F) (hW : IsHypPlane L.QW)
    (h𝔥 : ∀ μH : Measure ↥L.Hbar', μH.IsHaarMeasure → ∃ μ𝔥 : Measure ↥L.soW,
      μ𝔥.IsAddHaarMeasure ∧ ∃ O ∈ 𝓝 (0 : ↥L.soW), ∀ S : Set ↥L.soW, MeasurableSet S → S ⊆ O →
        μ𝔥 S = μH {h | ∃ Y ∈ S, ((((h : ↥L.SOV) : L.EndVˣ)) : L.EndV) =
          expA F (L.ofV (L.extLie (L.asW (Y : L.EndW))))})
    (h𝔲 : ∀ μU : Measure ↥L.Ubar, μU.IsHaarMeasure → ∃ μ𝔲 : Measure ↥L.lieU,
      μ𝔲.IsAddHaarMeasure ∧ ∃ O ∈ 𝓝 (0 : ↥L.lieU), ∀ S : Set ↥L.lieU, MeasurableSet S → S ⊆ O →
        μ𝔲 S = μU {u | ∃ N ∈ S, ((((u : ↥L.SOV) : L.EndVˣ)) : L.EndV) = expA F (N : L.EndV)}) :
    Nonempty (L.W1Input ψ) := by
  obtain ⟨ϖ, R0, cZ, hϖ, hR0, hcZ, hR⟩ := L.exists_lattice_data
  obtain ⟨μUH, hμUH, hprod⟩ := L.exists_haar_UHbar_prod (Measure.haar : Measure ↥L.Ubar)
    (Measure.haar : Measure ↥L.Hbar')
  obtain ⟨m, hm⟩ := L.exists_isWeilMeasure_UHbar (Measure.haar : Measure ↥L.SOV) μUH
  obtain ⟨μ𝔥, hμ𝔥⟩ := h𝔥 Measure.haar inferInstance
  obtain ⟨μ𝔲, hμ𝔲⟩ := h𝔲 Measure.haar inferInstance
  obtain ⟨μT, hμT⟩ := L.exists_muT_of_isHypPlane hW
  exact ⟨{
    ξc := fun _ => 1
    ξc_ne := fun _ => one_ne_zero
    ϖ := ϖ
    hϖ := hϖ
    R0 := R0
    hR0 := hR0
    cZ := cZ
    cZ_ne := hcZ
    hR := hR
    μG := Measure.haar
    μG_haar := inferInstance
    μU := Measure.haar
    μU_haar := inferInstance
    μH := Measure.haar
    μH_haar := inferInstance
    μUH := μUH
    μUH_haar := hμUH
    μUH_prod := hprod
    m := m
    hm := hm
    μ𝔥 := μ𝔥
    h𝔥 := hμ𝔥
    μ𝔲 := μ𝔲
    h𝔲 := hμ𝔲
    μT := μT
    hμT := hμT }⟩

end Assembly

end LuoDatum

end GSpinGGP
