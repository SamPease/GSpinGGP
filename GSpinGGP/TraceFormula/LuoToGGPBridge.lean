/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.IsotropicFlagMap
import GSpinGGP.TraceFormula.GGPLuoBridge
import GSpinGGP.TraceFormula.LuoJHatExists
import GSpinGGP.TraceFormula.SOLieThetaW

/-!
# Integrability and strong-cuspidality bridge between `L` and `L.toGGP.luoOf`

Transports `H̄`, `𝔥`, `λ`, `IsScusp`, `K^Lie`-integrability, and orbital-integrand integrability
between an arbitrary `LuoDatum` `L` and `L.toGGP.luoOf` along `L.toGGPAlgEquivData` (induced by
`L.toGGPIso`).

* `LuoDatum.toGGP_hbarEquiv`, `LuoDatum.toGGP_lieHEquiv`, `LuoDatum.lam_toGGPAlgEquiv`:
  identification of `H̄`, `𝔥`, and the generic linear form `λ`.
* `LuoDatum.isScusp_comp_toGGP`: strong cuspidality pulls back from `L` to `L.toGGP.luoOf`.
* `LuoDatum.integrable_kernelLie_of_toGGP`: `K^Lie`-integrability transfers from `L.toGGP.luoOf`
  to `L` for arbitrary Haar measures `μG`, `μH`, any additive Haar measure `μ𝔥` on `L.lieH`, and
  any Weil measure `m` on `H̄(F)\Ḡ(F)`.
* `LuoDatum.integrable_orbitalIntegrand_of_toGGP`: orbital-integrand integrability transfers from
  `L.toGGP.luoOf` to `L` for any Haar measure `μG` on `L.Gbar`.
-/

noncomputable section

open MeasureTheory Topology Filter Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-- `L.toGGPIso` typed as an isometry `L.QV ≃ L.toGGP.luoOf.QV` (definitionally identical). -/
private def toGGPLuoIso : L.QV.IsometryEquiv L.toGGP.luoOf.QV := L.toGGPIso

private theorem toGGPAlgEquiv_fst (X : L.toGGP.luoOf.Amb) :
    L.fstA (L.toGGPAlgEquiv X) = L.toGGP.luoOf.fstA X := rfl

private theorem toGGPAlgEquiv_snd (X : L.toGGP.luoOf.Amb) :
    L.sndA (L.toGGPAlgEquiv X) =
      L.toGGPLuoIso.symm.toLinearEquiv.conjAlgEquiv F (L.toGGP.luoOf.sndA X) := rfl

private theorem toGGP_map_flagSub_symm {k : ℕ} (hk : k ≤ L.r) :
    (L.toGGP.luoOf.flagSub k).map
        (L.toGGPLuoIso.symm.toLinearEquiv : L.toGGP.luoOf.V →ₗ[F] L.V) =
      L.flagSub k := by
  have h1 : (L.flagSub k).map (L.toGGPLuoIso.toLinearEquiv : L.V →ₗ[F] L.toGGP.luoOf.V) =
      L.toGGP.luoOf.flagSub k := L.map_flagSub hk
  rw [← h1, ← Submodule.map_comp]
  have hid : (L.toGGPLuoIso.symm.toLinearEquiv : L.toGGP.luoOf.V →ₗ[F] L.V) ∘ₗ
      (L.toGGPLuoIso.toLinearEquiv : L.V →ₗ[F] L.toGGP.luoOf.V) = LinearMap.id :=
    LinearMap.ext fun v => L.toGGPLuoIso.symm_apply_apply v
  rw [hid, Submodule.map_id]

private theorem mem_flagSub_iff_toGGP {k : ℕ} (hk : k ≤ L.r) (v : L.V) :
    v ∈ L.flagSub k ↔ L.toGGPLuoIso v ∈ L.toGGP.luoOf.flagSub k := by
  rw [← L.toGGP_map_flagSub_symm hk]
  exact ⟨fun hv => by
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
      simpa using hu,
    fun hv => Submodule.mem_map.mpr ⟨L.toGGPLuoIso v, hv, L.toGGPLuoIso.symm_apply_apply v⟩⟩

private theorem mem_orthogonal_flagSub_iff_toGGP (v : L.V) :
    v ∈ (bform L.QV).orthogonal (L.flagSub L.r) ↔
      L.toGGPLuoIso v ∈ (bform L.toGGP.luoOf.QV).orthogonal (L.toGGP.luoOf.flagSub L.r) := by
  rw [← L.toGGP_map_flagSub_symm le_rfl, orthogonal_map L.toGGPLuoIso.symm]
  exact ⟨fun hv => by
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
      simpa using hu,
    fun hv => Submodule.mem_map.mpr ⟨L.toGGPLuoIso v, hv, L.toGGPLuoIso.symm_apply_apply v⟩⟩

/-- Conjugation by `L.toGGPIso⁻¹` carries `L.toGGP.luoOf.Nset` onto `L.Nset`. -/
theorem toGGP_mem_Nset_iff (n : (Module.End F L.toGGP.luoOf.V)ˣ) :
    Units.map (L.toGGPLuoIso.symm.toLinearEquiv.conjAlgEquiv F).toAlgHom.toMonoidHom n ∈
        L.Nset ↔
      n ∈ L.toGGP.luoOf.Nset := by
  set φ := L.toGGPLuoIso.symm
  have hr : L.toGGP.luoOf.r = L.r := rfl
  have hSO : Units.map (φ.toLinearEquiv.conjAlgEquiv F).toAlgHom.toMonoidHom n ∈ SOu L.QV ↔
      n ∈ SOu L.toGGP.luoOf.QV := conjAlgEquiv_mem_SOu_iff φ rfl
  have happ : ∀ v : L.V,
      ((Units.map (φ.toLinearEquiv.conjAlgEquiv F).toAlgHom.toMonoidHom n :
        Module.End F L.V) v - v) =
      φ ((n : Module.End F L.toGGP.luoOf.V) (L.toGGPLuoIso v) - L.toGGPLuoIso v) := by
    intro v
    change φ ((n : Module.End F L.toGGP.luoOf.V) (L.toGGPLuoIso v)) - v =
      φ ((n : Module.End F L.toGGP.luoOf.V) (L.toGGPLuoIso v) - L.toGGPLuoIso v)
    rw [map_sub, show φ (L.toGGPLuoIso v) = v from L.toGGPLuoIso.symm_apply_apply v]
  refine and_congr hSO (and_congr ⟨fun H k hk v hv => ?_, fun H k hk v hv => ?_⟩
    ⟨fun H v hv => ?_, fun H v hv => ?_⟩)
  · have hkr : k < L.r := hr ▸ hk
    have h1 := H k hkr (φ v)
      ((L.mem_flagSub_iff_toGGP (by omega) (φ v)).mpr (by simpa [φ] using hv))
    rw [happ, L.mem_flagSub_iff_toGGP (by omega)] at h1
    simpa [φ] using h1
  · have hkr : k < L.toGGP.luoOf.r := hr.symm ▸ hk
    have h1 := H k hkr (L.toGGPLuoIso v) ((L.mem_flagSub_iff_toGGP (by omega) v).mp hv)
    rw [happ, L.mem_flagSub_iff_toGGP (by omega)]
    simpa [φ] using h1
  · have hv' : L.toGGPLuoIso (φ v) ∈
        (bform L.toGGP.luoOf.QV).orthogonal (L.toGGP.luoOf.flagSub L.r) := by
      rw [show L.toGGPLuoIso (φ v) = v from L.toGGPLuoIso.apply_symm_apply v]; exact hv
    have h1 := H (φ v) ((L.mem_orthogonal_flagSub_iff_toGGP (φ v)).mpr hv')
    rw [happ, L.mem_flagSub_iff_toGGP le_rfl] at h1
    rwa [show L.toGGPLuoIso (φ v) = v from L.toGGPLuoIso.apply_symm_apply v,
      show L.toGGPLuoIso (φ _) = _ from L.toGGPLuoIso.apply_symm_apply _] at h1
  · have h1 := H (L.toGGPLuoIso v) ((L.mem_orthogonal_flagSub_iff_toGGP v).mp hv)
    rw [happ, L.mem_flagSub_iff_toGGP le_rfl]
    rwa [show L.toGGPLuoIso (φ _) = _ from L.toGGPLuoIso.apply_symm_apply _]

/-- `L.toGGPAlgEquiv` carries `L.toGGP.luoOf.HbarU` onto `L.HbarU`. -/
theorem toGGP_mem_HbarU_iff (u : L.toGGP.luoOf.Ambˣ) :
    Units.map L.toGGPAlgEquiv.toAlgHom.toMonoidHom u ∈ L.HbarU ↔ u ∈ L.toGGP.luoOf.HbarU := by
  have hdiag : ∀ g : (Module.End F L.W)ˣ,
      Units.map L.toGGPAlgEquiv.toAlgHom.toMonoidHom (L.toGGP.luoOf.diagU g) = L.diagU g := by
    intro g
    apply Units.ext
    refine Prod.ext rfl (LinearMap.ext fun v => ?_)
    change L.toGGPLuoIso.symm
        (((g : Module.End F L.W) (L.toGGPLuoIso v).1), (L.toGGPLuoIso v).2) =
      ((g : Module.End F L.W) v.1, v.2)
    apply L.toGGPLuoIso.injective
    exact (L.toGGPLuoIso.apply_symm_apply _).trans rfl
  have hinr : ∀ n : (Module.End F L.toGGP.luoOf.V)ˣ,
      Units.map L.toGGPAlgEquiv.toAlgHom.toMonoidHom (L.toGGP.luoOf.inrU n) =
        L.inrU (Units.map (L.toGGPLuoIso.symm.toLinearEquiv.conjAlgEquiv F).toAlgHom.toMonoidHom
          n) := by
    intro n; apply Units.ext; exact Prod.ext rfl rfl
  rw [L.mem_HbarU_iff, L.toGGP.luoOf.mem_HbarU_iff]
  constructor
  · rintro ⟨g, hg, n, hn, heq⟩
    set n' : (Module.End F L.toGGP.luoOf.V)ˣ :=
      Units.map (L.toGGPLuoIso.toLinearEquiv.conjAlgEquiv F).toAlgHom.toMonoidHom n
    have hnn' : Units.map
        (L.toGGPLuoIso.symm.toLinearEquiv.conjAlgEquiv F).toAlgHom.toMonoidHom n' = n := by
      apply Units.ext
      refine LinearMap.ext fun v => ?_
      change L.toGGPLuoIso.symm (L.toGGPLuoIso ((n : Module.End F L.V)
        (L.toGGPLuoIso.symm (L.toGGPLuoIso v)))) = (n : Module.End F L.V) v
      rw [L.toGGPLuoIso.symm_apply_apply, L.toGGPLuoIso.symm_apply_apply]
    refine ⟨g, hg, n', (L.toGGP_mem_Nset_iff n').mp (hnn'.symm ▸ hn), ?_⟩
    apply Units.ext
    apply L.toGGPAlgEquiv.injective
    have hmul : Units.map L.toGGPAlgEquiv.toAlgHom.toMonoidHom
        (L.toGGP.luoOf.diagU g * L.toGGP.luoOf.inrU n') = L.diagU g * L.inrU n :=
      (map_mul _ _ _).trans (congrArg₂ (· * ·) (hdiag g) ((hinr n').trans (congrArg _ hnn')))
    exact (congrArg Units.val (heq.trans hmul.symm))
  · rintro ⟨g, hg, n, hn, rfl⟩
    refine ⟨g, hg, _, (L.toGGP_mem_Nset_iff n).mpr hn, ?_⟩
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (hdiag g) (hinr n))

private theorem toGGP_mem_Hbar_apply (u : ↥L.toGGP.luoOf.Hbar) :
    L.toGGPAlgEquivData.grpEquiv u.val ∈ L.Hbar :=
  (L.toGGP_mem_HbarU_iff (u.val : L.toGGP.luoOf.Ambˣ)).mpr u.property

private theorem toGGP_mem_Hbar_symm (u : ↥L.Hbar) :
    L.toGGPAlgEquivData.grpEquiv.symm u.val ∈ L.toGGP.luoOf.Hbar := by
  have heq : Units.map L.toGGPAlgEquiv.toAlgHom.toMonoidHom
      ((L.toGGPAlgEquivData.grpEquiv.symm u.val : ↥L.toGGP.luoOf.Gbar) :
        L.toGGP.luoOf.Ambˣ) = (u.val : L.Ambˣ) := by
    apply Units.ext
    change L.toGGPAlgEquiv (L.toGGPAlgEquiv.symm ((u.val : L.Ambˣ) : L.Amb)) = _
    exact L.toGGPAlgEquiv.apply_symm_apply _
  exact (L.toGGP_mem_HbarU_iff _).mp (heq.symm ▸ u.property)

/-- The isomorphism `L.toGGP.luoOf.Hbar ≃ₜ* L.Hbar` induced by
`L.toGGPAlgEquivData.grpEquiv`. -/
def toGGP_hbarEquiv : ↥L.toGGP.luoOf.Hbar ≃ₜ* ↥L.Hbar where
  toFun u := ⟨L.toGGPAlgEquivData.grpEquiv u.val, L.toGGP_mem_Hbar_apply u⟩
  invFun u := ⟨L.toGGPAlgEquivData.grpEquiv.symm u.val, L.toGGP_mem_Hbar_symm u⟩
  left_inv u := Subtype.ext (L.toGGPAlgEquivData.grpEquiv.symm_apply_apply u.val)
  right_inv u := Subtype.ext (L.toGGPAlgEquivData.grpEquiv.apply_symm_apply u.val)
  map_mul' u v := Subtype.ext (map_mul L.toGGPAlgEquivData.grpEquiv u.val v.val)
  continuous_toFun :=
    (L.toGGPAlgEquivData.grpEquiv.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (L.toGGPAlgEquivData.grpEquiv.symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- `L.toGGP_hbarEquiv` intertwines the subgroup inclusions `H̄ ↪ Ḡ`. -/
theorem toGGP_hbarEquiv_subtype (u : ↥L.toGGP.luoOf.Hbar) :
    L.Hbar.subtype (L.toGGP_hbarEquiv u) =
      L.toGGPAlgEquivData.grpEquiv (L.toGGP.luoOf.Hbar.subtype u) :=
  rfl

/-- Conjugation by `L.toGGPIso⁻¹` carries `L.toGGP.luoOf.lieN` onto `L.lieN`. -/
theorem toGGP_mem_lieN_iff (X : Module.End F L.toGGP.luoOf.V) :
    L.toGGPLuoIso.symm.toLinearEquiv.conjAlgEquiv F X ∈ L.lieN ↔ X ∈ L.toGGP.luoOf.lieN := by
  set φ := L.toGGPLuoIso.symm
  have hr : L.toGGP.luoOf.r = L.r := rfl
  have hsk : φ.toLinearEquiv.conjAlgEquiv F X ∈ skewAdjointLieSubalgebra (bform L.QV) ↔
      X ∈ skewAdjointLieSubalgebra (bform L.toGGP.luoOf.QV) := by
    change _ ∈ (bform L.QV).skewAdjointSubmodule ↔
      _ ∈ (bform L.toGGP.luoOf.QV).skewAdjointSubmodule
    simp only [LinearMap.mem_skewAdjointSubmodule]
    exact isSkewAdjoint_conjAlgEquiv_iff φ X
  have happ : ∀ v : L.V, (φ.toLinearEquiv.conjAlgEquiv F X) v = φ (X (L.toGGPLuoIso v)) :=
    fun _ => rfl
  refine and_congr hsk (and_congr ⟨fun H k hk v hv => ?_, fun H k hk v hv => ?_⟩
    ⟨fun H v hv => ?_, fun H v hv => ?_⟩)
  · have hkr : k < L.r := hr ▸ hk
    have h1 := H k hkr (φ v)
      ((L.mem_flagSub_iff_toGGP (by omega) (φ v)).mpr (by simpa [φ] using hv))
    rw [happ, L.mem_flagSub_iff_toGGP (by omega)] at h1
    simpa [φ] using h1
  · have hkr : k < L.toGGP.luoOf.r := hr.symm ▸ hk
    have h1 := H k hkr (L.toGGPLuoIso v) ((L.mem_flagSub_iff_toGGP (by omega) v).mp hv)
    rw [happ, L.mem_flagSub_iff_toGGP (by omega)]
    simpa [φ] using h1
  · have hv' : L.toGGPLuoIso (φ v) ∈
        (bform L.toGGP.luoOf.QV).orthogonal (L.toGGP.luoOf.flagSub L.r) := by
      rw [show L.toGGPLuoIso (φ v) = v from L.toGGPLuoIso.apply_symm_apply v]; exact hv
    have h1 := H (φ v) ((L.mem_orthogonal_flagSub_iff_toGGP (φ v)).mpr hv')
    rw [happ, L.mem_flagSub_iff_toGGP le_rfl] at h1
    rwa [show L.toGGPLuoIso (φ v) = v from L.toGGPLuoIso.apply_symm_apply v,
      show L.toGGPLuoIso (φ _) = _ from L.toGGPLuoIso.apply_symm_apply _] at h1
  · have h1 := H (L.toGGPLuoIso v) ((L.mem_orthogonal_flagSub_iff_toGGP v).mp hv)
    rw [happ, L.mem_flagSub_iff_toGGP le_rfl]
    rwa [show L.toGGPLuoIso (φ _) = _ from L.toGGPLuoIso.apply_symm_apply _]

/-- `L.toGGPAlgEquiv` carries `L.toGGP.luoOf.lieH` onto `L.lieH`. -/
theorem toGGP_mem_lieH_iff (X : L.toGGP.luoOf.Amb) :
    L.toGGPAlgEquiv X ∈ L.lieH ↔ X ∈ L.toGGP.luoOf.lieH := by
  have hext : L.extLie (L.toGGP.luoOf.fstA X) =
      L.toGGPLuoIso.symm.toLinearEquiv.conjAlgEquiv F
        (L.toGGP.luoOf.extLie (L.toGGP.luoOf.fstA X)) := by
    refine LinearMap.ext fun v => ?_
    change (L.toGGP.luoOf.fstA X v.1, (0 : L.Zs)) =
      L.toGGPLuoIso.symm (L.toGGP.luoOf.fstA X (L.toGGPLuoIso v).1, (0 : L.toGGP.luoOf.Zs))
    apply L.toGGPLuoIso.injective
    have h1 : L.toGGPLuoIso (L.toGGP.luoOf.fstA X v.1, (0 : L.Zs)) =
        (L.toGGP.luoOf.fstA X (L.toGGPLuoIso v).1, (0 : L.toGGP.luoOf.Zs)) :=
      Prod.ext rfl (map_zero L.zEquiv)
    exact h1.trans (L.toGGPLuoIso.apply_symm_apply _).symm
  refine and_congr (L.toGGPAlgEquivData.mem_𝔤_iff X) ?_
  change L.sndA (L.toGGPAlgEquiv X) - L.extLie (L.fstA (L.toGGPAlgEquiv X)) ∈ L.lieN ↔
    L.toGGP.luoOf.sndA X - L.toGGP.luoOf.extLie (L.toGGP.luoOf.fstA X) ∈ L.toGGP.luoOf.lieN
  rw [L.toGGPAlgEquiv_fst, L.toGGPAlgEquiv_snd, hext, ← map_sub]
  exact L.toGGP_mem_lieN_iff _

/-- The linear homeomorphism `L.toGGP.luoOf.lieH ≃L[F] L.lieH` induced by `L.toGGPAlgEquiv`. -/
def toGGP_lieHEquiv : ↥L.toGGP.luoOf.lieH ≃L[F] ↥L.lieH :=
  haveI := t2Space_of_moduleTopology F L.toGGP.luoOf.Amb
  haveI := isTopologicalRing_of_moduleTopology F L.toGGP.luoOf.Amb
  haveI := IsModuleTopology.toContinuousSMul F L.toGGP.luoOf.Amb
  haveI := t2Space_of_moduleTopology F L.Amb
  haveI := isTopologicalRing_of_moduleTopology F L.Amb
  haveI := IsModuleTopology.toContinuousSMul F L.Amb
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X => ⟨L.toGGPAlgEquiv X.val, (L.toGGP_mem_lieH_iff X.val).mpr X.property⟩
      invFun := fun X => ⟨L.toGGPAlgEquiv.symm X.val, (L.toGGP_mem_lieH_iff _).mp
        (by rw [AlgEquiv.apply_symm_apply]; exact X.property)⟩
      map_add' := fun X Y => Subtype.ext (map_add L.toGGPAlgEquiv X.val Y.val)
      map_smul' := fun c X => Subtype.ext (map_smul L.toGGPAlgEquiv c X.val)
      left_inv := fun X => Subtype.ext (L.toGGPAlgEquiv.symm_apply_apply X.val)
      right_inv := fun X => Subtype.ext (L.toGGPAlgEquiv.apply_symm_apply X.val) }

/-- `L.lam (L.toGGPAlgEquiv X) = L.toGGP.luoOf.lam X`: `L.toGGPIso` is an isometry carrying
`L.zV i` to `L.toGGP.luoOf.zV i`. -/
theorem lam_toGGPAlgEquiv (X : L.toGGP.luoOf.Amb) :
    L.lam (L.toGGPAlgEquiv X) = L.toGGP.luoOf.lam X := by
  unfold lam
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← bform_isometry L.toGGPLuoIso.toIsometry]
  have h1 : L.toGGPLuoIso (L.zV (-(i : ℤ) - 1)) = L.toGGP.luoOf.zV (-(i : ℤ) - 1) :=
    L.toGGPIso_zV (by have := i.isLt; rw [abs_le]; omega)
  have h2 : L.toGGPLuoIso (L.zV (i : ℕ)) = L.toGGP.luoOf.zV (i : ℕ) :=
    L.toGGPIso_zV (by have := i.isLt; rw [abs_le]; omega)
  change bform L.toGGP.luoOf.QV (L.toGGPLuoIso (L.zV (-(i : ℤ) - 1)))
      (L.toGGPLuoIso (L.toGGPLuoIso.symm
        (L.toGGP.luoOf.sndA X (L.toGGPLuoIso (L.zV (i : ℕ)))))) = _
  rw [h1, h2, L.toGGPLuoIso.apply_symm_apply]

/-- **Strong cuspidality pulls back from `L` to `L.toGGP.luoOf`** along
`L.toGGPAlgEquivData.lieHomeomorph`. -/
theorem isScusp_comp_toGGP {f : ↥L.lie → ℂ} (hf : L.IsScusp f) :
    L.toGGP.luoOf.IsScusp (f ∘ L.toGGPAlgEquivData.lieHomeomorph) := by
  set D := L.toGGPAlgEquivData
  set φ := L.toGGPLuoIso.symm
  refine ⟨⟨hf.1.1.comp_continuous D.lieHomeomorph.continuous,
    hf.1.2.comp_homeomorph D.lieHomeomorph⟩, ?_⟩
  intro FW FV hP X hX μ hμ
  letI : MeasurableSpace ↥(L.toGGP.luoOf.lieUnip FW FV) :=
    L.toGGP.luoOf.instMeasurableSpaceLieUnip FW FV
  letI : MeasurableSpace ↥(L.lieUnip FW (FV.map φ)) :=
    L.instMeasurableSpaceLieUnip FW (FV.map φ)
  haveI : BorelSpace ↥(L.toGGP.luoOf.lieUnip FW FV) := ⟨rfl⟩
  haveI : BorelSpace ↥(L.lieUnip FW (FV.map φ)) := ⟨rfl⟩
  have hP' : L.IsProperFlagPair FW (FV.map φ) := by
    obtain ⟨g, hg, hnot⟩ := hP
    refine ⟨D.grpEquiv ⟨g, hg⟩, (D.grpEquiv ⟨g, hg⟩).property,
      fun hstab => hnot ⟨hstab.1, fun i => ?_⟩⟩
    have hi := hstab.2 i
    change ((FV.sub i).map (φ.toLinearEquiv : L.toGGP.luoOf.V →ₗ[F] L.V)).map
        (φ.toLinearEquiv.conjAlgEquiv F (L.toGGP.luoOf.sndA (g : L.toGGP.luoOf.Amb))) ≤
      (FV.sub i).map (φ.toLinearEquiv : L.toGGP.luoOf.V →ₗ[F] L.V) at hi
    exact (map_le_map_conjAlgEquiv_iff φ.toLinearEquiv _ _).mp hi
  have hpar' : (D.lieHomeomorph X : L.Amb) ∈ L.liePar FW (FV.map φ) := by
    refine ⟨(D.lieHomeomorph X).property, hX.2.1, ?_⟩
    change φ.toLinearEquiv.conjAlgEquiv F (L.toGGP.luoOf.sndA (X : L.toGGP.luoOf.Amb)) ∈
      endFlagStab (FV.map φ)
    exact (conjAlgEquiv_mem_endFlagStab_iff φ FV _).mpr hX.2.2
  have hunip : ∀ N : L.toGGP.luoOf.Amb,
      L.toGGPAlgEquiv N ∈ L.lieUnip FW (FV.map φ) ↔ N ∈ L.toGGP.luoOf.lieUnip FW FV :=
    fun N =>
      and_congr (D.mem_𝔤_iff N) (and_congr Iff.rfl (conjAlgEquiv_mem_endFlagUnip_iff φ FV _))
  let eU : ↥(L.toGGP.luoOf.lieUnip FW FV) ≃L[F] ↥(L.lieUnip FW (FV.map φ)) :=
    haveI := t2Space_of_moduleTopology F L.toGGP.luoOf.Amb
    haveI := isTopologicalRing_of_moduleTopology F L.toGGP.luoOf.Amb
    haveI := IsModuleTopology.toContinuousSMul F L.toGGP.luoOf.Amb
    haveI := t2Space_of_moduleTopology F L.Amb
    haveI := isTopologicalRing_of_moduleTopology F L.Amb
    haveI := IsModuleTopology.toContinuousSMul F L.Amb
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun N => ⟨L.toGGPAlgEquiv N.val, (hunip N.val).mpr N.property⟩
        invFun := fun N => ⟨L.toGGPAlgEquiv.symm N.val, (hunip _).mp
          (by rw [AlgEquiv.apply_symm_apply]; exact N.property)⟩
        map_add' := fun a b => Subtype.ext (map_add L.toGGPAlgEquiv a.val b.val)
        map_smul' := fun c a => Subtype.ext (map_smul L.toGGPAlgEquiv c a.val)
        left_inv := fun a => Subtype.ext (L.toGGPAlgEquiv.symm_apply_apply a.val)
        right_inv := fun a => Subtype.ext (L.toGGPAlgEquiv.apply_symm_apply a.val) }
  set em : ↥(L.toGGP.luoOf.lieUnip FW FV) ≃ᵐ ↥(L.lieUnip FW (FV.map φ)) :=
    eU.toHomeomorph.toMeasurableEquiv
  haveI : (μ.map em).IsAddHaarMeasure := eU.isAddHaarMeasure_map μ
  obtain ⟨hint, h0⟩ :=
    hf.2 FW (FV.map φ) hP' (D.lieHomeomorph X) hpar' (μ.map em) inferInstance
  have key : (fun N : ↥(L.toGGP.luoOf.lieUnip FW FV) =>
      (f ∘ D.lieHomeomorph) ⟨(X : L.toGGP.luoOf.Amb) + N,
        L.toGGP.luoOf.lie.add_mem X.property (L.toGGP.luoOf.lieUnip_le_lie FW FV N.property)⟩) =
      (fun N' : ↥(L.lieUnip FW (FV.map φ)) =>
        f ⟨(D.lieHomeomorph X : L.Amb) + N',
          L.lie.add_mem (D.lieHomeomorph X).property
            (L.lieUnip_le_lie FW (FV.map φ) N'.property)⟩) ∘ em := by
    funext N
    simp only [Function.comp_apply]
    congr 1
    apply Subtype.ext
    exact map_add L.toGGPAlgEquiv _ _
  refine ⟨?_, ?_⟩
  · rw [key]; exact (integrable_map_equiv em _).mp hint
  · rw [key]; exact (integral_map_equiv em _).symm.trans h0

private theorem toGGP_conjInv (y : ↥L.toGGP.luoOf.Gbar) (X : L.toGGP.luoOf.Amb) :
    L.conjInv (L.toGGPAlgEquivData.grpEquiv y) (L.toGGPAlgEquivData.Ψ X) =
      L.toGGPAlgEquivData.Ψ (L.toGGP.luoOf.conjInv y X) := by
  unfold conjInv
  rw [L.toGGPAlgEquivData.coe_grpEquiv_inv, L.toGGPAlgEquivData.coe_grpEquiv, ← map_mul,
    ← map_mul]

private theorem toGGP_extFn (f : ↥L.lie → ℂ) (Y : L.toGGP.luoOf.Amb) :
    L.extFn f (L.toGGPAlgEquivData.Ψ Y) =
      L.toGGP.luoOf.extFn (f ∘ L.toGGPAlgEquivData.lieHomeomorph) Y := by
  unfold extFn
  by_cases hY : Y ∈ L.toGGP.luoOf.lie
  · rw [dite_eq_left_of_eq_true (eq_true ((L.toGGPAlgEquivData.mem_𝔤_iff Y).mpr hY)),
      dite_eq_left_of_eq_true (eq_true hY)]
    rfl
  · rw [dite_eq_right_of_eq_false
        (eq_false fun h => hY ((L.toGGPAlgEquivData.mem_𝔤_iff Y).mp h)),
      dite_eq_right_of_eq_false (eq_false hY)]

private theorem kernelLie_toGGP_eq (ψ : NontrivialAddChar F) (μ𝔥 : Measure ↥L.lieH)
    (f : ↥L.lie → ℂ) (y : ↥L.toGGP.luoOf.Gbar) :
    L.kernelLie ψ μ𝔥 f (L.toGGPAlgEquivData.grpEquiv y) =
      L.toGGP.luoOf.kernelLie ψ
        (μ𝔥.map (L.toGGP_lieHEquiv.symm : ↥L.lieH → ↥L.toGGP.luoOf.lieH))
        (f ∘ L.toGGPAlgEquivData.lieHomeomorph) y := by
  set e𝔥 := L.toGGP_lieHEquiv
  have hμ𝔥_eq : (μ𝔥.map (e𝔥.symm : ↥L.lieH → ↥L.toGGP.luoOf.lieH)).map
      (e𝔥 : ↥L.toGGP.luoOf.lieH → ↥L.lieH) = μ𝔥 := by
    rw [Measure.map_map e𝔥.continuous.measurable e𝔥.symm.continuous.measurable]
    have hcomp : (e𝔥 : ↥L.toGGP.luoOf.lieH → ↥L.lieH) ∘
        (e𝔥.symm : ↥L.lieH → ↥L.toGGP.luoOf.lieH) = id :=
      funext fun Z => e𝔥.apply_symm_apply Z
    rw [hcomp, Measure.map_id]
  unfold kernelLie
  have hme𝔥 : MeasurableEmbedding (e𝔥 : ↥L.toGGP.luoOf.lieH → ↥L.lieH) :=
    e𝔥.toHomeomorph.measurableEmbedding
  conv_lhs => rw [← hμ𝔥_eq]
  rw [hme𝔥.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  change L.extFn f (L.conjInv (L.toGGPAlgEquivData.grpEquiv y) (L.toGGPAlgEquivData.Ψ X.val)) *
      ψ (L.lam (L.toGGPAlgEquiv X.val)) = _
  rw [L.toGGP_conjInv, L.toGGP_extFn, L.lam_toGGPAlgEquiv]
  rfl

private theorem kernelLie_mul_left_toGGP (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    (ψ : NontrivialAddChar F) (μ𝔥 : Measure ↥L.lieH) [μ𝔥.IsAddHaarMeasure]
    (f : ↥L.lie → ℂ) (s : ↥L.Hbar) (x : ↥L.Gbar) :
    L.kernelLie ψ μ𝔥 f (L.Hbar.subtype s * x) = L.kernelLie ψ μ𝔥 f x := by
  set d := L.toGGP
  have hV' : ¬ IsHypPlane d.QV := L.not_isHypPlane_toGGP_QV hV
  set eG := L.toGGPAlgEquivData.grpEquiv
  set eH := L.toGGP_hbarEquiv
  set e𝔥 := L.toGGP_lieHEquiv
  set μ𝔥' : Measure ↥d.luoOf.lieH := μ𝔥.map (e𝔥.symm : ↥L.lieH → ↥d.luoOf.lieH)
  haveI : μ𝔥'.IsAddHaarMeasure := e𝔥.symm.isAddHaarMeasure_map μ𝔥
  obtain ⟨eG0, heG0⟩ := d.exists_continuousMulEquiv_toGbar hW hV'
  obtain ⟨eH0, heH0⟩ := d.exists_continuousMulEquiv_HmodAGH hW hV' eG0 heG0
  have heH0' : ∀ h : ↥d.H,
      (eH0 (QuotientGroup.mk h) : ↥d.luoOf.Gbar) = d.toGbar (h : ↥d.G) := by
    intro h
    refine (heH0 _).trans ((congrFun heG0 _).trans ?_)
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul d.AG (h : ↥d.G)
    change d.toGbar (Quotient.out (QuotientGroup.mk (h : ↥d.G) : d.GmodAG)) = _
    rw [hn, map_mul, d.toGbar_eq_one_of_mem_AG hW hV' n.property, mul_one]
  have hE0 := d.isExpCompatH_map_toSOHCLE eH0 heH0'
  haveI := hE0.1
  haveI := submodule_isTopologicalAddGroup d.luoOf.lieH
  obtain ⟨_, _, _, _, _⟩ := submodule_topology d.luoOf.lieH
  set c' : NNReal := Measure.addHaarScalarFactor μ𝔥' (d.measH0.map d.toSOHCLE)
  have hμ𝔥' : μ𝔥' = c' • (d.measH0.map d.toSOHCLE) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  obtain ⟨y, rfl⟩ := eG.surjective x
  obtain ⟨s', rfl⟩ := eH.surjective s
  rw [L.toGGP_hbarEquiv_subtype s', ← map_mul, L.kernelLie_toGGP_eq, L.kernelLie_toGGP_eq]
  unfold kernelLie
  change (∫ X : ↥d.luoOf.lieH, _ ∂μ𝔥') = ∫ X : ↥d.luoOf.lieH, _ ∂μ𝔥'
  rw [hμ𝔥', integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  congr 1
  exact d.luoOf.kernelLie_mul_left ψ (d.map_conj_map_haar eH0) hE0 _ s'.property y

/-- **Integrability of `K^Lie` transfers from `L.toGGP.luoOf` to `L`** for arbitrary Haar measures
`μG`, `μH`, any additive Haar measure `μ𝔥` on `L.lieH`, and any Weil measure `m` on
`H̄(F)\Ḡ(F)`. -/
theorem integrable_kernelLie_of_toGGP (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    (ψ : NontrivialAddChar F)
    (μG : Measure ↥L.Gbar) [μG.IsHaarMeasure]
    (μH : Measure ↥L.Hbar) [μH.IsHaarMeasure]
    (μ𝔥 : Measure ↥L.lieH) [μ𝔥.IsAddHaarMeasure]
    (m : Measure (CosetSpace L.Hbar.subtype))
    (hm : IsWeilMeasure L.Hbar.subtype μG μH m)
    {f : ↥L.lie → ℂ}
    (hint : ∀ (μG' : Measure ↥L.toGGP.luoOf.Gbar) [μG'.IsHaarMeasure]
      (μH' : Measure ↥L.toGGP.luoOf.Hbar) [μH'.IsHaarMeasure]
      (μ𝔥' : Measure ↥L.toGGP.luoOf.lieH) [μ𝔥'.IsAddHaarMeasure]
      (m' : Measure (CosetSpace L.toGGP.luoOf.Hbar.subtype)),
      IsWeilMeasure L.toGGP.luoOf.Hbar.subtype μG' μH' m' →
      Integrable (fun q => L.toGGP.luoOf.kernelLie ψ μ𝔥'
        (f ∘ L.toGGPAlgEquivData.lieHomeomorph)
        (CosetSpace.out L.toGGP.luoOf.Hbar.subtype q)) m') :
    Integrable (fun q => L.kernelLie ψ μ𝔥 f (CosetSpace.out L.Hbar.subtype q)) m := by
  set d := L.toGGP
  haveI := d.isMulRightInvariant_haar_HmodAGH
  have hV' : ¬ IsHypPlane d.QV := L.not_isHypPlane_toGGP_QV hV
  set D := L.toGGPAlgEquivData
  set eG := D.grpEquiv
  set eH := L.toGGP_hbarEquiv
  set e𝔥 := L.toGGP_lieHEquiv
  obtain ⟨eG0, heG0⟩ := d.exists_continuousMulEquiv_toGbar hW hV'
  obtain ⟨eH0, heH0⟩ := d.exists_continuousMulEquiv_HmodAGH hW hV' eG0 heG0
  have hcomp0 : ∀ s, d.luoOf.Hbar.subtype (eH0 s) = eG0 (d.toGmodAG s) := fun s => heH0 s
  haveI : SecondCountableTopology ↥d.luoOf.Gbar := eG0.symm.isEmbedding.secondCountableTopology
  haveI : SecondCountableTopology ↥d.luoOf.Hbar := eH0.symm.isEmbedding.secondCountableTopology
  haveI : LocallyCompactSpace ↥d.luoOf.Hbar := eH0.symm.isClosedEmbedding.locallyCompactSpace
  haveI : T2Space ↥d.luoOf.Hbar := eH0.symm.isEmbedding.t2Space
  haveI : SecondCountableTopology ↥L.Gbar := eG.symm.isEmbedding.secondCountableTopology
  haveI : SecondCountableTopology ↥L.Hbar := eH.symm.isEmbedding.secondCountableTopology
  haveI : LocallyCompactSpace ↥L.Hbar := eH.symm.isClosedEmbedding.locallyCompactSpace
  haveI : T2Space ↥L.Hbar := eH.symm.isEmbedding.t2Space
  have hHemb' : IsClosedEmbedding d.luoOf.Hbar.subtype := by
    have hfun : (d.luoOf.Hbar.subtype : ↥d.luoOf.Hbar → ↥d.luoOf.Gbar) =
        eG0 ∘ d.toGmodAG ∘ eH0.symm := by
      funext s
      simp only [Function.comp_apply, ← hcomp0, ContinuousMulEquiv.apply_symm_apply]
    rw [hfun]
    exact eG0.toHomeomorph.isClosedEmbedding.comp
      (d.isClosedEmbedding_toGmodAG.comp eH0.symm.toHomeomorph.isClosedEmbedding)
  have hHemb : IsClosedEmbedding L.Hbar.subtype := by
    have hfun : (L.Hbar.subtype : ↥L.Hbar → ↥L.Gbar) =
        eG ∘ d.luoOf.Hbar.subtype ∘ eH.symm := by
      funext s
      simp only [Function.comp_apply]
      have := L.toGGP_hbarEquiv_subtype (eH.symm s)
      simpa [eG, eH] using this
    rw [hfun]
    exact eG.toHomeomorph.isClosedEmbedding.comp
      (hHemb'.comp eH.symm.toHomeomorph.isClosedEmbedding)
  set μG' : Measure ↥d.luoOf.Gbar := μG.map (eG.symm : ↥L.Gbar → ↥d.luoOf.Gbar)
  set μH' : Measure ↥d.luoOf.Hbar := μH.map (eH.symm : ↥L.Hbar → ↥d.luoOf.Hbar)
  set μ𝔥' : Measure ↥d.luoOf.lieH := μ𝔥.map (e𝔥.symm : ↥L.lieH → ↥d.luoOf.lieH)
  haveI : μG'.IsHaarMeasure :=
    eG.symm.toMulEquiv.isHaarMeasure_map μG eG.symm.continuous eG.continuous
  haveI : μH'.IsHaarMeasure :=
    eH.symm.toMulEquiv.isHaarMeasure_map μH eH.symm.continuous eH.continuous
  haveI : μ𝔥'.IsAddHaarMeasure := e𝔥.symm.isAddHaarMeasure_map μ𝔥
  haveI : (d.measGmodAG.map (eG0 : d.GmodAG → ↥d.luoOf.Gbar)).IsHaarMeasure :=
    eG0.toMulEquiv.isHaarMeasure_map d.measGmodAG eG0.continuous eG0.symm.continuous
  haveI : (d.measGmodAG.map (eG0 : d.GmodAG → ↥d.luoOf.Gbar)).IsMulRightInvariant :=
    Measure.isMulRightInvariant_map eG0.toMulEquiv.toMulHom
      eG0.continuous.measurable eG0.surjective
  haveI : ((Measure.haar : Measure d.HmodAGH).map
      (eH0 : d.HmodAGH → ↥d.luoOf.Hbar)).IsHaarMeasure :=
    eH0.toMulEquiv.isHaarMeasure_map Measure.haar eH0.continuous eH0.symm.continuous
  haveI : ((Measure.haar : Measure d.HmodAGH).map
      (eH0 : d.HmodAGH → ↥d.luoOf.Hbar)).IsMulRightInvariant :=
    Measure.isMulRightInvariant_map eH0.toMulEquiv.toMulHom
      eH0.continuous.measurable eH0.surjective
  haveI : μG'.IsMulRightInvariant := by
    rw [Measure.isMulLeftInvariant_eq_smul μG'
      (d.measGmodAG.map (eG0 : d.GmodAG → ↥d.luoOf.Gbar))]
    infer_instance
  haveI : μH'.IsMulRightInvariant := by
    rw [Measure.isMulLeftInvariant_eq_smul μH'
      ((Measure.haar : Measure d.HmodAGH).map (eH0 : d.HmodAGH → ↥d.luoOf.Hbar))]
    infer_instance
  have hμG_eq : μG'.map (eG : ↥d.luoOf.Gbar → ↥L.Gbar) = μG :=
    eG.toHomeomorph.toMeasurableEquiv.map_map_symm
  have hμH_eq : μH'.map (eH : ↥d.luoOf.Hbar → ↥L.Hbar) = μH :=
    eH.toHomeomorph.toMeasurableEquiv.map_map_symm
  haveI : μG.IsMulRightInvariant := by
    rw [← hμG_eq]; exact Measure.isMulRightInvariant_map eG.toMulEquiv.toMulHom
      eG.continuous.measurable eG.surjective
  haveI : μH.IsMulRightInvariant := by
    rw [← hμH_eq]; exact Measure.isMulRightInvariant_map eH.toMulEquiv.toMulHom
      eH.continuous.measurable eH.surjective
  obtain ⟨m', hm', -⟩ :=
    weil_quotient d.luoOf.Hbar.subtype continuous_subtypeVal hHemb' μG' μH'
  set ē := CosetSpace.mapHomeomorph d.luoOf.Hbar.subtype L.Hbar.subtype eH.toMulEquiv eG
    L.toGGP_hbarEquiv_subtype
  have hm_eq : m = m'.map ē := by
    have hm1 := IsWeilMeasure.map hm' eH eG L.toGGP_hbarEquiv_subtype
    rw [hμG_eq, hμH_eq] at hm1
    exact hm.unique continuous_subtypeVal hHemb hm1
  have hKinv : ∀ (s : ↥L.Hbar) (x : ↥L.Gbar),
      L.kernelLie ψ μ𝔥 f (L.Hbar.subtype s * x) = L.kernelLie ψ μ𝔥 f x :=
    L.kernelLie_mul_left_toGGP hW hV ψ μ𝔥 f
  rw [hm_eq, integrable_map_mapHomeomorph_iff eH.toMulEquiv eG L.toGGP_hbarEquiv_subtype m' _ hKinv]
  simpa only [eG, D, μ𝔥', e𝔥, L.kernelLie_toGGP_eq] using hint μG' μH' μ𝔥' m' hm'

/-- **Integrability of the orbital-pairing integrand transfers from `L.toGGP.luoOf` to `L`** for
any Haar measure `μG` on `L.Gbar`. -/
theorem integrable_orbitalIntegrand_of_toGGP (ψ : NontrivialAddChar F)
    (μG : Measure ↥L.Gbar) [μG.IsHaarMeasure]
    {f f' : ↥L.lie → ℂ}
    (hint : ∀ (μG' : Measure ↥L.toGGP.luoOf.Gbar) [μG'.IsHaarMeasure],
      Integrable (fun x : ↥L.toGGP.luoOf.Gbar =>
        ∫ X : ↥L.toGGP.luoOf.lie,
          L.toGGP.luoOf.extFn (f ∘ L.toGGPAlgEquivData.lieHomeomorph)
            (L.toGGP.luoOf.conjInv x X) *
            (f' ∘ L.toGGPAlgEquivData.lieHomeomorph) X ∂L.toGGP.luoOf.measLie ψ) μG') :
    Integrable (fun x : ↥L.Gbar =>
      ∫ X : ↥L.lie, L.extFn f (L.conjInv x X) * f' X ∂L.measLie ψ) μG := by
  set D := L.toGGPAlgEquivData
  set eG := D.grpEquiv
  set μG' : Measure ↥L.toGGP.luoOf.Gbar :=
    μG.map (eG.symm : ↥L.Gbar → ↥L.toGGP.luoOf.Gbar)
  haveI : μG'.IsHaarMeasure :=
    eG.symm.toMulEquiv.isHaarMeasure_map μG eG.symm.continuous eG.continuous
  have hμG_eq : μG'.map (eG : ↥L.toGGP.luoOf.Gbar → ↥L.Gbar) = μG :=
    eG.toHomeomorph.toMeasurableEquiv.map_map_symm
  have hmeG : MeasurableEmbedding (eG : ↥L.toGGP.luoOf.Gbar → ↥L.Gbar) :=
    eG.toHomeomorph.measurableEmbedding
  rw [← hμG_eq, hmeG.integrable_map_iff]
  have hmeas : L.measLie ψ = (L.toGGP.luoOf.measLie ψ).map D.lieHomeomorph :=
    D.selfDualHaar_map ψ
  have hpoint : ∀ x : ↥L.toGGP.luoOf.Gbar,
      (∫ X : ↥L.lie, L.extFn f (L.conjInv (eG x) X) * f' X ∂L.measLie ψ) =
      ∫ X : ↥L.toGGP.luoOf.lie,
        L.toGGP.luoOf.extFn (f ∘ D.lieHomeomorph) (L.toGGP.luoOf.conjInv x X) *
          (f' ∘ D.lieHomeomorph) X ∂L.toGGP.luoOf.measLie ψ := by
    intro x
    rw [hmeas, D.lieHomeomorph.measurableEmbedding.integral_map]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    change L.extFn f (L.conjInv (L.toGGPAlgEquivData.grpEquiv x) (L.toGGPAlgEquivData.Ψ X.val)) *
        (f' ∘ D.lieHomeomorph) X = _
    rw [L.toGGP_conjInv, L.toGGP_extFn]
  change Integrable (fun x : ↥L.toGGP.luoOf.Gbar =>
    ∫ X : ↥L.lie, L.extFn f (L.conjInv (eG x) X) * f' X ∂L.measLie ψ) μG'
  simpa only [hpoint] using hint μG'

end LuoDatum

end GSpinGGP
