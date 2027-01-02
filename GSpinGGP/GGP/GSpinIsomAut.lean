/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.Levi
import GSpinGGP.GGP.LeviTransport
import GSpinGGP.GGP.QuadClassify
import GSpinGGP.GGP.SpecialLatticeMax
import GSpinGGP.GGP.TorusEmbed
import GSpinGGP.Foundations.WeilMeasureSES
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Automorphisms of `GSpin(Q)` and `G = GSpin(W) × GSpin(V)` induced by isometries

An orthogonal equivalence `φ : Q₁.IsometryEquiv Q₂` induces a group isomorphism
`GSpin.mapEquiv : GSpin Q₁ ≃* GSpin Q₂` by functoriality of the Clifford algebra (groups as in
Thesis §5.1.2, p. 74).  For `Q₁ = Q₂ = Q`, a pair of orthogonal automorphisms `φW : O(W)`,
`φV : O(V)` (in general with determinant `±1`) induces topological group automorphisms
`GSpin.isomAut` of `GSpin(W)` and `GSpin(V)` and `d.isomAut φW φV` of `G = GSpin(W) × GSpin(V)`
(outer in general for even dimension, acting as conjugation by `GPin(W) × GPin(V)`).

Main declarations:
* `GSpin.mapEquiv`, `GSpin.isomMulEquiv`, `GSpin.isomAut`, `GGPData.isomAut`: the induced
  isomorphisms on `GSpin(Q)` and `G = GSpin(W) × GSpin(V)`.
* Transport of `specP`, central scalars, `splitCentralGSpin`, `A_G(F)`, `flagStab`, `flagUnip`,
  `flagLevi`, `wtScalar`, `wtDet`, `latticeStab`, `SpecialLattice.IsAdapted`, `whittB`, `whittU`,
  `IsProperFlagPair`, and `regularSet`.
* `isomMulEquiv_comp_self_eq_conj`: when `specP Q h = φ²`, `(GSpin.isomMulEquiv hQ φ)²` is
  conjugation by `h`.
-/

noncomputable section

open Topology Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

section GSpinAut

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- **Isomorphism `GSpin(Q₁) ≃* GSpin(Q₂)` induced by an isometry `e : Q₁.IsometryEquiv Q₂`**
(groups as in Thesis §5.1.2, p. 74; functoriality of the Clifford algebra). -/
def GSpin.mapEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h₁ : IsNondeg Q₁) (h₂ : IsNondeg Q₂) (e : Q₁.IsometryEquiv Q₂) :
    GSpin Q₁ ≃* GSpin Q₂ where
  toFun := GSpin.map e.toIsometry h₁
  invFun := GSpin.map e.symm.toIsometry h₂
  left_inv g := GSpin.map_symm_map e h₁ h₂ g
  right_inv g := GSpin.map_symm_map e.symm h₂ h₁ g
  map_mul' := map_mul (GSpin.map e.toIsometry h₁)

@[simp] theorem GSpin.mapEquiv_symm {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [Module.Finite K V₁] [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h₁ : IsNondeg Q₁) (h₂ : IsNondeg Q₂) (e : Q₁.IsometryEquiv Q₂) :
    (GSpin.mapEquiv h₁ h₂ e).symm = GSpin.mapEquiv h₂ h₁ e.symm := rfl

@[simp] theorem GSpin.coe_mapEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [Module.Finite K V₁] [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h₁ : IsNondeg Q₁) (h₂ : IsNondeg Q₂) (e : Q₁.IsometryEquiv Q₂) (g : GSpin Q₁) :
    (((GSpin.mapEquiv h₁ h₂ e g : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂)) =
      CliffordAlgebra.equivOfIsometry e (((g : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁)) :=
  rfl

variable {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
variable {Q : QuadraticForm K V}

/-- **Automorphism of `GSpin(Q)` induced by an isometry `φ : O(V, Q)`** (groups as in Thesis
§5.1.2, p. 74; functoriality of the Clifford algebra; outer in general for even dimension). -/
def GSpin.isomMulEquiv (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) : GSpin Q ≃* GSpin Q :=
  GSpin.mapEquiv hQ hQ φ

@[simp] theorem GSpin.isomMulEquiv_symm (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) :
    (GSpin.isomMulEquiv hQ φ).symm = GSpin.isomMulEquiv hQ φ.symm := rfl

@[simp] theorem GSpin.coe_isomMulEquiv (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) (g : GSpin Q) :
    (((GSpin.isomMulEquiv hQ φ g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) =
      CliffordAlgebra.equivOfIsometry φ (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) :=
  rfl

/-- `specP` conjugates by `φ` under `GSpin.mapEquiv`. -/
theorem specP_mapEquiv {V' : Type*} [AddCommGroup V'] [Module K V'] [Module.Finite K V']
    {Q' : QuadraticForm K V'} (hQ : IsNondeg Q) (hQ' : IsNondeg Q') (φ : Q.IsometryEquiv Q')
    (g : GSpin Q) (v : V) : specP Q' (GSpin.mapEquiv hQ hQ' φ g) (φ v) = φ (specP Q g v) :=
  specP_map_apply φ.toIsometry hQ g v

/-- `specP` conjugates by `φ` under `GSpin.isomMulEquiv`. -/
theorem specP_isomMulEquiv (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) (g : GSpin Q) (v : V) :
    specP Q (GSpin.isomMulEquiv hQ φ g) (φ v) = φ (specP Q g v) :=
  specP_mapEquiv hQ hQ φ g v

/-- `specP (isomMulEquiv φ g)` as a conjugated linear equivalence. -/
theorem specP_isomMulEquiv_eq_conj (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) (g : GSpin Q) :
    (specP Q (GSpin.isomMulEquiv hQ φ g) : V →ₗ[K] V) =
      φ.toLinearEquiv.conj (specP Q g : V →ₗ[K] V) := by
  ext v
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have h := specP_isomMulEquiv hQ φ g (φ.symm v)
  simpa using h

/-- `GSpin.isomMulEquiv` fixes central scalars pointwise. -/
theorem isomMulEquiv_scalarGSpin (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) (c : Kˣ) :
    GSpin.isomMulEquiv hQ φ (scalarGSpin Q c) = scalarGSpin Q c :=
  map_scalarGSpin φ.toIsometry hQ c

/-- `GSpin(φ)` carries the split centre to the split centre, for an isometry `φ : Q ≅ Q'`
(including hyperbolic planes). -/
theorem map_mem_splitCentralGSpin_iff {V' : Type*} [AddCommGroup V'] [Module K V']
    [Module.Finite K V'] {Q' : QuadraticForm K V'} (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q')
    (g : GSpin Q) :
    GSpin.map φ.toIsometry hQ g ∈ splitCentralGSpin Q' ↔ g ∈ splitCentralGSpin Q := by
  classical
  have hQ' := LeviAux.isNondeg_of_isometryEquiv φ hQ
  unfold splitCentralGSpin
  rw [isHypPlane_iff_of_isometryEquiv φ]
  split_ifs
  · simp
  · constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, (GSpin.mapEquiv hQ hQ' φ).injective ?_⟩
      exact (map_scalarGSpin φ.toIsometry hQ c).trans hc
    · rintro ⟨c, rfl⟩
      exact ⟨c, (map_scalarGSpin φ.toIsometry hQ c).symm⟩

/-- `GSpin.isomMulEquiv` preserves `splitCentralGSpin Q` (including on a hyperbolic plane). -/
theorem isomMulEquiv_mem_splitCentralGSpin_iff (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q)
    (g : GSpin Q) :
    GSpin.isomMulEquiv hQ φ g ∈ splitCentralGSpin Q ↔ g ∈ splitCentralGSpin Q :=
  map_mem_splitCentralGSpin_iff hQ φ g

omit [Module.Finite K V] in
private theorem equivOfIsometry_mem_gspin {V' : Type*} [AddCommGroup V'] [Module K V']
    {Q' : QuadraticForm K V'} (ψ : Q.IsometryEquiv Q') {Y : CliffordAlgebra Q} (hY : Y ∈ gspin Q) :
    CliffordAlgebra.equivOfIsometry ψ Y ∈ gspin Q' := by
  obtain ⟨hY0, hY1⟩ := hY
  refine ⟨?_, fun v => ?_⟩
  · refine mem_evenOdd_zero_of_map ψ.symm.toIsometry
      (CliffordAlgebra.equivOfIsometry ψ.symm).injective ?_
    change (CliffordAlgebra.equivOfIsometry ψ).symm
      (CliffordAlgebra.equivOfIsometry ψ Y) ∈ CliffordAlgebra.evenOdd Q 0
    rw [AlgEquiv.symm_apply_apply]
    exact hY0
  · obtain ⟨w, hw⟩ := hY1 (ψ.symm v)
    refine ⟨ψ w, ?_⟩
    change CliffordAlgebra.ι Q' (ψ w) =
      CliffordAlgebra.equivOfIsometry ψ Y * CliffordAlgebra.ι Q' v -
        CliffordAlgebra.ι Q' v * CliffordAlgebra.equivOfIsometry ψ Y
    have hι : ∀ u : V, CliffordAlgebra.equivOfIsometry ψ (CliffordAlgebra.ι Q u) =
        CliffordAlgebra.ι Q' (ψ u) := fun u => CliffordAlgebra.map_apply_ι ψ.toIsometry u
    have hw' : CliffordAlgebra.ι Q w = Y * CliffordAlgebra.ι Q (ψ.symm v) -
        CliffordAlgebra.ι Q (ψ.symm v) * Y := hw
    have hmap := congrArg (CliffordAlgebra.equivOfIsometry ψ) hw'
    simp only [map_sub, map_mul, hι, QuadraticMap.IsometryEquiv.apply_symm_apply] at hmap
    exact hmap

omit [Module.Finite K V] in
/-- `CliffordAlgebra.equivOfIsometry φ` carries `gspin Q` onto `gspin Q'`. -/
theorem equivOfIsometry_mem_gspin_iff {V' : Type*} [AddCommGroup V'] [Module K V']
    {Q' : QuadraticForm K V'} (φ : Q.IsometryEquiv Q') (X : CliffordAlgebra Q) :
    CliffordAlgebra.equivOfIsometry φ X ∈ gspin Q' ↔ X ∈ gspin Q := by
  refine ⟨fun h => ?_, equivOfIsometry_mem_gspin φ⟩
  have h' := equivOfIsometry_mem_gspin φ.symm h
  rwa [show CliffordAlgebra.equivOfIsometry φ.symm (CliffordAlgebra.equivOfIsometry φ X) = X from
    (CliffordAlgebra.equivOfIsometry φ).symm_apply_apply X] at h'

/-- `GSpin.mapEquiv` carries `flagStab Fl` onto `flagStab (Fl.map φ)`. -/
theorem mapEquiv_mem_flagStab_map_iff {V' : Type*} [AddCommGroup V'] [Module K V']
    [Module.Finite K V'] {Q' : QuadraticForm K V'} (hQ : IsNondeg Q) (hQ' : IsNondeg Q')
    (φ : Q.IsometryEquiv Q')
    (Fl : IsotropicFlag Q) (g : GSpin Q) :
    GSpin.mapEquiv hQ hQ' φ g ∈ flagStab (Fl.map φ) ↔ g ∈ flagStab Fl := by
  have hsub : ∀ (i : Fin (Fl.len + 1)),
      Submodule.map (specP Q' (GSpin.mapEquiv hQ hQ' φ g) : V' →ₗ[K] V') ((Fl.map φ).sub i) =
        (Submodule.map (specP Q g : V →ₗ[K] V) (Fl.sub i)).map φ.toLinearEquiv.toLinearMap := by
    intro i
    ext w
    simp only [IsotropicFlag.map_sub, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨specP Q g u, ⟨u, hu, rfl⟩, (specP_mapEquiv hQ hQ' φ g u).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨φ u, ⟨u, hu, rfl⟩, specP_mapEquiv hQ hQ' φ g u⟩
  constructor
  · intro hg i
    have hi := hg i
    rw [hsub i] at hi
    exact Submodule.map_injective_of_injective φ.injective hi
  · intro hg i
    rw [hsub i, hg i]
    rfl

/-- `GSpin.mapEquiv` carries `flagUnip Fl` onto `flagUnip (Fl.map φ)`. -/
theorem mapEquiv_mem_flagUnip_map_iff {V' : Type*} [AddCommGroup V'] [Module K V']
    [Module.Finite K V'] {Q' : QuadraticForm K V'} (hQ : IsNondeg Q) (hQ' : IsNondeg Q')
    (φ : Q.IsometryEquiv Q')
    (Fl : IsotropicFlag Q) (g : GSpin Q) :
    GSpin.mapEquiv hQ hQ' φ g ∈ flagUnip (Fl.map φ) ↔ g ∈ flagUnip Fl := by
  have hbform : ∀ u v : V, bform Q' (φ u) (φ v) = bform Q u v :=
    fun u v => bform_isometry φ.toIsometry u v
  have horth : ∀ v : V, φ v ∈ (bform Q').orthogonal (Fl.map φ).top ↔
      v ∈ (bform Q).orthogonal Fl.top := fun v => by
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, IsotropicFlag.top, IsotropicFlag.map_len,
      IsotropicFlag.map_sub, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    constructor
    · intro h u hu
      have := h (φ u) ⟨u, hu, rfl⟩
      rwa [hbform] at this
    · rintro h _ ⟨u, hu, rfl⟩
      exact (hbform u v).trans (h u hu)
  have hnilp :
      IsNilpotent (((GSpin.mapEquiv hQ hQ' φ g : (CliffordAlgebra Q')ˣ) : CliffordAlgebra Q') - 1) ↔
      IsNilpotent (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1) := by
    let e := CliffordAlgebra.equivOfIsometry φ
    have he : ((GSpin.mapEquiv hQ hQ' φ g : (CliffordAlgebra Q')ˣ) : CliffordAlgebra Q') - 1 =
        e (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1) := by
      rw [map_sub, map_one]; rfl
    rw [he]
    exact ⟨fun h => by simpa using h.map e.symm.toRingHom, fun h => h.map e.toRingHom⟩
  constructor
  · rintro ⟨hst, hgr, hort, hnil⟩
    refine ⟨(mapEquiv_mem_flagStab_map_iff hQ hQ' φ Fl g).1 hst, fun i v hv => ?_,
      fun v hv => ?_, hnilp.1 hnil⟩
    · have h := hgr i (φ v) (Submodule.mem_map_of_mem hv)
      rw [specP_mapEquiv, ← map_sub] at h
      obtain ⟨u, hu, heq⟩ := h
      rwa [← φ.injective heq]
    · have h := hort (φ v) ((horth v).2 hv)
      rw [specP_mapEquiv, ← map_sub] at h
      obtain ⟨u, hu, heq⟩ := h
      rwa [← φ.injective heq]
  · rintro ⟨hst, hgr, hort, hnil⟩
    refine ⟨(mapEquiv_mem_flagStab_map_iff hQ hQ' φ Fl g).2 hst, fun i v hv => ?_,
      fun v hv => ?_, hnilp.2 hnil⟩
    · obtain ⟨u, hu, rfl⟩ := hv
      change specP Q' (GSpin.mapEquiv hQ hQ' φ g) (φ u) - φ u ∈ (Fl.map φ).sub i.castSucc
      rw [specP_mapEquiv, ← map_sub]
      exact Submodule.mem_map_of_mem (hgr i u hu)
    · have hu : φ.symm v ∈ (bform Q).orthogonal Fl.top :=
        (horth (φ.symm v)).1 (by simpa using hv)
      have h := Submodule.mem_map_of_mem (f := φ.toLinearEquiv.toLinearMap) (hort _ hu)
      have hsub : φ (specP Q g (φ.symm v) - φ.symm v) =
          specP Q' (GSpin.mapEquiv hQ hQ' φ g) v - v := by
        rw [map_sub, ← specP_mapEquiv, QuadraticMap.IsometryEquiv.apply_symm_apply]
      rwa [show (φ.toLinearEquiv.toLinearMap : V → V') (specP Q g (φ.symm v) - φ.symm v) =
        specP Q' (GSpin.mapEquiv hQ hQ' φ g) v - v from hsub] at h

/-- `GSpin.isomMulEquiv` carries `flagStab Fl` onto `flagStab (Fl.map φ)`. -/
theorem isomMulEquiv_mem_flagStab_map_iff (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q)
    (Fl : IsotropicFlag Q) (g : GSpin Q) :
    GSpin.isomMulEquiv hQ φ g ∈ flagStab (Fl.map φ) ↔ g ∈ flagStab Fl :=
  mapEquiv_mem_flagStab_map_iff hQ hQ φ Fl g

/-- `GSpin.isomMulEquiv` carries `flagUnip Fl` onto `flagUnip (Fl.map φ)`. -/
theorem isomMulEquiv_mem_flagUnip_map_iff (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q)
    (Fl : IsotropicFlag Q) (g : GSpin Q) :
    GSpin.isomMulEquiv hQ φ g ∈ flagUnip (Fl.map φ) ↔ g ∈ flagUnip Fl :=
  mapEquiv_mem_flagUnip_map_iff hQ hQ φ Fl g

/-- Conjugating an isotropic flag `F` by `g ∈ GSpin(V)`: the image flag `P(g)(F)`. -/
def IsotropicFlag.conj (F : IsotropicFlag Q) (g : GSpin Q) : IsotropicFlag Q :=
  F.map (specPIso g)

theorem IsotropicFlag.conj_sub (F : IsotropicFlag Q) (g : GSpin Q) (i : Fin (F.len + 1)) :
    (F.conj g).sub i = (F.sub i).map (specP Q g : V →ₗ[K] V) := rfl

theorem IsotropicFlag.conj_top (F : IsotropicFlag Q) (g : GSpin Q) :
    (F.conj g).top = F.top.map (specP Q g : V →ₗ[K] V) := rfl

/-- `GSpin.isomMulEquiv` at the inner orthogonal transformation `specPIso g` is inner conjugation
`h ↦ g * h * g⁻¹`. -/
theorem GSpin.isomMulEquiv_specPIso (hQ : IsNondeg Q) (g h : GSpin Q) :
    GSpin.isomMulEquiv hQ (specPIso g) h = g * h * g⁻¹ :=
  Subtype.ext (Units.ext (map_specPIso_apply g _))

/-- Conjugation of `flagStab`: `P_{g·F} = g P_F g⁻¹`. -/
theorem flagStab_conj (hQ : IsNondeg Q) (F : IsotropicFlag Q) (g : GSpin Q) :
    flagStab (F.conj g) = (flagStab F).map (MulAut.conj g).toMonoidHom := by
  ext h
  have := isomMulEquiv_mem_flagStab_map_iff hQ (specPIso g) F (g⁻¹ * h * g)
  rw [GSpin.isomMulEquiv_specPIso, show g * (g⁻¹ * h * g) * g⁻¹ = h by group] at this
  exact this.trans (Subgroup.mem_map_equiv (f := MulAut.conj g)).symm

/-- Conjugation of `flagUnip`: `N_{g·F} = g N_F g⁻¹`. -/
theorem flagUnip_conj_eq (hQ : IsNondeg Q) (F : IsotropicFlag Q) (g : GSpin Q) :
    flagUnip (F.conj g) = (flagUnip F).map (MulAut.conj g).toMonoidHom := by
  ext h
  have := isomMulEquiv_mem_flagUnip_map_iff hQ (specPIso g) F (g⁻¹ * h * g)
  rw [GSpin.isomMulEquiv_specPIso, show g * (g⁻¹ * h * g) * g⁻¹ = h by group] at this
  exact this.trans (Subgroup.mem_map_equiv (f := MulAut.conj g)).symm

/-- `GSpin.isomMulEquiv` carries `flagLevi b wt` onto `flagLevi (b.map φ) wt`. -/
theorem isomMulEquiv_mem_flagLevi_map_iff {ι : Type*} (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q)
    (b : Basis ι K V) (wt : ι → ℤ) (g : GSpin Q) :
    GSpin.isomMulEquiv hQ φ g ∈ flagLevi (Q := Q) (b.map φ.toLinearEquiv) wt ↔
      g ∈ flagLevi (Q := Q) b wt := by
  simp only [mem_flagLevi_iff, IsHomog, Basis.map_apply, Basis.map_repr, LinearEquiv.trans_apply]
  refine forall_congr' fun j => forall_congr' fun i => forall_congr' fun _ => ?_
  have h : φ.toLinearEquiv.symm (specP Q (GSpin.isomMulEquiv hQ φ g) (φ.toLinearEquiv (b j))) =
      specP Q g (b j) := by
    change φ.symm (specP Q (GSpin.isomMulEquiv hQ φ g) (φ (b j))) = specP Q g (b j)
    rw [specP_isomMulEquiv, φ.symm_apply_apply]
  rw [h]

/-- `GSpin.isomMulEquiv` carries `wtScalar Q b wt` onto `wtScalar Q (b.map φ) wt`. -/
theorem isomMulEquiv_mem_wtScalar_map_iff {ι : Type*} (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q)
    (b : Basis ι K V) (wt : ι → ℤ) (g : GSpin Q) :
    GSpin.isomMulEquiv hQ φ g ∈ wtScalar Q (b.map φ.toLinearEquiv) wt ↔
      g ∈ wtScalar Q b wt := by
  constructor
  · rintro ⟨t, ht0, ht⟩
    refine ⟨t, ht0, fun j => φ.injective ?_⟩
    change φ (specP Q g (b j)) = φ (t (wt j) • b j)
    rw [map_smul, ← specP_isomMulEquiv]
    exact ht j
  · rintro ⟨t, ht0, ht⟩
    refine ⟨t, ht0, fun j => ?_⟩
    change specP Q (GSpin.isomMulEquiv hQ φ g) (φ (b j)) = t (wt j) • φ (b j)
    rw [specP_isomMulEquiv, ht j, map_smul]

/-- `wtDet` is invariant under `GSpin.isomMulEquiv`. -/
theorem wtDet_isomMulEquiv {ι : Type*} (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q)
    (b : Basis ι K V) (wt : ι → ℤ) (w : ℤ) (m : flagLevi (Q := Q) b wt) :
    wtDet (Q := Q) (b.map φ.toLinearEquiv) wt w
        ⟨GSpin.isomMulEquiv hQ φ m.val,
          (isomMulEquiv_mem_flagLevi_map_iff hQ φ b wt m.val).2 m.property⟩ =
      wtDet (Q := Q) b wt w m := by
  apply Units.ext
  change LinearMap.det (wtBlock (b.map φ.toLinearEquiv) wt w
      (specP Q (GSpin.isomMulEquiv hQ φ m.val) : V →ₗ[K] V)) =
    LinearMap.det (wtBlock b wt w (specP Q m.val : V →ₗ[K] V))
  have hblk : wtBlock (b.map φ.toLinearEquiv) wt w
      (specP Q (GSpin.isomMulEquiv hQ φ m.val) : V →ₗ[K] V) =
      (φ.toLinearEquiv : V →ₗ[K] V) ∘ₗ wtBlock b wt w (specP Q m.val : V →ₗ[K] V) ∘ₗ
        (φ.toLinearEquiv.symm : V →ₗ[K] V) := by
    rw [specP_isomMulEquiv_eq_conj, wtBlock, wtBlock, wtProj_map]
    ext v
    simp [LinearEquiv.conj_apply]
  rw [hblk, LinearMap.det_conj]

/-- When `specP Q h = φ²`, `(GSpin.isomMulEquiv hQ φ)²` is conjugation by `h`. -/
theorem isomMulEquiv_comp_self_eq_conj (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) {h : GSpin Q}
    (hh : specP Q h = (φ.trans φ).toLinearEquiv) (g : GSpin Q) :
    GSpin.isomMulEquiv hQ φ (GSpin.isomMulEquiv hQ φ g) = h * g * h⁻¹ := by
  have e : φ.toIsometry.comp φ.toIsometry = (specPIso h).toIsometry :=
    QuadraticMap.Isometry.ext fun v => (LinearEquiv.congr_fun hh v).symm
  refine Subtype.ext (Units.ext ?_)
  change CliffordAlgebra.map φ.toIsometry (CliffordAlgebra.map φ.toIsometry _) = _
  rw [← AlgHom.comp_apply, CliffordAlgebra.map_comp_map, e, map_specPIso_apply]
  rfl

end GSpinAut

section GSpinAutTop

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
  [TopologicalSpace V] [IsModuleTopology F V]
variable {Q : QuadraticForm F V}

/-- **Topological group automorphism of `GSpin(Q)(F)` induced by an isometry `φ : O(V, Q)`**
(groups as in Thesis §5.1.2, p. 74; functoriality of the Clifford algebra). -/
def GSpin.isomAut (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) : GSpin Q ≃ₜ* GSpin Q where
  toMulEquiv := GSpin.isomMulEquiv hQ φ
  continuous_toFun := GSpin.continuous_map φ.toIsometry hQ
  continuous_invFun := GSpin.continuous_map φ.symm.toIsometry hQ

omit [TopologicalSpace V] [IsModuleTopology F V] in
@[simp] theorem GSpin.isomAut_symm (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) :
    (GSpin.isomAut hQ φ).symm = GSpin.isomAut hQ φ.symm := rfl

end GSpinAutTop

section GSpinAutPAdic

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
  [TopologicalSpace V] [IsModuleTopology F V]
variable {Q : QuadraticForm F V}

omit [TopologicalSpace V] [IsModuleTopology F V] in
/-- `GSpin.isomAut` preserves `latticeStab` of a transported special lattice. -/
theorem isomAut_mem_latticeStab_map_iff (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q)
    (S : SpecialLattice Q) (u : GSpin Q) :
    GSpin.isomAut hQ φ u ∈ latticeStab Q (S.map φ).R ↔ u ∈ latticeStab Q S.R := by
  change (Set.MapsTo (specP Q (GSpin.isomAut hQ φ u)) (S.map φ).R (S.map φ).R ∧
      Set.MapsTo (specP Q (GSpin.isomAut hQ φ u)⁻¹) (S.map φ).R (S.map φ).R) ↔
    (Set.MapsTo (specP Q u) S.R S.R ∧ Set.MapsTo (specP Q u⁻¹) S.R S.R)
  have hmaps : ∀ (g : GSpin Q),
      Set.MapsTo (specP Q (GSpin.isomAut hQ φ g)) (S.map φ).R (S.map φ).R ↔
        Set.MapsTo (specP Q g) S.R S.R := fun g => by
    rw [SpecialLattice.map_R]
    constructor
    · intro h v hv
      obtain ⟨w, hw, heq⟩ := h ⟨v, hv, rfl⟩
      have hsp := specP_isomMulEquiv hQ φ g v
      change specP Q (GSpin.isomAut hQ φ g) (φ v) = φ (specP Q g v) at hsp
      rw [hsp] at heq
      rwa [← φ.injective heq]
    · rintro h _ ⟨v, hv, rfl⟩
      exact ⟨specP Q g v, h hv, (specP_isomMulEquiv hQ φ g v).symm⟩
  rw [← map_inv (GSpin.isomAut hQ φ), hmaps u, hmaps u⁻¹]

end GSpinAutPAdic

section SpecialLatticeMap

variable {F : Type} [NontriviallyNormedField F]
variable {V : Type*} [AddCommGroup V] [Module F V]

theorem SpecialLattice.IsAdapted.map {Q : QuadraticForm F V} {S : SpecialLattice Q}
    {ι : Type*} {b : Basis ι F V} {wt : ι → ℤ} (hS : S.IsAdapted b wt)
    (φ : Q.IsometryEquiv Q) :
    (S.map φ).IsAdapted (b.map φ.toLinearEquiv) wt := by
  refine ⟨fun i => ?_, fun i => ?_, fun x hx => ?_⟩
  · obtain ⟨w, hw⟩ := hS.1 i
    exact ⟨w, by rw [wtSpan_map]; exact Submodule.mem_map_of_mem hw⟩
  · obtain ⟨w, hw⟩ := hS.2.1 i
    exact ⟨w, by rw [wtSpan_map]; exact Submodule.mem_map_of_mem hw⟩
  · rw [wtSpan_map]
    have hx' : φ.symm x ∈ S.Van := (S.mem_hypOrth_map_iff φ).1 hx
    have hmem := Submodule.mem_map_of_mem (f := φ.toLinearEquiv.toLinearMap) (hS.2.2 hx')
    simpa using hmem

end SpecialLatticeMap

namespace GGPData

section GAut

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F)

/-- **Topological group automorphism of `G = GSpin(W) × GSpin(V)` induced by isometries
`φW : O(W)`, `φV : O(V)`** (groups as in Thesis §5.1.2, p. 74; outer in general for even
dimension, acting as conjugation by `GPin(W) × GPin(V)`). -/
def isomAut (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) :
    ↥d.G ≃ₜ* ↥d.G :=
  d.pairEquiv.symm.trans
    (((GSpin.isomAut d.nondeg φW).prodCongr (GSpin.isomAut d.nondeg_QV φV)).trans d.pairEquiv)

@[simp] theorem isomAut_symm (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) :
    (d.isomAut φW φV).symm = d.isomAut φW.symm φV.symm := rfl

@[simp] theorem fst_isomAut (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (g : ↥d.G) : d.fst (d.isomAut φW φV g) = GSpin.isomAut d.nondeg φW (d.fst g) :=
  d.fst_pair _

@[simp] theorem snd_isomAut (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (g : ↥d.G) : d.snd (d.isomAut φW φV g) = GSpin.isomAut d.nondeg_QV φV (d.snd g) :=
  d.snd_pair _

private def ambientAut (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) :
    d.ambient ≃ₐ[F] d.ambient :=
  AlgEquiv.prodCongr (CliffordAlgebra.equivOfIsometry φW) (CliffordAlgebra.equivOfIsometry φV)

private theorem ambientAut_mem_lie_iff (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) (X : d.ambient) :
    d.ambientAut φW φV X ∈ d.lie ↔ X ∈ d.lie :=
  and_congr (equivOfIsometry_mem_gspin_iff φW X.1) (equivOfIsometry_mem_gspin_iff φV X.2)

/-- `d.isomAut φW φV` fixes scalar pairs pointwise. -/
theorem isomAut_scalarPair (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (c₁ c₂ : Fˣ) : d.isomAut φW φV (d.scalarPair c₁ c₂) = d.scalarPair c₁ c₂ :=
  d.G_ext (isomMulEquiv_scalarGSpin d.nondeg φW c₁) (isomMulEquiv_scalarGSpin d.nondeg_QV φV c₂)

/-- `d.isomAut φW φV` preserves `A_G(F)` (including on hyperbolic planes). -/
theorem isomAut_mem_AG_iff (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (g : ↥d.G) : d.isomAut φW φV g ∈ d.AG ↔ g ∈ d.AG := by
  have hmem : ∀ u : ↥d.G, u ∈ d.AG ↔
      d.fst u ∈ splitCentralGSpin d.QW ∧ d.snd u ∈ splitCentralGSpin d.QV := fun u => by
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨(d.fst u, d.snd u), ⟨ha, hb⟩, d.pair_fst_snd u⟩
  rw [hmem, hmem, fst_isomAut, snd_isomAut]
  exact and_congr (isomMulEquiv_mem_splitCentralGSpin_iff d.nondeg φW (d.fst g))
    (isomMulEquiv_mem_splitCentralGSpin_iff d.nondeg_QV φV (d.snd g))

/-- Off hyperbolic planes, `d.isomAut φW φV` fixes `A_G(F)` pointwise. -/
theorem isomAut_eq_self_of_mem_AG (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) {a : ↥d.G} (ha : a ∈ d.AG) :
    d.isomAut φW φV a = a := by
  obtain ⟨c₁, c₂, rfl⟩ := d.exists_eq_scalarPair_of_mem_AG hW hV ha
  exact d.isomAut_scalarPair φW φV c₁ c₂

/-- `d.isomAut φW φV` preserves `whittB`. -/
theorem isomAut_mem_whittB_map_iff (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (g : ↥d.G) :
    d.isomAut φW φV g ∈ d.whittB (FW.map φW) (FV.map φV) ↔ g ∈ d.whittB FW FV :=
  and_congr (isomMulEquiv_mem_flagStab_map_iff d.nondeg φW FW (d.fst g))
    (isomMulEquiv_mem_flagStab_map_iff d.nondeg_QV φV FV (d.snd g))

/-- `d.isomAut φW φV` preserves `whittU`. -/
theorem isomAut_mem_whittU_map_iff (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (g : ↥d.G) :
    d.isomAut φW φV g ∈ d.whittU (FW.map φW) (FV.map φV) ↔ g ∈ d.whittU FW FV :=
  and_congr (isomMulEquiv_mem_flagUnip_map_iff d.nondeg φW FW (d.fst g))
    (isomMulEquiv_mem_flagUnip_map_iff d.nondeg_QV φV FV (d.snd g))

/-- `d.isomAut φW φV` preserves `IsProperFlagPair`. -/
theorem isProperFlagPair_map_iff (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    d.IsProperFlagPair (FW.map φW) (FV.map φV) ↔ d.IsProperFlagPair FW FV := by
  let α := d.isomAut φW φV
  change d.whittB (FW.map φW) (FV.map φV) ≠ ⊤ ↔ d.whittB FW FV ≠ ⊤
  refine not_congr ⟨fun h => eq_top_iff.2 fun g _ => ?_, fun h => eq_top_iff.2 fun g _ => ?_⟩
  · exact (d.isomAut_mem_whittB_map_iff φW φV FW FV g).1 (h.symm ▸ Subgroup.mem_top _)
  · rw [← α.apply_symm_apply g]
    exact (d.isomAut_mem_whittB_map_iff φW φV FW FV _).2 (h.symm ▸ Subgroup.mem_top _)

/-- `d.isomAut φW φV` preserves the regular semisimple set `G_reg(F)`. -/
theorem isomAut_mem_regularSet_iff (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (g : ↥d.G) : d.isomAut φW φV g ∈ regularSet d.G d.lie ↔ g ∈ regularSet d.G d.lie :=
  GGPIso.isRegularSS_algEquiv_iff (d.ambientAut φW φV)
    (fun X => (d.ambientAut_mem_lie_iff φW φV X).symm) ((g : d.ambientˣ) : d.ambient)

/-- The restriction of `d.isomAut φW φV` to `whittU FW FV ≃ₜ* whittU (FW.map φW) (FV.map φV)`. -/
def isomAutWhittU (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    ↥(d.whittU FW FV) ≃ₜ* ↥(d.whittU (FW.map φW) (FV.map φV)) :=
  (d.isomAut φW φV).ofSubgroups _ _ (Subgroup.ext fun u => by
    rw [Subgroup.mem_map_equiv]
    have h := (d.isomAut_mem_whittU_map_iff φW φV FW FV ((d.isomAut φW φV).symm u)).symm
    rwa [(d.isomAut φW φV).apply_symm_apply] at h)

end GAut

end GGPData

end GSpinGGP
