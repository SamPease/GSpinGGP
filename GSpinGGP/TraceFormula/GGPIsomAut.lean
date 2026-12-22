/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ThetaF
import GSpinGGP.GGP.LeviTransport
import GSpinGGP.Foundations.OrthogonalExp
import GSpinGGP.GGP.SpecialK
import GSpinGGP.GGP.SpecialLatticeMax
import GSpinGGP.GGP.QuadClassify
import GSpinGGP.GGP.TorusEmbed

/-!
# Automorphisms of `G = GSpin(W) × GSpin(V)` induced by isometries, and transport of `θ_f`

A pair of orthogonal automorphisms `φW : O(W)`, `φV : O(V)` (in general with determinant `±1`, so
not necessarily in `SO`) induces topological group automorphisms `GSpin.isomAut` of `GSpin(W)` and
`GSpin(V)` (via `GSpin.map`, `Foundations/GSpin.lean`), hence a topological group automorphism
`d.isomAut φW φV` of `G = GSpin(W) × GSpin(V)` (in general outer, acting as conjugation by
`Pin(W) × Pin(V)`).

This file develops the transport of harmonic-analytic objects on `G(F)` along `d.isomAut φW φV`:
* `GSpin.isomAut`, `GGPData.isomAut`: the topological group automorphisms; `isomAut_scalarPair`
  (fixes the central scalars pointwise, hence fixes `A_G(F)` pointwise off hyperbolic planes).
* `map_isomAut_haar`: `d.isomAut φW φV` preserves `Measure.haar` on `G(F)`.  Proof: `(φW², φV²)`
  has determinant `1` (`det_sq_eq_one_of_isOrthogonal`), hence lifts to an element of `G(F)`
  (`gspin_specP_surjective_SO`), so `(d.isomAut φW φV)²` is inner conjugation, which preserves
  Haar measure (`isMulRightInvariant_haar_G`); since `mulEquivHaarChar ≥ 0`, its modulus is `1`.
* `isStronglyCuspidal_comp_isomAut`, `comp_isomAut_mem_scuspTestFn`: `d.isomAut φW φV` carries
  parabolic subgroups to parabolic subgroups (`IsotropicFlag.map`), preserving strong cuspidality
  and (off hyperbolic planes) `ScuspTestFn d χ`.
* `SpecialLattice.IsAdapted.map`, `FlagLeviDatum.mapIsom`, `ReducedLeviDatum.mapIsom`:
  transport of adapted special lattices (`SpecialLattice.map`, `GGP/SpecialLatticeMax.lean`),
  reduced Levi data, special compact subgroups, `IsMx`, `d_c t`, `v_M`, and `thetaFBP`
  (`thetaFBP_mapIsom`).
* `thetaF_comp_isomAut_of_cusp` and `thetaF_comp_isomAut`: for strongly cuspidal `f ∈ C_c^∞(G(F))`
  (via `waldspurger2010_lemme_5_3`, `thetaF_eq_thetaFBP`), and for `f ∈ ScuspTestFn d χ` off
  hyperbolic planes (via the cutoff `agCutoff`, `TraceFormula/ThetaF.lean`),
  `thetaF d (f ∘ d.isomAut φW φV) g = thetaF d f (d.isomAut φW φV g)`.
-/

noncomputable section

open MeasureTheory Topology Module
open scoped Pointwise NNReal ENNReal

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

section GSpinAut

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
variable {Q : QuadraticForm K V}

/-- **Automorphism of `GSpin(Q)` induced by an isometry `φ : O(V, Q)`** (via `GSpin.map`,
Thesis §5.1.2; in general outer when `det φ = -1`). -/
def GSpin.isomMulEquiv (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) : GSpin Q ≃* GSpin Q where
  toFun := GSpin.map φ.toIsometry hQ
  invFun := GSpin.map φ.symm.toIsometry hQ
  left_inv g := GSpin.map_symm_map φ hQ hQ g
  right_inv g := GSpin.map_symm_map φ.symm hQ hQ g
  map_mul' := map_mul (GSpin.map φ.toIsometry hQ)

@[simp] theorem GSpin.isomMulEquiv_symm (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) :
    (GSpin.isomMulEquiv hQ φ).symm = GSpin.isomMulEquiv hQ φ.symm := rfl

@[simp] theorem GSpin.coe_isomMulEquiv (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) (g : GSpin Q) :
    (((GSpin.isomMulEquiv hQ φ g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) =
      CliffordAlgebra.equivOfIsometry φ (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) :=
  rfl

/-- `specP` conjugates by `φ` under `GSpin.isomMulEquiv`. -/
theorem specP_isomMulEquiv (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) (g : GSpin Q) (v : V) :
    specP Q (GSpin.isomMulEquiv hQ φ g) (φ v) = φ (specP Q g v) :=
  specP_map_apply φ.toIsometry hQ g v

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

omit [Module.Finite K V] in
/-- `CliffordAlgebra.equivOfIsometry φ` preserves `gspin Q`. -/
theorem equivOfIsometry_mem_gspin_iff (φ : Q.IsometryEquiv Q) (X : CliffordAlgebra Q) :
    CliffordAlgebra.equivOfIsometry φ X ∈ gspin Q ↔ X ∈ gspin Q := by
  have hfwd : ∀ (ψ : Q.IsometryEquiv Q) (Y : CliffordAlgebra Q),
      Y ∈ gspin Q → CliffordAlgebra.equivOfIsometry ψ Y ∈ gspin Q := by
    rintro ψ Y ⟨hY0, hY1⟩
    refine ⟨?_, fun v => ?_⟩
    · refine mem_evenOdd_zero_of_map ψ.symm.toIsometry
        (CliffordAlgebra.equivOfIsometry ψ.symm).injective ?_
      change (CliffordAlgebra.equivOfIsometry ψ).symm
        (CliffordAlgebra.equivOfIsometry ψ Y) ∈ CliffordAlgebra.evenOdd Q 0
      rw [AlgEquiv.symm_apply_apply]
      exact hY0
    · obtain ⟨w, hw⟩ := hY1 (ψ.symm v)
      refine ⟨ψ w, ?_⟩
      change CliffordAlgebra.ι Q (ψ w) =
        CliffordAlgebra.equivOfIsometry ψ Y * CliffordAlgebra.ι Q v -
          CliffordAlgebra.ι Q v * CliffordAlgebra.equivOfIsometry ψ Y
      have hι : ∀ u : V, CliffordAlgebra.equivOfIsometry ψ (CliffordAlgebra.ι Q u) =
          CliffordAlgebra.ι Q (ψ u) := fun u => CliffordAlgebra.map_apply_ι ψ.toIsometry u
      have hw' : CliffordAlgebra.ι Q w = Y * CliffordAlgebra.ι Q (ψ.symm v) -
          CliffordAlgebra.ι Q (ψ.symm v) * Y := hw
      have hmap := congrArg (CliffordAlgebra.equivOfIsometry ψ) hw'
      simp only [map_sub, map_mul, hι, QuadraticMap.IsometryEquiv.apply_symm_apply] at hmap
      exact hmap
  refine ⟨fun h => ?_, hfwd φ X⟩
  have h' := hfwd φ.symm _ h
  rwa [show CliffordAlgebra.equivOfIsometry φ.symm (CliffordAlgebra.equivOfIsometry φ X) = X from
    (CliffordAlgebra.equivOfIsometry φ).symm_apply_apply X] at h'

/-- `GSpin.isomMulEquiv` carries `flagStab Fl` onto `flagStab (Fl.map φ)`. -/
theorem isomMulEquiv_mem_flagStab_map_iff (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q)
    (Fl : IsotropicFlag Q) (g : GSpin Q) :
    GSpin.isomMulEquiv hQ φ g ∈ flagStab (Fl.map φ) ↔ g ∈ flagStab Fl := by
  have hsub : ∀ (i : Fin (Fl.len + 1)),
      Submodule.map (specP Q (GSpin.isomMulEquiv hQ φ g) : V →ₗ[K] V) ((Fl.map φ).sub i) =
        (Submodule.map (specP Q g : V →ₗ[K] V) (Fl.sub i)).map φ.toLinearEquiv.toLinearMap := by
    intro i
    ext w
    simp only [IsotropicFlag.map_sub, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨specP Q g u, ⟨u, hu, rfl⟩, (specP_isomMulEquiv hQ φ g u).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨φ u, ⟨u, hu, rfl⟩, specP_isomMulEquiv hQ φ g u⟩
  constructor
  · intro hg i
    have hi := hg i
    rw [hsub i] at hi
    exact Submodule.map_injective_of_injective φ.injective hi
  · intro hg i
    rw [hsub i, hg i]
    rfl

/-- `GSpin.isomMulEquiv` carries `flagUnip Fl` onto `flagUnip (Fl.map φ)`. -/
theorem isomMulEquiv_mem_flagUnip_map_iff (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q)
    (Fl : IsotropicFlag Q) (g : GSpin Q) :
    GSpin.isomMulEquiv hQ φ g ∈ flagUnip (Fl.map φ) ↔ g ∈ flagUnip Fl := by
  have hbform : ∀ u v : V, bform Q (φ u) (φ v) = bform Q u v :=
    fun u v => bform_isometry φ.toIsometry u v
  have horth : ∀ v : V, φ v ∈ (bform Q).orthogonal (Fl.map φ).top ↔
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
      IsNilpotent (((GSpin.isomMulEquiv hQ φ g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1) ↔
      IsNilpotent (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1) := by
    let e := CliffordAlgebra.equivOfIsometry φ
    have he : ((GSpin.isomMulEquiv hQ φ g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1 =
        e (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1) := by
      rw [map_sub, map_one]; rfl
    rw [he]
    refine ⟨fun ⟨n, hn⟩ => ⟨n, e.injective ?_⟩, fun ⟨n, hn⟩ => ⟨n, ?_⟩⟩
    · rw [map_pow, map_zero]; exact hn
    · rw [← map_pow, hn, map_zero]
  constructor
  · rintro ⟨hst, hgr, hort, hnil⟩
    refine ⟨(isomMulEquiv_mem_flagStab_map_iff hQ φ Fl g).1 hst, fun i v hv => ?_,
      fun v hv => ?_, hnilp.1 hnil⟩
    · have h := hgr i (φ v) (Submodule.mem_map_of_mem hv)
      rw [specP_isomMulEquiv, ← map_sub] at h
      obtain ⟨u, hu, heq⟩ := h
      rwa [← φ.injective heq]
    · have h := hort (φ v) ((horth v).2 hv)
      rw [specP_isomMulEquiv, ← map_sub] at h
      obtain ⟨u, hu, heq⟩ := h
      rwa [← φ.injective heq]
  · rintro ⟨hst, hgr, hort, hnil⟩
    refine ⟨(isomMulEquiv_mem_flagStab_map_iff hQ φ Fl g).2 hst, fun i v hv => ?_,
      fun v hv => ?_, hnilp.2 hnil⟩
    · obtain ⟨u, hu, rfl⟩ := hv
      change specP Q (GSpin.isomMulEquiv hQ φ g) (φ u) - φ u ∈ (Fl.map φ).sub i.castSucc
      rw [specP_isomMulEquiv, ← map_sub]
      exact Submodule.mem_map_of_mem (hgr i u hu)
    · have hu : φ.symm v ∈ (bform Q).orthogonal Fl.top :=
        (horth (φ.symm v)).1 (by simpa using hv)
      have h := Submodule.mem_map_of_mem (f := φ.toLinearEquiv.toLinearMap) (hort _ hu)
      have hsub : φ (specP Q g (φ.symm v) - φ.symm v) =
          specP Q (GSpin.isomMulEquiv hQ φ g) v - v := by
        rw [map_sub, ← specP_isomMulEquiv, QuadraticMap.IsometryEquiv.apply_symm_apply]
      rwa [show (φ.toLinearEquiv.toLinearMap : V → V) (specP Q g (φ.symm v) - φ.symm v) =
        specP Q (GSpin.isomMulEquiv hQ φ g) v - v from hsub] at h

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
theorem wtDet_isomMulEquiv {ι : Type*} [Finite ι] (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q)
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

omit [Invertible (2 : K)] [Module.Finite K V] in
/-- `Algebra.norm` on `CliffordAlgebra Q` is invariant under `CliffordAlgebra.equivOfIsometry φ`. -/
theorem algebraNorm_equivOfIsometry (φ : Q.IsometryEquiv Q) (x : CliffordAlgebra Q) :
    Algebra.norm K (CliffordAlgebra.equivOfIsometry φ x) = Algebra.norm K x := by
  let e := CliffordAlgebra.equivOfIsometry φ
  rw [Algebra.norm_apply, Algebra.norm_apply]
  have hconj : Algebra.lmul K (CliffordAlgebra Q) (e x) =
      (e.toLinearEquiv : CliffordAlgebra Q →ₗ[K] CliffordAlgebra Q) ∘ₗ
        Algebra.lmul K (CliffordAlgebra Q) x ∘ₗ
        (e.toLinearEquiv.symm : CliffordAlgebra Q →ₗ[K] CliffordAlgebra Q) := by
    ext y
    change e x * y = e (x * e.symm y)
    rw [map_mul, AlgEquiv.apply_symm_apply]
  rw [hconj, LinearMap.det_conj]

/-- When `specP Q h = φ²`, `(GSpin.isomMulEquiv hQ φ)²` is conjugation by `h`. -/
theorem isomMulEquiv_comp_self_eq_conj (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) {h : GSpin Q}
    (hh : specP Q h = (φ.trans φ).toLinearEquiv) (g : GSpin Q) :
    GSpin.isomMulEquiv hQ φ (GSpin.isomMulEquiv hQ φ g) = h * g * h⁻¹ := by
  apply Subtype.ext; apply Units.ext
  let f₁ : CliffordAlgebra Q →ₐ[K] CliffordAlgebra Q :=
    (CliffordAlgebra.map φ.toIsometry).comp (CliffordAlgebra.map φ.toIsometry)
  let f₂ : CliffordAlgebra Q →ₐ[K] CliffordAlgebra Q :=
    { toFun := fun x =>
        ((h : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * x *
          (((h : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
      map_one' := by simp
      map_mul' := fun a b => by simp [mul_assoc]
      map_zero' := by simp
      map_add' := fun a b => by simp [mul_add, add_mul]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv] }
  have hfeq : f₁ = f₂ := by
    refine CliffordAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    change CliffordAlgebra.map φ.toIsometry (CliffordAlgebra.map φ.toIsometry
      (CliffordAlgebra.ι Q v)) = _
    rw [CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι]
    have hspec : specP Q h v = φ (φ v) := congrArg (fun e => e v) hh
    change CliffordAlgebra.ι Q (φ (φ v)) = _
    rw [← hspec]
    exact ι_specP h v
  exact congrArg (fun f => f (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))) hfeq

/-- `IsHypPlane` is preserved by an `IsometryEquiv` between finite-dimensional quadratic spaces. -/
theorem isHypPlane_iff_of_isometryEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [FiniteDimensional K V₁] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} (e : Q₁.IsometryEquiv Q₂) :
    IsHypPlane Q₁ ↔ IsHypPlane Q₂ := by
  have hbform : ∀ u v : V₁, bform Q₂ (e u) (e v) = bform Q₁ u v :=
    fun u v => bform_isometry e.toIsometry u v
  have hfr : finrank K V₁ = finrank K V₂ := e.toLinearEquiv.finrank_eq
  have hnd : IsNondeg Q₁ ↔ IsNondeg Q₂ := by
    rw [isNondeg_iff, isNondeg_iff]
    constructor
    · intro h x hx
      have h0 : e.symm x = 0 := h _ fun y => by
        rw [← hbform, e.apply_symm_apply]; exact hx (e y)
      rw [← e.apply_symm_apply x, h0, map_zero]
    · intro h x hx
      have h0 : e x = 0 := h _ fun y => by
        have := hx (e.symm y)
        rwa [← hbform, e.apply_symm_apply] at this
      exact e.injective (h0.trans (map_zero e).symm)
  have hwi : wittIndex Q₁ = wittIndex Q₂ := QuadClassify.wittIndex_eq_of_isometryEquiv e
  simp only [IsHypPlane, hfr, hnd, hwi]

end GSpinAut

section GSpinAutTop

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
  [TopologicalSpace V] [IsModuleTopology F V]
variable {Q : QuadraticForm F V}

/-- **Topological group automorphism of `GSpin(Q)(F)` induced by an isometry `φ : O(V, Q)`**. -/
def GSpin.isomAut (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) : GSpin Q ≃ₜ* GSpin Q where
  toMulEquiv := GSpin.isomMulEquiv hQ φ
  continuous_toFun := GSpin.continuous_map φ.toIsometry hQ
  continuous_invFun := GSpin.continuous_map φ.symm.toIsometry hQ

omit [TopologicalSpace V] [IsModuleTopology F V] in
@[simp] theorem GSpin.isomAut_symm (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) :
    (GSpin.isomAut hQ φ).symm = GSpin.isomAut hQ φ.symm := rfl

omit [TopologicalSpace V] [IsModuleTopology F V] in
theorem detChar_isomAut (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) (g : GSpin Q) :
    detChar Q (GSpin.isomAut hQ φ g) = detChar Q g := by
  apply Units.ext
  exact algebraNorm_equivOfIsometry φ (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))

end GSpinAutTop

section GSpinAutPAdic

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
  [TopologicalSpace V] [IsModuleTopology F V]
variable {Q : QuadraticForm F V}

omit [TopologicalSpace V] [IsModuleTopology F V] in
/-- Off a hyperbolic plane, `hcMap Q` is invariant under `GSpin.isomAut`. -/
theorem hcMap_isomAut_of_not_isHypPlane (hQ : IsNondeg Q) (hnh : ¬ IsHypPlane Q)
    (φ : Q.IsometryEquiv Q) (g : GSpin Q) :
    hcMap Q (GSpin.isomAut hQ φ g) = hcMap Q g := by
  simp only [hcMap, MonoidHom.prod_apply, MonoidHom.comp_apply, gspinChar₁, gspinChar₂,
    dite_eq_right hnh, detChar_isomAut, MonoidHom.one_apply]

omit [TopologicalSpace V] [IsModuleTopology F V] in
/-- `GSpin.isomAut` preserves `ker (hcMap Q)` (including on a hyperbolic plane). -/
theorem hcMap_isomAut_eq_one_iff (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) (g : GSpin Q) :
    hcMap Q (GSpin.isomAut hQ φ g) = 1 ↔ hcMap Q g = 1 := by
  by_cases hnh : IsHypPlane Q
  · have hchar : ∀ u : GSpin Q, hcMap Q u = 1 ↔
        ∃ C : Set (GSpin Q), IsCompact C ∧ ∀ k : ℤ, u ^ k ∈ C := fun u => by
      refine ⟨fun hu => ?_, fun ⟨C, hC, hk⟩ => hcMap_eq_one_of_zpow_mem_compact Q hC hk⟩
      refine ⟨(splitCentralGSpin Q : Set (GSpin Q)) ∩ hcMap Q ⁻¹' {1},
        isCompact_splitCentral_inter_ker_hcMap Q, fun k => ⟨?_, ?_⟩⟩
      · simp [splitCentralGSpin, hnh]
      · change hcMap Q (u ^ k) = 1; rw [map_zpow, hu, one_zpow]
    rw [hchar, hchar]
    let α := GSpin.isomAut hQ φ
    constructor
    · rintro ⟨C, hC, hk⟩
      refine ⟨α.symm '' C, hC.image α.symm.continuous, fun k =>
        ⟨α g ^ k, hk k, by rw [← map_zpow, α.symm_apply_apply]⟩⟩
    · rintro ⟨C, hC, hk⟩
      refine ⟨α '' C, hC.image α.continuous, fun k =>
        ⟨g ^ k, hk k, map_zpow α g k⟩⟩
  · rw [hcMap_isomAut_of_not_isHypPlane hQ hnh]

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

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {V : Type*} [AddCommGroup V] [Module F V]

omit [PAdicField F] in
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
`φW : O(W)`, `φV : O(V)`** (in general outer when `det φW = -1` or `det φV = -1`). -/
def isomAut (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) :
    ↥d.G ≃ₜ* ↥d.G where
  toFun g := d.pair (GSpin.isomAut d.nondeg φW (d.fst g), GSpin.isomAut d.nondeg_QV φV (d.snd g))
  invFun g :=
    d.pair (GSpin.isomAut d.nondeg φW.symm (d.fst g), GSpin.isomAut d.nondeg_QV φV.symm (d.snd g))
  left_inv g := d.G_ext (GSpin.map_symm_map φW d.nondeg d.nondeg _)
    (GSpin.map_symm_map φV d.nondeg_QV d.nondeg_QV _)
  right_inv g := d.G_ext (GSpin.map_symm_map φW.symm d.nondeg d.nondeg _)
    (GSpin.map_symm_map φV.symm d.nondeg_QV d.nondeg_QV _)
  map_mul' g h := d.G_ext (by simp [fst_pair]) (by simp [snd_pair])
  continuous_toFun := d.continuous_pair.comp
    (((GSpin.isomAut d.nondeg φW).continuous.comp d.continuous_fst).prodMk
      ((GSpin.isomAut d.nondeg_QV φV).continuous.comp d.continuous_snd))
  continuous_invFun := d.continuous_pair.comp
    (((GSpin.isomAut d.nondeg φW.symm).continuous.comp d.continuous_fst).prodMk
      ((GSpin.isomAut d.nondeg_QV φV.symm).continuous.comp d.continuous_snd))

@[simp] theorem isomAut_symm (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) :
    (d.isomAut φW φV).symm = d.isomAut φW.symm φV.symm := rfl

@[simp] theorem fst_isomAut (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (g : ↥d.G) : d.fst (d.isomAut φW φV g) = GSpin.isomAut d.nondeg φW (d.fst g) :=
  d.fst_pair _

@[simp] theorem snd_isomAut (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (g : ↥d.G) : d.snd (d.isomAut φW φV g) = GSpin.isomAut d.nondeg_QV φV (d.snd g) :=
  d.snd_pair _

/-- The algebra automorphism of `d.ambient = C(W) × C(V)` extending `d.isomAut φW φV`. -/
def ambientAut (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) :
    d.ambient ≃ₐ[F] d.ambient :=
  AlgEquiv.prodCongr (CliffordAlgebra.equivOfIsometry φW) (CliffordAlgebra.equivOfIsometry φV)

theorem coe_isomAut_eq_ambientAut (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (g : ↥d.G) :
    ((d.isomAut φW φV g : d.ambientˣ) : d.ambient) =
      d.ambientAut φW φV ((g : d.ambientˣ) : d.ambient) := rfl

theorem ambientAut_mem_lie_iff (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (X : d.ambient) : d.ambientAut φW φV X ∈ d.lie ↔ X ∈ d.lie :=
  and_congr (equivOfIsometry_mem_gspin_iff φW X.1) (equivOfIsometry_mem_gspin_iff φV X.2)

/-- `d.isomAut φW φV` fixes scalar pairs pointwise. -/
theorem isomAut_scalarPair (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (c₁ c₂ : Fˣ) : d.isomAut φW φV (d.scalarPair c₁ c₂) = d.scalarPair c₁ c₂ :=
  d.G_ext (isomMulEquiv_scalarGSpin d.nondeg φW c₁) (isomMulEquiv_scalarGSpin d.nondeg_QV φV c₂)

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
    (g : ↥d.G) : d.isomAut φW φV g ∈ regularSet d.G d.lie ↔ g ∈ regularSet d.G d.lie := by
  let Ψ := d.ambientAut φW φV
  change IsRegularSS d.lie ((d.isomAut φW φV g : d.ambientˣ) : d.ambient) ↔
    IsRegularSS d.lie ((g : d.ambientˣ) : d.ambient)
  rw [coe_isomAut_eq_ambientAut]
  unfold IsRegularSS
  have hss : IsSS F (Ψ ((g : d.ambientˣ) : d.ambient)) ↔ IsSS F ((g : d.ambientˣ) : d.ambient) :=
    ⟨fun h => by simpa using isSS_algHom Ψ.symm.toAlgHom h, isSS_algHom Ψ.toAlgHom⟩
  rw [hss, isLieAbelian_iff_forall_commute, isLieAbelian_iff_forall_commute]
  refine and_congr_right fun _ => ⟨fun h X₁ h₁ X₂ h₂ => ?_, fun h X₁ h₁ X₂ h₂ => ?_⟩
  · rw [mem_lieCentralizer] at h₁ h₂
    have h₁' : Ψ X₁ ∈ lieCentralizer d.lie (Ψ ((g : d.ambientˣ) : d.ambient)) :=
      mem_lieCentralizer.2 ⟨(d.ambientAut_mem_lie_iff φW φV X₁).2 h₁.1,
        by rw [← map_mul, ← map_mul, h₁.2]⟩
    have h₂' : Ψ X₂ ∈ lieCentralizer d.lie (Ψ ((g : d.ambientˣ) : d.ambient)) :=
      mem_lieCentralizer.2 ⟨(d.ambientAut_mem_lie_iff φW φV X₂).2 h₂.1,
        by rw [← map_mul, ← map_mul, h₂.2]⟩
    have heq := h _ h₁' _ h₂'
    rw [← map_mul, ← map_mul] at heq
    exact Ψ.injective heq
  · rw [mem_lieCentralizer] at h₁ h₂
    have h₁' : Ψ.symm X₁ ∈ lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) :=
      mem_lieCentralizer.2 ⟨(d.ambientAut_mem_lie_iff φW φV _).1
        (by rw [AlgEquiv.apply_symm_apply]; exact h₁.1),
        Ψ.injective (by simp only [map_mul, AlgEquiv.apply_symm_apply]; exact h₁.2)⟩
    have h₂' : Ψ.symm X₂ ∈ lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) :=
      mem_lieCentralizer.2 ⟨(d.ambientAut_mem_lie_iff φW φV _).1
        (by rw [AlgEquiv.apply_symm_apply]; exact h₂.1),
        Ψ.injective (by simp only [map_mul, AlgEquiv.apply_symm_apply]; exact h₂.2)⟩
    have heq := congrArg Ψ (h _ h₁' _ h₂')
    simp only [map_mul, AlgEquiv.apply_symm_apply] at heq
    exact heq

/-- The restriction of `d.isomAut φW φV` to `whittU FW FV → whittU (FW.map φW) (FV.map φV)`. -/
def isomAutWhittU (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    ↥(d.whittU FW FV) ≃ₜ* ↥(d.whittU (FW.map φW) (FV.map φV)) where
  toFun u := ⟨d.isomAut φW φV u.val, (d.isomAut_mem_whittU_map_iff φW φV FW FV u.val).2 u.property⟩
  invFun u := ⟨(d.isomAut φW φV).symm u.val,
    (d.isomAut_mem_whittU_map_iff φW φV FW FV _).1 (by
      rw [ContinuousMulEquiv.apply_symm_apply]; exact u.property)⟩
  left_inv u := Subtype.ext ((d.isomAut φW φV).left_inv u.val)
  right_inv u := Subtype.ext ((d.isomAut φW φV).right_inv u.val)
  map_mul' u v := Subtype.ext (map_mul (d.isomAut φW φV) u.val v.val)
  continuous_toFun := ((d.isomAut φW φV).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((d.isomAut φW φV).symm.continuous.comp continuous_subtypeVal).subtype_mk _

end GAut

section PAdicTransport

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F)

/-- The restriction of `d.isomAut φW φV` to `centG g ≃ₜ* centG (d.isomAut φW φV g)`. -/
def centIsomAut (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) (g : ↥d.G) :
    ↥(d.centG g) ≃ₜ* ↥(d.centG (d.isomAut φW φV g)) where
  toFun c := ⟨d.isomAut φW φV c.val,
    Subgroup.mem_centralizer_singleton_iff.2
      (Commute.map (Subgroup.mem_centralizer_singleton_iff.1 c.property) (d.isomAut φW φV))⟩
  invFun c := ⟨(d.isomAut φW φV).symm c.val,
    Subgroup.mem_centralizer_singleton_iff.2 (by
      have hc := Commute.map (Subgroup.mem_centralizer_singleton_iff.1 c.property)
        (d.isomAut φW φV).symm
      rwa [(d.isomAut φW φV).symm_apply_apply] at hc)⟩
  left_inv c := Subtype.ext ((d.isomAut φW φV).left_inv c.val)
  right_inv c := Subtype.ext ((d.isomAut φW φV).right_inv c.val)
  map_mul' a b := Subtype.ext (map_mul (d.isomAut φW φV) a.val b.val)
  continuous_toFun := ((d.isomAut φW φV).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((d.isomAut φW φV).symm.continuous.comp continuous_subtypeVal).subtype_mk _

@[simp] theorem coe_centIsomAut (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (g : ↥d.G) (c : ↥(d.centG g)) :
    ((d.centIsomAut φW φV g c : ↥(d.centG (d.isomAut φW φV g))) : ↥d.G) =
      d.isomAut φW φV c.val := rfl

/-- **`d.isomAut φW φV` preserves `Measure.haar` on `G(F)`**: its square is inner conjugation
(`det_sq_eq_one_of_isOrthogonal`, `gspin_specP_surjective_SO`), which preserves Haar measure
(`isMulRightInvariant_haar_G`), so its Haar modulus is `1`. -/
theorem map_isomAut_haar (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) :
    (Measure.haar : Measure ↥d.G).map (d.isomAut φW φV) = Measure.haar := by
  have hdetW :
      LinearMap.det ((φW.trans φW).toLinearEquiv : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) = 1 := by
    have hcomp : ((φW.trans φW).toLinearEquiv : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) =
        (φW.toLinearEquiv : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) ∘ₗ
          (φW.toLinearEquiv : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) := rfl
    rw [hcomp, LinearMap.det_comp, ← pow_two]
    exact det_sq_eq_one_of_isOrthogonal d.nondeg (fun u v => bform_isometry φW.toIsometry u v)
  have hdetV : LinearMap.det ((φV.trans φV).toLinearEquiv : d.V →ₗ[F] d.V) = 1 := by
    have hcomp : ((φV.trans φV).toLinearEquiv : d.V →ₗ[F] d.V) =
        (φV.toLinearEquiv : d.V →ₗ[F] d.V) ∘ₗ (φV.toLinearEquiv : d.V →ₗ[F] d.V) := rfl
    rw [hcomp, LinearMap.det_comp, ← pow_two]
    exact det_sq_eq_one_of_isOrthogonal d.nondeg_QV (fun u v => bform_isometry φV.toIsometry u v)
  obtain ⟨hW, hhW⟩ := gspin_specP_surjective_SO d.QW d.nondeg (φW.trans φW).toLinearEquiv
    (φW.trans φW).map_app hdetW
  obtain ⟨hV, hhV⟩ := gspin_specP_surjective_SO d.QV d.nondeg_QV (φV.trans φV).toLinearEquiv
    (φV.trans φV).map_app hdetV
  let α := d.isomAut φW φV
  let h := d.pair (hW, hV)
  have hsq : α.trans α = d.conjG h := by
    refine ContinuousMulEquiv.ext fun g => d.G_ext ?_ ?_
    · simp only [ContinuousMulEquiv.trans_apply, fst_isomAut, conjG_apply, map_mul, map_inv,
        fst_pair, h, α]
      exact isomMulEquiv_comp_self_eq_conj d.nondeg φW hhW (d.fst g)
    · simp only [ContinuousMulEquiv.trans_apply, snd_isomAut, conjG_apply, map_mul, map_inv,
        snd_pair, h, α]
      exact isomMulEquiv_comp_self_eq_conj d.nondeg_QV φV hhV (d.snd g)
  have hmod_sq : mulEquivHaarChar α * mulEquivHaarChar α = 1 := by
    rw [← mulEquivHaarChar_trans, hsq]
    exact mulEquivHaarChar_eq_one_of_map_eq _ (d.map_conjG_haar h)
  have hmod : mulEquivHaarChar α = 1 := by
    apply NNReal.eq
    have hR : ((mulEquivHaarChar α : ℝ≥0) : ℝ) * ((mulEquivHaarChar α : ℝ≥0) : ℝ) = 1 := by
      exact_mod_cast hmod_sq
    have hfac : (((mulEquivHaarChar α : ℝ≥0) : ℝ) - 1) *
        (((mulEquivHaarChar α : ℝ≥0) : ℝ) + 1) = 0 := by linarith
    rcases mul_eq_zero.1 hfac with h1 | h2
    · push_cast; linarith
    · push_cast; linarith [NNReal.coe_nonneg (mulEquivHaarChar α)]
  have hsmul := mulEquivHaarChar_smul_map (Measure.haar : Measure ↥d.G) α
  rw [hmod, one_smul] at hsmul
  exact hsmul

/-- `d.isomAut φW φV` preserves `IsStronglyCuspidal` on `G(F)`. -/
theorem isStronglyCuspidal_comp_isomAut (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {f : ↥d.G → ℂ} (hf : IsStronglyCuspidal d f) :
    IsStronglyCuspidal d (f ∘ d.isomAut φW φV) := by
  intro FW FV hprop p hp
  have hprop' : d.IsProperFlagPair (FW.map φW) (FV.map φV) :=
    (d.isProperFlagPair_map_iff φW φV FW FV).2 hprop
  have hp' : d.isomAut φW φV p ∈ d.whittB (FW.map φW) (FV.map φV) :=
    (d.isomAut_mem_whittB_map_iff φW φV FW FV p).2 hp
  obtain ⟨hint', hzero'⟩ := hf (FW.map φW) (FV.map φV) hprop' _ hp'
  have : SecondCountableTopology ↥(d.whittU FW FV) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ↥(d.whittU (FW.map φW) (FV.map φV)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let e := d.isomAutWhittU φW φV FW FV
  let g' : ↥(d.whittU (FW.map φW) (FV.map φV)) → ℂ :=
    fun u' => f (d.isomAut φW φV p * u'.val)
  have hcomp : (fun u : ↥(d.whittU FW FV) => (f ∘ d.isomAut φW φV) (p * u.val)) =
      fun u => g' (e u) := by
    funext u
    simp only [g', e, Function.comp_apply, map_mul]
    rfl
  change Integrable (fun u : ↥(d.whittU FW FV) => (f ∘ d.isomAut φW φV) (p * u.val)) Measure.haar ∧
    ∫ u : ↥(d.whittU FW FV), (f ∘ d.isomAut φW φV) (p * u.val) ∂Measure.haar = 0
  rw [hcomp]
  refine ⟨(integrable_comp_cme_iff e g').2 hint', ?_⟩
  rw [integral_comp_cme e g', hzero', smul_zero]

/-- `d.isomAut φW φV` preserves `IsStronglyCuspidalInline` on `G(F)`. -/
theorem isStronglyCuspidalInline_comp_isomAut (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {f : ↥d.G → ℂ} (hf : IsStronglyCuspidalInline d f) :
    IsStronglyCuspidalInline d (f ∘ d.isomAut φW φV) := by
  intro FW FV hprop p hp
  have hprop' : d.IsProperFlagPair (FW.map φW) (FV.map φV) :=
    (d.isProperFlagPair_map_iff φW φV FW FV).2 hprop
  have hp' : d.isomAut φW φV p ∈ d.whittB (FW.map φW) (FV.map φV) :=
    (d.isomAut_mem_whittB_map_iff φW φV FW FV p).2 hp
  have : SecondCountableTopology ↥(d.whittU FW FV) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ↥(d.whittU (FW.map φW) (FV.map φV)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let e := d.isomAutWhittU φW φV FW FV
  let g' : ↥(d.whittU (FW.map φW) (FV.map φV)) → ℂ :=
    fun u' => f (d.isomAut φW φV p * u'.val)
  have hcomp : (fun u : ↥(d.whittU FW FV) => (f ∘ d.isomAut φW φV) (p * u.val)) =
      fun u => g' (e u) := by
    funext u
    simp only [g', e, Function.comp_apply, map_mul]
    rfl
  rw [hcomp, integral_comp_cme e g', hf (FW.map φW) (FV.map φV) hprop' _ hp', smul_zero]

/-- `d.isomAut φW φV` preserves `testFunctions ↥d.G`. -/
theorem comp_isomAut_mem_testFunctions (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {f : ↥d.G → ℂ} (hf : f ∈ testFunctions ↥d.G) :
    f ∘ d.isomAut φW φV ∈ testFunctions ↥d.G :=
  ⟨hf.1.comp_continuous (d.isomAut φW φV).continuous,
    hf.2.comp_homeomorph (d.isomAut φW φV).toHomeomorph⟩

/-- Off hyperbolic planes, `d.isomAut φW φV` preserves `ScuspTestFn d χ`. -/
theorem comp_isomAut_mem_scuspTestFn (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) {χ : CentralCharOn d}
    {f : ↥d.G → ℂ} (hf : f ∈ ScuspTestFn d χ) :
    f ∘ d.isomAut φW φV ∈ ScuspTestFn d χ := by
  obtain ⟨hlc, heq, ⟨C, hC, hsupp⟩, hsc⟩ := hf
  refine ⟨hlc.comp_continuous (d.isomAut φW φV).continuous, ?_, ?_,
    d.isStronglyCuspidal_comp_isomAut φW φV hsc⟩
  · intro a g
    simp only [Function.comp_apply, map_mul, d.isomAut_eq_self_of_mem_AG hW hV φW φV a.property]
    exact heq a (d.isomAut φW φV g)
  · refine ⟨(d.isomAut φW φV).symm '' C, hC.image (d.isomAut φW φV).symm.continuous, fun g hg => ?_⟩
    obtain ⟨a, ha, c, hc, hac⟩ := hsupp hg
    refine ⟨a, ha, (d.isomAut φW φV).symm c, ⟨c, hc, rfl⟩, ?_⟩
    apply (d.isomAut φW φV).injective
    rw [map_mul, d.isomAut_eq_self_of_mem_AG hW hV φW φV ha,
      ContinuousMulEquiv.apply_symm_apply]
    exact hac

/-- **Image of a flag Levi datum under `(φW, φV)`** (generalizing `FlagLeviDatum.conjV`). -/
def FlagLeviDatum.mapIsom {d : GGPData F} (L : d.FlagLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) : d.FlagLeviDatum where
  FW := L.FW.map φW
  FV := L.FV.map φV
  ιW := L.ιW
  ιV := L.ιV
  bW := L.bW.map φW.toLinearEquiv
  wtW := L.wtW
  bV := L.bV.map φV.toLinearEquiv
  wtV := L.wtV
  hsW := L.hsW.map φW
  hsV := L.hsV.map φV

theorem FlagLeviDatum.isomAut_mem_M_mapIsom_iff {d : GGPData F} (L : d.FlagLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) (g : ↥d.G) :
    d.isomAut φW φV g ∈ (L.mapIsom φW φV).M ↔ g ∈ L.M :=
  and_congr (isomMulEquiv_mem_flagLevi_map_iff d.nondeg φW L.bW L.wtW (d.fst g))
    (isomMulEquiv_mem_flagLevi_map_iff d.nondeg_QV φV L.bV L.wtV (d.snd g))

/-- **Image of a reduced Levi datum under `(φW, φV)`**. -/
def ReducedLeviDatum.mapIsom {d : GGPData F} (L : d.ReducedLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) : d.ReducedLeviDatum where
  toFlagLeviDatum := L.toFlagLeviDatum.mapIsom φW φV
  reducedW := by
    let S₀ := wtSpan L.bW L.wtW 0
    let S₁ := wtSpan (L.bW.map φW.toLinearEquiv) L.wtW 0
    have hS : S₁ = S₀.map φW.toLinearEquiv.toLinearMap := wtSpan_map L.bW L.wtW φW.toLinearEquiv 0
    let e : (d.QW.comp S₀.subtype).IsometryEquiv (d.QW.comp S₁.subtype) :=
      { toFun := fun v => ⟨φW v.val, by rw [hS]; exact Submodule.mem_map_of_mem v.property⟩
        invFun := fun v => ⟨φW.symm v.val, by
          have hv : v.val ∈ S₀.map φW.toLinearEquiv.toLinearMap := hS ▸ v.property
          obtain ⟨u, hu, heq⟩ := hv
          have : φW.symm v.val = u := by
            rw [← heq]; exact φW.symm_apply_apply u
          rwa [this]⟩
        left_inv := fun v => Subtype.ext (φW.symm_apply_apply v.val)
        right_inv := fun v => Subtype.ext (φW.apply_symm_apply v.val)
        map_add' := fun u v => Subtype.ext (map_add φW u.val v.val)
        map_smul' := fun c v => Subtype.ext (map_smul φW c v.val)
        map_app' := fun v => φW.map_app v.val }
    exact (isHypPlane_iff_of_isometryEquiv e).not.1 L.reducedW
  reducedV := by
    let S₀ := wtSpan L.bV L.wtV 0
    let S₁ := wtSpan (L.bV.map φV.toLinearEquiv) L.wtV 0
    have hS : S₁ = S₀.map φV.toLinearEquiv.toLinearMap := wtSpan_map L.bV L.wtV φV.toLinearEquiv 0
    let e : (d.QV.comp S₀.subtype).IsometryEquiv (d.QV.comp S₁.subtype) :=
      { toFun := fun v => ⟨φV v.val, by rw [hS]; exact Submodule.mem_map_of_mem v.property⟩
        invFun := fun v => ⟨φV.symm v.val, by
          have hv : v.val ∈ S₀.map φV.toLinearEquiv.toLinearMap := hS ▸ v.property
          obtain ⟨u, hu, heq⟩ := hv
          have : φV.symm v.val = u := by
            rw [← heq]; exact φV.symm_apply_apply u
          rwa [this]⟩
        left_inv := fun v => Subtype.ext (φV.symm_apply_apply v.val)
        right_inv := fun v => Subtype.ext (φV.apply_symm_apply v.val)
        map_add' := fun u v => Subtype.ext (map_add φV u.val v.val)
        map_smul' := fun c v => Subtype.ext (map_smul φV c v.val)
        map_app' := fun v => φV.map_app v.val }
    exact (isHypPlane_iff_of_isometryEquiv e).not.1 L.reducedV

namespace ReducedLeviDatum

variable {d}

/-- `d.isomAut φW φV` maps `L.AMF` onto `(L.mapIsom φW φV).AMF`. -/
theorem isomAut_mem_AMF_mapIsom_iff (L : d.ReducedLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) (g : ↥d.G) :
    d.isomAut φW φV g ∈ (L.mapIsom φW φV).AMF ↔ g ∈ L.AMF := by
  rw [(L.mapIsom φW φV).mem_AMF_iff, L.mem_AMF_iff, fst_isomAut, snd_isomAut]
  exact and_congr (isomMulEquiv_mem_wtScalar_map_iff d.nondeg φW L.bW L.wtW (d.fst g))
    (isomMulEquiv_mem_wtScalar_map_iff d.nondeg_QV φV L.bV L.wtV (d.snd g))

/-- The topological group isomorphism `L.AGx g ≃ₜ* (L.mapIsom φW φV).AGx (α g)`. -/
def AGxMapIsom (L : d.ReducedLeviDatum) (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) (g : ↥d.G) :
    ↥(L.AGx g) ≃ₜ* ↥((L.mapIsom φW φV).AGx (d.isomAut φW φV g)) where
  toFun a := ⟨d.centIsomAut φW φV g a.val,
    mem_AGx.2 ((L.isomAut_mem_AMF_mapIsom_iff φW φV a.val.val).2 (mem_AGx.1 a.property))⟩
  invFun a := ⟨(d.centIsomAut φW φV g).symm a.val, mem_AGx.2 (by
    have h := (L.isomAut_mem_AMF_mapIsom_iff φW φV
      ((d.isomAut φW φV).symm a.val.val)).1 (by
        rw [ContinuousMulEquiv.apply_symm_apply]; exact mem_AGx.1 a.property)
    exact h)⟩
  left_inv a := Subtype.ext ((d.centIsomAut φW φV g).left_inv a.val)
  right_inv a := Subtype.ext ((d.centIsomAut φW φV g).right_inv a.val)
  map_mul' a b := Subtype.ext (map_mul (d.centIsomAut φW φV g) a.val b.val)
  continuous_toFun :=
    ((d.centIsomAut φW φV g).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((d.centIsomAut φW φV g).symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- `L.mapIsom φW φV` is `M(α(g))` whenever `L` is `M(g)`. -/
theorem isMx_mapIsom {L : d.ReducedLeviDatum}
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) {g : ↥d.G} (hL : L.IsMx g) :
    (L.mapIsom φW φV).IsMx (d.isomAut φW φV g) := by
  let L' := L.mapIsom φW φV
  refine ⟨(d.isomAut_mem_regularSet_iff φW φV g).2 hL.regular,
    (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV g).2 hL.mem, ?_⟩
  let eG := d.centIsomAut φW φV g
  let eA := L.AGxMapIsom φW φV g
  have hι : ∀ a, (L'.AGx (d.isomAut φW φV g)).subtype (eA a) = eG ((L.AGx g).subtype a) :=
    fun _ => rfl
  let ē := CosetSpace.mapHomeomorph (L.AGx g).subtype (L'.AGx (d.isomAut φW φV g)).subtype
    eA.toMulEquiv eG hι
  have := hL.compact
  exact ē.compactSpace

/-- `L.HM` is invariant under `mapIsom`. -/
theorem HM_mapIsom (L : d.ReducedLeviDatum) (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) (m : ↥L.M) :
    (L.mapIsom φW φV).HM
        ⟨d.isomAut φW φV m.val,
          (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV m.val).2 m.property⟩ =
      L.HM m := by
  funext c
  rcases c with (i | ⟨⟩) | (i | ⟨⟩)
  · simp only [HM, char, MonoidHom.comp_apply]
    exact congrArg (fun u : Fˣ => Real.log ‖(u : F)‖)
      (wtDet_isomMulEquiv d.nondeg φW L.bW L.wtW ((i : ℤ) + 1) ⟨d.fst m.val, m.property.1⟩)
  · simp only [HM, char, MonoidHom.comp_apply, Subgroup.coe_subtype, fst_isomAut]
    exact congrArg (fun u : Fˣ => Real.log ‖(u : F)‖)
      (detChar_isomAut d.nondeg φW (d.fst m.val))
  · simp only [HM, char, MonoidHom.comp_apply]
    exact congrArg (fun u : Fˣ => Real.log ‖(u : F)‖)
      (wtDet_isomMulEquiv d.nondeg_QV φV L.bV L.wtV ((i : ℤ) + 1) ⟨d.snd m.val, m.property.2⟩)
  · simp only [HM, char, MonoidHom.comp_apply, Subgroup.coe_subtype, snd_isomAut]
    exact congrArg (fun u : Fˣ => Real.log ‖(u : F)‖)
      (detChar_isomAut d.nondeg_QV φV (d.snd m.val))

/-- `(L.mapIsom φW φV).aG = L.aG` as submodules of `L.aM` (since `Coord` is identical). -/
theorem aG_mapIsom (L : d.ReducedLeviDatum) (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) : ((L.mapIsom φW φV).aG : Submodule ℝ L.aM) = L.aG := by
  ext H
  have h1 : H ∈ (L.mapIsom φW φV).aG ↔
      ∀ c : L.Coord, ¬ (L.mapIsom φW φV).IsCentralCoord c → H c = 0 :=
    (L.mapIsom φW φV).mem_aG_iff
  have h2 : H ∈ L.aG ↔ ∀ c : L.Coord, ¬ L.IsCentralCoord c → H c = 0 :=
    L.mem_aG_iff
  have hc : ∀ c : L.Coord, (L.mapIsom φW φV).IsCentralCoord c ↔ L.IsCentralCoord c := by
    rintro ((i | ⟨⟩) | (i | ⟨⟩)) <;> exact Iff.rfl
  exact h1.trans ((forall_congr' fun c => imp_congr (not_congr (hc c)) Iff.rfl).trans h2.symm)

omit [PAdicField F] in
private theorem isotropicFlag_map_symm_map {V : Type*} [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (Fl : IsotropicFlag Q) (φ : Q.IsometryEquiv Q) :
    (Fl.map φ.symm).map φ = Fl := by
  cases Fl
  simp only [IsotropicFlag.map]
  congr 1
  funext i
  ext v
  simp

/-- `L.isLevi` is preserved by `d.isomAut φW φV`. -/
private theorem isLevi_mapIsom {L : d.FlagLeviDatum} (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hL : d.IsLevi FW FV L.M) :
    d.IsLevi (FW.map φW) (FV.map φV) (L.mapIsom φW φV).M where
  isClosed := (L.mapIsom φW φV).isLevi.isClosed
  le g hg := by
    let α := d.isomAut φW φV
    have hg' : α.symm g ∈ L.M :=
      (L.isomAut_mem_M_mapIsom_iff φW φV _).1 (by rw [α.apply_symm_apply]; exact hg)
    have hp := hL.le hg'
    have hmem := (d.isomAut_mem_whittB_map_iff φW φV FW FV _).2 hp
    rwa [α.apply_symm_apply] at hmem
  isComplement' := by
    let α := d.isomAut φW φV
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [Subgroup.disjoint_def]
      intro x hm hu
      have hm0 : α.symm x.val ∈ L.M :=
        (L.isomAut_mem_M_mapIsom_iff φW φV _).1 (by rw [α.apply_symm_apply]; exact hm)
      have hu0 : α.symm x.val ∈ d.whittU FW FV :=
        (d.isomAut_mem_whittU_map_iff φW φV FW FV _).1 (by rw [α.apply_symm_apply]; exact hu)
      have hp0 : α.symm x.val ∈ d.whittB FW FV := hL.le hm0
      have h1 : (⟨α.symm x.val, hp0⟩ : ↥(d.whittB FW FV)) = 1 :=
        Subgroup.disjoint_def.1 hL.isComplement'.disjoint hm0 hu0
      exact Subtype.ext (by
        have hval : α.symm x.val = 1 := congrArg Subtype.val h1
        rw [← α.apply_symm_apply x.val, hval, map_one]; rfl)
    · refine Set.eq_univ_iff_forall.2 fun p => ?_
      have hp0 : α.symm p.val ∈ d.whittB FW FV :=
        (d.isomAut_mem_whittB_map_iff φW φV FW FV _).1 (by
          rw [α.apply_symm_apply]; exact p.property)
      obtain ⟨⟨m, u⟩, hmu⟩ := hL.isComplement'.2 (⟨α.symm p.val, hp0⟩ : ↥(d.whittB FW FV))
      have hm' : α m.val.val ∈ (L.mapIsom φW φV).M :=
        (L.isomAut_mem_M_mapIsom_iff φW φV _).2 m.property
      have hu' : α u.val.val ∈ d.whittU (FW.map φW) (FV.map φV) :=
        (d.isomAut_mem_whittU_map_iff φW φV FW FV _).2 u.property
      refine Set.mem_mul.2
        ⟨⟨α m.val.val, (d.isomAut_mem_whittB_map_iff φW φV FW FV _).2 m.val.property⟩,
        hm', ⟨α u.val.val, (d.isomAut_mem_whittB_map_iff φW φV FW FV _).2 u.val.property⟩,
        hu', ?_⟩
      apply Subtype.ext
      change α m.val.val * α u.val.val = p.val
      rw [← map_mul, show m.val.val * u.val.val = α.symm p.val from congrArg Subtype.val hmu,
        α.apply_symm_apply]

/-- Pushforward of a `GoodK` along `d.isomAut φW φV`. -/
def goodKMapIsom (L : d.FlagLeviDatum) (K : d.GoodK L)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) :
    d.GoodK (L.mapIsom φW φV) where
  K := K.K.map (d.isomAut φW φV).toMulEquiv.toMonoidHom
  isCompact := by
    change IsCompact ((d.isomAut φW φV) '' (K.K : Set ↥d.G))
    exact K.isCompact.image (d.isomAut φW φV).continuous
  isOpen := by
    change IsOpen ((d.isomAut φW φV) '' (K.K : Set ↥d.G))
    exact (d.isomAut φW φV).isOpenMap _ K.isOpen
  mul_eq P' hP' g := by
    obtain ⟨FW', FV', rfl, hL'⟩ := hP'
    let α := d.isomAut φW φV
    have hL0 : d.IsLevi (FW'.map φW.symm) (FV'.map φV.symm) L.M := by
      have h := isLevi_mapIsom (L := L.mapIsom φW φV) φW.symm φV.symm hL'
      have hMeq : ((L.mapIsom φW φV).mapIsom φW.symm φV.symm).M = L.M := by
        ext x
        have h1 := (L.mapIsom φW φV).isomAut_mem_M_mapIsom_iff φW.symm φV.symm (α x)
        have h2 := L.isomAut_mem_M_mapIsom_iff φW φV x
        have hsym : d.isomAut φW.symm φV.symm (α x) = x := α.symm_apply_apply x
        rw [hsym] at h1
        exact h1.trans h2
      rwa [hMeq] at h
    obtain ⟨p, hp, k, hk, hpk⟩ :=
      K.mul_eq _ ⟨FW'.map φW.symm, FV'.map φV.symm, rfl, hL0⟩ (α.symm g)
    have hp' : α p ∈ d.whittB FW' FV' := by
      have h := (d.isomAut_mem_whittB_map_iff φW φV (FW'.map φW.symm) (FV'.map φV.symm) p).2 hp
      rwa [isotropicFlag_map_symm_map FW' φW, isotropicFlag_map_symm_map FV' φV] at h
    refine ⟨α p, hp', α k, ⟨k, hk, rfl⟩, ?_⟩
    rw [← map_mul, ← hpk, α.apply_symm_apply]
  goodPositionW := by
    obtain ⟨κ, hκ, e, he, hmap⟩ := K.goodPositionW
    refine ⟨κ, hκ, e.map φW.toLinearEquiv, fun i => ?_, fun g hg => ?_⟩
    · obtain ⟨w, hw⟩ := he i
      exact ⟨w, by
        change (e.map φW.toLinearEquiv) i ∈ wtSpan (L.bW.map φW.toLinearEquiv) L.wtW w
        rw [wtSpan_map]; exact Submodule.mem_map_of_mem hw⟩
    · rcases hg with ⟨x, ⟨k, hk, rfl⟩, rfl⟩
      change MapsLattice (e.map φW.toLinearEquiv)
        (specP d.QW (d.fst (d.isomAut φW φV k)) : (Fin d.m → F) →ₗ[F] (Fin d.m → F))
      rw [fst_isomAut]
      intro v hv i
      have hv' : ∀ j, ‖e.repr (φW.symm v) j‖ ≤ 1 := fun j => by
        simpa [Basis.map_repr] using hv j
      have hres := hmap (d.fst k) ⟨k, hk, rfl⟩ (φW.symm v) hv' i
      have heq : φW.symm (specP d.QW (GSpin.isomAut d.nondeg φW (d.fst k)) v) =
          specP d.QW (d.fst k) (φW.symm v) := by
        have h := specP_isomMulEquiv d.nondeg φW (d.fst k) (φW.symm v)
        change specP d.QW (GSpin.isomAut d.nondeg φW (d.fst k)) (φW (φW.symm v)) =
          φW (specP d.QW (d.fst k) (φW.symm v)) at h
        rw [φW.apply_symm_apply] at h
        rw [h, φW.symm_apply_apply]
      change ‖e.repr (φW.symm (specP d.QW (GSpin.isomAut d.nondeg φW (d.fst k)) v)) i‖ ≤ 1
      rw [heq]
      exact hres
  goodPositionV := by
    obtain ⟨κ, hκ, e, he, hmap⟩ := K.goodPositionV
    refine ⟨κ, hκ, e.map φV.toLinearEquiv, fun i => ?_, fun g hg => ?_⟩
    · obtain ⟨w, hw⟩ := he i
      exact ⟨w, by
        change (e.map φV.toLinearEquiv) i ∈ wtSpan (L.bV.map φV.toLinearEquiv) L.wtV w
        rw [wtSpan_map]; exact Submodule.mem_map_of_mem hw⟩
    · rcases hg with ⟨x, ⟨k, hk, rfl⟩, rfl⟩
      change MapsLattice (e.map φV.toLinearEquiv)
        (specP d.QV (d.snd (d.isomAut φW φV k)) : d.V →ₗ[F] d.V)
      rw [snd_isomAut]
      intro v hv i
      have hv' : ∀ j, ‖e.repr (φV.symm v) j‖ ≤ 1 := fun j => by
        simpa [Basis.map_repr] using hv j
      have hres := hmap (d.snd k) ⟨k, hk, rfl⟩ (φV.symm v) hv' i
      have heq : φV.symm (specP d.QV (GSpin.isomAut d.nondeg_QV φV (d.snd k)) v) =
          specP d.QV (d.snd k) (φV.symm v) := by
        have h := specP_isomMulEquiv d.nondeg_QV φV (d.snd k) (φV.symm v)
        change specP d.QV (GSpin.isomAut d.nondeg_QV φV (d.snd k)) (φV (φV.symm v)) =
          φV (specP d.QV (d.snd k) (φV.symm v)) at h
        rw [φV.apply_symm_apply] at h
        rw [h, φV.symm_apply_apply]
      change ‖e.repr (φV.symm (specP d.QV (GSpin.isomAut d.nondeg_QV φV (d.snd k)) v)) i‖ ≤ 1
      rw [heq]
      exact hres

/-- `goodKMapIsom` preserves `GoodK.IsSpecial`. -/
theorem isSpecial_goodKMapIsom {L : d.FlagLeviDatum} {K : d.GoodK L}
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) (hK : K.IsSpecial) :
    (goodKMapIsom L K φW φV).IsSpecial := by
  obtain ⟨SW, SV, hSW, hSV, hKK⟩ := hK
  refine ⟨SW.map φW, SV.map φV, hSW.map φW, hSV.map φV, ?_⟩
  ext g
  let α := d.isomAut φW φV
  change g ∈ K.K.map α.toMulEquiv.toMonoidHom ↔ g ∈ d.specialStab (SW.map φW) (SV.map φV)
  rw [Subgroup.mem_map, mem_specialStab, hcG_eq_one_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [hKK, mem_specialStab, hcG_eq_one_iff] at hk
    change (hcMap d.QW (d.fst (α k)) = 1 ∧ hcMap d.QV (d.snd (α k)) = 1) ∧
      d.fst (α k) ∈ latticeStab d.QW (SW.map φW).R ∧ d.snd (α k) ∈ latticeStab d.QV (SV.map φV).R
    rw [fst_isomAut, snd_isomAut]
    exact ⟨⟨(hcMap_isomAut_eq_one_iff d.nondeg φW _).2 hk.1.1,
        (hcMap_isomAut_eq_one_iff d.nondeg_QV φV _).2 hk.1.2⟩,
      (isomAut_mem_latticeStab_map_iff d.nondeg φW SW _).2 hk.2.1,
      (isomAut_mem_latticeStab_map_iff d.nondeg_QV φV SV _).2 hk.2.2⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨α.symm g, ?_, α.apply_symm_apply g⟩
    rw [hKK, mem_specialStab, hcG_eq_one_iff]
    have hg1 : GSpin.isomAut d.nondeg φW (d.fst (α.symm g)) = d.fst g := by
      rw [← fst_isomAut, α.apply_symm_apply]
    have hg2 : GSpin.isomAut d.nondeg_QV φV (d.snd (α.symm g)) = d.snd g := by
      rw [← snd_isomAut, α.apply_symm_apply]
    refine ⟨⟨(hcMap_isomAut_eq_one_iff d.nondeg φW _).1 (hg1.symm ▸ h1),
        (hcMap_isomAut_eq_one_iff d.nondeg_QV φV _).1 (hg2.symm ▸ h2)⟩,
      (isomAut_mem_latticeStab_map_iff d.nondeg φW SW _).1 (hg1.symm ▸ h3),
      (isomAut_mem_latticeStab_map_iff d.nondeg_QV φV SV _).1 (hg2.symm ▸ h4)⟩

/-- `vM` is preserved by `mapIsom` and `goodKMapIsom`. -/
theorem vM_mapIsom (L : d.ReducedLeviDatum) (K : d.GoodK L.toFlagLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) (h : ↥d.G) :
    (L.mapIsom φW φV).vM (goodKMapIsom L.toFlagLeviDatum K φW φV).toIwasawaK
        (d.isomAut φW φV h) = L.vM K.toIwasawaK h := by
  let L' : d.ReducedLeviDatum := L.mapIsom φW φV
  let K' : d.GoodK L'.toFlagLeviDatum := goodKMapIsom L.toFlagLeviDatum K φW φV
  let α := d.isomAut φW φV
  let G' : Submodule ℝ L.aM := L'.aG
  have haG : G' = L.aG := L.aG_mapIsom φW φV
  have : IsClosed (G' : Set L.aM) := Submodule.isClosed_of_finiteDimensional G'
  -- Step 1: match `aG` and the lattice `latticeMG` via `eQ : L.aMG ≃L L'.aMG`.
  let eQ : L.aMG ≃L[ℝ] L'.aMG :=
    (Submodule.quotEquivOfEq L.aG G' haG.symm).toContinuousLinearEquiv
  have heQ : ∀ x : L.aM, eQ (L.aG.mkQ x) = L'.aG.mkQ x := fun _ => rfl
  have hlat : L.latticeMG.map (eQ : L.aMG →+ L'.aMG) = L'.latticeMG := by
    rw [latticeMG, latticeMG, AddMonoidHom.map_closure]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨⟨m, hm⟩, rfl⟩, rfl⟩
      refine ⟨⟨⟨α m.val, (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV _).2 m.property⟩,
        (L.isomAut_mem_AMF_mapIsom_iff φW φV _).2 hm⟩, ?_⟩
      change L'.aG.mkQ (L'.HM ⟨α m.val, _⟩) = eQ (L.aG.mkQ (L.HM m))
      rw [L.HM_mapIsom φW φV m, heQ]
    · rintro ⟨⟨m', hm'⟩, rfl⟩
      let m : ↥L.M := ⟨α.symm m'.val, (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV _).1
        (by rw [α.apply_symm_apply]; exact m'.property)⟩
      have hm : m.val ∈ L.AMF := (L.isomAut_mem_AMF_mapIsom_iff φW φV _).1
        (by rw [α.apply_symm_apply]; exact hm')
      refine ⟨L.aG.mkQ (L.HM m), ⟨⟨m, hm⟩, rfl⟩, ?_⟩
      have heq := L.HM_mapIsom φW φV m
      have hm'_eq : (⟨α m.val, (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV _).2
          m.property⟩ : ↥L'.M) = m' := Subtype.ext (α.apply_symm_apply m'.val)
      rw [hm'_eq] at heq
      change eQ (L.aG.mkQ (L.HM m)) = L'.aG.mkQ (L'.HM m')
      rw [heQ, heq]
  -- Step 2: show `hPar` for `L'` ranges over the `eQ`-image of `hPar` for `L`.
  have hset : (Set.range fun P' : ↥(d.parabolics L'.M) =>
      L'.aG.mkQ (L'.hPar K'.toIwasawaK P' (α h))) =
      eQ '' (Set.range fun P : ↥(d.parabolics L.M) =>
        L.aG.mkQ (L.hPar K.toIwasawaK P h)) := by
    ext z
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨⟨P', hP'⟩, rfl⟩
      obtain ⟨FW', FV', rfl, hL'⟩ := hP'
      let FW := FW'.map φW.symm
      let FV := FV'.map φV.symm
      have hL0 : d.IsLevi FW FV L.M := by
        have hh := isLevi_mapIsom (L := L'.toFlagLeviDatum) φW.symm φV.symm hL'
        have hMeq : (L'.toFlagLeviDatum.mapIsom φW.symm φV.symm).M = L.M := by
          ext x
          have h1 := L'.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW.symm φV.symm (α x)
          have h2 := L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV x
          have hsym : d.isomAut φW.symm φV.symm (α x) = x := α.symm_apply_apply x
          rw [hsym] at h1
          exact h1.trans h2
        rwa [hMeq] at hh
      let P : ↥(d.parabolics L.M) := ⟨d.whittB FW FV, ⟨FW, FV, rfl, hL0⟩⟩
      refine ⟨L.aG.mkQ (L.hPar K.toIwasawaK P h), ⟨P, rfl⟩, ?_⟩
      rw [heQ]
      congr 1
      obtain ⟨p, hp, k, hk, hpk⟩ := K.mul_eq P.val P.property h
      obtain ⟨⟨m, u⟩, hmu⟩ := hL0.isComplement'.2 (⟨p, hp⟩ : ↥(d.whittB FW FV))
      have hmul : h = m.val.val * u.val.val * k := by
        rw [hpk]; exact congrArg (· * k) (congrArg Subtype.val hmu).symm
      have hFW' : FW.map φW = FW' := isotropicFlag_map_symm_map FW' φW
      have hFV' : FV.map φV = FV' := isotropicFlag_map_symm_map FV' φV
      have hu : u.val.val ∈ d.whittU FW FV := u.property
      have hαu : α u.val.val ∈ d.whittU FW' FV' := by
        rw [← hFW', ← hFV']; exact (d.isomAut_mem_whittU_map_iff φW φV FW FV _).2 hu
      have hαm : α m.val.val ∈ L'.M :=
        (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV _).2 m.property
      have hαk : α k ∈ K'.K := ⟨k, hk, rfl⟩
      rw [L.hPar_eq K.toIwasawaK P rfl hL0,
        L'.hPar_eq K'.toIwasawaK ⟨d.whittB FW' FV', ⟨FW', FV', rfl, hL'⟩⟩ rfl hL',
        hmul, map_mul, map_mul]
      have h1 := L.hP_mul hL0 K.isCompact (fun g => K.mul_eq _ ⟨FW, FV, rfl, hL0⟩ g)
        ⟨m.val.val, m.property⟩ hu hk
      have h2 := L'.hP_mul hL' K'.isCompact (fun g => K'.mul_eq _ ⟨FW', FV', rfl, hL'⟩ g)
        ⟨α m.val.val, hαm⟩ hαu hαk
      change L.hP hL0 K.K K.isCompact _ (m.val.val * u.val.val * k) =
        L'.hP hL' K'.K K'.isCompact _ (α m.val.val * α u.val.val * α k)
      rw [h1, h2]
      exact (L.HM_mapIsom φW φV ⟨m.val.val, m.property⟩).symm
    · rintro ⟨_, ⟨⟨P, hP⟩, rfl⟩, rfl⟩
      obtain ⟨FW, FV, rfl, hL0⟩ := hP
      have hL' : d.IsLevi (FW.map φW) (FV.map φV) L'.M := isLevi_mapIsom φW φV hL0
      let P' : ↥(d.parabolics L'.M) := ⟨d.whittB (FW.map φW) (FV.map φV), ⟨_, _, rfl, hL'⟩⟩
      refine ⟨P', ?_⟩
      rw [heQ]
      congr 1
      obtain ⟨p, hp, k, hk, hpk⟩ := K.mul_eq _ ⟨FW, FV, rfl, hL0⟩ h
      obtain ⟨⟨m, u⟩, hmu⟩ := hL0.isComplement'.2 (⟨p, hp⟩ : ↥(d.whittB FW FV))
      have hmul : h = m.val.val * u.val.val * k := by
        rw [hpk]; exact congrArg (· * k) (congrArg Subtype.val hmu).symm
      have hu : u.val.val ∈ d.whittU FW FV := u.property
      have hαu : α u.val.val ∈ d.whittU (FW.map φW) (FV.map φV) :=
        (d.isomAut_mem_whittU_map_iff φW φV FW FV _).2 hu
      have hαm : α m.val.val ∈ L'.M :=
        (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV _).2 m.property
      have hαk : α k ∈ K'.K := ⟨k, hk, rfl⟩
      rw [L.hPar_eq K.toIwasawaK ⟨d.whittB FW FV, ⟨FW, FV, rfl, hL0⟩⟩ rfl hL0,
        L'.hPar_eq K'.toIwasawaK P' rfl hL', hmul, map_mul, map_mul]
      have h1 := L.hP_mul hL0 K.isCompact (fun g => K.mul_eq _ ⟨FW, FV, rfl, hL0⟩ g)
        ⟨m.val.val, m.property⟩ hu hk
      have h2 := L'.hP_mul hL' K'.isCompact
        (fun g => K'.mul_eq _ ⟨FW.map φW, FV.map φV, rfl, hL'⟩ g)
        ⟨α m.val.val, hαm⟩ hαu hαk
      change L'.hP hL' K'.K K'.isCompact _ (α m.val.val * α u.val.val * α k) =
        L.hP hL0 K.K K.isCompact _ (m.val.val * u.val.val * k)
      rw [h1, h2]
      exact L.HM_mapIsom φW φV ⟨m.val.val, m.property⟩
  -- Step 3: apply `Measure.hullVolume_map` along `eQ`.
  change Measure.hullVolume L'.latticeMG _ = Measure.hullVolume L.latticeMG _
  obtain ⟨D', hD', -⟩ := L'.exists_isAddFundamentalDomain_latticeHaar_eq_one
  have : DiscreteTopology ↥L'.latticeMG.toIntSubmodule := L'.latticeMG_isLattice.1
  have : IsZLattice ℝ L'.latticeMG.toIntSubmodule := ⟨L'.latticeMG_isLattice.2⟩
  have hcnt : Countable ↥L'.latticeMG.toIntSubmodule := inferInstance
  have hcnt' : Countable ↥(L.latticeMG.map (eQ : L.aMG →+ L'.aMG)) := by
    rw [hlat]; exact hcnt
  have hD'' : IsAddFundamentalDomain (L.latticeMG.map (eQ : L.aMG →+ L'.aMG))
      D' Measure.addHaar := by
    rw [hlat]; exact hD'
  rw [hset, ← hlat]
  exact Measure.hullVolume_map eQ hD'' _

/-- Transport of `IsDcMeasure` along an equivalence of centralizers matching `AGx` and `AGxOne`. -/
private theorem isDcMeasure_map_of_equiv {L₁ L₂ : d.ReducedLeviDatum} {x y : ↥d.G}
    (hx : x ∈ regularSet d.G d.lie)
    (eG : ↥(d.centG x) ≃ₜ* ↥(d.centG y)) (eA : ↥(L₁.AGx x) ≃ₜ* ↥(L₂.AGx y))
    (hι : ∀ a, (L₂.AGx y).subtype (eA a) = eG ((L₁.AGx x).subtype a))
    (hpre : eA ⁻¹' (L₂.AGxOne y : Set ↥(L₂.AGx y)) = (L₁.AGxOne x : Set ↥(L₁.AGx x)))
    {μ : Measure ↥(d.centG x)} (hμ : L₁.IsDcMeasure x μ) :
    L₂.IsDcMeasure y (μ.map eG) := by
  obtain ⟨hμH, μA, mW, hA, hA1, hW, hm1⟩ := hμ
  have := isMulRightInvariant_of_le_centG hx (L₁.AGx x) μA
  let ē := CosetSpace.mapHomeomorph (L₁.AGx x).subtype (L₂.AGx y).subtype eA.toMulEquiv eG hι
  refine ⟨inferInstance, μA.map eA, mW.map ē, inferInstance, ?_, hW.map eA eG hι, ?_⟩
  · rw [show μA.map eA = μA.map eA.toHomeomorph.toMeasurableEquiv from rfl,
      MeasurableEquiv.map_apply]
    exact (congrArg μA hpre).trans hA1
  · rw [show mW.map ē = mW.map ē.toMeasurableEquiv from rfl, MeasurableEquiv.map_apply,
      Set.preimage_univ, hm1]

/-- `IsDcMeasure` is transported along `d.isomAut φW φV`. -/
theorem IsDcMeasure.mapIsom {L : d.ReducedLeviDatum} (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {g : ↥d.G} (hg : g ∈ regularSet d.G d.lie)
    {μ : Measure ↥(d.centG g)} (hμ : L.IsDcMeasure g μ) :
    (L.mapIsom φW φV).IsDcMeasure (d.isomAut φW φV g) (μ.map (d.centIsomAut φW φV g)) := by
  refine isDcMeasure_map_of_equiv hg (d.centIsomAut φW φV g) (L.AGxMapIsom φW φV g)
    (fun _ => rfl) ?_ hμ
  ext a
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_AGxOne]
  have h := L.HM_mapIsom φW φV (L.AGxToM g a)
  rw [show (L.mapIsom φW φV).HM ((L.mapIsom φW φV).AGxToM (d.isomAut φW φV g)
    (L.AGxMapIsom φW φV g a)) = L.HM (L.AGxToM g a) from h]
  rfl

/-- `d_c t` is transported along `d.isomAut φW φV`. -/
theorem dcMeasure_mapIsom (L : d.ReducedLeviDatum) (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {g : ↥d.G} (hg : g ∈ regularSet d.G d.lie) :
    (L.mapIsom φW φV).dcMeasure (d.isomAut φW φV g) =
      (L.dcMeasure g).map (d.centIsomAut φW φV g) := by
  let L' := L.mapIsom φW φV
  let α := d.isomAut φW φV
  have hg' : α g ∈ regularSet d.G d.lie := (d.isomAut_mem_regularSet_iff φW φV g).2 hg
  by_cases h : ∃ μ, L.IsDcMeasure g μ
  · exact dcMeasure_eq hg' ((isDcMeasure_dcMeasure h).mapIsom φW φV hg)
  · have h' : ¬ ∃ μ, L'.IsDcMeasure (α g) μ := by
      rintro ⟨μ, hμ⟩
      have hback : L.IsDcMeasure g (μ.map (d.centIsomAut φW φV g).symm) := by
        refine isDcMeasure_map_of_equiv hg' (d.centIsomAut φW φV g).symm
          (L.AGxMapIsom φW φV g).symm (fun _ => rfl) ?_ hμ
        ext a
        simp only [Set.mem_preimage, SetLike.mem_coe, mem_AGxOne]
        let m₀ : ↥L.M := L.AGxToM g ((L.AGxMapIsom φW φV g).symm a)
        have h1 := L.HM_mapIsom φW φV m₀
        have h2 : L'.AGxToM (α g) a =
            ⟨α m₀.val, (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV m₀.val).2 m₀.property⟩ :=
          Subtype.ext (α.apply_symm_apply a.val.val).symm
        rw [h2, h1]
        rfl
      exact h ⟨_, hback⟩
    rw [dcMeasure_of_not_exists h, dcMeasure_of_not_exists h', Measure.map_zero]

/-- Abstract integral transport for `weightedIntegrand` along an automorphism `α : G ≃ₜ* G`
preserving `Measure.haar`, `v_M`, and `d_c t`. -/
private theorem integral_weightedIntegrand_of_equiv
    {L L' : d.ReducedLeviDatum} (K : d.IwasawaK L.toFlagLeviDatum)
    (K' : d.IwasawaK L'.toFlagLeviDatum) (α : ↥d.G ≃ₜ* ↥d.G)
    (hhaar : (Measure.haar : Measure ↥d.G).map α = Measure.haar)
    {g : ↥d.G} (eG : ↥(d.centG g) ≃ₜ* ↥(d.centG (α g)))
    (hι : ∀ c, (d.centG (α g)).subtype (eG c) = α ((d.centG g).subtype c))
    (hM' : d.centG (α g) ≤ L'.M)
    {μ : Measure ↥(d.centG g)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {μ' : Measure ↥(d.centG (α g))} [μ'.IsHaarMeasure] [μ'.IsMulRightInvariant]
    (hμ : μ.map eG = μ') (hv : ∀ x, L'.vM K' (α x) = L.vM K x) (f : ↥d.G → ℂ) :
    ∫ q, d.weightedIntegrand L' K' (α g) f (CosetSpace.out _ q)
        ∂d.orbQuotMeasure (α g) μ' =
      ∫ q, d.weightedIntegrand L K g (f ∘ α) (CosetSpace.out _ q)
        ∂d.orbQuotMeasure g μ := by
  let ι := (d.centG g).subtype
  let ι' := (d.centG (α g)).subtype
  let ē := CosetSpace.mapHomeomorph ι ι' eG.toMulEquiv α hι
  have hW := (d.orbQuotMeasure_spec μ).map eG α hι
  rw [hhaar, hμ] at hW
  have hq : d.orbQuotMeasure (α g) μ' = (d.orbQuotMeasure g μ).map ē :=
    d.orbQuotMeasure_eq μ' hW
  rw [hq, ē.measurableEmbedding.integral_map]
  congr 1
  funext q
  have hē : ē q = CosetSpace.mk ι' (α (CosetSpace.out ι q)) := by
    conv_lhs => rw [← CosetSpace.mk_out ι q]
    rfl
  rw [hē, d.weightedIntegrand_out_mk hM' f (α (CosetSpace.out ι q))]
  unfold weightedIntegrand
  rw [← map_inv α, ← map_mul α, ← map_mul α, hv]
  rfl

/-- **Transport of `thetaFBP` along `d.isomAut φW φV`**: for any reduced Levi datum `L`,
special good compact subgroup `K`, and regular `g ∈ L.M`, `thetaFBP` for the transported
presentation at `α(g)` equals `thetaFBP` of `f ∘ α` at `g`. -/
theorem thetaFBP_mapIsom (L : d.ReducedLeviDatum)
    (K : d.GoodK L.toFlagLeviDatum) (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) (hK : K.IsSpecial) :
    ∃ K' : d.GoodK (L.mapIsom φW φV).toFlagLeviDatum, K'.IsSpecial ∧
      ∀ (f : ↥d.G → ℂ) {g : ↥d.G}, g ∈ regularSet d.G d.lie → g ∈ L.M →
        (L.mapIsom φW φV).thetaFBP K' f (d.isomAut φW φV g) =
          L.thetaFBP K (f ∘ d.isomAut φW φV) g := by
  let L' : d.ReducedLeviDatum := L.mapIsom φW φV
  let K' : d.GoodK L'.toFlagLeviDatum := goodKMapIsom L.toFlagLeviDatum K φW φV
  let α := d.isomAut φW φV
  refine ⟨K', isSpecial_goodKMapIsom φW φV hK, fun f {g} hg hgM => ?_⟩
  have hg' : α g ∈ regularSet d.G d.lie := (d.isomAut_mem_regularSet_iff φW φV g).2 hg
  have hgM' : α g ∈ L'.M := (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV g).2 hgM
  have hdim : finrank ℝ L'.aMG = finrank ℝ L.aMG := by
    let G' : Submodule ℝ L.aM := L'.aG
    have haG : G' = L.aG := L.aG_mapIsom φW φV
    exact (Submodule.quotEquivOfEq G' L.aG haG).finrank_eq
  rw [L'.thetaFBP_eq_integral K'.toIwasawaK f (α g),
    L.thetaFBP_eq_integral K.toIwasawaK (f ∘ α) g, hdim]
  congr 1
  by_cases h : ∃ μ, L.IsDcMeasure g μ
  · have hdc := isDcMeasure_dcMeasure h
    have := hdc.1
    have := isMulRightInvariant_of_mem_regularSet hg (L.dcMeasure g)
    have hμeq : L'.dcMeasure (α g) = (L.dcMeasure g).map (d.centIsomAut φW φV g) :=
      L.dcMeasure_mapIsom φW φV hg
    have hdc' : L'.IsDcMeasure (α g) (L'.dcMeasure (α g)) :=
      hμeq ▸ hdc.mapIsom φW φV hg
    have := hdc'.1
    have := isMulRightInvariant_of_mem_regularSet hg' (L'.dcMeasure (α g))
    exact integral_weightedIntegrand_of_equiv (L := L) (L' := L') K.toIwasawaK K'.toIwasawaK α
      (d.map_isomAut_haar φW φV) (d.centIsomAut φW φV g) (fun _ => rfl)
      (centG_le_M L'.toFlagLeviDatum hg' hgM') hμeq.symm (L.vM_mapIsom K φW φV) f
  · rw [L.dcMeasure_mapIsom φW φV hg, dcMeasure_of_not_exists h, Measure.map_zero,
      d.orbQuotMeasure_zero, d.orbQuotMeasure_zero, integral_zero_measure, integral_zero_measure]

end ReducedLeviDatum

/-- **Transport of `thetaF` along `d.isomAut φW φV`** for strongly cuspidal `f ∈ C_c^∞(G(F))`
(via `thetaF_eq_thetaFBP` and `waldspurger2010_lemme_5_3`):
`thetaF d (f ∘ d.isomAut φW φV) g = thetaF d f (d.isomAut φW φV g)`. -/
theorem thetaF_comp_isomAut_of_cusp (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {f : ↥d.G → ℂ} (hf : f ∈ testFunctions ↥d.G)
    (hcusp : IsStronglyCuspidalInline d f) (g : ↥d.G) :
    thetaF d (f ∘ d.isomAut φW φV) g = thetaF d f (d.isomAut φW φV g) := by
  by_cases hg : g ∈ regularSet d.G d.lie
  · have hg' : d.isomAut φW φV g ∈ regularSet d.G d.lie :=
      (d.isomAut_mem_regularSet_iff φW φV g).2 hg
    obtain ⟨L, hL⟩ := ReducedLeviDatum.exists_isMx hg
    obtain ⟨K, hK⟩ := d.exists_specialK L
    obtain ⟨K', hK', hbp⟩ := L.thetaFBP_mapIsom K φW φV hK
    have hf' := d.comp_isomAut_mem_testFunctions φW φV hf
    have hcusp' := d.isStronglyCuspidalInline_comp_isomAut φW φV hcusp
    rw [thetaF_eq_thetaFBP hf' hcusp' hg hL hK,
      thetaF_eq_thetaFBP hf hcusp hg' (ReducedLeviDatum.isMx_mapIsom φW φV hL) hK',
      hbp f hg hL.mem]
  · have hg' : d.isomAut φW φV g ∉ regularSet d.G d.lie :=
      mt (d.isomAut_mem_regularSet_iff φW φV g).1 hg
    rw [thetaF_of_not_mem hg, thetaF_of_not_mem hg']

/-- **Transport of `thetaF` along `d.isomAut φW φV`** for `f ∈ ScuspTestFn d χ` (off hyperbolic
planes): `thetaF d (f ∘ d.isomAut φW φV) g = thetaF d f (d.isomAut φW φV g)`. -/
theorem thetaF_comp_isomAut (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) {χ : CentralCharOn d}
    {f : ↥d.G → ℂ} (hf : f ∈ ScuspTestFn d χ) (g : ↥d.G) :
    thetaF d (f ∘ d.isomAut φW φV) g = thetaF d f (d.isomAut φW φV g) := by
  let α := d.isomAut φW φV
  have hhcG : ∀ x : ↥d.G, d.hcG (α x) = d.hcG x := fun x => by
    change (hcMap d.QW (d.fst (α x)), hcMap d.QV (d.snd (α x))) =
      (hcMap d.QW (d.fst x), hcMap d.QV (d.snd x))
    rw [fst_isomAut, snd_isomAut, hcMap_isomAut_of_not_isHypPlane d.nondeg hW,
      hcMap_isomAut_of_not_isHypPlane d.nondeg_QV hV]
  have hcut : ∀ x : ↥d.G, d.agCutoff (α x) = d.agCutoff x := fun x => by
    unfold agCutoff; rw [hhcG x]
  have hmul : d.agCutoff * (f ∘ α) = (d.agCutoff * f) ∘ α := by
    funext x; simp [Pi.mul_apply, hcut x]
  obtain ⟨hcf_tf, hcf_sc, -⟩ := cutoff_mul_spec d χ (isAGCutoff_agCutoff d) hf
  obtain ⟨b, hb⟩ := d.exists_hcDomain (d.hcG g)
  have hmem : d.hcG ((b : ↥d.G) * g) ∈ d.hcDomain := by
    rw [map_mul]; exact (hb b).2 rfl
  have hcut_bg : d.agCutoff ((b : ↥d.G) * g) = ((d.hcVol : ℂ))⁻¹ := by
    unfold agCutoff; rw [ite_eq_left hmem]
  have hcut_inv : ∀ h y : ↥d.G, d.agCutoff (h⁻¹ * y * h) = d.agCutoff y := fun h y => by
    unfold agCutoff
    rw [show h⁻¹ * y * h = h⁻¹ * y * (h⁻¹)⁻¹ by simp, d.hcG_conj]
  have hstep := d.thetaF_comp_isomAut_of_cusp φW φV hcf_tf hcf_sc ((b : ↥d.G) * g)
  rw [← hmul, map_mul, d.isomAut_eq_self_of_mem_AG hW hV φW φV b.property,
    thetaF_mul_invariant hcut_inv (f ∘ α) ((b : ↥d.G) * g),
    thetaF_mul_invariant hcut_inv f ((b : ↥d.G) * α g),
    hcut_bg, show d.agCutoff ((b : ↥d.G) * α g) = ((d.hcVol : ℂ))⁻¹ by
      have := hcut ((b : ↥d.G) * g)
      rw [map_mul, d.isomAut_eq_self_of_mem_AG hW hV φW φV b.property] at this
      exact this.trans hcut_bg,
    thetaF_mul_AG_of_isChiEquivariant χ (d.comp_isomAut_mem_scuspTestFn hW hV φW φV hf).2.1 b g,
    thetaF_mul_AG_of_isChiEquivariant χ hf.2.1 b (α g)] at hstep
  have hvol0 : ((d.hcVol : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 d.hcVol_pos.ne')
  have hχ0 : (((χ.toHom b)⁻¹ : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  exact mul_left_cancel₀ hχ0 (mul_left_cancel₀ hvol0 hstep)

end PAdicTransport

end GGPData

end GSpinGGP
