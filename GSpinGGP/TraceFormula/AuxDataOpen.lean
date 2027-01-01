/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GGPIsoOfIsometry
import GSpinGGP.GGP.MirabolicTripleExists
import GSpinGGP.TraceFormula.GoodParabolicOpen
import TauCeti.LinearAlgebra.Charpoly.Nilpotent

/-!
# `H Q̄` is open for the mirabolic triple

For the codimension one datum `d.auxData = (Ṽ, V₁)` and the stabilizer `Q̄` of the totally isotropic
space `Z'` spanned by the frame `d.auxE`, the product `H(F) Q̄(F)` is open in `G(F)`
(Thesis, proof of Prop. 9.3.7).  If `y ∈ GSpin(V₁)` and `y Z' ⊄ Ṽ`, then `y Z' = x Z'` for some
`x ∈ GSpin(Ṽ)`: Witt's theorem gives an isometry of `Ṽ`; its determinant can be corrected when
`W̃ ≠ 0`, and is `1` when `W̃ = 0`, since then `Z'` is a maximal isotropic subspace.

The algebra is over any field with `2` invertible.  The openness statement is for `F` `p`-adic,
like the description of `H Q̄` by `nPart` which it uses; the statement and the proof are the same
over `ℝ` and `ℂ`.
-/

noncomputable section

open Module QuadraticMap MeasureTheory
open scoped Pointwise Topology

namespace GSpinGGP

section Algebra

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- **An isometry preserving a maximal isotropic subspace of a hyperbolic space has determinant
`1`.** -/
theorem IsHypFrame.det_eq_one_of_map_mem_span {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} {n : ℕ} {e f : Fin n → V} (hQ : IsNondeg Q)
    (hF : IsHypFrame Q ⊥ e f) (g : Q.IsometryEquiv Q)
    (hg : ∀ i, g (e i) ∈ Submodule.span K (Set.range e)) :
    LinearMap.det g.toLinearEquiv.toLinearMap = 1 := by
  obtain ⟨A, hA⟩ := exists_gl_of_map_mem_span hF g.toLinearEquiv hg
  set L := specP Q (glLift hQ hF A)
  let N : V →ₗ[K] V := (g.symm.toLinearEquiv : V →ₗ[K] V) ∘ₗ (L : V →ₗ[K] V)
  have hgN : (g.toLinearEquiv : V →ₗ[K] V) ∘ₗ N = L :=
    LinearMap.ext fun v => g.toLinearEquiv.apply_symm_apply _
  have hNe : ∀ i, N (e i) = e i := fun i => by
    change g.symm (L (e i)) = _
    rw [show L (e i) = g (e i) from (specP_glLift_e hQ hF A i).trans (hA i).symm]
    exact g.toLinearEquiv.symm_apply_apply _
  have hNp : ∀ u v, polar Q (N u) (N v) = polar Q u v := fun u v =>
    (polar_isometry g.symm.toIsometry _ _).trans (polar_isometry (specPIso _).toIsometry u v)
  -- `N - 1` maps `V` to the span of the `e i`, where it vanishes
  have h1 : ∀ v, (N - 1) v ∈ Submodule.span K (Set.range e) := fun v => by
    have h0 : ∀ i, polar Q (N v - v) (e i) = 0 := fun i => by
      rw [polar_sub_left]
      nth_rw 1 [← hNe i]
      rw [hNp, sub_self]
    have h2 := sub_eq_zero.1 ((Submodule.mem_bot K).1 (hF.proj_mem (N v - v)))
    change N v - v ∈ _
    rw [h2, IsHypFrame.frameSum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [h0, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h2 : Submodule.span K (Set.range e) ≤ LinearMap.ker (N - 1) :=
    Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact sub_eq_zero.2 (hNe i))
  have hN : LinearMap.det N = 1 := LinearMap.det_eq_one_of_isNilpotent_sub_one
    ⟨2, by rw [pow_two]; exact LinearMap.ext fun v => h2 (h1 v)⟩
  have h3 := congrArg LinearMap.det hgN
  rw [LinearMap.det_comp, hN, mul_one] at h3
  exact h3.trans (det_specP _)

namespace GGPData

variable {d : GGPData K}

section Key

variable {m₂ : ℕ} {q₂ : QuadraticForm K (Fin m₂ → K)} {hq₂ : IsNondeg q₂}

/-- The isometry of `Ṽ` given by `α : W̃ ≅ W̃₂` and `φ : Ṽ₂ ≅ Ṽ`. -/
private def auxIsom (φ : (GGPData.QV ⟨m₂, q₂, hq₂, d.r, d.ν⟩).IsometryEquiv d.auxData.QW)
    (α : d.QW.IsometryEquiv q₂) : d.auxData.QW.IsometryEquiv d.auxData.QW :=
  d.auxIso.symm.trans
    ((α.prod (QuadraticMap.IsometryEquiv.refl (splitOddForm d.r (d.ν : K)))).trans φ)

/-- Its extension to `V₁`, trivial on `z₀'`. -/
private def auxIsomV (φ : (GGPData.QV ⟨m₂, q₂, hq₂, d.r, d.ν⟩).IsometryEquiv d.auxData.QW)
    (α : d.QW.IsometryEquiv q₂) : d.auxData.QV.IsometryEquiv d.auxData.QV :=
  (auxIsom φ α).prod (QuadraticMap.IsometryEquiv.refl d.auxData.QZ)

private theorem auxIsomV_auxE
    {φ : (GGPData.QV ⟨m₂, q₂, hq₂, d.r, d.ν⟩).IsometryEquiv d.auxData.QW}
    {Φ : (GGPData.QV (GGPData.auxData ⟨m₂, q₂, hq₂, d.r, d.ν⟩)).IsometryEquiv d.auxData.QV}
    (hφ : ∀ v, Φ (GGPData.auxEmb ⟨m₂, q₂, hq₂, d.r, d.ν⟩ v) = (φ v, 0))
    (hΦ : Φ (GGPData.auxVec ⟨m₂, q₂, hq₂, d.r, d.ν⟩) = d.auxData.zV 0)
    (α : d.QW.IsometryEquiv q₂) (k : Fin (d.r + 1)) :
    auxIsomV φ α (d.auxE k) = Φ (GGPData.auxE ⟨m₂, q₂, hq₂, d.r, d.ν⟩ k) := by
  have h1 : ∀ i : ℤ, auxIsomV φ α (d.auxEmb (d.zV i)) =
      Φ (GGPData.auxEmb ⟨m₂, q₂, hq₂, d.r, d.ν⟩ (GGPData.zV ⟨m₂, q₂, hq₂, d.r, d.ν⟩ i)) :=
    fun i => by
      rw [hφ]
      refine Prod.ext ?_ rfl
      change φ (α.prod (QuadraticMap.IsometryEquiv.refl (splitOddForm d.r (d.ν : K)))
        (d.auxIso.symm (d.auxIso (d.zV i)))) = φ _
      rw [QuadraticMap.IsometryEquiv.symm_apply_apply]
      exact congrArg φ (Prod.ext (map_zero α.toLinearEquiv) rfl)
  have h2 : auxIsomV φ α d.auxVec = Φ (GGPData.auxVec ⟨m₂, q₂, hq₂, d.r, d.ν⟩) := by
    rw [hΦ]
    exact Prod.ext (map_zero (auxIsom φ α).toLinearEquiv) rfl
  rw [auxE, auxE]
  refine (map_add (auxIsomV φ α).toLinearEquiv _ _).trans
    (Eq.trans ?_ (map_add Φ.toLinearEquiv _ _).symm)
  refine congrArg₂ (· + ·) (h1 _) ?_
  split_ifs
  · exact h2
  · exact (map_zero (auxIsomV φ α).toLinearEquiv).trans (map_zero Φ.toLinearEquiv).symm

private theorem det_auxIsomV
    (φ : (GGPData.QV ⟨m₂, q₂, hq₂, d.r, d.ν⟩).IsometryEquiv d.auxData.QW)
    (α : d.QW.IsometryEquiv q₂) :
    LinearMap.det (auxIsomV φ α).toLinearEquiv.toLinearMap =
      LinearMap.det (auxIsom φ α).toLinearEquiv.toLinearMap := by
  refine (LinearMap.det_prodMap (auxIsom φ α).toLinearEquiv.toLinearMap
    (LinearMap.id : d.auxData.Z →ₗ[K] d.auxData.Z)).trans ?_
  rw [LinearMap.det_id, mul_one]

/-- The determinant of the isometry of `Ṽ` can be corrected by a reflection of `W̃`, if `W̃ ≠ 0`. -/
private theorem exists_det_auxIsom_eq_one
    (φ : (GGPData.QV ⟨m₂, q₂, hq₂, d.r, d.ν⟩).IsometryEquiv d.auxData.QW)
    (α : d.QW.IsometryEquiv q₂)
    (hα : d.m = 0 → LinearMap.det (auxIsom φ α).toLinearEquiv.toLinearMap = 1) :
    ∃ α' : d.QW.IsometryEquiv q₂, LinearMap.det (auxIsom φ α').toLinearEquiv.toLinearMap = 1 := by
  rcases det_isometryEquiv_eq_one_or d.auxData.nondeg (auxIsom φ α) with h1 | h1
  · exact ⟨α, h1⟩
  by_cases hm : d.m = 0
  · exact ⟨α, hα hm⟩
  -- an anisotropic vector of `W̃`
  have hv : ∃ v, d.QW v ≠ 0 := by
    by_contra! h0
    have h2 : d.QW = 0 := QuadraticMap.ext h0
    have h3 := d.nondeg.1 (Pi.single ⟨0, Nat.pos_of_ne_zero hm⟩ 1) fun y => by
      rw [h2, bform]; simp
    exact one_ne_zero ((Pi.single_eq_same _ _).symm.trans (congrFun h3 _))
  obtain ⟨v, hv⟩ := hv
  have := invertibleOfNonzero hv
  let s : d.QW.IsometryEquiv d.QW :=
    ⟨TauCeti.QuadraticMap.reflection d.QW v,
      TauCeti.QuadraticMap.reflection_mem_orthogonalGroup (Q := d.QW) (v := v)⟩
  refine ⟨s.trans α, ?_⟩
  let S : d.V →ₗ[K] d.V := LinearMap.prodMap s.toLinearEquiv.toLinearMap LinearMap.id
  have hS : LinearMap.det S = -1 := by
    refine (LinearMap.det_prodMap _ _).trans ?_
    rw [LinearMap.det_id, mul_one]
    exact (LinearEquiv.coe_det _).symm.trans
      (congrArg Units.val (TauCeti.QuadraticMap.det_reflection _ _))
  have h2 : (auxIsom φ (s.trans α)).toLinearEquiv.toLinearMap =
      (auxIsom φ α).toLinearEquiv.toLinearMap ∘ₗ
        (d.auxIso.toLinearEquiv.toLinearMap ∘ₗ S ∘ₗ d.auxIso.toLinearEquiv.symm.toLinearMap) := by
    refine LinearMap.ext fun x => ?_
    change φ (α.prod (QuadraticMap.IsometryEquiv.refl _) (S (d.auxIso.symm x))) =
      φ (α.prod (QuadraticMap.IsometryEquiv.refl _)
        (d.auxIso.symm (d.auxIso (S (d.auxIso.symm x)))))
    rw [QuadraticMap.IsometryEquiv.symm_apply_apply]
  rw [h2, LinearMap.det_comp, LinearMap.det_conj, h1, hS, neg_one_mul, neg_neg]

end Key

/-- **If `y Z' ⊄ Ṽ`, then `y Z' = x Z'` for some `x ∈ GSpin(Ṽ)`.** -/
theorem exists_specP_incl_auxE_mem (y : GSpin d.auxData.QV)
    (hy : (specP d.auxData.QV y (d.auxE (Fin.last d.r))).2 ≠ 0) :
    ∃ x : GSpin d.auxData.QW, ∀ k, specP d.auxData.QV (d.auxData.incl x) (d.auxE k) ∈
      (Submodule.span K (Set.range d.auxE)).map (specP d.auxData.QV y).toLinearMap := by
  have hF := d.isHypFrame_aux
  have hZ : IsTotallyIsotropic d.auxData.QV
      ((Submodule.span K (Set.range d.auxE)).map (specP d.auxData.QV y).toLinearMap) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (specP_isometry y z).trans (hF.isTotallyIsotropic_span_e z hz)
  obtain ⟨⟨m₂, q₂, hq₂, r₂, ν₂⟩, φ, Φ, hν, hr, hφ, hΦ, hspan⟩ := exists_auxData d.auxData rfl hZ
    (Submodule.mem_map_of_mem (Submodule.subset_span ⟨Fin.last d.r, rfl⟩)) hy
  obtain rfl : r₂ = d.r := by
    rw [LinearEquiv.finrank_map_eq, finrank_span_eq_card hF.linearIndependent_e,
      Fintype.card_fin] at hr
    exact Nat.succ_injective hr
  obtain rfl : ν₂ = d.ν := hν.trans (neg_neg _)
  obtain ⟨α⟩ := witt_cancellation (splitOddForm d.r (d.ν : K)) d.QW q₂
    ⟨(QuadraticMap.IsometryEquiv.prodComm _ _).trans ((d.auxIso.trans φ.symm).trans
      (QuadraticMap.IsometryEquiv.prodComm _ _))⟩
  have hmem : ∀ (α : d.QW.IsometryEquiv q₂) k, auxIsomV φ α (d.auxE k) ∈
      (Submodule.span K (Set.range d.auxE)).map (specP d.auxData.QV y).toLinearMap := fun α k => by
    rw [auxIsomV_auxE hφ hΦ, ← hspan]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨α', hα'⟩ := exists_det_auxIsom_eq_one φ α fun hm => by
    have hbot : LinearMap.range d.auxEmbW.toLinearMap = ⊥ := by
      rw [LinearMap.range_eq_bot]
      refine LinearMap.ext fun x => ?_
      have hx : x = 0 := funext fun i => absurd i.2 (by omega)
      rw [hx, map_zero, map_zero]
    rw [hbot] at hF
    have h := IsHypFrame.det_eq_one_of_map_mem_span d.auxData.nondeg_QV hF
      ((auxIsomV φ α).trans (specPIso y).symm) fun k => by
        obtain ⟨z, hz, h⟩ := hmem α k
        change (specP d.auxData.QV y).symm (auxIsomV φ α (d.auxE k)) ∈ _
        rw [← h]
        exact ((specP d.auxData.QV y).symm_apply_apply z).symm ▸ hz
    have h2 : ((auxIsomV φ α).trans (specPIso y).symm).toLinearEquiv.toLinearMap =
        (specP d.auxData.QV y⁻¹).toLinearMap ∘ₗ (auxIsomV φ α).toLinearEquiv.toLinearMap := by
      rw [map_inv]; rfl
    rw [h2, LinearMap.det_comp, det_auxIsomV] at h
    exact (one_mul _).symm.trans ((congrArg (· * _) (det_specP y⁻¹)).symm.trans h)
  obtain ⟨x, hx⟩ := gspin_specP_surjective_SO d.auxData.QW d.auxData.nondeg
    (auxIsom φ α').toLinearEquiv (auxIsom φ α').map_app hα'
  refine ⟨x, fun k => ?_⟩
  have h3 : ∀ v, specP d.auxData.QV (d.auxData.incl x) v = auxIsomV φ α' v := fun v => by
    rw [specP_incl_apply, hx]
    rfl
  rw [h3]
  exact hmem α' k

end GGPData

end Algebra

section Open

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **`H(F) Q̄(F)` is open in `G(F)`** for the codimension one datum `(Ṽ, V₁)` and the stabilizer
`Q̄` of `Z'` (Thesis, proof of Prop. 9.3.7). -/
theorem GGPData.isOpen_auxData_H_mul_whittB (d : GGPData F) {FW : IsotropicFlag d.auxData.QW}
    {FV : IsotropicFlag d.auxData.QV} (hW : FW.top = ⊥) (hlen : FV.len ≤ 1)
    (hV : FV.top = Submodule.span F (Set.range d.auxE)) :
    IsOpen ((d.auxData.H : Set ↥d.auxData.G) * (d.auxData.whittB FW FV : Set ↥d.auxData.G)) := by
  refine isOpen_subgroup_mul_of_mem_nhds_one _ _ ?_
  have hc : Continuous fun g : ↥d.auxData.G =>
      (specP d.auxData.QV (d.auxData.nPart g) (d.auxE (Fin.last d.r))).2 :=
    Continuous.snd (d.auxData.continuous_specP_nPart _)
  have h1 : (specP d.auxData.QV (d.auxData.nPart 1) (d.auxE (Fin.last d.r))).2 ≠ 0 := by
    have h2 : d.auxData.nPart 1 = 1 := by simp [nPart]
    rw [h2, map_one]
    change (d.auxE (Fin.last d.r)).2 ≠ 0
    rw [auxE_last]
    intro h
    have h3 := congrFun h 0
    change (0 : F) + d.auxVec.2 0 = 0 at h3
    simp [auxVec, zV, zvec, auxData] at h3
  refine Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds h1))
    fun g hg => d.auxData.mem_H_mul_whittB_of_nPart ?_
  obtain ⟨x, hx⟩ := exists_specP_incl_auxE_mem _ hg
  set y := d.auxData.nPart g
  refine ⟨d.auxData.incl x, ⟨d.auxData.incl x, ⟨x, ?_, rfl⟩, 1, one_mem _, mul_one _⟩,
    (d.auxData.incl x)⁻¹ * y, ?_, mul_inv_cancel_left _ _⟩
  · refine mem_flagStab_iff.2 fun i z hz => ?_
    have hz0 : z = 0 := (Submodule.mem_bot F).1 (hW ▸ FW.strictMono.monotone (Fin.le_last i) hz)
    rw [hz0, map_zero]
    exact zero_mem _
  · have h3 : y⁻¹ * d.auxData.incl x ∈ flagStab FV :=
      (mem_flagStab_iff_of_len_le_one hlen hV).2 fun k => by
        obtain ⟨z, hz, h⟩ := hx k
        rw [specP_mul_apply, ← h, map_inv]
        exact ((specP d.auxData.QV y).symm_apply_apply z).symm ▸ hz
    have h4 := inv_mem h3
    rwa [mul_inv_rev, inv_inv] at h4

end Open

end GSpinGGP
