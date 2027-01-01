/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CompactExhaustion
import GSpinGGP.Foundations.GLIwasawa
import GSpinGGP.Foundations.RegularQuotient
import GSpinGGP.HarmonicAnalysis.HarishChandraXi
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The standard parabolic subgroups of `GL_k(F)` as topological groups

A monotone map `b : Fin k → Fin s` ranks the indices, and `blockTriangularGroup F b` is the standard
parabolic subgroup whose blocks are the fibres of `b`, with Levi subgroup `leviSubgroup b F` and
unipotent radical `unitriangularSubgroup b F`.

* `isClosed_blockTriangularGroup`, `isClosed_leviSubgroup`, `isClosed_unitriangularSubgroup`, and
  local compactness of the Levi subgroup, for every local field;
* `glIwasawaDecomp`: the Iwasawa decomposition `GL_k(F) = P GL_k(𝒪)`, for `F` non-archimedean;
* `isCoeffLimit_one_unitriangularSubgroup`: `1 ≺ λ_U` for the unipotent radical `U`, for `F`
  non-archimedean.  The element `diag(x^{-b(i)})`, `|x| < 1`, contracts `U` to `1`.

Over `ℝ` and `ℂ` the compact subgroup of the second is `O(k)` or `U(k)`, and the third holds because
`U` is nilpotent.
-/

noncomputable section

open Filter MeasureTheory Topology TauCeti Matrix

namespace GSpinGGP

section Closed

variable {F : Type*} [NontriviallyNormedField F] {k s : ℕ} (b : Fin k → Fin s)

private theorem continuous_entry (i l : Fin k) : Continuous fun g : GL (Fin k) F => g i l :=
  Units.continuous_val.matrix_elem i l

theorem isClosed_blockTriangularGroup :
    IsClosed (blockTriangularGroup F b : Set (GL (Fin k) F)) := by
  have h : (blockTriangularGroup F b : Set (GL (Fin k) F)) =
      ⋂ (i) (l) (_ : b l < b i), {g : GL (Fin k) F | g i l = 0} := by
    ext g
    simp [BlockTriangular]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun l => isClosed_iInter fun _ =>
    isClosed_eq (continuous_entry i l) continuous_const

theorem isClosed_leviSubgroup : IsClosed (leviSubgroup b F : Set (GL (Fin k) F)) := by
  have h : (leviSubgroup b F : Set (GL (Fin k) F)) =
      ⋂ (i) (l) (_ : b i ≠ b l), {g : GL (Fin k) F | g i l = 0} := by
    ext g
    simp
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun l => isClosed_iInter fun _ =>
    isClosed_eq (continuous_entry i l) continuous_const

theorem isClosed_unitriangularSubgroup :
    IsClosed (unitriangularSubgroup b F : Set (GL (Fin k) F)) := by
  have h : (unitriangularSubgroup b F : Set (GL (Fin k) F)) =
      (blockTriangularGroup F b : Set (GL (Fin k) F)) ∩
        ⋂ (i) (l) (_ : b i = b l), {g : GL (Fin k) F | g i l = (1 : Matrix _ _ F) i l} := by
    ext g
    simp [BlockUnitriangular]
  rw [h]
  exact (isClosed_blockTriangularGroup b).inter <| isClosed_iInter fun i => isClosed_iInter fun l =>
    isClosed_iInter fun _ => isClosed_eq (continuous_entry i l) continuous_const

instance [LocalField F] : LocallyCompactSpace ↥(leviSubgroup b F) :=
  (isClosed_leviSubgroup b).locallyCompactSpace

end Closed

section NonArchimedean

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

/-- An Iwasawa decomposition of `GL_k(F)` for a standard parabolic subgroup, with `K = GL_k(𝒪)`. -/
def glIwasawaDecomp {k s : ℕ} {b : Fin k → Fin s} (hb : Monotone b) :
    IwasawaDecomp (GL (Fin k) F) where
  P := blockTriangularGroup F b
  K := integralGL F k
  isClosed_P := isClosed_blockTriangularGroup b
  isCompact_K := isCompact_integralGL F k
  mul_eq g := by
    obtain ⟨p, hp, h⟩ := exists_eq_mul_mem_integralGL g
    exact ⟨p, upperTriangularGroup_le_blockTriangularGroup hb hp, h⟩

/-- An element of `GL_k(F)` which contracts the unipotent radical of `blockTriangularGroup F b`. -/
private theorem exists_tendsto_conj_unitriangularSubgroup {k s : ℕ} (b : Fin k → Fin s) :
    ∃ c : GL (Fin k) F, ∀ u ∈ unitriangularSubgroup b F,
      Tendsto (fun n : ℕ => c ^ n * u * (c ^ n)⁻¹) atTop (𝓝 1) := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one F
  have hx : x ≠ 0 := norm_pos_iff.1 hx0
  let t : Fin k → Fˣ := fun i => (Units.mk0 x hx ^ (b i : ℕ))⁻¹
  refine ⟨GeneralLinearGroup.diagonal t, fun u hu => ?_⟩
  -- convergence of the matrices
  have key : ∀ u ∈ unitriangularSubgroup b F, Tendsto (fun n : ℕ =>
      ((GeneralLinearGroup.diagonal t ^ n * u * (GeneralLinearGroup.diagonal t ^ n)⁻¹ :
        GL (Fin k) F) : Matrix (Fin k) (Fin k) F)) atTop (𝓝 1) := fun u hu => by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun l => ?_
    have hent : ∀ n : ℕ, (GeneralLinearGroup.diagonal t ^ n * u *
        (GeneralLinearGroup.diagonal t ^ n)⁻¹ : GL (Fin k) F) i l =
        ((t i * (t l)⁻¹ : Fˣ) : F) ^ n * u i l := fun n => by
      rw [← map_pow, diagGL_mul_mul_inv_apply]
      simp only [Pi.pow_apply, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_mul, mul_pow]
      ring
    simp only [hent]
    rcases lt_trichotomy (b i) (b l) with h | h | h
    · have h1 : ((t i * (t l)⁻¹ : Fˣ) : F) = x ^ ((b l : ℕ) - (b i : ℕ)) := by
        have h2 : (Units.mk0 x hx ^ (b i : ℕ))⁻¹ * Units.mk0 x hx ^ (b l : ℕ) =
            Units.mk0 x hx ^ ((b l : ℕ) - (b i : ℕ)) := by
          rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_cancel' (Fin.lt_def.1 h).le]
        simp only [t, inv_inv, h2, Units.val_pow_eq_pow_val, Units.val_mk0]
      have h3 : ‖((t i * (t l)⁻¹ : Fˣ) : F)‖ < 1 := by
        rw [h1, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hx1 (Nat.sub_ne_zero_of_lt (Fin.lt_def.1 h))
      have h4 := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h3).mul_const (u i l)
      rwa [zero_mul, ← one_apply_ne (α := F) fun e : i = l => h.ne (congrArg b e)] at h4
    · have h1 : t i * (t l)⁻¹ = 1 := by simp only [t, h, mul_inv_cancel]
      simp only [h1, Units.val_one, one_pow, one_mul, ((mem_unitriangularSubgroup b).1 hu).2 h]
      exact tendsto_const_nhds
    · simp only [((mem_unitriangularSubgroup b).1 hu).1 h, mul_zero]
      rw [one_apply_ne fun e : i = l => h.ne' (congrArg b e)]
      exact tendsto_const_nhds
  -- the inverses are the conjugates of `u⁻¹`
  rw [Units.isEmbedding_embedProduct.tendsto_nhds_iff]
  refine (key u hu).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp ?_)
  simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_one, Units.val_one] using
    key u⁻¹ (inv_mem hu)

/-- **`1 ≺ λ_U`** for the unipotent radical `U` of a standard parabolic subgroup `P` of `GL_k(F)`,
as a subgroup of any subgroup `P' ⊇ U`. -/
theorem isCoeffLimit_one_unitriangularSubgroup {k s : ℕ} (b : Fin k → Fin s)
    {P' : Subgroup (GL (Fin k) F)} (hP' : unitriangularSubgroup b F ≤ P')
    [LocallyCompactSpace ↥((unitriangularSubgroup b F).subgroupOf P')]
    [MeasurableSpace ↥P'] [BorelSpace ↥P'] :
    IsCoeffLimit (leftRegular ↥((unitriangularSubgroup b F).subgroupOf P')) fun _ => 1 := by
  have : TotallyDisconnectedSpace (GL (Fin k) F) :=
    units_totallyDisconnectedSpace F (Matrix (Fin k) (Fin k) F)
  obtain ⟨c, hc⟩ := exists_tendsto_conj_unitriangularSubgroup (F := F) b
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe hP'
  refine isCoeffLimit_one_of_forall_exists_subgroup fun C hC => ?_
  obtain ⟨V, hVo, hVc, hCV⟩ := exists_isOpen_isCompact_subgroup_of_tendsto_conj
    (isClosed_unitriangularSubgroup b) hc (hC.image e.continuous)
  exact ⟨V.comap e.toMonoidHom, hVo.preimage e.continuous,
    e.toHomeomorph.isCompact_preimage.2 hVc, fun u hu => hCV ⟨u, hu, rfl⟩⟩

end NonArchimedean

end GSpinGGP
