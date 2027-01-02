/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.FlagBlock
import GSpinGGP.GGP.GLLift
import GSpinGGP.GGP.GLLiftLevi
import GSpinGGP.GGP.FlagRefinement

/-!
# The flag left after removing its first step

Let `0 ⊂ Z₁ ⊂ ⋯ ⊂ Z_l` be an isotropic flag of `V`, let `e, f` be a hyperbolic frame with
`⟨e⟩ = Z₁` and complement `V'`, and let `F'` be the flag of the `Z_i ∩ V'` in `V'`
(`comapChainFlag`).  Let `P₁` be the stabilizer of `Z₁` in `GSpin(V)` and
`p ↦ (a, h)` its projection to `GL(Z₁) × GSpin(V')`.  For `p ∈ P₁`:

* `mem_flagStab_iff_residual`: `p` stabilizes the flag if and only if `h` stabilizes `F'`;
* `mem_flagUnip_iff_residual`: `p` lies in the unipotent radical of the flag if and only if `a = 1`
  and `h` lies in the unipotent radical of `F'`;
* `finrank_top_residual`: `dim F'.top + dim Z₁ = dim Z_l`.

Unified: any field with `2` invertible.
-/

noncomputable section

open CliffordAlgebra Module QuadraticMap

namespace GSpinGGP

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
variable {Q : QuadraticForm K V} {Q' : QuadraticForm K V'} {j : Q' →qᵢ Q}
variable [Invertible (2 : K)]
variable {n : ℕ} {e f : Fin n → V}

/-- The flag of the `Z_i ∩ V'` in the complement `V'`. -/
def residualFlag (hQ' : IsNondeg Q') (j : Q' →qᵢ Q) (F₀ : IsotropicFlag Q) : IsotropicFlag Q' :=
  comapChainFlag j (injective_of_isNondeg j hQ') F₀.strictMono.monotone F₀.sub_zero F₀.isotropic

variable (hQ : IsNondeg Q) (hQ' : IsNondeg Q')
  (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f) {FL : IsotropicFlag Q}
  (hlen : FL.len ≤ 1) (htop : FL.top = Submodule.span K (Set.range e)) {F₀ : IsotropicFlag Q}

omit [FiniteDimensional K V] [FiniteDimensional K V'] in
theorem residualFlag_top :
    (residualFlag hQ' j F₀).top = F₀.top.comap j.toLinearMap :=
  IsotropicFlag.ofChain_top (monotone_comap_isometry j F₀.strictMono.monotone)
    (by simp only [F₀.sub_zero]; exact comap_isometry_bot j (injective_of_isNondeg j hQ'))
    (isTotallyIsotropic_comap_isometry j F₀.isotropic)

omit [FiniteDimensional K V] [FiniteDimensional K V'] in
include hF in
/-- A vector of a totally isotropic `S ⊇ Z₁` is the sum of one of `S ∩ V'` and one of `Z₁`. -/
theorem exists_eq_map_add_of_isTotallyIsotropic {S : Submodule K V} (hS : IsTotallyIsotropic Q S)
    (hle : Submodule.span K (Set.range e) ≤ S) {v : V} (hv : v ∈ S) :
    ∃ y, j y ∈ S ∧ ∃ z ∈ Submodule.span K (Set.range e), v = j y + z := by
  obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := hF.exists_eq_add_of_mem_orthogonal (v := v) fun z hz =>
    bform_eq_zero_of_isTotallyIsotropic hS (hle hz) hv
  exact ⟨y, by simpa using sub_mem hv (hle hz), z, hz, rfl⟩

omit [FiniteDimensional K V] [Invertible (2 : K)] in
/-- Every step of the flag after the zeroth contains the first step. -/
theorem IsotropicFlag.sub_eq_bot_or_le (F₀ : IsotropicFlag Q) {i₁ : Fin (F₀.len + 1)}
    (h₁ : (i₁ : ℕ) = 1) (i : Fin (F₀.len + 1)) : F₀.sub i = ⊥ ∨ F₀.sub i₁ ≤ F₀.sub i := by
  by_cases hi : i = 0
  · exact .inl (hi ▸ F₀.sub_zero)
  · refine .inr (F₀.strictMono.monotone (Fin.le_def.2 ?_))
    have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    omega

variable {i₁ : Fin (F₀.len + 1)} (h₁ : (i₁ : ℕ) = 1)
  (he : F₀.sub i₁ = Submodule.span K (Set.range e))

include hlen htop he in
/-- The stabilizer of the flag stabilizes its first step. -/
theorem flagStab_le_of_sub_eq : flagStab F₀ ≤ flagStab FL := fun _ hg =>
  (mem_flagStab_iff_of_len_le_one hlen htop).2 fun k =>
    he ▸ mem_flagStab_iff.1 hg i₁ _ (he ▸ Submodule.subset_span ⟨k, rfl⟩)

include h₁ he in
/-- **The stabilizer of the flag in `P₁`.** -/
theorem mem_flagStab_iff_residual (p : ↥(flagStab FL)) :
    (p : GSpin Q) ∈ flagStab F₀ ↔
      (flagProj hQ hQ' hF hlen htop p).2 ∈ flagStab (residualFlag hQ' j F₀) := by
  have hpj := fun y => htop ▸ specP_sub_mem_of_mem_flagStab hQ hQ' hF hlen htop p y
  have hpe := (mem_flagStab_iff_of_len_le_one hlen htop).1 p.2
  set h := (flagProj hQ hQ' hF hlen htop p).2
  rw [residualFlag, comapChainFlag, IsotropicFlag.mem_flagStab_ofChain_iff, mem_flagStab_iff]
  refine forall_congr' fun i => ?_
  rcases F₀.sub_eq_bot_or_le h₁ i with hi | hi
  · rw [hi]
    refine iff_of_true (fun v hv => ?_) fun y hy => ?_
    · rw [(Submodule.mem_bot K).1 hv, map_zero]; exact zero_mem _
    · rw [comap_isometry_bot j (injective_of_isNondeg j hQ'), Submodule.mem_bot] at hy ⊢
      rw [hy, map_zero]
  · rw [he] at hi
    constructor
    · intro H y hy
      have h2 := sub_mem (H (j y) hy) (hi (hpj y))
      rwa [sub_sub_cancel] at h2
    · intro H v hv
      obtain ⟨y, hy, z, hz, rfl⟩ :=
        exists_eq_map_add_of_isTotallyIsotropic hF (F₀.isotropic i) hi hv
      have hz' : specP Q p z ∈ Submodule.span K (Set.range e) :=
        (Submodule.span_le.2 (Set.range_subset_iff.2 hpe) :
          _ ≤ (Submodule.span K (Set.range e)).comap (specP Q p : V →ₗ[K] V)) hz
      have h2 := add_mem (hi (hpj y)) (show j (specP Q' h y) ∈ F₀.sub i from H y hy)
      rw [sub_add_cancel] at h2
      rw [map_add]
      exact add_mem h2 (hi hz')

include hQ' hF h₁ he in
/-- `GSpin(V')` meets the unipotent radical of the flag in that of the residual flag. -/
theorem map_mem_flagUnip_iff_residual (h : GSpin Q') :
    GSpin.map j hQ' h ∈ flagUnip F₀ ↔ h ∈ flagUnip (residualFlag hQ' j F₀) := by
  have hinj := injective_of_isNondeg j hQ'
  have hj : ∀ y, specP Q (GSpin.map j hQ' h) (j y) = j (specP Q' h y) :=
    fun y => specP_map_apply j hQ' h y
  have hz : ∀ z ∈ Submodule.span K (Set.range e), specP Q (GSpin.map j hQ' h) z = z :=
    fun z hz => LinearMap.eqOn_span (f := (specP Q (GSpin.map j hQ' h) : V →ₗ[K] V))
      (g := LinearMap.id) (by
        rintro _ ⟨k, rfl⟩
        exact specP_map_apply_of_orth j hQ' _ fun y => hF.polar_map_e y k) hz
  have hsub : ∀ y, ∀ z ∈ Submodule.span K (Set.range e),
      specP Q (GSpin.map j hQ' h) (j y + z) - (j y + z) = j (specP Q' h y - y) := fun y z hz' => by
    rw [map_add, hj, hz z hz', map_sub, add_sub_add_right_eq_sub]
  have hbot : ∀ i, ∀ v ∈ F₀.sub i, ∃ y, j y ∈ F₀.sub i ∧
      ∃ z ∈ Submodule.span K (Set.range e), v = j y + z := fun i v hv => by
    rcases F₀.sub_eq_bot_or_le h₁ i with hi | hi
    · rw [hi, Submodule.mem_bot] at hv
      exact ⟨0, by rw [map_zero]; exact zero_mem _, 0, zero_mem _, by rw [hv, map_zero, add_zero]⟩
    · exact exists_eq_map_add_of_isTotallyIsotropic hF (F₀.isotropic i) (he ▸ hi) hv
  have hle : Submodule.span K (Set.range e) ≤ F₀.top :=
    he ▸ F₀.strictMono.monotone (Fin.le_last _)
  rw [mem_flagUnip_iff_flagUnipSO, mem_flagUnip_iff_flagUnipSO (F := residualFlag hQ' j F₀),
    isNilpotent_map_sub_one_iff j hinj hQ', residualFlag, comapChainFlag,
    IsotropicFlag.mem_flagUnipSO_ofChain_iff]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨hst, hgr, hor⟩
    refine ⟨fun i y hy => ?_, fun i y hy => ?_, fun y hy => ?_⟩
    · exact (congrArg (· ∈ F₀.sub i) (hj y)).mp (mem_flagStab_iff.1 hst i _ hy)
    · have h2 := hgr i (j y) hy
      rwa [hj, ← map_sub] at h2
    · have h2 := hor (j y) fun v hv => ?_
      · rwa [hj, ← map_sub] at h2
      · obtain ⟨y', hy', z, hz', rfl⟩ := hbot _ v hv
        change bform Q (j y' + z) (j y) = 0
        rw [map_add, LinearMap.add_apply, bform_isometry j,
          LinearMap.BilinForm.mem_orthogonal_iff.1
            (mem_orthogonal_span_range_iff.2 (hF.polar_map_e y)) z hz', add_zero]
        exact hy y' hy'
  · rintro ⟨hst, hgr, hor⟩
    refine ⟨mem_flagStab_iff.2 fun i v hv => ?_, fun i v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨y, hy, z, hz', rfl⟩ := hbot i v hv
      have h2 := sub_mem hv hy
      rw [add_sub_cancel_left] at h2
      rw [map_add, hj, hz z hz']
      exact add_mem (hst i y hy) h2
    · obtain ⟨y, hy, z, hz', rfl⟩ := hbot i.succ v hv
      rw [hsub y z hz']
      exact hgr i y hy
    · obtain ⟨_, ⟨y, rfl⟩, z, hz', rfl⟩ := hF.exists_eq_add_of_mem_orthogonal (v := v)
        fun z hz' => hv z (hle hz')
      refine (congrArg (· ∈ F₀.top) (hsub y z hz')).mpr (hor y fun y' hy' => ?_)
      have h2 := hv (j y') hy'
      change bform Q (j y') (j y + z) = 0 at h2
      rw [map_add, bform_isometry j, bform_comm Q (j y') z,
        LinearMap.BilinForm.mem_orthogonal_iff.1
          (mem_orthogonal_span_range_iff.2 (hF.polar_map_e y')) z hz', add_zero] at h2
      exact h2

include h₁ he in
/-- **The unipotent radical of the flag in `P₁`.** -/
theorem mem_flagUnip_iff_residual (p : ↥(flagStab FL)) :
    (p : GSpin Q) ∈ flagUnip F₀ ↔ (flagProj hQ hQ' hF hlen htop p).1 = 1 ∧
      (flagProj hQ hQ' hF hlen htop p).2 ∈ flagUnip (residualFlag hQ' j F₀) := by
  have hle : flagUnip FL ≤ flagUnip F₀ := flagUnip_le_of_refines fun i => by
    rcases IsotropicFlag.sub_eq_bot_or_top hlen i with hi | hi
    · exact ⟨0, hi.trans F₀.sub_zero.symm⟩
    · exact ⟨i₁, hi.trans (htop.trans he.symm)⟩
  have hu := hle ((flagProj_eq_iff hQ hQ' hF hlen htop (p := p)).1 rfl)
  have ha : (p : GSpin Q) ∈ flagUnip F₀ → (flagProj hQ hQ' hF hlen htop p).1 = 1 := fun hp => by
    refine eq_of_forall_sum_smul_e_eq hF fun k => ?_
    rw [← specP_e_of_mem_flagStab hQ hQ' hF hlen htop]
    have h0 : 0 < F₀.len := by have := i₁.2; omega
    have h2 := hp.2.1 ⟨0, h0⟩ (e k) (by
      rw [show (⟨0, h0⟩ : Fin F₀.len).succ = i₁ from Fin.ext h₁.symm, he]
      exact Submodule.subset_span ⟨k, rfl⟩)
    rw [show (⟨0, h0⟩ : Fin F₀.len).castSucc = 0 from rfl, F₀.sub_zero, Submodule.mem_bot] at h2
    rw [sub_eq_zero.1 h2]
    simp [Matrix.one_apply]
  rw [← map_mem_flagUnip_iff_residual hQ' hF h₁ he]
  set x := flagProj hQ hQ' hF hlen htop p
  have hx : x.1 = 1 → GSpin.map j hQ' x.2 = glLeviHom hQ hQ' hF x := fun h => by
    rw [glLeviHom_apply, h, map_one, one_mul]
  constructor
  · refine fun hp => ⟨ha hp, ?_⟩
    rw [hx (ha hp)]
    have h2 := mul_mem hp (inv_mem hu)
    rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h2
  · rintro ⟨h2, h3⟩
    rw [hx h2] at h3
    have h4 := mul_mem h3 hu
    rwa [mul_inv_cancel_left] at h4

include hF he in
/-- `dim F'.top + dim Z₁ = dim Z_l`. -/
theorem finrank_top_residual :
    finrank K ↥(residualFlag hQ' j F₀).top + n = finrank K ↥F₀.top := by
  have hinj := injective_of_isNondeg j hQ'
  have hle : Submodule.span K (Set.range e) ≤ F₀.top :=
    he ▸ F₀.strictMono.monotone (Fin.le_last _)
  set S := (residualFlag hQ' j F₀).top with hS
  have h1 : S.map j.toLinearMap ⊔ Submodule.span K (Set.range e) = F₀.top := by
    refine le_antisymm (sup_le ?_ hle) fun v hv => ?_
    · rintro _ ⟨y, hy, rfl⟩
      rwa [hS, residualFlag_top] at hy
    · obtain ⟨y, hy, z, hz, rfl⟩ :=
        exists_eq_map_add_of_isTotallyIsotropic hF (F₀.isotropic _) hle hv
      refine Submodule.add_mem_sup ⟨y, ?_, rfl⟩ hz
      rw [hS, residualFlag_top]; exact hy
  have h2 : S.map j.toLinearMap ⊓ Submodule.span K (Set.range e) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨⟨y, -, rfl⟩, hz⟩
    have h3 : y = 0 := (isNondeg_iff Q').1 hQ' y fun x => by
      rw [← bform_isometry j, bform_comm]
      exact (bform_comm Q _ _).trans (LinearMap.BilinForm.mem_orthogonal_iff.1
        (mem_orthogonal_span_range_iff.2 (hF.polar_map_e x)) _ hz)
    rw [h3, map_zero]
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (S.map j.toLinearMap)
    (Submodule.span K (Set.range e))
  rw [h1, h2, finrank_bot, ← (Submodule.equivMapOfInjective j.toLinearMap hinj S).finrank_eq] at h3
  rw [finrank_span_eq_card hF.linearIndependent_e, Fintype.card_fin] at h3
  omega

omit hF [FiniteDimensional K V'] in
/-- **A frame for the first step of a flag**, with a given nondegenerate space in its complement:
if `j(V')` is orthogonal to the flag, then `Z₁` has a basis `e` which is half of a hyperbolic frame
`e, f` whose complement contains `j(V')`. -/
theorem exists_isHypFrame_sub (hQ : IsNondeg Q) (hQ' : IsNondeg Q') (j : Q' →qᵢ Q)
    (F₀ : IsotropicFlag Q) {i₁ : Fin (F₀.len + 1)} (h₁ : (i₁ : ℕ) = 1)
    (hj : ∀ y, ∀ z ∈ F₀.top, polar Q (j y) z = 0) :
    ∃ (n : ℕ) (e f : Fin (n + 1) → V), IsHypFrame Q (orthFrame Q e f) e f ∧
      F₀.sub i₁ = Submodule.span K (Set.range e) ∧
        ∃ j' : Q' →qᵢ Q.comp (orthFrame Q e f).subtype,
          (inclIsometry Q (orthFrame Q e f)).comp j' = j := by
  obtain ⟨e, f, hF, he, hB⟩ := exists_frame_of_sup_orthogonal hQ (F₀.isotropic i₁)
    (range_sup_orthogonal_eq_top hQ' j) (by
      rintro _ ⟨y, rfl⟩ z hz
      exact hj y z (F₀.strictMono.monotone (Fin.le_last _) hz))
  have hpos : 0 < finrank K ↥(F₀.sub i₁) := Submodule.one_le_finrank_iff.2 fun h =>
    absurd (F₀.strictMono.injective (h.trans F₀.sub_zero.symm)) fun h2 => by
      rw [h2] at h₁; exact absurd h₁ (by simp)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  generalize finrank K ↥(F₀.sub i₁) = k at e f hF he hB hn
  subst hn
  exact ⟨n, e, f, hF, he.symm,
    ⟨j.toLinearMap.codRestrict _ fun y => hB ⟨y, rfl⟩, j.map_app'⟩, rfl⟩

end GSpinGGP
