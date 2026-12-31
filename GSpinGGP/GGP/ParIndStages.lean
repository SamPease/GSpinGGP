/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.HarmonicAnalysis.UnitaryInd
import GSpinGGP.GGP.Levi
import GSpinGGP.GGP.FlagRefinement
import GSpinGGP.GGP.LeviModulus
import GSpinGGP.GGP.LeviSubgroup
import GSpinGGP.Foundations.IsotropicFlagMap

/-!
# Induction in stages and conjugation invariance for `GGPData.parInd`

This file specializes the general normalized unitary induction framework of
`HarmonicAnalysis/UnitaryInd.lean` to the parabolic induction `d.parInd` of a `GGPData F` over an
arbitrary local field `F` (`[LocalField F]`, covering non-archimedean, real, and complex fields
uniformly).

## Main definitions

* `IsotropicFlag.Refines`: `F.Refines F₀` holds when every member of the coarser flag `F₀`
  occurs among the members of `F` (so `P_F ≤ P_{F₀}` and `N_{F₀} ≤ N_F`).
* `IsotropicFlag.conj`: conjugation `F.map (specPIso g)` of an isotropic flag by `g ∈ GSpin(V)`.
* `GGPData.leviQuotConjEquiv`: topological group isomorphism
  `d.LeviQuot FW FV ≃ₜ* d.LeviQuot (FW.conj g_W) (FV.conj g_V)`.
* `GGPData.ParIndData.conj`: conjugate parabolic induction datum by `g ∈ G(F)`.
* `GGPData.parabolicInLevi`, `GGPData.parabolicInLeviProj`, `GGPData.leviIwasawaDecomp`: the
  parabolic subgroup `P/U_Q` inside the Levi quotient `M_Q = Q/U_Q`, its canonical projection to
  `M_P = P/U_P`, and the induced Iwasawa decomposition of `M_Q`.
* `GGPData.ParIndData.coarsen`: coarsening a `ParIndData` from `(FW, FV)` to `(QW, QV)`.

## Main results

* `GGPData.modularCharacter_leviQuot_eq_one`, `GGPData.isMulRightInvariant_haar_leviQuot`:
  `d.LeviQuot FW FV` is unimodular over every local field.
* `GGPData.parInd_isEquivalent_unitaryInd`, `GGPData.parInd_isEquivalent_of_K`,
  `GGPData.parInd_map_isometry`: bridge to `unitaryInd`, independence of the compact subgroup `K`,
  and functoriality on isometric intertwiners.
* **Conjugation invariance** (`GGPData.parInd_conj`, `GGPData.parInd_conj_of_K`): `d.parInd D` is
  unchanged up to unitary equivalence when `(D.FW, D.FV)` is conjugated by `g ∈ G(F)` and `D.σ`
  is transported along conjugation (for any compact subgroup `K'` with `G = P' K'`).
* **Induction in stages** (`GGPData.parInd_stages`, `GGPData.parInd_stages_of_iwasawaDecomp`,
  `GGPData.parInd_stages_leviSubgroup`, `GGPData.parInd_stages_of_isLevi`): for flags `(FW, FV)`
  refining `(QW, QV)`, `d.parInd D` is unitarily equivalent to induction from `Q` to `G` of
  induction from `P/U_Q` to `M_Q = Q/U_Q` (and equivalently from `P ∩ L_Q` to any closed Levi
  complement `L_Q ≤ Q`), with the existing `δ^{1/2}` normalizations (Beuzart-Plessis, Astérisque
  418, §2.3, §7.4; Thesis §3.2, §9.3).
* **Direct-summand corollary** (`GGPData.parInd_directSummand_of_isometry_stages`,
  `GGPData.parInd_directSummand_of_isometry_stages_leviSubgroup`): if `σ_Q` embeds isometrically
  and equivariantly into an induced representation of the Levi `M_Q` (or `L_Q`), then `i_Q^G(σ_Q)`
  embeds as an orthogonal direct summand of `i_P^G(σ_P)` (closed invariant range `W`, invariant
  orthogonal complement `Wᗮ`, and intertwining left-inverse `S†`).
-/

noncomputable section

open MeasureTheory Topology Filter Module
open scoped InnerProductSpace NNReal ENNReal

namespace GSpinGGP

/-! ## 1. Flag refinement and subgroup inclusions -/

section FlagRefinement

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V}

/-- `F` **refines** `F₀` if every subspace in the coarser flag `F₀` is also a subspace in `F`.
This implies `flagStab F ≤ flagStab F₀` (`flagStab_le_of_refines`) and
`flagUnip F₀ ≤ flagUnip F` (`flagUnip_le_of_refines`). -/
def IsotropicFlag.Refines (F F₀ : IsotropicFlag Q) : Prop :=
  ∀ k : Fin (F₀.len + 1), ∃ j : Fin (F.len + 1), F₀.sub k = F.sub j

omit [Invertible (2 : K)] in
theorem IsotropicFlag.Refines.refl (F : IsotropicFlag Q) : F.Refines F :=
  fun k => ⟨k, rfl⟩

omit [Invertible (2 : K)] in
theorem IsotropicFlag.Refines.trans {F₁ F₂ F₃ : IsotropicFlag Q}
    (h₁₂ : F₁.Refines F₂) (h₂₃ : F₂.Refines F₃) : F₁.Refines F₃ := fun k => by
  obtain ⟨j, hj⟩ := h₂₃ k
  obtain ⟨i, hi⟩ := h₁₂ j
  exact ⟨i, hj.trans hi⟩

omit [Invertible (2 : K)] in
theorem IsotropicFlag.Refines.of_len_zero (F : IsotropicFlag Q) {F₀ : IsotropicFlag Q}
    (h0 : F₀.len = 0) : F.Refines F₀ := fun k => by
  have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
  subst hk
  exact ⟨0, F₀.sub_zero.trans F.sub_zero.symm⟩

omit [Invertible (2 : K)] in
theorem IsotropicFlag.Refines.top_le {F F₀ : IsotropicFlag Q} (h : F.Refines F₀) :
    F₀.top ≤ F.top := by
  obtain ⟨j, hj⟩ := h (Fin.last F₀.len)
  rw [IsotropicFlag.top, hj]
  exact F.strictMono.monotone (Fin.le_last j)

/-- A refining flag has a smaller stabilizer: `P_F ≤ P_{F₀}`. -/
theorem flagStab_le_of_refines {F F₀ : IsotropicFlag Q} (h : F.Refines F₀) :
    flagStab F ≤ flagStab F₀ := fun g hg k => by
  obtain ⟨j, hj⟩ := h k
  rw [hj]
  exact hg j

/-- A refining flag has a larger unipotent radical: `N_{F₀} ≤ N_F`. -/
theorem flagUnip_le_of_refines [FiniteDimensional K V] {F F₀ : IsotropicFlag Q}
    (h : F.Refines F₀) : flagUnip F₀ ≤ flagUnip F := by
  classical
  intro u hu
  refine ⟨flagUnip_le_flagStab_of_sub_mem h hu, fun j v hv => ?_, fun v hv => ?_, hu.2.2.2⟩
  · -- Check `P(u)v - v ∈ F.sub j.castSucc` for `v ∈ F.sub j.succ`.
    set S := Finset.univ.filter fun k : Fin (F₀.len + 1) => F₀.sub k ≤ F.sub j.castSucc
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [F₀.sub_zero]; exact bot_le⟩⟩
    set k := S.max' hSne
    have hk_le : F₀.sub k ≤ F.sub j.castSucc :=
      (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
    by_cases hkl : (k : ℕ) = F₀.len
    · have htop_le : F₀.top ≤ F.sub j.castSucc := by
        have hk' : k = Fin.last F₀.len := Fin.ext hkl
        rw [IsotropicFlag.top, ← hk']
        exact hk_le
      have htop_succ : F₀.top ≤ F.sub j.succ :=
        htop_le.trans (F.strictMono.monotone (Fin.castSucc_le_succ j))
      have hv_orth : v ∈ (bform Q).orthogonal F₀.top := fun z hz =>
        bform_eq_zero_of_isTotallyIsotropic (F.isotropic j.succ) (htop_succ hz) hv
      exact htop_le (hu.2.2.1 v hv_orth)
    · let k' : Fin F₀.len := ⟨k, by have := k.isLt; omega⟩
      have hnot : ¬ F₀.sub k'.succ ≤ F.sub j.castSucc := fun hle => by
        have hmem : k'.succ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩
        have hmax := Finset.le_max' S k'.succ hmem
        change (k'.succ : ℕ) ≤ (k : ℕ) at hmax
        simp [k'] at hmax
      obtain ⟨j', hj'⟩ := h k'.succ
      have hlt : j.castSucc < j' := by
        by_contra hle; push Not at hle
        exact hnot (hj'.symm ▸ F.strictMono.monotone hle)
      have hj_le : j.succ ≤ j' := by
        change (j : ℕ) + 1 ≤ (j' : ℕ)
        have : (j : ℕ) < (j' : ℕ) := hlt
        omega
      have hv' : v ∈ F₀.sub k'.succ := hj'.symm ▸ F.strictMono.monotone hj_le hv
      exact hk_le (hu.2.1 k' v hv')
  · -- Check `P(u)v - v ∈ F.top` for `v ∈ F.topᗮ`.
    have hv₀ : v ∈ (bform Q).orthogonal F₀.top := fun z hz => hv z (h.top_le hz)
    exact h.top_le (hu.2.2.1 v hv₀)

namespace GGPData

theorem whittB_le_of_refines (d : GGPData K) {FW QW : IsotropicFlag d.QW}
    {FV QV : IsotropicFlag d.QV} (hW : FW.Refines QW) (hV : FV.Refines QV) :
    d.whittB FW FV ≤ d.whittB QW QV :=
  inf_le_inf (Subgroup.comap_mono (flagStab_le_of_refines hW))
    (Subgroup.comap_mono (flagStab_le_of_refines hV))

theorem whittU_le_of_refines (d : GGPData K) {FW QW : IsotropicFlag d.QW}
    {FV QV : IsotropicFlag d.QV} (hW : FW.Refines QW) (hV : FV.Refines QV) :
    d.whittU QW QV ≤ d.whittU FW FV :=
  inf_le_inf (Subgroup.comap_mono (flagUnip_le_of_refines hW))
    (Subgroup.comap_mono (flagUnip_le_of_refines hV))

end GGPData

end FlagRefinement

/-! ## 2. Conjugating flags, parabolics, and unipotent radicals -/

section FlagConj

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V}

/-- Conjugating an isotropic flag `F` by `g ∈ GSpin(V)`: the image flag `P(g)(F)`. -/
def IsotropicFlag.conj (F : IsotropicFlag Q) (g : GSpin Q) : IsotropicFlag Q :=
  F.map (specPIso g)

theorem IsotropicFlag.conj_sub (F : IsotropicFlag Q) (g : GSpin Q) (i : Fin (F.len + 1)) :
    (F.conj g).sub i = (F.sub i).map (specP Q g : V →ₗ[K] V) := rfl

theorem IsotropicFlag.conj_top (F : IsotropicFlag Q) (g : GSpin Q) :
    (F.conj g).top = F.top.map (specP Q g : V →ₗ[K] V) := rfl

/-- Conjugation of `flagStab`: `P_{g·F} = g P_F g⁻¹`. -/
theorem flagStab_conj (F : IsotropicFlag Q) (g : GSpin Q) :
    flagStab (F.conj g) = (flagStab F).map (MulAut.conj g).toMonoidHom := by
  ext h
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hh
    refine ⟨g⁻¹ * h * g, fun i => ?_, by group⟩
    have hi := hh i
    rw [IsotropicFlag.conj_sub] at hi
    rw [map_mul, map_mul, map_inv]
    change Submodule.map (((specP Q g).symm : V →ₗ[K] V) ∘ₗ
        ((specP Q h : V →ₗ[K] V) ∘ₗ (specP Q g : V →ₗ[K] V))) (F.sub i) = F.sub i
    rw [Submodule.map_comp, Submodule.map_comp, hi, ← Submodule.map_comp]
    have hcomp :
        ((specP Q g).symm : V →ₗ[K] V) ∘ₗ (specP Q g : V →ₗ[K] V) = LinearMap.id := by
      ext v; simp
    rw [hcomp, Submodule.map_id]
  · rintro ⟨x, hx, rfl⟩ i
    let i' : Fin (F.len + 1) := i
    change Submodule.map (specP Q (g * x * g⁻¹) : V →ₗ[K] V)
        ((F.sub i').map (specP Q g : V →ₗ[K] V)) = (F.sub i').map (specP Q g : V →ₗ[K] V)
    rw [map_mul, map_mul, map_inv]
    change Submodule.map (((specP Q g : V →ₗ[K] V) ∘ₗ (specP Q x : V →ₗ[K] V)) ∘ₗ
        ((specP Q g).symm : V →ₗ[K] V)) ((F.sub i').map (specP Q g : V →ₗ[K] V)) = _
    rw [← Submodule.map_comp, LinearMap.comp_assoc]
    have hcomp :
        ((specP Q g).symm : V →ₗ[K] V) ∘ₗ (specP Q g : V →ₗ[K] V) = LinearMap.id := by
      ext v; simp
    rw [hcomp, LinearMap.comp_id, Submodule.map_comp, hx i']

private theorem isNilpotent_conj_sub_one {R : Type*} [Ring R] (g u : Rˣ)
    (hu : IsNilpotent ((u : R) - 1)) :
    IsNilpotent (((g * u * g⁻¹ : Rˣ) : R) - 1) := by
  obtain ⟨n, hn⟩ := hu
  refine ⟨n, ?_⟩
  have hg : (g : R) * ((g⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hgi : ((g⁻¹ : Rˣ) : R) * (g : R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h1 : (((g * u * g⁻¹ : Rˣ) : R) - 1) = (g : R) * ((u : R) - 1) * ((g⁻¹ : Rˣ) : R) := by
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, hg]
  rw [h1]
  have hpow : ∀ m : ℕ, ((g : R) * ((u : R) - 1) * ((g⁻¹ : Rˣ) : R)) ^ m =
      (g : R) * ((u : R) - 1) ^ m * ((g⁻¹ : Rˣ) : R) := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, mul_one, hg]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc (g : R) * ((u : R) - 1) ^ m * ((g⁻¹ : Rˣ) : R) *
              ((g : R) * ((u : R) - 1) * ((g⁻¹ : Rˣ) : R))
          = (g : R) * ((u : R) - 1) ^ m * (((g⁻¹ : Rˣ) : R) * (g : R)) *
              ((u : R) - 1) * ((g⁻¹ : Rˣ) : R) := by simp only [mul_assoc]
        _ = (g : R) * ((u : R) - 1) ^ m * ((u : R) - 1) * ((g⁻¹ : Rˣ) : R) := by
              rw [hgi, mul_one]
        _ = (g : R) * (((u : R) - 1) ^ m * ((u : R) - 1)) * ((g⁻¹ : Rˣ) : R) := by
              simp only [mul_assoc]
  rw [hpow n, hn, mul_zero, zero_mul]

/-- Conjugation of `flagUnip`: `N_{g·F} = g N_F g⁻¹`. -/
theorem flagUnip_conj_eq (F : IsotropicFlag Q) (g : GSpin Q) :
    flagUnip (F.conj g) = (flagUnip F).map (MulAut.conj g).toMonoidHom := by
  have hconj_mem : ∀ {F₁ : IsotropicFlag Q} {k u : GSpin Q},
      u ∈ flagUnip F₁ → k * u * k⁻¹ ∈ flagUnip (F₁.conj k) := by
    intro F₁ k u hu
    refine ⟨?_, fun i v hv => ?_, fun v hv => ?_, ?_⟩
    · rw [flagStab_conj]
      exact ⟨u, hu.1, rfl⟩
    · change v ∈ Submodule.map (specP Q k : V →ₗ[K] V) (F₁.sub i.succ) at hv
      change specP Q (k * u * k⁻¹) v - v ∈
        Submodule.map (specP Q k : V →ₗ[K] V) (F₁.sub i.castSucc)
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hv
      refine ⟨specP Q u w - w, hu.2.1 i w hw, ?_⟩
      have hk : specP Q k⁻¹ (specP Q k w) = w := by
        rw [← specP_mul_apply, inv_mul_cancel, map_one]; rfl
      change specP Q k (specP Q u w - w) = specP Q (k * u * k⁻¹) (specP Q k w) - specP Q k w
      rw [map_sub, specP_mul_apply, specP_mul_apply, hk]
    · change v ∈ (bform Q).orthogonal
        (Submodule.map (specPIso k).toLinearEquiv.toLinearMap F₁.top) at hv
      rw [orthogonal_map (specPIso k)] at hv
      change specP Q (k * u * k⁻¹) v - v ∈ Submodule.map (specP Q k : V →ₗ[K] V) F₁.top
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hv
      refine ⟨specP Q u w - w, hu.2.2.1 w hw, ?_⟩
      have hk : specP Q k⁻¹ (specP Q k w) = w := by
        rw [← specP_mul_apply, inv_mul_cancel, map_one]; rfl
      change specP Q k (specP Q u w - w) = specP Q (k * u * k⁻¹) (specP Q k w) - specP Q k w
      rw [map_sub, specP_mul_apply, specP_mul_apply, hk]
    · exact isNilpotent_conj_sub_one (k : (CliffordAlgebra Q)ˣ) (u : (CliffordAlgebra Q)ˣ)
        hu.2.2.2
  ext h
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hh
    have h1 := hconj_mem (k := g⁻¹) hh
    have hF : (F.conj g).conj g⁻¹ = F := by
      cases F
      simp only [IsotropicFlag.conj, IsotropicFlag.map]
      congr 1; funext i; ext v
      simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, specPIso]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        change specP Q g⁻¹ (specP Q g w) ∈ _
        rw [← specP_mul_apply, inv_mul_cancel, map_one]; exact hw
      · intro hv
        refine ⟨specP Q g v, ⟨v, hv, rfl⟩, ?_⟩
        change specP Q g⁻¹ (specP Q g v) = v
        rw [← specP_mul_apply, inv_mul_cancel, map_one]; rfl
    rw [hF, inv_inv] at h1
    exact ⟨g⁻¹ * h * g, h1, by group⟩
  · rintro ⟨u, hu, rfl⟩
    exact hconj_mem hu

namespace GGPData

theorem whittB_conj (d : GGPData K) (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (g : ↥d.G) :
    d.whittB (FW.conj (d.fst g)) (FV.conj (d.snd g)) =
      (d.whittB FW FV).map (MulAut.conj g).toMonoidHom := by
  ext h
  simp only [whittB, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, flagStab_conj]
  constructor
  · rintro ⟨⟨xW, hxW, hW⟩, ⟨xV, hxV, hV⟩⟩
    refine ⟨g⁻¹ * h * g, ⟨?_, ?_⟩, by group⟩
    · rw [map_mul, map_mul, map_inv, ← hW]; simpa [mul_assoc] using hxW
    · rw [map_mul, map_mul, map_inv, ← hV]; simpa [mul_assoc] using hxV
  · rintro ⟨x, ⟨hxW, hxV⟩, rfl⟩
    exact ⟨⟨d.fst x, hxW, by simp [map_mul, map_inv]⟩,
      ⟨d.snd x, hxV, by simp [map_mul, map_inv]⟩⟩

theorem whittU_conj (d : GGPData K) (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (g : ↥d.G) :
    d.whittU (FW.conj (d.fst g)) (FV.conj (d.snd g)) =
      (d.whittU FW FV).map (MulAut.conj g).toMonoidHom := by
  ext h
  simp only [whittU, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, flagUnip_conj_eq]
  constructor
  · rintro ⟨⟨xW, hxW, hW⟩, ⟨xV, hxV, hV⟩⟩
    refine ⟨g⁻¹ * h * g, ⟨?_, ?_⟩, by group⟩
    · rw [map_mul, map_mul, map_inv, ← hW]; simpa [mul_assoc] using hxW
    · rw [map_mul, map_mul, map_inv, ← hV]; simpa [mul_assoc] using hxV
  · rintro ⟨x, ⟨hxW, hxV⟩, rfl⟩
    exact ⟨⟨d.fst x, hxW, by simp [map_mul, map_inv]⟩,
      ⟨d.snd x, hxV, by simp [map_mul, map_inv]⟩⟩

end GGPData

end FlagConj

/-! ## 3. Second countability and unimodularity of `d.LeviQuot FW FV` over any local field -/

section LeviQuotUnimodular

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

namespace GGPData

/-- The Levi quotient `M = P/U` is second countable (image of a countable basis of `P` under the
open quotient map `P → P/U`). -/
instance secondCountableTopology_leviQuot (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    SecondCountableTopology (d.LeviQuot FW FV) := by
  have : SecondCountableTopology ↥(d.whittB FW FV) := d.secondCountableTopology_whittB FW FV
  obtain ⟨b, hb_cnt, -, hb_basis⟩ := TopologicalSpace.exists_countable_basis ↥(d.whittB FW FV)
  let q : ↥(d.whittB FW FV) → d.LeviQuot FW FV := QuotientGroup.mk
  have hqc : Continuous q := continuous_quotient_mk'
  have hopen : IsOpenMap q := fun s hs => QuotientGroup.isOpenMap_coe s hs
  have hbasis : TopologicalSpace.IsTopologicalBasis ((Set.image q) '' b) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact hopen s (hb_basis.isOpen hs)
    · intro x U hxU hUo
      obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨s, hs, hps, hsU⟩ := hb_basis.mem_nhds_iff.1 ((hUo.preimage hqc).mem_nhds hxU)
      exact ⟨q '' s, ⟨s, hs, rfl⟩, ⟨p, hps, rfl⟩, Set.image_subset_iff.2 hsU⟩
  exact hbasis.secondCountableTopology (hb_cnt.image _)

/-- **Unimodularity of the Levi quotient `M = P/U` over any local field**: `d.LeviQuot FW FV` is
topologically isomorphic to `flagLevi bW wtW × flagLevi bV wtV` for any flag splittings, and each
factor is unimodular (`modularCharacter_flagLevi_eq_one`). -/
theorem modularCharacter_leviQuot_eq_one (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (m : d.LeviQuot FW FV) : Measure.modularCharacter m = 1 := by
  classical
  obtain ⟨ιW, _, _, bW, wtW, hsW⟩ := exists_flagSplitting d.nondeg FW
  obtain ⟨ιV, _, _, bV, wtV, hsV⟩ := exists_flagSplitting d.nondeg_QV FV
  let MW := flagLevi (Q := d.QW) bW wtW
  let MV := flagLevi (Q := d.QV) bV wtV
  have hMWc : IsClosed (MW : Set (GSpin d.QW)) := isClosed_flagLevi
  have hMVc : IsClosed (MV : Set (GSpin d.QV)) := isClosed_flagLevi
  have : IsTopologicalGroup (GSpin d.QW) := subgroup_isTopologicalGroup F _ _
  have : T2Space (GSpin d.QW) := subgroup_t2Space F _ _
  have : SecondCountableTopology (GSpin d.QW) := subgroup_secondCountableTopology F _ _
  have : LocallyCompactSpace (GSpin d.QW) :=
    subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin d.QW)
  have : IsTopologicalGroup (GSpin d.QV) := subgroup_isTopologicalGroup F _ _
  have : T2Space (GSpin d.QV) := subgroup_t2Space F _ _
  have : SecondCountableTopology (GSpin d.QV) := subgroup_secondCountableTopology F _ _
  have : LocallyCompactSpace (GSpin d.QV) :=
    subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin d.QV)
  have : LocallyCompactSpace ↥MW := hMWc.locallyCompactSpace
  have : LocallyCompactSpace ↥MV := hMVc.locallyCompactSpace
  have : SecondCountableTopology ↥MW := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology ↥MV := TopologicalSpace.Subtype.secondCountableTopology _
  have : SigmaCompactSpace (↥MW × ↥MV) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hpair_mem : ∀ x : ↥MW × ↥MV, d.pair (x.1.val, x.2.val) ∈ d.whittB FW FV := fun x =>
    ⟨by simpa [d.fst_pair] using hsW.flagLevi_le_flagStab x.1.property,
     by simpa [d.snd_pair] using hsV.flagLevi_le_flagStab x.2.property⟩
  let qmk : ↥(d.whittB FW FV) →* d.LeviQuot FW FV :=
    QuotientGroup.mk' ((d.whittU FW FV).subgroupOf (d.whittB FW FV))
  let φ : (↥MW × ↥MV) →* d.LeviQuot FW FV :=
    { toFun := fun x => qmk ⟨d.pair (x.1.val, x.2.val), hpair_mem x⟩
      map_one' := by
        change qmk 1 = 1; exact map_one _
      map_mul' := fun x y => by
        change qmk ⟨d.pair (x.1.val * y.1.val, x.2.val * y.2.val), _⟩ =
          qmk ⟨d.pair (x.1.val, x.2.val), hpair_mem x⟩ *
            qmk ⟨d.pair (y.1.val, y.2.val), hpair_mem y⟩
        rw [← map_mul]
        exact congrArg qmk (Subtype.ext (map_mul d.pair (x.1.val, x.2.val) (y.1.val, y.2.val))) }
  have hφc : Continuous φ :=
    continuous_quotient_mk'.comp
      ((d.continuous_pair.comp ((continuous_subtypeVal.comp _root_.continuous_fst).prodMk
        (continuous_subtypeVal.comp _root_.continuous_snd))).subtype_mk _)
  have hφs : Function.Surjective φ := fun z => by
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨mW, hmW, uW, huW, hpW⟩ := hsW.exists_mem_flagLevi_mul d.nondeg p.property.1
    obtain ⟨mV, hmV, uV, huV, hpV⟩ := hsV.exists_mem_flagLevi_mul d.nondeg_QV p.property.2
    refine ⟨(⟨mW, hmW⟩, ⟨mV, hmV⟩), ?_⟩
    change QuotientGroup.mk (⟨d.pair (mW, mV), _⟩ : ↥(d.whittB FW FV)) = QuotientGroup.mk p
    rw [QuotientGroup.eq]
    change (d.pair (mW, mV))⁻¹ * (p : ↥d.G) ∈ d.whittU FW FV
    have hp_eq : (p : ↥d.G) = d.pair (mW, mV) * d.pair (uW, uV) := by
      rw [← map_mul, Prod.mk_mul_mk, ← hpW, ← hpV, d.pair_fst_snd]
    rw [hp_eq, inv_mul_cancel_left]
    exact ⟨by simpa [d.fst_pair] using huW, by simpa [d.snd_pair] using huV⟩
  have hφi : Function.Injective φ := fun x y hxy => by
    have h1 : φ (x⁻¹ * y) = 1 := by rw [map_mul, map_inv, hxy, inv_mul_cancel]
    have hu : d.pair (x.1.val⁻¹ * y.1.val, x.2.val⁻¹ * y.2.val) ∈ d.whittU FW FV := by
      have := (QuotientGroup.eq_one_iff _).1 h1
      simpa [Subgroup.mem_subgroupOf] using this
    have hW : x.1.val⁻¹ * y.1.val = 1 := by
      have hm : x.1.val⁻¹ * y.1.val ∈ MW ⊓ flagUnip FW :=
        ⟨MW.mul_mem (MW.inv_mem x.1.property) y.1.property, by simpa [d.fst_pair] using hu.1⟩
      rwa [hsW.flagLevi_inf_flagUnip d.nondeg, Subgroup.mem_bot] at hm
    have hV : x.2.val⁻¹ * y.2.val = 1 := by
      have hm : x.2.val⁻¹ * y.2.val ∈ MV ⊓ flagUnip FV :=
        ⟨MV.mul_mem (MV.inv_mem x.2.property) y.2.property, by simpa [d.snd_pair] using hu.2⟩
      rwa [hsV.flagLevi_inf_flagUnip d.nondeg_QV, Subgroup.mem_bot] at hm
    exact Prod.ext (Subtype.ext (inv_mul_eq_one.1 hW))
      (Subtype.ext (inv_mul_eq_one.1 hV))
  have hφo : IsOpenMap φ := φ.isOpenMap_of_sigmaCompact hφs hφc
  let eMul : (↥MW × ↥MV) ≃* d.LeviQuot FW FV := MulEquiv.ofBijective φ ⟨hφi, hφs⟩
  let e : (↥MW × ↥MV) ≃ₜ* d.LeviQuot FW FV :=
    { eMul with
      continuous_toFun := hφc
      continuous_invFun := continuous_def.2 fun s hs => by
        change IsOpen (eMul.toEquiv.symm ⁻¹' s)
        rw [← Equiv.image_eq_preimage_symm eMul.toEquiv]; exact hφo s hs }
  obtain ⟨x, rfl⟩ := e.surjective m
  rw [e.modularCharacter_apply x, Measure.modularCharacter_prod,
    modularCharacter_flagLevi_eq_one d.nondeg hsW x.1,
    modularCharacter_flagLevi_eq_one d.nondeg_QV hsV x.2, mul_one]

/-- Left Haar measure on `d.LeviQuot FW FV` is right-invariant (unimodularity). -/
instance isMulRightInvariant_haar_leviQuot (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    (Measure.haar : Measure (d.LeviQuot FW FV)).IsMulRightInvariant :=
  Measure.isMulRightInvariant_of_modularCharacter_eq_one
    (Measure.haar : Measure (d.LeviQuot FW FV))
    (d.modularCharacter_leviQuot_eq_one FW FV)

end GGPData

end LeviQuotUnimodular

/-! ## 4. Bridge between `GGPData.parInd` and `unitaryInd` -/

section Bridge

variable {F : Type} [NontriviallyNormedField F] [LocalField F] {d : GGPData F}

namespace GGPData

/-- Pullback of `D.σ` from the Levi quotient `M = P/U` to the parabolic `P`. -/
abbrev ParIndData.sigmaP (D : d.ParIndData) : UnitaryRep ↥D.toIwasawaDecomp.P :=
  D.σ.comap (QuotientGroup.mk' ((d.whittU D.FW D.FV).subgroupOf D.P)) continuous_quotient_mk'

/-- **Bridge between `d.parInd D` and `unitaryInd D.toIwasawaDecomp D.sigmaP`**: the two
representations have the identical pre-Hilbert space, inner product, and right-translation action,
so they are canonically unitarily equivalent. -/
theorem parInd_isEquivalent_unitaryInd (D : d.ParIndData) :
    (d.parInd D).IsEquivalent (unitaryInd D.toIwasawaDecomp D.sigmaP) := by
  let φ : D.Pre ≃ₗᵢ[ℂ] UnitaryInd.Pre D.toIwasawaDecomp D.sigmaP :=
    { toFun := fun f => UnitaryInd.mkPre D.toIwasawaDecomp D.sigmaP (D.toFun f) (D.toFun_mem f)
      invFun := fun f =>
        (⟨UnitaryInd.toFun D.toIwasawaDecomp D.sigmaP f,
          UnitaryInd.toFun_mem D.toIwasawaDecomp D.sigmaP f⟩ : ↥D.contSpace)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  let U : (d.parInd D).H →ₗᵢ[ℂ] (unitaryInd D.toIwasawaDecomp D.sigmaP).H :=
    { toLinearMap := φ.toContinuousLinearEquiv.toContinuousLinearMap.completion.toLinearMap
      norm_map' := fun x => by
        refine UniformSpace.Completion.induction_on x
          (isClosed_eq φ.toContinuousLinearEquiv.toContinuousLinearMap.completion.continuous.norm
            continuous_norm)
          fun u => ?_
        change ‖φ.toContinuousLinearEquiv.toContinuousLinearMap.completion (u : D.Hil)‖ =
          ‖(u : D.Hil)‖
        rw [ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.norm_coe,
          UniformSpace.Completion.norm_coe]
        exact φ.norm_map u }
  have hU_coe : ∀ u : D.Pre, U (u : D.Hil) = (φ u : UnitaryInd.Hil D.toIwasawaDecomp D.sigmaP) :=
    fun u => ContinuousLinearMap.completion_apply_coe _ u
  have hsurj : Function.Surjective U := by
    have hcl : IsClosed (Set.range U) := U.isometry.isClosedEmbedding.isClosed_range
    rw [← Set.range_eq_univ, ← hcl.closure_eq]
    refine Dense.closure_eq ((UniformSpace.Completion.denseRange_coe).mono ?_)
    rintro _ ⟨v, rfl⟩
    exact ⟨(φ.symm v : D.Hil), by rw [hU_coe, φ.apply_symm_apply]⟩
  refine ⟨LinearIsometryEquiv.ofSurjective U hsurj, fun g v => ?_⟩
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      (U.continuous.comp ((d.parInd D).ρ g).continuous)
      (((unitaryInd D.toIwasawaDecomp D.sigmaP).ρ g).continuous.comp U.continuous)
  | ih u =>
    change U (D.rho g (u : D.Hil)) = UnitaryInd.rho D.toIwasawaDecomp D.sigmaP g (U (u : D.Hil))
    rw [D.rho_coe, hU_coe, hU_coe, UnitaryInd.rho_coe]
    rfl

/-- **Functoriality of `d.parInd` on isometric intertwiners**: an isometric intertwiner
`T : D.σ.H →ₗᵢ[ℂ] D'.σ.H` (for data with the same flags) lifts to an isometric intertwiner
`(d.parInd D).H →ₗᵢ[ℂ] (d.parInd D').H`. -/
def parInd_map_isometry {D D' : d.ParIndData} (hFW : D.FW = D'.FW) (hFV : D.FV = D'.FV)
    (T : D.σ.H →ₗᵢ[ℂ] D'.σ.H)
    (hT : ∀ (p : ↥D.P) (v : D.σ.H),
      T (D.σ.ρ (QuotientGroup.mk p) v) =
        D'.σ.ρ (QuotientGroup.mk ⟨p.val, by rw [← hFW, ← hFV]; exact p.property⟩) (T v)) :
    { S : (d.parInd D).H →ₗᵢ[ℂ] (d.parInd D').H //
      ∀ g v, S ((d.parInd D).ρ g v) = (d.parInd D').ρ g (S v) } := by
  rcases D with ⟨FW, FV, K, hKc, hmul, σ⟩
  rcases D' with ⟨FW', FV', K', hKc', hmul', σ'⟩
  dsimp only at hFW hFV ⊢
  subst hFW; subst hFV
  let D : d.ParIndData := ⟨FW, FV, K, hKc, hmul, σ⟩
  let D' : d.ParIndData := ⟨FW, FV, K', hKc', hmul', σ'⟩
  have hP : D.toIwasawaDecomp.P = D'.toIwasawaDecomp.P := rfl
  let S₁ := unitaryInd_map_isometry D.toIwasawaDecomp (σ := D.sigmaP) (τ := D'.sigmaP) T hT
  have h1 := d.parInd_isEquivalent_unitaryInd D
  have hK := unitaryInd_isEquivalent_of_P_eq (I := D.toIwasawaDecomp) (J := D'.toIwasawaDecomp)
    hP D'.sigmaP
  have htriv : (unitaryInd D'.toIwasawaDecomp (D'.sigmaP.comap
      (subgroupEquivOfEqCME hP.symm).toMonoidHom
      (subgroupEquivOfEqCME hP.symm).continuous)).IsEquivalent
      (unitaryInd D'.toIwasawaDecomp D'.sigmaP) :=
    unitaryInd_isEquivalent_of_isEquivalent D'.toIwasawaDecomp
      ⟨LinearIsometryEquiv.refl ℂ D'.σ.H, fun _ _ => rfl⟩
  have h2 := hK.trans (htriv.trans (d.parInd_isEquivalent_unitaryInd D').symm)
  let e1 := Classical.choose h1
  let e2 := Classical.choose h2
  refine ⟨e2.toLinearIsometry.comp (S₁.val.comp e1.toLinearIsometry), fun g v => ?_⟩
  change e2 (S₁.val (e1 ((d.parInd D).ρ g v))) = (d.parInd D').ρ g (e2 (S₁.val (e1 v)))
  rw [(Classical.choose_spec h1) g v, S₁.property g (e1 v), (Classical.choose_spec h2) g _]

/-- **Independence of the compact subgroup `K` for `d.parInd`**: two `ParIndData` with the same
flags and equivalent inducing representations (but arbitrary compact `K`, `K'`) produce unitarily
equivalent induced representations. -/
theorem parInd_isEquivalent_of_K {D D' : d.ParIndData} (hFW : D.FW = D'.FW) (hFV : D.FV = D'.FV)
    (hσ : D.σ.IsEquivalent (hFW ▸ hFV ▸ D'.σ)) :
    (d.parInd D).IsEquivalent (d.parInd D') := by
  rcases D with ⟨FW, FV, K, hKc, hmul, σ⟩
  rcases D' with ⟨FW', FV', K', hKc', hmul', σ'⟩
  dsimp only at hFW hFV ⊢
  subst hFW; subst hFV
  let D : d.ParIndData := ⟨FW, FV, K, hKc, hmul, σ⟩
  let D' : d.ParIndData := ⟨FW, FV, K', hKc', hmul', σ'⟩
  have h1 := d.parInd_isEquivalent_unitaryInd D
  have h2 := d.parInd_isEquivalent_unitaryInd D'
  have hσP : D.sigmaP.IsEquivalent D'.sigmaP := by
    obtain ⟨U, hU⟩ := hσ
    exact ⟨U, fun p v => hU (QuotientGroup.mk p) v⟩
  have h3 := unitaryInd_isEquivalent_of_isEquivalent D.toIwasawaDecomp hσP
  have h4 := unitaryInd_isEquivalent_of_P_eq (I := D.toIwasawaDecomp) (J := D'.toIwasawaDecomp)
    rfl D'.sigmaP
  exact h1.trans (h3.trans (h4.trans h2.symm))

end GGPData

end Bridge

/-! ## 5. Conjugation invariance of `GGPData.parInd` -/

section Conjugation

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

namespace GGPData

/-- Topological group isomorphism between Levi quotients induced by conjugation by `g ∈ G(F)`:
`P/U ≃ₜ* (g P g⁻¹)/(g U g⁻¹)`. -/
def leviQuotConjEquiv (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (g : ↥d.G) :
    d.LeviQuot FW FV ≃ₜ* d.LeviQuot (FW.conj (d.fst g)) (FV.conj (d.snd g)) := by
  let FW' := FW.conj (d.fst g)
  let FV' := FV.conj (d.snd g)
  let cg := TauCeti.ContinuousAut.conj g
  let eP : ↥(d.whittB FW FV) ≃ₜ* ↥(d.whittB FW' FV') :=
    (subgroupMapCME cg (d.whittB FW FV)).trans
      (subgroupEquivOfEqCME (d.whittB_conj FW FV g).symm)
  let N := (d.whittU FW FV).subgroupOf (d.whittB FW FV)
  let N' := (d.whittU FW' FV').subgroupOf (d.whittB FW' FV')
  have hN : ∀ p ∈ N, eP p ∈ N' := fun p hp => by
    change (g * p.val * g⁻¹ : ↥d.G) ∈ d.whittU FW' FV'
    rw [d.whittU_conj FW FV g]
    exact ⟨p.val, hp, rfl⟩
  have hNinv : ∀ p' ∈ N', eP.symm p' ∈ N := fun p' hp' => by
    have hmem : (p' : ↥d.G) ∈ (d.whittU FW FV).map (MulAut.conj g).toMonoidHom :=
      (d.whittU_conj FW FV g) ▸ hp'
    obtain ⟨u, hu, heq⟩ := hmem
    change (g⁻¹ * (p' : ↥d.G) * g : ↥d.G) ∈ d.whittU FW FV
    have : g⁻¹ * (p' : ↥d.G) * g = u := by
      rw [← heq]; simp [MulAut.conj_apply, mul_assoc]
    rwa [this]
  let fwd : d.LeviQuot FW FV →* d.LeviQuot FW' FV' :=
    QuotientGroup.lift N ((QuotientGroup.mk' N').comp eP.toMonoidHom) fun p hp =>
      (QuotientGroup.eq_one_iff _).2 (hN p hp)
  let bwd : d.LeviQuot FW' FV' →* d.LeviQuot FW FV :=
    QuotientGroup.lift N' ((QuotientGroup.mk' N).comp eP.symm.toMonoidHom) fun p' hp' =>
      (QuotientGroup.eq_one_iff _).2 (hNinv p' hp')
  have hfb : ∀ x, bwd (fwd x) = x := fun x => by
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
    change QuotientGroup.mk (eP.symm (eP p)) = QuotientGroup.mk p
    rw [eP.symm_apply_apply]
  have hbf : ∀ y, fwd (bwd y) = y := fun y => by
    obtain ⟨p', rfl⟩ := QuotientGroup.mk_surjective y
    change QuotientGroup.mk (eP (eP.symm p')) = QuotientGroup.mk p'
    rw [eP.apply_symm_apply]
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := hfb
      right_inv := hbf
      map_mul' := map_mul fwd
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk N).continuous_iff.2
          (continuous_quotient_mk'.comp eP.continuous)
      continuous_invFun :=
        (QuotientGroup.isQuotientMap_mk N').continuous_iff.2
          (continuous_quotient_mk'.comp eP.symm.continuous) }

theorem leviQuotConjEquiv_mk (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (g : ↥d.G)
    (p : ↥(d.whittB FW FV)) :
    d.leviQuotConjEquiv FW FV g (QuotientGroup.mk p) =
      QuotientGroup.mk ⟨g * (p : ↥d.G) * g⁻¹, by
        rw [d.whittB_conj FW FV g]; exact ⟨p.val, p.property, rfl⟩⟩ := rfl

/-- The conjugated parabolic induction datum: flags `(FW, FV)` conjugated by `g`, compact subgroup
`g K g⁻¹`, and `σ` transported along `leviQuotConjEquiv`. -/
def ParIndData.conj {d : GGPData F} (D : d.ParIndData) (g : ↥d.G) : d.ParIndData where
  FW := D.FW.conj (d.fst g)
  FV := D.FV.conj (d.snd g)
  K := D.K.map (MulAut.conj g).toMonoidHom
  isCompact_K := by
    rw [Subgroup.coe_map]
    exact D.isCompact_K.image (TauCeti.ContinuousAut.conj g).continuous
  mul_eq x := by
    obtain ⟨p, hp, k, hk, h⟩ := D.mul_eq (g⁻¹ * x * g)
    refine ⟨g * p * g⁻¹, ?_, g * k * g⁻¹, ⟨k, hk, rfl⟩, ?_⟩
    · rw [d.whittB_conj D.FW D.FV g]; exact ⟨p, hp, rfl⟩
    · calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
        _ = g * (p * k) * g⁻¹ := by rw [h]
        _ = (g * p * g⁻¹) * (g * k * g⁻¹) := by group
  σ := D.σ.comapCME (d.leviQuotConjEquiv D.FW D.FV g).symm

/-- **Conjugation invariance of `d.parInd`**: conjugating the flag pair `(D.FW, D.FV)` by
`g ∈ G(F)` and transporting `D.σ` along conjugation preserves `d.parInd D` up to unitary
equivalence (over any local field). -/
theorem parInd_conj {d : GGPData F} (D : d.ParIndData) (g : ↥d.G) :
    (d.parInd D).IsEquivalent (d.parInd (D.conj g)) := by
  have h1 := d.parInd_isEquivalent_unitaryInd D
  have h2 := d.parInd_isEquivalent_unitaryInd (D.conj g)
  have hP : (D.conj g).toIwasawaDecomp.P =
      D.toIwasawaDecomp.P.map (MulAut.conj g).toMonoidHom :=
    d.whittB_conj D.FW D.FV g
  have h3 := unitaryInd_conj D.toIwasawaDecomp (D.conj g).toIwasawaDecomp g hP (D.conj g).sigmaP
  -- The transported representation on `D.P` agrees identically with `D.sigmaP`.
  let eP : ↥D.toIwasawaDecomp.P ≃ₜ* ↥(D.conj g).toIwasawaDecomp.P :=
    (subgroupMapCME (TauCeti.ContinuousAut.conj g) D.toIwasawaDecomp.P).trans
      (subgroupEquivOfEqCME hP.symm)
  have hσ_eq : D.sigmaP.IsEquivalent ((D.conj g).sigmaP.comap eP.toMonoidHom eP.continuous) := by
    refine ⟨LinearIsometryEquiv.refl ℂ D.σ.H, fun p v => ?_⟩
    change D.σ.ρ (QuotientGroup.mk p) v =
      D.σ.ρ ((d.leviQuotConjEquiv D.FW D.FV g).symm
        (d.leviQuotConjEquiv D.FW D.FV g (QuotientGroup.mk p))) v
    rw [(d.leviQuotConjEquiv D.FW D.FV g).symm_apply_apply]
  have h4 := unitaryInd_isEquivalent_of_isEquivalent D.toIwasawaDecomp hσ_eq
  exact h1.trans (h4.trans (h3.trans h2.symm))

/-- **Conjugation invariance with arbitrary compact subgroup `D'.K`**: if `D'` has conjugated flags
`(D.FW.conj g_W, D.FV.conj g_V)`, any compact subgroup `D'.K` with `G = P' D'.K`, and `D'.σ`
equivalent to the transported representation, then `d.parInd D` is unitarily equivalent to
`d.parInd D'`. -/
theorem parInd_conj_of_K {d : GGPData F} (D D' : d.ParIndData) (g : ↥d.G)
    (hFW : (D.conj g).FW = D'.FW) (hFV : (D.conj g).FV = D'.FV)
    (hσ : (D.conj g).σ.IsEquivalent (hFW ▸ hFV ▸ D'.σ)) :
    (d.parInd D).IsEquivalent (d.parInd D') :=
  (d.parInd_conj D g).trans (d.parInd_isEquivalent_of_K hFW hFV hσ)

end GGPData

end Conjugation

/-! ## 6. Induction in stages and the orthogonal direct-summand corollary -/

section Stages

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

namespace GGPData

private theorem isOpenQuotientMap_mk' {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] :
    IsOpenQuotientMap (QuotientGroup.mk' N) :=
  ⟨QuotientGroup.mk_surjective, continuous_quotient_mk',
    fun s hs => QuotientGroup.isOpenMap_coe s hs⟩

/-- The parabolic subgroup `P/U_Q` inside the coarser Levi quotient `M_Q = Q/U_Q` attached to a
refinement `(FW, FV)` of `(QW, QV)`. -/
abbrev parabolicInLevi (FW QW : IsotropicFlag d.QW) (FV QV : IsotropicFlag d.QV) :
    Subgroup (d.LeviQuot QW QV) :=
  ((d.whittB FW FV).subgroupOf (d.whittB QW QV)).map
    (QuotientGroup.mk' ((d.whittU QW QV).subgroupOf (d.whittB QW QV)))

/-- The canonical projection `P/U_Q →* P/U_P` from the parabolic in the coarser Levi quotient to
the finer Levi quotient (well-defined because `U_Q ≤ U_P`). -/
def parabolicInLeviProj {FW QW : IsotropicFlag d.QW} {FV QV : IsotropicFlag d.QV}
    (hW : FW.Refines QW) (hV : FV.Refines QV) :
    ↥(d.parabolicInLevi FW QW FV QV) →* d.LeviQuot FW FV := by
  let P := d.whittB FW FV
  let Q := d.whittB QW QV
  let UQ := d.whittU QW QV
  let UP := d.whittU FW FV
  let hPQ : P ≤ Q := d.whittB_le_of_refines hW hV
  let hUQP : UQ ≤ UP := d.whittU_le_of_refines hW hV
  let hUQ_P : UQ ≤ P := hUQP.trans (d.whittU_le_whittB FW FV)
  let πQ : ↥Q →* d.LeviQuot QW QV := QuotientGroup.mk' (UQ.subgroupOf Q)
  let πP : ↥P →* ↥(d.parabolicInLevi FW QW FV QV) :=
    (πQ.comp (Subgroup.inclusion hPQ)).codRestrict _ fun p =>
      ⟨⟨p, hPQ p.property⟩, p.property, rfl⟩
  have hπP_surj : Function.Surjective πP := by
    rintro ⟨_, q, hqP, rfl⟩
    exact ⟨⟨q, hqP⟩, Subtype.ext rfl⟩
  have hwell : ∀ p₁ p₂ : ↥P, πP p₁ = πP p₂ →
      (QuotientGroup.mk p₁ : d.LeviQuot FW FV) = QuotientGroup.mk p₂ := fun p₁ p₂ h12 => by
    have hq : πQ ⟨p₁, hPQ p₁.property⟩ = πQ ⟨p₂, hPQ p₂.property⟩ := congrArg Subtype.val h12
    have h1 : πQ (⟨p₁, hPQ p₁.property⟩⁻¹ * ⟨p₂, hPQ p₂.property⟩) = 1 := by
      rw [map_mul, map_inv, hq, inv_mul_cancel]
    have hu : ((p₁⁻¹ * p₂ : ↥P) : ↥d.G) ∈ UQ := by
      have := (QuotientGroup.eq_one_iff _).1 h1
      simpa [Subgroup.mem_subgroupOf] using this
    exact QuotientGroup.eq.2 (hUQP hu)
  exact
    { toFun := fun m => QuotientGroup.mk (Function.surjInv hπP_surj m)
      map_one' := by
        have h1 : πP (Function.surjInv hπP_surj 1) = πP 1 := by
          rw [Function.surjInv_eq hπP_surj 1, map_one]
        exact (hwell _ 1 h1).trans (QuotientGroup.mk_one _)
      map_mul' := fun m₁ m₂ => by
        let p₁ := Function.surjInv hπP_surj m₁
        let p₂ := Function.surjInv hπP_surj m₂
        have h12 : πP (Function.surjInv hπP_surj (m₁ * m₂)) = πP (p₁ * p₂) := by
          rw [Function.surjInv_eq hπP_surj (m₁ * m₂), map_mul,
            Function.surjInv_eq hπP_surj m₁, Function.surjInv_eq hπP_surj m₂]
        exact (hwell _ _ h12).trans (QuotientGroup.mk_mul _ p₁ p₂) }

theorem parabolicInLeviProj_apply {FW QW : IsotropicFlag d.QW} {FV QV : IsotropicFlag d.QV}
    (hW : FW.Refines QW) (hV : FV.Refines QV) (p : ↥(d.whittB FW FV)) :
    d.parabolicInLeviProj hW hV
      ⟨QuotientGroup.mk ⟨p, d.whittB_le_of_refines hW hV p.property⟩,
        ⟨⟨p, d.whittB_le_of_refines hW hV p.property⟩, p.property, rfl⟩⟩ =
      QuotientGroup.mk p := by
  let P := d.whittB FW FV
  let Q := d.whittB QW QV
  let UQ := d.whittU QW QV
  let UP := d.whittU FW FV
  let hPQ : P ≤ Q := d.whittB_le_of_refines hW hV
  let hUQP : UQ ≤ UP := d.whittU_le_of_refines hW hV
  let πQ : ↥Q →* d.LeviQuot QW QV := QuotientGroup.mk' (UQ.subgroupOf Q)
  let πP : ↥P →* ↥(d.parabolicInLevi FW QW FV QV) :=
    (πQ.comp (Subgroup.inclusion hPQ)).codRestrict _ fun x =>
      ⟨⟨x, hPQ x.property⟩, x.property, rfl⟩
  have hπP_surj : Function.Surjective πP := by
    rintro ⟨_, q, hqP, rfl⟩; exact ⟨⟨q, hqP⟩, Subtype.ext rfl⟩
  let p' : ↥P := Function.surjInv hπP_surj (πP p)
  have h12 : πP p' = πP p := Function.surjInv_eq hπP_surj (πP p)
  have hq : πQ ⟨p', hPQ p'.property⟩ = πQ ⟨p, hPQ p.property⟩ := congrArg Subtype.val h12
  have h1 : πQ (⟨p', hPQ p'.property⟩⁻¹ * ⟨p, hPQ p.property⟩) = 1 := by
    rw [map_mul, map_inv, hq, inv_mul_cancel]
  have hu : ((p'⁻¹ * p : ↥P) : ↥d.G) ∈ UQ := by
    have := (QuotientGroup.eq_one_iff _).1 h1
    simpa [Subgroup.mem_subgroupOf] using this
  exact QuotientGroup.eq.2 (hUQP hu)

theorem continuous_parabolicInLeviProj {FW QW : IsotropicFlag d.QW} {FV QV : IsotropicFlag d.QV}
    (hW : FW.Refines QW) (hV : FV.Refines QV) :
    Continuous (d.parabolicInLeviProj hW hV) := by
  let P := d.whittB FW FV
  let Q := d.whittB QW QV
  let UQ := d.whittU QW QV
  let hPQ : P ≤ Q := d.whittB_le_of_refines hW hV
  let hUQ_P : UQ ≤ P := (d.whittU_le_of_refines hW hV).trans (d.whittU_le_whittB FW FV)
  let πQ : ↥Q →* d.LeviQuot QW QV := QuotientGroup.mk' (UQ.subgroupOf Q)
  have hπQ : IsOpenQuotientMap πQ := isOpenQuotientMap_mk' _
  have hker : ∀ q : ↥Q, πQ q = 1 ↔ (q : ↥d.G) ∈ UQ := fun q => QuotientGroup.eq_one_iff q
  have hπP := isOpenQuotientMap_restrict_of_ker_le hPQ hUQ_P hπQ hker
  refine hπP.isQuotientMap.continuous_iff.2 ?_
  change Continuous (d.parabolicInLeviProj hW hV ∘ fun p : ↥P =>
      (⟨πQ ⟨p, hPQ p.property⟩, ⟨⟨p, hPQ p.property⟩, p.property, rfl⟩⟩ :
        ↥(d.parabolicInLevi FW QW FV QV)))
  have hcomp : (d.parabolicInLeviProj hW hV ∘ fun p : ↥P =>
      (⟨πQ ⟨p, hPQ p.property⟩, ⟨⟨p, hPQ p.property⟩, p.property, rfl⟩⟩ :
        ↥(d.parabolicInLevi FW QW FV QV))) =
      QuotientGroup.mk' ((d.whittU FW FV).subgroupOf P) :=
    funext fun p => d.parabolicInLeviProj_apply hW hV p
  rw [hcomp]
  exact continuous_quotient_mk'

/-- The induced Iwasawa decomposition of `M_Q = Q/U_Q` with parabolic `P/U_Q` and compact subgroup
`π_Q(D.K ∩ Q)`. -/
abbrev leviIwasawaDecomp {d : GGPData F} (D : d.ParIndData) {QW : IsotropicFlag d.QW}
    {QV : IsotropicFlag d.QV} (hW : D.FW.Refines QW) (hV : D.FV.Refines QV) :
    IwasawaDecomp (d.LeviQuot QW QV) :=
  D.toIwasawaDecomp.quotientDecomp (d.isClosed_whittB QW QV)
    (d.whittB_le_of_refines hW hV)
    ((d.whittU_le_of_refines hW hV).trans (d.whittU_le_whittB D.FW D.FV))
    (isOpenQuotientMap_mk' ((d.whittU QW QV).subgroupOf (d.whittB QW QV)))
    (fun q => QuotientGroup.eq_one_iff q)

/-- Coarsen a `ParIndData` from `(D.FW, D.FV)` to `(QW, QV)` keeping `D.K` and replacing the
inducing representation by `τ` on `M_Q = Q/U_Q`. -/
def ParIndData.coarsen {d : GGPData F} (D : d.ParIndData) {QW : IsotropicFlag d.QW}
    {QV : IsotropicFlag d.QV} (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    (τ : UnitaryRep (d.LeviQuot QW QV)) : d.ParIndData where
  FW := QW
  FV := QV
  K := D.K
  isCompact_K := D.isCompact_K
  mul_eq g := let ⟨p, hp, k, hk, h⟩ := D.mul_eq g
    ⟨p, d.whittB_le_of_refines hW hV hp, k, hk, h⟩
  σ := τ

/-- **Induction in stages for `d.parInd` (canonical Levi quotient, arbitrary compact subgroups)**
(Beuzart-Plessis, Astérisque 418, §2.3, §7.4; Thesis §3.2, §9.3):
for `D : d.ParIndData` refining `(QW, QV)`, any Iwasawa decomposition `IM` of `M_Q = Q/U_Q` with
`IM.P = P/U_Q`, and any `DQ : d.ParIndData` on `(QW, QV)` whose inducing representation `DQ.σ` is
`unitaryInd IM (D.σ ∘ (P/U_Q → P/U_P))`, `d.parInd D` is unitarily equivalent to `d.parInd DQ`. -/
theorem parInd_stages_of_iwasawaDecomp {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    (IM : IwasawaDecomp (d.LeviQuot QW QV))
    (hIM : IM.P = d.parabolicInLevi D.FW QW D.FV QV)
    (DQ : d.ParIndData) (hDQW : DQ.FW = QW) (hDQV : DQ.FV = QV)
    (hDQσ : let proj : ↥IM.P →* d.LeviQuot D.FW D.FV :=
        (d.parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).toMonoidHom
      let hprojc : Continuous proj :=
        (d.continuous_parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).continuous
      (unitaryInd IM (D.σ.comap proj hprojc)).IsEquivalent (hDQW ▸ hDQV ▸ DQ.σ)) :
    (d.parInd D).IsEquivalent (d.parInd DQ) := by
  cases hDQW; cases hDQV
  let Q := d.whittB DQ.FW DQ.FV
  let UQ := d.whittU DQ.FW DQ.FV
  let hQc := d.isClosed_whittB DQ.FW DQ.FV
  let hUc := d.isClosed_whittU DQ.FW DQ.FV
  let hPQ := d.whittB_le_of_refines hW hV
  let hUQP := (d.whittU_le_of_refines hW hV).trans (d.whittU_le_whittB D.FW D.FV)
  let πQ : ↥Q →* d.LeviQuot DQ.FW DQ.FV := QuotientGroup.mk' (UQ.subgroupOf Q)
  have hπQ : IsOpenQuotientMap πQ := isOpenQuotientMap_mk' _
  have hker : ∀ q : ↥Q, πQ q = 1 ↔ (q : ↥d.G) ∈ UQ := fun q => QuotientGroup.eq_one_iff q
  let proj : ↥IM.P →* d.LeviQuot D.FW D.FV :=
    (d.parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).toMonoidHom
  have hprojc : Continuous proj :=
    (d.continuous_parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).continuous
  let σM : UnitaryRep ↥IM.P := D.σ.comap proj hprojc
  have hstages := unitaryInd_stages_of_iwasawaDecomp D.toIwasawaDecomp hQc hUc hPQ hUQP hπQ hker
    DQ.toIwasawaDecomp rfl IM hIM σM
  -- The pullback of `σM` to `D.P` agrees identically with `D.sigmaP`.
  let πP : ↥D.toIwasawaDecomp.P →* ↥IM.P :=
    (πQ.comp (Subgroup.inclusion hPQ)).codRestrict _ fun x =>
      hIM.symm ▸ ⟨⟨x, hPQ x.property⟩, x.property, rfl⟩
  have hπPc : Continuous πP :=
    (hπQ.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
  have hσP : D.sigmaP.IsEquivalent (σM.comap πP hπPc) :=
    ⟨LinearIsometryEquiv.refl ℂ D.σ.H, fun p v => by
      change D.σ.ρ (QuotientGroup.mk p) v = D.σ.ρ (proj (πP p)) v
      have hp : proj (πP p) = QuotientGroup.mk p := by
        change d.parabolicInLeviProj hW hV
          ⟨QuotientGroup.mk ⟨p, d.whittB_le_of_refines hW hV p.property⟩,
            ⟨⟨p, d.whittB_le_of_refines hW hV p.property⟩, p.property, rfl⟩⟩ = _
        exact d.parabolicInLeviProj_apply hW hV p
      rw [hp]; rfl⟩
  -- The pullback of `unitaryInd IM σM` to `DQ.P` is equivalent to `DQ.sigmaP`.
  let πQ' : ↥DQ.toIwasawaDecomp.P →* d.LeviQuot DQ.FW DQ.FV :=
    πQ.comp (subgroupEquivOfEqCME rfl).toMonoidHom
  have hπQ'c : Continuous πQ' := hπQ.continuous.comp (subgroupEquivOfEqCME rfl).continuous
  have hτQ : ((unitaryInd IM σM).comap πQ' hπQ'c).IsEquivalent DQ.sigmaP := by
    obtain ⟨U, hU⟩ := hDQσ
    exact ⟨U, fun q v => hU (QuotientGroup.mk q) v⟩
  exact (d.parInd_isEquivalent_unitaryInd D).trans
    ((unitaryInd_isEquivalent_of_isEquivalent D.toIwasawaDecomp hσP).trans
      (hstages.trans ((unitaryInd_isEquivalent_of_isEquivalent DQ.toIwasawaDecomp hτQ).trans
        (d.parInd_isEquivalent_unitaryInd DQ).symm)))

/-- **Induction in stages for `d.parInd` (canonical `leviIwasawaDecomp` form)**:
for flags `(D.FW, D.FV)` refining `(QW, QV)`, `d.parInd D` is unitarily equivalent to inducing from
`Q` to `G` the induced representation from `P/U_Q` to `M_Q = Q/U_Q` of `D.σ`. -/
theorem parInd_stages {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV) :
    let IM := d.leviIwasawaDecomp D hW hV
    let σM : UnitaryRep ↥IM.P :=
      D.σ.comap (d.parabolicInLeviProj hW hV) (d.continuous_parabolicInLeviProj hW hV)
    (d.parInd D).IsEquivalent (d.parInd (D.coarsen hW hV (unitaryInd IM σM))) := by
  intro IM σM
  exact d.parInd_stages_of_iwasawaDecomp D hW hV IM rfl
    (D.coarsen hW hV (unitaryInd IM σM)) rfl rfl (UnitaryRep.IsEquivalent.refl _)

/-- **Induction in stages for a Levi subgroup `L_Q ≤ Q` (unified over any local field)**:
given any closed Levi subgroup `L_Q ≤ Q` with topological group isomorphism `eL : ↥L_Q ≃ₜ* M_Q`
compatible with the quotient map `Q → M_Q`, and any Iwasawa decomposition `IL` of `L_Q` with
`IL.P = P ∩ L_Q`, `d.parInd D` is unitarily equivalent to inducing from `Q` to `G` the transport
along `eL⁻¹` of `unitaryInd IL (D.σ ∘ (P ∩ L_Q → P/U_P))`. -/
theorem parInd_stages_leviSubgroup {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    {LQ : Subgroup ↥d.G} (hLQc : IsClosed (LQ : Set ↥d.G)) (hLQ : LQ ≤ d.whittB QW QV)
    (eL : ↥LQ ≃ₜ* d.LeviQuot QW QV)
    (heL : ∀ m : ↥LQ, eL m = QuotientGroup.mk ⟨m, hLQ m.property⟩)
    (IL : IwasawaDecomp ↥LQ)
    (hIL : IL.P = (d.whittB D.FW D.FV).subgroupOf LQ) :
    let : LocallyCompactSpace ↥LQ := hLQc.locallyCompactSpace
    let : SecondCountableTopology ↥LQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let : (Measure.haar : Measure ↥LQ).IsMulRightInvariant :=
      Measure.isMulRightInvariant_of_modularCharacter_eq_one
        (Measure.haar : Measure ↥LQ) fun m => by
          rw [← eL.modularCharacter_apply m]
          exact d.modularCharacter_leviQuot_eq_one QW QV (eL m)
    let incP : ↥IL.P →* d.LeviQuot D.FW D.FV :=
      (QuotientGroup.mk' ((d.whittU D.FW D.FV).subgroupOf D.P)).comp
        { toFun := fun x => ⟨x.val.val, (SetLike.ext_iff.1 hIL x.val).1 x.property⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
    let hincPc : Continuous incP :=
      continuous_quotient_mk'.comp
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
    (d.parInd D).IsEquivalent
      (d.parInd (D.coarsen hW hV ((unitaryInd IL (D.σ.comap incP hincPc)).comapCME eL.symm))) := by
  intro _ _ _ incP hincPc
  have : LocallyCompactSpace ↥LQ := hLQc.locallyCompactSpace
  have : SecondCountableTopology ↥LQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : (Measure.haar : Measure ↥LQ).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_modularCharacter_eq_one
      (Measure.haar : Measure ↥LQ) fun m => by
        rw [← eL.modularCharacter_apply m]
        exact d.modularCharacter_leviQuot_eq_one QW QV (eL m)
  -- Push `IL` forward along `eL : ↥LQ ≃ₜ* d.LeviQuot QW QV` to get an Iwasawa decomp of `M_Q`.
  let IM : IwasawaDecomp (d.LeviQuot QW QV) := IL.map eL
  have hIM : IM.P = d.parabolicInLevi D.FW QW D.FV QV := by
    ext m
    simp only [IM, IwasawaDecomp.map, parabolicInLevi, Subgroup.mem_map, Subgroup.mem_subgroupOf,
      MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxP : (x : ↥d.G) ∈ D.P := (SetLike.ext_iff.1 hIL x).1 hx
      exact ⟨⟨x, hLQ x.property⟩, hxP, (heL x).symm⟩
    · rintro ⟨q, hqP, rfl⟩
      let x : ↥LQ := eL.symm (QuotientGroup.mk q)
      have hx_eq : QuotientGroup.mk ⟨x, hLQ x.property⟩ =
          (QuotientGroup.mk q : d.LeviQuot QW QV) := by
        rw [← heL x, eL.apply_symm_apply]
      have hu : ((⟨x, hLQ x.property⟩⁻¹ * q : ↥(d.whittB QW QV)) : ↥d.G) ∈
          d.whittU QW QV := by
        have := QuotientGroup.eq.1 hx_eq
        simpa [Subgroup.mem_subgroupOf] using this
      have hxP : (x : ↥d.G) ∈ D.P := by
        have hUQ_P : d.whittU QW QV ≤ D.P :=
          (d.whittU_le_of_refines hW hV).trans (d.whittU_le_whittB D.FW D.FV)
        have : (x : ↥d.G) = (q : ↥d.G) *
            (((⟨x, hLQ x.property⟩⁻¹ * q : ↥(d.whittB QW QV)) : ↥d.G))⁻¹ := by
          simp
        rw [this]
        exact D.P.mul_mem hqP (D.P.inv_mem (hUQ_P hu))
      exact ⟨x, (SetLike.ext_iff.1 hIL x).2 hxP, eL.apply_symm_apply _⟩
  let proj : ↥IM.P →* d.LeviQuot D.FW D.FV :=
    (d.parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).toMonoidHom
  have hprojc : Continuous proj :=
    (d.continuous_parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).continuous
  let σM : UnitaryRep ↥IM.P := D.σ.comap proj hprojc
  have htr : ((unitaryInd IM σM).comap eL.toMonoidHom eL.continuous).IsEquivalent
      (unitaryInd IL (D.σ.comap incP hincPc)) := by
    have h1 := unitaryInd_comapCME IL eL σM
    refine h1.trans (unitaryInd_isEquivalent_of_isEquivalent IL
      ⟨LinearIsometryEquiv.refl ℂ D.σ.H, fun x v => ?_⟩)
    change D.σ.ρ (proj (subgroupMapCME eL IL.P x)) v = D.σ.ρ (incP x) v
    have hxP : (x.val : ↥d.G) ∈ D.P := (SetLike.ext_iff.1 hIL x.val).1 x.property
    have hmk : (subgroupEquivOfEqCME hIM (subgroupMapCME eL IL.P x) :
        ↥(d.parabolicInLevi D.FW QW D.FV QV)) =
        ⟨QuotientGroup.mk ⟨x.val.val, d.whittB_le_of_refines hW hV hxP⟩,
          ⟨⟨x.val.val, d.whittB_le_of_refines hW hV hxP⟩, hxP, rfl⟩⟩ :=
      Subtype.ext (heL x.val)
    change D.σ.ρ (d.parabolicInLeviProj hW hV
      (subgroupEquivOfEqCME hIM (subgroupMapCME eL IL.P x))) v = _
    rw [hmk, d.parabolicInLeviProj_apply hW hV ⟨x.val.val, hxP⟩]
    rfl
  have hτ : (unitaryInd IM σM).IsEquivalent
      ((unitaryInd IL (D.σ.comap incP hincPc)).comapCME eL.symm) := by
    obtain ⟨U, hU⟩ := htr
    refine ⟨U, fun m v => ?_⟩
    have := hU (eL.symm m) v
    change U ((unitaryInd IM σM).ρ (eL (eL.symm m)) v) = _ at this
    rwa [eL.apply_symm_apply] at this
  exact d.parInd_stages_of_iwasawaDecomp D hW hV IM hIM
    (D.coarsen hW hV ((unitaryInd IL (D.σ.comap incP hincPc)).comapCME eL.symm)) rfl rfl hτ

/-- **Orthogonal direct summand via induction in stages**: if `(D.FW, D.FV)` refines `(QW, QV)` and
`σ_Q` (on `M_Q = Q/U_Q`) embeds isometrically and equivariantly into the intermediate induction
`unitaryInd IM (D.σ ∘ (P/U_Q → P/U_P))`, then `d.parInd DQ` embeds isometrically and
equivariantly into `d.parInd D` as an **orthogonal direct summand** (closed invariant range `W`,
invariant complement `Wᗮ`, and intertwining left-inverse `S†`). -/
theorem parInd_directSummand_of_isometry_stages {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    (IM : IwasawaDecomp (d.LeviQuot QW QV))
    (hIM : IM.P = d.parabolicInLevi D.FW QW D.FV QV)
    (DQ : d.ParIndData) (hDQW : DQ.FW = QW) (hDQV : DQ.FV = QV)
    (T : let proj : ↥IM.P →* d.LeviQuot D.FW D.FV :=
        (d.parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).toMonoidHom
      let hprojc : Continuous proj :=
        (d.continuous_parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).continuous
      DQ.σ.H →ₗᵢ[ℂ] (unitaryInd IM (D.σ.comap proj hprojc)).H)
    (hT : let proj : ↥IM.P →* d.LeviQuot D.FW D.FV :=
        (d.parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).toMonoidHom
      let hprojc : Continuous proj :=
        (d.continuous_parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).continuous
      ∀ (m : d.LeviQuot DQ.FW DQ.FV) (v : DQ.σ.H),
        T (DQ.σ.ρ m v) = (unitaryInd IM (D.σ.comap proj hprojc)).ρ (hDQW ▸ hDQV ▸ m) (T v)) :
    ∃ (S : (d.parInd DQ).H →ₗᵢ[ℂ] (d.parInd D).H),
      (∀ g v, S ((d.parInd DQ).ρ g v) = (d.parInd D).ρ g (S v)) ∧
      ∃ (W : Submodule ℂ (d.parInd D).H) (hWc : IsClosed (W : Set (d.parInd D).H))
        (hWi : ∀ g, ∀ v ∈ W, (d.parInd D).ρ g v ∈ W),
        (d.parInd DQ).IsEquivalent ((d.parInd D).subrep W hWc hWi) ∧
        IsCompl W Wᗮ ∧
        (∀ g, ∀ v ∈ Wᗮ, (d.parInd D).ρ g v ∈ Wᗮ) ∧
        ∃ L : (d.parInd D).H →L[ℂ] (d.parInd DQ).H,
          (∀ v, L (S v) = v) ∧ (∀ g v, L ((d.parInd D).ρ g v) = (d.parInd DQ).ρ g (L v)) := by
  cases hDQW; cases hDQV
  let proj : ↥IM.P →* d.LeviQuot D.FW D.FV :=
    (d.parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).toMonoidHom
  have hprojc : Continuous proj :=
    (d.continuous_parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).continuous
  let τM : UnitaryRep (d.LeviQuot DQ.FW DQ.FV) := unitaryInd IM (D.σ.comap proj hprojc)
  let DQ' : d.ParIndData := D.coarsen hW hV τM
  obtain ⟨S₁, hS₁⟩ := d.parInd_map_isometry (D := DQ) (D' := DQ') rfl rfl T
    (fun q v => hT (QuotientGroup.mk q) v)
  obtain ⟨e, he⟩ := (d.parInd_stages_of_iwasawaDecomp D hW hV IM hIM DQ' rfl rfl
    (UnitaryRep.IsEquivalent.refl _)).symm
  let S : (d.parInd DQ).H →ₗᵢ[ℂ] (d.parInd D).H := e.toLinearIsometry.comp S₁
  have hS : ∀ g v, S ((d.parInd DQ).ρ g v) = (d.parInd D).ρ g (S v) := fun g v => by
    change e (S₁ ((d.parInd DQ).ρ g v)) = (d.parInd D).ρ g (e (S₁ v))
    rw [hS₁ g v, he g (S₁ v)]
  exact ⟨S, hS, UnitaryRep.exists_directSummand_of_isometry S hS⟩

/-- **Orthogonal direct summand via induction in stages on a Levi subgroup `L_Q ≤ Q`**:
same as `parInd_directSummand_of_isometry_stages`, stated for an isometric intertwiner into
`unitaryInd IL (D.σ ∘ (P ∩ L_Q → P/U_P))` on a closed Levi complement `L_Q ≤ Q`. -/
theorem parInd_directSummand_of_isometry_stages_leviSubgroup {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    {LQ : Subgroup ↥d.G} (hLQc : IsClosed (LQ : Set ↥d.G)) (hLQ : LQ ≤ d.whittB QW QV)
    (eL : ↥LQ ≃ₜ* d.LeviQuot QW QV)
    (heL : ∀ m : ↥LQ, eL m = QuotientGroup.mk ⟨m, hLQ m.property⟩)
    (IL : IwasawaDecomp ↥LQ)
    (hIL : IL.P = (d.whittB D.FW D.FV).subgroupOf LQ)
    (DQ : d.ParIndData) (hDQW : DQ.FW = QW) (hDQV : DQ.FV = QV)
    (T : let : LocallyCompactSpace ↥LQ := hLQc.locallyCompactSpace
      let : SecondCountableTopology ↥LQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
      let : (Measure.haar : Measure ↥LQ).IsMulRightInvariant :=
        Measure.isMulRightInvariant_of_modularCharacter_eq_one
          (Measure.haar : Measure ↥LQ) fun m => by
            rw [← eL.modularCharacter_apply m]
            exact d.modularCharacter_leviQuot_eq_one QW QV (eL m)
      let incP : ↥IL.P →* d.LeviQuot D.FW D.FV :=
        (QuotientGroup.mk' ((d.whittU D.FW D.FV).subgroupOf D.P)).comp
          { toFun := fun x => ⟨x.val.val, (SetLike.ext_iff.1 hIL x.val).1 x.property⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
      let hincPc : Continuous incP :=
        continuous_quotient_mk'.comp
          ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
      DQ.σ.H →ₗᵢ[ℂ] (unitaryInd IL (D.σ.comap incP hincPc)).H)
    (hT : let : LocallyCompactSpace ↥LQ := hLQc.locallyCompactSpace
      let : SecondCountableTopology ↥LQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
      let : (Measure.haar : Measure ↥LQ).IsMulRightInvariant :=
        Measure.isMulRightInvariant_of_modularCharacter_eq_one
          (Measure.haar : Measure ↥LQ) fun m => by
            rw [← eL.modularCharacter_apply m]
            exact d.modularCharacter_leviQuot_eq_one QW QV (eL m)
      let incP : ↥IL.P →* d.LeviQuot D.FW D.FV :=
        (QuotientGroup.mk' ((d.whittU D.FW D.FV).subgroupOf D.P)).comp
          { toFun := fun x => ⟨x.val.val, (SetLike.ext_iff.1 hIL x.val).1 x.property⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
      let hincPc : Continuous incP :=
        continuous_quotient_mk'.comp
          ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
      ∀ (m : ↥LQ) (v : DQ.σ.H),
        T (DQ.σ.ρ (hDQW.symm ▸ hDQV.symm ▸ eL m) v) =
          (unitaryInd IL (D.σ.comap incP hincPc)).ρ m (T v)) :
    ∃ (S : (d.parInd DQ).H →ₗᵢ[ℂ] (d.parInd D).H),
      (∀ g v, S ((d.parInd DQ).ρ g v) = (d.parInd D).ρ g (S v)) ∧
      ∃ (W : Submodule ℂ (d.parInd D).H) (hWc : IsClosed (W : Set (d.parInd D).H))
        (hWi : ∀ g, ∀ v ∈ W, (d.parInd D).ρ g v ∈ W),
        (d.parInd DQ).IsEquivalent ((d.parInd D).subrep W hWc hWi) ∧
        IsCompl W Wᗮ ∧
        (∀ g, ∀ v ∈ Wᗮ, (d.parInd D).ρ g v ∈ Wᗮ) ∧
        ∃ L : (d.parInd D).H →L[ℂ] (d.parInd DQ).H,
          (∀ v, L (S v) = v) ∧
          (∀ g v, L ((d.parInd D).ρ g v) = (d.parInd DQ).ρ g (L v)) := by
  cases hDQW; cases hDQV
  have : LocallyCompactSpace ↥LQ := hLQc.locallyCompactSpace
  have : SecondCountableTopology ↥LQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : (Measure.haar : Measure ↥LQ).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_modularCharacter_eq_one
      (Measure.haar : Measure ↥LQ) fun m => by
        rw [← eL.modularCharacter_apply m]
        exact d.modularCharacter_leviQuot_eq_one DQ.FW DQ.FV (eL m)
  let incP : ↥IL.P →* d.LeviQuot D.FW D.FV :=
    (QuotientGroup.mk' ((d.whittU D.FW D.FV).subgroupOf D.P)).comp
      { toFun := fun x => ⟨x.val.val, (SetLike.ext_iff.1 hIL x.val).1 x.property⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
  have hincPc : Continuous incP :=
    continuous_quotient_mk'.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
  let τM : UnitaryRep (d.LeviQuot DQ.FW DQ.FV) :=
    (unitaryInd IL (D.σ.comap incP hincPc)).comapCME eL.symm
  let DQ' : d.ParIndData := D.coarsen hW hV τM
  obtain ⟨S₁, hS₁⟩ := d.parInd_map_isometry (D := DQ) (D' := DQ') rfl rfl T fun q v => by
    have := hT (eL.symm (QuotientGroup.mk q)) v
    change T (DQ.σ.ρ (eL (eL.symm (QuotientGroup.mk q))) v) = _ at this
    rwa [eL.apply_symm_apply] at this
  obtain ⟨e, he⟩ := (d.parInd_stages_leviSubgroup D hW hV hLQc hLQ eL heL IL hIL).symm
  let S : (d.parInd DQ).H →ₗᵢ[ℂ] (d.parInd D).H := e.toLinearIsometry.comp S₁
  have hS : ∀ g v, S ((d.parInd DQ).ρ g v) = (d.parInd D).ρ g (S v) := fun g v => by
    change e (S₁ ((d.parInd DQ).ρ g v)) = (d.parInd D).ρ g (e (S₁ v))
    rw [hS₁ g v, he g (S₁ v)]
  exact ⟨S, hS, UnitaryRep.exists_directSummand_of_isometry S hS⟩

end GGPData

end Stages

/-! ## 7. Convenience wrapper for `GGPData.IsLevi` (`p`-adic) -/

section PAdicIsLevi

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- Convenience specialization of `parInd_stages_leviSubgroup` to a Levi subgroup
`hL : d.IsLevi QW QV LQ` (`GGP/LeviSubgroup.lean`). -/
theorem GGPData.parInd_stages_of_isLevi {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    {LQ : Subgroup ↥d.G} (hL : d.IsLevi QW QV LQ)
    (IL : IwasawaDecomp ↥LQ) (hIL : IL.P = (d.whittB D.FW D.FV).subgroupOf LQ) :
    let : LocallyCompactSpace ↥LQ := hL.isClosed.locallyCompactSpace
    let : SecondCountableTopology ↥LQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let : (Measure.haar : Measure ↥LQ).IsMulRightInvariant :=
      Measure.isMulRightInvariant_of_modularCharacter_eq_one
        (Measure.haar : Measure ↥LQ) fun m => by
          rw [← hL.leviQuotContinuousMulEquiv.modularCharacter_apply m]
          exact d.modularCharacter_leviQuot_eq_one QW QV _
    let incP : ↥IL.P →* d.LeviQuot D.FW D.FV :=
      (QuotientGroup.mk' ((d.whittU D.FW D.FV).subgroupOf D.P)).comp
        { toFun := fun x => ⟨x.val.val, (SetLike.ext_iff.1 hIL x.val).1 x.property⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
    let hincPc : Continuous incP :=
      continuous_quotient_mk'.comp
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
    (d.parInd D).IsEquivalent
      (d.parInd (D.coarsen hW hV
        ((unitaryInd IL (D.σ.comap incP hincPc)).comapCME hL.leviQuotContinuousMulEquiv.symm))) :=
  d.parInd_stages_leviSubgroup D hW hV hL.isClosed hL.le hL.leviQuotContinuousMulEquiv
    (fun _ => rfl) IL hIL

end PAdicIsLevi

end GSpinGGP
