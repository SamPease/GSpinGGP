/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.XiLevi

/-!
# Conjugation by the closed positive chamber

Let `P` be a minimal parabolic subgroup of `G` with Levi subgroup `M`, `P̄ = M Ū` the opposite one, and `M^+ ⊆ M` the closed positive chamber of `P` (`FlagLeviDatum.InChamber`).

* `FlagLeviDatum.exists_nhds_conj_mem_of_mem_chamber`: `ū ↦ m⁻¹ ū m`, `m ∈ M^+`, is equicontinuous
  at `1` on `Ū(F)`.
* `FlagLeviDatum.InChamber.opp_inv`: `m ∈ M^+` if and only if `m⁻¹` lies in the chamber of `P̄`, so
  the same holds for `u ↦ m u m⁻¹` on the unipotent radical of `P`.
-/

noncomputable section

open MeasureTheory Topology Module Filter

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace FlagLeviDatum

variable (L : d.FlagLeviDatum)

/-- **Conjugation by the chamber is equicontinuous on the opposite unipotent radical**: for every
neighbourhood `V` of `1` there is a neighbourhood `V'` of `1` with `m⁻¹ (V' ∩ Ū) m ⊆ V` for all
`m ∈ M_min^+`. -/
theorem exists_nhds_conj_mem_of_mem_chamber (hW : L.FW.IsFull) (hV : L.FV.IsFull)
    {V : Set ↥d.G} (hV1 : V ∈ 𝓝 (1 : ↥d.G)) :
    ∃ V' ∈ 𝓝 (1 : ↥d.G), ∀ m : ↥L.M, L.InChamber m → ∀ u ∈ L.opp.U, u ∈ V' →
      (m : ↥d.G)⁻¹ * u * m ∈ V := by
  obtain ⟨n, bU, B, hB⟩ := L.exists_basis_adOppUnip_le hW hV
  obtain ⟨e, -, he0, hconj⟩ := L.opp.exists_homeomorph_lieUnip_conj
  obtain ⟨_, _, _, _, _⟩ := submodule_topology (d.lieUnip L.opp.FW L.opp.FV)
  have : IsModuleTopology F ↥(d.lieUnip L.opp.FW L.opp.FV) := submodule_isModuleTopology _
  let eN : ↥(d.lieUnip L.opp.FW L.opp.FV) ≃L[F] (Fin n → F) :=
    bU.equivFun.toContinuousLinearEquivOfIsModuleTopology
  -- a ball in `𝔲̄` mapped into `V`
  have h1 : Tendsto (fun x => (e (eN.symm x) : ↥d.G)) (𝓝 0) (𝓝 1) := by
    have h : Continuous fun x => (e (eN.symm x) : ↥d.G) :=
      continuous_subtypeVal.comp (e.continuous.comp eN.symm.continuous)
    exact h.tendsto' 0 1 (by rw [map_zero, he0])
  obtain ⟨R, hR, hRV⟩ := Metric.mem_nhds_iff.1 (h1 hV1)
  set B' : ℝ := max B 1
  have hB' : 0 < B' := zero_lt_one.trans_le (le_max_right _ _)
  -- the elements of `Ū` close to `1` have small logarithm
  have h2 : Tendsto (fun u : ↥L.opp.U => eN (e.symm u)) (𝓝 1) (𝓝 0) := by
    refine (eN.continuous.comp e.symm.continuous).tendsto' 1 0 ?_
    rw [Function.comp_apply, show (1 : ↥L.opp.U) = e 0 from Subtype.ext he0.symm,
      e.symm_apply_apply, map_zero]
  have h3 := h2 (Metric.ball_mem_nhds 0 (div_pos hR hB'))
  rw [Filter.mem_map, nhds_subtype_eq_comap] at h3
  obtain ⟨V', hV', hsub⟩ := Filter.mem_comap.1 h3
  refine ⟨V', hV', fun m hm u hu huV => ?_⟩
  set X := e.symm ⟨u, hu⟩
  have hX : ‖eN X‖ < R / B' := by simpa using hsub (a := ⟨u, hu⟩) huV
  set Y := L.opp.adUnipEquiv ⟨(m⁻¹ : ↥d.G), L.opp_M.symm ▸ L.M.inv_mem m.property⟩ X
  have hY : ‖eN Y‖ < R := calc
    ‖eN Y‖ ≤ B * ‖eN X‖ := (basisNorm_apply_le _ X).trans
        (mul_le_mul_of_nonneg_right (hB m hm) (norm_nonneg _))
    _ ≤ B' * ‖eN X‖ := by gcongr; exact le_max_left _ _
    _ < B' * (R / B') := by gcongr
    _ = R := by field_simp
  have key := hconj ⟨(m⁻¹ : ↥d.G), L.opp_M.symm ▸ L.M.inv_mem m.property⟩ X
  rw [inv_inv, show (e X : ↥d.G) = u from congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)] at key
  rw [key]
  have := hRV (show eN Y ∈ Metric.ball 0 R by simpa using hY)
  simpa using this

/-- The inverse of an element of the chamber of `P` lies in the chamber of the opposite parabolic
subgroup. -/
theorem InChamber.opp_inv {m : ↥L.M} (hm : L.InChamber m) :
    L.opp.InChamber ⟨(m : ↥d.G)⁻¹, L.opp_M.symm ▸ L.M.inv_mem m.property⟩ := by
  have key : ∀ {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      {Q : QuadraticForm F V} (hQ : IsNondeg Q) {Fl : IsotropicFlag Q} {ι : Type} [Fintype ι]
      {b : Basis ι F V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt)
      (g : ↥(flagLevi (Q := Q) b wt)) (hg : (g : GSpin Q)⁻¹ ∈ flagLevi (Q := Q) b (-wt)),
      InFactorChamber Fl g → InFactorChamber (hs.oppFlag hQ) ⟨_, hg⟩ := by
    classical
    intro V _ _ _ Q hQ Fl ι _ b wt hs g hg h
    have hdet : ∀ u : ℤ, wtDet (Q := Q) b (-wt) u ⟨_, hg⟩ = wtDet (Q := Q) b wt u g := by
      intro u
      have h1 : wtDet (Q := Q) b (-wt) u ⟨_, hg⟩ = wtDet (Q := Q) b wt (-u) g⁻¹ :=
        Units.ext (by rw [wtDet_apply, wtDet_apply, wtBlock_neg_wt]; rfl)
      rw [h1, map_inv, inv_eq_iff_mul_eq_one]
      refine Units.ext ?_
      rw [Units.val_mul, wtDet_apply, wtDet_apply, Units.val_one]
      rw [← wtBlock_neg_wt]
      exact det_wtBlock_neg_mul hQ hs g.property u
    refine ⟨fun i j hij => ?_, fun h0 i => ?_⟩
    · rw [hdet, hdet]; exact h.1 i j hij
    · rw [hdet]; exact h.2 (by rwa [wtSpan_neg] at h0) i
  exact ⟨key d.nondeg L.hsW ⟨d.fst m.val, m.property.1⟩ _ hm.1,
    key d.nondeg_QV L.hsV ⟨d.snd m.val, m.property.2⟩ _ hm.2⟩

end FlagLeviDatum

end GGPData

end GSpinGGP
