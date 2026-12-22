/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.FlagRefinement
import GSpinGGP.GGP.SpecialK
import GSpinGGP.GGP.SpecialLatticeMax
import GSpinGGP.HarmonicAnalysis.HarishChandraXi

/-!
# Iwasawa pairs for Levi subgroups of flag stabilizers

For a flag Levi datum `L : d.FlagLeviDatum` and full isotropic flags `FW0, FV0` with
`d.whittB FW0 FV0 ≤ L.P`, this file constructs an `IwasawaPair ↥L.M` with minimal parabolic
`IM.P = (d.whittB FW0 FV0).subgroupOf L.M` and compact open subgroup
`IM.K = (d.specialStab SW SV).subgroupOf L.M` for special lattices `SW, SV` adapted to `L`
(`GGPData.FlagLeviDatum.exists_iwasawaPair_of_le`).

## Main results

* `SpecialLattice.wtProj_mem_R`: if `S` is adapted to `(b, wt)`, then `S.R` is closed under
  every weight projection `wtProj b wt w`.
* `SpecialLattice.mem_latticeStab_levi_of_mul`: if `S` is adapted to `(b, wt)` (splitting `Fl`),
  `m ∈ flagLevi b wt`, `u ∈ flagUnip Fl`, and `m * u ∈ latticeStab Q S.R`, then
  `m ∈ latticeStab Q S.R`.
* `SpecialLattice.IsAdapted.of_refining`: transferring `IsAdapted` from a full refining flag
  splitting `(b', wt')` back to `(b, wt)`.
* `GGPData.FlagLeviDatum.mem_specialStab_of_mul`: `L.P ∩ specialStab SW SV` decomposes into
  `(L.M ∩ specialStab SW SV)(L.U ∩ specialStab SW SV)`.
* `GGPData.FlagLeviDatum.U_le_whittB_of_le`: `L.U ≤ d.whittB FW0 FV0` whenever
  `d.whittB FW0 FV0 ≤ L.P` for full flags `FW0, FV0`.
* `GGPData.FlagLeviDatum.exists_iwasawaPair_of_le`: combining `tits_iwasawa_specialStab` for the
  refined splitting (`GGP/FlagRefinement.lean`) with `U_le_whittB_of_le` and
  `mem_specialStab_of_mul` yields `L.M = (P₀ ∩ L.M)(K ∩ L.M)`.
-/

noncomputable section

open Module

namespace GSpinGGP

section LeviIwasawa

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- If `S : SpecialLattice Q` is adapted to `(b, wt)`, then `S.R` is closed under every weight
projection `wtProj b wt w`. -/
theorem SpecialLattice.wtProj_mem_R {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {Q : QuadraticForm F V} {ι : Type*} {b : Basis ι F V} {wt : ι → ℤ}
    {S : SpecialLattice Q} (hS : S.IsAdapted b wt) {x : V} (hx : x ∈ S.R) (w : ℤ) :
    wtProj b wt w x ∈ S.R := by
  obtain ⟨k, e, he, hR⟩ := S.exists_basis_R_eq hS
  choose we hwe using he
  rw [hR] at hx ⊢
  intro i
  have hproj_repr : e.repr (wtProj b wt w x) i = if we i = w then e.repr x i else 0 := by
    conv_lhs => rw [← e.sum_repr x]
    rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    simp_rw [map_smul, wtProj_apply_of_mem_wtSpan (hwe _) w]
    by_cases hw : we i = w
    · rw [ite_eq_left hw, Finset.sum_eq_single i]
      · rw [ite_eq_left hw, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · intro j _ hji
        split_ifs
        · rw [Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_right (Ne.symm hji),
            smul_zero]
        · rw [map_zero, smul_zero, Finsupp.zero_apply]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · rw [ite_eq_right hw]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · have hji : j ≠ i := fun h => hw (h ▸ hj)
        rw [Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_right (Ne.symm hji),
          smul_zero]
      · rw [map_zero, smul_zero, Finsupp.zero_apply]
  rw [hproj_repr]
  split_ifs
  · exact hx i
  · simp

/-- **Lattice compatibility for a single factor**: if `S` is adapted to `(b, wt)` (splitting `Fl`),
`k = m * u` with `m ∈ flagLevi b wt`, `u ∈ flagUnip Fl`, and `k ∈ latticeStab Q S.R`, then
`m ∈ latticeStab Q S.R`. -/
theorem SpecialLattice.mem_latticeStab_levi_of_mul {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] {Q : QuadraticForm F V} {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι]
    {b : Basis ι F V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt) {S : SpecialLattice Q}
    (hS : S.IsAdapted b wt) {m u : GSpin Q} (hm : m ∈ flagLevi (Q := Q) b wt)
    (hu : u ∈ flagUnip Fl) (hk : m * u ∈ latticeStab Q S.R) :
    m ∈ latticeStab Q S.R := by
  classical
  have hmaps : ∀ {m' u' : GSpin Q}, m' ∈ flagLevi (Q := Q) b wt → u' ∈ flagUnip Fl →
      (∀ x ∈ S.R, specP Q (m' * u') x ∈ S.R) → ∀ x ∈ S.R, specP Q m' x ∈ S.R := by
    intro m' u' hm' hu' hk' x hx
    rw [← sum_wtProj_eq_self (b := b) (wt := wt) x, map_sum]
    refine S.sum_mem_R _ fun w _ => ?_
    set xw := wtProj b wt w x
    have hxw_R : xw ∈ S.R := S.wtProj_mem_R hS hx w
    have hxw_wt : xw ∈ wtSpan b wt w :=
      isHomog_iff_mem_wtSpan.1 fun i hi => by rw [repr_wtProj, ite_eq_right hi]
    have hkxw_R : specP Q (m' * u') xw ∈ S.R := hk' xw hxw_R
    have hproj_eq : wtProj b wt w (specP Q (m' * u') xw) = specP Q m' xw := by
      have hdecomp : specP Q (m' * u') xw =
          specP Q m' xw + specP Q m' (specP Q u' xw - xw) := by
        rw [specP_mul_apply, map_sub]; abel
      rw [hdecomp, map_add]
      have hm_homog : specP Q m' xw ∈ wtSpan b wt w := by
        have hcomm := congr($(hm' w) xw)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
          wtProj_apply_of_mem_wtSpan hxw_wt w] at hcomm
        exact isHomog_iff_mem_wtSpan.1 ((isHomog_iff_wtProj _ w).2 hcomm.symm)
      have hhigh : specP Q m' (specP Q u' xw - xw) ∈ flagWt Fl (w + 1) := by
        have hxw_fil : xw ∈ flagWt Fl w := by
          rw [hs.mem_flagWt_iff]; intro i hi; exact isHomog_of_mem_wtSpan hxw_wt i (by omega)
        have hdiff := Fl.specP_sub_mem_flagWt (flagUnip_le_flagUnipSO Fl hu') w xw hxw_fil
        exact flagStab_mapsTo_flagWt (hs.flagLevi_le_flagStab hm') (w + 1) hdiff
      have hproj_high : wtProj b wt w (specP Q m' (specP Q u' xw - xw)) = 0 := by
        apply b.repr.injective; ext i
        rw [repr_wtProj, map_zero, Finsupp.zero_apply]
        split_ifs with hi
        · exact hs.repr_eq_zero (w + 1) _ hhigh i (by omega)
        · rfl
      rw [wtProj_apply_of_mem_wtSpan hm_homog w, ite_eq_left rfl, hproj_high, add_zero]
    rw [← hproj_eq]
    exact S.wtProj_mem_R hS hkxw_R w
  refine ⟨fun {x} hx => hmaps hm hu (fun y hy => hk.1 hy) x hx, ?_⟩
  have hconj : m * u⁻¹ * m⁻¹ ∈ flagUnip Fl :=
    flagUnip_conj (hs.flagLevi_le_flagStab hm) ((flagUnip Fl).inv_mem hu)
  have hinv_eq : (m * u)⁻¹ = m⁻¹ * (m * u⁻¹ * m⁻¹) := by group
  intro x hx
  refine hmaps ((flagLevi (Q := Q) b wt).inv_mem hm) hconj ?_ x hx
  intro y hy
  rw [← hinv_eq]
  exact hk.2 hy

/-- A special lattice adapted to a full refining flag splitting `(b', wt')` is also adapted to
the coarsened splitting `(b, wt)`. -/
theorem SpecialLattice.IsAdapted.of_refining {V : Type*} [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (hQ : IsNondeg Q) {F₀' : IsotropicFlag Q}
    {ι κ : Type*} [Fintype κ] {b : Basis ι F V} {wt : ι → ℤ}
    {b' : Basis κ F V} {wt' : κ → ℤ} (h₀' : F₀'.IsFull) (hs' : IsFlagSplitting F₀' b' wt')
    (hb'_wt : ∀ i, ∃ w, b' i ∈ wtSpan b wt w) (hb'_0 : ∀ i, wt' i = 0 → b' i ∈ wtSpan b wt 0)
    {S : SpecialLattice Q} (hS' : S.IsAdapted b' wt') :
    S.IsAdapted b wt := by
  have hwtSpan_le : ∀ w' : ℤ, ∃ w : ℤ, wtSpan b' wt' w' ≤ wtSpan b wt w := by
    intro w'
    by_cases hw0 : w' = 0
    · subst hw0
      refine ⟨0, Submodule.span_le.2 ?_⟩
      rintro _ ⟨i, hi, rfl⟩; exact hb'_0 i hi
    · by_cases hex : ∃ i, wt' i = w'
      · obtain ⟨i₀, hi₀⟩ := hex
        obtain ⟨w, hw⟩ := hb'_wt i₀
        refine ⟨w, Submodule.span_le.2 ?_⟩
        rintro _ ⟨i, hi, rfl⟩
        rw [hs'.eq_of_wt_eq_of_isFull hQ h₀' hw0 hi hi₀]
        exact hw
      · push Not at hex
        refine ⟨0, Submodule.span_le.2 ?_⟩
        rintro _ ⟨i, hi, rfl⟩; exact (hex i hi).elim
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · obtain ⟨w', hw'⟩ := hS'.1 i
    obtain ⟨w, hle⟩ := hwtSpan_le w'
    exact ⟨w, hle hw'⟩
  · obtain ⟨w', hw'⟩ := hS'.2.1 i
    obtain ⟨w, hle⟩ := hwtSpan_le w'
    exact ⟨w, hle hw'⟩
  · refine hS'.2.2.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨i, hi, rfl⟩; exact hb'_0 i hi

namespace GGPData

variable {d : GGPData F}

/-- **Lattice compatibility in `G`**: for `SW, SV` adapted to `L`, if
`k ∈ L.P ⊓ d.specialStab SW SV` is written as `k = m * u` (`m ∈ L.M`, `u ∈ L.U`), then
`m ∈ d.specialStab SW SV` and `u ∈ d.specialStab SW SV`. -/
theorem FlagLeviDatum.mem_specialStab_of_mul (L : d.FlagLeviDatum)
    {SW : SpecialLattice d.QW} {SV : SpecialLattice d.QV}
    (hW : SW.IsAdapted L.bW L.wtW) (hV : SV.IsAdapted L.bV L.wtV)
    {m u : ↥d.G} (hm : m ∈ L.M) (hu : u ∈ L.U) (hk : m * u ∈ d.specialStab SW SV) :
    m ∈ d.specialStab SW SV ∧ u ∈ d.specialStab SW SV := by
  have hk' := d.mem_specialStab.1 hk
  have hcm : d.hcG m = 1 := by
    have := hk'.1
    rw [map_mul, d.hcG_eq_one_of_mem_whittU hu, mul_one] at this
    exact this
  have hmW : d.fst m ∈ latticeStab d.QW SW.R :=
    SW.mem_latticeStab_levi_of_mul L.hsW hW hm.1 hu.1 (by simpa [map_mul] using hk'.2.1)
  have hmV : d.snd m ∈ latticeStab d.QV SV.R :=
    SV.mem_latticeStab_levi_of_mul L.hsV hV hm.2 hu.2 (by simpa [map_mul] using hk'.2.2)
  have hmK : m ∈ d.specialStab SW SV := d.mem_specialStab.2 ⟨hcm, hmW, hmV⟩
  have huK : u ∈ d.specialStab SW SV := by
    have := (d.specialStab SW SV).mul_mem ((d.specialStab SW SV).inv_mem hmK) hk
    rwa [inv_mul_cancel_left] at this
  exact ⟨hmK, huK⟩

/-- Given full isotropic flags `FW0, FV0` with `d.whittB FW0 FV0 ≤ L.P`, find full isotropic flags
`FW0', FV0'` with the same stabilizers whose steps include every step of `L.FW` and `L.FV`. -/
private theorem FlagLeviDatum.exists_refining_full_flags (L : d.FlagLeviDatum)
    {FW0 : IsotropicFlag d.QW} {FV0 : IsotropicFlag d.QV}
    (hW0 : FW0.IsFull) (hV0 : FV0.IsFull) (hP0 : d.whittB FW0 FV0 ≤ L.P) :
    ∃ (FW0' : IsotropicFlag d.QW) (FV0' : IsotropicFlag d.QV),
      FW0'.IsFull ∧ FV0'.IsFull ∧
      flagStab FW0' = flagStab FW0 ∧ flagStab FV0' = flagStab FV0 ∧
      (∀ k : Fin (L.FW.len + 1), ∃ j : Fin (FW0'.len + 1), L.FW.sub k = FW0'.sub j) ∧
      (∀ k : Fin (L.FV.len + 1), ∃ j : Fin (FV0'.len + 1), L.FV.sub k = FV0'.sub j) := by
  obtain ⟨τ, hτ1⟩ := NormedField.exists_one_lt_norm F
  have hτ0 : τ ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hτ1)
  have hτ_inj : Function.Injective fun a : ℤ => τ ^ a := by
    intro a b hab
    change τ ^ a = τ ^ b at hab
    have hnorm : ‖τ‖ ^ a = ‖τ‖ ^ b := by rw [← norm_zpow, ← norm_zpow, hab]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (zpow_lt_zpow_right₀ hτ1 hlt).ne hnorm
    · exact (zpow_lt_zpow_right₀ hτ1 hgt).ne' hnorm
  have hWsub : flagStab FW0 ≤ flagStab L.FW := fun g hg => by
    have hmem : d.pair (g, 1) ∈ d.whittB FW0 FV0 :=
      ⟨show d.fst (d.pair (g, 1)) ∈ flagStab FW0 by rw [d.fst_pair]; exact hg,
        show d.snd (d.pair (g, 1)) ∈ flagStab FV0 by
          rw [d.snd_pair]; exact (flagStab FV0).one_mem⟩
    have h1 : d.fst (d.pair (g, 1)) ∈ flagStab L.FW := (hP0 hmem).1
    rwa [d.fst_pair] at h1
  have hVsub : flagStab FV0 ≤ flagStab L.FV := fun g hg => by
    have hmem : d.pair (1, g) ∈ d.whittB FW0 FV0 :=
      ⟨show d.fst (d.pair (1, g)) ∈ flagStab FW0 by
          rw [d.fst_pair]; exact (flagStab FW0).one_mem,
        show d.snd (d.pair (1, g)) ∈ flagStab FV0 by rw [d.snd_pair]; exact hg⟩
    have h2 : d.snd (d.pair (1, g)) ∈ flagStab L.FV := (hP0 hmem).2
    rwa [d.snd_pair] at h2
  obtain ⟨FW0', hW0', hWstab, hWref⟩ :=
    exists_isFull_flagStab_eq_sub_mem d.nondeg hW0 hWsub hτ0 hτ_inj
  obtain ⟨FV0', hV0', hVstab, hVref⟩ :=
    exists_isFull_flagStab_eq_sub_mem d.nondeg_QV hV0 hVsub hτ0 hτ_inj
  exact ⟨FW0', FV0', hW0', hV0', hWstab, hVstab, hWref, hVref⟩

/-- **`L.U ≤ d.whittB FW0 FV0`** whenever `FW0, FV0` are full isotropic flags with
`d.whittB FW0 FV0 ≤ L.P`. -/
theorem FlagLeviDatum.U_le_whittB_of_le (L : d.FlagLeviDatum)
    {FW0 : IsotropicFlag d.QW} {FV0 : IsotropicFlag d.QV}
    (hW0 : FW0.IsFull) (hV0 : FV0.IsFull) (hP0 : d.whittB FW0 FV0 ≤ L.P) :
    L.U ≤ d.whittB FW0 FV0 := by
  obtain ⟨_, _, _, _, hWstab, hVstab, hWref, hVref⟩ := L.exists_refining_full_flags hW0 hV0 hP0
  intro u hu
  exact ⟨hWstab ▸ flagUnip_le_flagStab_of_sub_mem hWref hu.1,
    hVstab ▸ flagUnip_le_flagStab_of_sub_mem hVref hu.2⟩

/-- **Existence of an `IwasawaPair` for a flag Levi subgroup `L.M`** (Waldspurger 2003, §I.1,
p. 240: `M = (P₀ ∩ M)(M ∩ K_s)`): given full isotropic flags `FW0, FV0` with
`d.whittB FW0 FV0 ≤ L.P`, there exist special lattices `SW, SV` adapted to `L` and an
`IwasawaPair ↥L.M` with `IM.P = (d.whittB FW0 FV0).subgroupOf L.M` and
`IM.K = (d.specialStab SW SV).subgroupOf L.M`.

Proved from `tits_iwasawa_specialStab` via refined flag splittings
(`exists_flagSplitting_refining`), unipotent inclusion (`U_le_whittB_of_le`), and special-lattice
Levi compatibility (`mem_specialStab_of_mul`). -/
theorem FlagLeviDatum.exists_iwasawaPair_of_le (L : d.FlagLeviDatum)
    (FW0 : IsotropicFlag d.QW) (FV0 : IsotropicFlag d.QV)
    (hW0 : FW0.IsFull) (hV0 : FV0.IsFull) (hP0 : d.whittB FW0 FV0 ≤ L.P) :
    ∃ (SW : SpecialLattice d.QW) (SV : SpecialLattice d.QV)
      (_ : SW.IsAdapted L.bW L.wtW) (_ : SV.IsAdapted L.bV L.wtV)
      (IM : IwasawaPair ↥L.M),
      IM.P = (d.whittB FW0 FV0).subgroupOf L.M ∧
      IM.K = (d.specialStab SW SV).subgroupOf L.M := by
  obtain ⟨FW0', FV0', hW0', hV0', hWstab, hVstab, hWref, hVref⟩ :=
    L.exists_refining_full_flags hW0 hV0 hP0
  obtain ⟨κW, _, _, bW', wtW', hsW', hbW'_wt, hbW'_0⟩ :=
    exists_flagSplitting_refining d.nondeg L.hsW hW0' hWref
  obtain ⟨κV, _, _, bV', wtV', hsV', hbV'_wt, hbV'_0⟩ :=
    exists_flagSplitting_refining d.nondeg_QV L.hsV hV0' hVref
  let L0 : d.FlagLeviDatum :=
    { FW := FW0', FV := FV0', ιW := κW, ιV := κV,
      bW := bW', wtW := wtW', bV := bV', wtV := wtV', hsW := hsW', hsV := hsV' }
  obtain ⟨SW, hSW0⟩ := SpecialLattice.exists_isAdapted d.nondeg bW' wtW' hsW'.orth
  obtain ⟨SV, hSV0⟩ := SpecialLattice.exists_isAdapted d.nondeg_QV bV' wtV' hsV'.orth
  have hSW : SW.IsAdapted L.bW L.wtW :=
    hSW0.of_refining d.nondeg hW0' hsW' hbW'_wt hbW'_0
  have hSV : SV.IsAdapted L.bV L.wtV :=
    hSV0.of_refining d.nondeg_QV hV0' hsV' hbV'_wt hbV'_0
  have hP0_eq : L0.P = d.whittB FW0 FV0 := by
    ext g; simp only [FlagLeviDatum.P, L0, GGPData.whittB, Subgroup.mem_inf, Subgroup.mem_comap,
      hWstab, hVstab]
  obtain ⟨K_good, hK_eq⟩ := d.exists_goodK_eq_specialStab L0 SW SV hSW0 hSV0
  have hU_le : L.U ≤ d.whittB FW0 FV0 := L.U_le_whittB_of_le hW0 hV0 hP0
  let IM : IwasawaPair ↥L.M :=
    { P := (d.whittB FW0 FV0).subgroupOf L.M
      K := (d.specialStab SW SV).subgroupOf L.M
      isClosed_P := (d.isClosed_whittB FW0 FV0).preimage continuous_subtypeVal
      isOpen_K := (hK_eq ▸ K_good.isOpen).preimage continuous_subtypeVal
      isCompact_K := L.isLevi.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage
        (hK_eq ▸ K_good.isCompact)
      mul_eq := fun m => by
        obtain ⟨p0, hp0, k, hk, hmk⟩ :=
          tits_iwasawa_specialStab d L0 SW SV hSW0 hSV0 L0.P L0.mem_parabolics (m : ↥d.G)
        rw [hP0_eq] at hp0
        have hkP : k ∈ L.P := by
          have := L.P.mul_mem (L.P.inv_mem (hP0 hp0)) (L.isLevi.le m.property)
          rwa [hmk, inv_mul_cancel_left] at this
        obtain ⟨mk', hmk'M, uk', huk'U, hkinv⟩ :=
          L.isLevi.exists_mul (L.P.inv_mem hkP)
        have ⟨hmk'K, _⟩ := L.mem_specialStab_of_mul hSW hSV hmk'M huk'U
          (hkinv ▸ (d.specialStab SW SV).inv_mem hk)
        have hku : k = uk'⁻¹ * mk'⁻¹ := by
          calc k = (k⁻¹)⁻¹ := (inv_inv k).symm
            _ = (mk' * uk')⁻¹ := by rw [hkinv]
            _ = uk'⁻¹ * mk'⁻¹ := mul_inv_rev mk' uk'
        have hpM_mem_M : p0 * uk'⁻¹ ∈ L.M := by
          have : p0 * uk'⁻¹ = (m : ↥d.G) * mk' := by
            rw [hmk, hku, ← mul_assoc, mul_assoc (p0 * uk'⁻¹), inv_mul_cancel, mul_one]
          rw [this]
          exact L.M.mul_mem m.property hmk'M
        have hpM_mem_P0 : p0 * uk'⁻¹ ∈ d.whittB FW0 FV0 :=
          (d.whittB FW0 FV0).mul_mem hp0 (hU_le (L.U.inv_mem huk'U))
        refine ⟨⟨p0 * uk'⁻¹, hpM_mem_M⟩, hpM_mem_P0, ⟨mk'⁻¹, L.M.inv_mem hmk'M⟩,
          (d.specialStab SW SV).inv_mem hmk'K, Subtype.ext ?_⟩
        change (m : ↥d.G) = p0 * uk'⁻¹ * mk'⁻¹
        rw [hmk, hku, mul_assoc] }
  exact ⟨SW, SV, hSW, hSV, IM, rfl, rfl⟩

end GGPData

end LeviIwasawa

end GSpinGGP
