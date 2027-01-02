/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpinLipschitz
import GSpinGGP.Foundations.WittIndexBound
import GSpinGGP.GGP.GLLiftModulus
import GSpinGGP.GGP.LeviPresentation
import GSpinGGP.GGP.MirabolicTriple
import GSpinGGP.GGP.ParIndCompact
import GSpinGGP.GGP.TwistSlice

/-!
# Induction data aligned with a reduced Levi datum, and the twists in `(a_M^G)^*`

Let `L` be a reduced Levi datum with Levi subgroup `M` (`GGPData.ReducedLeviDatum`).

* `exists_aligned_reducedLeviDatum`: if `M` is a Levi subgroup of `P = P_{F_W} × P_{F_V}` and `σ` is
  a square-integrable representation of `M(F)`, then `i_P^G(σ) ≃ i_{P'}^G(σ')`, where `P'` is the
  parabolic subgroup of a reduced Levi datum `L'` with the same Levi subgroup, `P'` is given by the
  flags of `L'`, and `σ'` is square-integrable.  Two pairs of flags may have the same stabilizer.
* `charQuot_eq_one_of_isLeviEmbedding`: the unramified characters `e^{i⟨x, H_M(·)⟩}` of `M(F)`,
  `x ∈ (a_M^G)^*`, are trivial on the image of a Levi embedding `G̃(F) → P/U`, `G̃` the factor
  `GSpin(W̃) × GSpin(Ṽ)` of `M` (Thesis §9.3, after (9.3.3)).
* `isProperFlagPair_of_aMGDual_ne_bot`: if `(a_M^G)^* ≠ 0`, then `P ≠ G`.
* `isProperFlagPair_stepFlag`: the parabolic subgroup of the datum `(V, V₁)` with Levi factor
  `GL_{r+1} × GSpin(W) × GSpin(V)` is proper if `V₁` is not a hyperbolic plane.

**Three cases.**  `F` is `p`-adic, as in `ReducedLeviDatum`.  The statements over `ℝ` are the same,
with `a_M = Hom(X^*(M), ℝ)`, and so are the proofs of the last two.
-/

open MeasureTheory Topology Module

open scoped InnerProductSpace

noncomputable section

namespace GSpinGGP

/-! ## 1. A nonempty flag has a proper stabilizer, except in a hyperbolic plane -/

section Flag

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι]
  {b : Basis ι K V} {wt : ι → ℤ}

/-- If all weights of a splitting of a nonempty flag but one are positive, then `V` is a hyperbolic
plane. -/
private theorem IsFlagSplitting.isHypPlane_of_forall_pos (hQ : IsNondeg Q)
    (hs : IsFlagSplitting Fl b wt) (hlen : 0 < Fl.len) {k : ι} (hk : wt k = -Fl.len)
    (h : ∀ l, l ≠ k → 0 < wt l) : IsHypPlane Q := by
  classical
  have : FiniteDimensional K V := Module.Finite.of_basis b
  -- every weight `≠ wt k` is `len`, and the sum of the weights is `0`
  have h1 (l : ι) (hl : l ≠ k) : wt l = Fl.len := by
    obtain ⟨m, hm, -⟩ := exists_bform_ne_of_orth hQ hs.orth l
    have h2 := h l hl
    have h3 : m = k := by_contra fun h3 => by have := h m h3; omega
    rw [h3, hk] at hm
    omega
  have h2 : ∑ l ∈ Finset.univ.erase k, wt l = (Fintype.card ι - 1 : ℕ) * (Fl.len : ℤ) := by
    rw [Finset.sum_congr rfl fun l hl => h1 l (Finset.ne_of_mem_erase hl), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, nsmul_eq_mul]
  have h3 := hs.sum_wt
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), h2, hk] at h3
  have h4 : ((Fintype.card ι - 1 : ℕ) : ℤ) = 1 :=
    mul_right_cancel₀ (b := (Fl.len : ℤ)) (by exact_mod_cast hlen.ne') (by linarith)
  have hfin : finrank K V = 2 := by rw [finrank_eq_card_basis b]; omega
  -- the first member of the flag is an isotropic line
  have h5 : 0 < finrank K Fl.top := by
    refine Module.finrank_pos_iff_exists_ne_zero.2 ?_
    have h6 : Fl.sub 0 < Fl.top := Fl.strictMono (Fin.lt_def.2 (by simpa using hlen))
    rw [Fl.sub_zero] at h6
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h6.ne'
    exact ⟨⟨x, hx⟩, fun h => hx0 (congrArg Subtype.val h)⟩
  have h6 := LeviAux.finrank_le_wittIndex Q _ (Fl.isotropic (Fin.last _))
  have h7 := two_mul_wittIndex_le_finrank hQ
  exact ⟨hfin, hQ, by change 0 < finrank K (Fl.sub (Fin.last _)) at h5; omega⟩

/-- **The stabilizer of a nonempty isotropic flag is a proper subgroup of `GSpin(V)`**, unless `V`
is a hyperbolic plane: an Eichler transvection along a vector of lowest weight does not preserve
the largest member of the flag. -/
theorem IsFlagSplitting.flagStab_ne_top (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt)
    (hlen : 0 < Fl.len) (hV : ¬ IsHypPlane Q) : flagStab Fl ≠ ⊤ := by
  obtain ⟨j, hj⟩ := hs.exists_wt_eq (w := Fl.len) (by omega) le_rfl
  obtain ⟨k, hk, hjk⟩ := exists_bform_ne_of_orth hQ hs.orth j
  rw [hj] at hk
  obtain ⟨l, hlk, hl⟩ : ∃ l, l ≠ k ∧ wt l ≤ 0 := by
    by_contra! h
    exact hV (hs.isHypPlane_of_forall_pos hQ hlen hk h)
  have hkQ : Q (b k) = 0 := by
    exact (QuadraticMap.associated_eq_self_apply K Q _).symm.trans (hs.orth k k (by omega))
  have hkl : bform Q (b k) (b l) = 0 := hs.orth k l (by omega)
  intro htop
  have h1 : gspinTransvection hQ hkQ hkl ∈ flagStab Fl := htop ▸ Subgroup.mem_top _
  have h2 := flagStab_mapsTo_flagWt h1 1 (Fl.flagWt_anti (by omega) (hs.mem j))
  have h3 := hs.repr_eq_zero 1 _ h2 l (by omega)
  have hlj : j ≠ l := by rintro rfl; omega
  have h20 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  simp only [specP_gspinTransvection, map_sub, map_add, map_smul,
    Basis.repr_self, sub_apply, add_apply, smul_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hlj.symm, Finsupp.single_eq_of_ne hlk,
    smul_eq_mul, mul_zero, sub_zero, zero_add, mul_one] at h3
  exact mul_ne_zero h20 (by rwa [bform_comm]) h3

/-- If `m u` fixes the largest member of the flag pointwise, with `m` in the Levi subgroup and `u`
in the unipotent radical, then the determinants of `m` on the weight spaces of positive weight are
`1`. -/
theorem IsFlagSplitting.wtDet_eq_one_of_mul (hs : IsFlagSplitting Fl b wt)
    (m : ↥(flagLevi (Q := Q) b wt)) {u : GSpin Q} (hu : u ∈ flagUnip Fl)
    (hfix : ∀ z ∈ Fl.top, specP Q (m * u) z = z) {w : ℤ} (hw : 1 ≤ w) :
    wtDet (Q := Q) b wt w m = 1 := by
  rw [← inv_inj, inv_one, ← map_inv]
  refine Units.ext ?_
  rw [wtDet_apply, Units.val_one]
  have key : wtBlock b wt w (specP Q ((m⁻¹ : ↥(flagLevi (Q := Q) b wt)) : GSpin Q) : V →ₗ[K] V) =
      LinearMap.id := by
    refine b.ext fun j => ?_
    by_cases hj : wt j = w
    · -- `m⁻¹ b_j = u b_j ≡ b_j` modulo weights `> w`, and `m⁻¹ b_j` has weight `w`
      have hbj : b j ∈ flagWt Fl w := hj ▸ hs.mem j
      have h1 : specP Q ((m : GSpin Q)⁻¹) (b j) = specP Q u (b j) := by
        have h2 := hfix (b j) (Fl.flagWt_one ▸ Fl.flagWt_anti hw hbj)
        rw [← h2, ← specP_mul_apply, inv_mul_cancel_left, h2]
      have h2 : specP Q u (b j) - b j ∈ flagWt Fl (w + 1) :=
        Fl.specP_sub_mem_flagWt (flagUnip_le_flagUnipSO Fl hu) w _ hbj
      have h3 : wtProj b wt w (specP Q u (b j) - b j) = 0 := by
        refine b.repr.injective (Finsupp.ext fun i => ?_)
        rw [repr_wtProj, map_zero, zero_apply]
        split_ifs with hi
        exacts [hs.repr_eq_zero _ _ h2 i (by omega), rfl]
      have h4 : wtProj b wt w (b j) = b j := by rw [← hj, wtProj_basis, ite_eq_left rfl]
      rw [map_sub, sub_eq_zero, h4] at h3
      change wtProj b wt w (specP Q ((m : GSpin Q)⁻¹) (b j)) + (b j - wtProj b wt w (b j)) = b j
      rw [h1, h3, h4, sub_self, add_zero]
    · have h1 : wtProj b wt w (b j) = 0 := by
        refine b.repr.injective (Finsupp.ext fun i => ?_)
        rw [repr_wtProj, map_zero, zero_apply, Basis.repr_self]
        split_ifs with hi
        · exact Finsupp.single_eq_of_ne (by rintro rfl; exact hj hi)
        · rfl
      have h2 := LinearMap.congr_fun ((m⁻¹).2 w) (b j)
      change wtProj b wt w (specP Q _ (b j)) + (b j - wtProj b wt w (b j)) = b j
      have h3 : wtProj b wt w (specP Q _ (b j)) = specP Q _ (wtProj b wt w (b j)) := h2.symm
      rw [h3, h1, map_zero, sub_zero, zero_add]
  rw [key, LinearMap.det_id]

end Flag

namespace GGPData

/-- The stabilizer of `Z' ⊂ V₁` is a proper parabolic subgroup if `V₁` is not a hyperbolic
plane.

Three cases: the statement and the proof are the same over every local field. -/
theorem isProperFlagPair_stepFlag {F : Type} [NontriviallyNormedField F] [LocalField F]
    {d : GGPData F} (hd : ¬ IsHypPlane d.auxData.QV) :
    d.auxData.IsProperFlagPair (.bot _) d.isHypFrame_aux.stepFlag := fun h => by
  have hF := d.isHypFrame_aux
  have hQ := d.auxData.nondeg_QV
  obtain ⟨FL, hlen, htop, hs⟩ := hF.exists_flag_splitting hQ
  refine hs.flagStab_ne_top hQ (by omega) hd (eq_top_iff.2 fun g _ => ?_)
  have hg : d.auxData.pair (1, g) ∈ d.auxData.whittB (.bot _) hF.stepFlag := h ▸ trivial
  exact (mem_flagStab_iff_of_len_le_one (by omega) htop).2
    ((mem_flagStab_iff_of_len_le_one hF.stepFlag_len hF.stepFlag_top).1 hg.2)

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-! ## 2. The twists in `(a_M^G)^*` -/

namespace ReducedLeviDatum

/-- **If `(a_M^G)^* ≠ 0`, then `P ≠ G`.**  A nonempty flag does not suffice: the flags of a
hyperbolic plane have stabilizer `GSpin`, and the coordinates of `a_M` attached to them are central.

Three cases: `F` `p`-adic; the statement and the proof are the same over `ℝ`. -/
theorem isProperFlagPair_of_aMGDual_ne_bot (L : d.ReducedLeviDatum) (h : L.aMGDual ≠ ⊥) :
    d.IsProperFlagPair L.FW L.FV := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hx0
  have hcc : ¬ L.IsCentralCoord c := fun h' => hc (L.mem_aMGDual_iff.1 hx c h')
  intro htop
  rcases c with (i | _) | (i | _)
  · refine L.hsW.flagStab_ne_top d.nondeg (Nat.zero_lt_of_lt i.2) hcc (eq_top_iff.2 fun g _ => ?_)
    have h1 : d.pair (g, 1) ∈ d.whittB L.FW L.FV := htop ▸ Subgroup.mem_top _
    exact h1.1
  · exact hcc trivial
  · refine L.hsV.flagStab_ne_top d.nondeg_QV (Nat.zero_lt_of_lt i.2) hcc
      (eq_top_iff.2 fun g _ => ?_)
    have h1 : d.pair (1, g) ∈ d.whittB L.FW L.FV := htop ▸ Subgroup.mem_top _
    exact h1.2
  · exact hcc trivial

/-- `e^{i⟨x, H_M(·)⟩}`, `x ∈ (a_M^G)^*`, is trivial on the elements of `P` that fix the largest
members of the two flags pointwise. -/
private theorem charQuot_mk_eq_one (L : d.ReducedLeviDatum) {x : L.aMDual} (hx : x ∈ L.aMGDual)
    (p : ↥(d.whittB L.FW L.FV)) (hW : ∀ z ∈ L.FW.top, specP d.QW (d.fst p) z = z)
    (hV : ∀ z ∈ L.FV.top, specP d.QV (d.snd p) z = z) :
    L.charQuot L.isLevi x (QuotientGroup.mk p) = 1 := by
  rw [charQuot_mk, unitaryUnramChar_apply]
  set m := L.isLevi.proj p
  have hu := L.isLevi.inv_proj_mul_mem p
  have h1 : (p : ↥d.G) = m * ((m : ↥d.G)⁻¹ * p) := (mul_inv_cancel_left _ _).symm
  suffices h : L.dualPair x (L.HM m) = 0 by rw [h, Circle.exp_zero]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases c with (i | _) | (i | _)
  · have h2 : L.char (Sum.inl (Sum.inl i)) m = 1 :=
      L.hsW.wtDet_eq_one_of_mul ⟨d.fst m, m.2.1⟩ hu.1 (fun z hz => by
        change specP d.QW (d.fst m * d.fst _) z = z
        rw [← map_mul, ← h1, hW z hz]) (by omega)
    rw [HM, h2, Units.val_one, norm_one, Real.log_one, mul_zero]
  · rw [show x _ = 0 from L.mem_aMGDual_iff.1 hx (Sum.inl (Sum.inr _)) trivial, zero_mul]
  · have h2 : L.char (Sum.inr (Sum.inl i)) m = 1 :=
      L.hsV.wtDet_eq_one_of_mul ⟨d.snd m, m.2.2⟩ hu.2 (fun z hz => by
        change specP d.QV (d.snd m * d.snd _) z = z
        rw [← map_mul, ← h1, hV z hz]) (by omega)
    rw [HM, h2, Units.val_one, norm_one, Real.log_one, mul_zero]
  · rw [show x _ = 0 from L.mem_aMGDual_iff.1 hx (Sum.inr (Sum.inr _)) trivial, zero_mul]

/-- **The twists in `(a_M^G)^*` do not change the `G̃`-factor of `σ`**: the character
`e^{i⟨x, H_M(·)⟩}` of `M(F) ≅ P/U`, `x ∈ (a_M^G)^*`, is trivial on the image of a Levi embedding
`ι : G̃(F) → P/U` (Thesis §9.3, after (9.3.3)).  The elements of `ι(G̃(F))` act trivially on the
isotropic subspaces of the flags, so only the coordinates of `H_M` given by the similitude
characters can be nonzero, and these are central.

Three cases: `F` `p`-adic; the statement and the proof are the same over `ℝ`. -/
theorem charQuot_eq_one_of_isLeviEmbedding (L : d.ReducedLeviDatum) {d' : GGPData F}
    {ι : ↥d'.G →* d.LeviQuot L.FW L.FV} (hι : d.IsLeviEmbedding L.FW L.FV d' ι) {x : L.aMDual}
    (hx : x ∈ L.aMGDual) (g : ↥d'.G) : L.charQuot L.isLevi x (ι g) = 1 := by
  rcases hι with ⟨jW, jV, hjW, hjV, -, -, h⟩ | ⟨jW, jV, hjW, hjV, -, -, h⟩ <;>
  · obtain ⟨p, hp, hιg⟩ := h g
    rw [hιg]
    refine L.charQuot_mk_eq_one hx p (fun z hz => ?_) fun z hz => ?_ <;>
      rw [hp]
    · exact specP_map_apply_of_orth jW (by first | exact d'.nondeg | exact d'.nondeg_QV) _
        fun w => hjW w z hz
    · exact specP_map_apply_of_orth jV (by first | exact d'.nondeg | exact d'.nondeg_QV) _
        fun w => hjV w z hz

/-- The characters `χ_{i(ν + x)}` and `χ_{iν}` of `P/U` agree on the image of a Levi embedding, for
`x ∈ (a_M^G)^*`.

Three cases: `F` `p`-adic; the statement and the proof are the same over `ℝ`. -/
theorem charQuot_add_apply (L : d.ReducedLeviDatum) {d' : GGPData F} {FW : IsotropicFlag d.QW}
    {FV : IsotropicFlag d.QV} (hL : d.IsLevi FW FV L.M) (hFW : FW = L.FW) (hFV : FV = L.FV)
    (ν : L.aMDual) {x : L.aMDual} (hx : x ∈ L.aMGDual) {ι : ↥d'.G →* d.LeviQuot FW FV}
    (hι : d.IsLeviEmbedding FW FV d' ι) (g : ↥d'.G) :
    L.charQuot hL (ν + x) (ι g) = L.charQuot hL ν (ι g) := by
  subst hFW hFV
  have h2 := L.charQuot_eq_one_of_isLeviEmbedding hι hx g
  obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (ι g)
  rw [← hp, L.charQuot_mk] at h2 ⊢
  rw [L.charQuot_mk, L.unitaryUnramChar_apply, L.dualPair_add_left, Circle.exp_add,
    ← L.unitaryUnramChar_apply, ← L.unitaryUnramChar_apply, h2, mul_one]

end ReducedLeviDatum

/-! ## 3. Aligned data -/

/-- **The parabolic subgroups with Levi subgroup `M` come from reduced data**: if `L.M` is a Levi
subgroup of `P = P_{F_W} × P_{F_V}`, there is a reduced Levi datum with the same Levi subgroup whose
flags have the same stabilizer and unipotent radical as `(F_W, F_V)`. -/
theorem ReducedLeviDatum.exists_reducedLeviDatum_eq_of_isLevi (L : d.ReducedLeviDatum)
    {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV} (hL : d.IsLevi FW FV L.M) :
    ∃ L' : d.ReducedLeviDatum, L'.M = L.M ∧ L'.P = d.whittB FW FV ∧ L'.U = d.whittU FW FV := by
  have hτ : ∃ τ : F, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k) :=
    ⟨2, two_ne_zero, two_zpow_injective⟩
  obtain ⟨hWle, hVle⟩ := comap_fst_inf_comap_snd_le_iff.1 hL.le
  have hWmul : ∀ p ∈ flagStab FW, ∃ m ∈ flagLevi (Q := d.QW) L.bW L.wtW, ∃ u ∈ flagUnip FW,
      p = m * u := fun p hp => by
    obtain ⟨m, hm, u, hu, hmu⟩ := hL.exists_mul (p := d.pair (p, 1))
      ⟨by simpa [d.fst_pair] using hp, by simp [d.snd_pair]⟩
    refine ⟨d.fst m, hm.1, d.fst u, hu.1, ?_⟩
    have := congrArg d.fst hmu
    simpa [d.fst_pair, map_mul] using this
  have hVmul : ∀ p ∈ flagStab FV, ∃ m ∈ flagLevi (Q := d.QV) L.bV L.wtV, ∃ u ∈ flagUnip FV,
      p = m * u := fun p hp => by
    obtain ⟨m, hm, u, hu, hmu⟩ := hL.exists_mul (p := d.pair (1, p))
      ⟨by simp [d.fst_pair], by simpa [d.snd_pair] using hp⟩
    refine ⟨d.snd m, hm.2, d.snd u, hu.2, ?_⟩
    have := congrArg d.snd hmu
    simpa [d.snd_pair, map_mul] using this
  obtain ⟨wtW', hgW', hW1, hW2, hW0, hWstab, hWunip⟩ :=
    exists_isWtGrading_flagStab_eq_of_isLevi d.nondeg L.hsW L.reducedW hτ FW hWle hWmul
  obtain ⟨wtV', hgV', hV1, hV2, hV0, hVstab, hVunip⟩ :=
    exists_isWtGrading_flagStab_eq_of_isLevi d.nondeg_QV L.hsV L.reducedV hτ FV hVle hVmul
  refine ⟨.ofGrading L.bW wtW' hgW' L.bV wtV' hgV' (hW0 ▸ L.reducedW) (hV0 ▸ L.reducedV),
    ?_, ?_, ?_⟩
  · change d.flagLeviG L.bW wtW' L.bV wtV' = d.flagLeviG L.bW L.wtW L.bV L.wtV
    rw [flagLeviG, flagLeviG, flagLevi_eq_of_wtSpan_eq hW1 hW2, flagLevi_eq_of_wtSpan_eq hV1 hV2]
  · change d.whittB (hgW'.flag d.nondeg) (hgV'.flag d.nondeg_QV) = d.whittB FW FV
    rw [whittB, whittB, hWstab, hVstab]
  · change d.whittU (hgW'.flag d.nondeg) (hgV'.flag d.nondeg_QV) = d.whittU FW FV
    rw [whittU, whittU, hWunip, hVunip]

/-- `P'/U' ≅ P/U` if the pairs of flags have the same stabilizers and unipotent radicals. -/
private def leviQuotCongr {FW FW' : IsotropicFlag d.QW} {FV FV' : IsotropicFlag d.QV}
    (hP : d.whittB FW' FV' = d.whittB FW FV) (hU : d.whittU FW' FV' = d.whittU FW FV) :
    d.LeviQuot FW' FV' ≃ₜ* d.LeviQuot FW FV :=
  (subgroupEquivOfEqCME hP).quotientCongr _ _ <| by
    ext p
    rw [Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, hU]
    rfl

/-- The induction datum `D` for another pair of flags with the same stabilizer and unipotent
radical. -/
private def ParIndData.congrFlags (D : d.ParIndData) {FW' : IsotropicFlag d.QW}
    {FV' : IsotropicFlag d.QV} (hP : d.whittB FW' FV' = d.whittB D.FW D.FV)
    (hU : d.whittU FW' FV' = d.whittU D.FW D.FV) : d.ParIndData where
  FW := FW'
  FV := FV'
  K := D.K
  isCompact_K := D.isCompact_K
  mul_eq := hP ▸ D.mul_eq
  σ := D.σ.comapCME (leviQuotCongr hP hU)

private theorem ParIndData.isEquivalent_congrFlags (D : d.ParIndData) {FW' : IsotropicFlag d.QW}
    {FV' : IsotropicFlag d.QV} (hP : d.whittB FW' FV' = d.whittB D.FW D.FV)
    (hU : d.whittU FW' FV' = d.whittU D.FW D.FV) :
    (d.parInd D).IsEquivalent (d.parInd (D.congrFlags hP hU)) :=
  (unitaryInd_isEquivalent_of_P_eq (I := D.toIwasawaDecomp)
    (J := (D.congrFlags hP hU).toIwasawaDecomp) hP.symm D.sigmaP).trans
      (unitaryInd_isEquivalent_of_isEquivalent _ ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩)

/-- Transport of square-integrability modulo `A` along equalities of subgroups. -/
private theorem isSquareIntegrableMod_of_eq {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {M M' A A' : Subgroup G} (hM : M' = M) (hA : A' = A)
    [LocallyCompactSpace ↥M] [LocallyCompactSpace ↥M'] [(A.subgroupOf M).Normal]
    [(A'.subgroupOf M').Normal] {ω : UnitaryRep ↥M} {ω' : UnitaryRep ↥M'}
    (h : ω'.IsEquivalent (ω.comapCME (subgroupEquivOfEqCME hM)))
    (hω : IsSquareIntegrableMod (A.subgroupOf M) ω) :
    IsSquareIntegrableMod (A'.subgroupOf M') ω' := by
  subst hM hA
  exact (isSquareIntegrableMod_congr
    (h.trans ⟨LinearIsometryEquiv.refl ℂ ω.H, fun _ _ => rfl⟩)).2 hω

/-- **Aligning the flags of an induction datum with a reduced Levi datum**: if `L.M` is a Levi
subgroup of `P` and `σ` is square-integrable as a representation of `L.M`, then `i_P^G(σ)` is
equivalent to `i_{P'}^G(σ')` for the flags of a reduced Levi datum `L'` with `L'.M = L.M` and `σ'`
square-integrable.

Three cases: `F` `p`-adic; the statement is the same over `ℝ`, and the classification of flags used
(`exists_isWtGrading_flagStab_eq_of_isLevi`) holds over every field of characteristic `0`. -/
theorem exists_aligned_reducedLeviDatum (L : d.ReducedLeviDatum) (D : d.ParIndData)
    (hL : d.IsLevi D.FW D.FV L.M) (hsq : L.IsSquareIntegrable (D.leviRep hL)) :
    ∃ (L' : d.ReducedLeviDatum) (D' : d.ParIndData) (hL' : d.IsLevi D'.FW D'.FV L'.M),
      D'.FW = L'.FW ∧ D'.FV = L'.FV ∧ L'.M = L.M ∧ L'.IsSquareIntegrable (D'.leviRep hL') ∧
        (d.parInd D).IsEquivalent (d.parInd D') := by
  obtain ⟨L', hM, hP, hU⟩ := L.exists_reducedLeviDatum_eq_of_isLevi hL
  refine ⟨L', D.congrFlags hP hU, L'.isLevi, rfl, rfl, hM, ?_, D.isEquivalent_congrFlags hP hU⟩
  exact isSquareIntegrableMod_of_eq (ω := D.leviRep hL) hM (ReducedLeviDatum.AMF_eq_of_M_eq hM)
    ⟨LinearIsometryEquiv.refl ℂ D.σ.H, fun _ _ => rfl⟩ hsq

end GGPData

end GSpinGGP
