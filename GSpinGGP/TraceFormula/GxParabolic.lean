/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DiagNbhdProduct
import GSpinGGP.GGP.FlagBlock

/-!
# Parabolic subgroups of `G_x` through `G_x = G'_x × T_x × T_x`

Let `x ∈ GSpin(W)(F)` be semisimple, so that `W = W'_x ⊕ W''_x` (`W'_x = ker(P(x) − 1)`,
`W''_x = Im(P(x) − 1)`, orthogonal) and `V = V'_x ⊕ V''_x` with `V''_x = W''_x ⊆ W ⊆ V`.  A pair of
isotropic flags `(F_W, F_V)` whose stabilizer `P = whittB F_W F_V` contains `diag x` has
`x`-stable members, which split along these decompositions
(`Submodule.eq_inf_ker_sup_inf_range`).  The pieces give

* a flag pair `(F'_W, F'_V)` of the group `G'_x` of `restrictFix` (`gxFlagW'`, `gxFlagV'`: the
  members `F_W ∩ W'_x`, `F_V ∩ V'_x` without repetitions);
* the flag `F_W` itself, and a flag `F''_V` of `W` (`gxFlagT₂`: the members `F_V ∩ V''_x`, read in
  `W`), for the two factors `T_x`.

Through `centProd : G'_x × T_x × T_x → G_x`, `(P ∩ G_x)(F)` is the image of
`P'(F) × (T_x ∩ P_{F_W})(F) × (T_x ∩ P_{F''_V})(F)` (`centProd_mem_whittB_iff`), and the conditions
defining the unipotent radicals correspond in the same way (`fst_centProd_mem_flagUnipSO_iff`,
`snd_centProd_mem_flagUnipSO_iff`).  This is the decomposition of the parabolic subgroups of
`G_x = G'_x × G''_x` used in Beuzart-Plessis, Astérisque 418, §11.1, p. 234 ((11.1.1)), for `GSpin`.
-/

noncomputable section

open Module

namespace GSpinGGP

/-! ## 1. Fixed and moved spaces of a semisimple element -/

section Semisimple

variable {F : Type*} [NontriviallyNormedField F] [LocalField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {Q : QuadraticForm F V}

/-- `V = V'_y ⊕ V''_y` for semisimple `y`. -/
theorem isCompl_fixedSub_movedSub_of_isSS (y : GSpin Q)
    (hss : IsSS F ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) :
    IsCompl (fixedSub y) (movedSub y) := by
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).2
    (disjoint_iff.2 (fixedSub_inf_movedSub_of_isSS y hss))
  rw [fixedSub, movedSub, add_comm, LinearMap.finrank_range_add_finrank_ker]

/-- **A `y`-stable flag splits** along `V = V'_y ⊕ V''_y` (`y` semisimple). -/
theorem flag_sub_split (y : GSpin Q)
    (hss : IsSS F ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) {Fl : IsotropicFlag Q}
    (hy : y ∈ flagStab Fl) (i : Fin (Fl.len + 1)) :
    Fl.sub i = (Fl.sub i ⊓ fixedSub y) ⊔ (Fl.sub i ⊓ movedSub y) :=
  Submodule.eq_inf_ker_sup_inf_range (fixedSub_inf_movedSub_of_isSS y hss)
    (fun _ hz => sub_mem (flagStab_mapsTo hy i hz) hz)

omit [FiniteDimensional F V] in
/-- An element commuting with `y` preserves `V''_y`. -/
theorem specP_mem_movedSub_of_commute {y g : GSpin Q} (h : y * g = g * y) {v : V}
    (hv : v ∈ movedSub y) : specP Q g v ∈ movedSub y := by
  obtain ⟨w, rfl⟩ := hv
  refine ⟨specP Q g w, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_sub]
  rw [← specP_mul_apply, ← specP_mul_apply, h]

omit [FiniteDimensional F V] in
/-- `bform` vanishes between `V'_y` and `V''_y`, in `polar` form. -/
theorem polar_fixedSub_movedSub (y : GSpin Q) {u w : V} (hu : u ∈ fixedSub y)
    (hw : w ∈ movedSub y) : QuadraticMap.polar Q u w = 0 := by
  rw [polar_eq_two_mul_bform, fixedSub_orthogonal_movedSub y u hu w hw, mul_zero]

end Semisimple

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-! ## 2. The blocks of `centProd` -/

theorem range_fixIsoW : LinearMap.range (d.fixIsoW x).toLinearMap = fixedSub x := by
  ext w; exact (d.fixIsoW_range w).symm

theorem range_fixIsoV : LinearMap.range (d.fixIsoV hx).toLinearMap = fixedSub (d.incl x) := by
  ext w; exact (d.fixIsoV_range hx w).symm

/-- `V''_x ⊆ W ⊆ V`. -/
theorem movedSub_incl_le_range_inl :
    movedSub (d.incl x) ≤ LinearMap.range (QuadraticMap.Isometry.inl d.QW d.QZ).toLinearMap := by
  rintro _ ⟨⟨w, z⟩, rfl⟩
  refine ⟨specP d.QW x w - w, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, specP_incl_apply]
  change ((specP d.QW x w - w, 0) : d.V) = (specP d.QW x w, z) - (w, z)
  simp

variable {d}

/-- `P(ι g')` preserves `W'_x`. -/
theorem specP_fixMap_mem_fixedSub (g' : GSpin (d.restrictFix x hx).QW) {v : Fin d.m → F}
    (hv : v ∈ fixedSub x) :
    specP d.QW (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg g') v ∈ fixedSub x := by
  obtain ⟨w, rfl⟩ := (d.fixIsoW_range v).1 hv
  rw [specP_map_apply]; exact d.fixIsoW_mem x _

/-- `P(ι g')` is trivial on `W''_x`. -/
theorem specP_fixMap_of_mem_movedSub (g' : GSpin (d.restrictFix x hx).QW) {v : Fin d.m → F}
    (hv : v ∈ movedSub x) :
    specP d.QW (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg g') v = v :=
  specP_map_apply_of_orth _ _ _ fun w =>
    polar_fixedSub_movedSub x (d.fixIsoW_mem x w) hv

/-- `P(ι g')` preserves `V'_x`. -/
theorem specP_fixMapV_mem_fixedSub (g' : GSpin (d.restrictFix x hx).QV) {v : d.V}
    (hv : v ∈ fixedSub (d.incl x)) :
    specP d.QV (GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV g') v ∈
      fixedSub (d.incl x) := by
  obtain ⟨w, rfl⟩ := (d.fixIsoV_range hx v).1 hv
  rw [specP_map_apply]; exact (d.fixIsoV_range hx _).2 ⟨_, rfl⟩

/-- `P(ι g')` is trivial on `V''_x`. -/
theorem specP_fixMapV_of_mem_movedSub (g' : GSpin (d.restrictFix x hx).QV) {v : d.V}
    (hv : v ∈ movedSub (d.incl x)) :
    specP d.QV (GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV g') v = v :=
  specP_map_apply_of_orth _ _ _ fun w =>
    polar_fixedSub_movedSub (d.incl x) ((d.fixIsoV_range hx _).2 ⟨w, rfl⟩) hv

/-- `t ∈ T_x` is trivial on `W'_x`. -/
theorem specP_torus_of_mem_fixedSub {t : GSpin d.QW} (ht : t ∈ d.torusOf x) {v : Fin d.m → F}
    (hv : v ∈ fixedSub x) : specP d.QW t v = v :=
  ht.2 v hv

/-- `t ∈ T_x` preserves `W''_x`. -/
theorem specP_torus_mem_movedSub {t : GSpin d.QW} (ht : t ∈ d.torusOf x) {v : Fin d.m → F}
    (hv : v ∈ movedSub x) : specP d.QW t v ∈ movedSub x :=
  specP_mem_movedSub_of_commute (Subgroup.mem_centralizer_singleton_iff.1 ht.1).symm hv

include hx in
/-- `incl t` (`t ∈ T_x`) is trivial on `V'_x`. -/
theorem specP_incl_torus_of_mem_fixedSub {t : GSpin d.QW} (ht : t ∈ d.torusOf x) {v : d.V}
    (hv : v ∈ fixedSub (d.incl x)) : specP d.QV (d.incl t) v = v := by
  obtain ⟨w, rfl⟩ := (d.fixIsoV_range hx v).1 hv
  rw [fixIsoV_apply, specP_incl_apply, specP_torus_of_mem_fixedSub ht (d.fixIsoW_mem x w.1)]

/-- `incl t` (`t ∈ T_x`) preserves `V''_x`. -/
theorem specP_incl_torus_mem_movedSub {t : GSpin d.QW} (ht : t ∈ d.torusOf x) {v : d.V}
    (hv : v ∈ movedSub (d.incl x)) : specP d.QV (d.incl t) v ∈ movedSub (d.incl x) := by
  refine specP_mem_movedSub_of_commute ?_ hv
  rw [← map_mul, ← map_mul, (Subgroup.mem_centralizer_singleton_iff.1 ht.1)]

/-! ## 3. The flags of the factors -/

/-- **`F'_W`**: the members `F_W ∩ W'_x` (without repetitions), a flag of `W'_x`. -/
def gxFlagW' (FW : IsotropicFlag d.QW) : IsotropicFlag (d.restrictFix x hx).QW :=
  comapChainFlag (d.fixIsoW x) (d.fixIsoW_injective x) (Y := fun i => FW.sub i ⊓ fixedSub x)
    (show Monotone fun i => FW.sub i ⊓ fixedSub x from
      fun _ _ h => inf_le_inf_right _ (FW.strictMono.monotone h)) (by simp [FW.sub_zero])
    (show ∀ i, IsTotallyIsotropic d.QW (FW.sub i ⊓ fixedSub x) from
      fun i v hv => FW.isotropic i v hv.1)

/-- **`F'_V`**: the members `F_V ∩ V'_x` (without repetitions), a flag of `V'_x`. -/
def gxFlagV' (FV : IsotropicFlag d.QV) : IsotropicFlag (d.restrictFix x hx).QV :=
  comapChainFlag (d.fixIsoV hx) (isometry_injective _ (d.restrictFix x hx).nondeg_QV)
    (Y := fun i => FV.sub i ⊓ fixedSub (d.incl x))
    (show Monotone fun i => FV.sub i ⊓ fixedSub (d.incl x) from
      fun _ _ h => inf_le_inf_right _ (FV.strictMono.monotone h)) (by simp [FV.sub_zero])
    (show ∀ i, IsTotallyIsotropic d.QV (FV.sub i ⊓ fixedSub (d.incl x)) from
      fun i v hv => FV.isotropic i v hv.1)

variable {hx}

theorem inl_injective :
    Function.Injective (QuadraticMap.Isometry.inl d.QW d.QZ) := fun _ _ h =>
  (Prod.ext_iff.1 h).1

variable (x) in
/-- **`F''_V`**: the members `F_V ∩ V''_x` (without repetitions), read in `W ⊆ V`, a flag of
`W`; the second factor `T_x` acts on `V''_x ⊆ W` through `incl`. -/
def gxFlagT₂ (FV : IsotropicFlag d.QV) : IsotropicFlag d.QW :=
  comapChainFlag (QuadraticMap.Isometry.inl d.QW d.QZ) d.inl_injective
    (Y := fun i => FV.sub i ⊓ movedSub (d.incl x))
    (show Monotone fun i => FV.sub i ⊓ movedSub (d.incl x) from
      fun _ _ h => inf_le_inf_right _ (FV.strictMono.monotone h)) (by simp [FV.sub_zero])
    (show ∀ i, IsTotallyIsotropic d.QV (FV.sub i ⊓ movedSub (d.incl x)) from
      fun i v hv => FV.isotropic i v hv.1)

/-! ## 4. `P ∩ G_x` and the unipotent conditions through `centProd` -/

theorem fst_centProd (q : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    d.fst (d.centProd hx q) = GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg
      ((d.restrictFix x hx).fst q.1) * (q.2.1 : GSpin d.QW) := by
  rw [centProd_apply, map_mul, fst_fixEmbed, fst_pair]

theorem snd_centProd (q : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    d.snd (d.centProd hx q) = GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV
      ((d.restrictFix x hx).snd q.1) * d.incl (q.2.2 : GSpin d.QW) := by
  rw [centProd_apply, map_mul, snd_fixEmbed, snd_pair]

variable (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))

include hss in
theorem fst_centProd_mem_flagStab_iff {FW : IsotropicFlag d.QW} (hFW : x ∈ flagStab FW)
    (q : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    d.fst (d.centProd hx q) ∈ flagStab FW ↔
      (d.restrictFix x hx).fst q.1 ∈ flagStab (d.gxFlagW' hx FW) ∧
        (q.2.1 : GSpin d.QW) ∈ flagStab FW := by
  have hMN := isCompl_fixedSub_movedSub_of_isSS x hss
  have hsplit := flag_sub_split x hss hFW
  have hbM := fun v (hv : v ∈ fixedSub x) => specP_torus_of_mem_fixedSub q.2.1.2 hv
  have hbN := fun v (hv : v ∈ movedSub x) => specP_torus_mem_movedSub q.2.1.2 hv
  rw [fst_centProd, mul_mem_flagStab_iff_of_block hMN
      (fun v hv => specP_fixMap_mem_fixedSub hx _ hv)
      (fun v hv => specP_fixMap_of_mem_movedSub hx _ hv) hbM hbN hsplit,
    mem_flagStab_iff_of_fixes hMN hbM hbN hsplit, gxFlagW',
    mem_flagStab_comapChainFlag_iff _ _ _ _ (fun w => specP_map_apply _ _ _ w)
      (fun i => inf_le_right.trans (d.range_fixIsoW).ge)]

/-- `incl a` acts on `W ⊆ V` as `a` does, written through the embedding `inl : W → V`. -/
theorem specP_incl_inl' (a : GSpin d.QW) (w : Fin d.m → F) :
    specP d.QV (d.incl a) (QuadraticMap.Isometry.inl d.QW d.QZ w) =
      QuadraticMap.Isometry.inl d.QW d.QZ (specP d.QW a w) :=
  d.specP_incl_inl a w

theorem mem_flagStab_gxFlagV'_iff (FV : IsotropicFlag d.QV) (g : ↥(d.restrictFix x hx).G) :
    (d.restrictFix x hx).snd g ∈ flagStab (d.gxFlagV' hx FV) ↔
      ∀ i, ∀ v ∈ FV.sub i ⊓ fixedSub (d.incl x),
        specP d.QV (GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV
          ((d.restrictFix x hx).snd g)) v ∈ FV.sub i ⊓ fixedSub (d.incl x) :=
  mem_flagStab_comapChainFlag_iff _ _ _ _ (fun w => specP_map_apply _ _ _ w)
    (fun _ => inf_le_right.trans (d.range_fixIsoV hx).ge)

theorem mem_flagStab_gxFlagT₂_iff (FV : IsotropicFlag d.QV) (t : GSpin d.QW) :
    t ∈ flagStab (d.gxFlagT₂ x FV) ↔
      ∀ i, ∀ v ∈ FV.sub i ⊓ movedSub (d.incl x),
        specP d.QV (d.incl t) v ∈ FV.sub i ⊓ movedSub (d.incl x) :=
  mem_flagStab_comapChainFlag_iff _ _ _ _ (fun w => d.specP_incl_inl' t w)
    (fun _ => inf_le_right.trans d.movedSub_incl_le_range_inl)

include hss in
theorem snd_centProd_mem_flagStab_iff {FV : IsotropicFlag d.QV} (hFV : d.incl x ∈ flagStab FV)
    (q : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    d.snd (d.centProd hx q) ∈ flagStab FV ↔
      (d.restrictFix x hx).snd q.1 ∈ flagStab (d.gxFlagV' hx FV) ∧
        (q.2.2 : GSpin d.QW) ∈ flagStab (d.gxFlagT₂ x FV) := by
  have hss' := d.isSS_incl hss
  have hMN := isCompl_fixedSub_movedSub_of_isSS (d.incl x) hss'
  have hsplit := flag_sub_split (d.incl x) hss' hFV
  have hbM := fun v (hv : v ∈ fixedSub (d.incl x)) =>
    specP_incl_torus_of_mem_fixedSub hx q.2.2.2 hv
  have hbN := fun v (hv : v ∈ movedSub (d.incl x)) => specP_incl_torus_mem_movedSub q.2.2.2 hv
  rw [snd_centProd, mul_mem_flagStab_iff_of_block hMN
      (fun v hv => specP_fixMapV_mem_fixedSub hx _ hv)
      (fun v hv => specP_fixMapV_of_mem_movedSub hx _ hv) hbM hbN hsplit,
    mem_flagStab_gxFlagV'_iff, mem_flagStab_gxFlagT₂_iff]

include hss in
/-- **`P ∩ G_x` through `centProd`**: `centProd (g', t₁, t₂) ∈ P = P_{F_W} × P_{F_V}` iff
`g' ∈ P' = P_{F'_W} × P_{F'_V}`, `t₁ ∈ P_{F_W}` and `t₂ ∈ P_{F''_V}`. -/
theorem centProd_mem_whittB_iff {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hP : d.diag x ∈ d.whittB FW FV)
    (q : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    d.centProd hx q ∈ d.whittB FW FV ↔
      q.1 ∈ (d.restrictFix x hx).whittB (d.gxFlagW' hx FW) (d.gxFlagV' hx FV) ∧
        (q.2.1 : GSpin d.QW) ∈ flagStab FW ∧ (q.2.2 : GSpin d.QW) ∈ flagStab (d.gxFlagT₂ x FV) := by
  have hFW : x ∈ flagStab FW := hP.1
  have hFV : d.incl x ∈ flagStab FV := hP.2
  simp only [whittB, Subgroup.mem_inf, Subgroup.mem_comap]
  rw [fst_centProd_mem_flagStab_iff hss hFW, snd_centProd_mem_flagStab_iff hss hFV]
  tauto

include hss in
/-- The `W`-component of `centProd (g', t₁, t₂)` lies in `K^× · N_{F_W}` iff the `W`-component of
`g'` lies in `K^× · N_{F'_W}` and `t₁ ∈ K^× · N_{F_W}`. -/
theorem fst_centProd_mem_flagUnipSO_iff {FW : IsotropicFlag d.QW} (hFW : x ∈ flagStab FW)
    (q : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    d.fst (d.centProd hx q) ∈ flagUnipSO FW ↔
      (d.restrictFix x hx).fst q.1 ∈ flagUnipSO (d.gxFlagW' hx FW) ∧
        (q.2.1 : GSpin d.QW) ∈ flagUnipSO FW := by
  have hMN := isCompl_fixedSub_movedSub_of_isSS x hss
  have hsplit := flag_sub_split x hss hFW
  have horth := fixedSub_orthogonal_movedSub x
  have hbM := fun v (hv : v ∈ fixedSub x) => specP_torus_of_mem_fixedSub q.2.1.2 hv
  have hbN := fun v (hv : v ∈ movedSub x) => specP_torus_mem_movedSub q.2.1.2 hv
  rw [fst_centProd, mul_mem_flagUnipSO_iff_of_block hMN
      (fun v hv => specP_fixMap_mem_fixedSub hx _ hv)
      (fun v hv => specP_fixMap_of_mem_movedSub hx _ hv) hbM hbN horth hsplit,
    mem_flagUnipSO_iff_of_fixes hMN hbM hbN horth hsplit, gxFlagW',
    mem_flagUnipSO_comapChainFlag_iff _ _ _ _ (fun w => specP_map_apply _ _ _ w)
      (fun i => inf_le_right.trans (d.range_fixIsoW).ge), d.range_fixIsoW]

theorem mem_flagUnipSO_gxFlagV'_iff (FV : IsotropicFlag d.QV) (g : ↥(d.restrictFix x hx).G) :
    (d.restrictFix x hx).snd g ∈ flagUnipSO (d.gxFlagV' hx FV) ↔
      IsChainUnip (GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV
        ((d.restrictFix x hx).snd g)) (fixedSub (d.incl x))
        (fun i => FV.sub i ⊓ fixedSub (d.incl x)) :=
  (mem_flagUnipSO_comapChainFlag_iff _ _ _ _ (fun w => specP_map_apply _ _ _ w)
    (fun _ => inf_le_right.trans (d.range_fixIsoV hx).ge)).trans (by rw [d.range_fixIsoV hx])

theorem mem_flagUnipSO_gxFlagT₂_iff (FV : IsotropicFlag d.QV) (t : GSpin d.QW) :
    t ∈ flagUnipSO (d.gxFlagT₂ x FV) ↔
      IsChainUnip (d.incl t) (LinearMap.range (QuadraticMap.Isometry.inl d.QW d.QZ).toLinearMap)
        (fun i => FV.sub i ⊓ movedSub (d.incl x)) :=
  mem_flagUnipSO_comapChainFlag_iff _ _ _ _ (fun w => d.specP_incl_inl' t w)
    (fun _ => inf_le_right.trans d.movedSub_incl_le_range_inl)

include hss in
/-- The `V`-component of `centProd (g', t₁, t₂)` lies in `K^× · N_{F_V}` iff the `V`-component of
`g'` lies in `K^× · N_{F'_V}` and `t₂ ∈ K^× · N_{F''_V}`. -/
theorem snd_centProd_mem_flagUnipSO_iff {FV : IsotropicFlag d.QV}
    (hFV : d.incl x ∈ flagStab FV)
    (q : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    d.snd (d.centProd hx q) ∈ flagUnipSO FV ↔
      (d.restrictFix x hx).snd q.1 ∈ flagUnipSO (d.gxFlagV' hx FV) ∧
        (q.2.2 : GSpin d.QW) ∈ flagUnipSO (d.gxFlagT₂ x FV) := by
  have hss' := d.isSS_incl hss
  have hMN := isCompl_fixedSub_movedSub_of_isSS (d.incl x) hss'
  have hsplit := flag_sub_split (d.incl x) hss' hFV
  have horth := fixedSub_orthogonal_movedSub (d.incl x)
  have hbM := fun v (hv : v ∈ fixedSub (d.incl x)) =>
    specP_incl_torus_of_mem_fixedSub hx q.2.2.2 hv
  have hbN := fun v (hv : v ∈ movedSub (d.incl x)) => specP_incl_torus_mem_movedSub q.2.2.2 hv
  rw [snd_centProd, mul_mem_flagUnipSO_iff_of_block hMN
      (fun v hv => specP_fixMapV_mem_fixedSub hx _ hv)
      (fun v hv => specP_fixMapV_of_mem_movedSub hx _ hv) hbM hbN horth hsplit,
    mem_flagUnipSO_gxFlagV'_iff, mem_flagUnipSO_gxFlagT₂_iff,
    isChainUnip_iff_of_fixes hMN hbM horth (fun _ => inf_le_right)
      d.movedSub_incl_le_range_inl]

end GGPData

end GSpinGGP
