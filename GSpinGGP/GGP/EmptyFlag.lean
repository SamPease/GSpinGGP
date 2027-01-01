/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.WeightVM
import GSpinGGP.TraceFormula.Lie

/-!
# The parabolic subgroup of the empty flags

For isotropic flags `F_W`, `F_V` of length `0` the stabilizer `P = whittB F_W F_V` is
`G = GSpin(W) × GSpin(V)` and its unipotent radical `U = whittU F_W F_V` is trivial.  So `G` is a
Levi subgroup of `P`, and `G(F) ≃ P/U`.

* `IsotropicFlag.len_eq_zero_iff`: a flag has length `0` iff its largest subspace is `0`.
* `GGPData.whittB_of_len_eq_zero`, `GGPData.whittU_of_len_eq_zero`: `P = G` and `U = 1`.
* `GGPData.isLevi_top_of_len_eq_zero`: `G` is a Levi subgroup of `P`.
* `GGPData.emptyFlagEquivOfLenZero`: `G(F) ≃ₜ* P/U`.
* `GGPData.ReducedLeviDatum.specP_snd_eq_one`: `A_M(F)` acts trivially on `V` if `F_V` is empty.

**Three cases.**  The statements hold over every local field, except the last, which is about
`ReducedLeviDatum`, defined for `F` non-archimedean.
-/

noncomputable section

open Topology

namespace GSpinGGP

section Flag

variable {F : Type*} [Field F] [Invertible (2 : F)]

omit [Invertible (2 : F)] in
/-- An isotropic flag has length `0` if and only if its largest subspace is `0`. -/
theorem IsotropicFlag.len_eq_zero_iff {V : Type*} [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (Fl : IsotropicFlag Q) : Fl.len = 0 ↔ Fl.top = ⊥ := by
  rw [← Fl.sub_zero, IsotropicFlag.top, Fl.strictMono.injective.eq_iff, Fin.ext_iff]
  rfl

/-- For any isotropic flag of length `0`, `Fl.top = ⊥`. -/
theorem flag_top_eq_bot_of_len_eq_zero {V : Type*} [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (Fl : IsotropicFlag Q) (h0 : Fl.len = 0) : Fl.top = ⊥ :=
  Fl.len_eq_zero_iff.1 h0

/-- For any isotropic flag of length `0`, its unipotent radical is trivial (`⊥`). -/
theorem flagUnip_of_len_eq_zero {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] {Q : QuadraticForm F V} (hQ : IsNondeg Q)
    (Fl : IsotropicFlag Q) (h0 : Fl.len = 0) : flagUnip Fl = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨-, -, h2, h3⟩
  have htop : Fl.top = ⊥ := flag_top_eq_bot_of_len_eq_zero Fl h0
  have hP : specP Q g = 1 := by
    refine LinearEquiv.ext fun v => ?_
    have hv : v ∈ (bform Q).orthogonal Fl.top := fun n hn => by
      rw [htop] at hn
      rw [show n = 0 from (Submodule.mem_bot F).1 hn]
      exact LinearMap.BilinForm.zero_left _
    have := h2 v hv
    rw [htop, Submodule.mem_bot, sub_eq_zero] at this
    simpa using this
  obtain ⟨c, hc⟩ : g ∈ (scalarGSpin Q).range := by rw [← ker_specP hQ]; exact hP
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply Units.ext
  have := HypVAux.eq_one_of_scalar_of_isNilpotent (Q := Q)
    (x := ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ⟨c, by rw [← hc]; rfl⟩ h3
  simpa using this

end Flag

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-- For empty flags (arbitrary `FW`, `FV` with `len = 0`), `P = G`. -/
theorem whittB_of_len_eq_zero (d : GGPData F) (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (hW : FW.len = 0) (hV : FV.len = 0) : d.whittB FW FV = ⊤ := by
  rw [GGPData.whittB, flagStab_eq_top_of_len_eq_zero FW hW,
    flagStab_eq_top_of_len_eq_zero FV hV, Subgroup.comap_top, Subgroup.comap_top, inf_top_eq]

/-- For empty flags (arbitrary `FW`, `FV` with `len = 0`), `U = ⊥`. -/
theorem whittU_of_len_eq_zero (d : GGPData F) (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (hW : FW.len = 0) (hV : FV.len = 0) : d.whittU FW FV = ⊥ := by
  rw [eq_bot_iff]
  rintro u ⟨hWu, hVu⟩
  have h1 : d.fst u = 1 := by
    have : d.fst u ∈ flagUnip FW := hWu
    rwa [flagUnip_of_len_eq_zero d.nondeg FW hW, Subgroup.mem_bot] at this
  have h2 : d.snd u = 1 := by
    have : d.snd u ∈ flagUnip FV := hVu
    rwa [flagUnip_of_len_eq_zero d.nondeg_QV FV hV, Subgroup.mem_bot] at this
  rw [Subgroup.mem_bot, ← d.pair_fst_snd u, h1, h2]
  exact map_one d.pair

/-- For empty flags (`len = 0`), `G` itself is a Levi subgroup of `P = G`. -/
theorem isLevi_top_of_len_eq_zero (d : GGPData F) (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) (hW : FW.len = 0) (hV : FV.len = 0) : d.IsLevi FW FV ⊤ where
  isClosed := isClosed_univ
  le := (d.whittB_of_len_eq_zero FW FV hW hV).ge
  isComplement' := by
    rw [Subgroup.top_subgroupOf, d.whittU_of_len_eq_zero FW FV hW hV, Subgroup.bot_subgroupOf]
    exact Subgroup.isComplement'_top_bot

/-- `G(F) ≃ₜ* P/U` for any pair of empty flags (`len = 0`). -/
def emptyFlagEquivOfLenZero (d : GGPData F) (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (hW : FW.len = 0) (hV : FV.len = 0) : ↥d.G ≃ₜ* d.LeviQuot FW FV :=
  Subgroup.topContinuousMulEquiv.symm.trans
    (d.isLevi_top_of_len_eq_zero FW FV hW hV).leviQuotContinuousMulEquiv

theorem emptyFlagEquivOfLenZero_apply (d : GGPData F) (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) (hW : FW.len = 0) (hV : FV.len = 0) (g : ↥d.G) :
    d.emptyFlagEquivOfLenZero FW FV hW hV g =
      QuotientGroup.mk ⟨g, (d.whittB_of_len_eq_zero FW FV hW hV).ge (Subgroup.mem_top g)⟩ := rfl

/-- If the flag of `V` is empty, `A_M(F)` acts trivially on `V`. -/
theorem ReducedLeviDatum.specP_snd_eq_one {F : Type} [NontriviallyNormedField F] [PAdicField F]
    {d : GGPData F} (L : d.ReducedLeviDatum) (hV : L.FV.len = 0) {a : ↥d.G} (ha : a ∈ L.AMF) :
    specP d.QV (d.snd a) = 1 := by
  obtain ⟨t, ht0, ht⟩ := (L.mem_AMF_iff.1 ha).2
  exact LinearEquiv.toLinearMap_injective <| L.bV.ext fun j => (ht j).trans <| by
    rw [L.wtV_eq_zero hV, ht0, one_smul]; rfl

end GGPData

end GSpinGGP
