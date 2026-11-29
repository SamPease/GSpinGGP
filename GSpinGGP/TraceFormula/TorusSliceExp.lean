/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.MeasTorusConj
import GSpinGGP.TraceFormula.LogAG
import GSpinGGP.TraceFormula.TorusDescent
import GSpinGGP.TraceFormula.OrbitSpecUnique

/-!
# `exp` on `𝔱⁰(F)` near conjugates of `0`: the conditions and supports of the torus integrals

For a torus `T = T_x` of `Γ(G,H)` and `X ∈ 𝔱⁰(F)` conjugate to a small element, this file compares
the two integrands of (12.1.10) torus by torus (Thesis Prop 12.1.1(iv)) at `t = e^X`:

* `exists_nhds_commute_expA_conj_iff`: an element commutes with `e^X` iff it commutes with `X`, for
  `X = u Y u⁻¹` with `Y` in a fixed neighbourhood of `0`;
* `exists_nhds_fixedSub_eq_ker_adV`: `W'_{e^X} = ker X`;
* `exists_nhds_isGammaElt_expA_iff`: `e^X ∈ T_♮` (i.e. `e^X ∈ Γ(G,H)` and `T_{e^X} = T`) iff
  `X ∈ 𝔱⁰_♮` (`IsGammaEltLie`), and its `G(F)`-conjugation form
  `exists_nhds_isGammaElt_expA_iff_of_diagLie_conj`;
* `exists_nhds_exists_mem_lieTorus_of_diag_mem_AG_mul`:
  `T(F) ∩ A_G(F)·exp(ω) = A_{G,H}(F)·exp(ω ∩ 𝔱⁰(F))` on elements conjugate to small elements (no hyperbolic planes), the support statement for the
  integrand of `m_{geom,s}`.

The coset representatives of `∫_{T(F)/A_{G,H}(F)}` are handled by
`gammaIntegrand_out_mk_of_mem_QC` (`TraceFormula/TorusDescent.lean`).
-/

noncomputable section

open MeasureTheory Topology Filter CliffordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- `a` commutes with `u b u⁻¹` iff `u⁻¹ a u` commutes with `b`. -/
theorem commute_units_conj_iff {M : Type*} [Monoid M] (u : Mˣ) (a b : M) :
    Commute a ((u : M) * b * ((u⁻¹ : Mˣ) : M)) ↔ Commute (((u⁻¹ : Mˣ) : M) * a * u) b := by
  constructor
  · intro h
    have e := congrArg (fun z => ((u⁻¹ : Mˣ) : M) * z * u) h.eq
    simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] at e
    change _ = _
    simpa only [mul_assoc] using e
  · intro h
    have e := congrArg (fun z => (u : M) * z * ((u⁻¹ : Mˣ) : M)) h.eq
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] at e
    change _ = _
    simpa only [mul_assoc] using e

section Algebra

variable (F) {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
  [TopologicalSpace A] [IsModuleTopology F A]

/-- **The centralizer of `e^X` is that of `X` for `X` conjugate to a small element**: there is a
neighbourhood `U` of `0` such that for `X = u Y u⁻¹`, `Y ∈ U`, an element commutes with `e^X` iff
it commutes with `X` (`exists_nhds_commute_of_commute_expA`, transported by `expA_units_conj`). -/
theorem exists_nhds_commute_expA_conj_iff :
    ∃ U ∈ 𝓝 (0 : A), ∀ (u : Aˣ), ∀ Y ∈ U, ∀ W : A,
      Commute W (expA F ((u : A) * Y * ((u⁻¹ : Aˣ) : A))) ↔
        Commute W ((u : A) * Y * ((u⁻¹ : Aˣ) : A)) := by
  obtain ⟨U, hU, h⟩ := exists_nhds_commute_of_commute_expA F (A := A)
  refine ⟨U, hU, fun u Y hY W => ⟨fun hW => ?_, fun hW => commute_expA_of_commute hW⟩⟩
  rw [expA_units_conj, commute_units_conj_iff] at hW
  rw [commute_units_conj_iff]
  exact h Y hY _ hW

end Algebra

namespace GGPData

variable (d : GGPData F)

/-- For `X ∈ gspin(W)`: `ad X` kills `v` iff `X` commutes with `ι(v)`. -/
theorem adV_eq_zero_iff_commute {X : CliffordAlgebra d.QW} (hX : X ∈ gspin d.QW)
    (v : Fin d.m → F) : adV d.QW X v = 0 ↔ Commute (CliffordAlgebra.ι d.QW v) X := by
  have e := ι_adV hX v
  constructor
  · intro h
    rw [h, map_zero] at e
    exact (sub_eq_zero.mp e.symm).symm
  · intro h
    rw [h.eq, sub_self] at e
    exact CliffordAlgebra.ι_injective d.QW (by rw [e, map_zero])

/-- **`W'_{e^X} = ker X`** for `X ∈ gspin(W)` conjugate to a small element (by `GSpin(W)(F)`):
`v ∈ W'_{e^X}` iff `ι(v)` commutes with `e^X` (`mem_fixedSub_iff_commute_ι`), iff it commutes with
`X` (`exists_nhds_commute_expA_conj_iff`), iff `ad X` kills `v`. -/
theorem exists_nhds_fixedSub_eq_ker_adV :
    ∃ U ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ (g : ↥(GSpin d.QW)), ∀ Y ∈ U,
      ∀ X : CliffordAlgebra d.QW, X ∈ gspin d.QW →
      X = ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
        (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
      ∀ t : ↥(GSpin d.QW), ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X →
      (∀ W : CliffordAlgebra d.QW,
        Commute W ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ↔ Commute W X) ∧
      fixedSub t = LinearMap.ker (adV d.QW X) := by
  obtain ⟨U, hU, h⟩ := exists_nhds_commute_expA_conj_iff F (A := CliffordAlgebra d.QW)
  refine ⟨U, hU, fun g Y hY X hXg hXY t ht => ?_⟩
  have hc : ∀ W : CliffordAlgebra d.QW,
      Commute W ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ↔ Commute W X := by
    intro W
    rw [ht, hXY]
    exact h _ Y hY W
  refine ⟨hc, ?_⟩
  ext v
  rw [mem_fixedSub_iff_commute_ι, LinearMap.mem_ker, adV_eq_zero_iff_commute d hXg, ← hc]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- **`e^X ∈ T_♮` iff `X ∈ 𝔱⁰_♮`** for `X ∈ 𝔱⁰(F)` conjugate to a small element (by `GSpin(W)(F)`),
uniformly in the torus `T = T_x` of `Γ(G,H)`.  Write `t = e^X ∈ T` (`mem_torusOf_of_expA`); `t` and
`X` have the same commutant and `W'_t = ker X` (`exists_nhds_fixedSub_eq_ker_adV`).
* If `t ∈ Γ(G,H)` and `T_t = T`, then `ker X = W'_t = W'_T`; an element `Y ∈ so(W)` commuting with
  `X` and killing `W'_T` commutes with `t` and with `ι(W'_t)`, hence with `T_t = T`
  (`commute_of_mem_torusOf_of_movedPart`), so `Y ∈ 𝔱⁰`.
* If `X ∈ 𝔱⁰_♮`, then `W'_t = ker X = W'_x`; an element `Z = c + S` of `gspin(W)` (`S ∈ so(W)`)
  commuting with `t` and with `ι(W'_t)` has `S` commuting with `X` and killing `W'_x`, so
  `S ∈ 𝔱⁰` commutes with `x`: the moved part of `𝔤_t` lies in that of `𝔤_x`, which is abelian
  (`movedPartAbelian_of_isGammaElt`); hence `T_t = T_x` (`torusOf_eq_of_fixedSub_eq`) and
  `t ∈ Γ(G,H)` (`isSS_of_mem_torusOf`). -/
theorem exists_nhds_isGammaElt_expA_iff :
    ∃ U ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ (T : d.GammaTorus) (X : CliffordAlgebra d.QW),
      X ∈ d.lieTorus T.1 →
      (∃ g : ↥(GSpin d.QW), ∃ Y ∈ U,
        X = ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) →
      ∀ t : ↥(GSpin d.QW), ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X →
      (d.IsGammaElt t ∧ d.torusOf t = T.1 ↔ d.IsGammaEltLie T.1 X) := by
  obtain ⟨U, hU, h⟩ := d.exists_nhds_fixedSub_eq_ker_adV
  refine ⟨U, hU, fun T X hX ⟨g, Y, hY, hXY⟩ t ht => ?_⟩
  obtain ⟨_, x, hx, rfl⟩ := T
  change X ∈ d.lieTorus (d.torusOf x) at hX
  change d.IsGammaElt t ∧ d.torusOf t = d.torusOf x ↔ d.IsGammaEltLie (d.torusOf x) X
  have hXg : X ∈ gspin d.QW := hX.1.1
  obtain ⟨hc, hfix⟩ := h g Y hY X hXg hXY t ht
  have htT : t ∈ d.torusOf x := d.mem_torusOf_of_expA hX ht
  have hval : ∀ (a b : ↥(GSpin d.QW)), Commute a b →
      Commute ((a : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
        ((b : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := fun a b hab =>
    congrArg (fun k : ↥(GSpin d.QW) => ((k : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      hab.eq
  constructor
  · rintro ⟨hγ, hTT⟩
    have hker : LinearMap.ker (adV d.QW X) = commonFixed (d.torusOf x) := by
      rw [← hfix, ← hTT, d.commonFixed_torusOf]
    refine ⟨hX, hker, fun Z hZ hZX hZf => ⟨hZ, fun s hs => ?_, hZf⟩⟩
    have hZt : Commute Z ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
      (hc Z).mpr hZX
    refine commute_of_mem_torusOf_of_movedPart d hγ.2.1 (hTT ▸ hs) hZ.1 hZt.eq.symm
      fun v hv => ?_
    have hv' : v ∈ commonFixed (d.torusOf x) := by
      rw [← hker, ← hfix]; exact hv
    exact ((adV_eq_zero_iff_commute d hZ.1 v).mp (hZf v hv')).eq
  · intro hL
    have h1 : fixedSub t = fixedSub x := by
      rw [hfix, hL.2.1, d.commonFixed_torusOf]
    -- the moved part of `𝔤_t` lies in that of `𝔤_x`
    have hin : ∀ Z ∈ lieCentralizer (gspin d.QW) ((t : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW), (∀ v ∈ fixedSub t, ⁅Z, CliffordAlgebra.ι d.QW v⁆ = 0) →
        Z ∈ lieCentralizer (gspin d.QW) ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      intro Z hZ hZf
      rw [mem_lieCentralizer] at hZ ⊢
      refine ⟨hZ.1, ?_⟩
      have hZg := hZ.1
      have hZg' : Z ∈ (gspin d.QW).toSubmodule := hZg
      rw [gspin_eq_span_one_sup_soSub] at hZg'
      obtain ⟨a, ha, S, hS, hZS⟩ := Submodule.mem_sup.mp hZg'
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
      have hZX : Commute Z X := (hc Z).mp hZ.2.symm
      have hcZ : ∀ W : CliffordAlgebra d.QW, Commute W Z → Commute W S := by
        intro W hW
        rw [← hZS] at hW
        have := hW.sub_right ((Commute.one_right W).smul_right c)
        simpa using this
      have hSX : Commute S X := by
        have := (hcZ X hZX.symm).symm
        exact this
      have hSf : ∀ w ∈ commonFixed (d.torusOf x), adV d.QW S w = 0 := by
        intro w hw
        rw [d.commonFixed_torusOf, ← h1] at hw
        have hw' := hZf w hw
        rw [Ring.lie_def, sub_eq_zero] at hw'
        exact (adV_eq_zero_iff_commute d hS.1 w).mpr (hcZ _ hw'.symm)
      have hS' := hL.2.2 S hS hSX.eq hSf
      have hSx := hS'.2.1 x (d.self_mem_torusOf x)
      rw [← hZS, mul_add, add_mul, hSx, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    have hMPA : MovedPartAbelian d.QW t := by
      intro Z hZ Z' hZ' hZf hZf'
      exact movedPartAbelian_of_isGammaElt d x hx Z (hin Z hZ hZf) Z' (hin Z' hZ' hZf')
        (fun v hv => hZf v (h1 ▸ hv)) (fun v hv => hZf' v (h1 ▸ hv))
    have hTT := torusOf_eq_of_fixedSub_eq d hx htT h1 hMPA
    refine ⟨⟨isSS_of_mem_torusOf d hx htT, ?_, ?_⟩, hTT⟩
    · rw [hTT]; exact hx.2.1
    · rw [hTT]; exact hx.2.2

end GGPData

end GSpinGGP
