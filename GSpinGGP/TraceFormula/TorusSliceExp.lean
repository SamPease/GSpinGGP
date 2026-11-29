/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.MeasTorusConj
import GSpinGGP.TraceFormula.LogAG
import GSpinGGP.TraceFormula.TorusDescent
import GSpinGGP.TraceFormula.OrbitSpecUnique
import GSpinGGP.TraceFormula.LuoTorusConj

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
  `T(F) ∩ A_G(F)·exp(ω) = A_{G,H}(F)·exp(ω ∩ 𝔱⁰(F))` on elements conjugate to small elements
  (no hyperbolic planes), the support statement for the integrand of `m_{geom,s}`.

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

/-- **`e^X ∈ T_♮` iff `X ∈ 𝔱⁰_♮` for `X ∈ 𝔱⁰(F)` with `(X, X)` conjugate into a small ball by
`G(F)`** (the smallness condition of the descent neighbourhoods, `IsConjSmall`): the
`W`-component of `g Y g⁻¹` is `g_W Y_W g_W⁻¹`, so `exists_nhds_isGammaElt_expA_iff` applies with
the neighbourhood `{Y : Y_W ∈ U}` of `0` in `C(W) × C(V)`. -/
theorem exists_nhds_isGammaElt_expA_iff_of_diagLie_conj :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (T : d.GammaTorus) (X : CliffordAlgebra d.QW),
      X ∈ d.lieTorus T.1 →
      (∃ g : ↥d.G, ∃ Y ∈ ω₀,
        d.diagLie X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      ∀ t : ↥(GSpin d.QW), ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X →
      (d.IsGammaElt t ∧ d.torusOf t = T.1 ↔ d.IsGammaEltLie T.1 X) := by
  obtain ⟨U, hU, h⟩ := d.exists_nhds_isGammaElt_expA_iff
  have hfst : Continuous (Prod.fst : d.ambient → CliffordAlgebra d.QW) :=
    IsModuleTopology.continuous_of_linearMap
      (LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
  refine ⟨Prod.fst ⁻¹' U, hfst.continuousAt.preimage_mem_nhds (by simpa using hU),
    fun T X hX ⟨g, Y, hY, hXY⟩ => h T X hX ⟨d.fst g, Y.1, hY, ?_⟩⟩
  have e := congrArg Prod.fst hXY
  rw [show (d.diagLie X).1 = X from rfl] at e
  rw [e, Prod.fst_mul, Prod.fst_mul, val_fst]
  congr 1

/-- `exp` commutes with `X ↦ (X, X)` wherever `e^X ≠ 0` (`map_expA_of_ne_zero`, the diagonal
embedding being an algebra homomorphism). -/
theorem expA_diagLie {X : CliffordAlgebra d.QW} (hX : expA F X ≠ 0) :
    expA F (d.diagLie X) = d.diagLie (expA F X) :=
  (map_expA_of_ne_zero F ((AlgHom.id F (CliffordAlgebra d.QW)).prod
    (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ))).toLinearMap
    (fun n => by simp only [AlgHom.toLinearMap_apply]; exact map_pow _ X n) hX).symm

/-- `diag(t) = (t, t)` as an element of `C(W) × C(V)`. -/
theorem coe_diag_eq_diagLie (t : ↥(GSpin d.QW)) :
    (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient) =
      d.diagLie (((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) := by
  refine Prod.ext rfl ?_
  change (((d.incl t : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) = _
  rw [incl, GSpin.coe_map]
  rfl

/-- **`T(F) ∩ A_G(F)·exp(ω) = A_{G,H}(F)·exp(ω ∩ 𝔱⁰(F))` on conjugates of small elements** (no
hyperbolic planes), uniformly in the torus `T = T_x` of `Γ(G,H)`: if `a e^{X'} = (t, t)` with
`a ∈ A_G(F)`, `t ∈ T(F)` and `X' ∈ 𝔤⁰(F)` conjugate to a small element, then `X' = (X, X)` with
`X ∈ 𝔱⁰(F)`, and `e^X ∈ T(F)` has the same image as `t` in `T(F)/A_{G,H}(F)`.

Proof: `(t, t) ∈ H(F)`, so `a ∈ A_{G,H}(F)`, i.e. `a = (c, c)` for a scalar `c`
(`exists_nhds_mem_H_of_mul_AG_of_conj`); hence `e^{X'} = (t', t')` with `t' = c⁻¹ t ∈ T(F)`, and
`t' = e^{X'_W}`.  The logarithm of `g⁻¹ T g` near `1` (`exists_nhds_exists_conj_sub_mem_lieTorus`)
gives `X'_W − c' ∈ 𝔱⁰` for a scalar `c'`, so `c' = 0` as `X'_W ∈ so(W)`.  Finally
`e^{(X'_W, X'_W)} = (t', t') = e^{X'}`, and `exp` is injective on elements of `𝔤⁰` satisfying the
power law (`eq_of_expA_eq_algebraMap_mul_of_nsmul`, `exists_nhds_expA_nsmul_conj`), so
`X' = (X'_W, X'_W)`. -/
theorem exists_nhds_exists_mem_lieTorus_of_diag_mem_AG_mul (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (T : d.GammaTorus) (X' : d.ambient), X' ∈ d.lie0 →
      (∃ g₀ : ↥d.G, ∃ Y ∈ ω₀,
        X' = ((g₀ : d.ambientˣ) : d.ambient) * Y * ((g₀⁻¹ : d.ambientˣ) : d.ambient)) →
      ∀ a ∈ d.AG, ∀ g : ↥d.G, ((g : d.ambientˣ) : d.ambient) = expA F X' →
      ∀ t : ↥T.1, a * g = d.diag (t : ↥(GSpin d.QW)) →
      ∃ X ∈ d.lieTorus T.1, d.diagLie X = X' ∧ ∃ t' : ↥T.1,
        (((t' : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X ∧
        (t' : d.TorusQuot T.1) = (t : d.TorusQuot T.1) := by
  obtain ⟨ω₁, hω₁, hH⟩ := d.exists_nhds_mem_H_of_mul_AG_of_conj hW hV
  obtain ⟨U₂, hU₂, hlog⟩ := d.exists_nhds_exists_conj_sub_mem_lieTorus
  obtain ⟨U₃, hU₃, hpow⟩ := exists_nhds_expA_nsmul_conj F (A := d.ambient)
  have hfst : Continuous (Prod.fst : d.ambient → CliffordAlgebra d.QW) :=
    IsModuleTopology.continuous_of_linearMap
      (LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
  have hdl : Continuous (fun Y : d.ambient => d.diagLie Y.1) :=
    hfst.prodMk ((IsModuleTopology.continuous_of_linearMap
      (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)).toLinearMap).comp hfst)
  refine ⟨ω₁ ∩ Prod.fst ⁻¹' U₂ ∩ U₃ ∩ (fun Y : d.ambient => d.diagLie Y.1) ⁻¹' U₃,
    inter_mem (inter_mem (inter_mem hω₁
      (hfst.continuousAt.preimage_mem_nhds (by simpa using hU₂))) hU₃)
      (hdl.continuousAt.preimage_mem_nhds ?_), ?_⟩
  · have h0 : d.diagLie (0 : d.ambient).1 = 0 := Prod.ext (by simp [diagLie]) (by simp [diagLie])
    change U₃ ∈ 𝓝 (d.diagLie (0 : d.ambient).1)
    rw [h0]; exact hU₃
  rintro ⟨_, x, hx, rfl⟩ X' hX' ⟨g₀, Y, ⟨⟨⟨hY1, hY2⟩, hY3⟩, hY4⟩, hXY⟩ a ha g hg t hag
  -- `a = (c, c)` is a scalar
  obtain ⟨-, -, haH⟩ := hH X' hX' ⟨g₀, Y, hY1, hXY⟩ a ha g hg
    (by rw [hag]; exact d.diag_mem_H _)
  obtain ⟨c, hc⟩ := haH
  set t' : ↥(d.torusOf x) := ⟨scalarGSpin d.QW c⁻¹ * (t : ↥(GSpin d.QW)),
    (d.torusOf x).mul_mem (d.scalar_mem_torusOf x c⁻¹) t.2⟩ with ht'def
  have hgt : g = d.diag (t' : ↥(GSpin d.QW)) := by
    have e : g = a⁻¹ * d.diag (t : ↥(GSpin d.QW)) := by rw [← hag]; group
    rw [e, ← hc, ht'def, MonoidHom.comp_apply, map_mul, map_inv, map_inv]
  have hne : expA F X' ≠ 0 := hg ▸ Units.ne_zero _
  -- `t' = e^{X'_W}`
  have ht'v : (((t' : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      expA F X'.1 := by
    have e1 : (((t' : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        (expA F X').1 := by
      rw [← hg, hgt]; rfl
    rw [e1]
    exact map_expA_of_ne_zero F (LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
      (fun n => Prod.pow_fst X' n) hne
  set u : (CliffordAlgebra d.QW)ˣ := ((d.fst g₀ : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) with hu
  have hX1 : X'.1 = (u : CliffordAlgebra d.QW) * Y.1 * ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW) := by
    have e := congrArg Prod.fst hXY
    rw [e, Prod.fst_mul, Prod.fst_mul, val_fst]
    congr 1
  -- `X'_W ∈ 𝔱⁰`
  have hXT : X'.1 ∈ d.lieTorus (d.torusOf x) := by
    obtain ⟨c₀, hc₀⟩ := hlog x hx (d.fst g₀) Y.1 hY2 t' (by
      rw [ht'v, hX1, expA_units_conj, ← hu]
      simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one])
    have e : (u : CliffordAlgebra d.QW) * (Y.1 - algebraMap F (CliffordAlgebra d.QW) c₀) *
        ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        X'.1 - algebraMap F (CliffordAlgebra d.QW) c₀ := by
      rw [hX1, mul_sub, sub_mul, ← Algebra.commutes, mul_assoc (algebraMap F _ c₀),
        Units.mul_inv, mul_one]
    rw [e] at hc₀
    have hc0 : c₀ = 0 := by
      refine eq_zero_of_algebraMap_mem_soSub (Q := d.QW) ?_
      have := sub_mem (hX'.1 : X'.1 ∈ (soSub d.QW).toSubmodule) (hc₀.1 :
        X'.1 - algebraMap F (CliffordAlgebra d.QW) c₀ ∈ (soSub d.QW).toSubmodule)
      simpa using this
    simpa [hc0] using hc₀
  -- `X' = (X'_W, X'_W)`
  have hD : d.diagLie X'.1 = (((d.diag (d.fst g₀) : ↥d.G) : d.ambientˣ) : d.ambient) *
      d.diagLie Y.1 * ((((d.diag (d.fst g₀) : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) := by
    rw [hX1, hu, d.diagLie_conj]
  have hpD : ∀ n : ℕ, expA F (n • d.diagLie X'.1) = expA F (d.diagLie X'.1) ^ n := by
    rw [hD]; exact hpow _ _ hY4
  have hpX : ∀ n : ℕ, expA F (n • X') = expA F X' ^ n := by
    rw [hXY]; exact hpow (g₀ : d.ambientˣ) Y hY3
  have hexp : expA F X' = algebraMap F d.ambient 1 * expA F (d.diagLie X'.1) := by
    rw [map_one, one_mul, d.expA_diagLie (ht'v ▸ Units.ne_zero _), ← ht'v,
      ← coe_diag_eq_diagLie, ← hgt, hg]
  have hdiag : d.diagLie X'.1 = X' :=
    (eq_of_expA_eq_algebraMap_mul_of_nsmul F d.lie0
      (fun s hs => d.eq_zero_of_algebraMap_mem_lie0 hs)
      hX' (d.diagLie_mem_lieZero hXT.1) hpX hpD hexp).symm
  refine ⟨X'.1, hXT, hdiag, t', ht'v, ?_⟩
  rw [QuotientGroup.eq]
  refine Subgroup.mem_subgroupOf.mpr ⟨c, ?_⟩
  change scalarGSpin d.QW c = (scalarGSpin d.QW c⁻¹ * (t : ↥(GSpin d.QW)))⁻¹ * t
  rw [mul_inv_rev, map_inv, inv_inv, mul_assoc, (scalarGSpin_commute d.QW c _).eq,
    inv_mul_cancel_left]

end GGPData

end GSpinGGP
