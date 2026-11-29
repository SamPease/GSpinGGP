/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieAlgebra
import GSpinGGP.TraceFormula.ExpIntertwine
import GSpinGGP.TraceFormula.InvariantSets
import GSpinGGP.GGP.ContractionWeight
import GSpinGGP.Foundations.ExpGlobal

/-!
# `exp` on elements of `𝔤⁰(F)` conjugate to small elements

Ingredients of `K(f, x) = K^Lie(f_ω, x)` (Thesis Prop 12.4.1(i), BP (3.3.2) on `H`) and of the
comparison of `dX` on `𝔥⁰(F)` with `dh` on `H(F)/A_{G,H}(F)` beyond a neighbourhood of `0`
(`measH0_eq_haar_image_of_conj_small`):

* `exists_nhds_expA_mem_G_of_conj`: `e^X ∈ G(F)` for `X ∈ 𝔤(F)` conjugate to a small element;
* `mem_H_of_expA`: an element of `G(F)` equal to `e^X` with `X ∈ 𝔥⁰(F)` lies in `H(F)` (no
  smallness: the weight filtration of the flag `Z_•`);
* `exists_nhds_exists_mem_H_eq_expA`: hence `e^X ∈ H(F)` for `X ∈ 𝔥⁰(F)` conjugate to a small
  element;
* `exists_nhds_exists_sub_algebraMap_mem_lieH0_of_conj`, `exists_nhds_mem_lieH0_of_conj`: the
  logarithm direction, `e^W ∈ H(F)` forces `W ∈ 𝔥⁰ ⊕ F` (resp. `W ∈ 𝔥⁰` for `W ∈ 𝔤⁰`) for `W`
  conjugate to a small element;
* `exists_nhds_eq_of_expA_eq_mul_AGH`: `X ↦ e^X A_{G,H}(F)` is injective on the elements of
  `𝔤⁰(F)` conjugate to small elements (powers `e^{m^k X} = (e^X)^{m^k}` with `‖m‖ < 1` reduce to
  the injectivity of `exp` modulo scalars near `0`);
* `lam_eq_lamLie_of_expA`, `xi_eq_xiLie_of_expA`: `λ(e^X) = λ(X)` and `ξ(e^X) = ψ(λ(X))` for
  `X ∈ 𝔥⁰(F)` and `e^X ∈ H(F)`, with no smallness of `X`.
-/

noncomputable section

open Topology Filter CliffordAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- **`e^X ∈ G(F)` for `X ∈ 𝔤(F)` conjugate to a small element**: if `X = g Y g⁻¹` with `g ∈ G(F)`
and `Y` near `0`, then `Y ∈ 𝔤` (`𝔤` is `Ad(G)`-stable), `e^Y ∈ G(F)` (`eventually_expA_mem_G`) and
`e^X = g e^Y g⁻¹` (`expA_conj_G`). -/
theorem exists_nhds_expA_mem_G_of_conj :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (g : ↥d.G), ∀ Y ∈ ω₀,
      ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈ d.lie →
      ∃ g' : ↥d.G, ((g' : d.ambientˣ) : d.ambient) =
        expA F (((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) := by
  obtain ⟨U, hU, hG⟩ := (eventually_expA_mem_G d).exists_mem
  refine ⟨U, hU, fun g Y hY hX => ?_⟩
  have hYl : Y ∈ d.lie := by
    have := d.conj_mem_lie g⁻¹ hX
    simpa [mul_assoc] using this
  obtain ⟨g₀, hg₀⟩ := hG Y hY hYl
  refine ⟨g * g₀ * g⁻¹, ?_⟩
  rw [expA_conj_G d g, ← hg₀]
  simp [mul_assoc]

/-- **An element of `G(F)` equal to `e^X` with `X ∈ 𝔥⁰(F)` lies in `H(F)`**, with no smallness of
`X`. Write `X = (X_W, φ X_W + Z)` with `Z ∈ 𝔫` (`φ : C(W) → C(V)`). As `e^X` is a unit, its series
converges, so `g = (e^{X_W}, e^{X_V})` and `diag(g_W)` has second component `e^{φ X_W}`; then
`n = φ(g_W)⁻¹ g_V` has `n − 1 = e^{−φ X_W}(e^{X_V} − e^{φ X_W})` of weight `≥ 1` for the flag
`Z_•` (`φ X_W` has weight `≥ 0`, `Z` weight `≥ 1`), and `n⁻¹` has weight `≥ 0`, so `n ∈ N(F)`
(`mem_flagUnip_of_sub_one_mem_wtFil`). -/
theorem mem_H_of_expA {X : d.ambient} (hX : X ∈ d.lieH0) {g : ↥d.G}
    (hg : ((g : d.ambientˣ) : d.ambient) = expA F X) : g ∈ d.H := by
  set φ := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) with hφ
  set I := wtFil d.QV (flagWt d.flag) with hI
  set S := wtFilZeroSubalgebra d.QV (flagWt d.flag) with hS
  have hne : expA F X ≠ 0 := hg ▸ Units.ne_zero _
  obtain ⟨hX0, hXn⟩ := hX
  -- the two components of `g`
  have hfst : (((d.fst g : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      expA F X.1 := by
    have h := map_expA_of_ne_zero F (LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
      (fun n => Prod.pow_fst X n) hne
    rw [← hg] at h; exact h
  have hsnd : (((d.snd g : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) =
      expA F X.2 := by
    have h := map_expA_of_ne_zero F (LinearMap.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
      (fun n => Prod.pow_snd X n) hne
    rw [← hg] at h; exact h
  have hne1 : expA F X.1 ≠ 0 := hfst ▸ Units.ne_zero _
  have hincl : (((d.incl (d.fst g) : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) :
      CliffordAlgebra d.QV) = expA F (φ X.1) := by
    rw [incl, GSpin.coe_map, hfst]
    exact map_expA_of_ne_zero F φ.toLinearMap (fun n => map_pow φ X.1 n) hne1
  -- weights: `φ X_W ∈ C(V)_{≥0}`, `X_V − φ X_W ∈ C(V)_{≥1}`, `X_V ∈ C(V)_{≥0}`
  have hM0 : φ X.1 ∈ I 0 := d.map_inl_mem_wtFil_zero X.1
  have hZ1 : X.2 - φ X.1 ∈ I 1 := mem_wtFil_one_of_mem_lieFlagUnip d.nondeg_QV hXn
  have hX2 : X.2 = φ X.1 + (X.2 - φ X.1) := by abel
  have hV0 : X.2 ∈ I 0 := by
    rw [hX2]; exact add_mem hM0 (wtFil_anti (by norm_num) hZ1)
  have hpow : ∀ k : ℕ, X.2 ^ k - φ X.1 ^ k ∈ I 1 := fun k => by
    have h := add_pow_sub_pow_mem_of_filtration I
      (fun _ _ h => wtFil_anti h) (fun _ _ _ _ hx hy => mul_mem_wtFil hx hy)
      (by simpa using algebraMap_mem_wtFil (Q := d.QV) (Vf := flagWt d.flag) 1 le_rfl)
      (by norm_num) hM0 hZ1 k
    rwa [← hX2] at h
  have hne2 : expA F X.2 ≠ 0 := hsnd ▸ Units.ne_zero _
  have hneM : expA F (φ X.1) ≠ 0 := hincl ▸ Units.ne_zero _
  have hdiff : expA F X.2 - expA F (φ X.1) ∈ I 1 :=
    expA_sub_expA_mem_of_ne_zero F (I 1) hneM hne2 hpow
  -- the units `a = φ(g_W)` and `b = g_V` lie in `C(V)_{≥0}`, with their inverses
  set a : (CliffordAlgebra d.QV)ˣ := ((d.incl (d.fst g) : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ)
  set b : (CliffordAlgebra d.QV)ˣ := ((d.snd g : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ)
  have ha : (a : CliffordAlgebra d.QV) ∈ S := by
    rw [hincl]; exact expA_mem_subalgebra _ (mem_wtFilZeroSubalgebra.2 hM0)
  have hb : (b : CliffordAlgebra d.QV) ∈ S := by
    rw [hsnd]; exact expA_mem_subalgebra _ (mem_wtFilZeroSubalgebra.2 hV0)
  have hai := val_inv_mem_subalgebra S a ha
  have hbi := val_inv_mem_subalgebra S b hb
  change d.nPart g ∈ flagUnip d.flag
  refine mem_flagUnip_of_sub_one_mem_wtFil ?_ ?_
  · have e : (((d.nPart g : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) - 1 =
        ((a⁻¹ : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) *
          ((b : CliffordAlgebra d.QV) - (a : CliffordAlgebra d.QV)) := by
      simp only [nPart, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, a, b]
      rw [mul_sub, Units.inv_mul]
    rw [e]
    have := mul_mem_wtFil (mem_wtFilZeroSubalgebra.1 hai)
      (show (b : CliffordAlgebra d.QV) - (a : CliffordAlgebra d.QV) ∈ I 1 by
        change (((d.snd g : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) -
          (((d.incl (d.fst g) : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) :
            CliffordAlgebra d.QV) ∈ I 1
        rw [hsnd, hincl]; exact hdiff)
    simpa using this
  · have e : ((((d.nPart g : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ)⁻¹ :
        (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) =
        ((b⁻¹ : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * (a : CliffordAlgebra d.QV) := by
      simp [nPart, a, b]
    rw [e]
    exact mem_wtFilZeroSubalgebra.1 (S.mul_mem hbi ha)

/-- **`e^X ∈ H(F)` for `X ∈ 𝔥⁰(F)` conjugate to a small element** (`exists_nhds_expA_mem_G_of_conj`
and `mem_H_of_expA`). -/
theorem exists_nhds_exists_mem_H_eq_expA :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ X ∈ d.lieH0, ∀ (g : ↥d.G), ∀ Y ∈ ω₀,
      X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) →
      ∃ h : ↥d.H, (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X := by
  obtain ⟨U, hU, hG⟩ := d.exists_nhds_expA_mem_G_of_conj
  refine ⟨U, hU, fun X hX g Y hY hXY => ?_⟩
  obtain ⟨g', hg'⟩ := hG g Y hY (hXY ▸ d.lie0_le_lie hX.1)
  rw [← hXY] at hg'
  exact ⟨⟨g', d.mem_H_of_expA hX hg'⟩, hg'⟩

/-- A scalar in `𝔤⁰` is `0`. -/
theorem eq_zero_of_algebraMap_mem_lie0 {t : F} (ht : algebraMap F d.ambient t ∈ d.lie0) :
    t = 0 :=
  eq_zero_of_algebraMap_mem_soSub (Q := d.QW) ht.1

/-- **`X ↦ e^X A_{G,H}(F)` is injective on elements of `𝔤⁰(F)` conjugate to small elements**: if
`e^X` and `e^{X'}` (`X, X' ∈ 𝔤⁰` conjugate into a fixed neighbourhood of `0`) are values of
`h, h' ∈ H(F)` with the same image in `H(F)/A_{G,H}(F)`, then `X = X'`.  Here `h⁻¹ h'` is a scalar
`c`, so `e^{X'} = c e^X`, and `e^{nX} = (e^X)^n` for conjugates of small elements
(`exists_nhds_expA_nsmul_conj`); `eq_of_expA_eq_algebraMap_mul_of_nsmul` concludes, since `𝔤⁰`
contains no nonzero scalar. -/
theorem exists_nhds_eq_of_expA_eq_mul_AGH :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ X X' : d.ambient, X ∈ d.lie0 → X' ∈ d.lie0 →
      (∃ (g : ↥d.G), ∃ Y ∈ ω₀,
        X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      (∃ (g : ↥d.G), ∃ Y ∈ ω₀,
        X' = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      ∀ h h' : ↥d.H, (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X →
        (((h' : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X' →
        (h : d.HmodAGH) = (h' : d.HmodAGH) → X = X' := by
  obtain ⟨U, hU, hpow⟩ := exists_nhds_expA_nsmul_conj F (A := d.ambient)
  refine ⟨U, hU, fun X X' hX hX' ⟨g, Y, hY, hXY⟩ ⟨g', Y', hY', hXY'⟩ h h' hh hh' hq => ?_⟩
  have hpX : ∀ n : ℕ, expA F (n • X) = expA F X ^ n := by
    rw [hXY]; exact hpow (g : d.ambientˣ) Y hY
  have hpX' : ∀ n : ℕ, expA F (n • X') = expA F X' ^ n := by
    rw [hXY']; exact hpow (g' : d.ambientˣ) Y' hY'
  -- `h⁻¹ h'` is a scalar `c`
  obtain ⟨c, hc⟩ : (h⁻¹ * h' : ↥d.H) ∈ d.AGHinH := QuotientGroup.eq.mp hq
  have hval : (((h' : ↥d.G) : d.ambientˣ) : d.ambient) =
      (((h : ↥d.G) : d.ambientˣ) : d.ambient) * algebraMap F d.ambient (c : F) := by
    have e : ((((h⁻¹ * h' : ↥d.H) : ↥d.G) : d.ambientˣ) : d.ambient) =
        algebraMap F d.ambient (c : F) := by
      rw [← GGPData.coe_diag_scalarGSpin]
      exact (congrArg (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient)) hc).symm
    rw [← e]
    simp
  have hX'X : expA F X' = algebraMap F d.ambient (c : F) * expA F X := by
    rw [← hh, ← hh', hval, Algebra.commutes]
  exact (eq_of_expA_eq_algebraMap_mul_of_nsmul F d.lie0
    (fun t ht => d.eq_zero_of_algebraMap_mem_lie0 ht) hX' hX hpX' hpX hX'X).symm

/-- **The logarithm of `H(F)` on conjugates of small elements**: if `W` is conjugate to an element
of a fixed neighbourhood of `0` and `e^W ∈ H(F)`, then `W ∈ 𝔥⁰ ⊕ F`.  With `‖m‖ < 1`,
`e^{m^k W} = (e^W)^{m^k} ∈ H(F)` (`exists_nhds_expA_nsmul_conj`) and `m^k W → 0`, so
`m^k W ∈ 𝔥⁰ ⊕ F` by the logarithm near `1` (`eventually_exists_sub_algebraMap_mem_lieH0`). -/
theorem exists_nhds_exists_sub_algebraMap_mem_lieH0_of_conj :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (g : ↥d.G), ∀ Y ∈ ω₀, ∀ h : ↥d.H,
      (((h : ↥d.G) : d.ambientˣ) : d.ambient) =
        expA F (((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      ∃ t : F, ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) -
        algebraMap F d.ambient t ∈ d.lieH0 := by
  obtain ⟨U, hU, hpow⟩ := exists_nhds_expA_nsmul_conj F (A := d.ambient)
  obtain ⟨U₁, hU₁, hlog⟩ := (d.eventually_exists_sub_algebraMap_mem_lieH0).exists_mem
  refine ⟨U, hU, fun g Y hY h hh => ?_⟩
  set W := ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)
  obtain ⟨m, hm0, hm1⟩ := exists_natCast_norm_lt_one F
  have ht : Tendsto (fun k : ℕ => ((m : F) ^ k) • W) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hm1).smul_const W
    rwa [zero_smul] at this
  obtain ⟨k, hk⟩ := (ht.eventually_mem hU₁).exists
  have hn : ((m : F) ^ k) • W = (m ^ k : ℕ) • W := by
    rw [← Nat.cast_smul_eq_nsmul F, Nat.cast_pow]
  rw [hn] at hk
  have hval : (((h ^ (m ^ k) : ↥d.H) : ↥d.G) : d.ambientˣ) = expA F ((m ^ k : ℕ) • W) := by
    rw [hpow (g : d.ambientˣ) Y hY, ← hh]
    simp
  obtain ⟨t, ht'⟩ := hlog _ hk _ hval
  have hne : ((m : F) ^ k) ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp hm0)
  refine ⟨((m : F) ^ k)⁻¹ * t, ?_⟩
  have e : W - algebraMap F d.ambient (((m : F) ^ k)⁻¹ * t) =
      ((m : F) ^ k)⁻¹ • ((m ^ k : ℕ) • W - algebraMap F d.ambient t) := by
    rw [← hn, smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul, map_mul,
      Algebra.algebraMap_eq_smul_one (((m : F) ^ k)⁻¹), smul_mul_assoc, one_mul]
  rw [e]
  exact d.lieH0.smul_mem _ ht'

/-- For `W ∈ 𝔤⁰` conjugate to a small element with `e^W ∈ H(F)`: `W ∈ 𝔥⁰`
(`exists_nhds_exists_sub_algebraMap_mem_lieH0_of_conj`; `𝔤⁰` contains no nonzero scalar). -/
theorem exists_nhds_mem_lieH0_of_conj :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (g : ↥d.G), ∀ Y ∈ ω₀, ∀ h : ↥d.H,
      ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈ d.lie0 →
      (((h : ↥d.G) : d.ambientˣ) : d.ambient) =
        expA F (((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈ d.lieH0 := by
  obtain ⟨U, hU, hlog⟩ := d.exists_nhds_exists_sub_algebraMap_mem_lieH0_of_conj
  refine ⟨U, hU, fun g Y hY h hW hh => ?_⟩
  obtain ⟨t, ht⟩ := hlog g Y hY h hh
  have ht0 : t = 0 := d.eq_zero_of_algebraMap_mem_lie0 (by
    have e : algebraMap F d.ambient t = ((g : d.ambientˣ) : d.ambient) * Y *
        ((g⁻¹ : d.ambientˣ) : d.ambient) -
        (((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) -
          algebraMap F d.ambient t) := by abel
    rw [e]
    exact sub_mem hW (d.lieH0_le_lie0 ht))
  rw [ht0, map_zero, sub_zero] at ht
  exact ht

/-! ## `ξ(e^X) = ψ(λ(X))` -/

/-- On vectors with `W`-component `0` (such as `Z`), `ad X_V = ad(X_V − φ X_W)` for `X ∈ 𝔥⁰`:
`ad(φ X_W)` kills `Z` (`adV_map_inl`). -/
theorem adV_snd_eq_of_fst_eq_zero {X : d.ambient} (hX : X ∈ d.lieH0) {v : d.V} (hv : v.1 = 0) :
    adV d.QV X.2 v = adV d.QV (X.2 - (d.diagLie X.1).2) v := by
  have h0 : adV d.QV (d.diagLie X.1).2 v = 0 := by
    obtain ⟨v1, v2⟩ := v
    simp only at hv
    subst hv
    change adV d.QV (map (QuadraticMap.Isometry.inl d.QW d.QZ) X.1) (0, v2) = 0
    rw [adV_map_inl d hX.1.1.1, map_zero]
    rfl
  rw [map_sub, LinearMap.sub_apply, h0, sub_zero]

/-- **`ad X_V` lowers the flag** `Z_• = (⟨z_r, …, z_{r−m+1}⟩)_m` for `X ∈ 𝔥⁰`. -/
theorem adV_snd_mem_flag {X : d.ambient} (hX : X ∈ d.lieH0) {m : ℕ} (hm : m ≤ d.r) {v : d.V}
    (hv : v ∈ Submodule.span F (Set.range fun j : Fin m => d.zV ((d.r : ℤ) - (j : ℕ)))) :
    adV d.QV X.2 v ∈
      Submodule.span F (Set.range fun j : Fin (m - 1) => d.zV ((d.r : ℤ) - (j : ℕ))) := by
  rw [d.adV_snd_eq_of_fst_eq_zero hX (d.span_flag_le m hv).1]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have hv0 : v = 0 := by simpa using hv
    rw [hv0, map_zero]
    exact zero_mem _
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact hX.2.2.1 ⟨m', by change m' < d.r; omega⟩ v hv

/-- `(ad X_V)^{k+1} z_i ∈ ⟨z_r, …, z_{i+k+1}⟩` for `X ∈ 𝔥⁰` and `0 ≤ i < r`. -/
theorem adV_snd_pow_zV_mem {X : d.ambient} (hX : X ∈ d.lieH0) (i : Fin d.r) (k : ℕ) :
    (adV d.QV X.2 ^ (k + 1)) (d.zV (i : ℕ)) ∈
      Submodule.span F (Set.range fun j : Fin (d.r - i - k) => d.zV ((d.r : ℤ) - (j : ℕ))) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, Nat.sub_zero]
    by_cases hi : (i : ℕ) = 0
    · -- `z_0 ∈ Z_rᗮ` and `ad(X_V − φ X_W)` maps `Z_rᗮ` into `Z_r`
      rw [d.adV_snd_eq_of_fst_eq_zero hX rfl, hi, Nat.sub_zero]
      have := hX.2.2.2 _ (d.zV_nonneg_mem_orthogonal_top (s := ((0 : ℕ) : ℤ)) (by positivity))
      exact this
    · have hmem : d.zV (i : ℕ) ∈ Submodule.span F
          (Set.range fun j : Fin (d.r - i + 1) => d.zV ((d.r : ℤ) - (j : ℕ))) :=
        Submodule.subset_span ⟨⟨d.r - i, by omega⟩, by
          simp only [zV]; congr 2; push_cast [Nat.cast_sub i.is_lt.le]; ring⟩
      have := d.adV_snd_mem_flag hX (m := d.r - i + 1) (by omega) hmem
      rwa [Nat.add_sub_cancel] at this
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have := d.adV_snd_mem_flag hX (m := d.r - i - k) (by omega) ih
    rwa [show d.r - i - k - 1 = d.r - i - (k + 1) by omega] at this

/-- **`λ(e^X) = λ(X)` for `X ∈ 𝔥⁰(F)`** (Thesis §5.2, §11.1: `λ` on `𝔥⁰` is the differential of
`λ` on `H`), for every `h ∈ H(F)` equal to `e^X`, with no smallness of `X`.  The series of `X_V`
converges; `(ad X_V)^{r+1}` kills `z_i`, so `e^{X_V} z_i e^{−X_V} = ∑_{k ≤ r} (ad X_V)^k z_i / k!`
(`expA_mul_eq_sum_mul_expA`); `GSpin(W)` fixes `Z`, and only the term `k = 1` pairs with
`z_{−i−1}`: `z_{−i−1} ⊥ z_i` and `(ad X_V)^k z_i ∈ ⟨z_r, …, z_{i+2}⟩` for `k ≥ 2`. -/
theorem lam_eq_lamLie_of_expA {X : d.ambient} (hX : X ∈ d.lieH0) {h : ↥d.H}
    (hh : (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X) : d.lam h = d.lamLie X := by
  unfold lam lamLie
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : expA F X ≠ 0 := hh ▸ Units.ne_zero _
  have hsnd : (((d.snd (h : ↥d.G) : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) :
      CliffordAlgebra d.QV) = expA F X.2 := by
    have e := map_expA_of_ne_zero F (LinearMap.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
      (fun n => Prod.pow_snd X n) hne
    rw [← hh] at e; exact e
  have hne2 : expA F X.2 ≠ 0 := hsnd ▸ Units.ne_zero _
  have hgs : X.2 ∈ gspin d.QV := hX.1.2.1
  set T := adV d.QV X.2 with hT
  -- `(ad X_V)^k (ι v) = ι ((ad X_V)^k v)` in `C(V)`
  have hadk : ∀ (k : ℕ) (v : d.V),
      ((LinearMap.mulLeft F X.2 - LinearMap.mulRight F X.2) ^ k) (ι d.QV v) =
        ι d.QV ((T ^ k) v) := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp, hT, ι_adV hgs]
      rfl
  have hr : 1 ≤ d.r := by have := i.is_lt; omega
  have hzero : (T ^ (d.r + 1)) (d.zV (i : ℕ)) = 0 := by
    have := d.adV_snd_pow_zV_mem hX i d.r
    rw [show d.r - i - d.r = 0 by omega] at this
    simpa using this
  have hcomm := expA_mul_eq_sum_mul_expA F hne2 (ι d.QV (d.zV (i : ℕ))) (K := d.r)
    (by rw [hadk, hzero, map_zero])
  set w := ∑ k ∈ Finset.range (d.r + 1), ((k.factorial : F)⁻¹) • (T ^ k) (d.zV (i : ℕ)) with hw
  -- `P(h_V) z_i = w`
  have hP : specP d.QV (d.snd (h : ↥d.G)) (d.zV (i : ℕ)) = w := by
    apply ι_injective d.QV
    rw [ι_specP, hsnd, hcomm, mul_assoc, ← hsnd, Units.mul_inv, mul_one]
    simp_rw [hadk]
    rw [hw, map_sum]
    simp [map_smul]
  -- `GSpin(W)` fixes `z_{−i−1}`
  have hc : specP d.QV (d.incl (d.fst (h : ↥d.G))) (d.zV (-(i : ℤ) - 1)) = d.zV (-(i : ℤ) - 1) :=
    d.specP_incl_inr _ _
  change bform d.QV (d.zV (-(i : ℤ) - 1))
      (specP d.QV ((d.incl (d.fst (h : ↥d.G)))⁻¹ * d.snd (h : ↥d.G)) (d.zV (i : ℕ))) = _
  rw [specP_mul_apply, hP, ← bform_specP (d.incl (d.fst (h : ↥d.G))), hc,
    specP_inv_apply_apply, hw, map_sum]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · simp
  · intro k _ hk1
    rw [map_smul]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pow_zero, one_apply_eq_self, d.bform_QV_zV,
        bform_splitOddForm_zvec _ _ (by rw [abs_le]; omega) (by rw [abs_le]; omega)]
      split_ifs with h0
      · omega
      · simp
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hmem := d.adV_snd_pow_zV_mem hX i k'
      rw [d.bform_zV_neg_flag i (d.r - i - k') (by omega) hmem, smul_zero]

/-- **`ξ(e^X) = ψ(λ(X))` on `𝔥⁰(F)`** (Thesis §5.2, §11.1), for every `h ∈ H(F)` equal to `e^X`
(`lam_eq_lamLie_of_expA`). -/
theorem xi_eq_xiLie_of_expA (ψ : NontrivialAddChar F) {X : d.ambient} (hX : X ∈ d.lieH0)
    {h : ↥d.H} (hh : (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X) :
    d.xi ψ.toAddChar h = d.xiLie ψ X := by
  unfold xi xiLie
  rw [d.lam_eq_lamLie_of_expA hX hh]
  rfl

end GGPData

end GSpinGGP
