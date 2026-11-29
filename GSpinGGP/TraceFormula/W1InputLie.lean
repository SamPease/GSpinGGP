/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.W1InputMeasures
import GSpinGGP.TraceFormula.UnipotentExp
import GSpinGGP.Foundations.UnipotentHaar
import GSpinGGP.Foundations.ChainFiltration
import GSpinGGP.Foundations.OrthogonalExp
import GSpinGGP.Foundations.ExpHaarScalarFree

/-!
# The Lie-algebra measures of Waldspurger 2010, §7.2 (`W1Input`)

Waldspurger (*Une formule intégrale reliée à la conjecture locale de Gross–Prasad*, Compositio
Math. 146 (2010), §1.2, §7.2) transports Haar measures between `𝔲(F)` and `U(F)` and between
`𝔥(F)` and `H(F)` through the exponential.  This file constructs these measures (the fields
`μ𝔲`, `μ𝔥` of `W1Input`) and assembles a `W1Input` for `W` a hyperbolic plane.

* `flagChain`: the full flag `0 = Z_0 ⊂ Z_1 ⊂ ⋯ ⊂ Z_r ⊆ Z_r^⊥ ⊂ ⋯ ⊂ Z_0^⊥ = V`; `𝔲` and `u − 1`
  (`u ∈ U(F)`) lower it by one step (`lieN_le_chainFil`, `sub_one_mem_chainFil_of_mem_Nset`).
* `exists_Ubar_eq_exp`, `log_mem_lieU`: `exp : 𝔲 → U(F)` and `log : U(F) → 𝔲`.
* `exists_isAddHaarMeasure_lieU_eq_expA_image`: **the measure `μ𝔲`**: for every Haar measure on
  `U(F)` an additive Haar measure on `𝔲(F)` with `μ𝔲(S) = μU(e^S)`.
* `eventually_exists_hbar_eq_expA`, `eventually_sub_algebraMap_mem_lieHV`: near `0`, `e^{𝔥} ⊆ H(F)`
  and `c · h = e^W` (`h ∈ H(F)`, `c ∈ F`) forces `W ∈ 𝔥 ⊕ F`.
* `exists_isAddHaarMeasure_soW_eq_expA_image`: **the measure `μ𝔥`**: for every Haar measure on
  `H(F)` an additive Haar measure on `𝔥(F) = so(W)` with `μ𝔥(S) = μH(e^{S ⊕ 0})` near `0`
  (`exists_isAddHaarMeasure_eq_expA_image_of_dual`).
* `nonempty_w1Input_of_isHypPlane`: **a `W1Input` exists for `W` a hyperbolic plane.**
-/

noncomputable section

open MeasureTheory Topology Filter Module IsNilpotent

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

namespace GSpinGGP

namespace LuoDatum

/-! ## The full flag of `V` -/

section Chain

variable {K : Type*} [Field K] [Invertible (2 : K)] (L : LuoDatum K)

theorem flagSub_zero : L.flagSub 0 = ⊥ := by
  rw [flagSub, Set.range_eq_empty, Submodule.span_empty]

theorem flagSub_mono : Monotone L.flagSub := fun _ _ hab =>
  Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨Fin.castLE hab j, rfl⟩)

/-- `Z_r` is totally isotropic: `Z_r ⊆ Z_r^⊥`. -/
theorem flagSub_le_orthogonal : L.flagSub L.r ≤ (bform L.QV).orthogonal (L.flagSub L.r) := by
  intro w hw
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro v hv
  have hle : L.flagSub L.r ≤ LinearMap.ker ((bform L.QV).flip w) := by
    rw [flagSub, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hj := j.2
    have hle2 : L.flagSub L.r ≤ LinearMap.ker (bform L.QV (L.zV ((L.r : ℤ) - (j : ℕ)))) := by
      rw [flagSub, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hi := i.2
      exact L.bform_zV_zV (by rw [abs_le]; constructor <;> omega)
        (by rw [abs_le]; constructor <;> omega) (by omega)
    exact hle2 hw
  exact hle hv

/-- **The full flag** `0 = Z_0 ⊂ Z_1 ⊂ ⋯ ⊂ Z_r ⊆ Z_r^⊥ ⊂ ⋯ ⊂ Z_0^⊥ = V`, indexed by `ℤ`: `Z_j` for
`j ≤ r` (`0` for `j ≤ 0`) and `Z_{2r+1-j}^⊥` for `j > r` (`V` for `j ≥ 2r + 1`). -/
def flagChain (j : ℤ) : Submodule K L.V :=
  if j ≤ L.r then L.flagSub j.toNat
  else (bform L.QV).orthogonal (L.flagSub (2 * (L.r : ℤ) + 1 - j).toNat)

theorem flagChain_mono : Monotone L.flagChain := by
  refine monotone_int_of_le_succ fun j => ?_
  unfold flagChain
  by_cases h1 : j + 1 ≤ L.r
  · rw [ite_eq_left (by omega), ite_eq_left h1]
    exact L.flagSub_mono (by omega)
  · by_cases h2 : j = L.r
    · subst h2
      rw [ite_eq_left le_rfl, ite_eq_right h1,
        show (2 * (L.r : ℤ) + 1 - (L.r + 1)).toNat = L.r by omega,
        show (L.r : ℤ).toNat = L.r by omega]
      exact L.flagSub_le_orthogonal
    · rw [ite_eq_right (by omega), ite_eq_right h1]
      exact LinearMap.BilinForm.orthogonal_le (L.flagSub_mono (by omega))

theorem flagChain_zero : L.flagChain 0 = ⊥ := by
  rw [flagChain, ite_eq_left (by omega)]
  exact L.flagSub_zero

theorem flagChain_top : L.flagChain (2 * L.r + 1) = ⊤ := by
  rw [flagChain, ite_eq_right (by omega),
    show (2 * (L.r : ℤ) + 1 - (2 * L.r + 1)).toNat = 0 by omega,
    L.flagSub_zero, LinearMap.BilinForm.orthogonal_bot]

theorem chainFil_flagChain_eq_bot : chainFil L.flagChain (2 * L.r + 1) = ⊥ :=
  chainFil_eq_bot L.flagChain_zero L.flagChain_top

/-- An endomorphism lowering the full flag satisfies the flag conditions of `𝔫` and `N`. -/
theorem flag_conditions_of_mem_chainFil {X : Module.End K L.V}
    (hX : X ∈ chainFil L.flagChain 1) :
    (∀ k : ℕ, k < L.r → ∀ v ∈ L.flagSub (k + 1), X v ∈ L.flagSub k) ∧
      ∀ v ∈ (bform L.QV).orthogonal (L.flagSub L.r), X v ∈ L.flagSub L.r := by
  refine ⟨fun k hk v hv => ?_, fun v hv => ?_⟩
  · have h := hX ((k : ℤ) + 1) v (by
      rw [flagChain, ite_eq_left (by omega), show ((k : ℤ) + 1).toNat = k + 1 by omega]; exact hv)
    rwa [flagChain, ite_eq_left (by omega), show ((k : ℤ) + 1 - 1).toNat = k by omega] at h
  · have h := hX ((L.r : ℤ) + 1) v (by
      rw [flagChain, ite_eq_right (by omega),
        show (2 * (L.r : ℤ) + 1 - (L.r + 1)).toNat = L.r by omega]; exact hv)
    rwa [flagChain, ite_eq_left (by omega), show ((L.r : ℤ) + 1 - 1).toNat = L.r by omega] at h

/-- **`𝔲` lowers the full flag**: the conditions on `Z_k` are those of `𝔫`, the conditions on
`Z_k^⊥` follow by skewness. -/
theorem lieN_le_chainFil : L.lieN ≤ chainFil L.flagChain 1 := by
  intro X hX j v hv
  have hskew := (LinearMap.mem_skewAdjointSubmodule (B := bform L.QV) X).1 hX.1
  unfold flagChain at hv ⊢
  by_cases h1 : j ≤ L.r
  · rw [ite_eq_left h1] at hv
    rw [ite_eq_left (by omega)]
    rcases le_or_gt j 0 with h0 | h0
    · rw [show j.toNat = 0 by omega, L.flagSub_zero, Submodule.mem_bot] at hv
      rw [hv, map_zero]
      exact zero_mem _
    · have := hX.2.1 (j - 1).toNat (by omega) v
        (by rwa [show (j - 1).toNat + 1 = j.toNat by omega])
      exact this
  · rw [ite_eq_right h1] at hv
    by_cases h2 : j = L.r + 1
    · subst h2
      rw [ite_eq_left (by omega), show ((L.r : ℤ) + 1 - 1).toNat = L.r by omega]
      exact hX.2.2 v (by rwa [show (2 * (L.r : ℤ) + 1 - (L.r + 1)).toNat = L.r by omega] at hv)
    · rw [ite_eq_right (by omega), LinearMap.BilinForm.mem_orthogonal_iff]
      intro u hu
      rcases le_or_gt (2 * (L.r : ℤ) + 1 - (j - 1)) 0 with h3 | h3
      · rw [show (2 * (L.r : ℤ) + 1 - (j - 1)).toNat = 0 by omega, L.flagSub_zero,
          Submodule.mem_bot] at hu
        rw [hu, map_zero, LinearMap.zero_apply]
      · set k := (2 * (L.r : ℤ) + 1 - j).toNat
        have hk : (2 * (L.r : ℤ) + 1 - (j - 1)).toNat = k + 1 := by omega
        rw [hk] at hu
        have hXu := hX.2.1 k (by omega) u hu
        have h0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hv) _ hXu
        change bform L.QV (X u) v = 0 at h0
        have h' : bform L.QV u (-(X v)) = 0 := by rw [← h0]; exact (hskew u v).symm
        rwa [map_neg, neg_eq_zero] at h'

end Chain

/-! ## `exp : 𝔲 → U(F)` and `log : U(F) → 𝔲` -/

section Unipotent

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-- **`u − 1` lowers the full flag** for `u ∈ N` (`sub_apply_mem_orthogonal` for the upper half). -/
theorem sub_one_mem_chainFil_of_mem_Nset {n : (Module.End F L.V)ˣ} (hn : n ∈ L.Nset) :
    (n : Module.End F L.V) - 1 ∈ chainFil L.flagChain 1 := by
  intro j v hv
  change (n : Module.End F L.V) v - v ∈ _
  unfold flagChain at hv ⊢
  by_cases h1 : j ≤ L.r
  · rw [ite_eq_left h1] at hv
    rw [ite_eq_left (by omega)]
    rcases le_or_gt j 0 with h0 | h0
    · rw [show j.toNat = 0 by omega, L.flagSub_zero, Submodule.mem_bot] at hv
      rw [hv, map_zero, sub_zero]
      exact zero_mem _
    · exact hn.2.1 (j - 1).toNat (by omega) v
        (by rwa [show (j - 1).toNat + 1 = j.toNat by omega])
  · rw [ite_eq_right h1] at hv
    by_cases h2 : j = L.r + 1
    · subst h2
      rw [ite_eq_left (by omega), show ((L.r : ℤ) + 1 - 1).toNat = L.r by omega]
      exact hn.2.2 v (by rwa [show (2 * (L.r : ℤ) + 1 - (L.r + 1)).toNat = L.r by omega] at hv)
    · rw [ite_eq_right (by omega)]
      rcases le_or_gt (2 * (L.r : ℤ) + 1 - (j - 1)) 0 with h3 | h3
      · rw [show (2 * (L.r : ℤ) + 1 - (j - 1)).toNat = 0 by omega, L.flagSub_zero,
          LinearMap.BilinForm.orthogonal_bot]
        exact Submodule.mem_top
      · rw [show (2 * (L.r : ℤ) + 1 - (j - 1)).toNat = (2 * (L.r : ℤ) + 1 - j).toNat + 1 by
          omega]
        exact L.sub_apply_mem_orthogonal hn (by omega) hv

/-- `ℚ`-algebra structure of `End V` (that of `Module.End F V`). -/
local instance : Algebra ℚ L.EndV := inferInstanceAs (Algebra ℚ (Module.End F L.V))

local instance : IsScalarTower ℚ F L.EndV :=
  inferInstanceAs (IsScalarTower ℚ F (Module.End F L.V))

/-- The embedding `U(F) → GL(V)`. -/
abbrev ubarIncl : ↥L.Ubar →* L.EndVˣ := L.SOV.subtype.comp L.Ubar.subtype

theorem isEmbedding_ubarIncl : IsEmbedding L.ubarIncl :=
  IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

theorem mem_chainFil_of_mem_lieU {N : L.EndV} (hN : N ∈ L.lieU) :
    L.asV N ∈ chainFil L.flagChain 1 :=
  L.lieN_le_chainFil hN

/-- **Uniform nilpotency on `𝔲`**: `N^{2r+1} = 0`. -/
theorem pow_eq_zero_of_mem_lieU {N : L.EndV} (hN : N ∈ L.lieU) : N ^ (2 * L.r + 1) = 0 := by
  have h := pow_mem_of_filtration_one (chainFil L.flagChain) (fun _ _ _ _ => mul_mem_chainFil)
    one_mem_chainFil (L.mem_chainFil_of_mem_lieU hN) (2 * L.r + 1)
  rw [show (((2 * L.r + 1 : ℕ)) : ℤ) = 2 * L.r + 1 by push_cast; ring,
    L.chainFil_flagChain_eq_bot, Submodule.mem_bot] at h
  exact h

theorem mem_Nset_of_mem_Ubar (u : ↥L.Ubar) : ((u : ↥L.SOV) : L.EndVˣ) ∈ L.Nset := by
  have h : ((u : ↥L.SOV) : L.EndVˣ) ∈ L.UV := Subgroup.mem_subgroupOf.1 u.2
  rw [L.UV_eq_NsetSub] at h
  exact h

/-- **Uniform unipotency on `U(F)`**: `(u − 1)^{2r+1} = 0`. -/
theorem sub_one_pow_eq_zero_of_mem_Ubar (u : ↥L.Ubar) :
    ((L.ubarIncl u : L.EndV) - 1) ^ (2 * L.r + 1) = 0 := by
  have h := pow_mem_of_filtration_one (chainFil L.flagChain) (fun _ _ _ _ => mul_mem_chainFil)
    one_mem_chainFil (L.sub_one_mem_chainFil_of_mem_Nset (L.mem_Nset_of_mem_Ubar u))
    (2 * L.r + 1)
  rw [show (((2 * L.r + 1 : ℕ)) : ℤ) = 2 * L.r + 1 by push_cast; ring,
    L.chainFil_flagChain_eq_bot, Submodule.mem_bot] at h
  exact h

/-- **`e^N ∈ U(F)` for `N ∈ 𝔲`**: `e^N` is an isometry (`N` is skew), has determinant `1`, and
`e^N − 1` lowers the full flag. -/
theorem exists_Ubar_eq_exp {N : L.EndV} (hN : N ∈ L.lieU) :
    ∃ u : ↥L.Ubar, (L.ubarIncl u : L.EndV) = exp N := by
  set NV : Module.End F L.V := L.asV N
  have hnil : IsNilpotent NV := ⟨_, L.pow_eq_zero_of_mem_lieU hN⟩
  have hskew : LinearMap.IsAdjointPair (bform L.QV) (bform L.QV) ⇑NV ⇑(-NV) :=
    (LinearMap.mem_skewAdjointSubmodule (B := bform L.QV) NV).1 hN.1
  have horth := isOrthogonal_exp_of_isAdjointPair hnil hskew
  have hdet := det_exp_eq_one_of_isAdjointPair L.isNondeg_QV hnil hskew
  set e : (Module.End F L.V)ˣ := TauCeti.nilpotentExpUnit hnil
  have he : (e : Module.End F L.V) = exp NV := TauCeti.coe_nilpotentExpUnit hnil
  have hSO : e ∈ SOu L.QV := by
    refine ⟨fun v => ?_, ?_⟩
    · change L.QV ((e : Module.End F L.V) v) = L.QV v
      rw [← bform_self, ← bform_self (Q := L.QV) v, he]
      exact horth v v
    · change LinearMap.det (e : Module.End F L.V) = 1
      rw [he]
      exact hdet
  have hfil := exp_sub_one_mem_of_filtration (chainFil L.flagChain)
    (chainFil_anti L.flagChain_mono) (fun _ _ _ _ => mul_mem_chainFil) one_mem_chainFil
    (L.mem_chainFil_of_mem_lieU hN) hnil
  obtain ⟨h1, h2⟩ := L.flag_conditions_of_mem_chainFil hfil
  have hNs : e ∈ L.Nset := by
    refine ⟨hSO, fun k hk v hv => ?_, fun v hv => ?_⟩
    · have := h1 k hk v hv
      rwa [LinearMap.sub_apply, one_apply_eq_self, ← he] at this
    · have := h2 v hv
      rwa [LinearMap.sub_apply, one_apply_eq_self, ← he] at this
  exact ⟨⟨⟨e, hSO⟩, Subgroup.mem_subgroupOf.2 (Subgroup.subset_closure hNs)⟩, he⟩

/-- **`log u ∈ 𝔲` for `u ∈ U(F)`**: `log u` is skew (`u` is a unipotent isometry) and lowers the
full flag (`u − 1` does). -/
theorem log_mem_lieU (u : ↥L.Ubar) : log (L.ubarIncl u : L.EndV) ∈ L.lieU := by
  set u' : (Module.End F L.V)ˣ := ((u : ↥L.SOV) : L.EndVˣ)
  have hn : u' ∈ L.Nset := L.mem_Nset_of_mem_Ubar u
  have hnil : IsNilpotent ((u' : Module.End F L.V) - 1) :=
    ⟨_, L.sub_one_pow_eq_zero_of_mem_Ubar u⟩
  have hskew := isAdjointPair_log_of_isOrthogonal (B := bform L.QV) hnil
    (isOrthogonal_of_mem_SOu hn.1)
  have hfil := L.sub_one_mem_chainFil_of_mem_Nset hn
  have hlog := log_sub_log_sub_mem_of_filtration (chainFil L.flagChain)
    (chainFil_anti L.flagChain_mono) (fun _ _ _ _ => mul_mem_chainFil) one_mem_chainFil le_rfl
    (a := 1) (by simp) (by simpa using hfil) (by simp) hnil
  rw [log_one, sub_zero] at hlog
  have hlog1 : log (u' : Module.End F L.V) ∈ chainFil L.flagChain 1 := by
    have := add_mem (chainFil_anti L.flagChain_mono (show (1 : ℤ) ≤ 1 + 1 by norm_num) hlog) hfil
    simpa using this
  obtain ⟨h1, h2⟩ := L.flag_conditions_of_mem_chainFil hlog1
  exact ⟨(LinearMap.mem_skewAdjointSubmodule (B := bform L.QV) _).2 hskew, h1, h2⟩

/-- **`exp : 𝔲 → U(F)` is a homeomorphism**, with inverse the finite logarithm. -/
theorem exists_homeomorph_lieU_Ubar :
    ∃ e : ↥L.lieU ≃ₜ ↥L.Ubar, (∀ N, (L.ubarIncl (e N) : L.EndV) = exp (N : L.EndV)) ∧
      ∀ u, ((e.symm u : ↥L.lieU) : L.EndV) = log (L.ubarIncl u : L.EndV) :=
  exists_homeomorph_exp_of_unipotent L.lieU L.ubarIncl L.isEmbedding_ubarIncl
    (fun _ hN => L.pow_eq_zero_of_mem_lieU hN) L.sub_one_pow_eq_zero_of_mem_Ubar
    (fun _ hN => L.exists_Ubar_eq_exp hN) L.log_mem_lieU

/-- **The measure `μ𝔲` of `W1Input`** (Waldspurger 2010 §1.2: "en inversant le procédé ci-dessus,
on munit aussi `u(F)` d'une mesure"): for every Haar measure `μU` on `U(F)` there is an additive
Haar measure `μ𝔲` on `𝔲(F)` with `μ𝔲(S) = μU(e^S)` for every measurable `S` in a neighbourhood
of `0` (the proof gives all of `𝔲(F)`). -/
theorem exists_isAddHaarMeasure_lieU_eq_expA_image (μU : Measure ↥L.Ubar) [μU.IsHaarMeasure] :
    ∃ μ𝔲 : Measure ↥L.lieU, μ𝔲.IsAddHaarMeasure ∧ ∃ O ∈ 𝓝 (0 : ↥L.lieU),
      ∀ S : Set ↥L.lieU, MeasurableSet S → S ⊆ O →
        μ𝔲 S = μU {u | ∃ N ∈ S, ((((u : ↥L.SOV) : L.EndVˣ)) : L.EndV) = expA F (N : L.EndV)} := by
  obtain ⟨e, he, he'⟩ := L.exists_homeomorph_lieU_Ubar
  obtain ⟨h1, -, -, -, -⟩ := submodule_topology L.lieU
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : T2Space L.EndV := t2Space_of_moduleTopology F L.EndV
  have hexpA : ∀ N : ↥L.lieU, expA F (N : L.EndV) = exp (N : L.EndV) := fun N =>
    expA_eq_exp_of_isNilpotent ⟨_, L.pow_eq_zero_of_mem_lieU N.2⟩
  refine ⟨μU.map e.symm, isAddHaarMeasure_map_symm_of_unipotent L.lieU L.ubarIncl
    (fun _ hN => L.pow_eq_zero_of_mem_lieU hN) L.sub_one_pow_eq_zero_of_mem_Ubar e he he'
    (chainFil L.flagChain) (chainFil_anti L.flagChain_mono) (fun _ _ _ _ => mul_mem_chainFil)
    one_mem_chainFil (fun _ hN => L.mem_chainFil_of_mem_lieU hN) (2 * L.r + 1)
    (by exact_mod_cast L.chainFil_flagChain_eq_bot) μU, Set.univ, univ_mem,
    fun S hS _ => ?_⟩
  rw [Measure.map_apply e.symm.continuous.measurable hS]
  congr 1
  ext u
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine ⟨fun h => ⟨_, h, by rw [hexpA, ← he, Homeomorph.apply_symm_apply]; rfl⟩, ?_⟩
  rintro ⟨N, hN, hu⟩
  have : u = e N := L.isEmbedding_ubarIncl.injective (Units.ext (by
    change (((u : ↥L.SOV) : L.EndVˣ) : L.EndV) = _
    rw [hu, hexpA, he]))
  rwa [this, Homeomorph.symm_apply_apply]

end Unipotent

/-! ## `exp : 𝔥 → H(F)` near `0` -/

section Reductive

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

theorem zV_zero_ne_zero : L.zV 0 ≠ 0 := fun h => L.aniso (by
  have : L.z 0 = 0 := congrArg Prod.snd h
  rw [this, map_zero])

/-- `X ↦ X ⊕ 0` as a linear map `End W → End V`. -/
def extLieV : L.EndW →ₗ[F] L.EndV := L.extLie

/-- The compression `X ↦ pr_W ∘ X ∘ ι_W`, `End V → End W` (a left inverse of `extLieV`). -/
def comprW : L.EndV →ₗ[F] L.EndW where
  toFun X := (LinearMap.fst F L.W L.Zs).comp ((L.asV X).comp (LinearMap.inl F L.W L.Zs))
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

theorem comprW_extLieV (Y : L.EndW) : L.comprW (L.extLieV Y) = Y :=
  LinearMap.ext fun _ => rfl

theorem extGrp_eq (g : Module.End F L.W) :
    L.extGrp g = L.extLie g + 1 - L.extLie 1 := by
  ext ⟨w, z⟩ <;> simp [extGrp_apply, extLie_apply]

theorem extLie_mul (A B : Module.End F L.W) : L.extLie (A * B) = L.extLie A * L.extLie B := by
  ext ⟨w, z⟩ <;> simp [extLie_apply]

theorem extLie_pow_succ (A : Module.End F L.W) (n : ℕ) :
    L.extLie (A ^ (n + 1)) = L.extLie A ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [_root_.pow_succ, L.extLie_mul, ih, ← _root_.pow_succ]

/-- **`e^{X ⊕ 0} = e^X ⊕ 1`** for `X ∈ End W` near `0`. -/
theorem eventually_expA_extLie :
    ∀ᶠ Y in 𝓝 (0 : L.EndW), expA F (L.extLieV Y) = L.ofV (L.extGrp (expA F Y)) := by
  have : T2Space L.EndV := t2Space_of_moduleTopology F L.EndV
  obtain ⟨UW, hUW, hW⟩ := expA_hasSum F (A := L.EndW)
  obtain ⟨UV, hUV, hV⟩ := expA_hasSum F (A := L.EndV)
  have hc : Continuous L.extLieV := IsModuleTopology.continuous_of_linearMap _
  have hUV' : L.extLieV ⁻¹' UV ∈ 𝓝 (0 : L.EndW) :=
    hc.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  filter_upwards [hUW, hUV'] with Y hY hY'
  have h1 := ((hW Y hY).map L.extLieV hc).add (hasSum_ite_eq 0 ((1 : L.EndV) - L.extLieV 1))
  have hf : (fun n : ℕ => ((n.factorial : F))⁻¹ • L.extLieV Y ^ n) =
      fun n => (L.extLieV ∘ fun n : ℕ => ((n.factorial : F))⁻¹ • Y ^ n) n +
        (if n = 0 then (1 : L.EndV) - L.extLieV 1 else 0) := by
    funext n
    rcases n with _ | n
    · simp [extLieV]
    · simp only [Function.comp_apply, map_smul, Nat.succ_ne_zero, ite_false, add_zero]
      congr 1
      exact (L.extLie_pow_succ Y n).symm
  have ha : L.ofV (L.extGrp (expA F Y)) = L.extLieV (expA F Y) + (1 - L.extLieV 1) := by
    change L.extGrp (expA F Y) = L.extLie (expA F Y) + (1 - L.extLie 1)
    rw [L.extGrp_eq, add_sub_assoc]
  refine (hV _ hY').unique ?_
  rw [hf]
  rw [ha]
  exact h1

/-- **`e^Y ∈ SO(W)` for `Y ∈ so(W)` near `0`.** -/
theorem eventually_exists_SOW_eq_expA :
    ∀ᶠ Y in 𝓝 (0 : L.EndW), Y ∈ L.soW → ∃ g ∈ L.SOW, (g : L.EndW) = expA F Y := by
  letI : TopologicalSpace (Module.End F L.W) := L.instTopologicalSpaceEndW
  haveI : IsModuleTopology F (Module.End F L.W) := ⟨rfl⟩
  obtain ⟨Ui, hUi, hinv⟩ := expA_mul_expA_neg F (A := L.EndW)
  have hneg : ∀ᶠ Y in 𝓝 (0 : L.EndW), -Y ∈ Ui :=
    (continuous_neg.tendsto' (0 : L.EndW) 0 neg_zero).eventually hUi
  have h1 := eventually_isOrthogonal_expA (F := F) (U := L.W) (bform L.QW)
  have h2 := eventually_det_expA_eq_one (F := F) (U := L.W) L.nondeg
  filter_upwards [h1, h2, hUi, hneg] with Y hY1 hY2 hY3 hY4 hY
  have hskew : LinearMap.IsAdjointPair (bform L.QW) (bform L.QW) ⇑(L.asW Y) ⇑(-(L.asW Y)) :=
    (LinearMap.mem_skewAdjointSubmodule (B := bform L.QW) (L.asW Y)).1 hY
  have e1 : expA F Y * expA F (-Y) = 1 := hinv Y hY3
  have e2 : expA F (-Y) * expA F Y = 1 := by
    have := hinv (-Y) hY4; rwa [neg_neg] at this
  refine ⟨⟨expA F Y, expA F (-Y), e1, e2⟩, ⟨fun w => ?_, ?_⟩, rfl⟩
  · change L.QW ((expA F Y : Module.End F L.W) w) = L.QW w
    rw [← bform_self, ← bform_self (Q := L.QW) w]
    exact hY1 hskew w w
  · exact hY2 hskew

/-- `𝔥 = so(W) ⊕ 0 ⊆ End V`. -/
def lieHV : Submodule F L.EndV := L.soW.toSubmodule.map L.extLieV

/-- The embedding `H(F) → GL(V)`. -/
abbrev hbarIncl : ↥L.Hbar' →* L.EndVˣ := L.SOV.subtype.comp L.Hbar'.subtype

theorem mem_HV_of_hbar (h : ↥L.Hbar') : (L.hbarIncl h) ∈ L.HV := Subgroup.mem_subgroupOf.1 h.2

/-- **`e^X ∈ H(F)` for `X ∈ 𝔥` near `0`.** -/
theorem eventually_exists_hbar_eq_expA :
    ∀ᶠ X in 𝓝 (0 : L.EndV), X ∈ L.lieHV → ∃ h : ↥L.Hbar', (L.hbarIncl h : L.EndV) = expA F X := by
  have hc : Continuous L.comprW := IsModuleTopology.continuous_of_linearMap _
  have ht : Filter.Tendsto L.comprW (𝓝 0) (𝓝 0) := hc.tendsto' 0 0 (map_zero _)
  filter_upwards [ht.eventually L.eventually_exists_SOW_eq_expA,
    ht.eventually L.eventually_expA_extLie] with X h1 h2 hX
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hX
  rw [comprW_extLieV] at h1 h2
  obtain ⟨g, hg, hge⟩ := h1 hY
  refine ⟨⟨⟨L.extU g, L.extU_mem_SOu hg⟩, Subgroup.mem_subgroupOf.2 ⟨g, hg, rfl⟩⟩, ?_⟩
  change L.extGrp (L.asW (g : L.EndW)) = _
  rw [h2]
  change L.extGrp (g : L.EndW) = L.extGrp (expA F Y)
  rw [hge]
  rfl

theorem algebraMap_apply_endV (t : F) (v : L.V) : L.asV (algebraMap F L.EndV t) v = t • v :=
  Module.algebraMap_end_apply _ _ _ t v

/-- The block subalgebra: `X` preserves `W` and acts on `D ⊕ Z` by a scalar. -/
def blockSub : Subalgebra F L.EndV where
  carrier := {X | (∀ w : L.W, (L.asV X (w, 0)).2 = 0) ∧
    ∃ t : F, ∀ z : L.Zs, L.asV X (0, z) = t • ((0, z) : L.V)}
  mul_mem' := by
    rintro X Y ⟨hX1, t, hXt⟩ ⟨hY1, u, hYu⟩
    refine ⟨fun w => ?_, u * t, fun z => ?_⟩
    · change (L.asV X (L.asV Y (w, 0))).2 = 0
      have e : L.asV Y (w, 0) = ((L.asV Y (w, 0)).1, 0) := Prod.ext rfl (hY1 w)
      rw [e]; exact hX1 _
    · change L.asV X (L.asV Y (0, z)) = _
      rw [hYu, map_smul, hXt, smul_smul]
  add_mem' := by
    rintro X Y ⟨hX1, t, hXt⟩ ⟨hY1, u, hYu⟩
    refine ⟨fun w => ?_, t + u, fun z => ?_⟩
    · change (L.asV X (w, 0) + L.asV Y (w, 0)).2 = 0
      rw [Prod.snd_add, hX1, hY1, add_zero]
    · change L.asV X (0, z) + L.asV Y (0, z) = _
      rw [hXt, hYu, add_smul]
  algebraMap_mem' c := ⟨fun w => by rw [algebraMap_apply_endV]; simp, c, fun z => by
    rw [algebraMap_apply_endV]⟩

/-- **The logarithm of `F^× H(F)` near `1` lies in `𝔥 ⊕ F`**: if `c · h = e^W` with `h ∈ H(F)`
and `W` near `0`, then `W − t ∈ so(W) ⊕ 0` for a scalar `t`. -/
theorem eventually_sub_algebraMap_mem_lieHV :
    ∀ᶠ W in 𝓝 (0 : L.EndV), ∀ (c : F) (h : ↥L.Hbar'), c • (L.hbarIncl h : L.EndV) = expA F W →
      ∃ t : F, W - algebraMap F L.EndV t ∈ L.lieHV := by
  letI : TopologicalSpace (Module.End F L.V) := L.instTopologicalSpaceEndV
  haveI : IsModuleTopology F (Module.End F L.V) := ⟨rfl⟩
  have hz0 := L.zV_zero_ne_zero
  obtain ⟨f, hf, -⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (R := F) (p := ⊥)
    (by simpa using hz0) inferInstance
  set ℓ₀ : L.V →ₗ[F] F := (f (L.zV 0))⁻¹ • f
  have hℓ₀ : ℓ₀ (L.zV 0) = 1 := by simp [ℓ₀, hf]
  set ℓ : L.EndV →ₗ[F] F := ℓ₀ ∘ₗ (LinearMap.applyₗ (L.zV 0) : Module.End F L.V →ₗ[F] L.V)
  set a : L.EndV →ₗ[F] L.EndV := (Algebra.linearMap F L.EndV) ∘ₗ ℓ
  set δ : L.EndV →ₗ[F] L.EndV := LinearMap.id - a
  have hℓc : Continuous ℓ := IsModuleTopology.continuous_of_linearMap ℓ
  have hac : Continuous a := IsModuleTopology.continuous_of_linearMap a
  have hδc : Continuous δ := IsModuleTopology.continuous_of_linearMap δ
  set Ifix : Submodule F L.EndV :=
    { carrier := {X | ∀ z : L.Zs, L.asV X (0, z) = 0}
      add_mem' := fun {X Y} hX hY z => by
        change L.asV X (0, z) + L.asV Y (0, z) = 0; rw [hX, hY, add_zero]
      zero_mem' := fun z => rfl
      smul_mem' := fun c X hX z => by
        change c • L.asV X (0, z) = 0; rw [hX, smul_zero] }
  obtain ⟨U1, hU1, hsub⟩ := exists_nhds_mem_of_expA_mem F (A := L.EndV)
  obtain ⟨U2, hU2, hadd⟩ := expA_add_of_commute F (A := L.EndV)
  obtain ⟨U3, hU3, hI⟩ := exists_nhds_expA_sub_expA_mem (F := F) Ifix
  obtain ⟨U4, hU4, hinvF⟩ := expA_mul_expA_neg F (A := F)
  have hT : ∀ᶠ t in 𝓝 (0 : F), expA F (algebraMap F L.EndV t) =
      algebraMap F L.EndV (expA F t) ∧ expA F t * expA F (-t) = 1 :=
    (eventually_expA_algebraMap F (A := L.EndV)).and (Filter.eventually_of_mem hU4 hinvF)
  have hsk := eventually_isAdjointPair_neg_of_isOrthogonal_expA (F := F) (U := L.V) (bform L.QV)
  have tδ : Filter.Tendsto δ (𝓝 0) (𝓝 0) := hδc.tendsto' 0 0 (map_zero _)
  have ta : Filter.Tendsto a (𝓝 0) (𝓝 0) := hac.tendsto' 0 0 (map_zero _)
  have tℓ : Filter.Tendsto ℓ (𝓝 0) (𝓝 0) := hℓc.tendsto' 0 0 (map_zero _)
  filter_upwards [hU1, tδ hU2, ta hU2, tδ hU3, tℓ.eventually hT, tδ.eventually hsk]
    with W hW1 hW2 hW3 hW4 hW5 hW6 c h hcW
  obtain ⟨hSO, hz, hw⟩ := L.mem_HV_iff.1 (L.mem_HV_of_hbar h)
  set t := ℓ W
  set W' := δ W
  have hW'e : W' = W - algebraMap F L.EndV t := rfl
  -- `W` is block diagonal with a scalar on `D ⊕ Z`
  have hblk : expA F W ∈ L.blockSub := by
    rw [← hcW]
    refine ⟨fun w => ?_, c, fun z => ?_⟩
    · change c • (L.asV (L.hbarIncl h : L.EndV) (w, 0)).2 = 0
      rw [hw, smul_zero]
    · change c • L.asV (L.hbarIncl h : L.EndV) (0, z) = _
      rw [hz]
  obtain ⟨hWw, t₀, hWt⟩ := hsub W hW1 _ hblk
  have ht : t = t₀ := by
    change ℓ₀ (L.asV W (L.zV 0)) = t₀
    rw [show L.zV 0 = ((0, L.z 0) : L.V) from rfl, hWt, map_smul, ← show L.zV 0 =
      ((0, L.z 0) : L.V) from rfl, hℓ₀, smul_eq_mul, mul_one]
  have hW'z : ∀ z, L.asV W' (0, z) = 0 := fun z => by
    change L.asV W (0, z) - L.asV (algebraMap F L.EndV t) (0, z) = 0
    rw [hWt, algebraMap_apply_endV, ht, sub_self]
  have hW'w : ∀ w, (L.asV W' (w, 0)).2 = 0 := fun w => by
    change (L.asV W (w, 0) - L.asV (algebraMap F L.EndV t) (w, 0)).2 = 0
    rw [algebraMap_apply_endV, Prod.snd_sub, hWw]
    simp
  -- `e^{W'}` fixes `D ⊕ Z`
  have hfix : ∀ z, L.asV (expA F W') (0, z) = (0, z) := fun z => by
    have hmem := hI 0 (mem_of_mem_nhds hU3) W' hW4 (fun n => by
      rcases n with _ | n
      · simp only [pow_zero, sub_self]; exact Ifix.zero_mem
      · intro z'
        rw [zero_pow (Nat.succ_ne_zero n), sub_zero, _root_.pow_succ]
        change L.asV (W' ^ n) (L.asV W' (0, z')) = 0
        rw [hW'z, map_zero])
    have := hmem z
    rw [expA_zero_eq_one] at this
    change L.asV (expA F W') (0, z) - (0, z) = 0 at this
    exact sub_eq_zero.1 this
  -- `e^W = e^{W'} e^t`
  set s := expA F t
  have hsplit : expA F W = expA F W' * algebraMap F L.EndV s := by
    have e : W = W' + a W := by rw [hW'e]; simp [a, t]
    conv_lhs => rw [e]
    rw [hadd _ hW2 _ hW3 (Algebra.commutes t W').symm]
    exact congrArg (expA F W' * ·) hW5.1
  have hs0 : s ≠ 0 := left_ne_zero_of_mul_eq_one hW5.2
  have hcs : c = s := by
    have h1 := congrArg (fun X : L.EndV => L.asV X (L.zV 0)) (hcW.trans hsplit)
    change c • L.asV (L.hbarIncl h : L.EndV) (0, L.z 0) =
      L.asV (expA F W') (L.asV (algebraMap F L.EndV s) (0, L.z 0)) at h1
    rw [hz, algebraMap_apply_endV, map_smul, hfix] at h1
    exact smul_left_injective F (show ((0, L.z 0) : L.V) ≠ 0 from hz0) h1
  have hexpW' : expA F W' = (L.hbarIncl h : L.EndV) := by
    have h1 := hcW.trans hsplit
    rw [← Algebra.commutes, ← Algebra.smul_def, hcs] at h1
    exact (smul_right_injective _ hs0 h1).symm
  -- `W'` is skew
  have hskew : LinearMap.IsAdjointPair (bform L.QV) (bform L.QV) ⇑(L.asV W') ⇑(-(L.asV W')) := by
    refine hW6 ?_
    have := isOrthogonal_of_mem_SOu hSO
    change (bform L.QV).IsOrthogonal (L.asV (expA F W'))
    rw [hexpW']; exact this
  -- `W' = Y ⊕ 0` with `Y ∈ so(W)`
  refine ⟨t, L.comprW W', ?_, ?_⟩
  · refine (LinearMap.mem_skewAdjointSubmodule (B := bform L.QW) (L.asW (L.comprW W'))).2 ?_
    intro w w'
    have := hskew (w, 0) (w', 0)
    rw [bform_prod, bform_prod] at this
    have e1 : (L.asV W' (w, 0)).2 = 0 := hW'w w
    have e2 : ((-(L.asV W')) (w', 0)).2 = 0 := by
      rw [LinearMap.neg_apply, Prod.snd_neg, hW'w, neg_zero]
    rw [e1, e2] at this
    have key : bform L.QW (L.asV W' (w, 0)).1 w' = bform L.QW w (-(L.asV W' (w', 0)).1) := by
      simpa using this
    change bform L.QW (L.asV W' (w, 0)).1 w' = bform L.QW w (-(L.asV W' (w', 0)).1)
    exact key
  · change L.extLie (L.asW (L.comprW W')) = L.asV W'
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, z⟩ := v
    change (L.asW (L.comprW W') w, (0 : L.Zs)) = L.asV W' (w, z)
    have e : ((w, z) : L.V) = (w, 0) + (0, z) := by simp
    rw [e, map_add, hW'z, add_zero]
    exact Prod.ext rfl (hW'w w).symm

theorem comprW_mem_soW {X : L.EndV} (hX : X ∈ L.lieHV) : L.comprW X ∈ L.soW := by
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hX
  rw [comprW_extLieV]; exact hY

theorem extLieV_comprW {X : L.EndV} (hX : X ∈ L.lieHV) : L.extLieV (L.comprW X) = X := by
  obtain ⟨Y, -, rfl⟩ := Submodule.mem_map.1 hX
  rw [comprW_extLieV]

/-- `so(W) ≅ 𝔥 = so(W) ⊕ 0 ⊆ End V`, `Y ↦ Y ⊕ 0`. -/
def soWEquiv : ↥L.soW ≃L[F] ↥L.lieHV where
  toFun Y := ⟨L.extLieV Y, Submodule.mem_map_of_mem Y.2⟩
  invFun X := ⟨L.comprW X, L.comprW_mem_soW X.2⟩
  left_inv Y := Subtype.ext (L.comprW_extLieV Y)
  right_inv X := Subtype.ext (L.extLieV_comprW X.2)
  map_add' Y Y' := Subtype.ext (by
    change L.extLieV ((Y : L.EndW) + Y') = L.extLieV Y + L.extLieV Y'
    exact map_add _ _ _)
  map_smul' c Y := Subtype.ext (by
    change L.extLieV (c • (Y : L.EndW)) = c • L.extLieV Y
    exact map_smul _ _ _)
  continuous_toFun := Continuous.subtype_mk
    ((IsModuleTopology.continuous_of_linearMap L.extLieV).comp continuous_subtypeVal) _
  continuous_invFun := Continuous.subtype_mk
    ((IsModuleTopology.continuous_of_linearMap L.comprW).comp continuous_subtypeVal) _

/-- **The measure `μ𝔥` of `W1Input`** (Waldspurger 2010 §1.2: the exponential is a
measure-preserving homeomorphism near `0` for compatible measures): for every Haar measure `μH` on
`H(F)` there is an additive Haar measure `μ𝔥` on `𝔥(F) = so(W)` with `μ𝔥(S) = μH(e^{S ⊕ 0})` for
measurable `S` near `0`. -/
theorem exists_isAddHaarMeasure_soW_eq_expA_image (μH : Measure ↥L.Hbar') [μH.IsHaarMeasure] :
    ∃ μ𝔥 : Measure ↥L.soW, μ𝔥.IsAddHaarMeasure ∧ ∃ O ∈ 𝓝 (0 : ↥L.soW),
      ∀ S : Set ↥L.soW, MeasurableSet S → S ⊆ O →
        μ𝔥 S = μH {h | ∃ Y ∈ S, ((((h : ↥L.SOV) : L.EndVˣ)) : L.EndV) =
          expA F (L.ofV (L.extLie (L.asW (Y : L.EndW))))} := by
  have hz0 := L.zV_zero_ne_zero
  obtain ⟨f, hf, -⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (R := F) (p := ⊥)
    (by simpa using hz0) inferInstance
  set ℓ : L.EndV →ₗ[F] F :=
    ((f (L.zV 0))⁻¹ • f) ∘ₗ (LinearMap.applyₗ (L.zV 0) : Module.End F L.V →ₗ[F] L.V)
  have hℓ : ∀ h : ↥L.Hbar', ℓ (L.hbarIncl h : L.EndV) = 1 := fun h => by
    obtain ⟨-, hz, -⟩ := L.mem_HV_iff.1 (L.mem_HV_of_hbar h)
    change ((f (L.zV 0))⁻¹ • f) (L.asV (L.hbarIncl h : L.EndV) (0, L.z 0)) = 1
    rw [hz]
    change (f (L.zV 0))⁻¹ * f (L.zV 0) = 1
    exact inv_mul_cancel₀ hf
  have hj : IsEmbedding fun h : ↥L.Hbar' => ((L.hbarIncl h : L.EndVˣ) : L.EndV) :=
    (isEmbedding_units_val F).comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have h𝔤 : ∀ t : F, algebraMap F L.EndV t ∈ L.lieHV → t = 0 := by
    intro t ht
    obtain ⟨Y, -, hY⟩ := Submodule.mem_map.1 ht
    have := congrArg (fun X : L.EndV => L.asV X (L.zV 0)) hY
    change L.extLie (L.asW Y) (L.zV 0) = L.asV (algebraMap F L.EndV t) (L.zV 0) at this
    rw [L.extLie_apply_of_fst_eq_zero (L.asW Y) (L.fst_zV 0), algebraMap_apply_endV] at this
    exact (smul_eq_zero.1 this.symm).resolve_right hz0
  obtain ⟨h1, -, -, h2, -⟩ := submodule_topology L.lieHV
  letI : MeasurableSpace ↥L.lieHV := borel _
  haveI : BorelSpace ↥L.lieHV := ⟨rfl⟩
  obtain ⟨μ, hμ, U, hU, hμU⟩ := exists_isAddHaarMeasure_eq_expA_image_of_dual L.hbarIncl hj ℓ hℓ
    L.lieHV h𝔤 L.eventually_exists_hbar_eq_expA L.eventually_sub_algebraMap_mem_lieHV μH
  set E := L.soWEquiv
  refine ⟨μ.map E.symm, E.symm.isAddHaarMeasure_map μ, E ⁻¹' U,
    E.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hU), fun S hS hSO => ?_⟩
  have hpre : E.symm ⁻¹' S = E '' S := Set.ext fun X =>
    ⟨fun h => ⟨E.symm X, h, E.apply_symm_apply X⟩, by
      rintro ⟨Y, hY, rfl⟩; simpa using hY⟩
  rw [Measure.map_apply E.symm.continuous.measurable hS, hpre]
  have hES : MeasurableSet (E '' S) :=
    E.toHomeomorph.measurableEmbedding.measurableSet_image.2 hS
  rw [hμU _ hES (Set.image_subset_iff.2 hSO)]
  congr 1
  ext h
  constructor
  · rintro ⟨_, ⟨Y, hY, rfl⟩, hh⟩
    exact ⟨Y, hY, hh⟩
  · rintro ⟨Y, hY, hh⟩
    exact ⟨E Y, ⟨Y, hY, rfl⟩, hh⟩

/-! ## Assembly -/

/-- **A `W1Input` exists for `W` a hyperbolic plane** (Waldspurger 2010 §7.2 data: `ξ_i`, the
special lattices, the Haar measures on `G(F)`, `U(F)`, `H(F)`, `U(F)H(F)` with `d(uh) = du dh`,
the quotient measure, the Lie-algebra measures `μ𝔥`, `μ𝔲` compatible with `exp`, and `ν(T) dY`):
`nonempty_w1Input_of_isHypPlane_of_lie` with `exists_isAddHaarMeasure_soW_eq_expA_image` and
`exists_isAddHaarMeasure_lieU_eq_expA_image`. -/
theorem nonempty_w1Input_of_isHypPlane (ψ : NontrivialAddChar F) (hW : IsHypPlane L.QW) :
    Nonempty (L.W1Input ψ) :=
  L.nonempty_w1Input_of_isHypPlane_of_lie ψ hW
    (fun μH hμH => by haveI := hμH; exact L.exists_isAddHaarMeasure_soW_eq_expA_image μH)
    (fun μU hμU => by haveI := hμU; exact L.exists_isAddHaarMeasure_lieU_eq_expA_image μU)

end Reductive

end LuoDatum

end GSpinGGP
