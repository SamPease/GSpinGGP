/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.W1InputMeasures
import GSpinGGP.TraceFormula.UnipotentExp
import GSpinGGP.Foundations.UnipotentHaar
import GSpinGGP.Foundations.ChainFiltration
import GSpinGGP.Foundations.OrthogonalExp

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
-/

noncomputable section

open MeasureTheory Topology Filter Module IsNilpotent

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
      rw [ite_eq_left le_rfl, ite_eq_right h1, show (2 * (L.r : ℤ) + 1 - (L.r + 1)).toNat = L.r by omega,
        show (L.r : ℤ).toNat = L.r by omega]
      exact L.flagSub_le_orthogonal
    · rw [ite_eq_right (by omega), ite_eq_right h1]
      exact LinearMap.BilinForm.orthogonal_le (L.flagSub_mono (by omega))

theorem flagChain_zero : L.flagChain 0 = ⊥ := by
  rw [flagChain, ite_eq_left (by omega)]
  exact L.flagSub_zero

theorem flagChain_top : L.flagChain (2 * L.r + 1) = ⊤ := by
  rw [flagChain, ite_eq_right (by omega), show (2 * (L.r : ℤ) + 1 - (2 * L.r + 1)).toNat = 0 by omega,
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
Haar measure `μ𝔲` on `𝔲(F)` with `μ𝔲(S) = μU(e^S)` for every measurable `S`. -/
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

end LuoDatum

end GSpinGGP
