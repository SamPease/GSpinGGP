/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GLLiftModulus
import GSpinGGP.GGP.GLLiftTopology
import GSpinGGP.GGP.MirabolicLevi
import GSpinGGP.TraceFormula.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.RegularCharacter
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular

/-!
# Topology and modular character of the stabilizer `H_{Q̄}`

Notation of `GSpinGGP.GGP.MirabolicLevi`: `D = d.auxStab` is the group `H_{Q̄}` of
Thesis (9.3.14), `m = dim W̃`, `r = dim (Z' ∩ Ṽ)`.  Over a local field:

* `D` is closed in `GSpin(Ṽ)`, and `auxLeviProj : D → GL_r × GSpin(W̃)` is an open quotient map
  (`GGPData.isClosed_auxStab`, `GGPData.isOpenQuotientMap_auxLeviProj`).
* **The modular character of `D` is `|det A|^{m + r}`**, `A` the component in `GL_r`
  (`GGPData.modularCharacter_auxStab`): the kernel of `auxLeviProj` is the unipotent radical of the
  stabilizer of `Z' ∩ Ṽ`, whose Lie algebra is `(Z' ∩ Ṽ) ⊗ (W̃ ⊕ ⟨z₀⟩) ⊕ ⋀² (Z' ∩ Ṽ)`.  It is
  trivial on `H̃` (`GGPData.modularCharacter_auxH`).
* The graph `auxToG : D → G̃` is a closed embedding (`GGPData.isClosedEmbedding_auxToG`), and `ξ̃`
  is a generic character of the unitriangular component (`GGPData.auxH_xi`).

Everything is stated for every local field, so for the non-archimedean, real and complex cases
alike, including `r = 0` and `W̃ = 0`.
-/

noncomputable section

open CliffordAlgebra Module QuadraticMap Topology MeasureTheory MeasureTheory.Measure TauCeti

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

instance locallyCompactSpace_GSpin_QV : LocallyCompactSpace (GSpin d.QV) :=
  subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin d.QV)

instance locallyCompactSpace_GSpin_QW : LocallyCompactSpace (GSpin d.QW) :=
  subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin d.QW)

instance secondCountableTopology_GSpin_QV : SecondCountableTopology (GSpin d.QV) :=
  subgroup_secondCountableTopology F _ _

instance secondCountableTopology_GSpin_QW : SecondCountableTopology (GSpin d.QW) :=
  subgroup_secondCountableTopology F _ _

/-- `H_{Q̄}` is closed in `GSpin(Ṽ)`.  Unified: every local field. -/
theorem isClosed_auxStab : IsClosed (d.auxStab : Set (GSpin d.QV)) :=
  (isClosed_flagStab d.isHypFrame_aux.stepFlag).preimage (GSpin.continuous_map d.auxEmb d.nondeg_QV)

instance locallyCompactSpace_auxStab : LocallyCompactSpace ↥d.auxStab :=
  d.isClosed_auxStab.locallyCompactSpace

instance secondCountableTopology_auxStab : SecondCountableTopology ↥d.auxStab :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- The Levi subgroup `GL_r × GSpin(W̃) → H_{Q̄}` is continuous. -/
theorem continuous_auxLevi : Continuous d.auxLevi := by
  have h1 := (isClosedEmbedding_glLift d.nondeg_QV d.isHypFrame_flag).continuous
  have h2 : Continuous d.incl := GSpin.continuous_map _ _
  exact ((h1.comp _root_.continuous_fst).mul (h2.comp _root_.continuous_snd)).subtype_mk _

/-! ## 1. The kernel of `H_{Q̄} → GL_r × GSpin(W̃)` -/

/-- The kernel of `auxLeviProj` is the unipotent radical of the stabilizer of `Z' ∩ Ṽ` in
`GSpin(Ṽ)`. -/
theorem auxLeviProj_eq_one_iff {FL : IsotropicFlag d.QV} (hlen : FL.len ≤ 1)
    (htop : FL.top = Submodule.span F (Set.range d.flagE)) (y : ↥d.auxStab) :
    d.auxLeviProj y = 1 ↔ (y : GSpin d.QV) ∈ flagUnip FL := by
  have ht : d.flag.top = FL.top := d.isHypFrame_flag.fullFlag_top.trans htop.symm
  rw [← MonoidHom.mem_ker, mem_ker_auxLeviProj_iff]
  refine ⟨fun ⟨hN, hfix⟩ => mem_flagUnip_of_top_eq ht hN fun v hv => ?_, fun hu => ?_⟩
  · rw [ht, htop] at hv
    exact LinearMap.eqOn_span (f := (specP d.QV y : d.V →ₗ[F] d.V)) (g := LinearMap.id)
      (by rintro _ ⟨k, rfl⟩; exact hfix k) hv
  · have hfix : ∀ v ∈ FL.top, specP d.QV y v = v := fun v hv =>
      specP_eq_self_of_mem_flagUnipSO hlen (flagUnip_le_flagUnipSO FL hu) hv
    exact ⟨mem_flagUnip_of_top_eq ht.symm hu hfix,
      fun k => hfix _ (htop ▸ Submodule.subset_span ⟨k, rfl⟩)⟩

/-- **`H_{Q̄} → GL_r × GSpin(W̃)` is an open quotient map**, `auxLevi` being a continuous section.
Unified: every local field. -/
theorem isOpenQuotientMap_auxLeviProj : IsOpenQuotientMap d.auxLeviProj := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : SecondCountableTopology (GSpin d.QW) := subgroup_secondCountableTopology F _ _
  obtain ⟨FL, hlen, htop, -⟩ := d.isHypFrame_flag.exists_flag_splitting d.nondeg_QV
  refine isOpenQuotientMap_of_section _ d.auxLevi d.continuous_auxLevi d.auxLeviProj_auxLevi ?_
  have h : (d.auxLeviProj.ker : Set ↥d.auxStab) =
      Subtype.val ⁻¹' (flagUnip FL : Set (GSpin d.QV)) :=
    Set.ext (d.auxLeviProj_eq_one_iff (hlen.trans_le (min_le_right _ _)) htop)
  exact h ▸ (isClosed_flagUnip FL).preimage continuous_subtypeVal

/-- `auxProj : H_{Q̄} → GL(Z') × GSpin(W̃)` is continuous.  Unified: every local field. -/
theorem continuous_auxProj : Continuous d.auxProj :=
  (isOpenQuotientMap_flagProj d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux
    d.isHypFrame_aux.stepFlag_len d.isHypFrame_aux.stepFlag_top).continuous.comp
      (((GSpin.continuous_map d.auxEmb d.nondeg_QV).comp continuous_subtypeVal).subtype_mk _)

/-! ## 2. The modular character -/

/-- **The modular character of `H_{Q̄}`**: `δ(y) = |det A|^{m + r}`, with `A` the component of `y`
in `GL(Z' ∩ Ṽ)`, `m = dim W̃` and `r = dim (Z' ∩ Ṽ)`; the convention is `μ(E y⁻¹) = δ(y) μ(E)` for a
left Haar measure `μ`.  Unified: every local field, `|·|` the normalized absolute value. -/
theorem modularCharacter_auxStab (y : ↥d.auxStab) :
    (modularCharacter y : ℝ) =
      absF ((d.auxLeviProj y).1 : Matrix (Fin d.r) (Fin d.r) F).det ^ (d.m + d.r) := by
  obtain ⟨FL, hlen', htop, -⟩ := d.isHypFrame_flag.exists_flag_splitting d.nondeg_QV
  have hlen : FL.len ≤ 1 := hlen'.trans_le (min_le_right _ _)
  have hker := d.auxLeviProj_eq_one_iff hlen htop
  have hN : flagUnip FL ≤ d.auxStab := fun _ hu => d.N_le_auxStab (mem_flagUnip_of_top_eq
    (htop.trans d.isHypFrame_flag.fullFlag_top.symm) hu fun _ hv =>
      specP_eq_self_of_mem_flagUnipSO hlen (flagUnip_le_flagUnipSO FL hu) hv)
  have hP : d.auxStab ≤ flagStab FL := fun y hy => by
    refine (mem_flagStab_iff_of_len_le_one hlen htop).2 fun k => ?_
    rw [d.specP_flagE ⟨y, hy⟩ k]
    exact Submodule.sum_smul_mem _ _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
  -- the frame `flagE`, `flagF` with its complement `W̃ ⊕ ⟨z₀⟩`
  let W := orthFrame d.QV d.flagE d.flagF
  have hF := d.isHypFrame_flag.range_isometry
  have hW := d.isHypFrame_flag.isNondeg_comp_subtype d.nondeg_QV
  have hrank : finrank F W = d.m + 1 := by
    have h := d.isHypFrame_flag.finrank_add
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    change finrank F W + 2 * d.r = _ at h
    omega
  have : LocallyCompactSpace ↥(flagUnip FL) := (isClosed_flagUnip FL).locallyCompactSpace
  borelize ↥(flagUnip FL)
  rw [modularCharacter_eq_mul_conjFlagUnip hN hP d.isOpenQuotientMap_auxLeviProj hker y,
    modularCharacter_prod, modularCharacter_GL_eq_one, d.modularCharacter_GSpin_eq_one,
    one_mul, one_mul, mulEquivHaarChar_conjFlagUnip_eq d.nondeg_QV hW hF hlen htop, hrank]
  have hg : (flagProj d.nondeg_QV hW hF hlen htop ⟨y, hP y.2⟩).1 = (d.auxLeviProj y).1 :=
    eq_of_forall_sum_smul_e_eq d.isHypFrame_flag fun k => by
      rw [← specP_e_of_mem_flagStab, ← specP_flagE]
  rw [hg]
  rcases Nat.eq_zero_or_pos d.r with hr | hr
  · have : IsEmpty (Fin d.r) := by rw [hr]; exact Fin.isEmpty
    rw [Matrix.det_isEmpty, absF_one, one_pow, one_pow]
  · congr 1; omega

/-- **`δ_{H_{Q̄}} = 1` on `H̃`.**  Unified: every local field. -/
theorem modularCharacter_auxH (y : ↥d.auxH) : modularCharacter (y : ↥d.auxStab) = 1 := by
  have hy : (d.auxLeviProj y).1 ∈ upperUnitriangularGroup (Fin d.r) F :=
    d.auxH_eq.le y.2
  apply NNReal.coe_injective
  rw [modularCharacter_auxStab, (UpperUnitriangularGroup.mem_iff.1 hy).det_eq_one, absF_one,
    one_pow, NNReal.coe_one]

/-! ## 3. The graph `H_{Q̄} → G̃` and the character `ξ̃` -/

/-- **`auxToG : H_{Q̄} → G̃` is a closed embedding**: composed with the projection
`G̃ → GSpin(Ṽ)` it is the inclusion of a closed subgroup.  Unified: every local field. -/
theorem isClosedEmbedding_auxToG : IsClosedEmbedding d.auxToG := by
  have hc : Continuous d.auxToG := d.continuous_pair.comp
    ((_root_.continuous_snd.comp d.continuous_auxProj).prodMk continuous_subtypeVal)
  have h : IsProperMap (d.snd ∘ d.auxToG) := by
    rw [show d.snd ∘ d.auxToG = Subtype.val from funext d.snd_auxToG]
    exact d.isClosed_auxStab.isClosedEmbedding_subtypeVal.isProperMap
  exact .of_continuous_injective_isClosedMap hc d.auxToG_injective
    (isProperMap_of_comp_of_t2 hc d.continuous_snd h).isClosedMap

/-- **The character `ξ̃` on `H̃`** is the generic character of the unitriangular component in
`GL(Z')` with all coefficients `ν`.  Unified: every local field. -/
theorem auxH_xi (ψ : NontrivialAddChar F) (y : ↥d.auxH)
    (hy : d.auxToG y ∈ d.H := d.auxToG_mem_H_iff.2 y.2) :
    d.xi ψ.toAddChar ⟨d.auxToG y, hy⟩ =
      UpperUnitriangularGroup.adjacentChar ψ.toAddChar (fun _ => (d.ν : F))
        ⟨(d.auxProj y).1, y.2⟩ := by
  have h : d.snd (d.auxToG y) ∈ d.auxStab := by rw [snd_auxToG]; exact y.1.2
  have e : (⟨_, h⟩ : ↥d.auxStab) = y := Subtype.ext (d.snd_auxToG y)
  rw [xi, d.lam_eq_sum_auxProj ⟨_, hy⟩ h, e, UpperUnitriangularGroup.adjacentChar_apply,
    Finset.mul_sum]

end GGPData

end GSpinGGP
