/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.LieAudit
import GSpinGGP.Sanity.Witnesses
import GSpinGGP.TraceFormula.CodimOneInduction

/-!
# Sanity checks for `𝓛_π` of an induced representation in codimension one

The datum is `hypWData`: `W` is a hyperbolic plane, `dim V = 3` and `r = 0`, so `H` is a split
torus and `π` is a principal series of a group of type `GL₂`.

* `GGPData.exists_Lsigma_eq_of_HQ_le_AGH`: if `H_Q̄ = A_{G,H}`, then `𝓛_σ` is a positive multiple of
  the scalar product (for every `d`).
* `GGPData.hypW_Lpi_parInd_ne_zero`: `𝓛_π ≠ 0` for every `π` induced from a Borel subgroup of
  `GSpin(V)` and a tempered `σ ≠ 0`. After conjugation the line of `Q̄_V` is not in `W`, and then
  `H_Q̄ = A_{G,H}`.
* `GGPData.hypW_Lsigma_eq_zero`: if `H ⊆ Q̄` and `σ = 1`, the integral `𝓛_σ` is over a space of
  infinite volume, and `𝓛_σ = 0`.
* `GGPData.exists_hypW_Lpi_ne_zero_and_Lsigma_eq_zero`: such a `Q̄` exists, so
  `GGPData.exists_Lpi_parInd_ne_zero_iff` is false without its two hypotheses on `H Q̄`. (Here
  `H Q̄ = Q̄` is neither open nor of null complement.)
-/

open MeasureTheory MeasureTheory.Measure Module QuadraticMap Topology
open scoped InnerProductSpace Pointwise

noncomputable section

namespace GSpinGGP

section Plane

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- The element of `GSpin` of the hyperbolic plane that acts by `(c, c⁻¹)`. -/
private theorem exists_specP_hypForm (c : Fˣ) :
    ∃ x : GSpin (hypForm F 1), ∀ u, specP _ x u = ![c * u 0, (c : F)⁻¹ * u 1] := by
  have hQ (a : Fˣ) : hypForm F 1 ![(a : F), 1] ≠ 0 := by
    rw [Sanity.hypForm_one_apply]; simp
  refine ⟨gspinPair _ (hQ c) (hQ 1), fun u => ?_⟩
  refine (LinearMap.congr_fun (specP_gspinPair (hypForm F 1) (hQ c) (hQ 1)) u).trans ?_
  have hc := c.ne_zero
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  obtain ⟨a, b, rfl⟩ : ∃ a b : F, u = ![a, b] := ⟨u 0, u 1, by ext i; fin_cases i <;> rfl⟩
  rw [mul_apply_eq_comp, quadReflection_apply, quadReflection_apply]
  simp only [QuadraticMap.polar, Sanity.hypForm_one_apply]
  funext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- Every element of `GSpin` of the hyperbolic plane acts by some `(c, c⁻¹)`. -/
private theorem exists_specP_hypForm_eq (x : GSpin (hypForm F 1)) :
    ∃ c : Fˣ, ∀ u, specP _ x u = ![c * u 0, (c : F)⁻¹ * u 1] := by
  obtain ⟨y, hy⟩ := exists_specP_hypForm (Units.mk0 (2 : F) two_ne_zero)
  have hcomm (u) : specP _ x (specP _ y u) = specP _ y (specP _ x u) := by
    have h := isComm_GSpin_of_finrank_eq_two
      (show finrank F (Fin (2 * 1) → F) = 2 from finrank_fin_fun F) x y
    have h' := congrArg (fun z => specP (hypForm F 1) z u) h
    simp only [map_mul] at h'
    exact h'
  have h3 : (3 : F) ≠ 0 := three_ne_zero
  have h0 : specP _ x ![1, 0] 1 = 0 := by
    have h := congrFun (hcomm ![1, 0]) 1
    have e : specP _ y ![1, 0] = (2 : F) • ![1, 0] := by rw [hy]; ext i; fin_cases i <;> simp
    rw [e, map_smul, hy] at h
    simp at h
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    field_simp at h
    exact h.resolve_left fun e => h3 (by linear_combination e)
  have h1 : specP _ x ![0, 1] 0 = 0 := by
    have h := congrFun (hcomm ![0, 1]) 0
    have e : specP _ y ![0, 1] = (2 : F)⁻¹ • ![0, 1] := by rw [hy]; ext i; fin_cases i <;> simp
    rw [e, map_smul, hy] at h
    simp at h
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    field_simp at h
    exact h.resolve_left fun e => h3 (by linear_combination -e)
  have hu (u) : specP _ x u = ![specP _ x ![1, 0] 0 * u 0, specP _ x ![0, 1] 1 * u 1] := by
    have e : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    conv_lhs => rw [e, map_add, map_smul, map_smul]
    ext i; fin_cases i <;> simp [h0, h1, mul_comm]
  have hm : specP _ x ![1, 0] 0 * specP _ x ![0, 1] 1 = 1 := by
    have h := specP_isometry x ![1, 1]
    rw [hu, Sanity.hypForm_one_apply, Sanity.hypForm_one_apply] at h
    simpa using h
  refine ⟨Units.mk0 _ (left_ne_zero_of_mul_eq_one hm), fun u => ?_⟩
  rw [hu, Units.val_mk0, ← eq_inv_of_mul_eq_one_right hm]

/-- An element of `GSpin` of the hyperbolic plane that fixes an anisotropic vector is scalar. -/
private theorem mem_range_scalarGSpin_of_fixes {x : GSpin (hypForm F 1)} {w : Fin (2 * 1) → F}
    (hw : hypForm F 1 w ≠ 0) (hx : specP _ x w = w) : x ∈ (scalarGSpin (hypForm F 1)).range := by
  rw [← ker_specP Sanity.isNondeg_hypForm_one, MonoidHom.mem_ker]
  obtain ⟨c, hc⟩ := exists_specP_hypForm_eq x
  have h0 : w 0 ≠ 0 := fun h => hw (by rw [Sanity.hypForm_one_apply, h]; simp)
  have hc1 : (c : F) = 1 := by
    have h := congrFun hx 0
    rw [hc] at h
    exact mul_right_cancel₀ h0 (h.trans (one_mul _).symm)
  refine LinearEquiv.ext fun u => (hc u).trans ?_
  rw [hc1]
  ext i; fin_cases i <;> simp

omit [PAdicField F] in
/-- The form `z ↦ z²` on the line `Z`, `r = 0`, is anisotropic. -/
private theorem splitOddForm_zero_eq_zero {z : Fin (2 * 0 + 1) → F}
    (h : splitOddForm 0 ((1 : Fˣ) : F) z = 0) : z = 0 := by
  rw [LeviAux.splitOddForm_apply] at h
  have h0 : z 0 = 0 := by simpa using h
  funext j
  fin_cases j
  exact h0

end Plane

section Quotient

variable {S : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S]
  (N : Subgroup S) [N.Normal] [MeasurableSpace (S ⧸ N)] [BorelSpace (S ⧸ N)]

/-- The integral over the one-point group `S/S`. -/
private theorem exists_integral_quotient_eq_mul (hN : N = ⊤) :
    ∃ c : ℝ, 0 < c ∧ ∀ (f : S → ℂ) (z : ℂ), (∀ s, f s = z) →
      ∫ q : S ⧸ N, f (Quotient.out q) ∂haar = c * z := by
  have : Subsingleton (S ⧸ N) := QuotientGroup.subsingleton_iff.2 hN
  have hfin : IsFiniteMeasure (haar : Measure (S ⧸ N)) := inferInstance
  refine ⟨haar.real (Set.univ : Set (S ⧸ N)), ENNReal.toReal_pos
    (IsOpen.measure_ne_zero _ isOpen_univ Set.univ_nonempty) (measure_ne_top _ _), ?_⟩
  intro f z hf
  simp only [hf]
  rw [integral_const, Complex.real_smul]

/-- A constant function has Bochner integral `0` over a noncompact group `S/N`. -/
private theorem integral_quotient_eq_zero (hN : ¬ CompactSpace (S ⧸ N)) (f : S → ℂ) (z : ℂ)
    (hf : ∀ s, f s = z) : ∫ q : S ⧸ N, f (Quotient.out q) ∂haar = 0 := by
  have : NoncompactSpace (S ⧸ N) := not_compactSpace_iff.1 hN
  simp only [hf]
  rw [integral_const, measureReal_def, measure_univ_of_isMulLeftInvariant, ENNReal.toReal_top,
    zero_smul]

end Quotient

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- The integrand of `𝓛_σ(v, v')` at a central `s ∈ H_Q̄` with `σ(s) v' = v'` is `(v, v')`. -/
private theorem Lsigma_integrand_eq {d : GGPData F} (D : d.ParIndData) {v v' : D.σ.H}
    {s : ↥(d.HQ D.FW D.FV)} (hs : s ∈ Subgroup.center ↥(d.HQ D.FW D.FV))
    (hσ : D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) v' = v') :
    ((√(modularCharacter s : ℝ) : ℝ) : ℂ) * ⟪D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) v', v⟫_ℂ =
      ⟪v', v⟫_ℂ := by
  rw [TauCeti.modularCharacter_eq_one_of_mem_center hs, hσ]
  simp

/-- If `H_Q̄ = A_{G,H}`, then `𝓛_σ` is a positive multiple of the scalar product. -/
theorem exists_Lsigma_eq_of_HQ_le_AGH {d : GGPData F} (D : d.ParIndData)
    (h : d.HQ D.FW D.FV ≤ d.AGH)
    (hA : ∀ (a : ↥d.G) (haP : a ∈ D.P), a ∈ d.AGH → D.σ.ρ (QuotientGroup.mk ⟨a, haP⟩) = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ v v' : D.σ.H, d.Lsigma D v v' = c * ⟪v', v⟫_ℂ := by
  have h₀ := exists_integral_quotient_eq_mul (d.AGHinHQ D.FW D.FV)
    (Subgroup.subgroupOf_eq_top.2 h)
  obtain ⟨c, hc, hI⟩ := h₀
  refine ⟨c, hc, fun v v' => hI (fun s => ((√(modularCharacter s : ℝ) : ℝ) : ℂ) *
    ⟪D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) v', v⟫_ℂ) _ fun s => Lsigma_integrand_eq D ?_ ?_⟩
  · exact Subgroup.mem_center_iff.2 fun t => Subtype.ext
      (Subgroup.mem_center_iff.1 (d.AG_le_center (d.AGH_le_AG (h s.2))) t)
  · exact congrArg (fun T : D.σ.H →L[ℂ] D.σ.H => T v') (hA _ s.2.2 (h s.2))

/-- If `H Q̄'` is open with null complement and `H_Q̄' = A_{G,H}` for a conjugate `Q̄'` of `Q̄`,
then `𝓛_π ≠ 0` for `π = i_Q̄^G(σ)`, `σ ≠ 0` tempered. -/
private theorem exists_Lpi_parInd_ne_zero_of_HQ_le_AGH {d : GGPData F} (hr : d.r = 0)
    (D : d.ParIndData) [Nontrivial D.σ.H] (g : ↥d.G)
    (hopen : IsOpen ((d.H : Set ↥d.G) * ((D.conj g).P : Set ↥d.G)))
    (hnull : (haar : Measure ↥d.G) ((d.H : Set ↥d.G) * ((D.conj g).P : Set ↥d.G))ᶜ = 0)
    (hsub : d.HQ (D.conj g).FW (D.conj g).FV ≤ d.AGH)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV))) {χ : CentralCharOn d}
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) = (χ.toHom a : ℂ) • 1)
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) :
    ∃ e ∈ localSmoothVectors F (d.parInd D), ∃ e' ∈ localSmoothVectors F (d.parInd D),
      d.Lpi χ ψ IW (d.parInd D) e e' ≠ 0 := by
  have hχ' := conj_σ_mk_eq_smul D g (χ := χ) hχ
  have hL := exists_Lsigma_eq_of_HQ_le_AGH (D.conj g) hsub fun a haP ha => by
    have h1 := hχ' ⟨a, d.AGH_le_AG ha⟩
    have h2 : χ.toHom ⟨a, d.AGH_le_AG ha⟩ = 1 := χ.trivial_AGH _ ha
    rw [h2] at h1
    exact h1.trans (one_smul ℂ _)
  obtain ⟨c, hc, hL⟩ := hL
  have h := exists_Lpi_parInd_ne_zero_iff hr (D.conj g) hopen hnull
    ((weaklyContainedIn_conj_σ_iff D g).2 hσ) (χ := χ)
  refine (exists_Lpi_ne_zero_iff_of_isEquivalent χ ψ IW (parInd_conj D g)).2 ((h hχ' ψ IW).2 ?_)
  have hN : Nontrivial (D.conj g).σ.H := ‹Nontrivial D.σ.H›
  have hdense := (D.conj g).σ.dense_smoothVectors fun U hU => by
    obtain ⟨K, hK, -, hKU⟩ := d.exists_compactOpenSubgroup_subset_leviQuot _ _ U hU
    exact ⟨K, hK, hKU⟩
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 (smoothVectors_ne_bot_of_dense hdense)
  refine ⟨u, hu, u, hu, ?_⟩
  rw [hL]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (inner_self_ne_zero.2 hu0)

/-- The trivial representation of a commutative Levi subgroup is tempered. -/
private theorem weaklyContainedIn_trivialRep_leviQuot {d : GGPData F} (L : d.FlagLeviDatum)
    (hcomm : ∀ a b : ↥L.Mamb, a * b = b * a) :
    WeaklyContainedIn ((Sanity.trivialRep ↥L.Mamb).comapCME L.equivLeviQuot.symm)
      (leftRegular (d.LeviQuot L.FW L.FV)) := by
  have : T2Space ↥L.Mamb := subgroup_t2Space F d.ambient L.Mamb
  have : LocallyCompactSpace ↥L.Mamb :=
    subgroup_locallyCompactSpace_of_isClosed F d.ambient L.Mamb L.isClosed_Mamb
  have : SecondCountableTopology ↥L.Mamb := subgroup_secondCountableTopology F d.ambient L.Mamb
  have : SecondCountableTopology (d.LeviQuot L.FW L.FV) :=
    L.equivLeviQuot.symm.toHomeomorph.isEmbedding.secondCountableTopology
  exact (weaklyContainedIn_comapCME_iff L.equivLeviQuot.symm _).2
    (Sanity.weaklyContainedIn_leftRegular_of_isClosed_comm F L.Mamb L.isClosed_Mamb hcomm _
      (Sanity.trivialRep_ρ_apply _))

section HypW

local notation "𝔻" => Sanity.hypWData (F := F)

/-- Every element of `H` is diagonal, as `r = 0`. -/
private theorem eq_diag_fst {h : ↥(𝔻).G} (hh : h ∈ (𝔻).H) : h = (𝔻).diag ((𝔻).fst h) := by
  have h1 : (𝔻).nPart h = 1 :=
    congrArg Subtype.val ((𝔻).eq_one_of_mem_N_of_r_eq_zero rfl ⟨(𝔻).nPart h, hh⟩)
  conv_lhs => rw [← (𝔻).diag_fst_mul_inr_nPart h, h1, map_one, mul_one]

/-- `H` is commutative. -/
private theorem hypW_H_comm {h h' : ↥(𝔻).G} (hh : h ∈ (𝔻).H) (hh' : h' ∈ (𝔻).H) :
    h * h' = h' * h := by
  have h0 : (𝔻).fst h * (𝔻).fst h' = (𝔻).fst h' * (𝔻).fst h :=
    isComm_GSpin_of_isHypPlane Sanity.hypWData_isHypPlane_QW _ _
  have h1 := congrArg (𝔻).diag h0
  rw [map_mul, map_mul, ← eq_diag_fst hh, ← eq_diag_fst hh'] at h1
  exact h1

/-- If a line `⟨(w, z)⟩` of the flag of `Q̄_V` is not contained in `W`, then `H_Q̄ = A_{G,H}`. -/
private theorem hypW_HQ_le_AGH (FW : IsotropicFlag (𝔻).QW) (FV : IsotropicFlag (𝔻).QV)
    {i : Fin (FV.len + 1)} {w : Fin (𝔻).m → F} {z : (𝔻).Z} (hz : z ≠ 0)
    (hi : FV.sub i = Submodule.span F {(w, z)}) : (𝔻).HQ FW FV ≤ (𝔻).AGH := by
  rintro h ⟨hh, hP⟩
  have hd := eq_diag_fst hh
  set x := (𝔻).fst h with hx
  have hmem : (w, z) ∈ FV.sub i := hi ▸ Submodule.mem_span_singleton_self _
  have h1 : specP (𝔻).QV ((𝔻).incl x) (w, z) ∈ Submodule.span F {((w, z) : (𝔻).V)} := by
    rw [← hi, ← (𝔻).snd_diag, ← hd]
    exact mem_flagStab_iff.1 hP.2 i _ hmem
  rw [(𝔻).specP_incl_apply] at h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have hc2 : c • z = z := congrArg Prod.snd hc
  have hc1 : c = 1 := by
    by_contra hne
    exact hz ((smul_eq_zero.1 (show (c - 1) • z = 0 by rw [sub_smul, hc2, one_smul, sub_self])
      ).resolve_left (sub_ne_zero.2 hne))
  have hfix : specP (𝔻).QW x w = w := by
    have := congrArg Prod.fst hc
    rw [hc1, one_smul] at this
    exact this.symm
  have hw : hypForm F 1 w ≠ 0 := by
    intro h0
    have h2 : (𝔻).QV (w, z) = 0 := FV.isotropic i _ hmem
    have h3 : hypForm F 1 w + splitOddForm 0 ((1 : Fˣ) : F) z = 0 := h2
    rw [h0, zero_add] at h3
    exact hz (splitOddForm_zero_eq_zero h3)
  obtain ⟨c, hc⟩ := mem_range_scalarGSpin_of_fixes hw hfix
  exact ⟨c, by rw [hd, ← hc]; rfl⟩

/-- `H_Q̄/A_{G,H}` is not compact if `H ⊆ Q̄`. -/
private theorem hypW_not_compactSpace (FW : IsotropicFlag (𝔻).QW) (FV : IsotropicFlag (𝔻).QV)
    (hH : (𝔻).H ≤ (𝔻).whittB FW FV) :
    ¬ CompactSpace (↥((𝔻).HQ FW FV) ⧸ (𝔻).AGHinHQ FW FV) := by
  intro hc
  let f : ↥((𝔻).HQ FW FV) → F := fun s => specP (hypForm F 1) ((𝔻).fst s) ![1, 0] 0
  have hf : Continuous f := (continuous_apply _).comp
    (continuous_specP_apply ((𝔻).continuous_fst.comp continuous_subtypeVal) _)
  have hinv : ∀ s t : ↥((𝔻).HQ FW FV), QuotientGroup.leftRel ((𝔻).AGHinHQ FW FV) s t →
      f s = f t := by
    intro s t hst
    obtain ⟨c, hc⟩ := (QuotientGroup.leftRel_apply.1 hst : (s⁻¹ * t : _) ∈ (𝔻).AGHinHQ FW FV)
    have h1 : (𝔻).fst (t : ↥(𝔻).G) = (𝔻).fst (s : ↥(𝔻).G) * scalarGSpin _ c := by
      have h2 : ((t : ↥((𝔻).HQ FW FV)) : ↥(𝔻).G) = s * (𝔻).diag (scalarGSpin _ c) := by
        rw [show (𝔻).diag (scalarGSpin _ c) = ((s⁻¹ * t : ↥((𝔻).HQ FW FV)) : ↥(𝔻).G) from hc]
        simp
      rw [h2, map_mul, (𝔻).fst_diag]
    have h3 : specP (𝔻).QW (scalarGSpin _ c) = 1 := specP_scalarGSpin_eq_one c
    have h4 : specP (𝔻).QW ((𝔻).fst (t : ↥(𝔻).G)) = specP (𝔻).QW ((𝔻).fst (s : ↥(𝔻).G)) := by
      rw [h1, map_mul, h3, mul_one]
    exact (congrFun (LinearEquiv.congr_fun h4 (![1, 0] : Fin (2 * 1) → F)) (0 : Fin (2 * 1))).symm
  have hcont : Continuous (Quotient.lift f hinv) := hf.quotient_lift hinv
  obtain ⟨B, hB⟩ := (isCompact_range hcont).isBounded.exists_norm_le
  obtain ⟨c, hcB⟩ := NormedField.exists_lt_norm F (max B 0)
  have hc0 : c ≠ 0 := norm_pos_iff.1 ((le_max_right _ _).trans_lt hcB)
  obtain ⟨x, hx⟩ := exists_specP_hypForm (Units.mk0 c hc0)
  have hs : (𝔻).diag x ∈ (𝔻).HQ FW FV := ⟨(𝔻).diag_mem_H x, hH ((𝔻).diag_mem_H x)⟩
  have h1 : f ⟨_, hs⟩ = c := by
    change specP (hypForm F 1) x ![1, 0] 0 = c
    rw [hx]; simp
  have h2 := hB _ ⟨QuotientGroup.mk ⟨_, hs⟩, rfl⟩
  change ‖f ⟨_, hs⟩‖ ≤ B at h2
  rw [h1] at h2
  exact absurd (h2.trans (le_max_left _ _)) (not_le.2 hcB)

/-- Negative check: for `H ⊆ Q̄` and `σ = 1` the integral `𝓛_σ` is over a space of infinite volume,
and `𝓛_σ = 0`. -/
theorem hypW_Lsigma_eq_zero (D : (Sanity.hypWData (F := F)).ParIndData)
    (hH : (Sanity.hypWData (F := F)).H ≤ D.P) (hσ : ∀ m v, D.σ.ρ m v = v) (v v' : D.σ.H) :
    (Sanity.hypWData (F := F)).Lsigma D v v' = 0 :=
  integral_quotient_eq_zero _ (hypW_not_compactSpace D.FW D.FV hH)
    (fun s => ((√(modularCharacter s : ℝ) : ℝ) : ℂ) *
      ⟪D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) v', v⟫_ℂ) ⟪v', v⟫_ℂ fun s =>
    Lsigma_integrand_eq D (Subgroup.mem_center_iff.2 fun t =>
      Subtype.ext (hypW_H_comm t.2.1 s.2.1)) (hσ _ _)

/-- If the flag of `Q̄_V` is a line in `W`, then `H ⊆ Q̄`. -/
private theorem hypW_H_le_whittB (FW : IsotropicFlag (𝔻).QW) (FV : IsotropicFlag (𝔻).QV)
    {w : Fin (2 * 1) → F} (hw : hypForm F 1 w = 0)
    (hi : ∀ i, FV.sub i ≤ Submodule.span F {((w, 0) : (𝔻).V)}) :
    (𝔻).H ≤ (𝔻).whittB FW FV := by
  intro h hh
  have hd := eq_diag_fst hh
  refine ⟨splitCentralGSpin_le_flagStab _ FW ?_, mem_flagStab_iff.2 fun i v hv => ?_⟩
  · rw [splitCentralGSpin, ite_eq_left_of_eq_true _ _ (eq_true Sanity.hypWData_isHypPlane_QW)]
    trivial
  obtain ⟨c, hc⟩ := exists_specP_hypForm_eq ((𝔻).fst h)
  obtain ⟨a, ha⟩ : ∃ a : F, specP (hypForm F 1) ((𝔻).fst h) w = a • w := by
    rw [Sanity.hypForm_one_apply] at hw
    rcases mul_eq_zero.1 ((mul_eq_zero.1 hw).resolve_left two_ne_zero) with h0 | h0
    · exact ⟨(c : F)⁻¹, by rw [hc]; ext i; fin_cases i <;> simp [h0]⟩
    · exact ⟨c, by rw [hc]; ext i; fin_cases i <;> simp [h0]⟩
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (hi i hv)
  have h1 : specP (𝔻).QV ((𝔻).snd h) ((w, 0) : (𝔻).V) = a • ((w, 0) : (𝔻).V) := by
    rw [hd, (𝔻).snd_diag]
    refine ((𝔻).specP_incl_apply _ w 0).trans (Prod.ext ha ?_)
    exact (smul_zero a).symm
  rw [map_smul, h1, smul_comm]
  exact Submodule.smul_mem _ _ hv

/-- The vector `x + z` of `V = W ⊕ Z`. -/
private def vec (x : Fin (2 * 1) → F) (z : Fin (2 * 0 + 1) → F) : (𝔻).V := (x, z)

private theorem QV_vec (x : Fin (2 * 1) → F) (z : Fin (2 * 0 + 1) → F) :
    (𝔻).QV (vec x z) = 2 * (x 0 * x 1) + z 0 * z 0 := by
  change hypForm F 1 x + splitOddForm 0 ((1 : Fˣ) : F) z = _
  rw [Sanity.hypForm_one_apply, LeviAux.splitOddForm_apply]
  simp

private theorem vec_add (x x' : Fin (2 * 1) → F) (z z' : Fin (2 * 0 + 1) → F) :
    vec x z + vec x' z' = vec (x + x') (z + z') := rfl

private theorem vec_sub_smul (x x' : Fin (2 * 1) → F) (z z' : Fin (2 * 0 + 1) → F) (a b : F) :
    vec x z - a • b • vec x' z' = vec (x - a • b • x') (z - a • b • z') := rfl

private theorem smul_vec (x : Fin (2 * 1) → F) (z : Fin (2 * 0 + 1) → F) (a : F) :
    a • vec x z = vec (a • x) (a • z) := rfl

/-- The stabilizer of an isotropic line of `W` in `GSpin(V)` is a proper subgroup. -/
private theorem hypW_whittB_ne_top (FW : IsotropicFlag (𝔻).QW) (FV : IsotropicFlag (𝔻).QV)
    {i : Fin (FV.len + 1)} {w : Fin (2 * 1) → F} (hw : hypForm F 1 w = 0) (hw0 : w ≠ 0)
    (hi : FV.sub i = Submodule.span F {vec w 0}) : (𝔻).whittB FW FV ≠ ⊤ := by
  intro htop
  have h1 : (𝔻).QV (vec ![1, 1] 0) ≠ 0 := by rw [QV_vec]; simp
  have h2 : (𝔻).QV (vec 0 1) ≠ 0 := by rw [QV_vec]; simp
  let g := gspinPair (𝔻).QV h1 h2
  have hg : g ∈ flagStab FV := by
    have h : (𝔻).inr g ∈ (𝔻).whittB FW FV := htop ▸ Subgroup.mem_top _
    exact h.2
  have h3 := mem_flagStab_iff.1 hg i _ (hi ▸ Submodule.mem_span_singleton_self _)
  have h4 : specP (𝔻).QV g (vec w 0) = vec ![-w 1, -w 0] 0 := by
    refine (LinearMap.congr_fun (specP_gspinPair (𝔻).QV h1 h2) _).trans ?_
    have hp : QuadraticMap.polar (𝔻).QV (vec 0 1) (vec w 0) = 0 := by
      rw [QuadraticMap.polar, vec_add, QV_vec, QV_vec, QV_vec]; simp
    have hp' : QuadraticMap.polar (𝔻).QV (vec ![1, 1] 0) (vec w 0) = 2 * (w 0 + w 1) := by
      rw [QuadraticMap.polar, vec_add, QV_vec, QV_vec, QV_vec]; simp; ring
    rw [mul_apply_eq_comp, quadReflection_apply _ (vec 0 1), hp, zero_smul, smul_zero, sub_zero,
      quadReflection_apply, hp', QV_vec, vec_sub_smul]
    congr 1
    · ext j; fin_cases j <;> simp
    · simp
  rw [h4, hi] at h3
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h3
  have h5 : c • w = ![-w 1, -w 0] := congrArg Prod.fst hc
  have h6 : c * w 0 = -w 1 := congrFun h5 0
  have h7 : c * w 1 = -w 0 := congrFun h5 1
  rw [Sanity.hypForm_one_apply] at hw
  refine hw0 (funext fun j => ?_)
  rcases mul_eq_zero.1 ((mul_eq_zero.1 hw).resolve_left two_ne_zero) with h0 | h0 <;>
    fin_cases j <;> simp_all

/-- The Witt index of `V` is `1`. -/
private theorem hypW_wittIndex_QV : wittIndex (𝔻).QV = 1 := by
  have h1 : 2 * wittIndex (𝔻).QV ≤ finrank F (𝔻).V := two_mul_wittIndex_le_finrank (𝔻).nondeg_QV
  have h2 : finrank F (𝔻).V = 3 := by
    change finrank F ((Fin (2 * 1) → F) × (Fin (2 * 0 + 1) → F)) = 3
    simp
  have h3 : 1 ≤ wittIndex (𝔻).QV := by
    refine QuadClassify.one_le_wittIndex_of_isotropic
      (v := ((![1, 0] : Fin (2 * 1) → F), (0 : Fin (2 * 0 + 1) → F))) (fun h => ?_) ?_
    · exact one_ne_zero (congrFun (congrArg Prod.fst h) (0 : Fin (2 * 1)))
    · change hypForm F 1 ![1, 0] + splitOddForm 0 ((1 : Fˣ) : F) 0 = 0
      rw [Sanity.hypForm_one_apply]; simp
  omega

/-- A full flag of `V` is a line. -/
private theorem exists_sub_eq_span {FV : IsotropicFlag (𝔻).QV} (hV : FV.IsFull) :
    ∃ (i : Fin (FV.len + 1)) (v : (𝔻).V), v ≠ 0 ∧ FV.sub i = Submodule.span F {v} ∧
      ∀ j, FV.sub j ≤ FV.sub i := by
  have h1 : finrank F (FV.sub (Fin.last _)) = 1 := by
    rw [hV.2, Fin.val_last, hV.1, hypW_wittIndex_QV]
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 h1
  refine ⟨Fin.last _, v, fun h => hv0 (Subtype.ext h), le_antisymm (fun u hu => ?_) ?_,
    fun j => FV.strictMono.monotone (Fin.le_last j)⟩
  · obtain ⟨c, hc⟩ := hv ⟨u, hu⟩
    exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 v.2

/-- If `H Q̄` has null complement and `Q̄_V` is a Borel subgroup, then `H_Q̄ = A_{G,H}`. -/
private theorem hypW_HQ_le_AGH_of_null (FW : IsotropicFlag (𝔻).QW) {FV : IsotropicFlag (𝔻).QV}
    {i : Fin (FV.len + 1)} {v : (𝔻).V} (hv0 : v ≠ 0) (hi : FV.sub i = Submodule.span F {v})
    (hle : ∀ j, FV.sub j ≤ FV.sub i)
    (hnull : (haar : Measure ↥(𝔻).G)
      (((𝔻).H : Set ↥(𝔻).G) * ((𝔻).whittB FW FV : Set ↥(𝔻).G))ᶜ = 0) :
    (𝔻).HQ FW FV ≤ (𝔻).AGH := by
  obtain ⟨w, z⟩ := v
  by_cases hz : z = 0
  · subst hz
    have hw : hypForm F 1 w = 0 := by
      have h2 : (𝔻).QV (w, 0) = 0 := FV.isotropic i _ (hi ▸ Submodule.mem_span_singleton_self _)
      have h3 : hypForm F 1 w + splitOddForm 0 ((1 : Fˣ) : F) 0 = 0 := h2
      simpa using h3
    have hw0 : w ≠ 0 := fun h => hv0 (by rw [h]; rfl)
    have hH := hypW_H_le_whittB FW FV hw fun j => (hle j).trans hi.le
    have hsub : ((𝔻).H : Set ↥(𝔻).G) * ((𝔻).whittB FW FV : Set ↥(𝔻).G) ⊆ (𝔻).whittB FW FV := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mul_mem (hH ha) hb
    have h0 := measure_mono_null (Set.compl_subset_compl.2 hsub) hnull
    have h1 := ((𝔻).isClosed_whittB FW FV).isOpen_compl.measure_eq_zero_iff haar |>.1 h0
    exact absurd (SetLike.coe_injective (Set.compl_empty_iff.1 h1))
      (hypW_whittB_ne_top FW FV hw hw0 hi)
  · exact hypW_HQ_le_AGH FW FV hz hi

/-- **Concrete instance**: for `W` a hyperbolic plane and `dim V = 3` the form `𝓛_π` is nonzero for
every `π` induced from a Borel subgroup of `GSpin(V)` and a tempered `σ ≠ 0`. -/
theorem hypW_Lpi_parInd_ne_zero (D : (Sanity.hypWData (F := F)).ParIndData) (hV : D.FV.IsFull)
    [Nontrivial D.σ.H]
    (hσ : WeaklyContainedIn D.σ (leftRegular ((Sanity.hypWData (F := F)).LeviQuot D.FW D.FV)))
    {χ : CentralCharOn (Sanity.hypWData (F := F))}
    (hχ : ∀ a : ↥(Sanity.hypWData (F := F)).AG, D.σ.ρ (QuotientGroup.mk
      (⟨a, (Sanity.hypWData (F := F)).AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) =
        (χ.toHom a : ℂ) • 1)
    (ψ : NontrivialAddChar F) (IW : (Sanity.hypWData (F := F)).IwasawaDatum) :
    ∃ e ∈ localSmoothVectors F ((Sanity.hypWData (F := F)).parInd D),
      ∃ e' ∈ localSmoothVectors F ((Sanity.hypWData (F := F)).parInd D),
        (Sanity.hypWData (F := F)).Lpi χ ψ IW ((Sanity.hypWData (F := F)).parInd D) e e' ≠ 0 := by
  obtain ⟨g, hopen, hnull, -⟩ := exists_conj_isOpen_and_haar_compl_eq_zero D.FW D.FV
  obtain ⟨i, v, hv0, hi, hle⟩ := exists_sub_eq_span hV
  have hsub : (𝔻).HQ (D.conj g).FW (D.conj g).FV ≤ (𝔻).AGH := by
    refine hypW_HQ_le_AGH_of_null (D.conj g).FW (FV := D.FV.conj ((𝔻).snd g)) (i := i)
      (v := specP (𝔻).QV ((𝔻).snd g) v) ((LinearEquiv.map_ne_zero_iff _).2 hv0) ?_
      (fun j => Submodule.map_mono (hle j)) hnull
    rw [IsotropicFlag.conj_sub, hi, Submodule.map_span, Set.image_singleton]
    rfl
  have h := exists_Lpi_parInd_ne_zero_of_HQ_le_AGH rfl D g hopen hnull hsub hσ (χ := χ)
  exact h hχ ψ IW

/-! ### An explicit `Q̄` with `H ⊆ Q̄` -/

/-- The weights `1, -1` on `W`. -/
private def wtW : Fin (2 * 1) → ℤ := ![1, -1]

/-- The weights `1, -1, 0` on `V = W ⊕ Z`. -/
private def wtV : Fin (2 * 1) ⊕ Fin (2 * 0 + 1) → ℤ := Sum.elim wtW 0

/-- The standard basis of `V = W ⊕ Z`. -/
private def basisV : Basis (Fin (2 * 1) ⊕ Fin (2 * 0 + 1)) F (𝔻).V :=
  (Pi.basisFun F (Fin (2 * 1))).prod (Pi.basisFun F (Fin (2 * 0 + 1)))

private theorem basisV_inl (i : Fin (2 * 1)) :
    basisV (F := F) (Sum.inl i) = vec (Pi.single i 1) 0 := by
  have h : ((Pi.basisFun F (Fin (2 * 1))).prod (Pi.basisFun F (Fin (2 * 0 + 1)))) (Sum.inl i) =
      (Pi.single i 1, 0) := by simp [Basis.prod_apply]
  exact h

private theorem basisV_inr (i : Fin (2 * 0 + 1)) : basisV (F := F) (Sum.inr i) = vec 0 1 := by
  have h : ((Pi.basisFun F (Fin (2 * 1))).prod (Pi.basisFun F (Fin (2 * 0 + 1)))) (Sum.inr i) =
      (0, 1) := by
    rw [Basis.prod_apply]
    refine Prod.ext (by simp) (funext fun j => ?_)
    fin_cases i; fin_cases j; simp
  exact h

private theorem isWtGrading_W : IsWtGrading (hypForm F 1) (Pi.basisFun F (Fin (2 * 1))) wtW 1 where
  orth i j h := by
    have hij : i = j := by
      fin_cases i <;> fin_cases j <;> simp_all [wtW]
    subst hij
    rw [bform, QuadraticMap.associated_eq_self_apply, Sanity.hypForm_one_apply]
    fin_cases i <;> simp
  sum_wt := by simp [wtW, Fin.sum_univ_two]
  wt_le j := by fin_cases j <;> simp [wtW]
  exists_wt_eq w h1 h2 := ⟨0, by simp [wtW]; omega⟩

private theorem isWtGrading_V : IsWtGrading (𝔻).QV basisV wtV 1 where
  orth i j h := by
    have hp : QuadraticMap.polar (𝔻).QV (basisV i) (basisV j) = 0 := by
      rcases i with i | i <;> rcases j with j | j
      · have hij : i = j := by
          fin_cases i <;> fin_cases j <;> simp_all [wtV, wtW]
        subst hij
        rw [basisV_inl, QuadraticMap.polar, vec_add, QV_vec, QV_vec]
        fin_cases i <;> simp
      · rw [basisV_inl, basisV_inr, QuadraticMap.polar, vec_add, QV_vec, QV_vec, QV_vec]; simp
      · rw [basisV_inl, basisV_inr, QuadraticMap.polar, vec_add, QV_vec, QV_vec, QV_vec]; simp
      · exact absurd rfl h
    rw [polar_eq_two_mul_bform] at hp
    exact (mul_eq_zero.1 hp).resolve_left two_ne_zero
  sum_wt := by simp [wtV, wtW, Fin.sum_univ_two]
  wt_le j := by
    rcases j with j | j
    · fin_cases j <;> simp [wtV, wtW]
    · simp [wtV]
  exists_wt_eq w h1 h2 := ⟨Sum.inl 0, by simp [wtV, wtW]; omega⟩

/-- A flag of length `1` is full if the Witt index is `1`. -/
private theorem isFull_of_len_eq_one {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} (hQ : wittIndex Q = 1) {Fl : IsotropicFlag Q}
    (hl : Fl.len = 1) : Fl.IsFull := by
  refine ⟨hl.trans hQ.symm, fun i => ?_⟩
  have h1 : finrank F (Fl.sub i) ≤ 1 := hQ ▸ QuadClassify.le_wittIndex (Fl.isotropic i)
  by_cases hi : i = 0
  · rw [hi, Fl.sub_zero, finrank_bot]; rfl
  · have h2 : 0 < finrank F (Fl.sub i) := Submodule.one_le_finrank_iff.2
      (Fl.sub_zero ▸ (Fl.strictMono (Fin.pos_iff_ne_zero.2 hi)).ne')
    have h3 := i.isLt
    have h4 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    omega

/-- The Levi datum of the line `⟨e₀⟩` in `W` and in `V`. -/
private def lineLevi : (𝔻).FlagLeviDatum where
  FW := isWtGrading_W.flag (𝔻).nondeg
  FV := isWtGrading_V.flag (𝔻).nondeg_QV
  ιW := Fin (2 * 1)
  ιV := Fin (2 * 1) ⊕ Fin (2 * 0 + 1)
  bW := Pi.basisFun F (Fin (2 * 1))
  wtW := wtW
  bV := basisV
  wtV := wtV
  hsW := isWtGrading_W.isFlagSplitting_flag _
  hsV := isWtGrading_V.isFlagSplitting_flag _

/-- The Levi subgroup of `⟨e₀⟩` in `GSpin(V)` is `GSpin(W)`, up to scalars. -/
private theorem exists_eq_incl_mul_scalar {y : GSpin (𝔻).QV}
    (hy : y ∈ flagLevi (Q := (𝔻).QV) basisV wtV) :
    ∃ x c, y = (𝔻).incl x * scalarGSpin (𝔻).QV c := by
  have hinj : Function.Injective wtV := by
    rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j <;> simp_all [wtV, wtW]
  have hex : ∀ j, ∃ a : F, specP (𝔻).QV y (basisV j) = a • basisV j := fun j =>
    ⟨_, flagLevi_apply_basis_eq_smul hinj hy j⟩
  choose e he using hex
  have hdet : ∏ j, e j = 1 := by
    rw [← det_specP y, ← LinearMap.det_toMatrix basisV, ← Matrix.det_diagonal]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    change _ = basisV.repr (specP (𝔻).QV y (basisV j)) i
    rw [he, map_smul, Basis.repr_self, Finsupp.smul_single, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h]
  have h01 : e (Sum.inl 0) * e (Sum.inl 1) = 1 := by
    have h := specP_isometry y (basisV (Sum.inl 0) + basisV (Sum.inl 1))
    rw [map_add, he, he, basisV_inl, basisV_inl] at h
    rw [smul_vec, smul_vec, vec_add, vec_add, QV_vec, QV_vec] at h
    simpa using h
  have h2 : e (Sum.inr 0) = 1 := by
    simpa [Fin.prod_univ_two, h01] using hdet
  obtain ⟨x, hx⟩ := exists_specP_hypForm (Units.mk0 _ (left_ne_zero_of_mul_eq_one h01))
  refine ⟨x, exists_eq_mul_scalarGSpin_of_specP_eq (𝔻).nondeg_QV (LinearEquiv.toLinearMap_injective
    (basisV.ext fun j => (he j).trans ?_))⟩
  have hv (u z) : specP (𝔻).QV ((𝔻).incl x) (vec u z) =
      vec ![e (Sum.inl 0) * u 0, (e (Sum.inl 0))⁻¹ * u 1] z :=
    ((𝔻).specP_incl_apply x u z).trans (Prod.ext (hx u) rfl)
  rcases j with j | j
  · change _ = specP (𝔻).QV ((𝔻).incl x) (basisV (Sum.inl j))
    rw [basisV_inl, hv, smul_vec, smul_zero, ← eq_inv_of_mul_eq_one_right h01]
    congr 1
    fin_cases j <;> ext k <;> fin_cases k <;> simp
  · change _ = specP (𝔻).QV ((𝔻).incl x) (basisV (Sum.inr j))
    have hj : j = 0 := by fin_cases j; rfl
    rw [hj, h2, one_smul, basisV_inr, hv]
    congr 1
    ext k; fin_cases k <;> simp

/-- The Levi subgroup of `⟨e₀⟩` is commutative. -/
private theorem lineLevi_comm (a b : ↥(lineLevi (F := F)).Mamb) : a * b = b * a := by
  obtain ⟨_, g, hg, rfl⟩ := a
  obtain ⟨_, g', hg', rfl⟩ := b
  have hW (x x' : GSpin (𝔻).QW) : x * x' = x' * x :=
    isComm_GSpin_of_isHypPlane Sanity.hypWData_isHypPlane_QW x x'
  have h : g * g' = g' * g := by
    obtain ⟨x, c, hx⟩ := exists_eq_incl_mul_scalar hg.2
    obtain ⟨x', c', hx'⟩ := exists_eq_incl_mul_scalar hg'.2
    have hc (c) (y : GSpin (𝔻).QV) : y * scalarGSpin (𝔻).QV c = scalarGSpin (𝔻).QV c * y :=
      Subgroup.mem_center_iff.1 (scalarGSpin_mem_center (𝔻).QV c) y
    refine (𝔻).G_ext ((map_mul _ _ _).trans ((hW _ _).trans (map_mul _ _ _).symm)) ?_
    change (𝔻).snd g * (𝔻).snd g' = (𝔻).snd g' * (𝔻).snd g
    have hx1 : (𝔻).snd g = _ := hx
    have hx1' : (𝔻).snd g' = _ := hx'
    have hi : (𝔻).incl x * (𝔻).incl x' = (𝔻).incl x' * (𝔻).incl x := by
      rw [← map_mul, hW, map_mul]
    rw [hx1, hx1', Commute.mul_mul_mul_comm (hc c _).symm,
      Commute.mul_mul_mul_comm (hc c' _).symm, hi, hc c (scalarGSpin (𝔻).QV c')]
  exact Subtype.ext (congrArg (fun t : ↥(𝔻).G => (t : (𝔻).ambientˣ)) h)

/-- The flag of `lineLevi` in `V` is the line `⟨e₀⟩ ⊆ W`, so `H ⊆ Q̄`. -/
private theorem hypW_H_le_lineLevi_P : (𝔻).H ≤ (lineLevi (F := F)).P := by
  refine hypW_H_le_whittB _ _ (w := Pi.single 0 1)
    (by rw [Sanity.hypForm_one_apply]; simp) fun i => Submodule.span_le.2 ?_
  rintro _ ⟨j, hj, rfl⟩
  have h1 : (((1 : ℕ) : ℤ) + 1 - (i : ℕ)) ≤ wtV j := hj
  have h2 : (i : ℕ) < 1 + 1 := i.isLt
  have h3 : j = Sum.inl 0 := by
    rcases j with j | j <;> fin_cases j <;> simp [wtV, wtW] at h1 ⊢ <;> omega
  rw [h3, basisV_inl]
  exact Submodule.mem_span_singleton_self _

/-- **`exists_Lpi_parInd_ne_zero_iff` is false without its hypotheses on `H Q̄`**: for `W` a
hyperbolic plane and `dim V = 3` there is a Borel subgroup `Q̄ ⊇ H` of `G` such that for `σ = 1`,
which is tempered, `𝓛_π ≠ 0` and `𝓛_σ = 0`. Here `H Q̄ = Q̄` is neither open nor of null
complement, so the example does not separate the two hypotheses. -/
theorem exists_hypW_Lpi_ne_zero_and_Lsigma_eq_zero :
    ∃ D : (Sanity.hypWData (F := F)).ParIndData, (Sanity.hypWData (F := F)).H ≤ D.P ∧
      D.FV.IsFull ∧ Nontrivial D.σ.H ∧ (∀ m v, D.σ.ρ m v = v) ∧
      WeaklyContainedIn D.σ (leftRegular ((Sanity.hypWData (F := F)).LeviQuot D.FW D.FV)) ∧
      ∀ (ψ : NontrivialAddChar F) (IW : (Sanity.hypWData (F := F)).IwasawaDatum),
        ¬ ((∃ e ∈ localSmoothVectors F ((Sanity.hypWData (F := F)).parInd D),
            ∃ e' ∈ localSmoothVectors F ((Sanity.hypWData (F := F)).parInd D),
            (Sanity.hypWData (F := F)).Lpi (.one _) ψ IW
              ((Sanity.hypWData (F := F)).parInd D) e e' ≠ 0) ↔
          ∃ v ∈ smoothVectors D.σ, ∃ v' ∈ smoothVectors D.σ,
            (Sanity.hypWData (F := F)).Lsigma D v v' ≠ 0) := by
  let L : (𝔻).FlagLeviDatum := lineLevi
  have hW : L.FW.IsFull := isFull_of_len_eq_one Sanity.hypWData_isHypPlane_QW.2.2 rfl
  have hV : L.FV.IsFull := isFull_of_len_eq_one hypW_wittIndex_QV rfl
  obtain ⟨K, hK, hmul⟩ : ∃ K : Subgroup ↥(𝔻).G, IsCompact (K : Set ↥(𝔻).G) ∧
      ∀ g : ↥(𝔻).G, ∃ p ∈ (𝔻).whittB L.FW L.FV, ∃ k ∈ K, g = p * k := by
    obtain ⟨IW, h1, h2⟩ := exists_iwasawaDatum_of_isFull hW hV
    exact ⟨IW.K, IW.isCompact_K, h1 ▸ h2 ▸ IW.mul_eq⟩
  let D : (𝔻).ParIndData := ⟨L.FW, L.FV, K, hK, hmul,
    (Sanity.trivialRep ↥L.Mamb).comapCME L.equivLeviQuot.symm⟩
  have hH : (𝔻).H ≤ D.P := hypW_H_le_lineLevi_P
  have hN : Nontrivial D.σ.H := inferInstanceAs (Nontrivial ℂ)
  have hσ1 : ∀ m v, D.σ.ρ m v = v := fun m v => Sanity.trivialRep_ρ_apply _ _ v
  have hσ : WeaklyContainedIn D.σ (leftRegular ((𝔻).LeviQuot D.FW D.FV)) :=
    weaklyContainedIn_trivialRep_leviQuot L lineLevi_comm
  refine ⟨D, hH, hV, hN, hσ1, hσ, fun ψ IW h => ?_⟩
  have h1 := hypW_Lpi_parInd_ne_zero D hV hσ (χ := .one _)
    (fun a => ContinuousLinearMap.ext fun v => (hσ1 _ v).trans (one_smul ℂ v).symm) ψ IW
  obtain ⟨v, -, v', -, hne⟩ := h.1 h1
  exact hne (hypW_Lsigma_eq_zero D hH hσ1 v v')

end HypW

end GGPData

end GSpinGGP
