/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.ScuspLift
import GSpinGGP.Sanity.TxExpDomainAudit
import GSpinGGP.TraceFormula.TxTensorSplit

/-!
# Sanity checks for the splitting into products (`TraceFormula/TxTensorSplit.lean`)

The hypotheses of `GGPData.exists_nhds_tensor_split_centProd` hold together in a case where `T_x` is
not commutative: `W = F⁴` split and `P(x₀) = −1`, so `T_{x₀} = GSpin(W)`.

* `not_isHypPlane_split4`: the fixed spaces `W'_{x₀} = 0`, `V'_{x₀}` are not hyperbolic planes.
* `exists_isRegularSS_gspin`: `gspin(W)` has a regular semisimple element.
* `exists_tensor_split_split4`: every `θ ∈ QC d χ` splits on some domain with `0 ∈ ω''`, and the
  set of regular `(g', x₀ e^{Y₁}, x₀ e^{Y₂})` over which the identity is stated is not empty.
* `exists_tensor_split_split4_const_one`: for `χ = 1`, `θ = 1` the split function has a nonzero
  value at such a point, so the sum has at least one term.

The domain comes from `exists_isDiagProductDomain_isTxExpDomain`, so these checks depend
on the axiom `waldspurger_goodNbhd`, and on `hc_regular_open_dense_conull` for the regular points.
-/

noncomputable section

open CliffordAlgebra Filter Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace Sanity

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

open GGPData

/-- `W'_{x₀} = 0` and `V'_{x₀}` are not hyperbolic planes. -/
theorem not_isHypPlane_split4 :
    ¬ IsHypPlane ((split4Data (F := F)).restrictFix negX isNondeg_fixedSub_negX).QW ∧
      ¬ IsHypPlane ((split4Data (F := F)).restrictFix negX isNondeg_fixedSub_negX).QV := by
  refine ⟨fun h => ?_, fun h =>
    absurd (fixDim_negX.symm.trans (HypVAux.m_r_of_isHypPlane h).1) (by decide)⟩
  have h2 := h.1
  rw [Module.finrank_fin_fun] at h2
  exact absurd (fixDim_negX.symm.trans h2) (by decide)

/-- `gspin(W)` has a regular semisimple element: the first component of one of
`𝔤 = gspin(W) × gspin(V)`. -/
theorem exists_isRegularSS_gspin (d : GGPData F) :
    ∃ Y ∈ gspin d.QW, IsRegularSS (gspin d.QW) Y := by
  obtain ⟨Y, hY, hYss, hYab⟩ := d.exists_isRegularSS_lieCentralizer 1 (isSS_one F)
  refine ⟨Y.1, (mem_lieCentralizer.1 hY).1.1, ?_, ?_⟩
  · rw [isSS_iff_squarefree_minpoly] at hYss ⊢
    refine hYss.squarefree_of_dvd (minpoly.dvd F _ ?_)
    have h := Polynomial.aeval_algHom_apply (AlgHom.fst F (CliffordAlgebra d.QW)
      (CliffordAlgebra d.QV)) Y (minpoly F Y)
    rwa [minpoly.aeval, map_zero] at h
  · have h := (isLieAbelian_lieCentralizer_lieCentralizer_lie_iff d).1 hYab |>.1
    rwa [show (((1 : ↥d.G) : d.ambientˣ) : d.ambient).1 = 1 from rfl, lieCentralizer_one] at h

/-- Regular semisimple `Y ∈ ω''` with `x₀ e^Y` regular in `T_{x₀}(F)` exist in every
`IsTxExpDomain` at `x₀` with `0 ∈ ω''`. -/
theorem exists_regular_isTxExp_split4 {ω₀ : Set (CliffordAlgebra (split4Data (F := F)).QW)}
    {C : Subgroup Fˣ} {Ω'' : Set ↥((split4Data (F := F)).torusOf negX)}
    {ω'' : Set (CliffordAlgebra (split4Data (F := F)).QW)} {U_C : Set F}
    (hE : (split4Data (F := F)).IsTxExpDomain negX ω₀ C Ω'' ω'' U_C) (h0 : 0 ∈ ω'') :
    ∃ (Y : ↥((split4Data (F := F)).lieTx negX)) (t : ↥((split4Data (F := F)).torusOf negX)),
      (Y : CliffordAlgebra (split4Data (F := F)).QW) ∈ ω'' ∧
      (split4Data (F := F)).IsTxExp negX t Y ∧
      (split4Data (F := F)).txAmbEquiv negX t ∈
        regularSet ((split4Data (F := F)).txAmb negX) ((split4Data (F := F)).lieTx negX) := by
  let d := split4Data (F := F)
  obtain ⟨Y, hY, hYr⟩ := exists_isRegularSS_gspin d
  rw [← lieTx_negX] at hY hYr
  obtain ⟨U, hU, hreg⟩ := exists_nhds_isRegularSS_mul_expA F (d.lieTx negX) isSS_negX
    (Units.isUnit _)
  have hcent : lieCentralizer (d.lieTx negX)
      (((negX : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        d.lieTx negX := by
    ext Z
    rw [mem_lieCentralizer]
    exact ⟨fun hZ => hZ.1, fun hZ => ⟨hZ, (mem_lieTx.1 hZ).2.1.symm⟩⟩
  rw [hcent] at hreg
  -- a small multiple of `Y`
  have : ContinuousSMul F (CliffordAlgebra d.QW) := IsModuleTopology.toContinuousSMul F _
  have hc : Continuous fun r : F => (⟨r • Y, (d.lieTx negX).smul_mem r hY⟩ : ↥(d.lieTx negX)) :=
    (continuous_id.smul continuous_const).subtype_mk _
  have hev : ∀ᶠ r in 𝓝 (0 : F), r • Y ∈ ω'' :=
    hc.continuousAt.preimage_mem_nhds (hE.isTxNbhd.isOpen.mem_nhds
      (by change (0 : F) • Y ∈ ω''; rwa [zero_smul]))
  have hev' : ∀ᶠ r in 𝓝 (0 : F), r • Y ∈ U :=
    ((continuous_id.smul continuous_const).tendsto' (0 : F) (0 : CliffordAlgebra d.QW)
      (zero_smul F Y)).eventually hU
  obtain ⟨r, ⟨hr, hrU⟩, hr0⟩ := (((hev.and hev').filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {(0 : F)}ᶜ))).exists
  obtain ⟨t, -, ht⟩ := hE.exp_mem _ hr
  refine ⟨⟨r • Y, (d.lieTx negX).smul_mem r hY⟩, t, hr, ht, ?_⟩
  have h := hreg _ hrU ((d.lieTx negX).smul_mem r hY) ((isRegularSS_smul_iff hr0 Y).2 hYr)
  rwa [← show (d.txU t : CliffordAlgebra d.QW) = _ from ht] at h

/-- `exists_nhds_tensor_split_centProd` applies at `x₀`, on a domain with `0 ∈ ω''` containing
regular points `(g', x₀ e^Y, x₀ e^Y)`. -/
theorem exists_tensor_split_split4 {χ : CentralCharOn (split4Data (F := F))}
    {θ : ↥(split4Data (F := F)).G → ℂ} (hθ : θ ∈ QC (split4Data (F := F)) χ) :
    ∃ (Ω' : Set ↥((split4Data (F := F)).restrictFix negX isNondeg_fixedSub_negX).G)
      (ω'' : Set (CliffordAlgebra (split4Data (F := F)).QW)) (n : ℕ)
      (θ' : Fin n → ↥((split4Data (F := F)).restrictFix negX isNondeg_fixedSub_negX).G → ℂ)
      (b c : Fin n → ↥((split4Data (F := F)).lieTx negX) → ℂ),
      (0 ∈ ω'') ∧
      (∃ g' ∈ Ω', g' ∈ regularSet ((split4Data (F := F)).restrictFix negX isNondeg_fixedSub_negX).G
        ((split4Data (F := F)).restrictFix negX isNondeg_fixedSub_negX).lie) ∧
      (∃ (Y : ↥((split4Data (F := F)).lieTx negX)) (t : ↥((split4Data (F := F)).torusOf negX)),
        (Y : CliffordAlgebra (split4Data (F := F)).QW) ∈ ω'' ∧
        (split4Data (F := F)).IsTxExp negX t Y ∧
        (split4Data (F := F)).txAmbEquiv negX t ∈
          regularSet ((split4Data (F := F)).txAmb negX) ((split4Data (F := F)).lieTx negX)) ∧
      ∀ (g' : ↥((split4Data (F := F)).restrictFix negX isNondeg_fixedSub_negX).G)
        (Y₁ Y₂ : ↥((split4Data (F := F)).lieTx negX))
        (t₁ t₂ : ↥((split4Data (F := F)).torusOf negX)),
        g' ∈ regularSet ((split4Data (F := F)).restrictFix negX isNondeg_fixedSub_negX).G
          ((split4Data (F := F)).restrictFix negX isNondeg_fixedSub_negX).lie → g' ∈ Ω' →
        (Y₁ : CliffordAlgebra (split4Data (F := F)).QW) ∈ ω'' →
        (Y₂ : CliffordAlgebra (split4Data (F := F)).QW) ∈ ω'' →
        (split4Data (F := F)).IsTxExp negX t₁ Y₁ → (split4Data (F := F)).IsTxExp negX t₂ Y₂ →
        (split4Data (F := F)).txAmbEquiv negX t₁ ∈
          regularSet ((split4Data (F := F)).txAmb negX) ((split4Data (F := F)).lieTx negX) →
        (split4Data (F := F)).txAmbEquiv negX t₂ ∈
          regularSet ((split4Data (F := F)).txAmb negX) ((split4Data (F := F)).lieTx negX) →
        (split4Data (F := F)).descendCentProd isNondeg_fixedSub_negX θ g' t₁ t₂ =
          ∑ i, θ' i g' * b i Y₁ * c i Y₂ := by
  let d := split4Data (F := F)
  obtain ⟨M, hM, M'', hM'', ω₀, hω₀, h⟩ := d.exists_nhds_tensor_split_centProd
    isNondeg_fixedSub_negX isSS_negX not_isHypPlane_split4.1 not_isHypPlane_split4.2
  obtain ⟨C, Ω', Ω'', ω'', U_C, hP, -, hC, -, hE, h0, -⟩ :=
    d.exists_isDiagProductDomain_isTxExpDomain isNondeg_fixedSub_negX isSS_negX hM univ_mem hM''
      hω₀ (ω_t := Set.univ) univ_mem fun _ _ _ => Set.mem_univ _
  obtain ⟨n, θ', b, c, -, -, -, -, hsum⟩ := h hP hC hE hθ
  refine ⟨Ω', ω'', n, θ', b, c, h0, ?_, exists_regular_isTxExp_split4 hE h0,
    fun g' Y₁ Y₂ t₁ t₂ hg' hg'Ω => hsum g' Y₁ Y₂ t₁ t₂ hg' ⟨1, one_mem _, g', hg'Ω, one_mul g'⟩⟩
  obtain ⟨g', hg'Ω, hg'⟩ := (hc_regular_open_dense_conull
    (d.restrictFix negX isNondeg_fixedSub_negX)).2.1.inter_open_nonempty Ω' hP.isOpen_left
      ⟨1, hP.one_mem_left⟩
  exact ⟨g', hg'Ω, (hcDisc_ne_zero_iff_mem_regularSet _ g').1 hg'⟩

/-- The constant `1` is in `QC d 1`. -/
theorem const_one_mem_QC (d : GGPData F) :
    (fun _ : ↥d.G => (1 : ℂ)) ∈ QC d (CentralCharOn.one d) :=
  ⟨fun ψ => AxiomRedTeam.isQuasiCharacter_const_one d ψ, fun _ _ _ => by simp [CentralCharOn.one]⟩

/-- The splitting for `χ = 1`, `θ = 1`: at some regular `(g', x₀ e^Y, x₀ e^Y)` in the domain the
split function is `η_{x₀}^G(centProd (g', t, t))^{1/2} ≠ 0`, so the sum is not empty. -/
theorem exists_tensor_split_split4_const_one :
    ∃ (Ω' : Set ↥((split4Data (F := F)).restrictFix negX isNondeg_fixedSub_negX).G)
      (ω'' : Set (CliffordAlgebra (split4Data (F := F)).QW)) (n : ℕ)
      (θ' : Fin n → ↥((split4Data (F := F)).restrictFix negX isNondeg_fixedSub_negX).G → ℂ)
      (b c : Fin n → ↥((split4Data (F := F)).lieTx negX) → ℂ)
      (g' : ↥((split4Data (F := F)).restrictFix negX isNondeg_fixedSub_negX).G)
      (Y : ↥((split4Data (F := F)).lieTx negX))
      (t : ↥((split4Data (F := F)).torusOf negX)),
      0 < n ∧
      0 ∈ ω'' ∧ g' ∈ Ω' ∧ (Y : CliffordAlgebra (split4Data (F := F)).QW) ∈ ω'' ∧
      (split4Data (F := F)).IsTxExp negX t Y ∧
      (split4Data (F := F)).descendCentProd isNondeg_fixedSub_negX (fun _ => 1) g' t t ≠ 0 ∧
      (split4Data (F := F)).descendCentProd isNondeg_fixedSub_negX (fun _ => 1) g' t t =
        ∑ i, θ' i g' * b i Y * c i Y := by
  let d := split4Data (F := F)
  obtain ⟨M, hM, M'', hM'', ω₀, hω₀, h⟩ := d.exists_nhds_tensor_split_centProd
    isNondeg_fixedSub_negX isSS_negX not_isHypPlane_split4.1 not_isHypPlane_split4.2
  obtain ⟨C, Ω', Ω'', ω'', U_C, hP, -, hC, -, hE, h0, -⟩ :=
    d.exists_isDiagProductDomain_isTxExpDomain isNondeg_fixedSub_negX isSS_negX hM univ_mem hM''
      hω₀ (ω_t := Set.univ) univ_mem fun _ _ _ => Set.mem_univ _
  obtain ⟨n, θ', b, c, -, -, -, -, hsum⟩ := h hP hC hE (const_one_mem_QC d)
  obtain ⟨g', hg'Ω, hg'⟩ := (hc_regular_open_dense_conull
    (d.restrictFix negX isNondeg_fixedSub_negX)).2.1.inter_open_nonempty Ω' hP.isOpen_left
      ⟨1, hP.one_mem_left⟩
  have hg'reg : g' ∈ regularSet (d.restrictFix negX isNondeg_fixedSub_negX).G
      (d.restrictFix negX isNondeg_fixedSub_negX).lie :=
    (hcDisc_ne_zero_iff_mem_regularSet _ g').1 hg'
  obtain ⟨Y, t, hY, ht, htreg⟩ := exists_regular_isTxExp_split4 hE h0
  have htΩ : t ∈ Ω'' := by
    obtain ⟨t', ht', ht'e⟩ := hE.exp_mem _ hY
    exact ht.eq ht'e ▸ ht'
  have heq := hsum g' Y Y t t hg'reg ⟨1, one_mem _, g', hg'Ω, one_mul g'⟩ hY hY ht ht htreg htreg
  have hη : descentJac d.lie ((d.diag negX : ↥d.G) : d.ambientˣ)
      ((d.centProd isNondeg_fixedSub_negX (g', (t, t)) : ↥d.G) : d.ambientˣ) ≠ 0 :=
    hP.isGoodDomain.descentJac_ne_zero _ ⟨(g', (t, t)), ⟨hg'Ω, htΩ, htΩ⟩, rfl⟩
  have hne : d.descendCentProd isNondeg_fixedSub_negX (fun _ => 1) g' t t ≠ 0 := by
    unfold descendCentProd
    rw [mul_one, Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.2 (lt_of_le_of_ne (descentJac_nonneg _ _ _) hη.symm)).ne'
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn => by
    subst hn
    exact hne (heq.trans Finset.sum_empty)
  exact ⟨Ω', ω'', n, θ', b, c, g', Y, t, hn, h0, hg'Ω, hY, ht, hne, heq⟩

end Sanity

end GSpinGGP
