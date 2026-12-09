/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DiagNbhdH

/-!
# Product good domains stable under `y ↦ diag(y_W)`

For the inclusion `Ω ∩ H(F) ⊆ (A_{G,H}(F) (Ω_x ∩ H(F)))^{H(F)}` (Beuzart-Plessis, Astérisque 418,
p. 251, "by 11.1.2", for `Ω_x` sufficiently small) on the diagonal elements `diag w` of `H(F)`,
`diag_mem_AG_mul_conjSat` needs `Ω_x` to be stable under `y ↦ diag(y_W)`.  This holds for
`Ω_x = centProdSet Ω' Ω''` when `Ω'` is stable under `g' ↦ diag'(g'_W)`
(`diag_fst_mem_centProdSet`).  Here the factor `Ω'` of a product good domain is shrunk to its
largest subset with that property, `{g' ∈ Ω' : diag'(g'_W) ∈ Ω'}`, keeping all the clauses of
`IsDiagProductDomain`, `IsDiagSignDomain` and `IsDiagScalarDomain`
(`exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag`).  This shrinking is the
form that "sufficiently small" takes for `GSpin` on the diagonal elements.
-/

noncomputable section

open Filter Topology Pointwise Set

namespace GSpinGGP

namespace GGPData

section Core

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

variable (hx) in
/-- `g' ↦ diag'(g'_W)` on `G'_x(F)`. -/
private def diagFst (g' : ↥(d.restrictFix x hx).G) : ↥(d.restrictFix x hx).G :=
  (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g')

variable (hx) in
/-- The points `g' ∈ Ω'` with `diag'(g'_W) ∈ Ω'`. -/
private def diagCore (Ω' : Set ↥(d.restrictFix x hx).G) : Set ↥(d.restrictFix x hx).G :=
  Ω' ∩ diagFst hx ⁻¹' Ω'

private theorem continuous_diagFst : Continuous (diagFst (d := d) hx) :=
  (continuous_diag (d.restrictFix x hx)).comp (d.restrictFix x hx).continuous_fst

private theorem diagFst_mul (g' k' : ↥(d.restrictFix x hx).G) :
    diagFst hx (g' * k') = diagFst hx g' * diagFst hx k' := by
  simp only [diagFst, map_mul]

private theorem diagFst_inv (g' : ↥(d.restrictFix x hx).G) :
    diagFst hx g'⁻¹ = (diagFst hx g')⁻¹ := by
  simp only [diagFst, map_inv]

private theorem diagFst_diagFst (g' : ↥(d.restrictFix x hx).G) :
    diagFst hx (diagFst hx g') = diagFst hx g' := rfl

/-- `diag(c) = (c, c)` for a scalar `c`. -/
private theorem diag_scalarGSpin' (d : GGPData F) (c : Fˣ) :
    d.diag (scalarGSpin d.QW c) = d.scalarPair c c := by
  change d.pair (_, d.incl _) = _
  rw [incl_scalarGSpin]
  rfl

private theorem diagFst_scalarPair_mul (c₁ c₂ : Fˣ) (g' : ↥(d.restrictFix x hx).G) :
    diagFst hx ((d.restrictFix x hx).scalarPair c₁ c₂ * g') =
      (d.restrictFix x hx).scalarPair c₁ c₁ * diagFst hx g' := by
  rw [diagFst_mul, diagFst, diagFst, ← diag_scalarGSpin' (d.restrictFix x hx) c₁]
  rfl

/-- The core is stable under `g' ↦ diag'(g'_W)`. -/
private theorem diagFst_mem_diagCore {Ω' : Set ↥(d.restrictFix x hx).G}
    {g' : ↥(d.restrictFix x hx).G} (hg' : g' ∈ diagCore hx Ω') :
    diagFst hx g' ∈ diagCore hx Ω' :=
  ⟨hg'.2, hg'.2⟩

variable {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G}
  {N'' : Set ↥(d.torusOf x)} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}

private theorem IsDiagProductDomain.diagCore [IsUltrametricDist F]
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') :
    d.IsDiagProductDomain hx N N' N'' (diagCore hx Ω') Ω'' := by
  refine h.of_subset hss ⟨h.one_mem_left, ?_⟩ inter_subset_left
    (h.isOpen_left.inter (h.isOpen_left.preimage continuous_diagFst))
    (h.isClosed_left.inter (h.isClosed_left.preimage continuous_diagFst)) (fun g z hz => ?_)
    h.self_mem_right subset_rfl h.isOpen_right h.isClosed_right h.conj_mem_right
  · change diagFst hx 1 ∈ Ω'
    rw [show diagFst hx (1 : ↥(d.restrictFix x hx).G) = 1 by simp [diagFst]]
    exact h.one_mem_left
  · refine ⟨h.conj_mem_left g z hz.1, ?_⟩
    change diagFst hx (g * z * g⁻¹) ∈ Ω'
    rw [diagFst_mul, diagFst_mul, diagFst_inv]
    exact h.conj_mem_left _ _ hz.2

private theorem IsDiagScalarDomain.diagCore {C : Subgroup Fˣ}
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') : d.IsDiagScalarDomain hx C (diagCore hx Ω') Ω'' where
  isOpen_scalars := hc.isOpen_scalars
  isCompact_scalars := hc.isCompact_scalars
  neg_one_notMem := hc.neg_one_notMem
  scalarPair_mul_mem_left c₁ h₁ c₂ h₂ g' hg' := by
    refine ⟨hc.scalarPair_mul_mem_left c₁ h₁ c₂ h₂ g' hg'.1, ?_⟩
    change diagFst hx _ ∈ Ω'
    rw [diagFst_scalarPair_mul]
    exact hc.scalarPair_mul_mem_left c₁ h₁ c₁ h₁ _ hg'.2
  txScalar_mul_mem_right := hc.txScalar_mul_mem_right
  mem_of_scalarPair_mul_mem_left c₁ c₂ g' hg' h :=
    hc.mem_of_scalarPair_mul_mem_left c₁ c₂ g' hg'.1 h.1
  mem_of_txScalar_mul_mem_right := hc.mem_of_txScalar_mul_mem_right

/-- `diag(w_W) ∈ Z̃_G(diag x)` for `w ∈ Z̃_G(diag x)`. -/
private theorem diag_fst_mem_centralizerModAG {w : ↥d.G}
    (hw : w ∈ d.centralizerModAG (d.diag x)) :
    d.diag (d.fst w) ∈ d.centralizerModAG (d.diag x) := by
  obtain ⟨ε₁, ε₂, -, -, hε⟩ := d.exists_sign_of_mem_centralizerModAG_diag hw
  rw [mem_centralizerModAG_iff]
  refine ⟨d.scalarPair ε₁ ε₁, d.scalarPair_mem_AG _ _, ?_⟩
  have hf : d.fst w * x * (d.fst w)⁻¹ = scalarGSpin d.QW ε₁ * x := by
    have := congrArg d.fst hε
    simp only [map_mul, map_inv] at this
    exact this
  rw [← diag_scalarGSpin' d, ← map_mul, ← map_inv, ← map_mul, ← map_mul, hf]

private theorem IsDiagSignDomain.diagCore (hs : d.IsDiagSignDomain hx Ω' Ω'') :
    d.IsDiagSignDomain hx (diagCore hx Ω') Ω'' where
  left w hw g' hg' := by
    obtain ⟨g'', hg''Ω, e⟩ := hs.left w hw g' hg'.1
    refine ⟨g'', ⟨hg''Ω, ?_⟩, e⟩
    obtain ⟨k, hkΩ, ek⟩ := hs.left _ (diag_fst_mem_centralizerModAG hw) _ hg'.2
    have hk : k = diagFst hx g'' := by
      apply d.fixEmbed_injective hx
      simp only [diagFst] at ek ⊢
      rw [ek, fixEmbed_diag_eq, fixEmbed_diag_eq, ← fst_fixEmbed, ← fst_fixEmbed, e, map_mul,
        map_mul, map_inv, map_mul, map_mul, map_inv]
    rw [hk] at hkΩ
    exact hkΩ
  right := hs.right

/-- **Product good domains stable under `y ↦ diag(y_W)`** (`F` non-archimedean): inside any
neighbourhoods `N ∋ diag x`, `N' ∋ 1`, `N'' ∋ x` there are a compact open `C ≤ F^×` and
`(Ω', Ω'')` with `IsDiagProductDomain`, `IsDiagSignDomain` and `IsDiagScalarDomain` such that
`g' ∈ Ω'` implies `diag'(g'_W) ∈ Ω'`; then `Ω_x = centProdSet Ω' Ω''` is stable under
`y ↦ diag(y_W)` (`diag_fst_mem_centProdSet`), the hypothesis of `diag_mem_AG_mul_conjSat`.
Proof: replace `Ω'` by `{g' ∈ Ω' : diag'(g'_W) ∈ Ω'}`; `g' ↦ diag'(g'_W)` is a continuous
homomorphism, idempotent, compatible with conjugation, with the scalars
(`diag'((c₁, c₂)_W) = (c₁, c₁)`) and with `Z̃_G(diag x)` (`diag(w_W) ∈ Z̃_G(diag x)`). -/
theorem exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag
    [IsUltrametricDist F] (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hN : N ∈ 𝓝 (d.diag x)) (hN' : N' ∈ 𝓝 1) (hN'' : N'' ∈ 𝓝 ⟨x, d.self_mem_torusOf x⟩) :
    ∃ C : Subgroup Fˣ, ∃ Ω' Ω'', d.IsDiagProductDomain hx N N' N'' Ω' Ω'' ∧
      d.IsDiagSignDomain hx Ω' Ω'' ∧ d.IsDiagScalarDomain hx C Ω' Ω'' ∧
      ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω' := by
  obtain ⟨C, Ω', Ω'', hp, hs, hc⟩ :=
    exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain hx hss hN hN' hN''
  exact ⟨C, diagCore hx Ω', Ω'', hp.diagCore hss, hs.diagCore, hc.diagCore,
    fun _ hg' => diagFst_mem_diagCore hg'⟩

end Core

end GGPData

end GSpinGGP
