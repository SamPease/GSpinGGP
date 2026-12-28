/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GoodNhdAwayH
import GSpinGGP.TraceFormula.MGeomLinear

/-!
# The geometric expansion away from `1`

Thesis Prop 12.3.1 in test-function form (`geomAt_away`): under (HYP), `J(f) = m_geom(θ_f)` for
`f ∈ ScuspTestFn d χ` with `1 ∉ Supp θ_f`.  It is glued by a partition of unity (`geomAt_glue`)
from the invariant clopen neighbourhoods of `Geometric.lean` (near-central points) and
`GoodNhdAwayH.lean` (all other points).
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (ψ : NontrivialAddChar F) (d : GGPData F)

section Away

variable (χ : CentralCharOn d)

/-- **Away from the elliptic set the expansion is free** (the case of non-elliptic
points): if the invariant clopen `Ω` contains no
elliptic regular element, then `θ_f = 0` on `G_ell,reg(F)` for `f` supported in `Ω`, and
`J(f) = J_qc(θ_f) = m_geom(θ_f)` by `Supp(J_qc − m_geom) ⊆ G_ell` (`IsJqc.eq_mGeom_of_eqOn_ell`). -/
theorem isGeomGood_of_disjoint_ell (h : HYP ψ d) {Ω : Set ↥d.G} (hΩ : IsInvariantClopen d Ω)
    (hell : ∀ g ∈ Ω, g ∉ d.ellRegSet) : IsGeomGood ψ d χ Ω := by
  intro f hf hs
  have hJ := isJqc_jqc ψ d h χ
  rw [hJ.distribJ_eq f hf]
  refine hJ.eq_mGeom_of_eqOn_ell _ fun g hg => ?_
  exact thetaF_eq_zero_of_support_subset d χ hf hΩ hs g (d.ellRegSet_subset_regularSet hg)
    fun hgΩ => hell g hgΩ hg

/-- The good neighbourhoods of points that are not near-central (both cases). -/
theorem exists_isGeomGood_of_not_nearCentral (h : HYP ψ d) {c : ↥d.G}
    (hc : ¬ IsNearCentral d c) : ∃ Ω, IsInvariantClopen d Ω ∧ c ∈ Ω ∧ IsGeomGood ψ d χ Ω := by
  obtain ⟨Ω, hΩ, hcΩ, hor⟩ := exists_good_nhd_of_not_nearCentral ψ d χ h hc
  rcases hor with hell | hg
  · exact ⟨Ω, hΩ, hcΩ, isGeomGood_of_disjoint_ell ψ d χ h hΩ hell⟩
  · exact ⟨Ω, hΩ, hcΩ, hg⟩

/-- If `θ_f = 0` on `G_reg(F)`, the geometric expansion holds for `f` (both sides vanish; uses
(HYP) through `distribJ_eq_of_thetaF_eqOn`). -/
theorem geomAt_of_thetaF_eqOn_zero (h : HYP ψ d) {f : ↥d.G → ℂ} (hf : f ∈ ScuspTestFn d χ)
    (h0 : Set.EqOn (thetaF d f) 0 (regularSet d.G d.lie)) :
    distribJ d ψ f = mGeom ψ d (thetaF d f) := by
  rw [distribJ_eq_of_thetaF_eqOn ψ d h χ hf (zero_mem_scuspTestFn d χ)
      (fun g hg => (h0 hg).trans (thetaF_zero d hg).symm),
    distribJ_zero, mGeom_congr_regularSet ψ d h0, mGeom_zero]

/-- **The partition of unity of Thesis Prop 12.3.1** (BP §11.6): if every `Ω i` is invariant clopen
and either good or a set where `θ` vanishes, and `θ_f` is supported (on `G_reg(F)`) in
`⋃_{i ∈ s} Ω i` and inside the support of `θ`, then `J(f) = m_geom(θ_f)`.  Induction on `s`,
cutting `f` by `Ω i` (`exists_scusp_cut`). -/
theorem geomAt_glue (h : HYP ψ d) {ι : Type*} (Ω : ι → Set ↥d.G)
    (hΩ : ∀ i, IsInvariantClopen d (Ω i)) (θ : ↥d.G → ℂ)
    (hgood : ∀ i, IsGeomGood ψ d χ (Ω i) ∨ ∀ g ∈ Ω i, g ∈ regularSet d.G d.lie → θ g = 0)
    (s : Finset ι) : ∀ f ∈ ScuspTestFn d χ,
      (∀ g ∈ regularSet d.G d.lie, thetaF d f g ≠ 0 → θ g ≠ 0 ∧ g ∈ ⋃ i ∈ s, Ω i) →
      distribJ d ψ f = mGeom ψ d (thetaF d f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro f hf hs
    refine geomAt_of_thetaF_eqOn_zero ψ d χ h hf fun g hg => ?_
    by_contra hne
    simpa using (hs g hg hne).2
  | insert i s _ ih =>
    intro f hf hs
    obtain ⟨f₁, hf₁, hsupp, hθ₁⟩ := exists_scusp_cut d χ hf (hΩ i)
    have hf₂ : f - f₁ ∈ ScuspTestFn d χ := sub_mem_scuspTestFn d χ hf hf₁
    have hsum : f₁ + (f - f₁) = f := add_sub_cancel f₁ f
    have hθsum : Set.EqOn (thetaF d f) (thetaF d f₁ + thetaF d (f - f₁))
        (regularSet d.G d.lie) := by
      have e := thetaF_add d χ hf₁ hf₂
      rwa [hsum] at e
    -- `θ_{f − f₁} = 1_{(Ω i)ᶜ} θ_f` on the regular set
    have hθ₂ : ∀ g ∈ regularSet d.G d.lie,
        thetaF d (f - f₁) g = thetaF d f g - (Ω i).indicator (thetaF d f) g := by
      intro g hg
      have e₁ := hθsum hg
      have e₂ := hθ₁ hg
      simp only [Pi.add_apply] at e₁
      rw [← e₂]
      linear_combination -e₁
    -- the piece in `Ω i`
    have hJ₁ : distribJ d ψ f₁ = mGeom ψ d (thetaF d f₁) := by
      rcases hgood i with hg | hnull
      · exact hg f₁ hf₁ hsupp
      · refine geomAt_of_thetaF_eqOn_zero ψ d χ h hf₁ fun g hg => ?_
        rw [hθ₁ hg]
        by_cases hgi : g ∈ Ω i
        · rw [Set.indicator_of_mem hgi]
          by_contra hne
          exact (hs g hg hne).1 (hnull g hgi hg)
        · rw [Set.indicator_of_notMem hgi]; rfl
    -- the rest, by induction
    have hJ₂ : distribJ d ψ (f - f₁) = mGeom ψ d (thetaF d (f - f₁)) := by
      refine ih (f - f₁) hf₂ fun g hg hne => ?_
      rw [hθ₂ g hg] at hne
      by_cases hgi : g ∈ Ω i
      · rw [Set.indicator_of_mem hgi, sub_self] at hne
        exact absurd rfl hne
      · rw [Set.indicator_of_notMem hgi, sub_zero] at hne
        obtain ⟨hθg, hmem⟩ := hs g hg hne
        refine ⟨hθg, ?_⟩
        rw [Finset.set_biUnion_insert] at hmem
        exact hmem.resolve_left hgi
    have hJ := GGPData.distribJ_add d χ ψ f₁ (f - f₁) hf₁ hf₂
    rw [hsum] at hJ
    rw [hJ, hJ₁, hJ₂, mGeom_congr_regularSet ψ d hθsum,
      mGeom_add ψ d (mem_QCfin_of_mem_QC d (thetaF_mem_QC d χ hf₁))
        (mem_QCfin_of_mem_QC d (thetaF_mem_QC d χ hf₂))]

/-- **Thesis Prop 12.3.1, test-function form**.  Assume
(HYP).  If `f ∈ ScuspTestFn d χ` and `1 ∉ Supp θ_f`, then `J(f) = m_geom(θ_f)`.
Status: **proved** from the partition of unity `geomAt_glue`, the compact support of `θ_f`
modulo conjugation and `A_G(F)` (`thetaF_hasCompactSupportModConjAG`), the cut
`exists_scusp_cut`, and the two local statements `exists_null_nhd_of_nearCentral` (near `A_G(F)`)
and `exists_good_nhd_of_not_nearCentral` (semisimple descent with (HYP) for `restrictFix`, at
elliptic points; non-elliptic points by `isGeomGood_of_disjoint_ell`). -/
theorem geomAt_away (h : HYP ψ d) (χ : CentralCharOn d) {f : ↥d.G → ℂ}
    (hf : f ∈ ScuspTestFn d χ) (h1 : VanishesNearOne d (thetaF d f)) :
    distribJ d ψ f = mGeom ψ d (thetaF d f) := by
  classical
  obtain ⟨C, hC, hsupp⟩ := thetaF_hasCompactSupportModConjAG d χ hf
  have hloc : ∀ c : ↥d.G, ∃ Ω, IsInvariantClopen d Ω ∧ c ∈ Ω ∧ (IsGeomGood ψ d χ Ω ∨
      ∀ g ∈ Ω, g ∈ regularSet d.G d.lie → thetaF d f g = 0) := by
    intro c
    by_cases hc : IsNearCentral d c
    · obtain ⟨Ω, hΩ, hcΩ, h0⟩ :=
        exists_null_nhd_of_nearCentral d χ (thetaF_mem_QC d χ hf) h1 hc
      exact ⟨Ω, hΩ, hcΩ, Or.inr h0⟩
    · obtain ⟨Ω, hΩ, hcΩ, hg⟩ := exists_isGeomGood_of_not_nearCentral ψ d χ h hc
      exact ⟨Ω, hΩ, hcΩ, Or.inl hg⟩
  choose Ω hΩ hcΩ hgood using hloc
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun c : C => Ω c) (fun c => (hΩ c).1)
    (fun c hc => Set.mem_iUnion.2 ⟨⟨c, hc⟩, hcΩ c⟩)
  refine geomAt_glue ψ d χ h (fun c : C => Ω c) (fun c => hΩ c) (thetaF d f)
    (fun c => hgood c) t f hf fun g hg hne => ⟨hne, ?_⟩
  obtain ⟨a, x, c, hc, rfl⟩ := hsupp g hg hne
  obtain ⟨i, hi, hci⟩ := Set.mem_iUnion₂.1 (ht hc)
  exact Set.mem_biUnion hi ((hΩ i).2.2.2 a _ ((hΩ i).2.2.1 x c hci))

end Away

end GSpinGGP
