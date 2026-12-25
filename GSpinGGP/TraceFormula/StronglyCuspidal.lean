/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.TraceFormula
import GSpinGGP.TraceFormula.Basic
import GSpinGGP.TraceFormula.EllipticCompact

/-!
# Strongly cuspidal functions: elliptic isolation and the inline cuspidality condition

`bp_scusp_surj_ell` adapts Beuzart-Plessis, Astérisque 418, Cor 5.7.2(i), which assumes a compact
centre; it is proved in `TraceFormula/Scusp.lean` (covering and gluing) from
`exists_isCompact_ellRegSet_modConjAG` below (relative compactness of the elliptic regular set
modulo conjugation and `A_G(F)`) and `exists_scuspSurjOn_nhd_ell`
(`TraceFormula/EllipticLocalSurj.lean`; local surjectivity of `f ↦ θ_f` near an elliptic point).

`IsStronglyCuspidalInline` is strong cuspidality in the form used by `bp_thetaF_exists`
(`TraceFormula/ThetaFRepresents.lean`), and `isStronglyCuspidal_iff_inline` identifies it with
`IsStronglyCuspidal` on `C_c^∞(G(F))`.
-/

open MeasureTheory Topology Filter

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

namespace LitTF

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **Surjectivity of `f ↦ θ_f` onto `QC_c(Ω)`** (BP §4.1, §5.7; `p`-adic, untwisted on `G(F)`):
every quasi-character `θ₀` (for every `ψ`) whose support on `G_reg(F)` is contained in `C₀^{G(F)}`
for a compact `C₀ ⊆ Ω` is `θ_{f₀}` on `G_reg(F)` for a strongly cuspidal `f₀ ∈ C_c^∞(G(F))`
supported in `Ω`.  "`θ_{f₀}` on `G_reg(F)`" is written as in `bp_thetaF_exists`: some locally
integrable `θ`, continuous on `G_reg(F)` and equal to `θ₀` there, represents the orbital pairing of
`f₀`.  This is the last clause of `bp_scusp_surj_ell` (`TraceFormula/Scusp.lean`) for a given
`Ω`. -/
def ScuspSurjOn (d : GGPData F) (Ω : Set ↥d.G) : Prop :=
  ∀ θ₀ : ↥d.G → ℂ, (∀ ψ : NontrivialAddChar F, IsQuasiCharacter d.G d.lie d.bilin ψ θ₀) →
    (∃ C₀ : Set ↥d.G, IsCompact C₀ ∧ C₀ ⊆ Ω ∧
      ∀ g ∈ regularSet d.G d.lie, θ₀ g ≠ 0 → ∃ x c : ↥d.G, c ∈ C₀ ∧ g = x * c * x⁻¹) →
    ∃ f₀ : ↥d.G → ℂ, f₀ ∈ testFunctions ↥d.G ∧
      (∀ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV), d.IsProperFlagPair FW FV →
        ∀ p ∈ d.whittB FW FV, ∫ u : ↥(d.whittU FW FV), f₀ (p * u) ∂Measure.haar = 0) ∧
      Function.support f₀ ⊆ Ω ∧
      ∃ θ : ↥d.G → ℂ, LocallyIntegrable θ Measure.haar ∧
        ContinuousOn θ (regularSet d.G d.lie) ∧ Set.EqOn θ θ₀ (regularSet d.G d.lie) ∧
        ∀ f' ∈ testFunctions ↥d.G,
          ∫ g : ↥d.G, θ g * f' g ∂Measure.haar =
            ∫ x : ↥d.G ⧸ d.AG,
              (∫ g : ↥d.G, f₀ ((Quotient.out x)⁻¹ * g * Quotient.out x) * f' g ∂Measure.haar)
              ∂Measure.haar

/-- **The elliptic regular set is relatively compact modulo conjugation and `A_G(F)`**
(`p`-adic): there is a compact `K` contained in the closure of `G(F)_{ell,reg}` such that every
elliptic regular `g` is `a · x c x⁻¹` with `a ∈ A_G(F)`, `x ∈ G(F)`, `c ∈ K`.

Proof (`TraceFormula/EllipticCompact.lean`): the maximal tori `T_x` of `GSpin(W)` attached to
elliptic elements fall into finitely many `GSpin(W)(F)`-conjugacy classes (`finite_gammaClass`, from
Borel–Serre, Comment. Math. Helv. 39 (1964), Thm. 6.1, by the twisting argument; Borel–Serre's
Cor. 6.5 is the direct statement), and `T_x(F)/F^×` is compact for each of them; the `V` factor
is handled by the same result for an auxiliary datum with `W' ≅ V`, and a hyperbolic-plane
factor is all of `A_{GSpin(U)}`.  Ellipticity is defined by compactness of `Z_G(g)` modulo
`A_G(F)` (`ellipticRegularSet`), which gives the compactness of the components' centralizers
modulo scalars.  So every elliptic regular `g` is conjugate into `A_G(F) · K'` for one compact
`K'`, and `K = K' ∩ cl(G_ell,reg(F))` works: `G_ell,reg(F)` is stable under conjugation and under
`A_G(F)` (`conj_mem_ellRegSet`, `mul_mem_ellRegSet_of_mem_AG`).

Used, with `exists_scuspSurjOn_nhd_ell`, to prove `bp_scusp_surj_ell`
(`TraceFormula/Scusp.lean`). -/
theorem exists_isCompact_ellRegSet_modConjAG (d : GGPData F) :
    ∃ K : Set ↥d.G, IsCompact K ∧ K ⊆ closure (ellipticRegularSet d.G d.lie d.AG) ∧
      ∀ g ∈ ellipticRegularSet d.G d.lie d.AG,
        ∃ (a : ↥d.AG) (x c : ↥d.G), c ∈ K ∧ g = (a : ↥d.G) * (x * c * x⁻¹) := by
  obtain ⟨KW, hKW, hW⟩ := GGPData.exists_isCompact_fst_ellRegSet d
  obtain ⟨KV, hKV, hV⟩ := GGPData.exists_isCompact_snd_ellRegSet d
  refine ⟨(d.pair '' (KW ×ˢ KV)) ∩ closure (ellipticRegularSet d.G d.lie d.AG),
    ((hKW.prod hKV).image d.continuous_pair).inter_right isClosed_closure,
    Set.inter_subset_right, fun g hg => ?_⟩
  obtain ⟨u, kW, hkW, aW, haW, heW⟩ := hW g hg
  obtain ⟨v, kV, hkV, aV, haV, heV⟩ := hV g hg
  set y := d.pair (u, v)
  set kc := d.pair (kW, kV)
  let a : ↥d.AG := ⟨d.pair (aW, aV), ⟨(aW, aV), ⟨haW, haV⟩, rfl⟩⟩
  have hy : y * g * y⁻¹ = kc * a := by
    have e : y * g * y⁻¹ = d.pair ((u, v) * (d.fst g, d.snd g) * (u, v)⁻¹) := by
      rw [map_mul, map_mul, map_inv, d.pair_fst_snd]
    rw [e, show kc * (a : ↥d.G) = d.pair ((kW, kV) * (aW, aV)) from (map_mul _ _ _).symm]
    congr 1
    exact Prod.ext heW heV
  have hcent : ∀ z : ↥d.G, z * (a : ↥d.G) = a * z := fun z =>
    (Subgroup.mem_center_iff.mp (d.AG_le_center a.property) z)
  refine ⟨a, y⁻¹, kc, ⟨⟨(kW, kV), ⟨hkW, hkV⟩, rfl⟩, subset_closure ?_⟩, ?_⟩
  · have e : kc = ((a⁻¹ : ↥d.AG) : ↥d.G) * (y * g * y⁻¹) := by
      rw [hy, Subgroup.coe_inv, ← mul_assoc, mul_assoc, hcent kc, ← mul_assoc, inv_mul_cancel,
        one_mul]
    rw [e]
    exact mul_mem_ellRegSet_of_mem_AG d _ (conj_mem_ellRegSet d y hg)
  · calc g = y⁻¹ * (y * g * y⁻¹) * y := by group
      _ = y⁻¹ * (kc * a) * y := by rw [hy]
      _ = (a : ↥d.G) * (y⁻¹ * kc * y⁻¹⁻¹) := by
        rw [hcent kc, inv_inv, ← mul_assoc, hcent y⁻¹]; group

end LitTF

/-! ## Strong cuspidality in inline form -/

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- Strong cuspidality in the form used by `bp_thetaF_exists` (Thesis §4.5; BP §5.1): for every proper
flag pair and `p ∈ P(F)`, `∫_{U(F)} f(p u) du = 0` (no integrability clause). -/
def IsStronglyCuspidalInline (f : ↥d.G → ℂ) : Prop :=
  ∀ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV), d.IsProperFlagPair FW FV →
    ∀ p ∈ d.whittB FW FV, ∫ u : ↥(d.whittU FW FV), f (p * u) ∂Measure.haar = 0

/-- `IsStronglyCuspidal` implies the inline form of `bp_thetaF_exists` (drop integrability). -/
theorem IsStronglyCuspidal.inline {f : ↥d.G → ℂ} (hf : IsStronglyCuspidal d f) :
    IsStronglyCuspidalInline d f :=
  fun FW FV h p hp => (hf FW FV h p hp).2

/-- For `f ∈ C_c^∞(G(F))`, `u ↦ f(p u)` is integrable on `U(F)` (it is continuous with compact
support, `U(F)` being closed). -/
theorem integrable_parabolicU_of_testFunctions {f : ↥d.G → ℂ} (hf : f ∈ testFunctions ↥d.G)
    (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (p : ↥d.G) :
    Integrable (fun u : ↥(d.whittU FW FV) => f (p * u)) Measure.haar := by
  have hemb : IsClosedEmbedding (fun u : ↥(d.whittU FW FV) => p * (u : ↥d.G)) :=
    (Homeomorph.mulLeft p).isClosedEmbedding.comp
      (d.isClosed_whittU FW FV).isClosedEmbedding_subtypeVal
  exact (hf.1.continuous.comp hemb.continuous).integrable_of_hasCompactSupport
    (hf.2.comp_isClosedEmbedding hemb)

/-- **Bridge to `bp_thetaF_exists`**: on `C_c^∞(G(F))` the two forms of
strong cuspidality (Thesis §4.5) agree. -/
theorem isStronglyCuspidal_iff_inline {f : ↥d.G → ℂ} (hf : f ∈ testFunctions ↥d.G) :
    IsStronglyCuspidal d f ↔ IsStronglyCuspidalInline d f :=
  ⟨IsStronglyCuspidal.inline d, fun h FW FV hFV p hp =>
    ⟨integrable_parabolicU_of_testFunctions d hf FW FV p, h FW FV hFV p hp⟩⟩

end GSpinGGP
