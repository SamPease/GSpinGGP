/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviModulus
import GSpinGGP.TraceFormula.XiG
import GSpinGGP.Foundations.OrbitChart
import GSpinGGP.GGP.Contraction
import TauCeti.Analysis.Normed.Module.QuadraticMap

/-!
# Estimates for Harish-Chandra's `Ξ` on Levi subgroups and log-norms on `M · U`

Properties of Harish-Chandra's `Ξ` function and the log-norm `σ_G` relative to a parabolic
subgroup `P = M U` (Waldspurger 2003, §II.1, §II.3; Beuzart-Plessis, Astérisque 418, §1.5):

* `IwasawaPair.xi_inv`: `Ξ(g⁻¹) = Ξ(g)` on a unimodular group (Waldspurger 2003, Lemme II.1.4,
  p. 252).
* `IwasawaPair.exists_xi_mul_le`, `IwasawaPair.exists_xi_mul_mul_le`: comparability of `Ξ` under
  bounded translates (Waldspurger 2003, Lemme II.1.2, p. 251).
* `GGPData.FlagLeviDatum.exists_integral_U_xiHC_le`: integral of `Ξ^G(m u) σ_G(m u)^{-D'}` over
  `L.U` with factor `δ_{L.P}(m)^{1/2}` (Beuzart-Plessis, Prop. 1.5.1(iv), p. 25; deduced from
  `exists_integral_oppU_xiHC_le` applied to `L.opp` and `modularCharacter_oppP_eq_inv`).
* `GGPData.FlagLeviDatum.xi_eq_integral_K`, `GGPData.FlagLeviDatum.xi_le_integral_K`: induction
  in stages `Ξ^G(g) = ∫_K δ_P(m_P(kg))^{1/2} Ξ^M(m_P(kg)) dk` (Waldspurger 2003, Lemme II.1.6,
  pp. 252–253; Beuzart-Plessis, Prop. 1.5.1(iii), p. 25).
* `GGPData.FlagLeviDatum.logNorm_mul_equiv`, `GGPData.FlagLeviDatum.logNorm_unip_mul_equiv`:
  `σ_G(m u) ≍ max(σ_G(m), σ_G(u))` on `L.M × L.U` (Waldspurger 2003, Lemme II.3.1, pp. 254–255).
* `GGPData.FlagLeviDatum.exists_sqrt_delta_le_xi_of_adOppUnip_le`,
  `GGPData.FlagLeviDatum.le_xi_of_mem_chamber`: lower bound `c δ_0(m)^{1/2} ≤ Ξ^G(m)` on the
  dominant chamber `M_0^+` (Waldspurger 2003, Lemme II.1.1, p. 251; Beuzart-Plessis,
  Prop. 1.5.1(i), p. 24).
-/

noncomputable section

open MeasureTheory Topology Module
open scoped Matrix DirectSum

set_option linter.unusedSectionVars false

namespace GSpinGGP

/-! ## 1. Inversion and bounded translates of `IwasawaPair.xi` (Waldspurger 2003, II.1.2, II.1.4) -/

namespace IwasawaPair

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (I : IwasawaPair G)

/-- **Inversion symmetry of `Ξ`** (Waldspurger 2003, Lemme II.1.4, p. 252): `Ξ(g⁻¹) = Ξ(g)` on a
unimodular locally compact Hausdorff second-countable group. -/
theorem xi_inv [T2Space G] [SecondCountableTopology G]
    [(Measure.haar : Measure G).IsMulRightInvariant] (g : G) :
    I.xi g⁻¹ = I.xi g := by
  set ψ : G → ℝ := fun x => Real.sqrt (I.rho (x * g⁻¹)) * Real.sqrt (I.rho x) with hψ
  have hψc : Continuous ψ :=
    (Real.continuous_sqrt.comp (I.continuous_rho.comp (continuous_id.mul continuous_const))).mul
      (Real.continuous_sqrt.comp I.continuous_rho)
  have hψP : ∀ (p : ↥I.P) (x : G), ((ψ ((p : G) * x) : ℝ) : ℂ) = (I.delta p : ℂ) * (ψ x : ℂ) := by
    intro p x
    have hd := (I.delta_pos p).le
    simp only [hψ, mul_assoc, I.rho_mul_left, Real.sqrt_mul hd]
    rw [← Complex.ofReal_mul]
    congr 1
    linear_combination (Real.sqrt (I.rho (x * g⁻¹)) * Real.sqrt (I.rho x)) * Real.mul_self_sqrt hd
  have hC := I.integral_K_mul_right (φ := fun x => (ψ x : ℂ))
    (Complex.continuous_ofReal.comp hψc) hψP g
  rw [integral_complex_ofReal, integral_complex_ofReal] at hC
  have hR := Complex.ofReal_injective hC
  have hL_eq : (fun k : ↥I.K => ψ ((k : G) * g)) =
      fun k : ↥I.K => Real.sqrt (I.rho ((k : G) * g)) := funext fun k => by
    simp only [hψ, mul_inv_cancel_right, I.rho_eq_one_of_mem k.property, Real.sqrt_one, one_mul]
  have hR_eq : (fun k : ↥I.K => ψ (k : G)) =
      fun k : ↥I.K => Real.sqrt (I.rho ((k : G) * g⁻¹)) := funext fun k => by
    simp only [hψ, I.rho_eq_one_of_mem k.property, Real.sqrt_one, mul_one]
  rw [hL_eq, hR_eq] at hR
  unfold xi
  rw [hR]

/-- **Right translates of `Ξ` on a compact set** (Waldspurger 2003, Lemme II.1.2, p. 251): for
every compact `S ⊆ G`, there exists `C > 0` with `Ξ(g s) ≤ C Ξ(g)` for all `g ∈ G` and `s ∈ S`. -/
theorem exists_xi_mul_le {S : Set G} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, ∀ s ∈ S, I.xi (g * s) ≤ C * I.xi g := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨1, one_pos, fun _ _ hs => hs.elim⟩
  have hcont : Continuous (fun p : G × G => Real.sqrt (I.rho (p.1 * p.2))) :=
    Real.continuous_sqrt.comp (I.continuous_rho.comp (continuous_fst.mul continuous_snd))
  obtain ⟨⟨k₀, s₁⟩, -, hmax⟩ := (I.isCompact_K.prod hS).exists_isMaxOn
    ⟨(1, s₀), I.K.one_mem, hs₀⟩ hcont.continuousOn
  set C : ℝ := Real.sqrt (I.rho (k₀ * s₁))
  have hC : 0 < C := Real.sqrt_pos.2 (I.rho_pos _)
  refine ⟨C, hC, fun g s hs => ?_⟩
  have hpt : ∀ k : ↥I.K,
      Real.sqrt (I.rho ((k : G) * (g * s))) ≤ C * Real.sqrt (I.rho ((k : G) * g)) := by
    intro k
    have hmem : ((I.iwK ((k : G) * g) : G), s) ∈ (I.K : Set G) ×ˢ S :=
      Set.mk_mem_prod (I.iwK ((k : G) * g)).property hs
    have hle : Real.sqrt (I.rho ((I.iwK ((k : G) * g) : G) * s)) ≤ C :=
      isMaxOn_iff.1 hmax ((I.iwK ((k : G) * g) : G), s) hmem
    rw [← mul_assoc, I.rho_mul, Real.sqrt_mul (I.rho_pos _).le, mul_comm C]
    exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
  unfold xi
  have hμ : 0 ≤ ((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ :=
    inv_nonneg.2 ENNReal.toReal_nonneg
  calc ((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ *
          ∫ k : ↥I.K, Real.sqrt (I.rho ((k : G) * (g * s))) ∂Measure.haar
      ≤ ((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ *
          ∫ k : ↥I.K, (C * Real.sqrt (I.rho ((k : G) * g))) ∂Measure.haar := by
        refine mul_le_mul_of_nonneg_left ?_ hμ
        exact integral_mono (I.integrable_sqrt_rho_mul (g * s))
          ((I.integrable_sqrt_rho_mul g).const_mul C) hpt
    _ = C * (((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ *
          ∫ k : ↥I.K, Real.sqrt (I.rho ((k : G) * g)) ∂Measure.haar) := by
        rw [integral_const_mul]; ring

/-- **Two-sided translates of `Ξ` on compact sets** (Waldspurger 2003, Lemme II.1.2, p. 251): on a
unimodular group, for compact `S₁, S₂ ⊆ G` there exists `C > 0` with `Ξ(s₁ g s₂) ≤ C Ξ(g)`. -/
theorem exists_xi_mul_mul_le [T2Space G] [SecondCountableTopology G]
    [(Measure.haar : Measure G).IsMulRightInvariant] {S₁ S₂ : Set G} (hS₁ : IsCompact S₁)
    (hS₂ : IsCompact S₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, I.xi (s₁ * g * s₂) ≤ C * I.xi g := by
  obtain ⟨C₁, hC₁, h₁⟩ := I.exists_xi_mul_le hS₁.inv
  obtain ⟨C₂, hC₂, h₂⟩ := I.exists_xi_mul_le hS₂
  refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun g s₁ hs₁ s₂ hs₂ => ?_⟩
  have h1 : I.xi (s₁ * g * s₂) ≤ C₂ * I.xi (s₁ * g) := h₂ (s₁ * g) s₂ hs₂
  have h2 : I.xi (s₁ * g) ≤ C₁ * I.xi g := by
    rw [← I.xi_inv (s₁ * g), mul_inv_rev, ← I.xi_inv g]
    exact h₁ g⁻¹ s₁⁻¹ (Set.inv_mem_inv.2 hs₁)
  calc I.xi (s₁ * g * s₂) ≤ C₂ * I.xi (s₁ * g) := h1
    _ ≤ C₂ * (C₁ * I.xi g) := mul_le_mul_of_nonneg_left h2 hC₂.le
    _ = (C₂ * C₁) * I.xi g := by ring

end IwasawaPair

/-! ## 2. Parabolic estimates in `G = GSpin(W) × GSpin(V)` -/

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace FlagLeviDatum

variable (L : d.FlagLeviDatum)

private theorem integral_subgroup_congr {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H₁ H₂ : Subgroup G} (h : H₁ = H₂) [LocallyCompactSpace ↥H₁] [LocallyCompactSpace ↥H₂]
    (f : G → ℝ) :
    (Integrable (fun u : ↥H₁ => f u) Measure.haar ↔
      Integrable (fun u : ↥H₂ => f u) Measure.haar) ∧
    ∫ u : ↥H₁, f u ∂Measure.haar = ∫ u : ↥H₂, f u ∂Measure.haar := by
  subst h; exact ⟨Iff.rfl, rfl⟩

private theorem iwasawaPair_subgroup_congr {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {M₁ M₂ : Subgroup G} (h : M₁ = M₂) [LocallyCompactSpace ↥M₁] [LocallyCompactSpace ↥M₂]
    (IM : IwasawaPair ↥M₁) :
    ∃ IM' : IwasawaPair ↥M₂,
      (∀ x : G, (hx : x ∈ M₁) → IM.xi ⟨x, hx⟩ = IM'.xi ⟨x, h ▸ hx⟩) ∧
      (∀ P : Subgroup G, IM.P = P.subgroupOf M₁ → IM'.P = P.subgroupOf M₂) := by
  subst h; exact ⟨IM, fun _ _ => rfl, fun _ hP => hP⟩

/-- **Integral of `Ξ^G` over `L.U`** (Beuzart-Plessis, Astérisque 418, Prop. 1.5.1(iv), p. 25):
for `IW.P0 ≤ L.opp.P` and any Levi Iwasawa pair `IM'` with `IM'.P = IW.P0.subgroupOf L.M`,
`δ_{L.P}(m)^{1/2} ∫_{L.U} Ξ^G(m u) σ_G(m u)^{-D'} du ≤ C Ξ^M(m) σ_G(m)^{-D}`. -/
theorem exists_integral_U_xiHC_le (IW : d.IwasawaDatum) (hP0 : IW.P0 ≤ L.opp.P)
    (IM' : IwasawaPair ↥L.M) (hIMP : IM'.P = IW.P0.subgroupOf L.M) (D : ℕ) :
    ∃ (D' : ℕ) (C : ℝ), 0 < C ∧ ∀ m : ↥L.M,
      Integrable (fun u : ↥L.U =>
          IW.xiHC ((m : ↥d.G) * (u : ↥d.G)) * (d.logNormG ((m : ↥d.G) * (u : ↥d.G)) ^ D')⁻¹)
        (Measure.haar : Measure ↥L.U) ∧
      Real.sqrt (Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) : ℝ) *
        ∫ u : ↥L.U,
          IW.xiHC ((m : ↥d.G) * (u : ↥d.G)) * (d.logNormG ((m : ↥d.G) * (u : ↥d.G)) ^ D')⁻¹
          ∂(Measure.haar : Measure ↥L.U) ≤
        C * IM'.xi m * (d.logNormG (m : ↥d.G) ^ D)⁻¹ := by
  obtain ⟨IM_opp, hxi_eq, hP_eq⟩ := iwasawaPair_subgroup_congr L.opp_M.symm IM'
  obtain ⟨D', C, hC, hbound⟩ :=
    L.opp.exists_integral_oppU_xiHC_le IW hP0 IM_opp (hP_eq IW.P0 hIMP) D
  refine ⟨D', C, hC, fun m => ?_⟩
  let m_opp : ↥L.opp.M := ⟨(m : ↥d.G), L.opp_M.symm ▸ m.property⟩
  obtain ⟨hint_opp, hineq_opp⟩ := hbound m_opp
  obtain ⟨hint_iff, hint_eq⟩ := integral_subgroup_congr L.opp_opp_U
    (fun g : ↥d.G => IW.xiHC ((m : ↥d.G) * g) * (d.logNormG ((m : ↥d.G) * g) ^ D')⁻¹)
  refine ⟨hint_iff.1 hint_opp, ?_⟩
  have hmod :
      (Real.sqrt (Measure.modularCharacter
        (⟨(m_opp : ↥d.G), L.opp.isLevi.le m_opp.property⟩ : ↥L.opp.P) : ℝ))⁻¹ =
      Real.sqrt (Measure.modularCharacter
        (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) : ℝ) := by
    rw [L.modularCharacter_oppP_eq_inv m, NNReal.coe_inv, Real.sqrt_inv, inv_inv]
  rw [hmod, hint_eq, ← hxi_eq (m : ↥d.G) m.property] at hineq_opp
  exact hineq_opp

private theorem rho_mul_left_eq_mul_modularCharacter {FW0 : IsotropicFlag d.QW}
    {FV0 : IsotropicFlag d.QV} (hW0 : FW0.IsFull) (hV0 : FV0.IsFull)
    (hP0 : d.whittB FW0 FV0 ≤ L.P) (I : IwasawaPair ↥d.G) (hIP : I.P = d.whittB FW0 FV0)
    (IM : IwasawaPair ↥L.M) (hIMP : IM.P = I.P.subgroupOf L.M) (hIMK : IM.K = I.K.subgroupOf L.M)
    {m : ↥L.M} {u k x : ↥d.G} (hu : u ∈ L.U) (hk : k ∈ I.K)
    (hx : x = (m : ↥d.G) * u * k) (kM : ↥IM.K) :
    I.rho (((kM : ↥L.M) : ↥d.G) * x) =
      IM.rho ((kM : ↥L.M) * m) *
        (Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) : ℝ) := by
  have hUL : L.U ≤ I.P := hIP.symm ▸ L.U_le_whittB_of_le hW0 hV0 hP0
  have hIP_le : I.P ≤ L.P := hIP.symm ▸ hP0
  set y : ↥L.M := (kM : ↥L.M) * m
  set pM : ↥IM.P := IM.iwP y
  set kM' : ↥IM.K := IM.iwK y
  have hy_eq : (pM : ↥L.M) * (kM' : ↥L.M) = y := IM.iwP_mul_iwK y
  set u' : ↥d.G := ((kM' : ↥L.M) : ↥d.G) * u * (((kM' : ↥L.M) : ↥d.G))⁻¹
  have hu' : u' ∈ L.U := (L.conjU (kM' : ↥L.M) ⟨u, hu⟩).property
  have hpM_mem : ((pM : ↥L.M) : ↥d.G) ∈ I.P := by
    have : (pM : ↥L.M) ∈ I.P.subgroupOf L.M := hIMP ▸ pM.property
    exact this
  have hkM'_mem : ((kM' : ↥L.M) : ↥d.G) ∈ I.K := by
    have : (kM' : ↥L.M) ∈ I.K.subgroupOf L.M := hIMK ▸ kM'.property
    exact this
  have hdecomp : (((kM : ↥L.M) : ↥d.G) * x) =
      (((⟨((pM : ↥L.M) : ↥d.G), hpM_mem⟩ * ⟨u', hUL hu'⟩ : ↥I.P) : ↥d.G)) *
        (((kM' : ↥L.M) : ↥d.G) * k) := by
    have hyG : ((pM : ↥L.M) : ↥d.G) * ((kM' : ↥L.M) : ↥d.G) =
        ((kM : ↥L.M) : ↥d.G) * (m : ↥d.G) := by
      have := congrArg (fun z : ↥L.M => (z : ↥d.G)) hy_eq
      simpa [y] using this
    rw [hx]
    change ((kM : ↥L.M) : ↥d.G) * ((m : ↥d.G) * u * k) =
      (((pM : ↥L.M) : ↥d.G) * (((kM' : ↥L.M) : ↥d.G) * u * ((kM' : ↥L.M) : ↥d.G)⁻¹)) *
        (((kM' : ↥L.M) : ↥d.G) * k)
    calc ((kM : ↥L.M) : ↥d.G) * ((m : ↥d.G) * u * k)
        = (((kM : ↥L.M) : ↥d.G) * (m : ↥d.G)) * u * k := by group
      _ = (((pM : ↥L.M) : ↥d.G) * ((kM' : ↥L.M) : ↥d.G)) * u * k := by rw [← hyG]
      _ = (((pM : ↥L.M) : ↥d.G) * (((kM' : ↥L.M) : ↥d.G) * u * ((kM' : ↥L.M) : ↥d.G)⁻¹)) *
            (((kM' : ↥L.M) : ↥d.G) * k) := by group
  rw [I.rho_eq_delta (I.K.mul_mem hkM'_mem hk) hdecomp, I.delta_mul]
  have hu'_one : I.delta ⟨u', hUL hu'⟩ = 1 := by
    have h1 := L.modularCharacter_P_eq_one_of_mem_U I.isClosed_P hUL hu'
    change (Measure.modularCharacter (⟨u', hUL hu'⟩ : ↥I.P) : ℝ) = 1
    rw [h1, NNReal.coe_one]
  rw [hu'_one, mul_one]
  -- Two-step modular character formula on `I.P ≤ L.P`: `I.delta pM = IM.delta pM * δ_{L.P}(pM)`.
  have hmod_le :
      I.delta ⟨((pM : ↥L.M) : ↥d.G), hpM_mem⟩ =
        IM.delta pM *
          (Measure.modularCharacter
            (⟨((pM : ↥L.M) : ↥d.G), L.isLevi.le (pM : ↥L.M).property⟩ : ↥L.P) : ℝ) := by
    have : LocallyCompactSpace ↥(I.P.subgroupOf L.M) :=
      (I.isClosed_P.preimage continuous_subtypeVal).locallyCompactSpace
    have htwo := L.modularCharacter_le_eq_mul hUL hIP_le
      ⟨(pM : ↥L.M), hpM_mem⟩
    have hIM_eq :
        (Measure.modularCharacter (⟨(pM : ↥L.M), hpM_mem⟩ : ↥(I.P.subgroupOf L.M)) : ℝ) =
          IM.delta pM := by
      have hsub : ∀ {Q₁ Q₂ : Subgroup ↥L.M} (h : Q₁ = Q₂)
          [LocallyCompactSpace ↥Q₁] [LocallyCompactSpace ↥Q₂] (z : ↥L.M) (hz : z ∈ Q₁),
          Measure.modularCharacter (⟨z, hz⟩ : ↥Q₁) =
            Measure.modularCharacter (⟨z, h ▸ hz⟩ : ↥Q₂) := by
        rintro Q₁ _ rfl _ _ _ _; rfl
      have h1 := hsub hIMP.symm (pM : ↥L.M) hpM_mem
      exact congrArg NNReal.toReal h1
    change (Measure.modularCharacter (⟨((pM : ↥L.M) : ↥d.G), hpM_mem⟩ : ↥I.P) : ℝ) = _
    rw [htwo, NNReal.coe_mul, hIM_eq]
  rw [hmod_le]
  -- Show `δ_{L.P}(pM) = δ_{L.P}(m)` since `pM * kM' = kM * m` and `IM.K` is compact in `L.P`.
  have hK_mod : ∀ z : ↥IM.K,
      Measure.modularCharacter (⟨((z : ↥L.M) : ↥d.G), L.isLevi.le (z : ↥L.M).property⟩ : ↥L.P) =
        1 := by
    intro z
    let inc : ↥L.M →* ↥L.P := Subgroup.inclusion L.isLevi.le
    have hinc_cont : Continuous inc := continuous_subtypeVal.subtype_mk _
    have hK_comp : IsCompact ((IM.K.map inc : Subgroup ↥L.P) : Set ↥L.P) := by
      change IsCompact (inc '' (IM.K : Set ↥L.M))
      exact IM.isCompact_K.image hinc_cont
    exact TauCeti.modularCharacter_eq_one_of_mem_of_isCompact hK_comp ⟨(z : ↥L.M), z.property, rfl⟩
  have hpM_mod :
      Measure.modularCharacter (⟨((pM : ↥L.M) : ↥d.G), L.isLevi.le (pM : ↥L.M).property⟩ : ↥L.P) =
        Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) := by
    have hP_eq :
        (⟨((pM : ↥L.M) : ↥d.G), L.isLevi.le (pM : ↥L.M).property⟩ : ↥L.P) *
          ⟨((kM' : ↥L.M) : ↥d.G), L.isLevi.le (kM' : ↥L.M).property⟩ =
        ⟨((kM : ↥L.M) : ↥d.G), L.isLevi.le (kM : ↥L.M).property⟩ *
          ⟨(m : ↥d.G), L.isLevi.le m.property⟩ := by
      apply Subtype.ext
      have := congrArg (fun z : ↥L.M => (z : ↥d.G)) hy_eq
      simpa [y] using this
    have h := congrArg Measure.modularCharacter hP_eq
    rw [map_mul, map_mul, hK_mod kM', hK_mod kM, mul_one, one_mul] at h
    exact h
  rw [hpM_mod]
  rfl

/-- **Induction in stages for `Ξ^G`, exact form** (Waldspurger 2003, Lemme II.1.6, pp. 252–253;
Beuzart-Plessis, Astérisque 418, Prop. 1.5.1(iii), p. 25): for compatible Iwasawa pairs `(I, IM)`
with `I.P = d.whittB FW0 FV0 ≤ L.P`, `IM.P = I.P.subgroupOf L.M`, `IM.K = I.K.subgroupOf L.M`, and
any `mP : G → L.M` with `g ∈ mP(g) L.U I.K`,
`I.xi g = ∫_K δ_{L.P}(mP(k g))^{1/2} IM.xi(mP(k g)) dk` (probability Haar measure on `I.K`). -/
theorem xi_eq_integral_K {FW0 : IsotropicFlag d.QW} {FV0 : IsotropicFlag d.QV}
    (hW0 : FW0.IsFull) (hV0 : FV0.IsFull) (hP0 : d.whittB FW0 FV0 ≤ L.P)
    (I : IwasawaPair ↥d.G) (hIP : I.P = d.whittB FW0 FV0)
    (IM : IwasawaPair ↥L.M) (hIMP : IM.P = I.P.subgroupOf L.M) (hIMK : IM.K = I.K.subgroupOf L.M)
    (mP : ↥d.G → ↥L.M) (hmP : ∀ g : ↥d.G, ∃ u ∈ L.U, ∃ k ∈ I.K, g = (mP g : ↥d.G) * u * k)
    (g : ↥d.G) :
    I.xi g = ((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ *
      ∫ k : ↥I.K,
        Real.sqrt (Measure.modularCharacter
          (⟨(mP ((k : ↥d.G) * g) : ↥d.G), L.isLevi.le (mP _).property⟩ : ↥L.P) : ℝ) *
        IM.xi (mP ((k : ↥d.G) * g)) ∂Measure.haar := by
  set μK : Measure ↥I.K := Measure.haar
  set μKM : Measure ↥IM.K := Measure.haar
  have hinner : ∀ x : ↥d.G,
      Real.sqrt (Measure.modularCharacter
        (⟨(mP x : ↥d.G), L.isLevi.le (mP x).property⟩ : ↥L.P) : ℝ) * IM.xi (mP x) =
      (μKM Set.univ).toReal⁻¹ *
        ∫ kM : ↥IM.K, Real.sqrt (I.rho (((kM : ↥L.M) : ↥d.G) * x)) ∂μKM := by
    intro x
    obtain ⟨u, hu, k, hk, hx⟩ := hmP x
    have hpt : ∀ kM : ↥IM.K,
        Real.sqrt (I.rho (((kM : ↥L.M) : ↥d.G) * x)) =
        Real.sqrt (Measure.modularCharacter
          (⟨(mP x : ↥d.G), L.isLevi.le (mP x).property⟩ : ↥L.P) : ℝ) *
          Real.sqrt (IM.rho ((kM : ↥L.M) * mP x)) := fun kM => by
      rw [L.rho_mul_left_eq_mul_modularCharacter hW0 hV0 hP0 I hIP IM hIMP hIMK hu hk hx kM,
        mul_comm, Real.sqrt_mul (NNReal.coe_nonneg _)]
    simp_rw [hpt]
    rw [integral_const_mul]
    unfold IwasawaPair.xi
    ring
  simp_rw [hinner]
  rw [integral_const_mul]
  have hcont : Continuous (Function.uncurry fun (k : ↥I.K) (kM : ↥IM.K) =>
      Real.sqrt (I.rho (((kM : ↥L.M) : ↥d.G) * ((k : ↥d.G) * g)))) :=
    Real.continuous_sqrt.comp (I.continuous_rho.comp
      ((continuous_subtypeVal.comp (continuous_subtypeVal.comp _root_.continuous_snd)).mul
        ((continuous_subtypeVal.comp _root_.continuous_fst).mul continuous_const)))
  have hswap := integral_integral_swap_of_hasCompactSupport (μ := μK) (ν := μKM) hcont
    (HasCompactSupport.of_compactSpace _)
  rw [hswap]
  have hshift : ∀ kM : ↥IM.K,
      ∫ k : ↥I.K, Real.sqrt (I.rho (((kM : ↥L.M) : ↥d.G) * ((k : ↥d.G) * g))) ∂μK =
        ∫ k : ↥I.K, Real.sqrt (I.rho ((k : ↥d.G) * g)) ∂μK := by
    intro kM
    have hkM_mem : ((kM : ↥L.M) : ↥d.G) ∈ I.K := by
      have : (kM : ↥L.M) ∈ I.K.subgroupOf L.M := hIMK ▸ kM.property
      exact this
    have htr := integral_mul_left_eq_self (μ := μK)
      (fun k : ↥I.K => Real.sqrt (I.rho ((k : ↥d.G) * g))) ⟨((kM : ↥L.M) : ↥d.G), hkM_mem⟩
    simpa only [Subgroup.coe_mul, mul_assoc] using htr
  simp_rw [hshift]
  rw [integral_const, smul_eq_mul, Measure.real]
  unfold IwasawaPair.xi
  have hμKM : (μKM Set.univ).toReal ≠ 0 := IM.haar_K_toReal_pos.ne'
  field_simp
  rfl

/-- **Existence of a continuous (locally constant) Levi projection `mP : G → L.M`**: for any
`I : IwasawaPair ↥d.G` with `I.P ≤ L.P`, there exists a continuous (right `I.K`-invariant) map
`mP : ↥d.G → ↥L.M` such that `g ∈ mP(g) L.U I.K` for all `g : ↥d.G`. -/
theorem exists_continuous_mP (I : IwasawaPair ↥d.G) (hIP : I.P ≤ L.P) :
    ∃ mP : ↥d.G → ↥L.M, Continuous mP ∧
      ∀ g : ↥d.G, ∃ u ∈ L.U, ∃ k ∈ I.K, g = (mP g : ↥d.G) * u * k := by
  let rep : ↥d.G → ↥d.G := fun g => Quotient.out (QuotientGroup.mk g : ↥d.G ⧸ I.K)
  let mP : ↥d.G → ↥L.M := fun g => L.isLevi.proj ⟨(I.iwP (rep g) : ↥d.G), hIP (I.iwP _).property⟩
  have hrep_right : ∀ g : ↥d.G, ∀ k ∈ I.K, rep (g * k) = rep g := fun g k hk => by
    change Quotient.out (QuotientGroup.mk (g * k) : ↥d.G ⧸ I.K) =
      Quotient.out (QuotientGroup.mk g : ↥d.G ⧸ I.K)
    congr 1
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using I.K.inv_mem hk
  have hmP_cont : Continuous mP :=
    (isLocallyConstant_of_mul_right_invariant I.isOpen_K fun g k hk => by
      simp only [mP, hrep_right g k hk]).continuous
  refine ⟨mP, hmP_cont, fun g => ?_⟩
  let r : ↥d.G := rep g
  have hrg : r⁻¹ * g ∈ I.K := by
    have hq : (QuotientGroup.mk r : ↥d.G ⧸ I.K) = QuotientGroup.mk g := Quotient.out_eq _
    exact QuotientGroup.eq.1 hq
  let p : ↥L.P := ⟨(I.iwP r : ↥d.G), hIP (I.iwP r).property⟩
  have hu : ((L.isLevi.proj p : ↥L.M) : ↥d.G)⁻¹ * (p : ↥d.G) ∈ L.U :=
    L.isLevi.inv_proj_mul_mem p
  refine ⟨((L.isLevi.proj p : ↥L.M) : ↥d.G)⁻¹ * (p : ↥d.G), hu,
    (I.iwK r : ↥d.G) * (r⁻¹ * g), I.K.mul_mem (I.iwK r).property hrg, ?_⟩
  have hr_iw : (I.iwP r : ↥d.G) * (I.iwK r : ↥d.G) = r := I.iwP_mul_iwK r
  change g = ((L.isLevi.proj p : ↥L.M) : ↥d.G) *
    (((L.isLevi.proj p : ↥L.M) : ↥d.G)⁻¹ * (I.iwP r : ↥d.G)) * ((I.iwK r : ↥d.G) * (r⁻¹ * g))
  calc g = r * (r⁻¹ * g) := by group
    _ = ((I.iwP r : ↥d.G) * (I.iwK r : ↥d.G)) * (r⁻¹ * g) := by rw [hr_iw]
    _ = ((L.isLevi.proj p : ↥L.M) : ↥d.G) *
          (((L.isLevi.proj p : ↥L.M) : ↥d.G)⁻¹ * (I.iwP r : ↥d.G)) *
          ((I.iwK r : ↥d.G) * (r⁻¹ * g)) := by group

/-- **Induction in stages for `Ξ^G`, upper-bound form for an arbitrary Levi Iwasawa pair `IM'`**:
with `I, IM` compatible as in `xi_eq_integral_K`, any `IM' : IwasawaPair ↥L.M` having
`IM'.P = I.P.subgroupOf L.M`, and any continuous `mP : ↥d.G → ↥L.M` with `g ∈ mP(g) L.U I.K`
(which exists by `exists_continuous_mP`), there exists `C > 0` with
`I.xi g ≤ C · (μ_K(K)⁻¹ ∫_K δ_{L.P}(mP(k g))^{1/2} IM'.xi(mP(k g)) dk)` for all `g : ↥d.G`. -/
theorem xi_le_integral_K {FW0 : IsotropicFlag d.QW} {FV0 : IsotropicFlag d.QV}
    (hW0 : FW0.IsFull) (hV0 : FV0.IsFull) (hP0 : d.whittB FW0 FV0 ≤ L.P)
    (I : IwasawaPair ↥d.G) (hIP : I.P = d.whittB FW0 FV0)
    (IM : IwasawaPair ↥L.M) (hIMP : IM.P = I.P.subgroupOf L.M) (hIMK : IM.K = I.K.subgroupOf L.M)
    (IM' : IwasawaPair ↥L.M) (hIMP' : IM'.P = I.P.subgroupOf L.M)
    (mP : ↥d.G → ↥L.M) (hmP_cont : Continuous mP)
    (hmP : ∀ g : ↥d.G, ∃ u ∈ L.U, ∃ k ∈ I.K, g = (mP g : ↥d.G) * u * k) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ↥d.G,
      I.xi g ≤ C * (((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ *
        ∫ k : ↥I.K,
          Real.sqrt (Measure.modularCharacter
            (⟨(mP ((k : ↥d.G) * g) : ↥d.G), L.isLevi.le (mP _).property⟩ : ↥L.P) : ℝ) *
          IM'.xi (mP ((k : ↥d.G) * g)) ∂Measure.haar) := by
  have : SecondCountableTopology ↥L.M := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨C, hC, hxi⟩ := IM.exists_xi_le_mul_xi IM' (hIMP.trans hIMP'.symm)
  refine ⟨C, hC, fun g => ?_⟩
  rw [L.xi_eq_integral_K hW0 hV0 hP0 I hIP IM hIMP hIMK mP hmP g]
  have hmP_k : Continuous (fun k : ↥I.K => mP ((k : ↥d.G) * g)) :=
    hmP_cont.comp (continuous_subtypeVal.mul continuous_const)
  have hmod_cont : Continuous (fun k : ↥I.K =>
      Real.sqrt (Measure.modularCharacter
        (⟨(mP ((k : ↥d.G) * g) : ↥d.G), L.isLevi.le (mP _).property⟩ : ↥L.P) : ℝ)) :=
    Real.continuous_sqrt.comp (NNReal.continuous_coe.comp
      (TauCeti.continuous_modularCharacter.comp
        ((continuous_subtypeVal.comp hmP_k).subtype_mk _)))
  have hint1 : Integrable (fun k : ↥I.K =>
      Real.sqrt (Measure.modularCharacter
        (⟨(mP ((k : ↥d.G) * g) : ↥d.G), L.isLevi.le (mP _).property⟩ : ↥L.P) : ℝ) *
        IM.xi (mP ((k : ↥d.G) * g))) Measure.haar :=
    (hmod_cont.mul (IM.continuous_xi.comp hmP_k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun k : ↥I.K =>
      Real.sqrt (Measure.modularCharacter
        (⟨(mP ((k : ↥d.G) * g) : ↥d.G), L.isLevi.le (mP _).property⟩ : ↥L.P) : ℝ) *
        IM'.xi (mP ((k : ↥d.G) * g))) Measure.haar :=
    (hmod_cont.mul (IM'.continuous_xi.comp hmP_k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : ∫ k : ↥I.K,
        Real.sqrt (Measure.modularCharacter
          (⟨(mP ((k : ↥d.G) * g) : ↥d.G), L.isLevi.le (mP _).property⟩ : ↥L.P) : ℝ) *
          IM.xi (mP ((k : ↥d.G) * g)) ∂Measure.haar ≤
      ∫ k : ↥I.K,
        C * (Real.sqrt (Measure.modularCharacter
          (⟨(mP ((k : ↥d.G) * g) : ↥d.G), L.isLevi.le (mP _).property⟩ : ↥L.P) : ℝ) *
          IM'.xi (mP ((k : ↥d.G) * g))) ∂Measure.haar := by
    refine integral_mono hint1 (hint2.const_mul C) fun k => ?_
    have h1 := mul_le_mul_of_nonneg_left (hxi (mP ((k : ↥d.G) * g)))
      (Real.sqrt_nonneg (Measure.modularCharacter
        (⟨(mP ((k : ↥d.G) * g) : ↥d.G), L.isLevi.le (mP _).property⟩ : ↥L.P) : ℝ))
    linarith
  rw [integral_const_mul] at hle
  have hμ : 0 ≤ ((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ :=
    inv_nonneg.2 ENNReal.toReal_nonneg
  calc ((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ *
          ∫ k : ↥I.K,
            Real.sqrt (Measure.modularCharacter
              (⟨(mP ((k : ↥d.G) * g) : ↥d.G), L.isLevi.le (mP _).property⟩ : ↥L.P) : ℝ) *
            IM.xi (mP ((k : ↥d.G) * g)) ∂Measure.haar
      ≤ ((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ *
          (C * ∫ k : ↥I.K,
            Real.sqrt (Measure.modularCharacter
              (⟨(mP ((k : ↥d.G) * g) : ↥d.G), L.isLevi.le (mP _).property⟩ : ↥L.P) : ℝ) *
            IM'.xi (mP ((k : ↥d.G) * g)) ∂Measure.haar) := mul_le_mul_of_nonneg_left hle hμ
    _ = _ := by ring

/-- Given a `ℤ`-graded internal direct sum decomposition `C : ℤ → Submodule F M` of a
finite-dimensional vector space `M`, extracts a finite basis `bC` adapted to the grading `deg`,
so that elements of `C k` have zero coordinates outside degree `k`, and elements of
`⨆ k > j₀, C k` have zero coordinates in degrees `≤ j₀`. -/
private theorem exists_basis_of_isInternal_int {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] (C : ℤ → Submodule F M) (hindep : iSupIndep C)
    (htop : ⨆ k : ℤ, C k = ⊤) :
    ∃ (n : ℕ) (bC : Basis (Fin n) F M) (deg : Fin n → ℤ),
      (∀ p : Fin n, bC p ∈ C (deg p)) ∧
      (∀ {k : ℤ} {z : M}, z ∈ C k → ∀ q : Fin n, deg q ≠ k → bC.repr z q = 0) ∧
      (∀ {j₀ : ℤ} {z : M}, z ∈ ⨆ (k : ℤ) (_ : j₀ < k), C k →
        ∀ q : Fin n, deg q ≤ j₀ → bC.repr z q = 0) := by
  classical
  have hInt : DirectSum.IsInternal C :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top C).2 ⟨hindep, htop⟩
  let eqDS : (⨁ k : ℤ, C k) ≃ₗ[F] M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap C) hInt
  let e₀ := Module.Free.chooseBasis F M
  let Kfin : Finset ℤ := Finset.univ.biUnion fun r => (eqDS.symm (e₀ r)).support
  have htop_fin : ⨆ k : ↥Kfin, C k.val = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← e₀.sum_repr x]
    refine sum_mem fun r _ => Submodule.smul_mem _ _ ?_
    have hxr : e₀ r = ∑ k ∈ (eqDS.symm (e₀ r)).support, ((eqDS.symm (e₀ r) k) : M) := by
      have h1 := congrArg (DirectSum.coeLinearMap C)
        (DirectSum.sum_support_of (eqDS.symm (e₀ r))).symm
      have h2 : DirectSum.coeLinearMap C (eqDS.symm (e₀ r)) = e₀ r := eqDS.apply_symm_apply (e₀ r)
      rw [h2, map_sum] at h1
      simpa [DirectSum.coeLinearMap_of] using h1
    rw [hxr]
    refine sum_mem fun k hk => ?_
    have hkK : k ∈ Kfin := Finset.mem_biUnion.2 ⟨r, Finset.mem_univ r, hk⟩
    exact le_iSup (fun k : ↥Kfin => C k.val) ⟨k, hkK⟩ (eqDS.symm (e₀ r) k).property
  have hbot_of_notMem : ∀ k : ℤ, k ∉ Kfin → C k = ⊥ := by
    intro k hk
    rw [eq_bot_iff]
    intro z hz
    have hdisj : Disjoint (C k) (⨆ j : ↥Kfin, C j.val) :=
      (hindep k).mono_right (iSup_le fun j =>
        le_iSup₂_of_le j.val (fun (h : j.val = k) => hk (h ▸ j.property)) le_rfl)
    have hmem2 : z ∈ ⨆ j : ↥Kfin, C j.val := by rw [htop_fin]; trivial
    exact (Submodule.disjoint_def.1 hdisj z hz hmem2) ▸ Submodule.zero_mem ⊥
  have hIntFin : DirectSum.IsInternal (fun k : ↥Kfin => C k.val) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨hindep.comp Subtype.val_injective, htop_fin⟩
  let b_sub : ∀ k : ↥Kfin, Basis (Fin (finrank F (C k.val))) F (C k.val) :=
    fun k => Module.finBasis F (C k.val)
  let bRaw := hIntFin.collectedBasis b_sub
  let n : ℕ := Fintype.card (Σ k : ↥Kfin, Fin (finrank F (C k.val)))
  let eIdx : (Σ k : ↥Kfin, Fin (finrank F (C k.val))) ≃ Fin n := Fintype.equivFin _
  let bC : Basis (Fin n) F M := bRaw.reindex eIdx
  let deg (p : Fin n) : ℤ := (eIdx.symm p).1.val
  have hbC_mem : ∀ p : Fin n, bC p ∈ C (deg p) := fun p => by
    simp only [bC, Basis.reindex_apply, bRaw, DirectSum.IsInternal.collectedBasis_coe, deg]
    exact (b_sub (eIdx.symm p).1 (eIdx.symm p).2).property
  have hrepr_zero_of_ne : ∀ {k : ℤ} {z : M}, z ∈ C k →
      ∀ q : Fin n, deg q ≠ k → bC.repr z q = 0 := by
    intro k z hz q hqk
    by_cases hk : k ∈ Kfin
    · let k' : ↥Kfin := ⟨k, hk⟩
      have hsum : z = ∑ j : Fin (finrank F (C k)),
          (b_sub k').repr ⟨z, hz⟩ j • bC (eIdx ⟨k', j⟩) := by
        have h1 := (b_sub k').sum_repr ⟨z, hz⟩
        have h2 := congrArg Subtype.val h1
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
        conv_lhs => rw [← h2]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Basis.reindex_apply, eIdx.symm_apply_apply]
        simp [bRaw, DirectSum.IsInternal.collectedBasis_coe]
      rw [hsum, map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, smul_apply, bC.repr_self, Finsupp.single_apply, ite_eq_right, smul_zero]
      intro hEq
      apply hqk
      have := congrArg (fun p : Fin n => (eIdx.symm p).1.val) hEq.symm
      simpa [deg, k'] using this.symm
    · have hz0 : z = 0 := (Submodule.mem_bot F).1 (hbot_of_notMem k hk ▸ hz)
      rw [hz0, map_zero, zero_apply]
  have hrepr_zero_of_gt : ∀ {j₀ : ℤ} {z : M},
      z ∈ ⨆ (k : ℤ) (_ : j₀ < k), C k → ∀ q : Fin n, deg q ≤ j₀ → bC.repr z q = 0 := by
    intro j₀ z hz q hq
    induction hz using Submodule.iSup_induction' with
    | mem k x hx =>
      induction hx using Submodule.iSup_induction' with
      | mem hk x hx => exact hrepr_zero_of_ne hx q (by omega)
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
  exact ⟨n, bC, deg, hbC_mem, hrepr_zero_of_ne, hrepr_zero_of_gt⟩

/-- **Graded Clifford basis for a flag splitting**: constructs a basis `bC` of `CliffordAlgebra Q`
adapted to the weight eigenspaces of a cocharacter lift `S = T^{dim C(V)}`, so that every
`m ∈ flagLevi b wt` preserves each eigenspace and every `u ∈ flagUnip Fl` has `u - 1` strictly
raising eigenspace degree. Consequently `‖L_m‖_{bC} ≤ ‖L_{m u}‖_{bC}` and
`‖L_{m⁻¹}‖_{bC} ≤ ‖L_{(m u)⁻¹}‖_{bC}`. -/
private theorem exists_graded_basis_clifford {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} (hQ : IsNondeg Q) {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt) :
    ∃ (n : ℕ) (bC : Basis (Fin n) F (CliffordAlgebra Q)),
      ∀ m ∈ flagLevi (Q := Q) b wt, ∀ u ∈ flagUnip Fl,
        basisOpNorm bC (LinearMap.mulLeft F ((m : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ≤
          basisOpNorm bC
            (LinearMap.mulLeft F (((m * u : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ∧
        basisOpNorm bC
            (LinearMap.mulLeft F (((m⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ≤
          basisOpNorm bC
            (LinearMap.mulLeft F
              ((((m * u)⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
  classical
  obtain ⟨τ, hτ1⟩ := NormedField.exists_one_lt_norm F
  have hτ0 : τ ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hτ1)
  obtain ⟨T, hT⟩ := hs.exists_cochar_lift hQ hτ0
  set dC : ℕ := finrank F (CliffordAlgebra Q)
  have hdC_pos : 0 < dC := Nat.pos_of_ne_zero fun h => by
    have := cast_finrank_cliffordAlgebra_ne_zero (K := F) Q
    simp [dC, h] at this
  set S : GSpin Q := T ^ dC
  set σ : F := τ ^ dC
  have hσ1 : 1 < ‖σ‖ := by
    rw [norm_pow]; exact one_lt_pow₀ hτ1 hdC_pos.ne'
  have hσ0 : σ ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hσ1)
  have hσ_inj : Function.Injective (fun k : ℤ => σ ^ k) := by
    intro a b hab
    dsimp only at hab
    have hnorm : ‖σ‖ ^ a = ‖σ‖ ^ b := by rw [← norm_zpow, ← norm_zpow, hab]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (zpow_lt_zpow_right₀ hσ1 hlt).ne hnorm
    · exact (zpow_lt_zpow_right₀ hσ1 hgt).ne' hnorm
  have hS : ∀ i, specP Q S (b i) = σ ^ wt i • b i := fun i => by
    have h1 := specP_pow_basis b hT dC i
    have hpow : (τ ^ wt i) ^ dC = σ ^ wt i := by
      dsimp only [σ]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    rw [hpow] at h1
    exact h1
  let φ : Module.End F (CliffordAlgebra Q) :=
    { toFun := gConj S
      map_add' := gConj_add S
      map_smul' := gConj_smul S }
  let C (k : ℤ) : Submodule F (CliffordAlgebra Q) := φ.eigenspace (σ ^ k)
  have hmemC : ∀ (k : ℤ) (x : CliffordAlgebra Q), x ∈ C k ↔ gConj S x = σ ^ k • x := fun k x =>
    Module.End.mem_eigenspace_iff
  have hmulC : ∀ {j k : ℤ} {x y : CliffordAlgebra Q},
      x ∈ C j → y ∈ C k → x * y ∈ C (j + k) := by
    intro j k x y hx hy
    rw [hmemC] at hx hy ⊢
    rw [gConj_mul, hx, hy, smul_mul_smul_comm, zpow_add₀ hσ0]
  have hmon : ∀ l : List ι, bMon (Q := Q) b l ∈ C ((l.map wt).sum) := fun l => by
    rw [hmemC, gConj_bMon b hS, list_prod_zpow hσ0 wt l]
  have htop : ⨆ k : ℤ, C k = ⊤ := by
    have hmul_sup : ∀ {x y : CliffordAlgebra Q},
        x ∈ ⨆ k : ℤ, C k → y ∈ ⨆ k : ℤ, C k → x * y ∈ ⨆ k : ℤ, C k := by
      intro x y hx hy
      induction hx using Submodule.iSup_induction' with
      | mem j x hx =>
        induction hy using Submodule.iSup_induction' with
        | mem k y hy => exact le_iSup C (j + k) (hmulC hx hy)
        | zero => simp
        | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | zero => simp
      | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    rw [eq_top_iff]
    intro x _
    clear ‹x ∈ ⊤›
    induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (le_iSup C 0 (by simpa [bMon] using hmon []))
    | ι v =>
      rw [← b.sum_repr v, map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (le_iSup C (wt i) (by simpa [bMon] using hmon [i]))
    | mul x y hx hy => exact hmul_sup hx hy
    | add x y hx hy => exact add_mem hx hy
  have hindep : iSupIndep C := φ.eigenspaces_iSupIndep.comp hσ_inj
  obtain ⟨n, bC, deg, hbC_mem, hrepr_zero_of_ne, hrepr_zero_of_gt⟩ :=
    exists_basis_of_isInternal_int C hindep htop
  have hm_mem : ∀ m ∈ flagLevi (Q := Q) b wt,
      ((m : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ C 0 := by
    intro m hm
    rw [hmemC, zpow_zero, one_smul]
    have hcommP : (specP Q T : V →ₗ[F] V) ∘ₗ (specP Q m : V →ₗ[F] V) =
        (specP Q m : V →ₗ[F] V) ∘ₗ (specP Q T : V →ₗ[F] V) :=
      commute_of_mem_flagLevi hm (c := fun w => τ ^ w) hT
    have hker : T * m * (m * T)⁻¹ ∈ (specP Q).ker := by
      rw [MonoidHom.mem_ker]
      ext v
      have h1 := congrArg (fun f : V →ₗ[F] V => f (specP Q (m * T)⁻¹ v)) hcommP
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
      change specP Q (T * m * (m * T)⁻¹) v = v
      rw [specP_mul_apply, specP_mul_apply, h1, ← specP_mul_apply, ← specP_mul_apply,
        mul_inv_cancel, map_one]; rfl
    rw [ker_specP hQ] at hker
    obtain ⟨s, hs_eq⟩ := hker
    have hTm : T * m = scalarGSpin Q s * (m * T) := by
      rw [hs_eq]; group
    have hSm : S * m = m * S := pow_finrank_mul_eq_of_mul_eq_scalarGSpin_mul hTm
    have hSm' : (((S : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        ((m : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) =
        ((m : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        ((S : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) :=
      congrArg (fun g : GSpin Q => ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) hSm
    simp only [gConj, hSm', mul_assoc, Units.mul_inv, mul_one]
  have hu_mem : ∀ u ∈ flagUnip Fl,
      ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1 ∈ ⨆ (k : ℤ) (_ : 1 ≤ k), C k := by
    have hbMon_le : ∀ z ∈ bMonSpan b wt 1, z ∈ ⨆ (k : ℤ) (_ : 1 ≤ k), C k := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨l, hl, rfl⟩ := hy
        have hle : C (l.map wt).sum ≤ ⨆ (k : ℤ) (_ : 1 ≤ k), C k :=
          le_iSup_of_le (l.map wt).sum (le_iSup_of_le hl le_rfl)
        exact hle (hmon l)
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul r x _ hx => exact Submodule.smul_mem _ r hx
    intro u hu
    exact hbMon_le _ (wtFil_le_bMonSpan hs 1 (sub_one_mem_wtFil_of_mem_flagUnip hQ hu))
  have hmul_gt : ∀ {j₀ : ℤ} {a z : CliffordAlgebra Q},
      a ∈ ⨆ (k : ℤ) (_ : 1 ≤ k), C k → z ∈ C j₀ →
      a * z ∈ ⨆ (k : ℤ) (_ : j₀ < k), C k := by
    intro j₀ a z ha hz
    induction ha using Submodule.iSup_induction' with
    | mem k x hx =>
      induction hx using Submodule.iSup_induction' with
      | mem hk x hx =>
        have hle : C (k + j₀) ≤ ⨆ (k : ℤ) (_ : j₀ < k), C k :=
          le_iSup_of_le (k + j₀) (le_iSup_of_le (by omega) le_rfl)
        exact hle (hmulC hx hz)
      | zero => simp
      | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  have hmul_left_C0 : ∀ {j₀ : ℤ} {c z : CliffordAlgebra Q},
      c ∈ C 0 → z ∈ ⨆ (k : ℤ) (_ : j₀ < k), C k →
      c * z ∈ ⨆ (k : ℤ) (_ : j₀ < k), C k := by
    intro j₀ c z hc hz
    induction hz using Submodule.iSup_induction' with
    | mem k x hx =>
      induction hx using Submodule.iSup_induction' with
      | mem hk x hx =>
        have hle : C (0 + k) ≤ ⨆ (k : ℤ) (_ : j₀ < k), C k :=
          le_iSup_of_le (0 + k) (le_iSup_of_le (by omega) le_rfl)
        exact hle (hmulC hc hx)
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  have hstep : ∀ (a b' : CliffordAlgebra Q),
      (∀ p, a * bC p ∈ C (deg p)) →
      (∀ p, b' * bC p - a * bC p ∈ ⨆ (k : ℤ) (_ : deg p < k), C k) →
      basisOpNorm bC (LinearMap.mulLeft F a) ≤ basisOpNorm bC (LinearMap.mulLeft F b') := by
    intro a b' ha hdiff
    refine (basisOpNorm_le_iff (basisOpNorm_nonneg _)).2 fun p =>
      (basisNorm_le_iff (basisOpNorm_nonneg _)).2 fun q => ?_
    by_cases hq : deg q = deg p
    · have hrepr : bC.repr (b' * bC p) q = bC.repr (a * bC p) q := by
        have hsplit : b' * bC p = a * bC p + (b' * bC p - a * bC p) := by abel
        rw [hsplit, map_add, add_apply, hrepr_zero_of_gt (hdiff p) q (le_of_eq hq), add_zero]
      rw [LinearMap.mulLeft_apply, ← hrepr]
      exact (norm_repr_le_basisNorm (b := bC) _ q).trans
        (basisNorm_apply_basis_le_basisOpNorm (b := bC) (LinearMap.mulLeft F b') p)
    · rw [LinearMap.mulLeft_apply, hrepr_zero_of_ne (ha p) q hq, norm_zero]
      exact basisOpNorm_nonneg _
  refine ⟨n, bC, fun m hm u hu => ⟨?_, ?_⟩⟩
  · refine hstep _ _ (fun p => by simpa using hmulC (hm_mem m hm) (hbC_mem p)) (fun p => ?_)
    have hdiff : ((m * u : GSpin Q) : (CliffordAlgebra Q)ˣ).val * bC p -
        ((m : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * bC p =
        ((m : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1) * bC p) := by
      change ((m : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * bC p - _ = _
      noncomm_ring
    rw [hdiff]
    exact hmul_left_C0 (hm_mem m hm) (hmul_gt (hu_mem u hu) (hbC_mem p))
  · have hmi : m⁻¹ ∈ flagLevi (Q := Q) b wt := (flagLevi b wt).inv_mem hm
    have hui : u⁻¹ ∈ flagUnip Fl := (flagUnip Fl).inv_mem hu
    have hmp : ∀ p, (((m⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * bC p ∈
        C (deg p) := fun p => by
      have h := hmulC (hm_mem m⁻¹ hmi) (hbC_mem p); rwa [zero_add] at h
    refine hstep _ _ hmp fun p => ?_
    have hdiff : (((m * u)⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ).val * bC p -
        (((m⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * bC p =
        ((((u⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1) *
          ((((m⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * bC p) := by
      rw [mul_inv_rev m u]
      change (((u⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        (((m⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * bC p - _ = _
      noncomm_ring
    rw [hdiff]
    exact hmul_gt (hu_mem u⁻¹ hui) (hmp p)

private theorem basisOpNorm_mulLeft_prod_le {A₁ A₂ : Type*} [Ring A₁] [Algebra F A₁]
    [Ring A₂] [Algebra F A₂] {n₁ n₂ n : ℕ}
    (b₁ : Basis (Fin n₁) F A₁) (b₂ : Basis (Fin n₂) F A₂) (e : (Fin n₁ ⊕ Fin n₂) ≃ Fin n)
    (x y : A₁ × A₂)
    (h1 : basisOpNorm b₁ (LinearMap.mulLeft F x.1) ≤ basisOpNorm b₁ (LinearMap.mulLeft F y.1))
    (h2 : basisOpNorm b₂ (LinearMap.mulLeft F x.2) ≤ basisOpNorm b₂ (LinearMap.mulLeft F y.2)) :
    basisOpNorm ((b₁.prod b₂).reindex e) (LinearMap.mulLeft F x) ≤
      basisOpNorm ((b₁.prod b₂).reindex e) (LinearMap.mulLeft F y) := by
  let bA := (b₁.prod b₂).reindex e
  have hle1 : basisOpNorm b₁ (LinearMap.mulLeft F y.1) ≤
      basisOpNorm bA (LinearMap.mulLeft F y) := by
    refine (basisOpNorm_le_iff (basisOpNorm_nonneg _)).2 fun i =>
      (basisNorm_le_iff (basisOpNorm_nonneg _)).2 fun j => ?_
    have heq : b₁.repr (y.1 * b₁ i) j = bA.repr (y * bA (e (Sum.inl i))) (e (Sum.inl j)) := by
      simp [bA, Basis.reindex_apply]
    rw [LinearMap.mulLeft_apply, heq]
    exact (norm_repr_le_basisNorm (b := bA) (LinearMap.mulLeft F y (bA (e (Sum.inl i))))
      (e (Sum.inl j))).trans
      (basisNorm_apply_basis_le_basisOpNorm (b := bA) (LinearMap.mulLeft F y) (e (Sum.inl i)))
  have hle2 : basisOpNorm b₂ (LinearMap.mulLeft F y.2) ≤
      basisOpNorm bA (LinearMap.mulLeft F y) := by
    refine (basisOpNorm_le_iff (basisOpNorm_nonneg _)).2 fun i =>
      (basisNorm_le_iff (basisOpNorm_nonneg _)).2 fun j => ?_
    have heq : b₂.repr (y.2 * b₂ i) j = bA.repr (y * bA (e (Sum.inr i))) (e (Sum.inr j)) := by
      simp [bA, Basis.reindex_apply]
    rw [LinearMap.mulLeft_apply, heq]
    exact (norm_repr_le_basisNorm (b := bA) (LinearMap.mulLeft F y (bA (e (Sum.inr i))))
      (e (Sum.inr j))).trans
      (basisNorm_apply_basis_le_basisOpNorm (b := bA) (LinearMap.mulLeft F y) (e (Sum.inr i)))
  refine (basisOpNorm_le_iff (basisOpNorm_nonneg _)).2 fun p =>
    (basisNorm_le_iff (basisOpNorm_nonneg _)).2 fun q => ?_
  cases hp : e.symm p with
  | inl i =>
    cases hq : e.symm q with
    | inl j =>
      have heq : bA.repr (x * bA p) q = b₁.repr (x.1 * b₁ i) j := by
        simp [bA, Basis.reindex_apply, hp, hq]
      rw [LinearMap.mulLeft_apply, heq]
      exact ((norm_repr_le_basisNorm (b := b₁) (LinearMap.mulLeft F x.1 (b₁ i)) j).trans
        (basisNorm_apply_basis_le_basisOpNorm (b := b₁) (LinearMap.mulLeft F x.1) i)).trans
        (h1.trans hle1)
    | inr j =>
      have heq : bA.repr (x * bA p) q = 0 := by
        simp [bA, Basis.reindex_apply, hp, hq]
      rw [LinearMap.mulLeft_apply, heq, norm_zero]
      exact basisOpNorm_nonneg _
  | inr i =>
    cases hq : e.symm q with
    | inl j =>
      have heq : bA.repr (x * bA p) q = 0 := by
        simp [bA, Basis.reindex_apply, hp, hq]
      rw [LinearMap.mulLeft_apply, heq, norm_zero]
      exact basisOpNorm_nonneg _
    | inr j =>
      have heq : bA.repr (x * bA p) q = b₂.repr (x.2 * b₂ i) j := by
        simp [bA, Basis.reindex_apply, hp, hq]
      rw [LinearMap.mulLeft_apply, heq]
      exact ((norm_repr_le_basisNorm (b := b₂) (LinearMap.mulLeft F x.2 (b₂ i)) j).trans
        (basisNorm_apply_basis_le_basisOpNorm (b := b₂) (LinearMap.mulLeft F x.2) i)).trans
        (h2.trans hle2)

/-- **Log-norm equivalence on `M · U`** (Waldspurger 2003, Lemme II.3.1, pp. 254–255):
`σ_G(m u) ≍ max(σ_G(m), σ_G(u))` uniformly for `m ∈ L.M` and `u ∈ L.U`. -/
theorem logNorm_mul_equiv :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m ∈ L.M, ∀ u ∈ L.U,
      c * max (d.logNormG m) (d.logNormG u) ≤ d.logNormG (m * u) ∧
        d.logNormG (m * u) ≤ C * max (d.logNormG m) (d.logNormG u) := by
  obtain ⟨nW, bCW, hW⟩ := exists_graded_basis_clifford d.nondeg L.hsW
  obtain ⟨nV, bCV, hV⟩ := exists_graded_basis_clifford d.nondeg_QV L.hsV
  have hcard : Fintype.card (Fin nW ⊕ Fin nV) = finrank F d.ambient := by
    have h1 := Module.finrank_eq_card_basis (bCW.prod bCV)
    exact h1.symm
  let e : (Fin nW ⊕ Fin nV) ≃ Fin (finrank F d.ambient) := Fintype.equivFinOfCardEq hcard
  let bA : Basis (Fin (finrank F d.ambient)) F d.ambient := (bCW.prod bCV).reindex e
  obtain ⟨K, hK, hσ⟩ := logNorm_equiv_entryMaxNorm bA d.G
  refine ⟨(K * K + 1)⁻¹, 2, by positivity, by positivity, fun m hm u hu => ⟨?_, ?_⟩⟩
  · have hentry : entryMaxNorm bA d.G m ≤ entryMaxNorm bA d.G (m * u) := by
      have hW' := hW (d.fst m) hm.1 (d.fst u) hu.1
      have hV' := hV (d.snd m) hm.2 (d.snd u) hu.2
      have h1 : basisOpNorm bA (LinearMap.mulLeft F ((m : d.ambientˣ) : d.ambient)) ≤
          basisOpNorm bA (LinearMap.mulLeft F (((m * u : ↥d.G) : d.ambientˣ) : d.ambient)) :=
        basisOpNorm_mulLeft_prod_le bCW bCV e _ _ hW'.1 hV'.1
      have h2 : basisOpNorm bA (LinearMap.mulLeft F (((m⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient)) ≤
          basisOpNorm bA (LinearMap.mulLeft F ((((m * u)⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient)) :=
        basisOpNorm_mulLeft_prod_le bCW bCV e _ _ hW'.2 hV'.2
      unfold entryMaxNorm
      exact max_le_max le_rfl (max_le_max h1 h2)
    have hm_le : d.logNormG m ≤ (K * K) * d.logNormG (m * u) := by
      have hlog : Real.log (entryMaxNorm bA d.G m) ≤ Real.log (entryMaxNorm bA d.G (m * u)) :=
        Real.log_le_log (zero_lt_one.trans_le (one_le_entryMaxNorm bA d.G m)) hentry
      calc d.logNormG m ≤ K * (1 + Real.log (entryMaxNorm bA d.G m)) := (hσ m).1
        _ ≤ K * (1 + Real.log (entryMaxNorm bA d.G (m * u))) := by gcongr
        _ ≤ K * (K * d.logNormG (m * u)) := mul_le_mul_of_nonneg_left (hσ (m * u)).2 hK.le
        _ = (K * K) * d.logNormG (m * u) := by ring
    have hu_le : d.logNormG u ≤ (K * K + 1) * d.logNormG (m * u) := by
      have heq : u = m⁻¹ * (m * u) := by group
      calc d.logNormG u = d.logNormG (m⁻¹ * (m * u)) := congrArg d.logNormG heq
        _ ≤ d.logNormG m⁻¹ + d.logNormG (m * u) := d.logNormG_mul_le m⁻¹ (m * u)
        _ = d.logNormG m + d.logNormG (m * u) := by rw [d.logNormG_inv]
        _ ≤ (K * K) * d.logNormG (m * u) + d.logNormG (m * u) := by linarith
        _ = (K * K + 1) * d.logNormG (m * u) := by ring
    rw [inv_mul_le_iff₀ (by positivity)]
    have hm_le' : d.logNormG m ≤ (K * K + 1) * d.logNormG (m * u) := by
      have hpos := zero_le_one.trans (d.one_le_logNormG (m * u))
      nlinarith
    exact max_le hm_le' hu_le
  · calc d.logNormG (m * u) ≤ d.logNormG m + d.logNormG u := d.logNormG_mul_le m u
      _ ≤ max (d.logNormG m) (d.logNormG u) + max (d.logNormG m) (d.logNormG u) :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max (d.logNormG m) (d.logNormG u) := by ring

/-- **Log-norm equivalence on `U · M`** (inversion of `logNorm_mul_equiv`):
`σ_G(u m) ≍ max(σ_G(m), σ_G(u))` uniformly for `m ∈ L.M` and `u ∈ L.U`. -/
theorem logNorm_unip_mul_equiv :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m ∈ L.M, ∀ u ∈ L.U,
      c * max (d.logNormG m) (d.logNormG u) ≤ d.logNormG (u * m) ∧
        d.logNormG (u * m) ≤ C * max (d.logNormG m) (d.logNormG u) := by
  obtain ⟨c, C, hc, hC, h⟩ := L.logNorm_mul_equiv
  refine ⟨c, C, hc, hC, fun m hm u hu => ?_⟩
  have h' := h m⁻¹ (L.M.inv_mem hm) u⁻¹ (L.U.inv_mem hu)
  rw [d.logNormG_inv, d.logNormG_inv, ← mul_inv_rev, d.logNormG_inv] at h'
  exact h'

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Skew-symmetric `ι × ι` matrices supported on pairs `(i, j)` with `wt i + wt j > 0`. -/
private def posWtSkewMat {ι : Type*} (wt : ι → ℤ) : Submodule F (Matrix ι ι F) where
  carrier := {M | Mᵀ = -M ∧ ∀ i j, wt i + wt j ≤ 0 → M i j = 0}
  add_mem' {M N} hM hN :=
    ⟨by rw [Matrix.transpose_add, hM.1, hN.1, neg_add],
     fun i j hij => by rw [Matrix.add_apply, hM.2 i j hij, hN.2 i j hij, add_zero]⟩
  zero_mem' := ⟨by simp, fun _ _ _ => rfl⟩
  smul_mem' c {M} hM :=
    ⟨by rw [Matrix.transpose_smul, hM.1, smul_neg],
     fun i j hij => by rw [Matrix.smul_apply, hM.2 i j hij, smul_zero]⟩

/-- Linear isomorphism `flagUnipLie Q (hs.oppFlag hQ) ≃ₗ[F] posWtSkewMat wt`,
`X ↦ (bform Q (b i) (adV Q X (b j)))_{i,j}`. -/
private def oppUnipLieEquivPosWtSkewMat {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι F V} {wt : ι → ℤ}
    (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt) :
    ↥(flagUnipLie Q (hs.oppFlag hQ)) ≃ₗ[F] ↥(posWtSkewMat (F := F) wt) := by
  have hs_opp := hs.isFlagSplitting_oppFlag hQ
  let φ : ↥(flagUnipLie Q (hs.oppFlag hQ)) →ₗ[F] ↥(posWtSkewMat (F := F) wt) :=
    { toFun := fun X => ⟨Matrix.of fun i j => bform Q (b i) (adV Q X.val (b j)), by
        refine ⟨?_, ?_⟩
        · ext i j
          simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
          rw [bform_comm, bform_adV X.property.1.1, bform_comm]
        · intro i j hij
          simp only [Matrix.of_apply]
          have hbj : b j ∈ flagWt (hs.oppFlag hQ) (-wt j) := by
            rw [hs_opp.mem_flagWt_iff]
            intro r hr
            have hrj : r ≠ j := fun h => by subst h; simp at hr
            rw [b.repr_self, Finsupp.single_apply, ite_eq_right hrj]
          have had : adV Q X.val (b j) ∈ flagWt (hs.oppFlag hQ) (-wt j + 1) :=
            X.property.2 (-wt j) (b j) hbj
          rw [← b.sum_repr (adV Q X.val (b j)), map_sum]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [map_smul, smul_eq_mul]
          by_cases hr : (-wt) r < -wt j + 1
          · rw [hs_opp.repr_eq_zero (-wt j + 1) _ had r hr, zero_mul]
          · have horth : wt i + wt r ≠ 0 := by simp at hr; omega
            rw [hs.orth i r horth, mul_zero]⟩
      map_add' := fun X Y => Subtype.ext (Matrix.ext fun i j => by
        change bform Q (b i) (adV Q (X.val + Y.val) (b j)) =
          bform Q (b i) (adV Q X.val (b j)) + bform Q (b i) (adV Q Y.val (b j))
        rw [map_add, LinearMap.add_apply, map_add])
      map_smul' := fun c X => Subtype.ext (Matrix.ext fun i j => by
        change bform Q (b i) (adV Q (c • X.val) (b j)) =
          c * bform Q (b i) (adV Q X.val (b j))
        rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]) }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    apply Subtype.ext
    refine eq_zero_of_adV_eq_zero_of_cliffTrace hQ X.property.1.1 ?_ X.property.1.2
    refine b.ext fun j => hQ.1 (adV Q X.val (b j)) fun w => ?_
    rw [bform_comm, ← b.sum_repr w, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hij := congrFun (congrFun (congrArg Subtype.val hX) i) j
    change bform Q (b i) (adV Q X.val (b j)) = 0 at hij
    rw [hij, mul_zero]
  have hsurj : Function.Surjective φ := by
    intro M
    let G : Matrix ι ι F := Matrix.of fun i j => bform Q (b i) (b j)
    have hGdet : G.det ≠ 0 := by
      intro hdet
      obtain ⟨v, hv0, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
      apply hv0
      funext j
      have hvec : ∑ r, v r • b r = 0 := by
        refine hQ.1 _ fun w => ?_
        rw [← b.sum_repr w, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, smul_eq_mul, bform_comm, map_sum]
        have hi := congrFun hGv i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, G, Matrix.of_apply] at hi
        have hsum : ∑ r, bform Q (b i) (v r • b r) = 0 := by
          simpa [map_smul, smul_eq_mul, mul_comm] using hi
        rw [hsum, mul_zero]
      have := congrArg (fun x => b.repr x j) hvec
      simpa [map_sum, map_smul, b.repr_self, Finsupp.single_apply] using this
    let A : Module.End F V := (LinearMap.toMatrix b b).symm (G⁻¹ * M.val)
    have hGA : ∀ i j, bform Q (b i) (A (b j)) = M.val i j := by
      intro i j
      have hprod : (G * (G⁻¹ * M.val)) i j = M.val i j := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.2 hGdet),
          Matrix.one_mul]
      rw [← hprod, Matrix.mul_apply, ← b.sum_repr (A (b j)), map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      congr 1
      have hmat : LinearMap.toMatrix b b A = G⁻¹ * M.val :=
        (LinearMap.toMatrix b b).apply_symm_apply _
      rw [← hmat, LinearMap.toMatrix_apply]
    have hAskew : ∀ u w, bform Q (A u) w = -bform Q u (A w) := by
      intro u w
      rw [← b.sum_repr u, ← b.sum_repr w]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [bform_comm, hGA i j, hGA j i]
      have hskew := congrFun (congrFun M.property.1 j) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hskew
      rw [hskew]; ring
    have hAraise : RaisesFil (flagWt (hs.oppFlag hQ)) A := by
      intro w v hv
      rw [hs_opp.mem_flagWt_iff] at hv ⊢
      intro r hr
      refine hs_opp.repr_eq_zero_of_bform hQ (fun i hi => ?_) rfl
      rw [← b.sum_repr v, map_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
      by_cases hj : (-wt) j < w
      · rw [hv j hj, zero_mul]
      · simp only [Pi.neg_apply] at hi hj hr
        rw [hGA i j, M.property.2 i j (by omega), mul_zero]
    obtain ⟨X, hXg, hXA⟩ := exists_mem_gspin_adV_eq hQ A hAskew
    let c : F := cliffTrace Q X / (finrank F (CliffordAlgebra Q) : F)
    let Y : CliffordAlgebra Q := X - algebraMap F _ c
    have hcmem : algebraMap F (CliffordAlgebra Q) c ∈ gspin Q := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (gspin Q).smul_mem c (one_mem_gspin Q)
    have hYg : Y ∈ gspin Q := (gspin Q).sub_mem hXg hcmem
    have hYA : adV Q Y = A := by rw [map_sub, hXA, adV_algebraMap, sub_zero]
    have hYtr : cliffTrace Q Y = 0 := by
      dsimp only [Y]
      rw [sub_eq_add_neg, cliffTrace_add, ← neg_one_smul F (algebraMap F _ c), cliffTrace_smul,
        cliffTrace_algebraMap]
      have hne : (finrank F (CliffordAlgebra Q) : F) ≠ 0 := cast_finrank_cliffordAlgebra_ne_zero Q
      simp [c, div_mul_cancel₀ _ hne]
    refine ⟨⟨Y, ⟨hYg, hYtr⟩, hYA ▸ hAraise⟩, Subtype.ext (Matrix.ext fun i j => ?_)⟩
    change bform Q (b i) (adV Q Y (b j)) = M.val i j
    rw [hYA, hGA i j]
  exact LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

private theorem oppUnipLieEquivPosWtSkewMat_apply {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι F V} {wt : ι → ℤ}
    (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt)
    (X : ↥(flagUnipLie Q (hs.oppFlag hQ))) (i j : ι) :
    (oppUnipLieEquivPosWtSkewMat hQ hs X).val i j = bform Q (b i) (adV Q X.val (b j)) := rfl

/-- Direct-sum decomposition `gspin(V) = 𝔭_F ⊕ 𝔲_{F^opp}` on one factor. -/
private theorem isCompl_flagStabLie_oppUnipLie {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ}
    (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt) :
    (∀ X ∈ gspin Q, ∃ Z ∈ flagStabLie Q Fl, ∃ Y ∈ flagUnipLie Q (hs.oppFlag hQ), X = Z + Y) ∧
    (∀ X, X ∈ flagStabLie Q Fl → X ∈ flagUnipLie Q (hs.oppFlag hQ) → X = 0) := by
  classical
  have hs_opp := hs.isFlagSplitting_oppFlag hQ
  have hstab_zero : ∀ {X : CliffordAlgebra Q}, X ∈ flagStabLie Q Fl →
      ∀ i j : ι, 0 < wt i + wt j → bform Q (b i) (adV Q X (b j)) = 0 := by
    intro X hX i j hij
    have hbj : b j ∈ flagWt Fl (wt j) := by
      rw [hs.mem_flagWt_iff]
      intro r hr
      have hrj : r ≠ j := fun h => by subst h; omega
      rw [b.repr_self, Finsupp.single_apply, ite_eq_right hrj]
    have had : adV Q X (b j) ∈ flagWt Fl (wt j) := hX.2 (wt j) (b j) hbj
    rw [← b.sum_repr (adV Q X (b j)), map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [map_smul, smul_eq_mul]
    by_cases hr : wt r < wt j
    · rw [hs.repr_eq_zero (wt j) _ had r hr, zero_mul]
    · rw [hs.orth i r (by omega), mul_zero]
  constructor
  · intro X hX
    let M : ↥(posWtSkewMat (F := F) wt) :=
      ⟨Matrix.of fun i j => if 0 < wt i + wt j then bform Q (b i) (adV Q X (b j)) else 0, by
        refine ⟨?_, ?_⟩
        · ext i j
          simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
          by_cases hij : 0 < wt i + wt j
          · have hij' : 0 < wt j + wt i := by omega
            rw [ite_eq_left hij', ite_eq_left hij, bform_comm, bform_adV hX, bform_comm]
          · rw [ite_eq_right (by omega), ite_eq_right hij, neg_zero]
        · intro i j hij
          simp only [Matrix.of_apply]
          rw [ite_eq_right (by omega)]⟩
    let Y := (oppUnipLieEquivPosWtSkewMat hQ hs).symm M
    have hYM : ∀ i j, bform Q (b i) (adV Q Y.val (b j)) = M.val i j := fun i j =>
      congrFun (congrFun (congrArg Subtype.val
        ((oppUnipLieEquivPosWtSkewMat hQ hs).apply_symm_apply M)) i) j
    let Z : CliffordAlgebra Q := X - Y.val
    have hZg : Z ∈ gspin Q := (gspin Q).sub_mem hX Y.property.1.1
    have hZpres : PresFil (flagWt Fl) (adV Q Z) := by
      intro w v hv
      rw [hs.mem_flagWt_iff] at hv ⊢
      intro r hr
      refine hs.repr_eq_zero_of_bform hQ (fun i hi => ?_) rfl
      rw [← b.sum_repr v, map_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
      by_cases hj : wt j < w
      · rw [hv j hj, zero_mul]
      · have hij : 0 < wt i + wt j := by omega
        have hsub : bform Q (b i) (adV Q Z (b j)) = 0 := by
          change bform Q (b i) (adV Q (X - Y.val) (b j)) = 0
          rw [map_sub, LinearMap.sub_apply, map_sub, hYM i j]
          simp [M, hij]
        rw [hsub, mul_zero]
    exact ⟨Z, ⟨hZg, hZpres⟩, Y.val, Y.property, by simp [Z]⟩
  · intro X hXs hXu
    refine eq_zero_of_adV_eq_zero_of_cliffTrace hQ hXu.1.1 ?_ hXu.1.2
    refine b.ext fun j => hQ.1 (adV Q X (b j)) fun w => ?_
    rw [bform_comm, ← b.sum_repr w, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hij : 0 < wt i + wt j
    · rw [hstab_zero hXs i j hij, mul_zero]
    · have h0 := (oppUnipLieEquivPosWtSkewMat hQ hs ⟨X, hXu⟩).property.2 i j (by omega)
      rw [oppUnipLieEquivPosWtSkewMat_apply] at h0
      rw [h0, mul_zero]

/-- `d.lie = d.parabolicLie L.FW L.FV ⊕ d.unipLie L.opp.FW L.opp.FV` as complementary submodules
of `↥d.lie`. -/
private theorem isCompl_parabolicLie_oppUnipLie :
    IsCompl
      ((d.parabolicLie L.FW L.FV).toSubmodule.comap d.lie.toSubmodule.subtype)
      ((d.unipLie L.opp.FW L.opp.FV).toSubmodule.comap d.lie.toSubmodule.subtype) := by
  obtain ⟨hWsum, hWdisj⟩ := isCompl_flagStabLie_oppUnipLie d.nondeg L.hsW
  obtain ⟨hVsum, hVdisj⟩ := isCompl_flagStabLie_oppUnipLie d.nondeg_QV L.hsV
  rw [isCompl_iff]
  constructor
  · rw [Submodule.disjoint_def]
    intro X hP hU
    apply Subtype.ext
    exact Prod.ext (hWdisj X.val.1 hP.1 hU.1) (hVdisj X.val.2 hP.2 hU.2)
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    obtain ⟨ZW, hZW, YW, hYW, hX1⟩ := hWsum X.val.1 X.property.1
    obtain ⟨ZV, hZV, YV, hYV, hX2⟩ := hVsum X.val.2 X.property.2
    have hZ : (ZW, ZV) ∈ d.parabolicLie L.FW L.FV := ⟨hZW, hZV⟩
    have hY : (YW, YV) ∈ d.unipLie L.opp.FW L.opp.FV := ⟨hYW, hYV⟩
    have hZl : (ZW, ZV) ∈ d.lie := d.parabolicLie_le_lie hZ
    have hYl : (YW, YV) ∈ d.lie := d.parabolicLie_le_lie (d.unipLie_le_parabolicLie hY)
    have hEq : X = ⟨(ZW, ZV), hZl⟩ + ⟨(YW, YV), hYl⟩ := Subtype.ext (Prod.ext hX1 hX2)
    rw [hEq]
    exact Submodule.add_mem_sup hZ hY

/-- Near `0`, `expA` maps `flagStabLie Q Fl` into `flagStab Fl`. -/
private theorem eventually_expA_mem_flagStab {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (Q : QuadraticForm F V) (Fl : IsotropicFlag Q) :
    ∀ᶠ X in 𝓝 (0 : CliffordAlgebra Q), X ∈ flagStabLie Q Fl →
      ∀ g : GSpin Q, ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = expA F X →
        g ∈ flagStab Fl := by
  obtain ⟨U₁, hU₁, hconj⟩ := exists_nhds_expA_conj_mem (F := F) (A := CliffordAlgebra Q)
  obtain ⟨U₂, hU₂, hneg⟩ := expA_mul_expA_neg F (A := CliffordAlgebra Q)
  filter_upwards [hU₁, hU₂] with X hX1 hX2 hXl g hg
  have hginv : (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      expA F (-X) := Units.inv_eq_of_mul_eq_one_right (by rw [hg]; exact hneg X hX2)
  have hst := (mem_flagStabLie_iff_sub).1 hXl
  intro i
  refine Submodule.eq_of_le_of_finrank_eq ?_
    ((specP Q g).finrank_map_eq (Fl.sub i))
  rintro _ ⟨v, hv, rfl⟩
  let R : Submodule F (CliffordAlgebra Q) := (Fl.sub i).map (CliffordAlgebra.ι Q)
  have hR : ∀ r ∈ R, X * r - r * X ∈ R := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 : X * CliffordAlgebra.ι Q w - CliffordAlgebra.ι Q w * X =
        CliffordAlgebra.ι Q (adV Q X w) := by
      have := ι_adV hst.1 w
      simpa [Ring.lie_def] using this.symm
    rw [h1]
    exact ⟨adV Q X w, hst.2 i w hw, rfl⟩
  have hmem := hconj X hX1 R hR (CliffordAlgebra.ι Q v) ⟨v, hv, rfl⟩
  rw [← hg, ← hginv, ← ι_specP g v] at hmem
  obtain ⟨w, hw, hweq⟩ := hmem
  change specP Q g v ∈ Fl.sub i
  rwa [← CliffordAlgebra.ι_injective Q hweq]

/-- Near `0`, `expA` maps `d.parabolicLie FW FV` into `d.whittB FW FV`. -/
private theorem eventually_expA_mem_whittB (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    ∀ᶠ X in 𝓝 (0 : d.ambient), X ∈ d.parabolicLie FW FV →
      ∀ g : ↥d.G, ((g : d.ambientˣ) : d.ambient) = expA F X → g ∈ d.whittB FW FV := by
  have h₁ := (_root_.continuous_fst.tendsto (0 : d.ambient)).eventually
    (eventually_expA_mem_flagStab d.QW FW)
  have h₂ := (_root_.continuous_snd.tendsto (0 : d.ambient)).eventually
    (eventually_expA_mem_flagStab d.QV FV)
  filter_upwards [h₁, h₂, eventually_expA_ambient d] with X hX1 hX2 hXa hXp g hg
  refine ⟨hX1 hXp.1 (d.fst g) ?_, hX2 hXp.2 (d.snd g) ?_⟩
  · rw [← hXa.1, ← hg]; rfl
  · rw [← hXa.2, ← hg]; rfl

/-- Any neighbourhood `V₂` of `1 ∈ d.G` pulls back along `expA` to a neighbourhood of `0` in
`d.ambient`. -/
private theorem eventually_expA_mem_nhds_one {V₂ : Set ↥d.G} (hV₂ : V₂ ∈ 𝓝 (1 : ↥d.G)) :
    ∀ᶠ Y in 𝓝 (0 : d.ambient), ∀ p : ↥d.G,
      ((p : d.ambientˣ) : d.ambient) = expA F Y → p ∈ V₂ := by
  have hG_emb : Topology.IsInducing
      (Units.embedProduct d.ambient ∘ (Subtype.val : ↥d.G → d.ambientˣ)) :=
    Units.isInducing_embedProduct.comp Topology.IsInducing.subtypeVal
  rw [hG_emb.nhds_eq_comap] at hV₂
  obtain ⟨W, hW, hsub⟩ := Filter.mem_comap.1 hV₂
  have h1 : (Units.embedProduct d.ambient ∘ (Subtype.val : ↥d.G → d.ambientˣ)) (1 : ↥d.G) =
      (1, MulOpposite.op (1 : d.ambient)) := rfl
  rw [h1, nhds_prod_eq, Filter.mem_prod_iff] at hW
  obtain ⟨W₁, hW₁, W₂, hW₂, hWsub⟩ := hW
  obtain ⟨Uneg, hUneg, hneg⟩ := expA_mul_expA_neg F (A := d.ambient)
  have hexp_tend : Filter.Tendsto (expA F : d.ambient → d.ambient) (𝓝 0) (𝓝 1) := by
    have h := (continuousAt_expA_at_zero F (A := d.ambient)).tendsto
    rwa [expA_zero_eq_one] at h
  have hexp_W₁ : (expA F : d.ambient → d.ambient) ⁻¹' W₁ ∈ 𝓝 (0 : d.ambient) :=
    hexp_tend hW₁
  have hexp_W₂ :
      (fun Y : d.ambient => MulOpposite.op (expA F (-Y))) ⁻¹' W₂ ∈ 𝓝 (0 : d.ambient) :=
    ((MulOpposite.continuous_op.tendsto (1 : d.ambient)).comp
      (hexp_tend.comp ((continuous_neg (G := d.ambient)).tendsto' 0 0 neg_zero))) hW₂
  filter_upwards [hUneg, hexp_W₁, hexp_W₂] with Y hYn hY1 hY2 p hpEq
  have hpinv : ((p.val⁻¹ : d.ambientˣ) : d.ambient) = expA F (-Y) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hpEq]; exact hneg Y hYn)
  exact hsub (hWsub (Set.mk_mem_prod (hpEq.symm ▸ hY1) (hpinv.symm ▸ hY2)))

/-- Local factorization near `1 ∈ I.K`: every `k` in an open neighbourhood `W_K ⊆ I.K` of `1`
splits as `k = p · e Z` with `p ∈ L.P ∩ I.K` and `basisNorm bU Z ≤ r`. -/
private theorem exists_open_nhds_one_K_factor_oppU (I : IwasawaPair ↥d.G)
    {k : ℕ} (bU : Basis (Fin k) F ↥(d.lieUnip L.opp.FW L.opp.FV))
    (e : ↥(d.lieUnip L.opp.FW L.opp.FV) ≃ₜ ↥L.opp.U)
    (he : ∀ X : ↥(d.lieUnip L.opp.FW L.opp.FV),
      (((e X : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X : d.ambient))
    {r : ℝ} (hrpos : 0 < r) :
    ∃ W_K : Set ↥I.K, IsOpen W_K ∧ (1 : ↥I.K) ∈ W_K ∧ ∀ k ∈ W_K,
      ∃ p ∈ (L.P : Set ↥d.G) ∩ (I.K : Set ↥d.G), ∃ Z : ↥(d.lieUnip L.opp.FW L.opp.FV),
        basisNorm bU Z ≤ r ∧ (k : ↥d.G) = p * (e Z : ↥d.G) := by
  obtain ⟨_, _, _, _, _⟩ := submodule_topology (d.lieUnip L.opp.FW L.opp.FV)
  have : IsModuleTopology F ↥(d.lieUnip L.opp.FW L.opp.FV) := submodule_isModuleTopology _
  have : IsTopologicalRing d.ambient := isTopologicalRing_of_moduleTopology F d.ambient
  have : T2Space d.ambient := t2Space_of_moduleTopology F d.ambient
  have he0 : (e 0 : ↥d.G) = 1 := by
    apply Subtype.ext; apply Units.ext
    rw [he 0, ZeroMemClass.coe_zero, expA_zero_eq_one]; rfl
  let eNorm : ↥(d.lieUnip L.opp.FW L.opp.FV) ≃L[F] (Fin k → F) :=
    bU.equivFun.toContinuousLinearEquivOfIsModuleTopology
  have hU_nbhd : {Z : ↥(d.lieUnip L.opp.FW L.opp.FV) | basisNorm bU Z < r} ∈
      𝓝 (0 : ↥(d.lieUnip L.opp.FW L.opp.FV)) :=
    (isOpen_lt (continuous_norm.comp eNorm.continuous) continuous_const).mem_nhds
      (by simpa [basisNorm] using hrpos)
  have he_inv_nbhd : e.symm ⁻¹' {Z | basisNorm bU Z < r} ∈ 𝓝 (1 : ↥L.opp.U) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by
      have : e.symm 1 = 0 := e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext he0.symm)
      rwa [this])
  rw [nhds_subtype_eq_comap] at he_inv_nbhd
  obtain ⟨V₁, hV₁, hV₁sub⟩ := Filter.mem_comap.1 he_inv_nbhd
  have hmul_inv : Continuous (fun p : ↥d.G × ↥d.G => p.1⁻¹ * p.2) :=
    (continuous_inv.comp _root_.continuous_fst).mul _root_.continuous_snd
  have hpre : (fun p : ↥d.G × ↥d.G => p.1⁻¹ * p.2) ⁻¹' V₁ ∈ 𝓝 ((1 : ↥d.G), (1 : ↥d.G)) :=
    hmul_inv.continuousAt.preimage_mem_nhds (by simpa using hV₁)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨V₂a, hV₂a, V₂b, hV₂b, hV₂sub⟩ := hpre
  set V₂ : Set ↥d.G := V₂a ∩ V₂b ∩ (I.K : Set ↥d.G)
  have hV₂ : V₂ ∈ 𝓝 (1 : ↥d.G) :=
    Filter.inter_mem (Filter.inter_mem hV₂a hV₂b) (I.isOpen_K.mem_nhds I.K.one_mem)
  have hV₂_prod : ∀ x ∈ V₂, ∀ y ∈ V₂, x⁻¹ * y ∈ V₁ := fun x hx y hy =>
    hV₂sub (Set.mk_mem_prod hx.1.1 hy.1.2)
  have hexp_V₂ := eventually_expA_mem_nhds_one hV₂
  obtain ⟨U₀, hU₀, hU₀_spec⟩ :=
    ((eventually_expA_mem_G d).and ((eventually_expA_mem_whittB L.FW L.FV).and hexp_V₂)).exists_mem
  have hexpG : ∀ᶠ Y in 𝓝 (0 : d.ambient), Y ∈ d.lie → ∃ g ∈ d.G, (g : d.ambient) = expA F Y := by
    filter_upwards [eventually_expA_mem_G d] with Y hY hYl
    obtain ⟨g, hg⟩ := hY hYl
    exact ⟨g.val, g.property, hg⟩
  have hlogG : ∀ᶠ Y in 𝓝 (0 : d.ambient), ∀ g ∈ d.G, (g : d.ambient) = expA F Y → Y ∈ d.lie := by
    filter_upwards [eventually_mem_lie_of_expA_mem d] with Y hY g hg hEq
    exact hY ⟨g, hg⟩ hEq
  have hfact := eventually_eq_expA_mul_expA F hexpG hlogG L.isCompl_parabolicLie_oppUnipLie hU₀
  have hfact_K : ∀ᶠ (k : ↥I.K) in 𝓝 (1 : ↥I.K),
      ∃ p ∈ (L.P : Set ↥d.G) ∩ (I.K : Set ↥d.G), ∃ Z : ↥(d.lieUnip L.opp.FW L.opp.FV),
        basisNorm bU Z ≤ r ∧ (k : ↥d.G) = p * (e Z : ↥d.G) := by
    have hk_cont : Continuous (fun k : ↥I.K => (((k : ↥d.G) : d.ambientˣ) : d.ambient)) :=
      Units.continuous_val.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    have h1 := (hk_cont.tendsto' (1 : ↥I.K) 1 (by simp)).eventually hfact
    have h2 : ∀ᶠ (k : ↥I.K) in 𝓝 (1 : ↥I.K), (k : ↥d.G) ∈ V₂ :=
      (continuous_subtypeVal.tendsto' (1 : ↥I.K) 1 rfl).eventually hV₂
    filter_upwards [h1, h2] with k hk1 hkV₂
    obtain ⟨Y, hYC, hYU₀, W, hWK, hkEq⟩ := hk1 (k : ↥d.G) (k : ↥d.G).property rfl
    have hY_par : ((Y : ↥d.lie) : d.ambient) ∈ d.parabolicLie L.FW L.FV := hYC
    have hW_unip : ((W : ↥d.lie) : d.ambient) ∈ d.lieUnip L.opp.FW L.opp.FV := by
      rw [← d.unipLie_toSubmodule]; exact hWK
    obtain ⟨hG_Y, hB_Y, hV₂_Y⟩ := hU₀_spec _ hYU₀
    obtain ⟨p, hpEq⟩ := hG_Y Y.property
    have hpP : p ∈ L.P := hB_Y hY_par p hpEq
    have hpV₂ : p ∈ V₂ := hV₂_Y p hpEq
    let Z : ↥(d.lieUnip L.opp.FW L.opp.FV) := ⟨((W : ↥d.lie) : d.ambient), hW_unip⟩
    have hpk : (k : ↥d.G) = p * (e Z : ↥d.G) := by
      apply Subtype.ext; apply Units.ext
      change (((k : ↥d.G) : d.ambientˣ) : d.ambient) =
        ((p : d.ambientˣ) : d.ambient) * (((e Z : ↥d.G) : d.ambientˣ) : d.ambient)
      rw [hpEq, he Z, hkEq]
    have heZ_V₁ : (e Z : ↥d.G) ∈ V₁ := by
      have : (e Z : ↥d.G) = p⁻¹ * (k : ↥d.G) := by rw [hpk]; group
      rw [this]
      exact hV₂_prod p hpV₂ (k : ↥d.G) hkV₂
    have hZr : basisNorm bU Z ≤ r := by
      have hlt : basisNorm bU (e.symm (e Z)) < r := hV₁sub heZ_V₁
      rw [e.symm_apply_apply] at hlt
      exact hlt.le
    exact ⟨p, ⟨hpP, hpV₂.2⟩, Z, hZr, hpk⟩
  obtain ⟨W_K, hW_sub, hW_open, hW_one⟩ := mem_nhds_iff.1 hfact_K
  exact ⟨W_K, hW_open, hW_one, fun k hk => hW_sub hk⟩

/-- **Lower bound on `Ξ` where `Ad(m⁻¹)` is bounded on the opposite unipotent Lie algebra `𝔲̄`**:
for any `I : IwasawaPair ↥d.G` with `I.P = L.P`, any basis `bU` of `d.lieUnip L.opp.FW L.opp.FV`,
and any bound `B`, there exists `c > 0` such that every `m : ↥L.M` whose adjoint action
`Ad(m⁻¹)` on `𝔲̄` has operator norm `≤ B` satisfies `c · δ_{L.P}(m)^{1/2} ≤ I.xi m`. -/
theorem exists_sqrt_delta_le_xi_of_adOppUnip_le (I : IwasawaPair ↥d.G) (hIP : I.P = L.P)
    {k : ℕ} (bU : Basis (Fin k) F ↥(d.lieUnip L.opp.FW L.opp.FV)) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ↥L.M,
      basisOpNorm bU (L.opp.adUnipEquiv ⟨(m⁻¹ : ↥d.G), L.opp_M.symm ▸ L.M.inv_mem m.property⟩ :
        ↥(d.lieUnip L.opp.FW L.opp.FV) →ₗ[F] ↥(d.lieUnip L.opp.FW L.opp.FV)) ≤ B →
      c * Real.sqrt (I.delta ⟨(m : ↥d.G), hIP ▸ L.isLevi.le m.property⟩) ≤ I.xi (m : ↥d.G) := by
  obtain ⟨e, he, _⟩ := d.exists_homeomorph_lieUnip_parabolicU L.opp.FW L.opp.FV
  obtain ⟨_, _, _, _, _⟩ := submodule_topology (d.lieUnip L.opp.FW L.opp.FV)
  have : IsModuleTopology F ↥(d.lieUnip L.opp.FW L.opp.FV) := submodule_isModuleTopology _
  have : IsTopologicalRing d.ambient := isTopologicalRing_of_moduleTopology F d.ambient
  have : T2Space d.ambient := t2Space_of_moduleTopology F d.ambient
  -- Step 1: `e 0 = 1` and `m⁻¹ (e Z) m = e (Ad(m⁻¹) Z)`.
  have he_val : ∀ Z : ↥(d.lieUnip L.opp.FW L.opp.FV),
      (((e Z : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (Z : d.ambient) := fun Z => he Z
  have he0 : (e 0 : ↥d.G) = 1 := by
    apply Subtype.ext; apply Units.ext
    rw [he_val 0, ZeroMemClass.coe_zero, expA_zero_eq_one]; rfl
  have hconj_e : ∀ (m : ↥L.M) (Z : ↥(d.lieUnip L.opp.FW L.opp.FV)),
      (m⁻¹ : ↥d.G) * (e Z : ↥d.G) * (m : ↥d.G) =
        (e (L.opp.adUnipEquiv ⟨(m⁻¹ : ↥d.G), L.opp_M.symm ▸ L.M.inv_mem m.property⟩ Z) : ↥d.G) := by
    intro m Z
    apply Subtype.ext; apply Units.ext
    have hL : ((((m⁻¹ : ↥d.G) * (e Z : ↥d.G) * (m : ↥d.G) : ↥d.G) : d.ambientˣ) : d.ambient) =
        (((m⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) * (((e Z : ↥d.G) : d.ambientˣ) : d.ambient) *
          (((m : ↥d.G) : d.ambientˣ) : d.ambient) := by
      simp [Subgroup.coe_mul, Units.val_mul]
    rw [hL, he_val Z, he_val _,
      d.expA_eq_exp_of_mem_lieUnip Z.property,
      d.expA_eq_exp_of_mem_lieUnip (L.opp.adUnipEquiv _ Z).property]
    let u : d.ambientˣ := (m⁻¹ : ↥d.G)
    let conjRing : d.ambient →+* d.ambient :=
      { toFun := fun x => (u : d.ambient) * x * ((u⁻¹ : d.ambientˣ) : d.ambient)
        map_one' := by simp
        map_mul' := fun x y => by simp [mul_assoc]
        map_zero' := by simp
        map_add' := fun x y => by simp [mul_add, add_mul] }
    have hnil : IsNilpotent (Z : d.ambient) :=
      ⟨finrank F d.ambient, d.pow_finrank_eq_zero_of_mem_lieUnip Z.property⟩
    have hmap := IsNilpotent.map_exp hnil conjRing
    change (u : d.ambient) * IsNilpotent.exp (Z : d.ambient) * ((u⁻¹ : d.ambientˣ) : d.ambient) =
      IsNilpotent.exp ((u : d.ambient) * (Z : d.ambient) * ((u⁻¹ : d.ambientˣ) : d.ambient))
    exact hmap
  -- Step 2: choose `r > 0` so `basisNorm bU Z ≤ max B 1 * r → (e Z : ↥d.G) ∈ I.K`.
  let eNorm : ↥(d.lieUnip L.opp.FW L.opp.FV) ≃L[F] (Fin k → F) :=
    bU.equivFun.toContinuousLinearEquivOfIsModuleTopology
  have he_pre : (fun Z => (e Z : ↥d.G)) ⁻¹' (I.K : Set ↥d.G) ∈
      𝓝 (0 : ↥(d.lieUnip L.opp.FW L.opp.FV)) :=
    (continuous_subtypeVal.comp e.continuous).continuousAt.preimage_mem_nhds (by
      change (I.K : Set ↥d.G) ∈ 𝓝 (e 0 : ↥d.G)
      rw [he0]; exact I.isOpen_K.mem_nhds I.K.one_mem)
  have hball_pre : eNorm.symm ⁻¹' ((fun Z => (e Z : ↥d.G)) ⁻¹' (I.K : Set ↥d.G)) ∈
      𝓝 (0 : Fin k → F) :=
    eNorm.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨R, hRpos, hRsub⟩ := Metric.mem_nhds_iff.1 hball_pre
  set B' : ℝ := max B 1
  have hB'pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  set r : ℝ := R / (2 * B')
  have hrpos : 0 < r := by positivity
  have he_mem_K : ∀ Z : ↥(d.lieUnip L.opp.FW L.opp.FV),
      basisNorm bU Z ≤ B' * r → (e Z : ↥d.G) ∈ I.K := by
    intro Z hZ
    have hnorm : ‖eNorm Z‖ < R := by
      have h1 : ‖eNorm Z‖ ≤ B' * r := hZ
      have h2 : B' * r = R / 2 := by dsimp only [r]; field_simp
      linarith
    have hmem : eNorm Z ∈ Metric.ball (0 : Fin k → F) R := by
      simpa [Metric.mem_ball, dist_zero_right] using hnorm
    have := hRsub hmem
    simpa [eNorm] using this
  -- Step 3: apply the local factorization near `1 ∈ I.K` and integrate over `W_K ⊆ I.K`.
  obtain ⟨W_K, hW_open, hW_one, hW_sub⟩ := L.exists_open_nhds_one_K_factor_oppU I bU e he hrpos
  set μK : Measure ↥I.K := Measure.haar
  have hW_pos : 0 < (μK W_K).toReal :=
    ENNReal.toReal_pos (hW_open.measure_pos μK ⟨1, hW_one⟩).ne' (measure_ne_top μK W_K)
  refine ⟨(μK Set.univ).toReal⁻¹ * (μK W_K).toReal,
    mul_pos (inv_pos.2 I.haar_K_toReal_pos) hW_pos, fun m hm => ?_⟩
  set δm : ℝ := I.delta ⟨(m : ↥d.G), hIP ▸ L.isLevi.le m.property⟩
  have hpt : ∀ k : ↥I.K,
      W_K.indicator (fun _ => Real.sqrt δm) k ≤ Real.sqrt (I.rho ((k : ↥d.G) * (m : ↥d.G))) := by
    intro k
    by_cases hk : k ∈ W_K
    · rw [Set.indicator_of_mem hk]
      obtain ⟨p, ⟨hpP, hpK⟩, Z, hZr, hpk⟩ := hW_sub k hk
      set Z' := L.opp.adUnipEquiv ⟨(m⁻¹ : ↥d.G), L.opp_M.symm ▸ L.M.inv_mem m.property⟩ Z
      have hZ'norm : basisNorm bU Z' ≤ B' * r := by
        calc basisNorm bU Z'
            ≤ basisOpNorm bU (L.opp.adUnipEquiv
                ⟨(m⁻¹ : ↥d.G), L.opp_M.symm ▸ L.M.inv_mem m.property⟩ : _ →ₗ[F] _) *
              basisNorm bU Z := basisNorm_apply_le _ Z
          _ ≤ B * r := mul_le_mul hm hZr (basisNorm_nonneg Z)
                ((basisOpNorm_nonneg _).trans hm)
          _ ≤ B' * r := mul_le_mul_of_nonneg_right (le_max_left B 1) hrpos.le
      have heZ'K : (e Z' : ↥d.G) ∈ I.K := he_mem_K Z' hZ'norm
      have hkm : (k : ↥d.G) * (m : ↥d.G) =
          (((⟨p, hIP ▸ hpP⟩ * ⟨(m : ↥d.G), hIP ▸ L.isLevi.le m.property⟩ : ↥I.P) : ↥d.G)) *
            (e Z' : ↥d.G) := by
        rw [hpk, ← hconj_e m Z]
        change p * (e Z : ↥d.G) * (m : ↥d.G) =
          (p * (m : ↥d.G)) * ((m⁻¹ : ↥d.G) * (e Z : ↥d.G) * (m : ↥d.G))
        group
      rw [I.rho_eq_delta heZ'K hkm, I.delta_mul, I.delta_eq_one_of_mem ⟨p, hIP ▸ hpP⟩ hpK, one_mul]
    · rw [Set.indicator_of_notMem hk]
      exact Real.sqrt_nonneg _
  have hint_ind : Integrable (W_K.indicator (fun _ : ↥I.K => Real.sqrt δm)) μK :=
    (integrable_const (Real.sqrt δm)).indicator hW_open.measurableSet
  have hmono := integral_mono hint_ind (I.integrable_sqrt_rho_mul (m : ↥d.G)) hpt
  rw [integral_indicator_const _ hW_open.measurableSet, smul_eq_mul, Measure.real] at hmono
  unfold IwasawaPair.xi
  have hμ : 0 ≤ (μK Set.univ).toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  calc (μK Set.univ).toReal⁻¹ * (μK W_K).toReal * Real.sqrt δm
      = (μK Set.univ).toReal⁻¹ * ((μK W_K).toReal * Real.sqrt δm) := by ring
    _ ≤ (μK Set.univ).toReal⁻¹ *
          ∫ k : ↥I.K, Real.sqrt (I.rho ((k : ↥d.G) * (m : ↥d.G))) ∂μK :=
        mul_le_mul_of_nonneg_left hmono hμ

/-- The dominant chamber `M_min^+ = {m ∈ M_min(F) : |α(m)| ≤ 1 ∀ α ∈ R(A_0, P_0)}` on one factor
(Waldspurger 2003, §I.1, p. 240; Beuzart-Plessis, Astérisque 418, Prop. 1.5.1(i), p. 24),
expressed in terms of the positive-weight determinant characters `wtDet`: for `1 ≤ v < u ≤ len`,
`‖χ_u(m)‖ ≤ ‖χ_v(m)‖` and `‖χ_u(m)‖ ‖χ_v(m)‖ ≤ 1`, and if the weight-`0` space is nonzero,
`‖χ_u(m)‖ ≤ 1` for all `1 ≤ u ≤ len`. -/
def InFactorChamber {V : Type*} [AddCommGroup V] [Module F V] {Q : QuadraticForm F V}
    (Fl : IsotropicFlag Q) {ι : Type*} [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ}
    (m : ↥(flagLevi (Q := Q) b wt)) : Prop :=
  (∀ i j : Fin Fl.len, i < j →
    ‖((wtDet (Q := Q) b wt ((j : ℤ) + 1) m : Fˣ) : F)‖ ≤
      ‖((wtDet (Q := Q) b wt ((i : ℤ) + 1) m : Fˣ) : F)‖ ∧
    ‖((wtDet (Q := Q) b wt ((j : ℤ) + 1) m : Fˣ) : F)‖ *
      ‖((wtDet (Q := Q) b wt ((i : ℤ) + 1) m : Fˣ) : F)‖ ≤ 1) ∧
  (wtSpan b wt 0 ≠ ⊥ → ∀ i : Fin Fl.len,
    ‖((wtDet (Q := Q) b wt ((i : ℤ) + 1) m : Fˣ) : F)‖ ≤ 1)

/-- **The dominant chamber `M_min^+` of `L.M`** (Waldspurger 2003, §I.1, p. 240; Beuzart-Plessis,
Prop. 1.5.1(i), p. 24): `|α(m)| ≤ 1` for every root `α ∈ R(A_0, P_0)` on both factors `W` and
`V`. -/
def InChamber (m : ↥L.M) : Prop :=
  InFactorChamber L.FW ⟨d.fst m.val, m.property.1⟩ ∧
    InFactorChamber L.FV ⟨d.snd m.val, m.property.2⟩

/-- For a full isotropic flag, the weight-`0` space of any splitting is anisotropic. -/
private theorem anisotropic_wtSpan_zero {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ}
    (hFull : Fl.IsFull) (hs : IsFlagSplitting Fl b wt) :
    QuadraticMap.Anisotropic (Q.comp (wtSpan b wt 0).subtype) := by
  intro v hv
  by_contra hv0
  have hv_ne : (v : V) ≠ 0 := fun h => hv0 (Subtype.ext h)
  let topSub : Submodule F V := Fl.sub (Fin.last Fl.len)
  have htop_eq : topSub = flagWt Fl 1 := by
    rw [Fl.flagWt_of_pos (le_refl (1 : ℤ))]
    dsimp only [topSub]
    congr 1
    exact Fin.ext (by simp only [IsotropicFlag.idx, Fin.val_last]; omega)
  have hv_notMem : (v : V) ∉ topSub := by
    rw [htop_eq, hs.mem_flagWt_iff]
    intro h
    apply hv_ne
    apply b.repr.injective
    ext i
    rw [map_zero, zero_apply]
    by_cases hi : wt i = 0
    · exact h i (by omega)
    · exact isHomog_of_mem_wtSpan v.property i hi
  have horth : ∀ u ∈ topSub, QuadraticMap.polar Q u (v : V) = 0 := by
    intro u hu
    rw [htop_eq, hs.mem_flagWt_iff] at hu
    have hbform0 : bform Q u (v : V) = 0 := by
      rw [← b.sum_repr u, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      by_cases hi : wt i < 1
      · rw [hu i hi, zero_mul]
      · refine mul_eq_zero_of_right _ ?_
        rw [← b.sum_repr (v : V), map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, smul_eq_mul]
        by_cases hj : wt j = 0
        · rw [hs.orth i j (by omega), mul_zero]
        · rw [isHomog_of_mem_wtSpan v.property j hj, zero_mul]
    rw [polar_eq_two_mul_bform, hbform0, mul_zero]
  let U : Submodule F V := topSub ⊔ Submodule.span F {(v : V)}
  have hU_iso : IsTotallyIsotropic Q U := by
    intro x hx
    rw [Submodule.mem_sup] at hx
    obtain ⟨u, hu, y, hy, rfl⟩ := hx
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    have hu0 : Q u = 0 := Fl.isotropic (Fin.last Fl.len) u hu
    have hvQ : Q (v : V) = 0 := hv
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, hu0, hvQ, smul_zero, zero_add, zero_add,
      QuadraticMap.polar_smul_right, horth u hu, smul_zero]
  have hdisj : Disjoint topSub (Submodule.span F {(v : V)}) := by
    rw [Submodule.disjoint_def]
    intro x hxt hxs
    rw [Submodule.mem_span_singleton] at hxs
    obtain ⟨c, rfl⟩ := hxs
    by_cases hc : c = 0
    · simp [hc]
    · exact (hv_notMem (by
        have := topSub.smul_mem c⁻¹ hxt
        simpa [smul_smul, inv_mul_cancel₀ hc] using this)).elim
  have hdim_span : finrank F (Submodule.span F {(v : V)}) = 1 := finrank_span_singleton hv_ne
  have hdim_U : finrank F ↥U = wittIndex Q + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq topSub (Submodule.span F {(v : V)})
    rw [hdisj.eq_bot, finrank_bot, add_zero, hdim_span] at h1
    have htop_dim : finrank F ↥topSub = wittIndex Q := by
      have := hFull.2 (Fin.last Fl.len)
      simpa [topSub, hFull.1] using this
    change finrank F ↥(topSub ⊔ Submodule.span F {(v : V)}) = wittIndex Q + 1
    omega
  have hle : finrank F ↥U ≤ wittIndex Q := QuadClassify.le_wittIndex hU_iso
  omega

/-- Basis of `wtSpan b wt 0` given by `{b i | wt i = 0}`. -/
private noncomputable def wtZeroBasis {V : Type*} [AddCommGroup V] [Module F V]
    {ι : Type*} [Fintype ι] (b : Basis ι F V) (wt : ι → ℤ) :
    Basis {i : ι // wt i = 0} F ↥(wtSpan b wt 0) :=
  Basis.mk
    (v := fun i : {i : ι // wt i = 0} => ⟨b i.val, Submodule.subset_span ⟨i.val, i.property, rfl⟩⟩)
    (by
      have hli : LinearIndependent F (fun i : {i : ι // wt i = 0} => b i.val) :=
        b.linearIndependent.comp Subtype.val Subtype.val_injective
      exact hli.of_comp (wtSpan b wt 0).subtype)
    (by
      intro x _
      have hx : x.val ∈ Submodule.span F (Set.range fun i : {i : ι // wt i = 0} => b i.val) := by
        have hEq : Set.range (fun i : {i : ι // wt i = 0} => b i.val) =
            {v | ∃ i, wt i = 0 ∧ b i = v} := by
          ext v; exact ⟨by rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩,
            by rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩⟩
        rw [hEq]; exact x.property
      have hmap : Submodule.map (wtSpan b wt 0).subtype
          (Submodule.span F (Set.range fun i : {i : ι // wt i = 0} =>
            (⟨b i.val, Submodule.subset_span ⟨i.val, i.property, rfl⟩⟩ : ↥(wtSpan b wt 0)))) =
          Submodule.span F (Set.range fun i : {i : ι // wt i = 0} => b i.val) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hmap] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      exact Subtype.ext hyx ▸ hy)

/-- Uniform matrix-entry bound on the weight-`0` block of `flagLevi b wt` for a full flag. -/
private theorem exists_bound_wtZero_matrix {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι F V} {wt : ι → ℤ}
    (hFull : Fl.IsFull) (hs : IsFlagSplitting Fl b wt) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (m : ↥(flagLevi (Q := Q) b wt)) (i j : ι),
      wt i = 0 → wt j = 0 →
      ‖LinearMap.toMatrix b b (specP Q m.val : V →ₗ[F] V) i j‖ ≤ B₀ := by
  classical
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let n₀ : ℕ := Fintype.card {i : ι // wt i = 0}
  let e₀ : {i : ι // wt i = 0} ≃ Fin n₀ := Fintype.equivFin _
  let b₀ : Basis (Fin n₀) F ↥(wtSpan b wt 0) := (wtZeroBasis b wt).reindex e₀
  let Q₀ : QuadraticForm F (Fin n₀ → F) :=
    (Q.comp (wtSpan b wt 0).subtype).comp b₀.equivFun.symm.toLinearMap
  have hAniso : Q₀.Anisotropic := by
    intro y hy
    have h1 := anisotropic_wtSpan_zero hFull hs (b₀.equivFun.symm y) hy
    exact b₀.equivFun.symm.injective (by simpa using h1)
  have hQ₀_cont : Continuous Q₀ := by
    have hformula : ∀ y : Fin n₀ → F,
        Q₀ y = ∑ r : Fin n₀, ∑ s : Fin n₀, y r * y s * bform Q (b₀ r).val (b₀ s).val := by
      intro y
      have hy : (b₀.equivFun.symm y).val = ∑ r : Fin n₀, y r • (b₀ r).val := by
        simp [b₀.equivFun_symm_apply]
      have hQ_eq : ∀ z : V, Q z = bform Q z z := fun z => by
        apply mul_left_cancel₀ (Invertible.ne_zero (2 : F))
        rw [← polar_eq_two_mul_bform, QuadraticMap.polar_self, two_smul, two_mul]
      change Q (b₀.equivFun.symm y).val = _
      rw [hQ_eq, hy, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, smul_eq_mul, map_sum, LinearMap.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, bform_comm]; ring
    have hfun : (Q₀ : (Fin n₀ → F) → F) =
        fun y => ∑ r : Fin n₀, ∑ s : Fin n₀, y r * y s * bform Q (b₀ r).val (b₀ s).val :=
      funext hformula
    rw [hfun]
    fun_prop
  obtain ⟨c₀, hc₀, hcle⟩ := QuadraticMap.Anisotropic.exists_pos_mul_norm_sq_le hAniso hQ₀_cont
  let M_Q : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun _ : Fin 1 => 0) ⊔
    (∑ j : ι, ‖Q (b j)‖)
  have hMQ_le : ∀ j : ι, ‖Q (b j)‖ ≤ M_Q := fun j =>
    (Finset.single_le_sum (fun r _ => norm_nonneg (Q (b r))) (Finset.mem_univ j)).trans
      (le_max_right _ _)
  refine ⟨max 1 (Real.sqrt (M_Q / c₀)), le_max_left _ _, fun m i j hi hj => ?_⟩
  have hmj_mem : specP Q m.val (b j) ∈ wtSpan b wt 0 := by
    have h1 := mem_flagLevi_iff.1 m.property j
    rw [hj] at h1
    exact isHomog_iff_mem_wtSpan.1 h1
  let v : ↥(wtSpan b wt 0) := ⟨specP Q m.val (b j), hmj_mem⟩
  let y : Fin n₀ → F := b₀.equivFun v
  have hQy : Q₀ y = Q (b j) := by
    change Q (b₀.equivFun.symm (b₀.equivFun v)).val = Q (b j)
    rw [LinearEquiv.symm_apply_apply]
    exact specP_isometry m.val (b j)
  have hnorm_y : c₀ * ‖y‖ ^ 2 ≤ M_Q := by
    have h1 := hcle y
    rw [hQy] at h1
    exact h1.trans (hMQ_le j)
  have hcoord : y (e₀ ⟨i, hi⟩) = LinearMap.toMatrix b b (specP Q m.val : V →ₗ[F] V) i j := by
    have hsum : v.val = ∑ r : Fin n₀, y r • (b₀ r).val := by
      have h1 := congrArg Subtype.val (b₀.sum_repr v)
      rw [Submodule.coe_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      rfl
    have hrepr := congrArg (fun z => b.repr z i) hsum
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single (e₀ ⟨i, hi⟩)] at hrepr
    · have hb0 : (b₀ (e₀ ⟨i, hi⟩)).val = b i := by
        simp [b₀, wtZeroBasis]
      rw [map_smul, hb0, b.repr_self, smul_apply, Finsupp.single_eq_same, smul_eq_mul,
        mul_one] at hrepr
      rw [LinearMap.toMatrix_apply]
      exact hrepr.symm
    · intro r _ hr
      have hb0 : (b₀ r).val = b (e₀.symm r).val := by
        simp [b₀, wtZeroBasis]
      have hne : (e₀.symm r).val ≠ i := fun h => hr (by
        apply e₀.symm.injective; apply Subtype.ext; simpa using h)
      rw [map_smul, hb0, b.repr_self, smul_apply, Finsupp.single_apply,
        ite_eq_right hne.symm, smul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hle_y : ‖LinearMap.toMatrix b b (specP Q m.val : V →ₗ[F] V) i j‖ ≤ ‖y‖ := by
    rw [← hcoord]
    exact norm_le_pi_norm y (e₀ ⟨i, hi⟩)
  refine hle_y.trans (le_trans ?_ (le_max_right 1 _))
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hc₀]
  linarith

/-- Standard elementary skew-matrix basis of `posWtSkewMat wt`, indexed by ordered pairs
`eι i < eι j` with `0 < wt i + wt j`. -/
private def posWtSkewMatEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (wt : ι → ℤ) (eι : ι ≃ Fin (Fintype.card ι)) :
    ↥(posWtSkewMat (F := F) wt) ≃ₗ[F]
      ({p : ι × ι // eι p.1 < eι p.2 ∧ 0 < wt p.1 + wt p.2} →₀ F) :=
  let P := {p : ι × ι // eι p.1 < eι p.2 ∧ 0 < wt p.1 + wt p.2}
  let v (p : P) : ↥(posWtSkewMat (F := F) wt) :=
    ⟨Matrix.single p.val.1 p.val.2 (1 : F) - Matrix.single p.val.2 p.val.1 (1 : F), by
      refine ⟨?_, ?_⟩
      · rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]
      · intro i j hij
        have h1 : ¬ (p.val.1 = i ∧ p.val.2 = j) := fun h => by
          have := p.property.2; rw [h.1, h.2] at this; omega
        have h2 : ¬ (p.val.2 = i ∧ p.val.1 = j) := fun h => by
          have := p.property.2; rw [h.1, h.2] at this; omega
        simp [Matrix.single, h1, h2]⟩
  { toFun := fun X => Finsupp.equivFunOnFinite.symm (fun p => X.val p.val.1 p.val.2)
    invFun := fun f => ∑ p : P, f p • v p
    map_add' := fun _ _ => by ext p; rfl
    map_smul' := fun _ _ => by ext p; rfl
    left_inv := fun X => by
      apply Subtype.ext; ext i j
      rw [Submodule.coe_sum, Matrix.sum_apply]
      by_cases hlt : 0 < wt i + wt j
      · rcases lt_trichotomy (eι i) (eι j) with h1 | h2 | h3
        · let p₀ : P := ⟨(i, j), h1, hlt⟩
          rw [Finset.sum_eq_single p₀]
          · have hne : ¬ (j = i ∧ i = j) := fun h => ne_of_lt h1 (congrArg eι h.2)
            simp [p₀, v, Matrix.single, hne]
          · intro q _ hqp
            have hne1 : ¬ (q.val.1 = i ∧ q.val.2 = j) := fun h =>
              hqp (Subtype.ext (Prod.ext h.1 h.2))
            have hne2 : ¬ (q.val.2 = i ∧ q.val.1 = j) := fun h =>
              not_lt.2 (le_of_lt q.property.1) (h.1.symm ▸ h.2.symm ▸ h1)
            simp [v, Matrix.single, hne1, hne2]
          · simp
        · have hij : i = j := eι.injective h2
          subst hij
          have hdiag : X.val i i = 0 := by
            have h := congrFun (congrFun X.property.1 i) i
            simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
            have h2' : (2 : F) * X.val i i = 0 := by
              rw [two_mul]; exact eq_neg_iff_add_eq_zero.1 h
            exact mul_left_cancel₀ (Invertible.ne_zero (2 : F)) (by rw [h2', mul_zero])
          rw [hdiag]
          refine Finset.sum_eq_zero fun q _ => ?_
          have h1 : ¬ (q.val.1 = i ∧ q.val.2 = i) := fun h =>
            ne_of_lt q.property.1 (congrArg eι (h.1.trans h.2.symm))
          have h2' : ¬ (q.val.2 = i ∧ q.val.1 = i) := fun h =>
            ne_of_lt q.property.1 (congrArg eι (h.2.trans h.1.symm))
          simp [v, Matrix.single, h1, h2']
        · let p₀ : P := ⟨(j, i), h3, by dsimp only; omega⟩
          rw [Finset.sum_eq_single p₀]
          · have hne : ¬ (j = i ∧ i = j) := fun h => ne_of_lt h3 (congrArg eι h.1)
            have hsk := congrFun (congrFun X.property.1 i) j
            simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk
            simp [p₀, v, Matrix.single, hne, hsk]
          · intro q _ hqp
            have hne1 : ¬ (q.val.1 = i ∧ q.val.2 = j) := fun h =>
              not_lt.2 (le_of_lt q.property.1) (h.1.symm ▸ h.2.symm ▸ h3)
            have hne2 : ¬ (q.val.2 = i ∧ q.val.1 = j) := fun h =>
              hqp (Subtype.ext (Prod.ext h.2 h.1))
            simp [v, Matrix.single, hne1, hne2]
          · simp
      · rw [X.property.2 i j (by omega)]
        refine Finset.sum_eq_zero fun q _ => ?_
        have h1 : ¬ (q.val.1 = i ∧ q.val.2 = j) := fun h =>
          hlt (h.1 ▸ h.2 ▸ q.property.2)
        have h2 : ¬ (q.val.2 = i ∧ q.val.1 = j) := fun h =>
          hlt (by have := q.property.2; rw [h.1, h.2] at this; omega)
        simp [v, Matrix.single, h1, h2]
    right_inv := fun f => by
      ext p
      change (∑ q : P, f q • v q).val p.val.1 p.val.2 = f p
      rw [Submodule.coe_sum, Matrix.sum_apply, Finset.sum_eq_single p]
      · have hne : ¬ (p.val.2 = p.val.1 ∧ p.val.1 = p.val.2) := fun h =>
          ne_of_lt p.property.1 (congrArg eι h.2)
        simp [v, Matrix.single, hne]
      · intro q _ hqp
        have h1 : ¬ (q.val.1 = p.val.1 ∧ q.val.2 = p.val.2) := fun h =>
          hqp (Subtype.ext (Prod.ext h.1 h.2))
        have h2 : ¬ (q.val.2 = p.val.1 ∧ q.val.1 = p.val.2) := fun h =>
          not_lt.2 (le_of_lt q.property.1) (h.1.symm ▸ h.2.symm ▸ p.property.1)
        simp [v, Matrix.single, h1, h2]
      · simp }

/-- Under `oppUnipLieEquivPosWtSkewMat`, conjugation `Ad(m⁻¹)` acts as `X ↦ Mᵀ * X * M`, where
`M` is the matrix of `specP m` in the splitting basis `b`. -/
private theorem adFlagUnipEquiv_conj_posWtSkewMat {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι F V} {wt : ι → ℤ}
    (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt) (m : ↥(flagLevi (Q := Q) b wt))
    (X : ↥(flagUnipLie Q (hs.oppFlag hQ))) :
    (oppUnipLieEquivPosWtSkewMat hQ hs
      (adFlagUnipEquiv (hs.isFlagSplitting_oppFlag hQ)
        ⟨m.val⁻¹, (flagLevi_neg (Q := Q) (b := b) (wt := wt)).symm ▸
          (flagLevi b wt).inv_mem m.property⟩ X)).val =
      (LinearMap.toMatrix b b (specP Q m.val : V →ₗ[F] V))ᵀ *
        (oppUnipLieEquivPosWtSkewMat hQ hs X).val *
        LinearMap.toMatrix b b (specP Q m.val : V →ₗ[F] V) := by
  let M : Matrix ι ι F := LinearMap.toMatrix b b (specP Q m.val : V →ₗ[F] V)
  ext r s
  rw [oppUnipLieEquivPosWtSkewMat_apply]
  have hstep : bform Q (b r) (adV Q
      (adFlagUnipEquiv (hs.isFlagSplitting_oppFlag hQ)
        ⟨m.val⁻¹, (flagLevi_neg (Q := Q) (b := b) (wt := wt)).symm ▸
          (flagLevi b wt).inv_mem m.property⟩ X).val (b s)) =
      bform Q (specP Q m.val (b r)) (adV Q X.val (specP Q m.val (b s))) := by
    have h1 : adV Q (adFlagUnipEquiv (hs.isFlagSplitting_oppFlag hQ)
        ⟨m.val⁻¹, (flagLevi_neg (Q := Q) (b := b) (wt := wt)).symm ▸
          (flagLevi b wt).inv_mem m.property⟩ X).val (b s) =
        specP Q m.val⁻¹ (adV Q X.val (specP Q m.val (b s))) := by
      change adV Q ((((m.val⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * X.val *
        (((m.val⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ)) (b s) = _
      have := adV_conj m.val⁻¹ X.property.1.1 (b s)
      simpa [inv_inv] using this
    rw [h1, ← bform_specP m.val (b r), specP_inv_apply_apply m.val]
  rw [hstep]
  have hspec : ∀ t, specP Q m.val (b t) = ∑ q, M q t • b q := fun t => by
    conv_lhs => rw [← b.sum_repr (specP Q m.val (b t))]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [M, LinearMap.toMatrix_apply]
  rw [hspec r, hspec s]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  change M u s * (M w r * (oppUnipLieEquivPosWtSkewMat hQ hs X).val w u) =
    M w r * (oppUnipLieEquivPosWtSkewMat hQ hs X).val w u * M u s
  ring

/-- For a full isotropic flag, the diagonal matrix entry of `specP m` on any nonzero-weight basis
vector equals `wtDet (wt i) m`, and on a negative weight equals `(wtDet (-wt i) m)⁻¹`. -/
private theorem toMatrix_diag_eq_wtDet {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι F V} {wt : ι → ℤ}
    (hQ : IsNondeg Q) (hFull : Fl.IsFull) (hs : IsFlagSplitting Fl b wt)
    (m : ↥(flagLevi (Q := Q) b wt)) :
    (∀ i : ι, wt i ≠ 0 →
      LinearMap.toMatrix b b (specP Q m.val : V →ₗ[F] V) i i =
        ((wtDet (Q := Q) b wt (wt i) m : Fˣ) : F)) ∧
    (∀ i : ι, wt i < 0 →
      LinearMap.toMatrix b b (specP Q m.val : V →ₗ[F] V) i i =
        (((wtDet (Q := Q) b wt (-wt i) m : Fˣ) : F))⁻¹) := by
  have hM_diag : ∀ i : ι, wt i ≠ 0 →
      LinearMap.toMatrix b b (specP Q m.val : V →ₗ[F] V) i i =
        ((wtDet (Q := Q) b wt (wt i) m : Fˣ) : F) := by
    intro i hi
    rw [wtDet_apply, det_wtBlock_eq_det_toSquareBlockProp m.property]
    have hdet : ((LinearMap.toMatrix b b (specP Q m.val : V →ₗ[F] V)).toBlock
        (fun r => wt r = wt i) (fun r => wt r = wt i)).det =
        LinearMap.toMatrix b b (specP Q m.val : V →ₗ[F] V) i i := by
      let _ : Unique {r : ι // wt r = wt i} :=
        { default := ⟨i, rfl⟩
          uniq := fun a => Subtype.ext (hs.eq_of_wt_eq_of_isFull hQ hFull hi a.property rfl) }
      rw [Matrix.det_unique]
      rfl
    exact hdet.symm
  refine ⟨hM_diag, fun i hi => ?_⟩
  rw [hM_diag i (by omega)]
  have hmul := det_wtBlock_neg_mul hQ hs m.property (-wt i)
  rw [wtBlock_neg_wt] at hmul
  refine eq_inv_of_mul_eq_one_left ?_
  simpa [wtDet_apply, neg_neg] using hmul

/-- On one factor with a full flag, there is a basis `bU` of `flagUnipLie Q (hs.oppFlag hQ)` and
a constant `B > 0` bounding `basisOpNorm bU (Ad(m⁻¹)|_{𝔲̄})` uniformly for `m ∈ InFactorChamber`. -/
private theorem exists_basis_oppFlagUnip_bound {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ}
    (hQ : IsNondeg Q) (hFull : Fl.IsFull) (hs : IsFlagSplitting Fl b wt) :
    ∃ (n : ℕ) (bU : Basis (Fin n) F ↥(flagUnipLie Q (hs.oppFlag hQ))) (B : ℝ),
      0 < B ∧ ∀ m : ↥(flagLevi (Q := Q) b wt), InFactorChamber Fl m →
        basisOpNorm bU
          (adFlagUnipEquiv (hs.isFlagSplitting_oppFlag hQ)
            ⟨m.val⁻¹, (flagLevi_neg (Q := Q) (b := b) (wt := wt)).symm ▸
              (flagLevi b wt).inv_mem m.property⟩ :
            ↥(flagUnipLie Q (hs.oppFlag hQ)) →ₗ[F] ↥(flagUnipLie Q (hs.oppFlag hQ))) ≤ B := by
  classical
  obtain ⟨B₀, hB₀1, hB₀⟩ := exists_bound_wtZero_matrix hFull hs
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let P := {p : ι × ι // eι p.1 < eι p.2 ∧ 0 < wt p.1 + wt p.2}
  let v (p : P) : Matrix ι ι F :=
    Matrix.single p.val.1 p.val.2 (1 : F) - Matrix.single p.val.2 p.val.1 (1 : F)
  let ePos := posWtSkewMatEquiv (F := F) wt eι
  let e1 := oppUnipLieEquivPosWtSkewMat hQ hs
  let eP : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let bPos : Basis (Fin (Fintype.card P)) F ↥(posWtSkewMat (F := F) wt) :=
    (⟨ePos⟩ : Basis P F _).reindex eP
  let bU : Basis (Fin (Fintype.card P)) F ↥(flagUnipLie Q (hs.oppFlag hQ)) := bPos.map e1.symm
  refine ⟨Fintype.card P, bU, B₀, by linarith, fun m hm => ?_⟩
  let M : Matrix ι ι F := LinearMap.toMatrix b b (specP Q m.val : V →ₗ[F] V)
  have hM0 : ∀ r s, wt r ≠ wt s → M r s = 0 := fun r s h => by
    change LinearMap.toMatrix b b (specP Q m.val : V →ₗ[F] V) r s = 0
    rw [LinearMap.toMatrix_apply]
    exact mem_flagLevi_iff.1 m.property s r h
  have hM_diag : ∀ i : ι, wt i ≠ 0 →
      M i i = ((wtDet (Q := Q) b wt (wt i) m : Fˣ) : F) :=
    (toMatrix_diag_eq_wtDet hQ hFull hs m).1
  have hM_neg : ∀ i : ι, wt i < 0 →
      M i i = (((wtDet (Q := Q) b wt (-wt i) m : Fˣ) : F))⁻¹ :=
    (toMatrix_diag_eq_wtDet hQ hFull hs m).2
  have hconj_M : ∀ X : ↥(flagUnipLie Q (hs.oppFlag hQ)),
      (e1 (adFlagUnipEquiv (hs.isFlagSplitting_oppFlag hQ)
        ⟨m.val⁻¹, (flagLevi_neg (Q := Q) (b := b) (wt := wt)).symm ▸
          (flagLevi b wt).inv_mem m.property⟩ X)).val = Mᵀ * (e1 X).val * M :=
    fun X => adFlagUnipEquiv_conj_posWtSkewMat hQ hs m X
  -- Bound each entry `‖(Mᵀ * (v p) * M) i j‖ ≤ B₀` for `p, q ∈ P`.
  have hentry_bound : ∀ (p q : P), ‖(Mᵀ * v p * M) q.val.1 q.val.2‖ ≤ B₀ := by
    intro p q
    set i := q.val.1
    set j := q.val.2
    have hij_pos : 0 < wt i + wt j := q.property.2
    have hval : (Mᵀ * v p * M) i j =
        M p.val.1 i * M p.val.2 j - M p.val.2 i * M p.val.1 j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, v, Matrix.sub_apply, Matrix.single,
        Matrix.of_apply]
      simp_rw [mul_sub, Finset.sum_sub_distrib, sub_mul]
      rw [Finset.sum_sub_distrib]
      have hterm : ∀ (a b' : ι),
          ∑ s, (∑ r, M r i * if a = r ∧ b' = s then (1 : F) else 0) * M s j =
            M a i * M b' j := fun a b' => by
        rw [Finset.sum_eq_single b']
        · rw [Finset.sum_eq_single a]
          · simp
          · intro r _ hra; simp [hra.symm]
          · simp
        · intro s _ hsb
          have : ∑ r, M r i * (if a = r ∧ b' = s then (1 : F) else 0) = 0 :=
            Finset.sum_eq_zero fun r _ => by simp [hsb.symm]
          rw [this, zero_mul]
        · simp
      rw [hterm p.val.1 p.val.2, hterm p.val.2 p.val.1]
    rw [hval]
    have hprod_le : ∀ a b' : ι, ‖M a i * M b' j‖ ≤ B₀ := by
      intro a b'
      by_cases hwa : wt a ≠ wt i
      · rw [hM0 a i hwa, zero_mul, norm_zero]; linarith
      by_cases hwb : wt b' ≠ wt j
      · rw [hM0 b' j hwb, mul_zero, norm_zero]; linarith
      push Not at hwa hwb
      -- Now `wt a = wt i` and `wt b' = wt j`, with `0 < wt i + wt j`.
      have hlen_le : ∀ r : ι, wt r ≤ Fl.len := hs.wt_le
      have hneg_le : ∀ r : ι, -(Fl.len : ℤ) ≤ wt r := hs.neg_len_le
      by_cases hi0 : wt i = 0
      · -- `wt i = 0`, so `wt j > 0`.
        have hjpos : 0 < wt j := by omega
        have hbj : b' = j := hs.eq_of_wt_eq_of_isFull hQ hFull (by omega) hwb rfl
        subst hbj
        have h0ne : wtSpan b wt 0 ≠ ⊥ := fun hbot => by
          have hb_mem : b i ∈ wtSpan b wt 0 := Submodule.subset_span ⟨i, hi0, rfl⟩
          rw [hbot, Submodule.mem_bot] at hb_mem
          exact b.ne_zero i hb_mem
        let idx : Fin Fl.len := ⟨(wt j - 1).toNat, by have := hlen_le j; omega⟩
        have hidx : (idx : ℤ) + 1 = wt j := by dsimp only [idx]; omega
        have hj_le1 : ‖M j j‖ ≤ 1 := by
          rw [hM_diag j (by omega), ← hidx]
          exact hm.2 h0ne idx
        rw [norm_mul]
        calc ‖M a i‖ * ‖M j j‖ ≤ B₀ * 1 :=
              mul_le_mul (hB₀ m a i (hwa.trans hi0) hi0) hj_le1 (norm_nonneg _) (by linarith)
          _ = B₀ := mul_one _
      · by_cases hj0 : wt j = 0
        · -- `wt j = 0`, so `wt i > 0`.
          have hipos : 0 < wt i := by omega
          have hai : a = i := hs.eq_of_wt_eq_of_isFull hQ hFull hi0 hwa rfl
          subst hai
          have h0ne : wtSpan b wt 0 ≠ ⊥ := fun hbot => by
            have hb_mem : b j ∈ wtSpan b wt 0 := Submodule.subset_span ⟨j, hj0, rfl⟩
            rw [hbot, Submodule.mem_bot] at hb_mem
            exact b.ne_zero j hb_mem
          let idx : Fin Fl.len := ⟨(wt i - 1).toNat, by have := hlen_le i; omega⟩
          have hidx : (idx : ℤ) + 1 = wt i := by dsimp only [idx]; omega
          have hi_le1 : ‖M i i‖ ≤ 1 := by
            rw [hM_diag i hi0, ← hidx]
            exact hm.2 h0ne idx
          rw [norm_mul]
          calc ‖M i i‖ * ‖M b' j‖ ≤ 1 * B₀ :=
                mul_le_mul hi_le1 (hB₀ m b' j (hwb.trans hj0) hj0) (norm_nonneg _) zero_le_one
            _ = B₀ := one_mul _
        · -- Both `wt i ≠ 0` and `wt j ≠ 0`, so `a = i` and `b' = j`.
          have hai : a = i := hs.eq_of_wt_eq_of_isFull hQ hFull hi0 hwa rfl
          have hbj : b' = j := hs.eq_of_wt_eq_of_isFull hQ hFull hj0 hwb rfl
          subst hai; subst hbj
          have hne_ij : i ≠ j := fun h => ne_of_lt q.property.1 (congrArg eι h)
          have hwt_ne : wt i ≠ wt j := fun h =>
            hne_ij (hs.eq_of_wt_eq_of_isFull hQ hFull hi0 rfl h.symm)
          suffices h1 : ‖M i i * M j j‖ ≤ 1 from h1.trans hB₀1
          rw [norm_mul]
          by_cases hipos : 0 < wt i
          · by_cases hjpos : 0 < wt j
            · -- Both positive and distinct.
              let idxI : Fin Fl.len := ⟨(wt i - 1).toNat, by have := hlen_le i; omega⟩
              let idxJ : Fin Fl.len := ⟨(wt j - 1).toNat, by have := hlen_le j; omega⟩
              have hI : (idxI : ℤ) + 1 = wt i := by dsimp only [idxI]; omega
              have hJ : (idxJ : ℤ) + 1 = wt j := by dsimp only [idxJ]; omega
              rw [hM_diag i hi0, hM_diag j hj0, ← hI, ← hJ]
              rcases lt_or_gt_of_ne hwt_ne with hlt | hgt
              · rw [mul_comm]
                exact (hm.1 idxI idxJ (by dsimp only [idxI, idxJ]; omega)).2
              · exact (hm.1 idxJ idxI (by dsimp only [idxI, idxJ]; omega)).2
            · -- `wt i > 0 > wt j` with `0 < -wt j < wt i`.
              let idxI : Fin Fl.len := ⟨(wt i - 1).toNat, by have := hlen_le i; omega⟩
              let idxJ : Fin Fl.len := ⟨(-wt j - 1).toNat, by have := hneg_le j; omega⟩
              have hI : (idxI : ℤ) + 1 = wt i := by dsimp only [idxI]; omega
              have hJ : (idxJ : ℤ) + 1 = -wt j := by dsimp only [idxJ]; omega
              rw [hM_diag i hi0, hM_neg j (by omega), norm_inv, ← hI, ← hJ]
              have hle := (hm.1 idxJ idxI (by dsimp only [idxI, idxJ]; omega)).1
              have hpos : 0 < ‖((wtDet (Q := Q) b wt ((idxJ : ℤ) + 1) m : Fˣ) : F)‖ :=
                norm_pos_iff.2 (Units.ne_zero _)
              rw [← div_eq_mul_inv, div_le_one hpos]
              exact hle
          · -- `wt i < 0 < wt j` with `0 < -wt i < wt j`.
            have hjpos : 0 < wt j := by omega
            let idxI : Fin Fl.len := ⟨(-wt i - 1).toNat, by have := hneg_le i; omega⟩
            let idxJ : Fin Fl.len := ⟨(wt j - 1).toNat, by have := hlen_le j; omega⟩
            have hI : (idxI : ℤ) + 1 = -wt i := by dsimp only [idxI]; omega
            have hJ : (idxJ : ℤ) + 1 = wt j := by dsimp only [idxJ]; omega
            rw [hM_neg i (by omega), hM_diag j hj0, norm_inv, ← hI, ← hJ, mul_comm]
            have hle := (hm.1 idxI idxJ (by dsimp only [idxI, idxJ]; omega)).1
            have hpos : 0 < ‖((wtDet (Q := Q) b wt ((idxI : ℤ) + 1) m : Fˣ) : F)‖ :=
              norm_pos_iff.2 (Units.ne_zero _)
            rw [← div_eq_mul_inv, div_le_one hpos]
            exact hle
    exact (IsUltrametricDist.norm_sub_le_max _ _).trans
      (max_le (hprod_le p.val.1 p.val.2) (hprod_le p.val.2 p.val.1))
  refine (basisOpNorm_le_iff (by linarith)).2 fun idxP =>
    (basisNorm_le_iff (by linarith)).2 fun idxQ => ?_
  set p : P := eP.symm idxP
  set q : P := eP.symm idxQ
  have hbU_p : (e1 (bU idxP)).val = v p := by
    have h1 : (bPos idxP).val = v p := by
      simp only [bPos, Basis.reindex_apply]
      ext r s
      change (ePos.symm (Finsupp.single p (1 : F))).val r s = v p r s
      simp only [ePos, posWtSkewMatEquiv, LinearEquiv.coe_symm_mk, Submodule.coe_sum,
        Matrix.sum_apply]
      rw [Finset.sum_eq_single p]
      · simp [v]
      · intro t _ htp; simp [htp]
      · simp
    simp only [bU, Basis.map_apply, e1.apply_symm_apply, h1]
  have hrepr : bU.repr
      (adFlagUnipEquiv (hs.isFlagSplitting_oppFlag hQ)
        ⟨m.val⁻¹, (flagLevi_neg (Q := Q) (b := b) (wt := wt)).symm ▸
          (flagLevi b wt).inv_mem m.property⟩ (bU idxP)) idxQ =
      (Mᵀ * v p * M) q.val.1 q.val.2 := by
    have h1 : bU.repr
        (adFlagUnipEquiv (hs.isFlagSplitting_oppFlag hQ)
          ⟨m.val⁻¹, (flagLevi_neg (Q := Q) (b := b) (wt := wt)).symm ▸
            (flagLevi b wt).inv_mem m.property⟩ (bU idxP)) idxQ =
        (e1 (adFlagUnipEquiv (hs.isFlagSplitting_oppFlag hQ)
          ⟨m.val⁻¹, (flagLevi_neg (Q := Q) (b := b) (wt := wt)).symm ▸
            (flagLevi b wt).inv_mem m.property⟩ (bU idxP))).val q.val.1 q.val.2 := by
      simp [bU, bPos, ePos, posWtSkewMatEquiv, q]
    rw [h1, hconj_M, hbU_p]
  rw [LinearEquiv.coe_toLinearMap, hrepr]
  exact hentry_bound p q

/-- **Lower bound on `Ξ` in the dominant chamber `M_min^+`** (Waldspurger 2003, Lemme II.1.1,
p. 251; Beuzart-Plessis, Astérisque 418, Prop. 1.5.1(i), p. 24): for a minimal flag Levi datum
(`L.FW.IsFull`, `L.FV.IsFull`) and any `I : IwasawaPair ↥d.G` with `I.P = L.P`, there exists
`c > 0` such that `c · δ_{P_0}(m)^{1/2} ≤ I.xi m` for every `m ∈ M_min^+`. -/
theorem le_xi_of_mem_chamber (hW : L.FW.IsFull) (hV : L.FV.IsFull)
    (I : IwasawaPair ↥d.G) (hIP : I.P = L.P) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ↥L.M, L.InChamber m →
      c * Real.sqrt (I.delta ⟨(m : ↥d.G), hIP ▸ L.isLevi.le m.property⟩) ≤ I.xi (m : ↥d.G) := by
  obtain ⟨nW, bUW, BW, hBW, hboundW⟩ := exists_basis_oppFlagUnip_bound d.nondeg hW L.hsW
  obtain ⟨nV, bUV, BV, hBV, hboundV⟩ := exists_basis_oppFlagUnip_bound d.nondeg_QV hV L.hsV
  let eProd : (↥(flagUnipLie d.QW (L.hsW.oppFlag d.nondeg)) ×
      ↥(flagUnipLie d.QV (L.hsV.oppFlag d.nondeg_QV))) ≃ₗ[F]
      ↥(d.lieUnip L.opp.FW L.opp.FV) :=
    { toFun := fun p => ⟨(p.1.val, p.2.val), by
        rw [← d.unipLie_toSubmodule]; exact ⟨p.1.property, p.2.property⟩⟩
      invFun := fun X =>
        have hX : (X : d.ambient) ∈ d.unipLie L.opp.FW L.opp.FV := by
          rw [← LieSubalgebra.mem_toSubmodule, d.unipLie_toSubmodule]; exact X.property
        (⟨X.val.1, hX.1⟩, ⟨X.val.2, hX.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let n : ℕ := Fintype.card (Fin nW ⊕ Fin nV)
  let eIdx : (Fin nW ⊕ Fin nV) ≃ Fin n := Fintype.equivFin _
  let bU : Basis (Fin n) F ↥(d.lieUnip L.opp.FW L.opp.FV) :=
    ((bUW.prod bUV).map eProd).reindex eIdx
  set B : ℝ := max BW BV
  have hB : 0 < B := lt_of_lt_of_le hBW (le_max_left _ _)
  obtain ⟨c, hc, hxi⟩ := L.exists_sqrt_delta_le_xi_of_adOppUnip_le I hIP bU B
  refine ⟨c, hc, fun m hm => hxi m ?_⟩
  let mW : ↥(flagLevi (Q := d.QW) L.bW L.wtW) := ⟨d.fst m.val, m.property.1⟩
  let mV : ↥(flagLevi (Q := d.QV) L.bV L.wtV) := ⟨d.snd m.val, m.property.2⟩
  let mW_inv : ↥(flagLevi (Q := d.QW) L.bW (-L.wtW)) :=
    ⟨mW.val⁻¹, (flagLevi_neg (Q := d.QW) (b := L.bW) (wt := L.wtW)).symm ▸
      (flagLevi L.bW L.wtW).inv_mem mW.property⟩
  let mV_inv : ↥(flagLevi (Q := d.QV) L.bV (-L.wtV)) :=
    ⟨mV.val⁻¹, (flagLevi_neg (Q := d.QV) (b := L.bV) (wt := L.wtV)).symm ▸
      (flagLevi L.bV L.wtV).inv_mem mV.property⟩
  have hW_le := (hboundW mW hm.1).trans (le_max_left BW BV)
  have hV_le := (hboundV mV hm.2).trans (le_max_right BW BV)
  refine (basisOpNorm_le_iff hB.le).2 fun p => (basisNorm_le_iff hB.le).2 fun q => ?_
  cases hp : eIdx.symm p with
  | inl i =>
    have hbUp : bU p = eProd (bUW i, 0) := by
      rw [Basis.reindex_apply, hp, Basis.map_apply, Basis.prod_apply]; rfl
    have hact :
        L.opp.adUnipEquiv ⟨(m⁻¹ : ↥d.G), L.opp_M.symm ▸ L.M.inv_mem m.property⟩ (bU p) =
          eProd (adFlagUnipEquiv (L.hsW.isFlagSplitting_oppFlag d.nondeg) mW_inv (bUW i), 0) := by
      rw [hbUp]
      apply Subtype.ext; apply Prod.ext
      · rfl
      · change (((m⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient).2 * 0 *
            ((((m⁻¹ : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient).2 = 0
        simp
    rw [LinearEquiv.coe_toLinearMap, hact]
    cases hq : eIdx.symm q with
    | inl j =>
      have hrepr : bU.repr
          (eProd (adFlagUnipEquiv (L.hsW.isFlagSplitting_oppFlag d.nondeg) mW_inv (bUW i), 0)) q =
          bUW.repr (adFlagUnipEquiv (L.hsW.isFlagSplitting_oppFlag d.nondeg) mW_inv (bUW i)) j := by
        rw [Basis.repr_reindex_apply, hq, Basis.map_repr, LinearEquiv.trans_apply,
          LinearEquiv.symm_apply_apply, Basis.prod_repr_inl]
      rw [hrepr]
      exact ((norm_repr_le_basisNorm _ j).trans (basisNorm_apply_basis_le_basisOpNorm _ i)).trans
        hW_le
    | inr j =>
      have hrepr : bU.repr (eProd (adFlagUnipEquiv (L.hsW.isFlagSplitting_oppFlag d.nondeg)
          mW_inv (bUW i), 0)) q = 0 := by
        rw [Basis.repr_reindex_apply, hq, Basis.map_repr, LinearEquiv.trans_apply,
          LinearEquiv.symm_apply_apply, Basis.prod_repr_inr, map_zero, zero_apply]
      rw [hrepr, norm_zero]
      exact hB.le
  | inr i =>
    have hbUp : bU p = eProd (0, bUV i) := by
      rw [Basis.reindex_apply, hp, Basis.map_apply, Basis.prod_apply]; rfl
    have hact :
        L.opp.adUnipEquiv ⟨(m⁻¹ : ↥d.G), L.opp_M.symm ▸ L.M.inv_mem m.property⟩ (bU p) =
          eProd (0, adFlagUnipEquiv (L.hsV.isFlagSplitting_oppFlag d.nondeg_QV)
            mV_inv (bUV i)) := by
      rw [hbUp]
      apply Subtype.ext; apply Prod.ext
      · change (((m⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient).1 * 0 *
            ((((m⁻¹ : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient).1 = 0
        simp
      · rfl
    rw [LinearEquiv.coe_toLinearMap, hact]
    cases hq : eIdx.symm q with
    | inl j =>
      have hrepr : bU.repr (eProd (0, adFlagUnipEquiv (L.hsV.isFlagSplitting_oppFlag d.nondeg_QV)
          mV_inv (bUV i))) q = 0 := by
        rw [Basis.repr_reindex_apply, hq, Basis.map_repr, LinearEquiv.trans_apply,
          LinearEquiv.symm_apply_apply, Basis.prod_repr_inl, map_zero, zero_apply]
      rw [hrepr, norm_zero]
      exact hB.le
    | inr j =>
      have hrepr : bU.repr (eProd (0, adFlagUnipEquiv (L.hsV.isFlagSplitting_oppFlag d.nondeg_QV)
          mV_inv (bUV i))) q = bUV.repr (adFlagUnipEquiv
            (L.hsV.isFlagSplitting_oppFlag d.nondeg_QV) mV_inv (bUV i)) j := by
        rw [Basis.repr_reindex_apply, hq, Basis.map_repr, LinearEquiv.trans_apply,
          LinearEquiv.symm_apply_apply, Basis.prod_repr_inr]
      rw [hrepr]
      exact ((norm_repr_le_basisNorm _ j).trans (basisNorm_apply_basis_le_basisOpNorm _ i)).trans
        hV_le

end FlagLeviDatum

end GGPData

end GSpinGGP
