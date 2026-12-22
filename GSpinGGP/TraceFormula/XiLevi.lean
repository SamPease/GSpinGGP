/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviModulus
import GSpinGGP.TraceFormula.XiG
import GSpinGGP.Foundations.OrbitChart
import GSpinGGP.GGP.Contraction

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
  p. 253; Beuzart-Plessis, Prop. 1.5.1(iii), p. 25).
* `GGPData.FlagLeviDatum.logNorm_mul_equiv`, `GGPData.FlagLeviDatum.logNorm_unip_mul_equiv`:
  `σ_G(m u) ≍ max(σ_G(m), σ_G(u))` on `L.M × L.U` (Waldspurger 2003, Lemme II.3.1, p. 255).
* `GGPData.FlagLeviDatum.exists_sqrt_delta_le_xi_of_adOppUnip_le`,
  `GGPData.FlagLeviDatum.le_xi_of_mem_chamber`: lower bound `c δ_0(m)^{1/2} ≤ Ξ^G(m)` on the
  dominant chamber `M_0^+` (Waldspurger 2003, Lemme II.1.1, p. 251; Beuzart-Plessis,
  Prop. 1.5.1(i), p. 24).
-/

noncomputable section

open MeasureTheory Topology Module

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
  sorry

/-- **Right translates of `Ξ` on a compact set** (Waldspurger 2003, Lemme II.1.2, p. 251): for
every compact `S ⊆ G`, there exists `C > 0` with `Ξ(g s) ≤ C Ξ(g)` for all `g ∈ G` and `s ∈ S`. -/
theorem exists_xi_mul_le {S : Set G} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, ∀ s ∈ S, I.xi (g * s) ≤ C * I.xi g := by
  sorry

/-- **Two-sided translates of `Ξ` on compact sets** (Waldspurger 2003, Lemme II.1.2, p. 251): on a
unimodular group, for compact `S₁, S₂ ⊆ G` there exists `C > 0` with `Ξ(s₁ g s₂) ≤ C Ξ(g)`. -/
theorem exists_xi_mul_mul_le [T2Space G] [SecondCountableTopology G]
    [(Measure.haar : Measure G).IsMulRightInvariant] {S₁ S₂ : Set G} (hS₁ : IsCompact S₁)
    (hS₂ : IsCompact S₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, I.xi (s₁ * g * s₂) ≤ C * I.xi g := by
  sorry

end IwasawaPair

/-! ## 2. Parabolic estimates in `G = GSpin(W) × GSpin(V)` -/

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace FlagLeviDatum

variable (L : d.FlagLeviDatum)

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
  sorry

/-- **Induction in stages for `Ξ^G`, exact form** (Waldspurger 2003, Lemme II.1.6, p. 253;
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
  sorry

/-- **Induction in stages for `Ξ^G`, upper-bound form for an arbitrary Levi Iwasawa pair `IM'`**:
with `I, IM` compatible as in `xi_eq_integral_K` and any `IM' : IwasawaPair ↥L.M` having
`IM'.P = I.P.subgroupOf L.M`, there exists `C > 0` with
`I.xi g ≤ C · (μ_K(K)⁻¹ ∫_K δ_{L.P}(mP(k g))^{1/2} IM'.xi(mP(k g)) dk)` for all `g : ↥d.G`. -/
theorem xi_le_integral_K {FW0 : IsotropicFlag d.QW} {FV0 : IsotropicFlag d.QV}
    (hW0 : FW0.IsFull) (hV0 : FV0.IsFull) (hP0 : d.whittB FW0 FV0 ≤ L.P)
    (I : IwasawaPair ↥d.G) (hIP : I.P = d.whittB FW0 FV0)
    (IM : IwasawaPair ↥L.M) (hIMP : IM.P = I.P.subgroupOf L.M) (hIMK : IM.K = I.K.subgroupOf L.M)
    (IM' : IwasawaPair ↥L.M) (hIMP' : IM'.P = I.P.subgroupOf L.M)
    (mP : ↥d.G → ↥L.M) (hmP : ∀ g : ↥d.G, ∃ u ∈ L.U, ∃ k ∈ I.K, g = (mP g : ↥d.G) * u * k) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ↥d.G,
      I.xi g ≤ C * (((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ *
        ∫ k : ↥I.K,
          Real.sqrt (Measure.modularCharacter
            (⟨(mP ((k : ↥d.G) * g) : ↥d.G), L.isLevi.le (mP _).property⟩ : ↥L.P) : ℝ) *
          IM'.xi (mP ((k : ↥d.G) * g)) ∂Measure.haar) := by
  sorry

/-- **Log-norm equivalence on `M · U`** (Waldspurger 2003, Lemme II.3.1, p. 255):
`σ_G(m u) ≍ max(σ_G(m), σ_G(u))` uniformly for `m ∈ L.M` and `u ∈ L.U`. -/
theorem logNorm_mul_equiv :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m ∈ L.M, ∀ u ∈ L.U,
      c * max (d.logNormG m) (d.logNormG u) ≤ d.logNormG (m * u) ∧
        d.logNormG (m * u) ≤ C * max (d.logNormG m) (d.logNormG u) := by
  sorry

/-- **Log-norm equivalence on `U · M`** (inversion of `logNorm_mul_equiv`):
`σ_G(u m) ≍ max(σ_G(m), σ_G(u))` uniformly for `m ∈ L.M` and `u ∈ L.U`. -/
theorem logNorm_unip_mul_equiv :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m ∈ L.M, ∀ u ∈ L.U,
      c * max (d.logNormG m) (d.logNormG u) ≤ d.logNormG (u * m) ∧
        d.logNormG (u * m) ≤ C * max (d.logNormG m) (d.logNormG u) := by
  sorry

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
  sorry

/-- The dominant chamber `M_min^+ = {m ∈ M_min(F) : |α(m)| ≤ 1 ∀ α ∈ R(A_0, P_0)}` on one factor
(Waldspurger 2003, §I.1, p. 240; Beuzart-Plessis, Astérisque 418, Prop. 1.5.1(i), p. 24),
expressed in terms of the positive-weight determinant characters `wtDet`: for `1 ≤ v < u ≤ len`,
`‖χ_u(m)‖ ≤ ‖χ_v(m)‖` and `‖χ_u(m)‖ ‖χ_v(m)‖ ≤ 1`, and if the weight-`0` space is nonzero,
`‖χ_u(m)‖ ≤ 1` for all `1 ≤ u ≤ len`. -/
def InFactorChamber {V : Type*} [AddCommGroup V] [Module F V] {Q : QuadraticForm F V}
    {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ}
    (_hs : IsFlagSplitting Fl b wt) (m : ↥(flagLevi (Q := Q) b wt)) : Prop :=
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
  InFactorChamber L.hsW ⟨d.fst m.val, m.property.1⟩ ∧
    InFactorChamber L.hsV ⟨d.snd m.val, m.property.2⟩

/-- **Lower bound on `Ξ` in the dominant chamber `M_min^+`** (Waldspurger 2003, Lemme II.1.1,
p. 251; Beuzart-Plessis, Astérisque 418, Prop. 1.5.1(i), p. 24): for a minimal flag Levi datum
(`L.FW.IsFull`, `L.FV.IsFull`) and any `I : IwasawaPair ↥d.G` with `I.P = L.P`, there exists
`c > 0` such that `c · δ_{P_0}(m)^{1/2} ≤ I.xi m` for every `m ∈ M_min^+`. -/
theorem le_xi_of_mem_chamber (hW : L.FW.IsFull) (hV : L.FV.IsFull)
    (I : IwasawaPair ↥d.G) (hIP : I.P = L.P) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ↥L.M, L.InChamber m →
      c * Real.sqrt (I.delta ⟨(m : ↥d.G), hIP ▸ L.isLevi.le m.property⟩) ≤ I.xi (m : ↥d.G) := by
  sorry

end FlagLeviDatum

end GGPData

end GSpinGGP
