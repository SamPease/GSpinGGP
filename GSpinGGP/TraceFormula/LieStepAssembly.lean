/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieGermLift
import GSpinGGP.TraceFormula.LieTransfer
import GSpinGGP.TraceFormula.LieLimit
import GSpinGGP.TraceFormula.LieDecomp
import GSpinGGP.TraceFormula.MGeomGluing

/-!
# The Lie step of the limit `lim_{s→0⁺} m_{geom,s}(θ)` near `1`

Step (S2) of `tendsto_mGeomS_of_mem_QC_of_S1_S2` (Thesis Prop 12.1.1(i), BP Astérisque 418,
Prop 11.2.1, §11.2 pp. 244–246): the limit exists for quasi-characters supported in
`Ω = A_G(F)·exp(ω)`, `ω` a small descent neighbourhood of `0` in `𝔤⁰(F)`, granted the limit for
quasi-characters vanishing near `1`.

* `exists_nhds_isLieQuasiCharacter_liftLie`: for `θ` a quasi-character on `G(F)` (for `ψ`) and `ω`
  small, `θ_ω = liftLie ω θ` is a quasi-character on `𝔤⁰(F)` (for `ψ`).
* `exists_nhds_tendsto_mGeomLieS_of_transfer`: Thesis (12.1.12)–(12.1.13) (BP (11.2.16)–(11.2.17)),
  the hypothesis `hsmall` of `exists_tendsto_mGeomLieS_of_eqOn_zero_nhds`, from the group limit for
  quasi-characters vanishing near `1` and a transfer of Lie quasi-characters supported in `ω` to
  `G(F)` (`htransfer`).
* `S2_of_transfer_of_decomp_of_end`: the hypothesis (S2), from three statements taken as
  hypotheses: the transfer `htransfer`, BP Prop 4.6.1(i) on `𝔤⁰` (`hdecomp`, as in
  `exists_tendsto_mGeomLieS_of_germLie0_eq_zero`), and the end step Thesis (12.1.18)–(12.1.19)
  (BP (11.2.22)–(11.2.23)): the limit for every quasi-character on `𝔤⁰(F)` with support compact
  modulo conjugation, granted it for those whose regular germs at `0` vanish (`hend`).
* `exists_nhds_tendsto_mGeomLieS_of_vanishesNearOne`, `S2_of_decomp_of_end`: the same with
  `htransfer` discharged by `exists_nhds_transfer_lieQC` (`TraceFormula/LieTransfer.lean`).
* `S2_of_end`: the same with `hdecomp` discharged by `exists_decomp_lieZero`
  (`TraceFormula/LieDecomp.lean`, from `bp_prop_4_6_1_i`).
-/

noncomputable section

open MeasureTheory Filter Topology

open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F) (ψ : NontrivialAddChar F)

/-- **`θ_ω` is a quasi-character on `𝔤⁰(F)`** (Thesis Prop 12.1.1, BP Astérisque 418, Prop 11.2.1,
proof, p. 244): there is a neighbourhood `ω₀` of `0` such that for every descent neighbourhood
`ω ⊆ ω₀^{G(F)}`, every character `ψ` and every quasi-character `θ` on `G(F)` for `ψ`,
`θ_ω = liftLie ω θ` is a quasi-character on `𝔤⁰(F)` for `ψ`.

Invariance on `𝔤⁰_reg(F)`: `ω` is invariant, `e^{gYg⁻¹} = g e^Y g⁻¹`, and `e^Y` is regular for
`Y ∈ ω` regular (`exists_nhds_expA_mem_regularSet_of_conj`).  Expansions: at semisimple `X ∈ ω` by
`exists_nhds_forall_hasGermExpansionLie_liftLie`; at semisimple `X ∉ ω`, `θ_ω` vanishes near `X`
since `ω` is closed, so the zero expansion works. -/
theorem exists_nhds_isLieQuasiCharacter_liftLie :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ (ψ : NontrivialAddChar F) (θ : ↥d.G → ℂ), IsQuasiCharacter d.G d.lie d.bilin ψ θ →
        IsLieQuasiCharacter d.G d.lieZero d.bilin ψ (d.liftLie ω θ) := by
  classical
  obtain ⟨ω₁, hω₁, hexp⟩ := d.exists_nhds_forall_hasGermExpansionLie_liftLie
  obtain ⟨ω₂, hω₂, hreg⟩ := d.exists_nhds_expA_mem_regularSet_of_conj
  refine ⟨ω₁ ∩ ω₂, inter_mem hω₁ hω₂, fun ω Ω₀ hω hsmall ψ θ hθ => ⟨?_, fun X hXss => ?_⟩⟩
  · -- invariance on the regular set
    intro g hg Y Z hY hZ
    set g' : ↥d.G := ⟨g, hg⟩
    have hZY : Z = d.adLie0 g' Y := Subtype.ext (by rw [hZ, coe_adLie0])
    by_cases hYω : Y ∈ ω
    · have hZω : Z ∈ ω := hZY ▸ hω.adLie0_mem g' Y hYω
      obtain ⟨eh, heh⟩ := hω.exp_homeo
      set y : ↥d.G := ((eh ⟨Y, hYω⟩ : ↥Ω₀) : ↥d.G)
      have hy : ((y : d.ambientˣ) : d.ambient) = expA F ((Y : ↥d.lieZero) : d.ambient) :=
        heh ⟨Y, hYω⟩
      have hzy : (((g' * y * g'⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) =
          expA F ((Z : ↥d.lieZero) : d.ambient) := by
        rw [hZ, show g = ((g' : ↥d.G) : d.ambientˣ) from rfl, expA_conj_G, ← hy]
        simp
      have hyreg : y ∈ regularSet d.G d.lie := by
        obtain ⟨u, Y₁, hY₁, hYu⟩ := (hsmall.mono _ Set.inter_subset_right) Y hYω
        exact hreg _ (d.lieZero_le_lie Y.property) (d.isRegularSS_lieZero_iff.mp hY.2)
          ⟨u, Y₁, hY₁, hYu⟩ y hy
      rw [d.liftLie_eq θ hZω hzy, d.liftLie_eq θ hYω hy, hθ.1 g' y hyreg]
    · have hZω : Z ∉ ω := by rw [hZY, hω.adLie0_mem_iff]; exact hYω
      rw [d.liftLie_of_notMem θ hZω, d.liftLie_of_notMem θ hYω]
  · by_cases hXω : X ∈ ω
    · exact hexp ω Ω₀ hω (hsmall.mono _ Set.inter_subset_left) ψ θ hθ X hXω hXss
    · -- `θ_ω = 0` near `X`
      refine ⟨0, by simp, ?_⟩
      obtain ⟨t, ht, htω⟩ := isOpen_induced_iff.mp hω.isClosed.isOpen_compl
      have hXt : ((X : ↥d.lieZero) : d.ambient) ∈ t := by
        have : X ∈ Subtype.val ⁻¹' t := by rw [htω]; exact hXω
        exact this
      have hcont : Continuous fun Y : d.ambient => ((X : ↥d.lieZero) : d.ambient) + Y :=
        continuous_const.add continuous_id
      refine ⟨_, hcont.continuousAt.preimage_mem_nhds (by rw [add_zero]; exact ht.mem_nhds hXt),
        fun Y hY _ _ Z hZ => ?_⟩
      have hZω : Z ∉ ω := by
        have : Z ∈ Subtype.val ⁻¹' t := by
          change (Z : d.ambient) ∈ t
          rw [hZ]; exact hY
        rw [htω] at this
        exact this
      rw [d.liftLie_of_notMem θ hZω]
      simp

/-- **Thesis (12.1.12)–(12.1.13)** (BP (11.2.16)–(11.2.17), p. 244), in the form of the hypothesis
`hsmall` of `exists_tendsto_mGeomLieS_of_eqOn_zero_nhds`.  Assume the limit of `m_{geom,s}` exists
for quasi-characters vanishing near `1` (`Hnear`), and that Lie quasi-characters vanishing off `ω`
and near `0` come from quasi-characters on `G(F)` vanishing off `A_G(F)·Ω₀` and near `1`
(`htransfer`: `Θ(a e^X) = χ(a)⁻¹ θ'(X)`).  Then for `ω` small the limit of `m^Lie_{geom,s}(θ')`
exists for every such `θ'`: `m^Lie_{geom,s}(θ') = m_{geom,s}(Θ)`
(`exists_nhds_mGeomS_eq_mGeomLieS_liftLie_of_mem_QC`). -/
theorem exists_nhds_tendsto_mGeomLieS_of_transfer (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) (χ : CentralCharOn d)
    (Hnear : ∀ θ ∈ QC d χ, VanishesNearOne d θ →
      ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (htransfer : ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        (∀ X : ↥d.lieZero, X ∉ ω → IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
        (∃ U ∈ 𝓝 (0 : ↥d.lieZero), ∀ X ∈ U, IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
        ∃ Θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ (d.AG : Set ↥d.G) * Ω₀ → Θ g = 0) ∧
          (∀ X : ↥d.lieZero, IsRegularSS d.lieZero (X : d.ambient) → d.liftLie ω Θ X = θ' X) ∧
          VanishesNearOne d Θ) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        d.HasCompactSupportModConjLie θ' →
        (∀ X : ↥d.lieZero, X ∉ ω → IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
        (∃ U ∈ 𝓝 (0 : ↥d.lieZero), ∀ X ∈ U, IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
        ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  obtain ⟨ω₁, hω₁, hB⟩ := htransfer
  obtain ⟨ω₂, hω₂, hA3⟩ := d.exists_nhds_mGeomS_eq_mGeomLieS_liftLie_of_mem_QC ψ hW hV χ
  refine ⟨ω₁ ∩ ω₂, inter_mem hω₁ hω₂, fun ω Ω₀ hω hsm θ' hq _ hoff h0 => ?_⟩
  obtain ⟨Θ, hΘ, hΘoff, hΘeq, hΘ1⟩ := hB ω Ω₀ hω hsm.of_inter_left θ' hq hoff h0
  obtain ⟨L, hL⟩ := Hnear Θ hΘ hΘ1
  refine ⟨L, hL.congr fun s => ?_⟩
  rw [hA3 ω Ω₀ hω hsm.of_inter_right Θ hΘ hΘoff s]
  exact d.mGeomLieS_congr_regularSet ψ hΘeq s

/-- **Step (S2) of Thesis Prop 12.1.1(i)** (BP Astérisque 418, Prop 11.2.1, §11.2 pp. 244–246;
Thesis (12.1.10)–(12.1.19)): the hypothesis `S2` of `tendsto_mGeomS_of_mem_QC_of_S1_S2`, from three
statements taken as hypotheses for every datum with no hyperbolic plane:
* `htransfer`: Lie quasi-characters vanishing off a small descent neighbourhood `ω` and near `0`
  come from quasi-characters on `G(F)` vanishing off `A_G(F)·Ω₀` and near `1`, with the same values
  on `𝔤⁰_reg(F)` (as in `exists_nhds_tendsto_mGeomLieS_of_transfer`);
* `hdecomp`: BP Prop 4.6.1(i), p. 97–98, on `𝔤⁰` (as in
  `exists_tendsto_mGeomLieS_of_germLie0_eq_zero`);
* `hend`: the end step, Thesis (12.1.18)–(12.1.19) (BP (11.2.22)–(11.2.23)): the limit of
  `m^Lie_{geom,s}` exists for every quasi-character on `𝔤⁰(F)` with support compact modulo
  conjugation, granted it for those whose germs at `0` vanish on `Nil_reg(𝔤⁰)`.

Proof: take `Ω = A_G(F)·Ω₀` for a descent neighbourhood `ω` small for the steps below
(`exists_isLieDescentNbhd`).  For `θ ∈ QC(G(F), χ)` vanishing off `Ω`,
`m_{geom,s}(θ) = m^Lie_{geom,s}(θ_ω)` (Thesis (12.1.13),
`exists_nhds_mGeomS_eq_mGeomLieS_liftLie_of_mem_QC`), `θ_ω` is a quasi-character on `𝔤⁰(F)`
(`exists_nhds_isLieQuasiCharacter_liftLie`) with support compact modulo conjugation
(`IsLieDescentNbhd.hasCompactSupportModConjLie_liftLie`); its limit exists by `hend`, Thesis
(12.1.17) (`exists_tendsto_mGeomLieS_of_germLie0_eq_zero`), Thesis (12.1.14)
(`exists_tendsto_mGeomLieS_of_eqOn_zero_nhds`) and Thesis (12.1.12)–(12.1.13)
(`exists_nhds_tendsto_mGeomLieS_of_transfer`). -/
theorem S2_of_transfer_of_decomp_of_end
    (htransfer : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ χ : CentralCharOn d,
      ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
        d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
        ∀ θ' : ↥d.lieZero → ℂ,
          (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
          (∀ X : ↥d.lieZero, X ∉ ω → IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
          (∃ U ∈ 𝓝 (0 : ↥d.lieZero), ∀ X ∈ U, IsRegularSS d.lieZero (X : d.ambient) →
            θ' X = 0) →
          ∃ Θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ (d.AG : Set ↥d.G) * Ω₀ → Θ g = 0) ∧
            (∀ X : ↥d.lieZero, IsRegularSS d.lieZero (X : d.ambient) →
              d.liftLie ω Θ X = θ' X) ∧
            VanishesNearOne d Θ)
    (hdecomp : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ c : F, c ≠ 0 → absF c ≠ 1 → ∀ k : ℕ, 1 ≤ k → ∀ θ' : ↥d.lieZero → ℂ,
      (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
      d.HasCompactSupportModConjLie θ' →
      (∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
        d.germLie0 ψ θ' 0 O = 0) →
      ∃ θ₁ θ₂ : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ₁) ∧
        d.HasCompactSupportModConjLie θ₁ ∧
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ₂) ∧
        d.HasCompactSupportModConjLie θ₂ ∧
        (∀ X : ↥d.lieZero, IsRegularSS d.lieZero (X : d.ambient) →
          θ' X = ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ₁) X + θ₂ X) ∧
        ∃ U ∈ 𝓝 (0 : ↥d.lieZero), ∀ X ∈ U, IsRegularSS d.lieZero (X : d.ambient) → θ₂ X = 0)
    (hend : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      (∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        d.HasCompactSupportModConjLie θ' →
        (∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
          d.germLie0 ψ θ' 0 O = 0) →
        ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        d.HasCompactSupportModConjLie θ' →
        ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ χ : CentralCharOn d,
      (∀ θ ∈ QC d χ, VanishesNearOne d θ →
        ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
        ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  intro d hW hV χ Hnear
  obtain ⟨ω₁, hω₁, hA1⟩ := d.exists_nhds_isLieQuasiCharacter_liftLie
  obtain ⟨ω₂, hω₂, hA3⟩ := d.exists_nhds_mGeomS_eq_mGeomLieS_liftLie_of_mem_QC ψ hW hV χ
  obtain ⟨ω₃, hω₃, hC1⟩ :=
    d.exists_nhds_tendsto_mGeomLieS_of_transfer ψ hW hV χ Hnear (htransfer d hW hV χ)
  obtain ⟨ω, Ω₀, hω, hsm⟩ := d.exists_isLieDescentNbhd hW hV (inter_mem (inter_mem hω₁ hω₂) hω₃)
  have hs1 := hsm.of_inter_left.of_inter_left
  have hs2 := hsm.of_inter_left.of_inter_right
  have hs3 := hsm.of_inter_right
  refine ⟨(d.AG : Set ↥d.G) * Ω₀, hω.isInvariantClopen, hω.one_mem, fun θ hθ hvan => ?_⟩
  have hC3 := fun θ' => d.exists_tendsto_mGeomLieS_of_eqOn_zero_nhds ψ hW hV
    (hω.isOpen.mem_nhds hω.zero_mem) hω.adLie0_mem (hC1 ω Ω₀ hω hs3) (θ := θ')
  have hC4 := fun θ' => d.exists_tendsto_mGeomLieS_of_germLie0_eq_zero ψ hW hV
    (hdecomp d hW hV) (fun θ'' h1 h2 h3 => hC3 θ'' h1 h2 h3) (θ := θ')
  obtain ⟨L, hL⟩ := hend d hW hV (fun θ' h1 h2 h3 => hC4 θ' h1 h2 h3) (d.liftLie ω θ)
    (fun ψ' => hA1 ω Ω₀ hω hs1 ψ' θ (hθ.1 ψ'))
    (IsLieDescentNbhd.hasCompactSupportModConjLie_liftLie d hω θ)
  exact ⟨L, hL.congr fun s => (hA3 ω Ω₀ hω hs2 θ hθ hvan s).symm⟩

/-- **Thesis (12.1.12)–(12.1.13)** (BP (11.2.16)–(11.2.17), p. 244), unconditionally in the
transfer: from `exists_nhds_tendsto_mGeomLieS_of_transfer` and `exists_nhds_transfer_lieQC`. -/
theorem exists_nhds_tendsto_mGeomLieS_of_vanishesNearOne (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) (χ : CentralCharOn d)
    (Hnear : ∀ θ ∈ QC d χ, VanishesNearOne d θ →
      ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        d.HasCompactSupportModConjLie θ' →
        (∀ X : ↥d.lieZero, X ∉ ω → IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
        (∃ U ∈ 𝓝 (0 : ↥d.lieZero), ∀ X ∈ U, IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
        ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  d.exists_nhds_tendsto_mGeomLieS_of_transfer ψ hW hV χ Hnear (d.exists_nhds_transfer_lieQC χ)

/-- **Step (S2) of Thesis Prop 12.1.1(i)** (BP Astérisque 418, Prop 11.2.1, §11.2 pp. 244–246),
from BP Prop 4.6.1(i) on `𝔤⁰` (`hdecomp`) and the end step (`hend`), with the transfer discharged
by `exists_nhds_transfer_lieQC`. -/
theorem S2_of_decomp_of_end
    (hdecomp : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ c : F, c ≠ 0 → absF c ≠ 1 → ∀ k : ℕ, 1 ≤ k → ∀ θ' : ↥d.lieZero → ℂ,
      (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
      d.HasCompactSupportModConjLie θ' →
      (∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
        d.germLie0 ψ θ' 0 O = 0) →
      ∃ θ₁ θ₂ : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ₁) ∧
        d.HasCompactSupportModConjLie θ₁ ∧
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ₂) ∧
        d.HasCompactSupportModConjLie θ₂ ∧
        (∀ X : ↥d.lieZero, IsRegularSS d.lieZero (X : d.ambient) →
          θ' X = ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ₁) X + θ₂ X) ∧
        ∃ U ∈ 𝓝 (0 : ↥d.lieZero), ∀ X ∈ U, IsRegularSS d.lieZero (X : d.ambient) → θ₂ X = 0)
    (hend : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      (∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        d.HasCompactSupportModConjLie θ' →
        (∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
          d.germLie0 ψ θ' 0 O = 0) →
        ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        d.HasCompactSupportModConjLie θ' →
        ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ χ : CentralCharOn d,
      (∀ θ ∈ QC d χ, VanishesNearOne d θ →
        ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
        ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  S2_of_transfer_of_decomp_of_end ψ (fun d _ _ χ => d.exists_nhds_transfer_lieQC χ) hdecomp hend

/-- **Step (S2) of Thesis Prop 12.1.1(i)** (BP Astérisque 418, Prop 11.2.1, §11.2 pp. 244–246),
from the end step (`hend`) alone, with both the transfer (`exists_nhds_transfer_lieQC`) and the
scaling decomposition on `𝔤⁰` (`exists_decomp_lieZero`, from `bp_prop_4_6_1_i`) discharged. -/
theorem S2_of_end
    (hend : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      (∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        d.HasCompactSupportModConjLie θ' →
        (∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
          d.germLie0 ψ θ' 0 O = 0) →
        ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        d.HasCompactSupportModConjLie θ' →
        ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ χ : CentralCharOn d,
      (∀ θ ∈ QC d χ, VanishesNearOne d θ →
        ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
        ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  S2_of_decomp_of_end ψ (fun d _ _ _ hc habs _ hk _ hθ' hsupp h0 =>
    d.exists_decomp_lieZero ψ hc habs hk (hθ' ψ) hsupp h0) hend

end GGPData

end GSpinGGP
