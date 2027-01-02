/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.Common
import GSpinGGP.Sanity.AxiomRedTeam.HarishChandra
import GSpinGGP.Sanity.AxiomRedTeam.Luo
import GSpinGGP.Sanity.AxiomRedTeam.Galois
import GSpinGGP.Sanity.AxiomRedTeam.Measure
import GSpinGGP.Sanity.AxiomRedTeam.WholeSystem
import GSpinGGP.Sanity.AxiomRedTeam.Tits
import GSpinGGP.Sanity.AxiomRedTeam.BPQuasiCharacter
import GSpinGGP.Sanity.AxiomRedTeam.BPQuasiCharacterLie
import GSpinGGP.Sanity.AxiomRedTeam.BPQuasiCharacterDecomp
import GSpinGGP.Sanity.AxiomRedTeam.BPQuasiCharacterDecompSl2
import GSpinGGP.Sanity.AxiomRedTeam.BPJHatQuasiCharacter
import GSpinGGP.Sanity.AxiomRedTeam.BPRegNilVanish
import GSpinGGP.Sanity.AxiomRedTeam.WaldspurgerXi
import GSpinGGP.Sanity.AxiomRedTeam.HarishChandraXi
import GSpinGGP.Sanity.AxiomRedTeam.SmoothRepresentations
import GSpinGGP.Sanity.AxiomRedTeam.SmoothRepresentationsLevi
import GSpinGGP.Sanity.AxiomRedTeam.WaldspurgerLie
import GSpinGGP.Sanity.AxiomRedTeam.WaldspurgerLieLocInt
import GSpinGGP.Sanity.AxiomRedTeam.WeylIntegration
import GSpinGGP.Sanity.AxiomRedTeam.BPThetaF
import GSpinGGP.Sanity.AxiomRedTeam.SpecialKIwasawa
import GSpinGGP.Sanity.AxiomRedTeam.ParabolicInductionFiniteLength
import GSpinGGP.Sanity.AxiomRedTeam.HarishChandraLevi
import GSpinGGP.Sanity.AxiomRedTeam.OrbitMeasure
import GSpinGGP.Sanity.AxiomRedTeam.InducedOrbit
import GSpinGGP.Sanity.AxiomRedTeam.TxHarmonic
import GSpinGGP.Sanity.AxiomRedTeam.TxUnimodular
import GSpinGGP.Sanity.AxiomRedTeam.GxLift
import GSpinGGP.Sanity.AxiomRedTeam.ScuspLift
import GSpinGGP.Sanity.AxiomRedTeam.ScuspLiftExamples
import GSpinGGP.Sanity.AxiomRedTeam.ScuspLiftRegular
import GSpinGGP.Sanity.AxiomRedTeam.InducedCharacter
import GSpinGGP.Sanity.AxiomRedTeam.RodierGLPart
import GSpinGGP.Sanity.AxiomRedTeam.GLWhittaker
import GSpinGGP.Sanity.AxiomRedTeam.Localization
import GSpinGGP.Sanity.AxiomRedTeam.Cartan
import GSpinGGP.Sanity.AxiomRedTeam.UnipotentXi
import GSpinGGP.Sanity.AxiomRedTeam.SquareIntegrableInduction
import GSpinGGP.Sanity.AxiomRedTeam.Plancherel
import GSpinGGP.Sanity.AxiomRedTeam.WavePacket
import GSpinGGP.Sanity.AxiomRedTeam.GLParabolicInduction

/-!
# Checks of the literature axioms on small instances

A Lean axiom can be inconsistent, or say something other than its source, without any proof
failing.  The files imported here test each axiom of `GSpinGGP/Literature/` in one of three ways:

* **(V) verified**: an instance where the hypotheses hold and the conclusion is proved without the
  axiom;
* **(P) pinned**: the object the axiom provides is shown to equal an independently computed one;
* **(C) consistency**: the axiom's own instance, or two axioms together, agree with a computation
  done without them.

Most instances live on the toy datum `toyD` (`W = 0`, `V` a line, `G ≅ F^× × F^×`; see
`Sanity/Witnesses.lean`), so nonabelian groups, nonzero nilpotent orbits, proper parabolics and
nontrivial tori are **not** exercised.  No check depends on `sorry`.  A (V) check does not use
the axiom it tests.  `local_ggp` does not import this file.

* `hc_regular_open_dense_conull`: V at `toyD` (`toyD_hc_regular_check`, `D^G ≡ 1`). Not covered:
  `G_reg ≠ G`.
* `hc_character_exists_admissible`: V at `toyD`, `ρ = 1^∞`
  (`toyD_hc_character_exists_admissible_check`), hypotheses hold (`toyD_smoothRep_trivial_irr_adm`).
  Not covered: `ρ ≠ 1`. The unitary form `hc_character_exists` (a theorem): V
  (`toyD_hc_character_exists_check`).
* `hc_character_isQuasiCharacter_admissible`: V at `toyD`, `ρ = 1^∞`
  (`toyD_hc_isQuasiCharacter_admissible_check`). Not covered: nonzero orbits.
* `panYan_mult_le_one`: V at `toyD`, `ρ₀ = ρ = 1` (`toyD_panYan_check`). Not covered: `ρ ≠ 1`. The
  unitary form `emoryTakeda_mult_le_one` (a theorem): V, sharp (`toyD_mult_eq_one_check`); C
  (`toyD_mult_trivialRep`).
* `cartier_smoothVectors_dense_admissible`: V at `toyD`, `π = 1` (`toyD_cartier_check`). Not
  covered: infinite-dimensional `π`.
* `cartier_admissible_leviQuot` (`AxiomRedTeam/SmoothRepresentationsLevi.lean`): C, at empty flags
  it is equivalent to the admissibility half of `cartier_smoothVectors_dense_admissible`
  (`cartier_admissible_emptyFlag_of_old`, `cartier_old_admissible_of_new`); V for every
  finite-dimensional `π` on every Levi quotient (`isAdmissible_smoothRep_of_finiteDimensional`),
  at `toyD` for `π = 1` (`toyD_cartier_levi_check`) and at `hypVData`, a commutative Levi quotient,
  for `π = 1` (`hypV_cartier_levi_check`). Not covered: infinite-dimensional `π`.
* `casselman_isFiniteLength_smoothInd` (`AxiomRedTeam/ParabolicInductionFiniteLength.lean`): C, the
  printed form (admissible of finite length) implies the axiom's statement (`of_printForm`); its
  hypotheses hold without any axiom at `toyD`, empty flags, `σ = 1` (`toyD_hypotheses_check`), so it
  is not vacuous; V for every finite-dimensional `σ` at `P = G`, in particular there
  (`isFiniteLength_smoothInd_of_top`, `toyD_conclusion_axiomFree`); joint consequences with
  `smoothIndEquivParInd` and `isAdmissible_parInd`, derived under `IsTempIndData` (not inhabited in
  `Sanity/`, so an argument, not a check), are true statements. C and V also for a compact `K`
  that is not open (`emptyFlagBotData`, `not_isOpen_bot_G`, `toyD_botK_check`,
  `toyD_botK_conclusion`); `smoothInd` does not depend on `K` (`rfl`). Not covered: proper
  parabolics, infinite-dimensional `σ`.
* `hc_character_exists_admissible_levi`, `hc_character_isQuasiCharacter_admissible_levi`,
  `germ_unique_levi` (`AxiomRedTeam/HarishChandraLevi.lean`): C at empty flags (`M = G`), where the
  three instances are proved from `hc_character_exists_admissible`,
  `hc_character_isQuasiCharacter_admissible` and `germ_unique`
  (`hc_character_exists_admissible_levi_of_len_eq_zero`,
  `hc_character_isQuasiCharacter_admissible_levi_of_len_eq_zero`,
  `germ_unique_levi_of_len_eq_zero`);
  hypotheses satisfiable on every datum for the trivial representation, and the nondegeneracy
  hypothesis at empty flags (`nondegenerate_of_len_eq_zero`); θ = 0 has zero germs on `M(F)`
  (`germ_levi_zero`). Not covered: proper Levi subgroups, nonzero nilpotent orbits.
* `waldspurger_regular_isInducedFrom` (`AxiomRedTeam/InducedOrbit.lean`): V at empty flags (`M = G`)
  on any datum, every `y` and regular `O` (`check_empty_flags`); V, hypotheses satisfiable, at
  `toyD` over `ℚ_[2]` (`check_toyD_q2`) and at `hypVData` with a nonempty flag, but `𝔲 = 0` (`GSpin`
  of a hyperbolic plane is a torus) (`check_hypVData`); V on `gl2Data` with the proper torus Levi
  `gl2Levi`, `y = 1`, a nonzero regular orbit induced through the open set `{0}ᶜ`
  (`check_gl2Data_properLevi`), and at a non-central semisimple `y` (`check_gl2Data_noncentral_ss`);
  the module topology is not discrete (`ambient_not_discrete`); no regular orbit when `W` is not
  quasi-split (`check_non_quasiSplit_nilReg_empty`); automation probe (`automation_probe`). Not
  covered in Lean: the second conjunct with a nonzero `𝔪`-part (every check with `𝔲_y ≠ 0` has
  abelian `𝔪`), several rational regular orbits of `𝔤_y` over one of `𝔪_y` (split `GSpin(4)`),
  non-central `y` with `𝔲_y ≠ 0`; these are checked by hand (see the file header).
* `flath_tensor_decomposition`: V for the trivial representation of any product
  (`flath_trivial_check`). Not covered: nontrivial representations.
* `germ_unique`: V at `toyD`, every `θ` (`toyD_germ_unique`), nonvacuous; consequences on any datum
  (`false_of_orbitMeasure_eq`, `germ_unique_forces_jHat_ne_zero`). Not covered: several orbits.
* `hc_exists_isOrbitMeasure_isJHat` (`AxiomRedTeam/OrbitMeasure.lean`): V for the zero orbit on
  any datum (`exists_isOrbitMeasure_isJHat_zeroOrbit`) and for every orbit at `toyD`
  (`toyD_exists_isOrbitMeasure_isJHat`), with P, the supplied measure there is `δ_0`
  (`toyD_hc_exists_isOrbitMeasure_isJHat_pinned`); C, on regular orbits it follows from
  `germ_unique` (`exists_isOrbitMeasure_isJHat_of_mem_nilReg_germ_unique`); P, `orbitMeasure` and
  `jHat` satisfy their defining predicates (`isOrbitMeasure_orbitMeasure`, `isJHat_jHat`). Not
  covered: nonzero non-regular orbits.
* `rodier_germ_one`: V at `toyD`, `π = 1` (`toyD_rodier_trivialRep`); C
  (`toyD_charG_trivialRep_one`). Not covered: `π` without models.
* `waldspurger_goodNbhd`: C, smoke tests (`toyD_goodNbhd_smoke`, and `toyD_goodNbhd_exp_clopen`
  for the clause "`exp(ω)` open and closed in `Z_G(x)(F)`"). Not covered: the
  exponential-homeomorphism clause.
* `germLie_unique_SO` (`AxiomRedTeam/Luo.lean`): V on the smallest Luo datum, every `θ`
  (`L0_germLie_unique`), nonvacuous (`L0_hasGermExpansionLie`); the hypothesis `X ∈ 𝔤` is needed
  (`L0_germLie_unique_needs_mem_lie`); consequences on any Luo datum
  (`false_of_orbitMeasure_eq_lie`, `germLie_unique_SO_forces_jHat_ne_zero`). Also checks
  normalization agreement of `distribJLie`, `orbitalPairing`, `mGeomLieS` on the smallest Luo datum
  (`luo_conclusion_L0`; `luo_lie_geomExpansion_SO` is now a theorem in
  `TraceFormula/LuoExpansion.lean`). Not covered: several orbits.
* `waldspurger2010_thm_7_9`: C, junk values: `I_N` vanishes for `f = 0` or `θ = 0`, so
  the axiom forces `I(θ, τ) = 0` there (`Igeom_eq_zero_of_f_zero`, nonvacuous:
  `isVeryCuspidal_zero`, `isThetaFW1_zero`; `Igeom_zero_left`). Not covered: a
  constructed `W1Input` (special lattices, measures) with both sides computed.
* `waldspurger2010_lemme_6_1_exists_thetaF` (`AxiomRedTeam/WaldspurgerLie.lean`): V on the
  smallest Luo datum, every `μG` and `f` (`exists_thetaF_conclusion_L0`), hypotheses satisfiable
  (`L0_nondeg_QV`, `L0_not_isHypPlane_QV`, `w1_isVeryCuspidal`); P, the axiom's `τ` has
  `τ(0) = μ_G(G) f(0)` (`exists_thetaF_pinned_L0`); C with `waldspurger2010_thm_7_9` at the
  smallest Luo datum (`exists_thetaF_with_thm_7_9_L0`) and for `f = 0` on any Luo datum
  (`exists_thetaF_zero`); V for `dim V = 2`, every `μG` and test function `f`, witness
  `τ = μ_G(G) f`, given a self-dual measure on `so(V)` (`exists_thetaF_conclusion_aniso2`).
  Not covered: `dim V ≥ 3`.
* `waldspurger2010_7_9_locallyIntegrable` (`AxiomRedTeam/WaldspurgerLieLocInt.lean`): V when
  `𝔱(F)` is a point, every integrand (`locallyIntegrable_of_subsingleton_lieTorusW`), including
  every `T` when `W` is a hyperbolic plane (`locallyIntegrable_of_isHypPlane_W`) and at the
  smallest Luo datum (`locallyIntegrable_L0`); V for `f = 0` and every `τ` representing the zero
  pairing, and for every `θ` vanishing on `so(W)_reg(F)`, neither `W` nor `V` a hyperbolic plane
  (`locallyIntegrable_geomIntegrand_f_zero`, `locallyIntegrable_geomIntegrand_theta_junk`,
  `locallyIntegrable_geomIntegrand_theta_zero`); C with `waldspurger2010_lemme_6_1_exists_thetaF`
  and `waldspurger2010_thm_7_9` at the smallest Luo datum (`locallyIntegrable_with_thm_7_9_L0`);
  automation probes, shown live, on an arbitrary Luo datum and at the smallest one with all three
  axioms (`automation_probe_locallyIntegrable`, `automation_probe_locallyIntegrable_L0`).
  Not covered: a nonzero torus with nonzero `θ` and `f`.
* `jantzen_finrank_soCentMat_ge`, now a theorem (`Foundations/SoCentralizerRank.lean`): elementary
  proof for `n = 3` (`jantzen_ge_three`).
* `jantzen_regularNil_partition`, now a theorem (`GGP/SoRegularNilpotent.lean`): elementary
  proof for `n = 3`, `Φ` antidiagonal (`jantzen_partition_three`); sanity check at `n = 4`
  (`partition_four_via_theorems`).
* `finite_H1_torusBar`: V for central `x` and `dim W = 0` (`finite_H1_torusBar_central`,
  `finite_H1_dim_zero`). Not covered: nontrivial tori.
* `finite_H1_normalizerBar`: V for `dim W = 0` (`finite_H1_dim_zero`). Not covered: `dim W > 0`.
* `exists_rel_torusBar_of_fixerBar`: V for central `x` (`exists_rel_central`). Not covered:
  noncentral `x`.
* `tits_iwasawa`: V for anisotropic `W`, `V` (`tits_iwasawa_check_of_wittIndex_zero`), at `toyD`
  (`toyD_tits_iwasawa_check`); V for `V` a hyperbolic plane (`tits_iwasawa_check_of_isHypPlane_V`),
  at `hypVData` with a nonempty full flag (`hypVData_tits_iwasawa_check`). Not covered: proper
  `P₀`.
* `exists_iwasawaPair_xi_sq_integrable`: V at `toyD` (`toyD_exists_iwasawaPair_xi_sq_integrable`;
  hypotheses `toyD_xi_sq_integrable_hyps`): `Ξ ≡ 1` and `σ^{-4}` integrable by polynomial growth of
  `F^× × F^×`. Not covered: nonabelian `G`, proper `P₀`.
* `exists_iwasawaPair_xi_le_sqrt_rho`, `exists_iwasawaPair_integral_oppU_xi_le`
  (`AxiomRedTeam/HarishChandraXi.lean`): for Axiom 1, V at `toyD`
  (`toyD_exists_iwasawaPair_xi_le_sqrt_rho`, `C = 1`, `D = 0`) and on any anisotropic datum
  (`exists_iwasawaPair_xi_le_sqrt_rho_of_anisotropic`), both axiom-free; `I.xi g ≤ 1` on unimodular
  `G` (`xi_le_one_check`) and transfer across `(J, b')` with `J.P = I.P`
  (`xi_le_sqrt_rho_transfer_check`), both axiom-free;
  non-vacuity at `gl2Data` with proper Borel `gl2Levi.P` (`gl2_xi_le_sqrt_rho_hyps`, axiom-free).
  For Axiom 2, V for `L.M = ⊤` on any datum (`exists_iwasawaPair_integral_oppU_xi_le_of_M_eq_top`,
  `D' = D`, `C = 1`) and at `toyD` (`toyD_exists_iwasawaPair_integral_oppU_xi_le`), both axiom-free;
  non-vacuity at `gl2Data` with `hP0 = le_rfl` and `gl2Levi.opp.U ≠ ⊥`
  (`gl2_integral_oppU_hyps_and_oppU_ne_bot`, axiom-free); existence of Axiom 2's Levi Iwasawa
  pair `IM` for every `(d, L, hP0)` (`exists_iwasawaPair_levi_check`, from
  `FlagLeviDatum.exists_iwasawaPair_of_le`, using `tits_iwasawa_specialStab`). C: one witness at
  `toyD` satisfies all three `Ξ` axioms simultaneously (`toyD_joint_all_three_xi_axioms`,
  axiom-free). The `GL₂` opposite-unipotent integral (sign of `δ_P(m)^{-1/2}` and convergence
  threshold `D' ≥ max(3, D + 2)`) is verified by hand, not in Lean. Not covered in Lean:
  non-constant `Ξ`, non-trivial `δ_P`, and non-compact `Ū` in the conclusions.
* `kottwitz_nilpotent_sq_smul`: V for `N = 0` and on `toyData` (`kottwitz_sq_smul_toy`). Not
  covered: `N ≠ 0`.
* `exists_isSelfDual`, now a theorem (`Foundations/SelfDualExists.lean`): hypothesis needed
  (`not_isSelfDual_zero`); its measure on the zero space is `δ_0`.
* `weil_quotient_radon`, now a theorem (`Foundations/WeilQuotient.lean`): its measure for `S = Γ` is
  the point mass (`weil_id_eq`), scaling (`weil_id_two`).
* `integral_eq_mul_integral_compact_integral`, now a theorem (`Foundations/OpenProductHaar.lean`):
  its hypotheses hold for the circle, `P = 1`, `K = G`.
* `bp_sqrt_weylDisc_mul_locallyBounded`: V at `toyD`, every quasi-character
  (`toyD_locallyBounded`); nonvacuous for `θ = 1`. Not covered: nonzero nilpotent orbits.
* `bp_sqrt_weylDiscLie_mul_locallyBounded` (`AxiomRedTeam/BPQuasiCharacterLie.lean`): V at `toyD`,
  every function (`toyD_lie_locallyBounded`, `𝔤⁰ = 0`, `D^G ≡ 1`); non-vacuity for `θ = 0` on every
  datum (`IsLieQuasiCharacter.zero`) and `θ = 1` at `toyD` (`toyD_isLieQuasiCharacter_one`);
  restriction to `𝔤⁰_reg` needed (off `𝔤⁰_reg` junk values are unconstrained). Not covered:
  `𝔤⁰ ≠ 0`, nonzero nilpotent orbits.
* `bp_prop_4_6_1_i` (`AxiomRedTeam/BPQuasiCharacterDecomp.lean`): V for `θ = 0` on every datum
  (`zero_decomp_check`, axiom-free) and at `toyD` for every `θ` satisfying the hypotheses
  (`toyD_decomp_check`), with a nontrivial `θ ≠ 0` satisfying all hypotheses
  (`toyD_exists_nontrivial_hyps`); necessity of `h0` for every `k ≥ 1`
  (`toyD_not_decomp_of_germ_ne_zero`); `|c| ≠ 1` conditionally on `θ₁` being constant near `0`
  (`iterate_lieScale_sub_eq_zero_near_zero_of_absF_eq_one`); junk values off `𝔤_reg`
  (`hasCompactSupportModConj_congr_regularSet`, `iterate_lieScale_sub_congr_regularSet`); C for
  `exists_decomp_lieZero` at `toyD` (`toyD_lieZero_decomp_check`), plus a type-check (not a
  consistency check) of its joint use with `bp_sqrt_weylDiscLie_mul_locallyBounded`. The factor
  `|c|^{−δ/2}` when `δ > 0`: `δ > 0` for noncommutative `𝔤` (`lieDelta_pos_of_not_comm`),
  `(M_c − 1)^k` of a function constant near `0` (`iterate_lieScale_sub_const_near_zero`),
  `|c|^{−δ/2} ≠ 1` (`absF_rpow_neg_lieDelta_ne_one`); and on the `𝔰𝔩₂` model
  (`AxiomRedTeam/BPQuasiCharacterDecompSl2.lean`) `lieDelta 𝔰𝔩₂ = 2` and `M_c` fixes `ĵ(O_reg, ·)`
  on the split torus (`lieScale_jHat_regOrbit_split`). Not covered: a nonabelian `GGPData`,
  nontrivial non-regular nilpotent orbits.
* `bp_prop_4_1_1_i_jHat` (`AxiomRedTeam/BPJHatQuasiCharacter.lean`): V for `zeroOrbit` on every
  datum (`isLieQuasiCharacter_jHat_zeroOrbit_check`), and at
  `toyD` for every nilpotent orbit (`toyD_bp_prop_4_1_1_i_jHat_check`, `toyD_jHatQC_check`);
  junk values when no `IsJHat` exists (`isLieQuasiCharacter_jHat_of_not_exists`); V on the
  nonabelian `𝔰𝔩₂` model for the nonzero regular nilpotent orbit `regOrbit`
  (`jHat_conj_eq_of_isOrbitMeasure`, `sl2_jHat_regOrbit_locallyConstant`,
  `sl2_isLieQuasiCharacter_jHat_regOrbit`, proved without `bp_prop_4_1_1_i_jHat` or
  `hc_exists_isOrbitMeasure_isJHat`); type-checks of `GGPData.jHatQC` with
  `GGPData.end_step_of_jHat` and `bp_sqrt_weylDiscLie_mul_locallyBounded`. Not covered on a
  `GGPData`: nonzero non-regular nilpotent orbits.
* `bp_eq_3_4_6_gspin` (`AxiomRedTeam/BPRegNilVanish.lean`): V for `f = 0` on every split odd space
  (`bp_eq_3_4_6_gspin_zero_check`, axiom-free), in dimension `1` (`bp_eq_3_4_6_gspin_dim_one_check`,
  where `splitCartanGSpin Q w 0 = gspin Q` forces `f = 0`), for empty `NilReg` on `soSub Q`
  (`sum_regNil_soSub_empty_check`), and for junk `orbitMeasure = 0`
  (`bp_eq_3_4_6_gspin_junk_zero_measure`); non-vacuity in dimension `3` (`splitOddForm 1 1`) with
  a nonzero test function supported around an explicit regular elliptic element
  (`splitOdd3_exists_nontrivial_hyps`) and nonempty `NilReg` (`splitOdd3_nilReg_nonempty`); V and
  sharpness on the nonabelian `𝔰𝔩₂` model (`sl2_regNil_orbitMeasure_fourier_eq_zero_elliptic` for
  all test functions vanishing off regular elliptic elements, and
  `sl2_regNil_orbitMeasure_fourier_ne_zero_split` showing that on the `𝔰𝔩₂` model the exclusion of
  the split Cartan cannot be dropped,
  both proved without `bp_eq_3_4_6_gspin` or `hc_exists_isOrbitMeasure_isJHat`). Not covered:
  explicit computation of `∫ f̂ dμ_O` in dimension `≥ 5`.
* `bp_integrable_kernel_scusp`: V when `A_G = G` (`bp_conclusion_of_AG_eq_top`, hyperbolic `V`,
  `toyD`). Not covered: `G/A_G` noncompact.
* `weyl_integration_exists`: V at `toyD`, the whole statement including the `[0, ∞]` convergence
  conjunct (`toyD_weyl_integration_exists_check`); an infinite atom `∞ · δ_x` is invisible to
  `toReal` but not to `lintegral` (`counterModel_toReal`, `counterModel_lintegral`: generic facts,
  no axiom), and the axiom excludes it from every torus term
  (`weylMeasureOn_ne_top_smul_dirac_of_axiom`, the one check that uses the axiom);
  with a genuine finite sum and integrable integrand (`toyD_summable_gammaIntegral`,
  `toyD_integrable_weylIntegrand`); Haar families exist on every datum
  (`isHaarMeasure_haarFamily`); junk values: the Haar conjunct is needed
  (`not_formula_zero_family`), and the axiom forces maximal tori to exist
  (`nonempty_maxTorusClass_of_axiom`), C with `hc_regular_open_dense_conull`
  (`nonempty_maxTorusClass`); it also forces a class with a finite
  Weyl group and a nonzero term (`exists_class_weylCardG_ne_zero_of_axiom`). Not covered (accepted):
  nonabelian `G`, `|W(G,T)| > 1`, `D^G ≠ 1`, several torus classes.
* `waldspurger2010_lemme_5_3`, `waldspurger2010_cor_5_9`, `bp_thm_5_5_1_iv`
  (`AxiomRedTeam/BPThetaF.lean`): V at `toyD`, the whole statements (`toyD_lemme_5_3_check`,
  `toyD_cor_5_9_check`, `toyD_bp_thm_5_5_1_iv_check`), with a special `K` built at `toyD`
  (`toyD_specialK_isSpecial`) so that the hypothesis `IsBPThetaF` is satisfiable
  (`toyD_isBPThetaF`) and pins `θ = c f` (`toyD_isBPThetaF_iff`, `toyD_not_isBPThetaF_add_one`);
  a wrong `IsSpecial` makes the hypothesis unsatisfiable (`not_isBPThetaF_of_not_exists`,
  `not_isBPThetaF_of_ne`), and `IsSpecial` excludes non-special `K` on `gl2Data`
  (`not_isSpecial_gl2GoodK'`, `not_exists_specialLattice_R_eq_iwahori`); `f = 0`
  (`bp_thm_5_5_1_iv_zero`); C, a joint model with `bp_integrable_kernel_scusp`
  (`toyD_joint_check`); on any datum, the instance `(L, L.opp)` of conjunct 1 of
  `waldspurger2010_lemme_5_3` holds without the axiom (`lemme_5_3_opp_check`, from the library's
  `opp_thetaFBP`); at a proper Levi subgroup of `gl2Data` (nonabelian), the `∃` half holds
  (`gl2_isBPThetaF_exists_half`) and the datum with `M = G` is not `M(x)`
  (`gl2TopLevi_not_isMx`). Off `toyD`, non-vacuity rests on `exists_isMx`
  and on `exists_specialK`. Not covered: the conclusions off `toyD`, `v_M ≠ 1`.
  **Load-bearing since `thetaF` is Beuzart-Plessis' formula** (`TraceFormula/ThetaFGlobal.lean`):
  conjunct 1 of `waldspurger2010_lemme_5_3` gives the independence of the chosen special
  presentation (`thetaF_eq_thetaFBP`), also between presentations `L ≠ L'` of the same `M(x)`
  (without the axiom, for the same `K`, this is `thetaFBP_eq_of_M_eq`; instances:
  `lemme_5_3_sameWtSpaces_check`, `lemme_5_3_opp_check`), and
  `exists_isMx` and `exists_specialK` are on the path (`isBPThetaF_thetaF`).
  `Sanity/ToyThetaF.lean`: at `toyD` a special presentation exists without them
  (`toyD_thetaPres_isSome`), and `thetaF = c f` for every `f` directly from the formula
  (`toyD_thetaF_eq`, `toyD_thetaF_eq_thetaFBP`), with no axiom about `θ_f`; the toy geometric
  expansion (`toy_geomAt`) then uses no literature axiom.
* `tits_iwasawa_specialStab` (`AxiomRedTeam/SpecialKIwasawa.lean`): V for `M = G` on any datum
  (`tits_iwasawa_specialStab_check_of_M_eq_top`), at `toyD` with the hypotheses met
  (`toyD_tits_iwasawa_specialStab_check`), and at `gl2Data` for the diagonal torus `M` and every
  `P ∈ 𝒫(M)` (`gl2_tits_iwasawa_specialStab_check`: `specialStab = gl2K`, `gl2_iwasawa`); not
  applicable to the Iwahori lattice, excluded by `attained`
  (`gl2_tits_iwasawa_specialStab_not_iwahori`, nonvacuous: `gl2_iwahori_exclusion_nonvacuous`).
  Not covered: `d_an ∈ {2, 3, 4}`, Witt index `≥ 2`, a hyperbolic-plane factor.
* `bp_thm_5_5_1_ii_tx`, `bp_thm_5_5_1_iv_tx_ell`, `waldspurger2010_lift_tx_ell`
  (`AxiomRedTeam/TxHarmonic.lean`, on the centralizer `T_x = torusOf x`): the hypotheses hold on
  every datum at `x = 1` (`T_1 = F^×`, `one_mem_txEllRegSet_one`, `hell_one`), so none is vacuous;
  V at `x = 1` on every datum (`bp_thm_5_5_1_ii_tx_check_one`), V for `f₁ = 0` on every datum and
  every `x`, the axiom's instance exactly (`bp_thm_5_5_1_iv_tx_ell_check_zero`), V with the constant
  for `T_x` commutative with every element elliptic regular and any `f₁`, `f₂`
  (`bp_thm_5_5_1_iv_tx_ell_check_of_comm`, met at `x = 1`), V for `b = 0` on every datum and
  every `x` (`waldspurger2010_lift_tx_ell_check_zero`); automation probes at `toyD`, `x = 1`
  (`automation_probe_kernel`, `automation_probe_lift`, live). Not covered:
  `T_x` nonabelian or `T_x(F)/F^×` not a point, nonzero `b`.
* `waldspurger2010_lift_ell` (`AxiomRedTeam/ScuspLift.lean`, the lift on `G` near an elliptic `x`):
  V for `θ' = 0` on every datum and every semisimple `x` (`waldspurger2010_lift_ell_check_zero`),
  and V at `toyD` for every `x` and every `θ'` (`toyD_waldspurger2010_lift_ell`; nonzero `θ'`
  exist there, `toyD_exists_scusp_lift_ell_ne_zero`); the hypotheses are equivalent to
  `IsEllipticSS x` (`lift_ell_hyps_iff`), stable under conjugation and `A_G(F)`
  (`lift_ell_hyps_conj`, `lift_ell_hyps_mul_AG`), and fail at a split regular `x` of `gl2Data`
  (`gl2_lift_ell_hyps_false`); consequences that agree with print: a nonzero lift
  (`exists_lift_ne_zero`), every `ĵ(O, ·)` near `0` (`exists_lift_jHat`), invariance of `θ'`
  under fusion in `G(F)` (`lift_ell_forces_separation`), scaling and translation by `A_G(F)`
  (`isLiftOn_smul`, `isLiftOn_translate_AG`); automation probe at `toyD` with the three axioms on
  `θ_f` (`automation_probe_lift_ell`, live).  V at every regular `x` on every datum, for
  every `θ'` (`waldspurger2010_lift_ell_of_regular`, `AxiomRedTeam/ScuspLiftRegular.lean`), with a
  lift such that `θ_f(x) = 1` (`exists_lift_one_of_regular`); in
  `AxiomRedTeam/ScuspLiftExamples.lean`: V at an explicit elliptic regular `x` of `gl2Data`
  (`gl2_waldspurger2010_lift_ell`), V at `toyD` over `ℚ_[2]`, `θ' = 1_{{0}}` lifted by `f = 0`
  (`isLiftOn_zero_indicator_zero`), and the regular germs `δ_{O,O'}` of the lift of `ĵ(O, ·)`
  (`exists_lift_jHat_germ`). Not covered: V at a non-regular `x` for `G` with a proper parabolic
  subgroup and `θ' ≠ 0`.
* `renard_isMulRightInvariant_haar_torusOf` (`AxiomRedTeam/TxUnimodular.lean`, unimodularity of
  `T_x(F)` for semisimple `x`): V for every compact `T_x(F)/F^×` on every datum, in particular
  every `x ∈ Γ(G,H)` (`renard_torusOf_check_of_compact`, `renard_torusOf_check_of_isGammaElt`);
  V for every commutative `T_x` (`renard_torusOf_check_of_comm`), including the degenerate cases
  `x = 1` on every datum (`renard_torusOf_check_one`) and `toyD` (`dim W = 0`, every `x`,
  `renard_torusOf_check_toyD`); V whenever `T_x = GSpin(W)`
  (`renard_torusOf_check_of_torusOf_eq_top`), including the nonabelian, non-compact-mod-centre
  instance `split4Data` at `x = negX` (`isSS_negX`, `not_comm_torusOf_negX`,
  `not_compactSpace_torusQuot_negX`, `renard_torusOf_check_split4`,
  `hxbSub_unimod_check_split4`); live automation probes at `toyD`, `split4Data`, and with the
  `TxHarmonic` siblings (`automation_probe_toyD`, `automation_probe_split4`,
  `automation_probe_with_siblings`). Not covered without the axiom: a proper nonabelian
  centralizer `T_x ⊊ GSpin(W''_x)` with `T_x(F)/F^×` non-compact.
* `bp_prop_5_7_1_diag` (`AxiomRedTeam/GxLift.lean`, lifts from `G_x = Z_G(diag x)` to `G`): the
  hypotheses hold together at `toyD`, `x = 1`, `Ω_x` a compact open subgroup, `φ = 0`
  (`toyD_hyps`), so it is not vacuous; V at `diag x` central, `φ = 0` on every datum for every
  right invariant Haar `μ`, the axiom's instance exactly (`bp_prop_5_7_1_diag_check_central_zero`,
  `bp_prop_5_7_1_diag_check_one_zero`); the
  conclusion for `μ` gives it for `c μ` (`bp_prop_5_7_1_diag_smul_measure`); the hypotheses of
  (i) are satisfiable at `toyD` (`toyD_exists_isMx_isSpecialVia`, axiom-free); V at `toyD`,
  `x = 1`, for every `φ`, `μ` and `(L, K_x)` (`bp_prop_5_7_1_diag_check_toyD`); presentation
  independence forced by (i) (`bp_prop_5_7_1_diag_forces_thetaGxBP_eq`), and axiom-free checks on
  every datum for `L'.M = L.M` and `Kx.K ≤ Kx'.K` (`thetaGxBP_eq_of_M_eq_of_K_le`) and on `toyD`
  at `x = 1` for all pairs (`toyD_thetaGxBP_indep`, with two distinct `IsSpecialVia` subgroups
  `toyD_exists_two_distinct_isSpecialVia`); automation probes at `toyD`, alone and with the three
  axioms on `T_x`, specializing (i), (ii) and `∫ α = 1` (`automation_probe`,
  `automation_probe_with_siblings`, live). Not covered: `x` not central; incomparable `K_x`,
  `K_x'` when `M ≠ G` and `v^{G_x}_{M_x}` differs pointwise; at `x = 1`, `K_x` other than those
  from an Iwasawa subgroup of `G` on a datum with `M ≠ G`.
* `bp_eq_3_4_3_parInd` and `waldspurger2010_lemme_2_3` (`AxiomRedTeam/InducedCharacter.lean`):
  for `bp_eq_3_4_3_parInd`, V at `M = G` (empty flags) on both the function side
  (`check_indFun_empty`) and the representation side (`check_parInd_empty`, axiom-free unitary
  equivalence); junk-value checks (`check_characterOn_nonjunk_parInd`,
  `check_weylDisc_and_regularSet`); V that the hypotheses of `mGeom_charG_parInd_eq` hold on the
  proper parabolic `gl2Data` / `gl2Flag` (`check_hyps`, `check_mGeom_parInd`); C with
  `waldspurger2010_lemme_2_3` giving the explicit split-torus formula on `gl2Data` / `gl2Levi`
  (`check_bp_gl2_torus`, with `D^G(t)` computed in `gl2_weylDisc_G_torus`).  For
  `waldspurger2010_lemme_2_3`, V for `θM = 0` (`check_waldspurger_zero`), V at `M = G` for arbitrary
  `(r, g)` (`check_waldspurger_empty_flags`), V at elliptic regular `x`
  (`check_waldspurger_elliptic`), V at split regular `x` on `gl2Data` / `gl2Levi`
  (`check_waldspurger_gl2_torus`); C for independence of `(r, g)` (`check_waldspurger_indep_rg`);
  live automation probes (`automation_probe_bp`, `automation_probe_waldspurger`).  Not covered in
  Lean: the value test at `gl2Data` / `gl2Levi`, `x = 1`, `θM = 1` (checked by hand, see file
  header).
* `rodier_germ_one_glPart` (`AxiomRedTeam/RodierGLPart.lean`): V for abelian `L.glPart` / `L.glLie`
  (`check_rodier_glPart_of_comm`), specialized to empty flags on every datum (`check_empty_flags`,
  `empty_flags_hnd`), to `toyD` over `ℚ_[2]` (residue characteristic `2`, non-compact centre,
  `check_toyD_q2`), and to the proper torus Levi `gl2Data` / `gl2Levi` (`check_gl2Levi`,
  `gl2Levi_hnd`); V that regular germs on `L.glPart` are unique without the axiom
  (`germ_unique_glPart`); V + C showing sharpness of `IsTempered` on a `GL₂`-step (`split4Data`,
  `check_gl2_step_trivial_germ_zero`, `check_gl2_step_not_isTempered`); live automation probes
  (`automation_probe_rodier_toyD`, `automation_probe_rodier_gl2Levi`).  Not covered in Lean: an
  infinite-dimensional tempered representation on a nonabelian `GL_n`-step (`n ≥ 2`).
* `waldspurger2010_whittaker_line`, `waldspurger2010_lemme_3_7_i`,
  `waldspurger2010_lemme_3_7_ii_top`, `waldspurger2010_kirillov` (`AxiomRedTeam/GLWhittaker.lean`):
  V for every unitary character of `GL_1(F)`, every `p`-adic `F` (`isTempered_charRep_gl1`,
  `check_gl1_line`, `check_gl1_bound`, `check_gl1_inner`, `check_gl1_kirillov`); V that the
  hypothesis `φ ≠ 0` is needed (`gl1_inner_zero_false`, `gl1_kirillov_zero_false`) and that
  `IsTempered` cannot be weakened to irreducibility (`gl2_trivialRep_multiplicity`); C between the
  last two (`eq_zero_of_whittakerFn_eq_zero`, `existsUnique_kirillov`).  Not covered in Lean: an
  infinite-dimensional tempered representation of `GL_k(F)`, `k ≥ 2`.
* `bp_3_2_5_HmodAGH` (`AxiomRedTeam/Localization.lean`, the integration formula (3.2.5) of
  semisimple descent at `H/A_{G,H}` and `x̄`): the hypotheses hold at every semisimple `x` of every
  datum, with `diag x ∈ Ω` (`exists_hyps`); V for `Ω = ∅` (`check_empty`), V at `x = 1` on every
  datum, for every `Ω`, `f` and all measures (`check_one`), more generally for `diag x` central
  (`check_central`); homogeneity in both measures (`check_smul_left`, `check_smul_right`); the index
  is not `0` (`index_ne_zero`) and the lift `Quotient.out` does not matter
  (`descentJac_central_mul`); the exponent of the Jacobian on `G_m ⋉ F²` (`model_fibre_check`);
  the hypothesis `η^{H̄}_x̄ ≠ 0` does not follow from the others
  (`preHyps_and_descentJac_eq_zero`, `split4r1_preHyps_and_descentJac_eq_zero`); automation
  probes (`automation_probe`, `automation_probe_general`, live). Not covered: V at `diag x` not
  central, an index other than `1`, a nontrivial Jacobian on a GGP datum.
* `waldspurger2003_cartan` (`AxiomRedTeam/Cartan.lean`): V for `dim V = 1`, where `GSpin(V)` is a
  noncompact centre (`cartan_check_line`), and for a hyperbolic plane, where the chamber is the
  whole torus (`cartan_check_split_plane`), both with `Γ = {1}`; V on the torus of the frame for
  `n = 1`, `W ≠ 0`, where the chamber is proper (`cartan_check_torus_rank_one`); C, the
  decomposition over the opposite chamber (`cartan_opposite_chamber`); automation probes. Not
  covered: the full group in a case with a proper chamber.
* `bp_unipotent_xi_integrable` (`AxiomRedTeam/UnipotentXi.lean`): V for `P = G`
  (`unipotentXi_check_trivial`) and for `Q` anisotropic, where the hypotheses hold with `φ = 0`
  (`unipotentXi_check_anisotropic`), and for a hyperbolic plane, where they also hold with `φ = 0`
  and `N = 1` (`isNondegAddChar_zero_of_plane`, `eq_one_of_mem_flagUnip_plane`,
  `unipotentXi_check_plane`); the hypothesis `IsNondegAddChar` excludes `φ = 0` when there is a
  proper parabolic subgroup (`not_isNondegAddChar_zero`), and for the split form in
  dimension `4` excludes one simple root coordinate alone
  (`not_isNondegAddChar_splitFour`) but not the sum of both (`isNondegAddChar_splitFour`);
  automation probes. Not covered: convergence for `N ≠ 1`.
* `waldspurger2003_prop_III_4_1_i` and `waldspurger2003_prop_IV_2_2_i`
  (`AxiomRedTeam/SquareIntegrableInduction.lean`): the two hypotheses have content, being for the
  trivial representation the compactness of `M / A` (`isSquareIntegrableMod_trivialRep_iff`) and
  `N_G(M) ≤ M` (`isGRegular_trivialRep_iff`); V at `toyD`, `P = G`, `σ = 1`: the hypotheses hold
  (`toyD_hypotheses`), and so do both conclusions (`toyD_conclusion_III_4_1_i`,
  `toyD_isIrreducible_smoothInd`); C, the second axiom gives the same there
  (`toyD_conclusion_IV_2_2_i`); automation probe (`toyD_probe`). On the proper parabolic
  subgroup of `gl2Data`, `σ = 1` is square-integrable and not `G`-regular (`gl2_hypotheses`). The
  first axiom is a theorem for square-integrable `σ` on any Levi quotient `M_Q`, with `P = Q`
  (`exists_embedding_refl`). In `Sanity/TemperedInduction.lean`, for it: V on `gl2Data`, `Q` the
  Borel subgroup, `σ = 1`, with `P = Q` (`gl2_borel_conclusion`), and for `Q = G` and a constituent
  of `i_B^G(1)`, with `P = B` the Borel subgroup (`gl2_hasProperEmbedding`); C, for
  `Q = G` the conclusion implies that the representation is tempered (`isTempered_of_embedding`); N,
  on `gl2Data`, `Q = G`, the conclusion fails for the trivial representation
  (`gl2_not_trivialRepEmbeds`), so that the axiom gives that it is not tempered
  (`gl2_triv_not_tempered`), which is true. Not covered: a proper parabolic subgroup with
  `G`-regular `σ`, an infinite-dimensional `σ`, and for the first axiom a tempered `σ` that is not
  square-integrable on a proper `M_Q`.
* `waldspurger2003_prop_III_4_1_ii` (`AxiomRedTeam/SquareIntegrableInduction.lean`): the irreducible
  `π` of the hypothesis has nonzero smooth vectors (`smoothVectors_ne_bot_of_isIrreducible`), so
  that `f` and `f'` do not exist for free; for `P = P' = G` the axiom is a theorem, for irreducible
  `σ`, `σ'` of any dimension (`isEquivalent_of_common_constituent_top`), and for characters a common
  constituent forces them to be equal (`eq_of_common_constituent_top`); V for two different inducing
  data, on `B` and `w B w⁻¹` in `gl2Data`, with the conclusion proved without the axiom
  (`gl2_two_borels`), and at `toyD`, where the two data are equal (`toyD_conclusion_III_4_1_ii`); C
  on the proper parabolic subgroup of `gl2Data`: the axiom and `bp_eq_3_4_3_parInd` imply that the
  induced characters agree on the derived torus (`gl2_common_constituent`), as expected; automation
  probe on instances of the form `X ≃ X` (`toyD_probe_III_4_1_ii`). Not covered: a reducible
  `i_P^G(σ)` on a proper parabolic subgroup, two data on proper parabolic subgroups that are not
  given as conjugate, `P = G` against a proper `P'`; no infinite-dimensional `σ` is constructed.
* `waldspurger2003_plancherel` (`AxiomRedTeam/Plancherel.lean`): N, two stronger variants are
  contradictory on every datum: part 3 for an orbit and itself
  (`false_of_vanishing_on_same_orbit`), and part 4 for all functions (`false_of_all_functions`); C,
  the sections in part 4 are `T_ν = π_ν(f)` (`hasWeakOp_of_eq_sum`), and two distinct orbits in `Θ`
  have no nonzero representation in common (`eq_of_isEquivalent`), as the source has it; the orbits
  of `σ = 1` at `toyD` and on the split torus of `gl2Data` are instances
  (`nonempty_orbitDatum_toyD`, `gl2Orbit`); automation probe (`plancherel_probe`). Not covered: V
  for parts 1 and 4, which at `toyD` are Fourier analysis on `F^× × F^×`.
* `waldspurger2003_prop_VII_2_1` (`AxiomRedTeam/WavePacket.lean`), part 1 of the former, a theorem:
  the invariance of `T` under intertwining operators is necessary
  (`isIntertwiningInvariant_of_coeff`) and excludes non-periodic
  sections (`not_isIntertwiningInvariant_nonperiodic`); `OpIntegrable` in the conclusion would force
  `f_T ∈ L¹(G)` (`integrable_of_opIntegrable`), so the statement uses coefficients; V for `T = 0`
  (`conclusion_zero`); at `toyD` the section `T = 1` excludes `μ = 0` (`toyD_wavePacket`; for the
  theorem on an arbitrary compact `K`, with `K = ⊥`, `toyD_wavePacket_bot`); C on the proper
  parabolic subgroup of `gl2Data` (`gl2_wavePacket`); automation probe (`wavePacket_probe`). Not
  covered: V for a nonzero `T`.
* `waldspurger2010_isIrreducible_unitaryInd_gl` (`AxiomRedTeam/GLParabolicInduction.lean`): V for
  `P = GL_k` and every `σ` (`isIrreducible_unitaryInd_of_const`); the hypotheses hold for the upper
  triangular subgroup of `GL_2` and `σ = 1` (`gl2_borel_hypotheses`); N, "irreducible" cannot be
  dropped from the hypothesis on `σ`, by `σ = 1 ⊕ 1` on `GL_1` (`gl1_not_isIrreducible`); automation
  probe (`automation_probe`). The statement is special to `GL_k`: on `SL_2(F)`, induction of a
  quadratic character is reducible. Not covered: the conclusion at a proper parabolic subgroup.

`WholeSystem.lean` also proves, at `toyD`, the conclusions of several `sorry` statements on the
path of the main theorem and the multiplicity formula for the trivial representation, with both
sides computed separately.
-/
