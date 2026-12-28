/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.Common
import GSpinGGP.Literature.TxHarmonic
import GSpinGGP.GGP.CentralAtom
import GSpinGGP.TraceFormula.CentralizerSymmetry
import GSpinGGP.TraceFormula.DxTransport

/-!
# Checks of `bp_thm_5_5_1_ii_tx`, `bp_thm_5_5_1_iv_tx_ell` and `waldspurger2010_lift_tx_ell`

The three axioms of `Literature/TxHarmonic.lean`, on the centralizer `T_x = torusOf x`.

* **Hypotheses satisfiable on every datum, at `x = 1`.**  `T_1` is the group of scalars `F^×`
  (`ker_specP`), its Lie algebra `𝔱_1` is central in `C(W)`, so `1` is regular semisimple for
  `𝔱_1`, and `T_1(F)/F^×` is a point: `1 ∈ txEllRegSet 1` (`one_mem_txEllRegSet_one`), and
  `1` is semisimple (`isSS_one_W`).  So none of the three axioms is vacuous.
* **`bp_thm_5_5_1_ii_tx`, (V) at `x = 1` on every datum**: every function on the point
  `T_1(F)/F^×` is integrable for the finite measure `txQuotMeasure 1`
  (`bp_thm_5_5_1_ii_tx_check_one`), so the axiom's instance holds without it.
* **`bp_thm_5_5_1_iv_tx_ell`, (V) for `f₁ = 0` on every datum and every `x`**
  (`bp_thm_5_5_1_iv_tx_ell_check_zero`): both sides vanish and all convergence conjuncts hold, the
  statement being exactly the axiom's instance (`type_of%`), proved without the axiom.
* **`bp_thm_5_5_1_iv_tx_ell`, (V) for `T_x` commutative with every element elliptic regular, and any
  `f₁`, `f₂`** (`bp_thm_5_5_1_iv_tx_ell_check_of_comm`): both sides are `V ∫ f₁ f₂ dt`, `V` the
  volume of `T_x(F)/F^×`, which tests the constant.  The hypotheses hold at `x = 1` on every datum
  (`bp_thm_5_5_1_iv_tx_ell_check_one`).
* **`waldspurger2010_lift_tx_ell`, (V) for `b = 0` on every datum and every `x`**
  (`waldspurger2010_lift_tx_ell_check_zero`): the `T_x(F)`-saturation of `ω₀ ∩ 𝔱_x` satisfies the
  three conditions on `ω`, and `f = 0` lifts `b = 0`.
* **Automation probes** (`automation_probe_kernel`, `automation_probe_lift`): the axioms applied at
  `x = 1` on the toy datum, with all hypotheses discharged and the conclusions destructured and
  specialized; `simp_all` does not prove `False`, and would with one planted false fact.

* **Constants of (iv) at `x = 1`**: `txWeylCardOf_one`, `txEllTorusClass_one_subsingleton`,
  `weylDisc_lieTx_one`, and `expA_eq_zero_of_not_summable` (the junk value of `expA`).

Not covered: `T_x` nonabelian or with `T_x(F)/F^×` not a point (where the content of all three
axioms lies: elliptic maximal tori other than `T_x`, nonzero nilpotent orbits of `𝔱_x`, proper
parabolic subgroups of `T_x`), and any nonzero `b` in the third axiom.
-/

noncomputable section

open MeasureTheory Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP.AxiomRedTeam.TxHarmonicCheck

open GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## `x = 1`: the hypotheses hold -/

/-- An element of `𝔱_1` commutes with every element of `C(W)` (it commutes with `ι(W)`). -/
theorem commute_of_mem_lieTx_one (d : GGPData F) {X : CliffordAlgebra d.QW}
    (hX : X ∈ d.lieTx 1) (Y : CliffordAlgebra d.QW) : X * Y = Y * X := by
  obtain ⟨h0, -, h2⟩ := hX
  have hι : ∀ w, X * CliffordAlgebra.ι d.QW w = CliffordAlgebra.ι d.QW w * X := fun w => by
    have h := ι_adV h0 w
    rw [h2 w (by rw [fixedSub_one_eq_top]; trivial), map_zero] at h
    exact sub_eq_zero.1 h.symm
  induction Y using CliffordAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r X).symm
  | ι w => exact hι w
  | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]

/-- `T_1(F)` consists of scalars. -/
theorem scalarsIn_torusOf_one_eq_top (d : GGPData F) : d.scalarsIn (d.torusOf 1) = ⊤ := by
  refine eq_top_iff.2 fun t _ => ?_
  have : (t : ↥(GSpin d.QW)) ∈ (scalarGSpin d.QW).range := by
    rw [← ker_specP d.nondeg]
    exact (mem_torusOf_one_iff _).1 t.property
  obtain ⟨c, hc⟩ := this
  exact Subgroup.mem_subgroupOf.mpr ⟨c, hc⟩

theorem txAmbScalars_one_eq_top (d : GGPData F) : d.txAmbScalars 1 = ⊤ := by
  rw [txAmbScalars, scalarsIn_torusOf_one_eq_top]
  exact Subgroup.map_top_of_surjective _ (d.txAmbEquiv 1).surjective

/-- **`1 ∈ txEllRegSet 1`** on every datum: the hypothesis `hell` of the three axioms holds at
`x = 1`. -/
theorem one_mem_txEllRegSet_one (d : GGPData F) : (1 : ↥(d.torusOf 1)) ∈ d.txEllRegSet 1 := by
  refine ⟨?_, ?_⟩
  · change IsRegularSS (d.lieTx 1)
      (((d.txAmbEquiv 1 1 : ↥(d.txAmb 1)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
    rw [map_one, OneMemClass.coe_one, Units.val_one]
    refine ⟨?_, ⟨fun X Y => Subtype.ext ?_⟩⟩
    · change Module.End.IsSemisimple (LinearMap.mulLeft F (1 : CliffordAlgebra d.QW))
      rw [LinearMap.mulLeft_one]
      exact Module.End.isSemisimple_id
    · rw [LieSubalgebra.coe_bracket, Ring.lie_def,
        commute_of_mem_lieTx_one d (mem_lieCentralizer.1 X.property).1, sub_self]
      rfl
  · have : Subsingleton (↥(d.txAmb 1) ⧸ d.txAmbScalars 1) := by
      rw [txAmbScalars_one_eq_top]
      exact QuotientGroup.subsingleton_quotient_top
    exact Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton

theorem hell_one (d : GGPData F) : (d.txEllRegSet 1).Nonempty :=
  ⟨1, one_mem_txEllRegSet_one d⟩

/-- Every element of `T_1(F) = F^×` is elliptic regular. -/
theorem mem_txEllRegSet_one (d : GGPData F) (t : ↥(d.torusOf 1)) : t ∈ d.txEllRegSet 1 := by
  have ht : t ∈ d.scalarsIn (d.torusOf 1) := by
    rw [scalarsIn_torusOf_one_eq_top]; exact Subgroup.mem_top t
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 ht
  rw [show t = d.txScalar 1 c * 1 from Subtype.ext (by simpa using hc.symm)]
  exact (d.txScalar_mul_mem_txEllRegSet_iff 1 c 1).2 (one_mem_txEllRegSet_one d)

/-! ## `bp_thm_5_5_1_ii_tx` at `x = 1` -/

/-- **(V) for `bp_thm_5_5_1_ii_tx` at `x = 1`**: every function on the point `T_1(F)/F^×` is
integrable for `txQuotMeasure 1`, which is finite. -/
theorem bp_thm_5_5_1_ii_tx_check_one (d : GGPData F) (φ : d.TorusQuot (d.torusOf 1) → ℂ) :
    Integrable φ (d.txQuotMeasure 1) := by
  have := torusQuot_one_subsingleton (d := d)
  have : CompactSpace (d.TorusQuot (d.torusOf 1)) := Finite.compactSpace
  have hφ : φ = fun _ => φ 1 := funext fun q => congrArg φ (Subsingleton.elim _ _)
  rw [hφ]
  exact integrable_const _

/-! ## `bp_thm_5_5_1_iv_tx_ell` at `f₁ = 0` -/

theorem txExt_zero (d : GGPData F) (x : ↥(GSpin d.QW)) : d.txExt x 0 = 0 := by
  funext g
  classical
  unfold txExt
  split_ifs <;> rfl

/-- **(V) for `bp_thm_5_5_1_iv_tx_ell` at `f₁ = 0`**, every datum and every `x`: the statement
is the axiom's instance, proved without the axiom. -/
theorem bp_thm_5_5_1_iv_tx_ell_check_zero (d : GGPData F) (x : ↥(GSpin d.QW))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : (d.txEllRegSet x).Nonempty)
    (f₂ : ↥(d.torusOf x) → ℂ) (h₂ : f₂ ∈ testFunctions ↥(d.torusOf x))
    (hc₂ : d.IsTxStronglyCuspidal x f₂) :
    type_of% (bp_thm_5_5_1_iv_tx_ell d x hss hell 0 f₂ (zero_mem _) h₂
      isTxStronglyCuspidal_zero hc₂) := by
  dsimp only
  simp only [txEllIntegrand_zero_left, txExt_zero, Pi.zero_apply, zero_mul, norm_zero,
    integral_zero, mul_zero]
  exact ⟨fun _ => integrable_zero _ _ _, summable_zero, tsum_zero.symm⟩

/-! ## `waldspurger2010_lift_tx_ell` at `b = 0` -/

/-- **(V) for `waldspurger2010_lift_tx_ell` at `b = 0`**, every datum and every `x`: the
`T_x(F)`-saturation of `ω₀ ∩ 𝔱_x` satisfies the three conditions on `ω`, and `f = 0` lifts `0`. -/
theorem waldspurger2010_lift_tx_ell_check_zero (d : GGPData F) (x : ↥(GSpin d.QW))
    {ω₀ : Set (CliffordAlgebra d.QW)} (hω₀ : ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW)) :
    ∃ ω : Set (CliffordAlgebra d.QW),
      (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) ∈ 𝓝 (0 : ↥(d.lieTx x)) ∧
      (∀ t : ↥(d.torusOf x), ∀ Y ∈ ω,
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          ((((t : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) ∈ ω) ∧
      (∀ Y ∈ ω, Y ∈ d.lieTx x ∧ ∃ t : ↥(d.torusOf x),
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          ((((t : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) ∈ ω₀) ∧
      ∃ f ∈ testFunctions ↥(d.torusOf x), d.IsTxStronglyCuspidal x f ∧
        ∀ (Y : ↥(d.lieTx x)) (t : ↥(d.torusOf x)), (Y : CliffordAlgebra d.QW) ∈ ω →
          (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
            ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
              expA F (Y : CliffordAlgebra d.QW) →
          t ∈ d.txEllRegSet x → d.txThetaEll x f t = (0 : ↥(d.lieTx x) → ℂ) Y := by
  set u : ↥(d.torusOf x) → CliffordAlgebra d.QW := fun t =>
    (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) with hu
  refine ⟨{Y | Y ∈ d.lieTx x ∧ ∃ t : ↥(d.torusOf x), u t * Y * u t⁻¹ ∈ ω₀}, ?_, ?_, ?_, ?_⟩
  · have hc : Continuous (Subtype.val : ↥(d.lieTx x) → CliffordAlgebra d.QW) :=
      continuous_subtypeVal
    filter_upwards [hc.continuousAt.preimage_mem_nhds (by simpa using hω₀)] with Y hY
    exact ⟨Y.property, 1, by simpa [hu] using hY⟩
  · rintro t Y ⟨hY, s, hs⟩
    refine ⟨GGPData.conj_mem_lieTx t hY, s * t⁻¹, ?_⟩
    simp only [hu, Subgroup.coe_mul, InvMemClass.coe_inv, mul_inv_rev, inv_inv,
      Units.val_mul] at hs ⊢
    convert hs using 1
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  · exact fun Y hY => hY
  · exact ⟨0, zero_mem _, isTxStronglyCuspidal_zero, fun _ _ _ _ _ => txThetaEll_zero _⟩

/-! ## Automation probes

Each probe instantiates axioms at the toy datum, `x = 1`, destructures the conclusions and checks
that `simp_all` does not prove `False`.  Both probes are live: the same context plus one planted
false fact (`¬ Integrable 0` for the first, `θ_f(1) = 1` for the second) lets `simp_all` prove
`False` (checked outside the library).  `grind` is not used: it fails on these contexts even with
a planted contradiction, so a `grind` probe could not fail. -/

set_option synthInstance.maxHeartbeats 40000 in
-- `simp_all` works through the integral hypotheses of the instantiated axioms.
/-- **Automation probe on `bp_thm_5_5_1_ii_tx` and `bp_thm_5_5_1_iv_tx_ell`**, applied at the toy
datum, `x = 1`, `f = f' = f₁ = f₂ = 0`, with the conclusions destructured.  The Borel structures on
`T_x(F)/F^×`-type quotients used in the statement are put in context so that `simp_all` can
rewrite under the integrals.  At `f = 0` the conclusions of both axioms are provable without them,
so this probe tests only that the instantiated statements are stable under `simp_all`; it cannot
detect a false assertion of the axioms at nonzero `f`. -/
theorem automation_probe_kernel {F : Type} [NontriviallyNormedField F] [PAdicField F] :
    True := by
  have hss := isSS_one_W (Sanity.toyD (F := F))
  have hell := hell_one (Sanity.toyD (F := F))
  have h2 := bp_thm_5_5_1_ii_tx (Sanity.toyD (F := F)) 1 hss hell 0 0 (zero_mem _) (zero_mem _)
    isTxStronglyCuspidal_zero
  obtain ⟨h3a, h3b, h3c⟩ := bp_thm_5_5_1_iv_tx_ell (Sanity.toyD (F := F)) 1 hss hell 0 0
    (zero_mem _) (zero_mem _) isTxStronglyCuspidal_zero isTxStronglyCuspidal_zero
  let : ∀ S : Subgroup ↥(GSpin (Sanity.toyD (F := F)).QW),
      MeasurableSpace ((Sanity.toyD (F := F)).TorusQuot S) := fun _ => borel _
  have : ∀ S : Subgroup ↥(GSpin (Sanity.toyD (F := F)).QW),
      BorelSpace ((Sanity.toyD (F := F)).TorusQuot S) := fun _ => ⟨rfl⟩
  fail_if_success (exfalso; simp_all; done)
  trivial

/-- **Automation probe on `waldspurger2010_lift_tx_ell`**, applied at the toy datum, `x = 1`,
`ω₀ = univ`, with the conclusion destructured, specialized at `b = 0`, and the value clause at
`Y = 0`, `t = 1` with its premises discharged, so that the value `θ_f(1) = 0` of the lift `f`
provided by the axiom is in context. -/
theorem automation_probe_lift {F : Type} [NontriviallyNormedField F] [PAdicField F] : True := by
  have hss := isSS_one_W (Sanity.toyD (F := F))
  have hell := hell_one (Sanity.toyD (F := F))
  obtain ⟨ω, h4a, h4b, h4c, h4d⟩ :=
    waldspurger2010_lift_tx_ell (Sanity.toyD (F := F)) 1 hss hell Filter.univ_mem
  obtain ⟨f, hf, hfc, hfv⟩ := h4d 0
    (fun _ => ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => ⟨0, by simp, Set.univ, Filter.univ_mem,
      fun _ _ _ _ _ _ => by simp⟩⟩) (fun _ _ => rfl)
  have h5 := hfv 0 1 (show (0 : ↥((Sanity.toyD (F := F)).lieTx 1)) ∈ Subtype.val ⁻¹' ω from
      mem_of_mem_nhds h4a) (by simp [expA_zero_eq_one])
    (one_mem_txEllRegSet_one _)
  fail_if_success (exfalso; simp_all; done)
  trivial

/-! ## Constants of (iv) at `x = 1`

At `x = 1` the constants entering `bp_thm_5_5_1_iv_tx_ell` take their true values rather than
junk ones: the Weyl group of `T_1` in `T_1` is trivial, there is one class of elliptic tori, the
discriminant factor `D^{T_1}` is `1`, and (for `waldspurger2010_lift_tx_ell`) `expA` is `0` off the
domain of its series. -/

/-- `T_1` is commutative. -/
theorem torusOf_one_comm (d : GGPData F) (s t : ↥(GSpin d.QW)) (hs : s ∈ d.torusOf 1)
    (ht : t ∈ d.torusOf 1) : s * t = t * s := by
  have h1 : (⟨s, hs⟩ : ↥(d.torusOf 1)) ∈ d.scalarsIn (d.torusOf 1) := by
    rw [scalarsIn_torusOf_one_eq_top]; trivial
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 h1
  have := (scalarGSpin_commute d.QW c t).eq
  simpa [hc] using this

/-- For `T_x` commutative the Weyl group of `T_x` in `T_x` has one element. -/
theorem txWeylCardOf_of_comm {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hcomm : ∀ s t, s ∈ d.torusOf x → t ∈ d.torusOf x → s * t = t * s) :
    d.txWeylCardOf x (d.torusOf x) = 1 := by
  unfold txWeylCardOf
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, inferInstance⟩
  induction a using QuotientGroup.induction_on with | H n => ?_
  induction b using QuotientGroup.induction_on with | H m => ?_
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  refine ⟨(n⁻¹ * m).property.1, ?_⟩
  change _ ∈ Subgroup.centralizer _
  rw [Subgroup.mem_centralizer_iff]
  intro s hs
  exact hcomm _ _ hs (n⁻¹ * m).property.1

/-- For `T_x` commutative every elliptic maximal torus of `T_x` is `T_x` itself. -/
theorem txEllTorus_val_of_comm {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hcomm : ∀ s t, s ∈ d.torusOf x → t ∈ d.torusOf x → s * t = t * s) (S : d.TxEllTorus x) :
    S.val = d.torusOf x := by
  obtain ⟨t, -, h⟩ := S.property
  rw [h]
  refine le_antisymm inf_le_left fun s hs => ⟨hs, ?_⟩
  change _ ∈ Subgroup.centralizer _
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact hcomm _ _ hs (t : ↥(d.torusOf x)).property

/-- For `T_x` commutative there is at most one class of elliptic maximal tori of `T_x`. -/
theorem txEllTorusClass_subsingleton_of_comm {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hcomm : ∀ s t, s ∈ d.torusOf x → t ∈ d.torusOf x → s * t = t * s) :
    Subsingleton (d.TxEllTorusClass x) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind with | mk S₁ => ?_
  induction b using Quot.ind with | mk S₂ => ?_
  have e : S₁ = S₂ :=
    Subtype.ext ((txEllTorus_val_of_comm hcomm S₁).trans (txEllTorus_val_of_comm hcomm S₂).symm)
  rw [e]

/-- The Weyl group of `T_1` in `T_1` has one element (not the junk value `0`). -/
theorem txWeylCardOf_one (d : GGPData F) : d.txWeylCardOf 1 (d.torusOf 1) = 1 :=
  txWeylCardOf_of_comm (torusOf_one_comm d)

/-- Every elliptic torus of `T_1` is `T_1` itself. -/
theorem txEllTorus_one_val (d : GGPData F) (S : d.TxEllTorus 1) : S.val = d.torusOf 1 :=
  txEllTorus_val_of_comm (torusOf_one_comm d) S

/-- There is at most one class of elliptic tori of `T_1` (exactly one, by `hell_one`). -/
theorem txEllTorusClass_one_subsingleton (d : GGPData F) :
    Subsingleton (d.TxEllTorusClass 1) :=
  txEllTorusClass_subsingleton_of_comm (torusOf_one_comm d)

/-- `D^{T_x}(u) = 1` if `u` commutes with `𝔱_x`. -/
theorem weylDisc_lieTx_of_commute (d : GGPData F) (x : ↥(GSpin d.QW)) (u : (CliffordAlgebra d.QW)ˣ)
    (hu : ∀ X ∈ d.lieTx x, X * (u : CliffordAlgebra d.QW) = u * X) :
    weylDisc (d.lieTx x) u = 1 := by
  unfold weylDisc
  have hfix : ∀ X ∈ (d.lieTx x).toSubmodule, conjAd F u X = X := fun X hX => by
    show (u : CliffordAlgebra d.QW) * X * ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) : _) = X
    rw [← hu X hX, mul_assoc, Units.mul_inv, mul_one]
  have h : ∀ X ∈ (d.lieTx x).toSubmodule, conjAd F u X ∈ (d.lieTx x).toSubmodule :=
    fun X hX => by rw [hfix X hX]; exact hX
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have h0 : (1 - (conjAd F u).toLinearEquiv.toLinearMap.restrict h) = 0 := by
    ext X
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.zero_apply,
      Submodule.coe_sub, ZeroMemClass.coe_zero]
    rw [sub_eq_zero]
    exact (hfix X X.property).symm
  rw [h0, LinearMap.charpoly_zero, Polynomial.trailingCoeff_X_pow, absF_one]

/-- `D^{T_1} ≡ 1`: the discriminant factor is not a junk zero at `x = 1`. -/
theorem weylDisc_lieTx_one (d : GGPData F) (u : (CliffordAlgebra d.QW)ˣ) :
    weylDisc (d.lieTx 1) u = 1 :=
  weylDisc_lieTx_of_commute d 1 u fun _ hX => commute_of_mem_lieTx_one d hX u

/-- For `T_x` commutative, `T_x(F)` commutes with `𝔱_x`: every `X ∈ 𝔱_x` has the commutant of an
element of `T_x(F)`. -/
theorem commute_lieTx_of_comm {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hcomm : ∀ s t, s ∈ d.torusOf x → t ∈ d.torusOf x → s * t = t * s) (t : ↥(d.torusOf x))
    {X : CliffordAlgebra d.QW} (hX : X ∈ d.lieTx x) :
    X * (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X := by
  obtain ⟨h0, h1, h2⟩ := hX
  obtain ⟨g, hgT, hg, -⟩ := exists_mem_torusOf_commute_iff d h0 h1.symm fun v hv => by
    rw [Ring.lie_def, ← ι_adV h0 v, h2 v hv, map_zero]
  exact ((hg _).1 (congrArg (fun k : ↥(GSpin d.QW) =>
    ((k : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (hcomm _ _ t.2 hgT))).symm

/-- `expA` off the convergence domain of the series is the junk value `0`. -/
theorem expA_eq_zero_of_not_summable {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
    [TopologicalSpace A] [IsModuleTopology F A] (X : A)
    (h : letI := isTopologicalRing_of_moduleTopology F A
      ¬ Summable (fun n : ℕ => ((n.factorial : F)⁻¹) • X ^ n)) : expA F X = 0 := by
  letI := isTopologicalRing_of_moduleTopology F A
  unfold expA
  rw [NormedSpace.exp_eq_tsum F]
  exact tsum_eq_zero_of_not_summable h

/-! ## The constant of (iv) for commutative `T_x`

If `T_x` is a torus, elliptic in itself, then `θ_{f_i} = V f_i` for the volume `V` of `T_x(F)/F^×`,
so the left side of `bp_thm_5_5_1_iv_tx_ell` is `V ∫ f₁ f₂ dt` and the right side is
`V² ∫ ∫ f₁ f₂(q a) d_c a d(probHaar)(q)`.  They agree as `dt = d_c a ⊗ V probHaar`. -/

section Comm

variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- `q ↦ ∫_{F^×} φ(q a) d_c a` is integrable on `T_x(F)/F^×` for `φ ∈ C_c(T_x(F))`. -/
private theorem integrable_fibre {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ↥(d.torusOf x) → E} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (m : Measure (d.TorusQuot (d.torusOf x))) [IsFiniteMeasureOnCompacts m] :
    Integrable (fun q : d.TorusQuot (d.torusOf x) =>
      ∫ a, φ (Quotient.out q * (a : ↥(d.torusOf x))) ∂(d.txDcA x)) m := by
  have H := TopologicalGroup.IsSES.ofClosedSubgroup _ (d.isClosed_scalarsIn_torusOf x)
  refine (H.pushforward (d.txDcA x) ⟨⟨φ, hφ⟩, hφc⟩).integrable.congr (.of_forall fun q => ?_)
  exact (congrArg _ (QuotientGroup.out_eq' q)).symm.trans
    (H.pushforward_apply_apply (d.txDcA x) _ (Quotient.out q))

/-- `∫_{T_x} φ dt = ∫_{T_x/F^×} ∫_{F^×} φ(q a) d_c a dq` for complex `φ ∈ C_c(T_x(F))`. -/
private theorem integral_eq_integral_fibre {φ : ↥(d.torusOf x) → ℂ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    ∫ t, φ t ∂Measure.haar =
      ∫ q, ∫ a, φ (Quotient.out q * (a : ↥(d.torusOf x))) ∂(d.txDcA x) ∂(d.txQuotMeasure x) := by
  obtain ⟨μ, hμ, hW⟩ := d.isTxDcQuotient_txQuotMeasure x
  obtain rfl := hμ.unique (d.isTxDcMeasure_txDcA x)
  have hq := integrable_fibre hφ hφc (d.txQuotMeasure x)
  have key : ∀ ℓ : ℂ →L[ℝ] ℝ, ℓ (∫ t, φ t ∂Measure.haar) =
      ℓ (∫ q, ∫ a, φ (Quotient.out q * (a : ↥(d.torusOf x))) ∂(d.txDcA x)
        ∂(d.txQuotMeasure x)) := fun ℓ => by
    rw [← ℓ.integral_comp_comm (hφ.integrable_of_hasCompactSupport hφc),
      ← ℓ.integral_comp_comm hq,
      hW (fun t => ℓ (φ t)) (ℓ.continuous.comp hφ) (hφc.comp_left (map_zero ℓ))]
    refine integral_congr_ae (.of_forall fun q => ℓ.integral_comp_comm ?_)
    have hemb : IsClosedEmbedding fun a : ↥(d.scalarsIn (d.torusOf x)) =>
        Quotient.out q * (a : ↥(d.torusOf x)) :=
      (Homeomorph.mulLeft _).isClosedEmbedding.comp
        (d.isClosed_scalarsIn_torusOf x).isClosedEmbedding_subtypeVal
    exact (hφ.comp hemb.continuous).integrable_of_hasCompactSupport
      (hφc.comp_isClosedEmbedding hemb)
  exact Complex.ext (key Complex.reCLM) (key Complex.imCLM)

/-- `θ_f = V f` for `T_x` commutative, `V` the volume of `T_x(F)/F^×`. -/
theorem txThetaEll_of_comm
    (hcomm : ∀ s t, s ∈ d.torusOf x → t ∈ d.torusOf x → s * t = t * s)
    (f : ↥(d.torusOf x) → ℂ) (t : ↥(d.torusOf x)) :
    d.txThetaEll x f t = ((d.txQuotMeasure x).real Set.univ : ℂ) * f t := by
  have e : d.txOrbitFn x f t = fun _ => f t := by
    funext q
    induction q using QuotientGroup.induction_on with | H y => ?_
    rw [txOrbitFn_mk, mul_assoc, show t * y = y * t from Subtype.ext (hcomm _ _ t.2 y.2),
      inv_mul_cancel_left]
  rw [txThetaEll, e, integral_const, Complex.real_smul]

/-- **(V) for `bp_thm_5_5_1_iv_tx_ell` for `T_x` commutative with every element elliptic regular**,
and any `f₁`, `f₂`: the statement is the axiom's instance, proved without the axiom.  It tests the
normalizations of `txThetaEll`, `txQuotMeasure`, `txDcA` and `probHaar` against each other: both
sides are `V ∫ f₁ f₂ dt`. -/
theorem bp_thm_5_5_1_iv_tx_ell_check_of_comm
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcomm : ∀ s t, s ∈ d.torusOf x → t ∈ d.torusOf x → s * t = t * s)
    (hreg : ∀ t, t ∈ d.txEllRegSet x) {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (h₁ : f₁ ∈ testFunctions ↥(d.torusOf x)) (h₂ : f₂ ∈ testFunctions ↥(d.torusOf x))
    (hc₁ : d.IsTxStronglyCuspidal x f₁) (hc₂ : d.IsTxStronglyCuspidal x f₂) :
    type_of% (bp_thm_5_5_1_iv_tx_ell d x hss ⟨1, hreg 1⟩ f₁ f₂ h₁ h₂ hc₁ hc₂) := by
  dsimp only
  let _ : ∀ S : Subgroup ↥(GSpin d.QW), MeasurableSpace (d.TorusQuot S) := fun _ => borel _
  have : ∀ S : Subgroup ↥(GSpin d.QW), BorelSpace (d.TorusQuot S) := fun _ => ⟨rfl⟩
  -- `T_x(F)/F^×` is compact
  have hcpt : CompactSpace (d.TorusQuot (d.torusOf x)) := by
    obtain ⟨C, hC, hcov⟩ := exists_isCompact_of_mem_txEllRegSet (hreg 1)
    refine ⟨(hC.image (QuotientGroup.continuous_mk
      (N := d.scalarsIn (d.torusOf x)))).of_isClosed_subset isClosed_univ fun q _ => ?_⟩
    induction q using QuotientGroup.induction_on with | H t => ?_
    obtain ⟨k, hk, c, hkc⟩ := hcov t (.one_right t)
    refine ⟨k, hk, QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ⟨c, ?_⟩)⟩
    change _ = (k : ↥(GSpin d.QW))⁻¹ * t
    rw [hkc, inv_mul_cancel_left]
  set V : ℝ := (d.txQuotMeasure x).real Set.univ with hV
  let φ : ↥(d.torusOf x) → ℂ := fun t => f₁ t * f₂ t
  have hφ : Continuous φ := h₁.1.continuous.mul h₂.1.continuous
  have hφc : HasCompactSupport φ := h₁.2.mul_right
  -- the integrand is `V² f₁ f₂`
  have hΦ : ∀ t : ↥(d.torusOf x),
      d.txExt x (d.txEllIntegrand x f₁ f₂) t = (V : ℂ) * (V * φ t) := fun t => by
    have hD : weylDisc (d.lieTx x)
        ((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) = 1 :=
      weylDisc_lieTx_of_commute d x _ fun X hX => commute_lieTx_of_comm hcomm t hX
    rw [txExt_of_mem, txEllIntegrand, txEllProd_of_mem _ _ (hreg t), hD, txThetaEll_of_comm hcomm,
      txThetaEll_of_comm hcomm, Complex.ofReal_one]
    ring
  -- `dq = V probHaar`
  have hprob : ∀ g : d.TorusQuot (d.torusOf x) → ℂ,
      (V : ℂ) * ∫ q, g q ∂(probHaar _) = ∫ q, g q ∂(d.txQuotMeasure x) := fun g => by
    have e := Measure.isMulLeftInvariant_eq_smul (d.txQuotMeasure x)
      (probHaar (d.TorusQuot (d.torusOf x)))
    set κ := Measure.haarScalarFactor (d.txQuotMeasure x) (probHaar (d.TorusQuot (d.torusOf x)))
    have hκ : V = κ := by
      rw [hV, e, measureReal_nnreal_smul_apply, probReal_univ, mul_one]
    rw [e, integral_smul_nnreal_measure, hκ, NNReal.smul_def, Complex.real_smul]
  -- the elliptic maximal torus is `T_x`
  have hI : ∀ S : Subgroup ↥(GSpin d.QW), S = d.torusOf x →
      Integrable (fun q : d.TorusQuot S => ∫ a : ↥(d.scalarsIn (d.torusOf x)),
        ‖d.txExt x (d.txEllIntegrand x f₁ f₂) (((Quotient.out q : ↥S) : ↥(GSpin d.QW)) *
          ((a : ↥(d.torusOf x)) : ↥(GSpin d.QW)))‖ ∂(d.txDcA x)) (probHaar (d.TorusQuot S)) ∧
      ∫ q : d.TorusQuot S, ∫ a : ↥(d.scalarsIn (d.torusOf x)),
        d.txExt x (d.txEllIntegrand x f₁ f₂) (((Quotient.out q : ↥S) : ↥(GSpin d.QW)) *
          ((a : ↥(d.torusOf x)) : ↥(GSpin d.QW))) ∂(d.txDcA x) ∂(probHaar (d.TorusQuot S)) =
        V * ∫ t, φ t ∂Measure.haar := by
    rintro S rfl
    have hΦ' : ∀ (q : d.TorusQuot (d.torusOf x)) (a : ↥(d.scalarsIn (d.torusOf x))),
        d.txExt x (d.txEllIntegrand x f₁ f₂)
          (((Quotient.out q : ↥(d.torusOf x)) : ↥(GSpin d.QW)) *
            ((a : ↥(d.torusOf x)) : ↥(GSpin d.QW))) =
          (V : ℂ) * (V * φ (Quotient.out q * a)) := fun q a => hΦ (Quotient.out q * a)
    simp only [hΦ']
    refine ⟨integrable_fibre (φ := fun t => ‖(V : ℂ) * (V * φ t)‖) (by fun_prop)
      ((hφc.mul_left (f := fun _ => (V : ℂ))).mul_left (f := fun _ => (V : ℂ))).norm _, ?_⟩
    simp only [integral_const_mul]
    rw [hprob, ← integral_eq_integral_fibre hφ hφc]
  have hval : ∀ c : d.TxEllTorusClass x, (Quot.out c).val = d.torusOf x := fun c =>
    txEllTorus_val_of_comm hcomm _
  have hsub := txEllTorusClass_subsingleton_of_comm hcomm
  let c₀ : d.TxEllTorusClass x := Quot.mk _ ⟨_, 1, hreg 1, rfl⟩
  refine ⟨fun c => (hI _ (hval c)).1, .of_finite, ?_⟩
  -- the left side
  have hL : ∀ q g : ↥(d.torusOf x), f₁ (q⁻¹ * g * q) * f₂ g = φ g := fun q g => by
    rw [mul_assoc, show g * q = q * g from Subtype.ext (hcomm _ _ g.2 q.2), inv_mul_cancel_left]
  simp only [hL, integral_const, Complex.real_smul]
  rw [tsum_eq_single c₀ fun c hc => absurd (Subsingleton.elim c c₀) hc, (hI _ (hval c₀)).2,
    hval c₀, txWeylCardOf_of_comm hcomm, Nat.cast_one, inv_one, one_mul]

/-- **(V) for `bp_thm_5_5_1_iv_tx_ell` at `x = 1`**, every datum and any `f₁`, `f₂`: the hypotheses
of `bp_thm_5_5_1_iv_tx_ell_check_of_comm` hold for `T_1(F) = F^×`. -/
theorem bp_thm_5_5_1_iv_tx_ell_check_one (d : GGPData F) {f₁ f₂ : ↥(d.torusOf 1) → ℂ}
    (h₁ : f₁ ∈ testFunctions ↥(d.torusOf 1)) (h₂ : f₂ ∈ testFunctions ↥(d.torusOf 1))
    (hc₁ : d.IsTxStronglyCuspidal 1 f₁) (hc₂ : d.IsTxStronglyCuspidal 1 f₂) :
    type_of% (bp_thm_5_5_1_iv_tx_ell d 1 (isSS_one_W d) (hell_one d) f₁ f₂ h₁ h₂ hc₁ hc₂) :=
  bp_thm_5_5_1_iv_tx_ell_check_of_comm (isSS_one_W d) (torusOf_one_comm d) (mem_txEllRegSet_one d)
    h₁ h₂ hc₁ hc₂

end Comm

end GSpinGGP.AxiomRedTeam.TxHarmonicCheck
