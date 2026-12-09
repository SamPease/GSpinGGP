/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.Common
import GSpinGGP.Literature.TxHarmonic
import GSpinGGP.GGP.CentralAtom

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
  exact ⟨fun _ _ => integrable_zero _ _ _, fun _ => integrable_zero _ _ _, summable_zero,
    tsum_zero.symm⟩

/-! ## `waldspurger2010_lift_tx_ell` at `b = 0` -/

/-- `𝔱_x` is stable under conjugation by `T_x(F)`. -/
theorem conj_mem_lieTx (d : GGPData F) (x : ↥(GSpin d.QW)) (t : ↥(d.torusOf x))
    {Y : CliffordAlgebra d.QW} (hY : Y ∈ d.lieTx x) :
    (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
      ((((t : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW) ∈ d.lieTx x := by
  obtain ⟨h0, h1, h2⟩ := hY
  obtain ⟨htx, htW⟩ := Subgroup.mem_inf.1 t.property
  set a : (CliffordAlgebra d.QW)ˣ := ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) with ha
  have hinv : ((((t : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW) = ((a⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := rfl
  rw [hinv]
  have hax : Commute (a : CliffordAlgebra d.QW)
      ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    have := congrArg (fun g : ↥(GSpin d.QW) => ((g : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW)) (Subgroup.mem_centralizer_singleton_iff.1 htx)
    simp only [Subgroup.coe_mul, Units.val_mul] at this
    rw [ha]
    exact this
  refine ⟨conj_mem_gspin d.QW t h0, ?_, fun w hw => ?_⟩
  · have hax' := hax.units_inv_left
    simp only [mul_assoc, hax'.eq]
    rw [← mul_assoc Y, h1, mul_assoc, ← mul_assoc (a : CliffordAlgebra d.QW), hax.eq,
      mul_assoc]
  · have haw : Commute (a : CliffordAlgebra d.QW) (CliffordAlgebra.ι d.QW w) := by
      have := mul_ι_eq_ι_specP_mul (t : ↥(GSpin d.QW)) w
      rwa [show (specP d.QW (t : ↥(GSpin d.QW)) : _ →ₗ[F] _) w = w from htW w hw] at this
    have haw' := haw.units_inv_left
    have hY := ι_adV h0 w
    rw [h2 w hw, map_zero] at hY
    rw [adV_apply]
    have e : (a : CliffordAlgebra d.QW) * Y * ((a⁻¹ : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW) * CliffordAlgebra.ι d.QW w -
        CliffordAlgebra.ι d.QW w * ((a : CliffordAlgebra d.QW) * Y *
          ((a⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) =
        (a : CliffordAlgebra d.QW) * (Y * CliffordAlgebra.ι d.QW w -
          CliffordAlgebra.ι d.QW w * Y) * ((a⁻¹ : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) := by
      rw [mul_sub, sub_mul]
      simp only [mul_assoc, haw'.eq]
      rw [← mul_assoc (CliffordAlgebra.ι d.QW w) (a : CliffordAlgebra d.QW), ← haw.eq,
        mul_assoc]
    rw [e, ← hY, mul_zero, zero_mul, map_zero]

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
    refine ⟨conj_mem_lieTx d x t hY, s * t⁻¹, ?_⟩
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

set_option maxHeartbeats 1000000 in
-- `simp_all` works through the integral hypotheses of the instantiated axioms.
set_option synthInstance.maxHeartbeats 200000 in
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
  obtain ⟨h3a, h3b, h3c, h3d⟩ := bp_thm_5_5_1_iv_tx_ell (Sanity.toyD (F := F)) 1 hss hell 0 0
    (zero_mem _) (zero_mem _) isTxStronglyCuspidal_zero isTxStronglyCuspidal_zero
  let : ∀ S : Subgroup ↥(GSpin (Sanity.toyD (F := F)).QW),
      MeasurableSpace ((Sanity.toyD (F := F)).TorusQuot S) := fun _ => borel _
  have : ∀ S : Subgroup ↥(GSpin (Sanity.toyD (F := F)).QW),
      BorelSpace ((Sanity.toyD (F := F)).TorusQuot S) := fun _ => ⟨rfl⟩
  fail_if_success (exfalso; simp_all; done)
  trivial

set_option maxHeartbeats 400000 in
-- elaborating the instantiated axiom and its quasi-character hypothesis.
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

/-- The Weyl group of `T_1` in `T_1` has one element (not the junk value `0`). -/
theorem txWeylCardOf_one (d : GGPData F) : d.txWeylCardOf 1 (d.torusOf 1) = 1 := by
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
  exact torusOf_one_comm d _ _ hs (n⁻¹ * m).property.1

/-- Every elliptic torus of `T_1` is `T_1` itself. -/
theorem txEllTorus_one_val (d : GGPData F) (S : d.TxEllTorus 1) : S.val = d.torusOf 1 := by
  obtain ⟨t, -, h⟩ := S.property
  rw [h]
  refine le_antisymm inf_le_left fun s hs => ⟨hs, ?_⟩
  change _ ∈ Subgroup.centralizer _
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact torusOf_one_comm d _ _ hs (t : ↥(d.torusOf 1)).property

/-- There is at most one class of elliptic tori of `T_1` (exactly one, by `hell_one`). -/
theorem txEllTorusClass_one_subsingleton (d : GGPData F) :
    Subsingleton (d.TxEllTorusClass 1) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind with | mk S₁ => ?_
  induction b using Quot.ind with | mk S₂ => ?_
  have e : S₁ = S₂ :=
    Subtype.ext ((txEllTorus_one_val d S₁).trans (txEllTorus_one_val d S₂).symm)
  rw [e]

/-- `D^{T_1} ≡ 1`: the discriminant factor is not a junk zero at `x = 1`. -/
theorem weylDisc_lieTx_one (d : GGPData F) (u : (CliffordAlgebra d.QW)ˣ) :
    weylDisc (d.lieTx 1) u = 1 := by
  unfold weylDisc
  have hfix : ∀ X ∈ (d.lieTx 1).toSubmodule, conjAd F u X = X := fun X hX => by
    show (u : CliffordAlgebra d.QW) * X * ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) : _) = X
    rw [← commute_of_mem_lieTx_one d hX (u : CliffordAlgebra d.QW), mul_assoc, Units.mul_inv,
      mul_one]
  have h : ∀ X ∈ (d.lieTx 1).toSubmodule, conjAd F u X ∈ (d.lieTx 1).toSubmodule :=
    fun X hX => by rw [hfix X hX]; exact hX
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have h0 : (1 - (conjAd F u).toLinearEquiv.toLinearMap.restrict h) = 0 := by
    ext X
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.zero_apply,
      Submodule.coe_sub, ZeroMemClass.coe_zero]
    rw [sub_eq_zero]
    exact (hfix X X.property).symm
  rw [h0, LinearMap.charpoly_zero, Polynomial.trailingCoeff_X_pow, absF_one]

/-- `expA` off the convergence domain of the series is the junk value `0`. -/
theorem expA_eq_zero_of_not_summable {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
    [TopologicalSpace A] [IsModuleTopology F A] (X : A)
    (h : letI := isTopologicalRing_of_moduleTopology F A
      ¬ Summable (fun n : ℕ => ((n.factorial : F)⁻¹) • X ^ n)) : expA F X = 0 := by
  letI := isTopologicalRing_of_moduleTopology F A
  unfold expA
  rw [NormedSpace.exp_eq_tsum F]
  exact tsum_eq_zero_of_not_summable h

end GSpinGGP.AxiomRedTeam.TxHarmonicCheck
