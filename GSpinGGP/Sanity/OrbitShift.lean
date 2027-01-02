/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LatticeCharacter
import GSpinGGP.GGP.OrbitShift
import GSpinGGP.Sanity.AxiomRedTeam.Plancherel
import GSpinGGP.Sanity.AxiomRedTeam.SquareIntegrableInduction
import GSpinGGP.Sanity.LpiSmooth

/-!
# Checks of the change of base point of an orbit

* **Extension of characters**: discreteness of `Λ` is necessary in `AddSubgroup.exists_circleExp_eq`
  (`exists_addChar_ne_circleExp`, `Λ = ℝ`).
* **`OrbitDatum.shift` changes the central character of the base point**: the orbit of `σ = 1` at
  `gl2Data`, `M` the split torus, has base points without central character `1` (`gl2_shift`).
-/

open MeasureTheory Topology GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData GSpinGGP.AxiomRedTeam
open scoped InnerProductSpace ContDiff GSpinGGP.Sanity.GL2Instances

noncomputable section

namespace GSpinGGP.OrbitShiftCheck

/-! ## 1. Characters of lattices -/

/-- **Discreteness is necessary**: on `Λ = ℝ` there is a (discontinuous) unitary character that is
not `x ↦ e^{i ℓ(x)}` for a linear form `ℓ`. -/
theorem exists_addChar_ne_circleExp : ∃ φ : AddChar (⊤ : AddSubgroup ℝ) Circle,
    ¬ ∃ ℓ : ℝ →ₗ[ℝ] ℝ, ∀ x : (⊤ : AddSubgroup ℝ), Circle.exp (ℓ x) = φ x := by
  have h2 : √2 ∉ Submodule.span ℚ {(1 : ℝ)} := fun h => by
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 h
    exact irrational_sqrt_two ⟨q, by rw [← hq, Rat.smul_def, mul_one]⟩
  obtain ⟨f, hf, hf1⟩ := Submodule.exists_le_ker_of_notMem h2
  have hf1 : f 1 = 0 := hf1 (Submodule.mem_span_singleton_self 1)
  have hf0 : ((f √2 : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hf
  -- `φ(x) = e^{i r f(x)}` with `φ = 1` on `ℚ` and `φ(√2) = -1`
  let r : ℝ := Real.pi / (f √2 : ℚ)
  let φ : AddChar (⊤ : AddSubgroup ℝ) Circle :=
    { toFun := fun x => Circle.exp (r * (f (x : ℝ) : ℚ))
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by
        rw [AddSubgroup.coe_add, map_add, Rat.cast_add, mul_add, Circle.exp_add] }
  refine ⟨φ, fun ⟨ℓ, hℓ⟩ => ?_⟩
  have hc : Continuous fun x : ℝ => Circle.exp (ℓ x) :=
    Circle.exp.continuous.comp ℓ.continuous_of_finiteDimensional
  have h1 : (fun x : ℝ => Circle.exp (ℓ x)) = fun _ => 1 :=
    Rat.denseRange_cast.equalizer hc continuous_const <| funext fun q => by
      refine (hℓ ⟨q, trivial⟩).trans ?_
      change Circle.exp (r * (f (q : ℝ) : ℚ)) = 1
      rw [show (q : ℝ) = q • (1 : ℝ) by rw [Rat.smul_def, mul_one], map_smul, hf1, smul_zero,
        Rat.cast_zero, mul_zero, Circle.exp_zero]
  have h3 : Circle.exp Real.pi = 1 := by
    have h4 := (hℓ ⟨√2, trivial⟩).symm.trans (congrFun h1 √2)
    change Circle.exp (r * (f √2 : ℚ)) = 1 at h4
    rwa [div_mul_cancel₀ _ hf0] at h4
  have h4 := congrArg (fun z : Circle => (z : ℂ)) h3
  simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h4
  norm_num at h4

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 2. The orbit of `σ = 1` on the split torus -/

/-- `i_P^G(1)` has central character `1`. -/
theorem gl2_hasCentralChar :
    HasCentralChar ((gl2Data (F := F)).parInd (gl2Orbit (F := F)).D) (gl2Data (F := F)).AG
      fun a => (((CentralCharOn.one (gl2Data (F := F))).toHom a : Circle) : ℂ) :=
  WavePacketChiAudit.hasCentralChar_parInd_of_trivial
    (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one) fun _ v => one_smul ℂ v

/-- `i_P^G(1) ≠ 0`. -/
theorem gl2_nontrivial : Nontrivial ((gl2Data (F := F)).parInd (gl2Orbit (F := F)).D).H :=
  nontrivial_parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one) (1 : ℂ)
    (one_ne_zero (α := ℂ)) fun _ => one_smul ℂ _

/-- **The base point matters**: the orbit of `σ = 1` at `gl2Data`, written with the base point
`σ_{iν₀}` for a suitable `ν₀`, does not have central character `1` at its base point, but
contains a representation with this central character. -/
theorem gl2_shift : ∃ ν₀ : (gl2Orbit (F := F)).L.aMDual,
    let X := (gl2Orbit (F := F)).shift ν₀
    (¬ HasCentralChar ((gl2Data (F := F)).parInd X.D) (gl2Data (F := F)).AG
      fun a => (((CentralCharOn.one (gl2Data (F := F))).toHom a : Circle) : ℂ)) ∧
    ∃ ν, HasCentralChar (X.rep ν) (gl2Data (F := F)).AG
      fun a => (((CentralCharOn.one (gl2Data (F := F))).toHom a : Circle) : ℂ) := by
  have := gl2_nontrivial (F := F)
  obtain ⟨ν₀, -, hν₀⟩ := exists_mem_notMem_of_lt
    (lt_top_iff_ne_top.2 (WavePacketChiAudit.chiSlice_ne_bot_ne_top (gl2Orbit (F := F)).L).2)
  refine ⟨ν₀, fun h => hν₀ fun a => ?_, -ν₀, ?_⟩
  · have : Nontrivial ((gl2Orbit (F := F)).rep ν₀).H :=
      ((gl2Orbit (F := F)).D.twistEquiv _ (gl2Orbit (F := F)).hL ν₀).symm.toEquiv.nontrivial
    have h1 := (ParIndData.hasCentralChar_unramTwist (hL := (gl2Orbit (F := F)).hL)
      gl2_hasCentralChar ν₀ a).symm.trans (h a)
    have h2 := smul_left_injective ℂ one_ne_zero h1
    exact Circle.coe_injective ((mul_one _).symm.trans h2)
  · obtain ⟨U, hU, -⟩ := (gl2Orbit (F := F)).exists_shiftEquiv ν₀ (-ν₀)
    have h : ((gl2Orbit (F := F)).rep (ν₀ + -ν₀)).IsEquivalent _ := ⟨U, hU⟩
    rw [add_neg_cancel] at h
    exact (ParIndData.hasCentralChar_of_mem_chiSlice (hL := (gl2Orbit (F := F)).hL)
      gl2_hasCentralChar (zero_mem _)).of_equiv h

end GSpinGGP.OrbitShiftCheck
