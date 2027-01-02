/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LatticeCharacter
import GSpinGGP.GGP.OrbitShift
import GSpinGGP.Sanity.AxiomRedTeam.Plancherel
import GSpinGGP.Sanity.AxiomRedTeam.SquareIntegrableInduction
import GSpinGGP.Sanity.LpiSmooth
import TauCeti.Topology.Instances.AddCircle.DiscontinuousCharacter

/-!
# Checks of the change of base point of an orbit

* **Extension of characters**: discreteness of `Λ` is necessary in `AddSubgroup.exists_circleExp_eq`
  (`exists_addChar_ne_circleExp`, `Λ = ℝ`).
* **`OrbitDatum.shift` changes the central character of the base point**: the orbit of `σ = 1` at
  `gl2Data`, `M` the split torus, has base points without central character `1` (`gl2_shift`).
* **Sections, operators and wave packets correspond** (`exists_shiftSection_ne_zero`, and
  `gl2_shiftSection` for the orbit above): a smooth section `T` with `T_{ν₀+ν} ≠ 0` gives a smooth
  section on the shifted orbit with a nonzero operator at `ν` and the same wave packet `f ≠ 0`, and
  the operator of `f` is the one of the shifted section.
-/

open GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData GSpinGGP.AxiomRedTeam
open scoped GSpinGGP.Sanity.GL2Instances

noncomputable section

namespace GSpinGGP.OrbitShiftCheck

/-! ## 1. Characters of lattices -/

/-- **Discreteness is necessary**: on `Λ = ℝ` there is a (discontinuous) unitary character that is
not `x ↦ e^{i ℓ(x)}` for a linear form `ℓ`. -/
theorem exists_addChar_ne_circleExp : ∃ φ : AddChar (⊤ : AddSubgroup ℝ) Circle,
    ¬ ∃ ℓ : ℝ →ₗ[ℝ] ℝ, ∀ x : (⊤ : AddSubgroup ℝ), Circle.exp (ℓ x) = φ x := by
  -- pull back a discontinuous character of `ℝ/ℤ`
  obtain ⟨χ, hχ⟩ := AddCircle.exists_monoidHom_circle_not_continuous 1
  let c (x : ℝ) : Multiplicative (AddCircle (1 : ℝ)) := .ofAdd (x : AddCircle (1 : ℝ))
  let φ : AddChar (⊤ : AddSubgroup ℝ) Circle :=
    { toFun := fun x => χ (c x)
      map_zero_eq_one' := map_one χ
      map_add_eq_mul' := fun x y => map_mul χ (c x) (c y) }
  refine ⟨φ, fun ⟨ℓ, hℓ⟩ => hχ ?_⟩
  have h : Continuous fun x : ℝ => χ (c x) :=
    (Circle.exp.continuous.comp ℓ.continuous_of_finiteDimensional).congr fun x => hℓ ⟨x, trivial⟩
  exact (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.2 h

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

/-- **The transport of a nonzero section**: for `π_{ν₀+ν} ≠ 0` there is a smooth section `T` such
that the section `X.shiftSection ν₀ T` is smooth, its operator at `ν` is not `0`, its wave packet
`f` is that of `T` and is not `0`, and `π(f)` is its operator for the representation at `ν` of the
shifted orbit. -/
theorem exists_shiftSection_ne_zero {d : GGPData F} {μ : ∀ X : d.OrbitDatum, X.L.aMDual → ℝ}
    {Θ : Set d.OrbitDatum} (h : IsPlancherel d μ Θ) (X : d.OrbitDatum) (ν₀ ν : X.L.aMDual)
    [Nontrivial (X.rep (ν₀ + ν)).H] :
    ∃ T, X.IsSmoothSection T ∧ (X.shift ν₀).IsSmoothSection (X.shiftSection ν₀ T) ∧
      (X.shift ν₀).op (X.shiftSection ν₀ T) ν ≠ 0 ∧ X.wavePacket (μ X) T ≠ 0 ∧
      (X.shift ν₀).wavePacket (fun ν : X.L.aMDual => μ X (ν₀ + ν)) (X.shiftSection ν₀ T) =
        X.wavePacket (μ X) T ∧
      HasWeakOp ((X.shift ν₀).rep ν)
        ((X.shift ν₀).wavePacket (fun ν : X.L.aMDual => μ X (ν₀ + ν)) (X.shiftSection ν₀ T))
        ((X.shift ν₀).op (X.shiftSection ν₀ T) ν) := by
  obtain ⟨T, hT, hne⟩ := exists_isSmoothSection_op_ne_zero X (ν₀ + ν)
  obtain ⟨U, hU, hUop⟩ := X.exists_shiftEquiv ν₀ ν
  have hw := X.wavePacket_shiftSection ν₀ (h.1 X).2.2
    fun ν _ hγ => hT.isIntertwiningInvariant.map_add hγ ν
  have h1 := (h.2.1 X T hT).2 (ν₀ + ν)
  refine ⟨T, hT, (X.isSmoothSection_shiftSection_iff ν₀).2 hT, fun h0 => hne ?_, fun h0 => hne ?_,
    hw, ?_⟩
  · refine ContinuousLinearMap.ext fun v => U.injective ?_
    rw [← hUop, h0]
    exact (map_zero U).symm
  · rw [h0] at h1
    exact hasWeakOp_unique h1 fun v _ w _ => by simp
  · rw [hw]
    have h2 := @HasWeakOp.of_equiv F _ _ d (X.rep (ν₀ + ν)) ((X.shift ν₀).rep ν)
    have h3 := h2 U hU (f := X.wavePacket (μ X) T) (S := X.op T (ν₀ + ν))
      (S' := (X.shift ν₀).op (X.shiftSection ν₀ T) ν)
    exact h3 (hUop T) h1

/-- The shift of `X` by `ν₀` has a smooth section with a nonzero operator at `ν` and a wave packet
`f ≠ 0` with `π_ν(f) = T_ν`. -/
def HasShiftedWavePacket {d : GGPData F} (X : d.OrbitDatum) (ν₀ ν : X.L.aMDual) : Prop :=
  ∃ (μ : X.L.aMDual → ℝ) (T : X.Section), (X.shift ν₀).IsSmoothSection (X.shiftSection ν₀ T) ∧
    (X.shift ν₀).op (X.shiftSection ν₀ T) ν ≠ 0 ∧
    (X.shift ν₀).wavePacket μ (X.shiftSection ν₀ T) ≠ 0 ∧
    HasWeakOp ((X.shift ν₀).rep ν) ((X.shift ν₀).wavePacket μ (X.shiftSection ν₀ T))
      ((X.shift ν₀).op (X.shiftSection ν₀ T) ν)

private theorem hasShiftedWavePacket {d : GGPData F} (X : d.OrbitDatum)
    [Nontrivial (d.parInd X.D).H] (ν₀ ν : X.L.aMDual) : HasShiftedWavePacket X ν₀ ν := by
  obtain ⟨μ, Θ, h⟩ := exists_isPlancherel d
  have : Nontrivial (X.rep (ν₀ + ν)).H :=
    (X.D.twistEquiv X.L X.hL (ν₀ + ν)).symm.toEquiv.nontrivial
  obtain ⟨T, -, h1, h2, h3, h4, h5⟩ := exists_shiftSection_ne_zero h X ν₀ ν
  rw [← h4] at h3
  refine ⟨fun ν => μ X (ν₀ + ν), T, h1, h2, h3, h5⟩

/-- **The same at `gl2Data`**, for the orbit of `σ = 1` on the split torus and every `ν₀`, `ν`. -/
theorem gl2_shiftSection (ν₀ ν : (gl2Orbit (F := F)).L.aMDual) :
    HasShiftedWavePacket (gl2Orbit (F := F)) ν₀ ν :=
  have := gl2_nontrivial (F := F)
  hasShiftedWavePacket _ ν₀ ν

end GSpinGGP.OrbitShiftCheck
