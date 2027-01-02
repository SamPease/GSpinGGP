/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.PlancherelChi
import GSpinGGP.Sanity.OrbitShift

/-!
# Checks of the Plancherel decomposition with a fixed central character

* **The dichotomy** `ParIndData.exists_hasCentralChar_or`: the alternatives exclude each other
  (`not_hasCentralChar_of_ne`).
* **`ChiPlancherel`**: on a slice with `π_ν ≠ 0` there is a wave packet with `π_ν(f_T) ≠ 0`, so
  `i ≠ j` is necessary in `hasWeakOpChi_of_ne` (`exists_opOfChi_ne_zero`); the orbits are pairwise
  distinct (`eq_of_isEquivalent_chi`); the sums of wave packets are `χ⁻¹`-equivariant, so this
  hypothesis on `f` is necessary in `exists_eq_sum` (`isChiEquivariant_of_eq_sum`).
* **The operators of `f`** in `ChiPlancherel.exists_eq_sum_opOfChi` are not all `0`
  (`exists_eq_sum_opOfChi_ne_zero`).
* **Instance**: `gl2Data`, `M` the split torus, `σ = 1`, `χ = 1` and the measure `measGmodAG`, where
  the decomposition has an orbit with a function `f` and `π(f) ≠ 0` (`gl2_chiPlancherel`).

Not covered: the decomposition without the axiom, and several orbits with one central character.
-/

open MeasureTheory GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData GSpinGGP.AxiomRedTeam
  GSpinGGP.OrbitShiftCheck

noncomputable section

namespace GSpinGGP.PlancherelChiCheck

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-! ## 1. Central characters of the twists -/

/-- The two alternatives of `exists_hasCentralChar_or` exclude each other, if `i_P^G(σ) ≠ 0`. -/
theorem not_hasCentralChar_of_ne {D : d.ParIndData} {L : d.ReducedLeviDatum}
    {hL : d.IsLevi D.FW D.FV L.M} [Nontrivial (d.parInd D).H] {η χ : ↥d.AG →* Circle}
    (hη : HasCentralChar (d.parInd D) d.AG fun a => (η a : ℂ)) {a : ↥d.AG}
    (ha : L.HM (L.ofAG a) = 0) (hne : η a ≠ χ a) (ν₀ : L.aMDual) :
    ¬ HasCentralChar (d.parInd (D.unramTwist L hL ν₀)) d.AG fun a => (χ a : ℂ) := by
  intro h
  have : Nontrivial (d.parInd (D.unramTwist L hL ν₀)).H :=
    (D.twistEquiv L hL ν₀).symm.toEquiv.nontrivial
  have h1 := (ParIndData.hasCentralChar_unramTwist (hL := hL) hη ν₀ a).symm.trans (h a)
  beta_reduce at h1
  rw [L.unitaryUnramChar_apply, ha, L.dualPair_zero_right, Circle.exp_zero, Circle.coe_one,
    one_mul] at h1
  exact hne (Circle.coe_injective (smul_left_injective ℂ one_ne_zero h1))

/-! ## 2. The decomposition -/

variable {χ : CentralCharOn d} {m : Measure d.GmodAG}

/-- **The operators are not all `0`**: for `π_ν ≠ 0`, `ν` in the slice of `𝒪_i`, some wave packet
`f` on `𝒪_i` has `π_ν(f) ≠ 0`.  So `i ≠ j` cannot be dropped in `hasWeakOpChi_of_ne`. -/
theorem exists_opOfChi_ne_zero (A : ChiPlancherel χ m) (i : A.ι) {ν : (A.orbit i).L.aMDual}
    (hν : ν ∈ (A.orbit i).L.chiSlice) [Nontrivial ((A.orbit i).rep ν).H] :
    ∃ T, (A.orbit i).IsSmoothSectionChi T ∧
      opOfChi m ((A.orbit i).rep ν) ((A.orbit i).wavePacketChi (A.μ i) T) ≠ 0 ∧
      ¬ HasWeakOpChi m ((A.orbit i).rep ν) ((A.orbit i).wavePacketChi (A.μ i) T) 0 := by
  obtain ⟨T, hT, hne⟩ := exists_isSmoothSection_op_ne_zero (A.orbit i) ν
  have h := A.hasWeakOpChi i T hT.chi ν hν
  exact ⟨T, hT.chi, h.opOfChi_eq ▸ hne, fun h0 => hne (h.unique h0)⟩

/-- **The orbits are pairwise distinct**: a nonzero representation occurs in one slice only. -/
theorem eq_of_isEquivalent_chi (A : ChiPlancherel χ m) {i j : A.ι} {ν : (A.orbit i).L.aMDual}
    {ν' : (A.orbit j).L.aMDual} (hν : ν ∈ (A.orbit i).L.chiSlice)
    (hν' : ν' ∈ (A.orbit j).L.chiSlice) [Nontrivial ((A.orbit i).rep ν).H]
    (h : ((A.orbit i).rep ν).IsEquivalent ((A.orbit j).rep ν')) : i = j := by
  by_contra hij
  obtain ⟨T, hT, -, hne⟩ := exists_opOfChi_ne_zero A i hν
  obtain ⟨U, hU⟩ := h.symm
  have h1 := @HasWeakOpChi.of_equiv F _ _ d m ((A.orbit j).rep ν') ((A.orbit i).rep ν)
  have h2 := h1 U hU (f := (A.orbit i).wavePacketChi (A.μ i) T) (S := 0) (S' := 0)
  exact hne (h2 (fun _ => (map_zero U).symm) (A.hasWeakOpChi_of_ne i j hij T hT ν' hν'))

/-- **`f(a g) = χ(a)⁻¹ f(g)` is necessary in `exists_eq_sum`.** -/
theorem isChiEquivariant_of_eq_sum (A : ChiPlancherel χ m) {f : ↥d.G → ℂ} (S : Finset A.ι)
    (T : ∀ i, (A.orbit i).Section) (hT : ∀ i ∈ S, (A.orbit i).IsSmoothSectionChi (T i))
    (hf : ∀ g, f g = ∑ i ∈ S, (A.orbit i).wavePacketChi (A.μ i) (T i) g) :
    IsChiEquivariant d χ f := by
  obtain ⟨IW⟩ := d.exists_iwasawaDatum
  intro a g
  rw [hf, hf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (A.wavePacketChi_mem i _ (hT i hi) IW).1 a g

/-- **The decomposition `exists_eq_sum_opOfChi` of a function `f` with `π_ν(f) ≠ 0`**: the orbit of
`π_ν` occurs in the sum, and `π_ν(f)` is the value of its section. -/
theorem exists_eq_sum_opOfChi_ne_zero (A : ChiPlancherel χ m) (i : A.ι)
    {ν : (A.orbit i).L.aMDual} (hν : ν ∈ (A.orbit i).L.chiSlice)
    [Nontrivial ((A.orbit i).rep ν).H] (IW : d.IwasawaDatum) :
    ∃ f ∈ d.HCSchwartzChi χ IW, ∃ (S : Finset A.ι) (T : ∀ i, (A.orbit i).Section), i ∈ S ∧
      (∀ g, f g = ∑ i ∈ S, (A.orbit i).wavePacketChi (A.μ i) (T i) g) ∧
      opOfChi m ((A.orbit i).rep ν) f = (A.orbit i).op (T i) ν ∧ (A.orbit i).op (T i) ν ≠ 0 := by
  obtain ⟨T₀, hT₀, hne, hne0⟩ := exists_opOfChi_ne_zero A i hν
  have hf := A.wavePacketChi_mem i _ hT₀ IW
  obtain ⟨S, T, -, hfS, h1, h2⟩ := A.exists_eq_sum_opOfChi hf
  have hi : i ∈ S := by_contra fun hi => hne0 (h2 i hi ν hν)
  have h3 := (h1 i hi ν hν).opOfChi_eq
  exact ⟨_, hf, S, T, hi, hfS, h3, h3 ▸ hne⟩

/-! ## 3. An instance at a proper parabolic subgroup -/

/-- The decomposition exists for the measure `measGmodAG` on `A_G(F)\G(F)`. -/
theorem nonempty_chiPlancherel_measGmodAG (χ : CentralCharOn d) :
    Nonempty (ChiPlancherel χ d.measGmodAG) :=
  nonempty_chiPlancherel χ _

/-- **At `gl2Data`, `χ = 1`, the measure `measGmodAG`**: the decomposition exists, and has an orbit
`𝒪_i` with a representation `π` equivalent to the one induced from `σ = 1` on the split torus, and a
function `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)` in whose decomposition `𝒪_i` occurs, with `π(f) = T_i(ν) ≠ 0`. -/
theorem gl2_chiPlancherel (IW : (gl2Data (F := F)).IwasawaDatum) :
    ∃ A : ChiPlancherel (CentralCharOn.one (gl2Data (F := F))) (gl2Data (F := F)).measGmodAG,
      ∃ i, ∃ ν ∈ (A.orbit i).L.chiSlice,
        ((gl2Data (F := F)).parInd (gl2Orbit (F := F)).D).IsEquivalent ((A.orbit i).rep ν) ∧
        ∃ f ∈ (gl2Data (F := F)).HCSchwartzChi (CentralCharOn.one _) IW,
          ∃ (S : Finset A.ι) (T : ∀ i, (A.orbit i).Section), i ∈ S ∧
            (∀ g, f g = ∑ i ∈ S, (A.orbit i).wavePacketChi (A.μ i) (T i) g) ∧
            opOfChi (gl2Data (F := F)).measGmodAG ((A.orbit i).rep ν) f = (A.orbit i).op (T i) ν ∧
            (A.orbit i).op (T i) ν ≠ 0 := by
  obtain ⟨A⟩ := nonempty_chiPlancherel_measGmodAG (CentralCharOn.one (gl2Data (F := F)))
  obtain ⟨i, ν, hν, h⟩ := A.exists_isEquivalent gl2Orbit gl2_hasCentralChar
  have := gl2_nontrivial (F := F)
  have : Nontrivial ((A.orbit i).rep ν).H := h.choose.symm.toEquiv.nontrivial
  exact ⟨A, i, ν, hν, h, exists_eq_sum_opOfChi_ne_zero A i hν IW⟩

end GSpinGGP.PlancherelChiCheck
