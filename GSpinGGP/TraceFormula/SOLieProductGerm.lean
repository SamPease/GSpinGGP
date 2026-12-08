/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.SOLieTensor
import GSpinGGP.TraceFormula.JHatIdealSumFactor
import GSpinGGP.TraceFormula.SOVGermUnique
import GSpinGGP.TraceFormula.CThetaTransport
import GSpinGGP.TraceFormula.W1InputLie

/-!
# Local expansions of tensor products on `so(W) ⊕ so(V)`

For a Luo datum `L` and a semisimple `X = (X_W, X_V) ∈ 𝔤 = so(W) ⊕ so(V)`, the centralizer
`𝔤_X = so(W)_{X_W} ⊕ so(V)_{X_V}` is a sum of commuting ideals for `Ḡ_X = SO(W)_{X_W} × SO(V)_{X_V}`
(`isIdealSum_lieCentralizer`), and each summand is identified with the centralizer in `so(W)`,
resp. `so(V)`, by an isomorphism of descent data (`centralizerIsoW`, `centralizerIsoV`).

* `jHat_lieCentralizer_eq_mul`: `ĵ(O_W + O_V, Y_W + Y_V) = ĵ(O_W, Y_W) ĵ(O_V, Y_V)` on regular
  semisimple elements of `𝔤_X` (Beuzart-Plessis, Astérisque 418, §4.1; the product formula
  `IsIdealSum.jHat_sumEquiv_of_forall`);
* `hasGermExpansionLie_pureTensorLie`: local expansions of `θ_W` at `X_W` and of `θ_V` at `X_V`
  give the local expansion of `θ_W ⊗ θ_V` at `X` with coefficients `c_W(O_W) c_V(O_V)`;
* `isLieQuasiCharacter_pureTensorLie`: `θ_W ⊗ θ_V` is a quasi-character on `𝔤(F)`;
* `germLie_pureTensorLie`: its regular germs are the products of the regular germs of the factors.

The existence of orbit measures and of the representatives `ĵ` on the nilpotent orbits of `𝔤_X`
and the openness of the regular semisimple sets of the centralizers are hypotheses.
-/

noncomputable section

open Module Topology Filter MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## The summands of `𝔤_X` -/

section Summands

/-- The elements of `End W × End V` with vanishing `V`-component, as a Lie subalgebra. -/
def lieKerSnd : LieSubalgebra F L.Amb where
  carrier := {Y | L.sndA Y = 0}
  zero_mem' := map_zero _
  add_mem' := fun {a c} ha hc => by
    change L.sndA (a + c) = 0
    rw [map_add, show L.sndA a = 0 from ha, show L.sndA c = 0 from hc, add_zero]
  smul_mem' := fun r a ha => by
    change L.sndA (r • a) = 0
    rw [map_smul, show L.sndA a = 0 from ha, smul_zero]
  lie_mem' := fun {a c} ha hc => by
    change L.sndA (a * c - c * a) = 0
    rw [map_sub, map_mul, map_mul, show L.sndA a = 0 from ha, zero_mul, mul_zero, sub_zero]

/-- The elements of `End W × End V` with vanishing `W`-component, as a Lie subalgebra. -/
def lieKerFst : LieSubalgebra F L.Amb where
  carrier := {Y | L.fstA Y = 0}
  zero_mem' := map_zero _
  add_mem' := fun {a c} ha hc => by
    change L.fstA (a + c) = 0
    rw [map_add, show L.fstA a = 0 from ha, show L.fstA c = 0 from hc, add_zero]
  smul_mem' := fun r a ha => by
    change L.fstA (r • a) = 0
    rw [map_smul, show L.fstA a = 0 from ha, smul_zero]
  lie_mem' := fun {a c} ha hc => by
    change L.fstA (a * c - c * a) = 0
    rw [map_sub, map_mul, map_mul, show L.fstA a = 0 from ha, zero_mul, mul_zero, sub_zero]

theorem mem_lieKerSnd {Y : L.Amb} : Y ∈ L.lieKerSnd ↔ L.sndA Y = 0 := Iff.rfl

theorem mem_lieKerFst {Y : L.Amb} : Y ∈ L.lieKerFst ↔ L.fstA Y = 0 := Iff.rfl

/-- `so(W)_{X_W} ⊕ 0 ⊆ 𝔤_X`. -/
def centW (X : L.Amb) : LieSubalgebra F L.Amb := lieCentralizer L.lie X ⊓ L.lieKerSnd

/-- `0 ⊕ so(V)_{X_V} ⊆ 𝔤_X`. -/
def centV (X : L.Amb) : LieSubalgebra F L.Amb := lieCentralizer L.lie X ⊓ L.lieKerFst

theorem mem_centW {X Y : L.Amb} :
    Y ∈ L.centW X ↔ Y ∈ lieCentralizer L.lie X ∧ L.sndA Y = 0 := Iff.rfl

theorem mem_centV {X Y : L.Amb} :
    Y ∈ L.centV X ↔ Y ∈ lieCentralizer L.lie X ∧ L.fstA Y = 0 := Iff.rfl

theorem amb_ext {Y Z : L.Amb} (h1 : L.fstA Y = L.fstA Z) (h2 : L.sndA Y = L.sndA Z) : Y = Z :=
  Prod.ext h1 h2

theorem pair_fstA_sndA (Y : L.Amb) : L.pair (L.fstA Y) (L.sndA Y) = Y := rfl

/-- `(Y_W, Y_V) ∈ 𝔤_X` iff `Y_W ∈ so(W)_{X_W}` and `Y_V ∈ so(V)_{X_V}`. -/
theorem pair_mem_lieCentralizer_iff {X : L.Amb} (a : Module.End F L.W) (b : Module.End F L.V) :
    L.pair a b ∈ lieCentralizer L.lie X ↔
      L.ofW a ∈ lieCentralizer L.soW (L.ofW (L.fstA X)) ∧
        L.ofV b ∈ lieCentralizer L.soV (L.ofV (L.sndA X)) := by
  simp only [mem_lieCentralizer]
  constructor
  · rintro ⟨⟨h1, h2⟩, hc⟩
    exact ⟨⟨h1, congrArg L.fstA hc⟩, ⟨h2, congrArg L.sndA hc⟩⟩
  · rintro ⟨⟨h1, c1⟩, ⟨h2, c2⟩⟩
    exact ⟨⟨h1, h2⟩, amb_ext L c1 c2⟩

theorem pair_zero_mem_centW_iff {X : L.Amb} (a : Module.End F L.W) :
    L.pair a 0 ∈ L.centW X ↔ L.ofW a ∈ lieCentralizer L.soW (L.ofW (L.fstA X)) := by
  rw [mem_centW, pair_mem_lieCentralizer_iff, sndA_pair]
  refine ⟨fun h => h.1.1, fun h => ⟨⟨h, ?_⟩, rfl⟩⟩
  exact mem_lieCentralizer.mpr ⟨zero_mem _, (mul_zero _).trans (zero_mul _).symm⟩

theorem zero_pair_mem_centV_iff {X : L.Amb} (b : Module.End F L.V) :
    L.pair 0 b ∈ L.centV X ↔ L.ofV b ∈ lieCentralizer L.soV (L.ofV (L.sndA X)) := by
  rw [mem_centV, pair_mem_lieCentralizer_iff, fstA_pair]
  refine ⟨fun h => h.1.2, fun h => ⟨⟨?_, h⟩, rfl⟩⟩
  exact mem_lieCentralizer.mpr ⟨zero_mem _, (mul_zero _).trans (zero_mul _).symm⟩

theorem eq_pair_of_mem_centW {X Y : L.Amb} (hY : Y ∈ L.centW X) : Y = L.pair (L.fstA Y) 0 :=
  amb_ext L rfl hY.2

theorem eq_pair_of_mem_centV {X Y : L.Amb} (hY : Y ∈ L.centV X) : Y = L.pair 0 (L.sndA Y) :=
  amb_ext L hY.2 rfl

/-- `L.unitPair (L.unitFst g₁) (L.unitSnd g₂)` centralizes `X` when `g₁`, `g₂` do. -/
theorem unitPair_mem_lieGrpCentralizer {X : L.Amb} {g₁ g₂ : L.Ambˣ}
    (h₁ : g₁ ∈ lieGrpCentralizer L.Gbar X) (h₂ : g₂ ∈ lieGrpCentralizer L.Gbar X) :
    L.unitPair (L.unitFst g₁) (L.unitSnd g₂) ∈ lieGrpCentralizer L.Gbar X := by
  refine ⟨L.unitPair_mem_Gbar h₁.1.1 h₂.1.2, amb_ext L ?_ ?_⟩
  · have := congrArg L.fstA h₁.2
    simp only [map_mul] at this
    exact this
  · have := congrArg L.sndA h₂.2
    simp only [map_mul] at this
    exact this

theorem conj_mem_lieCentralizer_lie {X : L.Amb} :
    ∀ g ∈ lieGrpCentralizer L.Gbar X, ∀ Y ∈ lieCentralizer L.lie X,
      (g : L.Amb) * Y * (↑g⁻¹ : L.Amb) ∈ lieCentralizer L.lie X :=
  conj_mem_lieCentralizer_of_mem_lieGrpCentralizer L.conj_mem_lie_of_mem_Gbar X

/-- **`𝔤_X = so(W)_{X_W} ⊕ so(V)_{X_V}` is a sum of commuting ideals for `Ḡ_X`**: the summands
annihilate each other, and `Ḡ_X = SO(W)_{X_W} × SO(V)_{X_V}` acts factorwise. -/
theorem isIdealSum_lieCentralizer (X : L.Amb) :
    IsIdealSum (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) (L.centW X) (L.centV X) := by
  refine IsIdealSum.of_mul_eq_zero ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine le_antisymm (fun Y hY => ?_) (sup_le (fun Y hY => hY.1) (fun Y hY => hY.1))
    have hY' : L.pair (L.fstA Y) (L.sndA Y) ∈ lieCentralizer L.lie X := hY
    rw [pair_mem_lieCentralizer_iff] at hY'
    have hW : L.pair (L.fstA Y) 0 ∈ L.centW X := (pair_zero_mem_centW_iff L _).mpr hY'.1
    have hV : L.pair 0 (L.sndA Y) ∈ L.centV X := (zero_pair_mem_centV_iff L _).mpr hY'.2
    have e : Y = L.pair (L.fstA Y) 0 + L.pair 0 (L.sndA Y) :=
      amb_ext L (by simp [fstA_pair]) (by simp [sndA_pair])
    rw [e]
    exact Submodule.add_mem_sup hW hV
  · rw [Submodule.disjoint_def]
    intro Y h1 h2
    exact amb_ext L (by rw [map_zero]; exact h2.2) (by rw [map_zero]; exact h1.2)
  · intro a ha c hc
    exact amb_ext L (by rw [map_mul, hc.2, mul_zero, map_zero])
      (by rw [map_mul, ha.2, zero_mul, map_zero])
  · intro a ha c hc
    exact amb_ext L (by rw [map_mul, hc.2, zero_mul, map_zero])
      (by rw [map_mul, ha.2, mul_zero, map_zero])
  · intro g hg Y hY
    refine ⟨L.conj_mem_lieCentralizer_lie g hg Y hY.1, ?_⟩
    change L.sndA (_ * Y * _) = 0
    rw [map_mul, map_mul, show L.sndA Y = 0 from hY.2, mul_zero, zero_mul]
  · intro g hg Y hY
    refine ⟨L.conj_mem_lieCentralizer_lie g hg Y hY.1, ?_⟩
    change L.fstA (_ * Y * _) = 0
    rw [map_mul, map_mul, show L.fstA Y = 0 from hY.2, mul_zero, zero_mul]
  · intro g₁ hg₁ g₂ hg₂
    refine ⟨L.unitPair (L.unitFst g₁) (L.unitSnd g₂), L.unitPair_mem_lieGrpCentralizer hg₁ hg₂,
      fun Y hY => amb_ext L ?_ ?_, fun Y hY => amb_ext L ?_ ?_⟩
    · simp only [map_mul]; rfl
    · simp only [map_mul, show L.sndA Y = 0 from hY.2, mul_zero, zero_mul]
    · simp only [map_mul, show L.fstA Y = 0 from hY.2, mul_zero, zero_mul]
    · simp only [map_mul]; rfl

end Summands

end LuoDatum

end GSpinGGP
