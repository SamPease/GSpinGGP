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

* `jHat_nilOrbitSum`: `ĵ(O_W + O_V, Y_W + Y_V) = ĵ(O_W, Y_W) ĵ(O_V, Y_V)` on regular
  semisimple elements of `𝔤_X` (Beuzart-Plessis, Astérisque 418, §4.1; the product formula
  `IsIdealSum.jHat_sumEquiv_of_forall`);
* `hasGermExpansionLie_pureTensorLie`: local expansions of `θ_W` at `X_W` and of `θ_V` at `X_V`
  give the local expansion of `θ_W ⊗ θ_V` at `X` with coefficients `c_W(O_W) c_V(O_V)`;
* `isLieQuasiCharacter_pureTensorLie`: `θ_W ⊗ θ_V` is a quasi-character on `𝔤(F)`;
* `germLie_pureTensorLie`: its regular germs are the products of the regular germs of the factors.
* `germLie_unique_SOV_of_isRegularSS`, `germLie_unique_SOW_of_isRegularSS`: uniqueness of the
  regular germ in one factor when the other component is regular semisimple.

The existence of orbit measures and of the representatives `ĵ` on the nilpotent orbits of `𝔤_X`
and the openness of the regular semisimple sets of the centralizers are hypotheses.
-/

noncomputable section

open Module Topology Filter MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

namespace GSpinGGP


/-! ## The zero orbit on an abelian Lie algebra -/

section ZeroOrbit

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {A : Type*} [Ring A] [Algebra F A]
  [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]

/-- **`ĵ(0, X) = 1` at regular semisimple `X`**, when `b|_𝔤` is nondegenerate and `𝔤_reg` is
open: the constant `1` represents `f ↦ f̂(0)` (`isJHat_zeroOrbit_one`), and two representatives
agree on the open regular set (`eqOn_of_isJHat`). -/
theorem jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A)
    (b : LinearMap.BilinForm F A) (ψ : NontrivialAddChar F)
    (hnd : (restrictForm 𝔤 b).Nondegenerate) (hopen : IsOpen {Y : ↥𝔤 | IsRegularSS 𝔤 (Y : A)})
    {X : A} (hX : X ∈ 𝔤) (hXr : IsRegularSS 𝔤 X) :
    jHat G 𝔤 b ψ (HypVAux.zeroOrbit G 𝔤) X = 1 := by
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔤
  haveI := isModuleTopology_lieSubalgebra 𝔤
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔤
  have hsd := isSelfDual_selfDualHaar_of_nondegenerate 𝔤 hnd ψ
  haveI := hsd.1
  have hj1 : IsJHat G 𝔤 b ψ (HypVAux.zeroOrbit G 𝔤) (fun _ => 1) :=
    HypVAux.isJHat_zeroOrbit_one G 𝔤 b ψ
  have hex : ∃ j, IsJHat G 𝔤 b ψ (HypVAux.zeroOrbit G 𝔤) j := ⟨_, hj1⟩
  unfold jHat
  rw [dite_eq_left hex, dite_eq_left hX]
  exact eqOn_of_isJHat hsd hex.choose_spec hj1 hopen le_rfl
    (show (⟨X, hX⟩ : ↥𝔤) ∈ {Y : ↥𝔤 | IsRegularSS 𝔤 (Y : A)} from hXr)

omit [PAdicField F] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A] in
/-- **On an abelian `𝔤` the zero orbit is regular**: every centralizer is `𝔤`, so
`rank 𝔤 = dim 𝔤 = dim 𝔤_0`. -/
theorem zeroOrbit_mem_nilReg_of_isLieAbelian {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) (hab : IsLieAbelian 𝔤) :
    HypVAux.zeroOrbit G 𝔤 ∈ NilReg G 𝔤 := by
  refine (mk_mem_nilReg_iff hG _).mpr ?_
  have hc : ∀ X : ↥𝔤, lieCentralizer 𝔤 (X : A) = 𝔤 := fun X => by
    ext Y
    rw [mem_lieCentralizer]
    exact ⟨fun h => h.1, fun h => ⟨h, isLieAbelian_iff_forall_commute.mp hab _ X.2 _ h⟩⟩
  refine ⟨zero_mem _, IsNilpotent.zero, ?_⟩
  have hr : lieRank 𝔤 = Module.finrank F ↥𝔤 := by
    have hf : ∀ X : ↥𝔤, Module.finrank F ↥(lieCentralizer 𝔤 (X : A)) = Module.finrank F ↥𝔤 :=
      fun X => by rw [hc X]
    unfold lieRank
    simp only [hf, ciInf_const]
  rw [hr, lieCentralizer_zero]

end ZeroOrbit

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

/-! ## The exponential near `0` and local surjectivity of the orbit charts -/

section ExpLog

/-- **`e^Y ∈ Ḡ(F)` for `Y ∈ so(W) ⊕ so(V)` near `0`**: on each factor `e^{Y_W} ∈ SO(W)(F)`,
`e^{Y_V} ∈ SO(V)(F)` (`eventually_exists_SOW_eq_expA`, `eventually_exists_SOV_eq_expA`), and the
exponential of `End W × End V` is computed factorwise (`eventually_map_expA`). -/
theorem eventually_exists_Gbar_eq_expA :
    ∀ᶠ Y in 𝓝 (0 : L.Amb), Y ∈ L.lie → ∃ g ∈ L.Gbar, ((g : L.Ambˣ) : L.Amb) = expA F Y := by
  have hcf : Continuous (L.fstA.toLinearMap : L.Amb →ₗ[F] L.EndW) :=
    IsModuleTopology.continuous_of_linearMap _
  have hcs : Continuous (L.sndA.toLinearMap : L.Amb →ₗ[F] L.EndV) :=
    IsModuleTopology.continuous_of_linearMap _
  have e1 := (hcf.tendsto' 0 0 (map_zero _)).eventually L.eventually_exists_SOW_eq_expA
  have e2 := (hcs.tendsto' 0 0 (map_zero _)).eventually L.eventually_exists_SOV_eq_expA
  letI : TopologicalSpace (Module.End F L.W) := L.instTopologicalSpaceEndW
  letI : TopologicalSpace (Module.End F L.V) := L.instTopologicalSpaceEndV
  haveI : IsModuleTopology F (Module.End F L.W) := ⟨rfl⟩
  haveI : IsModuleTopology F (Module.End F L.V) := ⟨rfl⟩
  have hf := eventually_map_expA (F := F) (A := L.Amb) L.fstA.toLinearMap
    (fun X n => map_pow L.fstA X n)
  have hs := eventually_map_expA (F := F) (A := L.Amb) L.sndA.toLinearMap
    (fun X n => map_pow L.sndA X n)
  filter_upwards [hf, hs, e1, e2] with Y h1 h2 k1 k2 hY
  obtain ⟨a, ha, hae⟩ := k1 hY.1
  obtain ⟨b, hb, hbe⟩ := k2 hY.2
  refine ⟨L.unitPair a b, L.unitPair_mem_Gbar ha hb, amb_ext L ?_ ?_⟩
  · change ((a : L.EndWˣ) : L.EndW) = L.fstA (expA F Y)
    have := h1
    simp only [AlgHom.toLinearMap_apply] at this
    rw [this]
    exact hae
  · change ((b : L.EndVˣ) : L.EndV) = L.sndA (expA F Y)
    have := h2
    simp only [AlgHom.toLinearMap_apply] at this
    rw [this]
    exact hbe

/-- **The orbit charts of `𝔤_X` are locally onto** (`eventually_conj_eq_orbitMap`, with the
exponential and logarithm of `Ḡ_X` near `1`). -/
theorem eventually_conj_eq_orbitMap_lieCentralizer (X : L.Amb) :
    ∀ Z : ↥(lieCentralizer L.lie X), ∀ C : Submodule F ↥(lieCentralizer L.lie X),
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(lieCentralizer L.lie X) Z)) →
      ∀ U ∈ 𝓝 (0 : L.Amb),
      ∀ᶠ k : ↥(lieGrpCentralizer L.Gbar X) in 𝓝 1, ∃ Y : ↥C,
        ((Y : ↥(lieCentralizer L.lie X)) : L.Amb) ∈ U ∧
        ((k : L.Ambˣ) : L.Amb) * (Z : L.Amb) * (((k : L.Ambˣ)⁻¹ : L.Ambˣ) : L.Amb) =
          orbitMap F (Z : L.Amb) ((Y : ↥(lieCentralizer L.lie X)) : L.Amb) :=
  fun Z C hC _ hU => eventually_conj_eq_orbitMap F
    (eventually_expA_mem_lieGrpCentralizer L.eventually_exists_Gbar_eq_expA X)
    (eventually_mem_lieCentralizer_of_expA_mem_lieGrpCentralizer L.eventually_mem_lie_of_expA_mem X)
    Z C hC hU

/-- **The logarithm of `SO(W)(F)` near `1` lies in `so(W)`** (the twin of
`eventually_mem_soV_of_expA_mem`). -/
theorem eventually_mem_soW_of_expA_mem :
    ∀ᶠ Y in 𝓝 (0 : L.EndW), ∀ g ∈ L.SOW, ((g : L.EndWˣ) : L.EndW) = expA F Y → Y ∈ L.soW := by
  letI : TopologicalSpace (Module.End F L.W) := L.instTopologicalSpaceEndW
  haveI : IsModuleTopology F (Module.End F L.W) := ⟨rfl⟩
  have hsk := eventually_isAdjointPair_neg_of_isOrthogonal_expA (F := F) (U := L.W) (bform L.QW)
  filter_upwards [hsk] with Y hY g hg hgY
  change L.asW Y ∈ (bform L.QW).skewAdjointSubmodule
  rw [LinearMap.mem_skewAdjointSubmodule]
  refine hY ?_
  have := isOrthogonal_of_mem_SOu hg
  change (bform L.QW).IsOrthogonal (L.asW (expA F Y))
  rw [← hgY]
  exact this

/-- Conjugation by `SO(W)(F)` preserves `so(W)` (the twin of `conj_mem_soV`). -/
theorem conj_mem_soW : ∀ g ∈ L.SOW, ∀ Y ∈ L.soW,
    ((g : L.EndWˣ) : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW) ∈ L.soW := by
  intro g hg Y hY
  have h := conj_mem_skewAdjoint (u := g⁻¹) (inv_mem hg) hY
  have e : ((g⁻¹⁻¹ : L.EndWˣ) : L.EndW) = (g : L.EndW) := congrArg Units.val (inv_inv g)
  change ((g⁻¹⁻¹ : L.EndWˣ) : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW) ∈ L.soW at h
  rwa [e] at h

/-- **Orbit measures on centralizers in `so(W)` are unique** (the twin of
`isOrbitMeasure_unique_soV`). -/
theorem isOrbitMeasure_unique_soW (X : L.EndW) {b : LinearMap.BilinForm F L.EndW}
    {ψ : NontrivialAddChar F}
    {O : NilOrbit (lieGrpCentralizer L.SOW X) (lieCentralizer L.soW X)}
    {μ ν : Measure ↥(lieCentralizer L.soW X)}
    (hμ : IsOrbitMeasure (lieGrpCentralizer L.SOW X) (lieCentralizer L.soW X) b ψ O μ)
    (hν : IsOrbitMeasure (lieGrpCentralizer L.SOW X) (lieCentralizer L.soW X) b ψ O ν) :
    μ = ν :=
  isOrbitMeasure_unique_lieCentralizer L.conj_mem_soW L.eventually_exists_SOW_eq_expA
    L.eventually_mem_soW_of_expA_mem X hμ hν

end ExpLog

/-! ## The summands as centralizers in `so(W)` and `so(V)` -/

section Iso

/-- `X_W ∈ End W`, the `W`-component of `X`. -/
abbrev compW (X : L.Amb) : L.EndW := L.ofW (L.fstA X)

/-- `X_V ∈ End V`, the `V`-component of `X`. -/
abbrev compV (X : L.Amb) : L.EndV := L.ofV (L.sndA X)

theorem fstA_mem_of_mem_centW {X Y : L.Amb} (hY : Y ∈ L.centW X) :
    L.ofW (L.fstA Y) ∈ lieCentralizer L.soW (L.compW X) :=
  ((L.pair_mem_lieCentralizer_iff (L.fstA Y) (L.sndA Y)).mp hY.1).1

theorem sndA_mem_of_mem_centV {X Y : L.Amb} (hY : Y ∈ L.centV X) :
    L.ofV (L.sndA Y) ∈ lieCentralizer L.soV (L.compV X) :=
  ((L.pair_mem_lieCentralizer_iff (L.fstA Y) (L.sndA Y)).mp hY.1).2

/-- `fstA(e^Y) = e^{fstA Y}` and `fstA(e^{-Y}) = e^{-fstA Y}` for `Y` near `0`. -/
theorem eventually_fstA_expA :
    ∀ᶠ Y in 𝓝 (0 : L.Amb), L.ofW (L.fstA (expA F Y)) = expA F (L.ofW (L.fstA Y)) ∧
      L.ofW (L.fstA (expA F (-Y))) = expA F (-L.ofW (L.fstA Y)) := by
  letI : TopologicalSpace (Module.End F L.W) := L.instTopologicalSpaceEndW
  haveI : IsModuleTopology F (Module.End F L.W) := ⟨rfl⟩
  have hf := eventually_map_expA (F := F) (A := L.Amb) L.fstA.toLinearMap
    (fun X n => map_pow L.fstA X n)
  have hneg := (continuous_neg.tendsto' (0 : L.Amb) 0 neg_zero).eventually hf
  filter_upwards [hf, hneg] with Y h1 h2
  refine ⟨h1, ?_⟩
  have e := h2
  simp only [AlgHom.toLinearMap_apply, map_neg] at e
  exact e

/-- `sndA(e^Y) = e^{sndA Y}` and `sndA(e^{-Y}) = e^{-sndA Y}` for `Y` near `0`. -/
theorem eventually_sndA_expA :
    ∀ᶠ Y in 𝓝 (0 : L.Amb), L.ofV (L.sndA (expA F Y)) = expA F (L.ofV (L.sndA Y)) ∧
      L.ofV (L.sndA (expA F (-Y))) = expA F (-L.ofV (L.sndA Y)) := by
  letI : TopologicalSpace (Module.End F L.V) := L.instTopologicalSpaceEndV
  haveI : IsModuleTopology F (Module.End F L.V) := ⟨rfl⟩
  have hf := eventually_map_expA (F := F) (A := L.Amb) L.sndA.toLinearMap
    (fun X n => map_pow L.sndA X n)
  have hneg := (continuous_neg.tendsto' (0 : L.Amb) 0 neg_zero).eventually hf
  filter_upwards [hf, hneg] with Y h1 h2
  refine ⟨h1, ?_⟩
  have e := h2
  simp only [AlgHom.toLinearMap_apply, map_neg] at e
  exact e

/-- **The summand `so(W)_{X_W} ⊕ 0` of `𝔤_X` is `so(W)_{X_W}`, as descent data**: the projection
`(Y_W, 0) ↦ Y_W` with `Ḡ_X → SO(W)_{X_W}`, `(g_W, g_V) ↦ g_W` (onto, `(h, 1) ↦ h`). -/
def centralizerIsoW (X : L.Amb) :
    CentralizerIso (lieGrpCentralizer L.Gbar X) (L.centW X) L.traceForm
      (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)) L.bW 1 1 where
  lin := (L.fstA.toLinearMap : L.Amb →ₗ[F] L.EndW)
  bijOn := by
    refine ⟨fun Y hY => ?_, fun Y hY Z hZ h => ?_, fun a ha => ?_⟩
    · exact mem_lieCentralizer_units_one.mpr
        (L.fstA_mem_of_mem_centW (mem_lieCentralizer_units_one.mp hY))
    · exact amb_ext L h ((mem_lieCentralizer_units_one.mp hY).2.trans
        (mem_lieCentralizer_units_one.mp hZ).2.symm)
    · exact ⟨L.pair a 0, mem_lieCentralizer_units_one.mpr
        ((L.pair_zero_mem_centW_iff a).mpr (mem_lieCentralizer_units_one.mp ha)), rfl⟩
  map_commutator := fun Y _ Z _ => by
    change L.fstA (Y * Z - Z * Y) = L.fstA Y * L.fstA Z - L.fstA Z * L.fstA Y
    rw [map_sub, map_mul, map_mul]
  map_bilin := fun Y hY Z hZ => by
    rw [mem_lieCentralizer_units_one] at hY hZ
    change L.bW (L.ofW (L.fstA Y)) (L.ofW (L.fstA Z)) = L.traceForm Y Z
    rw [L.eq_pair_of_mem_centW hY, L.eq_pair_of_mem_centW hZ, traceForm_pair]
    simp only [fstA_pair]
    change _ = _ + L.bV 0 0
    rw [LinearMap.map_zero₂, add_zero]
  isNilpotent_iff := fun Y hY => by
    rw [mem_lieCentralizer_units_one] at hY
    constructor
    · rintro ⟨n, hn⟩
      have hn' : L.fstA Y ^ n = 0 := hn
      refine ⟨n + 1, amb_ext L ?_ ?_⟩
      · change L.fstA (Y ^ (n + 1)) = 0
        rw [map_pow, pow_succ, hn', zero_mul]
      · rw [map_pow, show L.sndA Y = 0 from hY.2, zero_pow n.succ_ne_zero, map_zero]
    · exact fun h => h.map L.fstA
  isRegularSS_iff := fun Y hY => by
    rw [mem_lieCentralizer_units_one] at hY
    rw [Units.val_one, lieCentralizer_one, Units.val_one, lieCentralizer_one]
    unfold IsRegularSS
    refine and_congr ⟨fun h => ?_, fun h => isSS_algHom L.fstA h⟩ ?_
    · have h2 : IsSS F (L.sndA Y) := by rw [show L.sndA Y = 0 from hY.2]; exact isSS_zero F
      exact isSS_prod (Y := (L.fstA Y, L.sndA Y)) h h2
    · rw [isLieAbelian_iff_forall_commute, isLieAbelian_iff_forall_commute]
      have m1 : ∀ Z ∈ lieCentralizer (L.centW X) Y,
          L.ofW (L.fstA Z) ∈ lieCentralizer (lieCentralizer L.soW (L.compW X)) (L.ofW (L.fstA Y)) :=
        fun Z hZ => mem_lieCentralizer.mpr ⟨L.fstA_mem_of_mem_centW (mem_lieCentralizer.mp hZ).1,
          by have := congrArg L.fstA (mem_lieCentralizer.mp hZ).2; rw [map_mul, map_mul] at this
             exact this⟩
      have m2 : ∀ c, c ∈ lieCentralizer (lieCentralizer L.soW (L.compW X)) (L.ofW (L.fstA Y)) →
          L.pair c 0 ∈ lieCentralizer (L.centW X) Y := by
        intro c hc
        obtain ⟨hc1, hc2⟩ := mem_lieCentralizer.mp hc
        refine mem_lieCentralizer.mpr ⟨(L.pair_zero_mem_centW_iff c).mpr hc1, ?_⟩
        refine amb_ext L ?_ ?_
        · simp only [map_mul]; exact hc2
        · simp only [map_mul, show L.sndA Y = 0 from hY.2, mul_zero, zero_mul]
      constructor
      · intro h Z₁ h₁ Z₂ h₂
        refine amb_ext L ?_ ?_
        · simp only [map_mul]; exact h _ (m1 Z₁ h₁) _ (m1 Z₂ h₂)
        · simp only [map_mul, show L.sndA Z₁ = 0 from (mem_lieCentralizer.mp h₁).1.2, zero_mul,
            mul_zero]
      · intro h c₁ h₁ c₂ h₂
        have := congrArg L.fstA (h _ (m2 c₁ h₁) _ (m2 c₂ h₂))
        rw [map_mul, map_mul] at this
        exact this
  map_orbitMap := by
    refine ⟨_, L.eventually_fstA_expA, fun Z _ Y _ hY => ?_⟩
    change L.ofW (L.fstA (expA F Y * Z * expA F (-Y))) =
      expA F (L.ofW (L.fstA Y)) * L.ofW (L.fstA Z) * expA F (-L.ofW (L.fstA Y))
    rw [← hY.1, ← hY.2, map_mul, map_mul]
    rfl
  grp := fun g => L.unitFst g
  grp_mapsTo := fun g hg => by
    rw [grpCentralizer_one] at hg ⊢
    exact ⟨hg.1.1, by have := congrArg L.fstA hg.2; rw [map_mul, map_mul] at this; exact this⟩
  grp_surjOn := fun h hh => by
    rw [grpCentralizer_one] at hh
    refine ⟨L.unitPair h 1, ?_, L.unitFst_unitPair h 1⟩
    rw [grpCentralizer_one]
    refine ⟨L.unitPair_mem_Gbar hh.1 (one_mem _), amb_ext L ?_ ?_⟩
    · simp only [map_mul]; exact hh.2
    · simp only [map_mul]; change 1 * L.sndA X = L.sndA X * 1; rw [one_mul, mul_one]
  map_conj := fun g _ Y _ => by
    change L.fstA (_ * Y * _) = _
    rw [map_mul, map_mul]
    rfl

/-- **The summand `0 ⊕ so(V)_{X_V}` of `𝔤_X` is `so(V)_{X_V}`, as descent data**: the projection
`(0, Y_V) ↦ Y_V` with `Ḡ_X → SO(V)_{X_V}`, `(g_W, g_V) ↦ g_V` (onto, `(1, h) ↦ h`). -/
def centralizerIsoV (X : L.Amb) :
    CentralizerIso (lieGrpCentralizer L.Gbar X) (L.centV X) L.traceForm
      (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)) L.bV 1 1 where
  lin := (L.sndA.toLinearMap : L.Amb →ₗ[F] L.EndV)
  bijOn := by
    refine ⟨fun Y hY => ?_, fun Y hY Z hZ h => ?_, fun a ha => ?_⟩
    · exact mem_lieCentralizer_units_one.mpr
        (L.sndA_mem_of_mem_centV (mem_lieCentralizer_units_one.mp hY))
    · exact amb_ext L ((mem_lieCentralizer_units_one.mp hY).2.trans
        (mem_lieCentralizer_units_one.mp hZ).2.symm) h
    · exact ⟨L.pair 0 a, mem_lieCentralizer_units_one.mpr
        ((L.zero_pair_mem_centV_iff a).mpr (mem_lieCentralizer_units_one.mp ha)), rfl⟩
  map_commutator := fun Y _ Z _ => by
    change L.sndA (Y * Z - Z * Y) = L.sndA Y * L.sndA Z - L.sndA Z * L.sndA Y
    rw [map_sub, map_mul, map_mul]
  map_bilin := fun Y hY Z hZ => by
    rw [mem_lieCentralizer_units_one] at hY hZ
    change L.bV (L.ofV (L.sndA Y)) (L.ofV (L.sndA Z)) = L.traceForm Y Z
    rw [L.eq_pair_of_mem_centV hY, L.eq_pair_of_mem_centV hZ, traceForm_pair]
    simp only [sndA_pair]
    change _ = L.bW 0 0 + _
    rw [LinearMap.map_zero₂, zero_add]
  isNilpotent_iff := fun Y hY => by
    rw [mem_lieCentralizer_units_one] at hY
    constructor
    · rintro ⟨n, hn⟩
      have hn' : L.sndA Y ^ n = 0 := hn
      refine ⟨n + 1, amb_ext L ?_ ?_⟩
      · rw [map_pow, show L.fstA Y = 0 from hY.2, zero_pow n.succ_ne_zero, map_zero]
      · change L.sndA (Y ^ (n + 1)) = 0
        rw [map_pow, pow_succ, hn', zero_mul]
    · exact fun h => h.map L.sndA
  isRegularSS_iff := fun Y hY => by
    rw [mem_lieCentralizer_units_one] at hY
    rw [Units.val_one, lieCentralizer_one, Units.val_one, lieCentralizer_one]
    unfold IsRegularSS
    refine and_congr ⟨fun h => ?_, fun h => isSS_algHom L.sndA h⟩ ?_
    · have h1 : IsSS F (L.fstA Y) := by rw [show L.fstA Y = 0 from hY.2]; exact isSS_zero F
      exact isSS_prod (Y := (L.fstA Y, L.sndA Y)) h1 h
    · rw [isLieAbelian_iff_forall_commute, isLieAbelian_iff_forall_commute]
      have m1 : ∀ Z ∈ lieCentralizer (L.centV X) Y,
          L.ofV (L.sndA Z) ∈ lieCentralizer (lieCentralizer L.soV (L.compV X)) (L.ofV (L.sndA Y)) :=
        fun Z hZ => mem_lieCentralizer.mpr ⟨L.sndA_mem_of_mem_centV (mem_lieCentralizer.mp hZ).1,
          by have := congrArg L.sndA (mem_lieCentralizer.mp hZ).2; rw [map_mul, map_mul] at this
             exact this⟩
      have m2 : ∀ c, c ∈ lieCentralizer (lieCentralizer L.soV (L.compV X)) (L.ofV (L.sndA Y)) →
          L.pair 0 c ∈ lieCentralizer (L.centV X) Y := by
        intro c hc
        obtain ⟨hc1, hc2⟩ := mem_lieCentralizer.mp hc
        refine mem_lieCentralizer.mpr ⟨(L.zero_pair_mem_centV_iff c).mpr hc1, ?_⟩
        refine amb_ext L ?_ ?_
        · simp only [map_mul, show L.fstA Y = 0 from hY.2, mul_zero, zero_mul]
        · simp only [map_mul]; exact hc2
      constructor
      · intro h Z₁ h₁ Z₂ h₂
        refine amb_ext L ?_ ?_
        · simp only [map_mul, show L.fstA Z₁ = 0 from (mem_lieCentralizer.mp h₁).1.2, zero_mul,
            mul_zero]
        · simp only [map_mul]; exact h _ (m1 Z₁ h₁) _ (m1 Z₂ h₂)
      · intro h c₁ h₁ c₂ h₂
        have := congrArg L.sndA (h _ (m2 c₁ h₁) _ (m2 c₂ h₂))
        rw [map_mul, map_mul] at this
        exact this
  map_orbitMap := by
    refine ⟨_, L.eventually_sndA_expA, fun Z _ Y _ hY => ?_⟩
    change L.ofV (L.sndA (expA F Y * Z * expA F (-Y))) =
      expA F (L.ofV (L.sndA Y)) * L.ofV (L.sndA Z) * expA F (-L.ofV (L.sndA Y))
    rw [← hY.1, ← hY.2, map_mul, map_mul]
    rfl
  grp := fun g => L.unitSnd g
  grp_mapsTo := fun g hg => by
    rw [grpCentralizer_one] at hg ⊢
    exact ⟨hg.1.2, by have := congrArg L.sndA hg.2; rw [map_mul, map_mul] at this; exact this⟩
  grp_surjOn := fun h hh => by
    rw [grpCentralizer_one] at hh
    refine ⟨L.unitPair 1 h, ?_, L.unitSnd_unitPair 1 h⟩
    rw [grpCentralizer_one]
    refine ⟨L.unitPair_mem_Gbar (one_mem _) hh.1, amb_ext L ?_ ?_⟩
    · simp only [map_mul]; change 1 * L.fstA X = L.fstA X * 1; rw [one_mul, mul_one]
    · simp only [map_mul]; exact hh.2
  map_conj := fun g _ Y _ => by
    change L.sndA (_ * Y * _) = _
    rw [map_mul, map_mul]
    rfl

end Iso

/-! ## Nilpotent orbits and `ĵ` on the summands -/

section Orbits

theorem conj_mem_soW_centralizer (Y : L.EndW) :
    ∀ g ∈ lieGrpCentralizer L.SOW Y, ∀ Z ∈ lieCentralizer L.soW Y,
      (g : L.EndW) * Z * (↑g⁻¹ : L.EndW) ∈ lieCentralizer L.soW Y :=
  conj_mem_lieCentralizer_of_mem_lieGrpCentralizer L.conj_mem_soW Y

theorem conj_mem_soV_centralizer (Y : L.EndV) :
    ∀ g ∈ lieGrpCentralizer L.SOV Y, ∀ Z ∈ lieCentralizer L.soV Y,
      (g : L.EndV) * Z * (↑g⁻¹ : L.EndV) ∈ lieCentralizer L.soV Y :=
  conj_mem_lieCentralizer_of_mem_lieGrpCentralizer L.conj_mem_soV Y

/-- `Nil(so(W)_{X_W} ⊕ 0) ≃ Nil(so(W)_{X_W})` (`centralizerIsoW`). -/
def nilOrbitW (X : L.Amb) :
    NilOrbit (lieGrpCentralizer L.Gbar X) (L.centW X) ≃
      NilOrbit (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)) :=
  (nilOrbitCongr (grpCentralizer_one _).symm
      (by rw [Units.val_one, lieCentralizer_one])).trans
    (((L.centralizerIsoW X).nilOrbitEquiv (L.isIdealSum_lieCentralizer X).conj₁).trans
      (nilOrbitCongr (grpCentralizer_one _) (by rw [Units.val_one, lieCentralizer_one])))

/-- `Nil(0 ⊕ so(V)_{X_V}) ≃ Nil(so(V)_{X_V})` (`centralizerIsoV`). -/
def nilOrbitV (X : L.Amb) :
    NilOrbit (lieGrpCentralizer L.Gbar X) (L.centV X) ≃
      NilOrbit (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)) :=
  (nilOrbitCongr (grpCentralizer_one _).symm
      (by rw [Units.val_one, lieCentralizer_one])).trans
    (((L.centralizerIsoV X).nilOrbitEquiv (L.isIdealSum_lieCentralizer X).conj₂).trans
      (nilOrbitCongr (grpCentralizer_one _) (by rw [Units.val_one, lieCentralizer_one])))

theorem nilOrbitW_mem_nilReg_iff (X : L.Amb)
    (O : NilOrbit (lieGrpCentralizer L.Gbar X) (L.centW X)) :
    L.nilOrbitW X O ∈ NilReg _ _ ↔ O ∈ NilReg _ _ :=
  (nilOrbitCongr_mem_nilReg_iff _ _ _).trans
    (((L.centralizerIsoW X).nilOrbitEquiv_mem_nilReg_iff (L.isIdealSum_lieCentralizer X).conj₁
      (L.conj_mem_soW_centralizer _) _).trans
      (nilOrbitCongr_mem_nilReg_iff _ _ _))

theorem nilOrbitV_mem_nilReg_iff (X : L.Amb)
    (O : NilOrbit (lieGrpCentralizer L.Gbar X) (L.centV X)) :
    L.nilOrbitV X O ∈ NilReg _ _ ↔ O ∈ NilReg _ _ :=
  (nilOrbitCongr_mem_nilReg_iff _ _ _).trans
    (((L.centralizerIsoV X).nilOrbitEquiv_mem_nilReg_iff (L.isIdealSum_lieCentralizer X).conj₂
      (L.conj_mem_soV_centralizer _) _).trans
      (nilOrbitCongr_mem_nilReg_iff _ _ _))

/-- `bW` is invariant: `bW([X, Y], Z) = bW(X, [Y, Z])` (the twin of `bV_invariant`). -/
theorem bW_invariant (X Y Z : L.EndW) : L.bW (X * Y - Y * X) Z = L.bW X (Y * Z - Z * Y) := by
  have e : LinearMap.trace F L.W (L.asW Y * (L.asW X * L.asW Z)) =
      LinearMap.trace F L.W (L.asW X * (L.asW Z * L.asW Y)) := by
    rw [LinearMap.trace_mul_comm, mul_assoc]
  change ⅟(2 : F) • LinearMap.trace F L.W ((L.asW X * L.asW Y - L.asW Y * L.asW X) * L.asW Z) =
    ⅟(2 : F) • LinearMap.trace F L.W (L.asW X * (L.asW Y * L.asW Z - L.asW Z * L.asW Y))
  rw [sub_mul, mul_sub, map_sub, map_sub, mul_assoc, mul_assoc, e, ← mul_assoc]

/-- `bW` is nondegenerate on `so(W)_{X_W}` for `X_W` semisimple. -/
theorem restrictForm_lieCentralizer_soW_nondegenerate {Y : L.EndW} (hY : Y ∈ L.soW)
    (hss : IsSS F Y) : (restrictForm (lieCentralizer L.soW Y) L.bW).Nondegenerate :=
  restrictForm_lieCentralizer_nondegenerate_of_isSS L.restrictForm_bW_nondegenerate
    L.bW_invariant hY (LieAlgebra.ad_isSemisimple_of_isSemisimple_mulLeft hss)

/-- `bV` is nondegenerate on `so(V)_{X_V}` for `X_V` semisimple (for every Luo datum). -/
theorem restrictForm_lieCentralizer_soV_nondegenerate' {Y : L.EndV} (hY : Y ∈ L.soV)
    (hss : IsSS F Y) : (restrictForm (lieCentralizer L.soV Y) L.bV).Nondegenerate :=
  restrictForm_lieCentralizer_nondegenerate_of_isSS L.restrictForm_bV_nondegenerate
    L.bV_invariant hY (LieAlgebra.ad_isSemisimple_of_isSemisimple_mulLeft hss)

/-- **`ĵ` on the summand `so(W)_{X_W} ⊕ 0` is `ĵ` on `so(W)_{X_W}`** (`CentralizerIso.jHat_map`
for `centralizerIsoW`), at regular semisimple points, given that the regular semisimple set of
`so(W)_{X_W}` is open. -/
theorem jHat_nilOrbitW (ψ : NontrivialAddChar F) {X : L.Amb} (hX : X ∈ L.lie) (hss : IsSS F X)
    (hopenW : IsOpen {Z : ↥(lieCentralizer L.soW (L.compW X)) |
      IsRegularSS (lieCentralizer L.soW (L.compW X)) (Z : L.EndW)})
    (O : NilOrbit (lieGrpCentralizer L.Gbar X) (L.centW X)) {Y : L.Amb} (hY : Y ∈ L.centW X)
    (hYr : IsRegularSS (L.centW X) Y) :
    jHat (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)) L.bW ψ
        (L.nilOrbitW X O) (L.ofW (L.fstA Y)) =
      jHat (lieGrpCentralizer L.Gbar X) (L.centW X) L.traceForm ψ O Y := by
  let ι := L.centralizerIsoW X
  have e𝔤₀ : lieCentralizer (L.centW X) ((1 : L.Ambˣ) : L.Amb) = L.centW X := by
    rw [Units.val_one, lieCentralizer_one]
  have e𝔤₁ : lieCentralizer (lieCentralizer L.soW (L.compW X)) ((1 : L.EndWˣ) : L.EndW) =
      lieCentralizer L.soW (L.compW X) := by rw [Units.val_one, lieCentralizer_one]
  have eG₀ := grpCentralizer_one (lieGrpCentralizer L.Gbar X)
  have eG₁ := grpCentralizer_one (lieGrpCentralizer L.SOW (L.compW X))
  have hnd' : (restrictForm (lieCentralizer (lieCentralizer L.soW (L.compW X))
      ((1 : L.EndWˣ) : L.EndW)) L.bW).Nondegenerate := by
    rw [e𝔤₁]
    exact L.restrictForm_lieCentralizer_soW_nondegenerate hX.1 (isSS_algHom L.fstA hss)
  have hopen' : IsOpen {Z : ↥(lieCentralizer (lieCentralizer L.soW (L.compW X))
      ((1 : L.EndWˣ) : L.EndW)) | IsRegularSS (lieCentralizer (lieCentralizer L.soW (L.compW X))
        ((1 : L.EndWˣ) : L.EndW)) (Z : L.EndW)} := by
    rw [e𝔤₁]; exact hopenW
  have hu' : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer (lieGrpCentralizer L.SOW (L.compW X)) 1)
      (lieCentralizer (lieCentralizer L.soW (L.compW X)) ((1 : L.EndWˣ) : L.EndW)) L.bW ψ O' μ →
      IsOrbitMeasure (grpCentralizer (lieGrpCentralizer L.SOW (L.compW X)) 1)
      (lieCentralizer (lieCentralizer L.soW (L.compW X)) ((1 : L.EndWˣ) : L.EndW)) L.bW ψ O' ν →
      μ = ν := by
    rw [eG₁, e𝔤₁]
    exact fun _ _ _ h1 h2 => L.isOrbitMeasure_unique_soW _ h1 h2
  have hY' : Y ∈ lieCentralizer (L.centW X) ((1 : L.Ambˣ) : L.Amb) :=
    mem_lieCentralizer_units_one.mpr hY
  have hYr' : IsRegularSS (lieCentralizer (L.centW X) ((1 : L.Ambˣ) : L.Amb)) Y := by
    rw [e𝔤₀]; exact hYr
  change jHat _ _ L.bW ψ (nilOrbitCongr eG₁ e𝔤₁ (ι.nilOrbitEquiv _
    (nilOrbitCongr eG₀.symm e𝔤₀.symm O))) (ι.lin Y) = _
  rw [jHat_nilOrbitCongr eG₁ e𝔤₁, ← jHat_nilOrbitCongr eG₀.symm e𝔤₀.symm _ ψ O Y]
  exact ι.jHat_map _ ψ hnd' hopen' hu' _ Y hY' hYr'

/-- **`ĵ` on the summand `0 ⊕ so(V)_{X_V}` is `ĵ` on `so(V)_{X_V}`** (`jHat_nilOrbitW` for `V`). -/
theorem jHat_nilOrbitV (ψ : NontrivialAddChar F) {X : L.Amb} (hX : X ∈ L.lie) (hss : IsSS F X)
    (hopenV : IsOpen {Z : ↥(lieCentralizer L.soV (L.compV X)) |
      IsRegularSS (lieCentralizer L.soV (L.compV X)) (Z : L.EndV)})
    (O : NilOrbit (lieGrpCentralizer L.Gbar X) (L.centV X)) {Y : L.Amb} (hY : Y ∈ L.centV X)
    (hYr : IsRegularSS (L.centV X) Y) :
    jHat (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)) L.bV ψ
        (L.nilOrbitV X O) (L.ofV (L.sndA Y)) =
      jHat (lieGrpCentralizer L.Gbar X) (L.centV X) L.traceForm ψ O Y := by
  let ι := L.centralizerIsoV X
  have e𝔤₀ : lieCentralizer (L.centV X) ((1 : L.Ambˣ) : L.Amb) = L.centV X := by
    rw [Units.val_one, lieCentralizer_one]
  have e𝔤₁ : lieCentralizer (lieCentralizer L.soV (L.compV X)) ((1 : L.EndVˣ) : L.EndV) =
      lieCentralizer L.soV (L.compV X) := by rw [Units.val_one, lieCentralizer_one]
  have eG₀ := grpCentralizer_one (lieGrpCentralizer L.Gbar X)
  have eG₁ := grpCentralizer_one (lieGrpCentralizer L.SOV (L.compV X))
  have hnd' : (restrictForm (lieCentralizer (lieCentralizer L.soV (L.compV X))
      ((1 : L.EndVˣ) : L.EndV)) L.bV).Nondegenerate := by
    rw [e𝔤₁]
    exact L.restrictForm_lieCentralizer_soV_nondegenerate' hX.2 (isSS_algHom L.sndA hss)
  have hopen' : IsOpen {Z : ↥(lieCentralizer (lieCentralizer L.soV (L.compV X))
      ((1 : L.EndVˣ) : L.EndV)) | IsRegularSS (lieCentralizer (lieCentralizer L.soV (L.compV X))
        ((1 : L.EndVˣ) : L.EndV)) (Z : L.EndV)} := by
    rw [e𝔤₁]; exact hopenV
  have hu' : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer (lieGrpCentralizer L.SOV (L.compV X)) 1)
      (lieCentralizer (lieCentralizer L.soV (L.compV X)) ((1 : L.EndVˣ) : L.EndV)) L.bV ψ O' μ →
      IsOrbitMeasure (grpCentralizer (lieGrpCentralizer L.SOV (L.compV X)) 1)
      (lieCentralizer (lieCentralizer L.soV (L.compV X)) ((1 : L.EndVˣ) : L.EndV)) L.bV ψ O' ν →
      μ = ν := by
    rw [eG₁, e𝔤₁]
    exact fun _ _ _ h1 h2 => L.isOrbitMeasure_unique_soV _ h1 h2
  have hY' : Y ∈ lieCentralizer (L.centV X) ((1 : L.Ambˣ) : L.Amb) :=
    mem_lieCentralizer_units_one.mpr hY
  have hYr' : IsRegularSS (lieCentralizer (L.centV X) ((1 : L.Ambˣ) : L.Amb)) Y := by
    rw [e𝔤₀]; exact hYr
  change jHat _ _ L.bV ψ (nilOrbitCongr eG₁ e𝔤₁ (ι.nilOrbitEquiv _
    (nilOrbitCongr eG₀.symm e𝔤₀.symm O))) (ι.lin Y) = _
  rw [jHat_nilOrbitCongr eG₁ e𝔤₁, ← jHat_nilOrbitCongr eG₀.symm e𝔤₀.symm _ ψ O Y]
  exact ι.jHat_map _ ψ hnd' hopen' hu' _ Y hY' hYr'

end Orbits

/-! ## The product formula for `ĵ` on `𝔤_X` -/

section Product

theorem isRegularSS_centW_iff {X Y : L.Amb} (hY : Y ∈ L.centW X) :
    IsRegularSS (L.centW X) Y ↔
      IsRegularSS (lieCentralizer L.soW (L.compW X)) (L.ofW (L.fstA Y)) := by
  have := (L.centralizerIsoW X).isRegularSS_iff Y (mem_lieCentralizer_units_one.mpr hY)
  rw [Units.val_one, lieCentralizer_one, Units.val_one, lieCentralizer_one] at this
  exact this.symm

theorem isRegularSS_centV_iff {X Y : L.Amb} (hY : Y ∈ L.centV X) :
    IsRegularSS (L.centV X) Y ↔
      IsRegularSS (lieCentralizer L.soV (L.compV X)) (L.ofV (L.sndA Y)) := by
  have := (L.centralizerIsoV X).isRegularSS_iff Y (mem_lieCentralizer_units_one.mpr hY)
  rw [Units.val_one, lieCentralizer_one, Units.val_one, lieCentralizer_one] at this
  exact this.symm

/-- The summands of `𝔤_X` are orthogonal for the trace form. -/
theorem traceForm_centW_centV {X : L.Amb} :
    ∀ a ∈ L.centW X, ∀ c ∈ L.centV X, L.traceForm a c = 0 ∧ L.traceForm c a = 0 := by
  intro a ha c hc
  rw [L.eq_pair_of_mem_centW ha, L.eq_pair_of_mem_centV hc, traceForm_pair, traceForm_pair]
  change L.bW _ 0 + L.bV 0 _ = 0 ∧ L.bW 0 _ + L.bV _ 0 = 0
  simp only [map_zero, LinearMap.zero_apply, add_zero, and_self]

/-- Semisimplicity passes to the summands of `𝔤_X`. -/
theorem isSS_of_isSS_add_centW_centV {X : L.Amb} :
    ∀ a ∈ L.centW X, ∀ c ∈ L.centV X, IsSS F (a + c) → IsSS F a ∧ IsSS F c := by
  intro a ha c hc hac
  have h1 : IsSS F (L.fstA a) := by
    have := isSS_algHom L.fstA hac
    rwa [map_add, show L.fstA c = 0 from hc.2, add_zero] at this
  have h2 : IsSS F (L.sndA c) := by
    have := isSS_algHom L.sndA hac
    rwa [map_add, show L.sndA a = 0 from ha.2, zero_add] at this
  refine ⟨isSS_prod (Y := (L.fstA a, L.sndA a)) h1 ?_, isSS_prod (Y := (L.fstA c, L.sndA c)) ?_ h2⟩
  · rw [show L.sndA a = 0 from ha.2]; exact isSS_zero F
  · rw [show L.fstA c = 0 from hc.2]; exact isSS_zero F

/-- The trace form is nondegenerate on `𝔤_X` for `X` semisimple. -/
theorem restrictForm_lieCentralizer_lie_nondegenerate {X : L.Amb} (hX : X ∈ L.lie)
    (hss : IsSS F X) : (restrictForm (lieCentralizer L.lie X) L.traceForm).Nondegenerate :=
  restrictForm_lieCentralizer_nondegenerate_of_isSS
    (L.restrictForm_lie_traceForm_nondegenerate L.isNondeg_QV) L.traceForm_invariant hX
    (LieAlgebra.ad_isSemisimple_of_isSemisimple_mulLeft hss)

/-- **The regular semisimple set of `𝔤_X` is open** when those of `so(W)_{X_W}` and `so(V)_{X_V}`
are: it is the product of the regular semisimple sets of the summands
(`IsIdealSum.isRegularSS_sumEquiv_iff`). -/
theorem isOpen_setOf_isRegularSS_lieCentralizer_lie {X : L.Amb}
    (hopenW : IsOpen {Z : ↥(lieCentralizer L.soW (L.compW X)) |
      IsRegularSS (lieCentralizer L.soW (L.compW X)) (Z : L.EndW)})
    (hopenV : IsOpen {Z : ↥(lieCentralizer L.soV (L.compV X)) |
      IsRegularSS (lieCentralizer L.soV (L.compV X)) (Z : L.EndV)}) :
    IsOpen {Z : ↥(lieCentralizer L.lie X) | IsRegularSS (lieCentralizer L.lie X) (Z : L.Amb)} := by
  set h := L.isIdealSum_lieCentralizer X
  have hcf : Continuous (L.fstA.toLinearMap : L.Amb →ₗ[F] L.EndW) :=
    IsModuleTopology.continuous_of_linearMap _
  have hcs : Continuous (L.sndA.toLinearMap : L.Amb →ₗ[F] L.EndV) :=
    IsModuleTopology.continuous_of_linearMap _
  let gW : ↥(L.centW X) → ↥(lieCentralizer L.soW (L.compW X)) :=
    fun Y => ⟨L.ofW (L.fstA Y), L.fstA_mem_of_mem_centW Y.2⟩
  let gV : ↥(L.centV X) → ↥(lieCentralizer L.soV (L.compV X)) :=
    fun Y => ⟨L.ofV (L.sndA Y), L.sndA_mem_of_mem_centV Y.2⟩
  have cW : Continuous gW := (hcf.comp continuous_subtypeVal).subtype_mk _
  have cV : Continuous gV := (hcs.comp continuous_subtypeVal).subtype_mk _
  have e : {Z : ↥(lieCentralizer L.lie X) | IsRegularSS (lieCentralizer L.lie X) (Z : L.Amb)} =
      h.sumHomeomorph.symm ⁻¹' ((gW ⁻¹' {Z | IsRegularSS (lieCentralizer L.soW (L.compW X))
        (Z : L.EndW)}) ×ˢ (gV ⁻¹' {Z | IsRegularSS (lieCentralizer L.soV (L.compV X))
          (Z : L.EndV)})) := by
    ext Z
    obtain ⟨q, rfl⟩ := h.sumEquiv.surjective Z
    have hq : h.sumHomeomorph.symm (h.sumEquiv q) = q := h.sumEquiv.symm_apply_apply q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hq, Set.mem_prod]
    rw [h.isRegularSS_sumEquiv_iff L.isSS_of_isSS_add_centW_centV,
      L.isRegularSS_centW_iff q.1.2, L.isRegularSS_centV_iff q.2.2]
  rw [e]
  exact ((hopenW.preimage cW).prod (hopenV.preimage cV)).preimage h.sumHomeomorph.symm.continuous

/-- `Nil(so(W)_{X_W}) × Nil(so(V)_{X_V}) ≃ Nil(𝔤_X)`, `(O_W, O_V) ↦ O_W + O_V`. -/
def nilOrbitSum (X : L.Amb) :
    NilOrbit (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)) ×
        NilOrbit (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)) ≃
      NilOrbit (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) :=
  ((L.nilOrbitW X).prodCongr (L.nilOrbitV X)).symm.trans
    (L.isIdealSum_lieCentralizer X).nilOrbitEquiv

theorem nilOrbitSum_mem_nilReg_iff (X : L.Amb)
    (O : NilOrbit (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)) ×
        NilOrbit (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X))) :
    L.nilOrbitSum X O ∈ NilReg _ _ ↔ O.1 ∈ NilReg _ _ ∧ O.2 ∈ NilReg _ _ := by
  change (L.isIdealSum_lieCentralizer X).nilOrbitEquiv
    ((L.nilOrbitW X).symm O.1, (L.nilOrbitV X).symm O.2) ∈ _ ↔ _
  rw [IsIdealSum.nilOrbitEquiv_mem_nilReg_iff, ← L.nilOrbitW_mem_nilReg_iff,
    ← L.nilOrbitV_mem_nilReg_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **The product formula for `ĵ` on `𝔤_X`** (Beuzart-Plessis, Astérisque 418, §4.1:
`ĵ(O_W + O_V, Y_W + Y_V) = ĵ(O_W, Y_W) ĵ(O_V, Y_V)` for the product of descent data): for
`X ∈ 𝔤(F)` semisimple, nilpotent orbits `O_W` of `so(W)_{X_W}` and `O_V` of `so(V)_{X_V}`, and
`Y ∈ 𝔤_X` regular semisimple. The hypotheses are that the regular semisimple sets of
`so(W)_{X_W}` and `so(V)_{X_V}` are open and that every nilpotent orbit of `𝔤_X` carries an orbit
measure and a representative of `f ↦ μ_O(f̂)` (`IsIdealSum.jHat_sumEquiv_of_forall`). -/
theorem jHat_nilOrbitSum (ψ : NontrivialAddChar F) {X : L.Amb} (hX : X ∈ L.lie)
    (hss : IsSS F X)
    (hopenW : IsOpen {Z : ↥(lieCentralizer L.soW (L.compW X)) |
      IsRegularSS (lieCentralizer L.soW (L.compW X)) (Z : L.EndW)})
    (hopenV : IsOpen {Z : ↥(lieCentralizer L.soV (L.compV X)) |
      IsRegularSS (lieCentralizer L.soV (L.compV X)) (Z : L.EndV)})
    (hJ : ∀ O : NilOrbit (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X),
      (∃ μ, IsOrbitMeasure (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ O
        μ) ∧ ∃ j, IsJHat (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ O j)
    (O : NilOrbit (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)) ×
        NilOrbit (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)))
    {Y : L.Amb} (hY : Y ∈ lieCentralizer L.lie X)
    (hYr : IsRegularSS (lieCentralizer L.lie X) Y) :
    jHat (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ (L.nilOrbitSum X O) Y =
      jHat (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)) L.bW ψ O.1
          (L.ofW (L.fstA Y)) *
        jHat (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)) L.bV ψ O.2
          (L.ofV (L.sndA Y)) := by
  set h := L.isIdealSum_lieCentralizer X
  have hYp : L.pair (L.fstA Y) (L.sndA Y) ∈ lieCentralizer L.lie X := hY
  rw [pair_mem_lieCentralizer_iff] at hYp
  let p : ↥(L.centW X) × ↥(L.centV X) :=
    (⟨L.pair (L.fstA Y) 0, (L.pair_zero_mem_centW_iff _).mpr hYp.1⟩,
      ⟨L.pair 0 (L.sndA Y), (L.zero_pair_mem_centV_iff _).mpr hYp.2⟩)
  have hpY : ((p.1 : L.Amb) + p.2) = Y := amb_ext L
    (show L.fstA (L.pair (L.fstA Y) 0 + L.pair 0 (L.sndA Y)) = L.fstA Y by simp)
    (show L.sndA (L.pair (L.fstA Y) 0 + L.pair 0 (L.sndA Y)) = L.sndA Y by simp)
  have hp : IsRegularSS (lieCentralizer L.lie X) (h.sumEquiv p : L.Amb) := by
    rw [IsIdealSum.coe_sumEquiv_apply, hpY]; exact hYr
  have hreg := (h.isRegularSS_sumEquiv_iff L.isSS_of_isSS_add_centW_centV p).mp hp
  have key := h.jHat_sumEquiv_of_forall (b := L.traceForm) (ψ := ψ) L.traceForm_centW_centV
    L.traceForm_invariant (L.restrictForm_lieCentralizer_lie_nondegenerate hX hss)
    (L.eventually_conj_eq_orbitMap_lieCentralizer X) L.isSS_of_isSS_add_centW_centV
    (L.isOpen_setOf_isRegularSS_lieCentralizer_lie hopenW hopenV) hJ
    (O₁ := (L.nilOrbitW X).symm O.1) (O₂ := (L.nilOrbitV X).symm O.2) p hp
  rw [hpY] at key
  change jHat _ _ _ ψ (h.nilOrbitEquiv ((L.nilOrbitW X).symm O.1, (L.nilOrbitV X).symm O.2)) Y = _
  rw [key, ← L.jHat_nilOrbitW ψ hX hss hopenW _ p.1.2 hreg.1,
    ← L.jHat_nilOrbitV ψ hX hss hopenV _ p.2.2 hreg.2, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

end Product

/-! ## Local expansions of tensors -/

section Expansion

/-- The components of a regular semisimple element of `𝔤_X` are regular semisimple in
`so(W)_{X_W}` and `so(V)_{X_V}`. -/
theorem isRegularSS_comp_of_isRegularSS {X Y : L.Amb} (hY : Y ∈ lieCentralizer L.lie X)
    (hYr : IsRegularSS (lieCentralizer L.lie X) Y) :
    IsRegularSS (lieCentralizer L.soW (L.compW X)) (L.ofW (L.fstA Y)) ∧
      IsRegularSS (lieCentralizer L.soV (L.compV X)) (L.ofV (L.sndA Y)) := by
  set h := L.isIdealSum_lieCentralizer X
  have hYp : L.pair (L.fstA Y) (L.sndA Y) ∈ lieCentralizer L.lie X := hY
  rw [pair_mem_lieCentralizer_iff] at hYp
  let p : ↥(L.centW X) × ↥(L.centV X) :=
    (⟨L.pair (L.fstA Y) 0, (L.pair_zero_mem_centW_iff _).mpr hYp.1⟩,
      ⟨L.pair 0 (L.sndA Y), (L.zero_pair_mem_centV_iff _).mpr hYp.2⟩)
  have hpY : ((p.1 : L.Amb) + p.2) = Y := amb_ext L
    (show L.fstA (L.pair (L.fstA Y) 0 + L.pair 0 (L.sndA Y)) = L.fstA Y by simp)
    (show L.sndA (L.pair (L.fstA Y) 0 + L.pair 0 (L.sndA Y)) = L.sndA Y by simp)
  have hp : IsRegularSS (lieCentralizer L.lie X) (h.sumEquiv p : L.Amb) := by
    rw [IsIdealSum.coe_sumEquiv_apply, hpY]; exact hYr
  have hreg := (h.isRegularSS_sumEquiv_iff L.isSS_of_isSS_add_centW_centV p).mp hp
  exact ⟨(L.isRegularSS_centW_iff p.1.2).mp hreg.1, (L.isRegularSS_centV_iff p.2.2).mp hreg.2⟩

/-- `(∑ᶠ a, f a) (∑ᶠ b, g b) = ∑ᶠ (a, b), f a g b` for finitely supported `f`, `g`. -/
theorem finsum_mul_finsum_prod {α β : Type*} {f : α → ℂ} {g : β → ℂ}
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    (∑ᶠ a, f a) * (∑ᶠ b, g b) = ∑ᶠ ab : α × β, f ab.1 * g ab.2 := by
  have hfg : (Function.support fun ab : α × β => f ab.1 * g ab.2).Finite := by
    refine (hf.prod hg).subset fun ab hab => ?_
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hab
    exact ⟨hab.1, hab.2⟩
  rw [finsum_curry _ hfg, finsum_mul]
  exact finsum_congr fun a => mul_finsum _ _

/-- **Local expansion of a tensor** (Beuzart-Plessis, Astérisque 418, §4.1, for the product of
the descent data of `so(W)` and `so(V)`): if `c_W` gives the local expansion of `θ_W` at `X_W`
and `c_V` that of `θ_V` at `X_V`, then `(O_W + O_V) ↦ c_W(O_W) c_V(O_V)` gives the local
expansion of `θ_W ⊗ θ_V` at `X = (X_W, X_V)`. Hypotheses as for `jHat_nilOrbitSum`. -/
theorem hasGermExpansionLie_pureTensorLie (ψ : NontrivialAddChar F) (θW : ↥L.soW → ℂ)
    (θV : ↥L.soV → ℂ) {X : L.Amb} (hX : X ∈ L.lie) (hss : IsSS F X)
    (hopenW : IsOpen {Z : ↥(lieCentralizer L.soW (L.compW X)) |
      IsRegularSS (lieCentralizer L.soW (L.compW X)) (Z : L.EndW)})
    (hopenV : IsOpen {Z : ↥(lieCentralizer L.soV (L.compV X)) |
      IsRegularSS (lieCentralizer L.soV (L.compV X)) (Z : L.EndV)})
    (hJ : ∀ O : NilOrbit (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X),
      (∃ μ, IsOrbitMeasure (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ O
        μ) ∧ ∃ j, IsJHat (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ O j)
    {cW : NilOrbit (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)) → ℂ}
    {cV : NilOrbit (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)) → ℂ}
    (hcW : HasGermExpansionLie L.SOW L.soW L.bW ψ θW (L.compW X) cW)
    (hcV : HasGermExpansionLie L.SOV L.soV L.bV ψ θV (L.compV X) cV) :
    HasGermExpansionLie L.Gbar L.lie L.traceForm ψ (L.pureTensorLie θW θV) X
      (fun O => cW ((L.nilOrbitSum X).symm O).1 * cV ((L.nilOrbitSum X).symm O).2) := by
  obtain ⟨finW, ωW, hωW, expW⟩ := hcW
  obtain ⟨finV, ωV, hωV, expV⟩ := hcV
  have hcf : Continuous (L.fstA.toLinearMap : L.Amb →ₗ[F] L.EndW) :=
    IsModuleTopology.continuous_of_linearMap _
  have hcs : Continuous (L.sndA.toLinearMap : L.Amb →ₗ[F] L.EndV) :=
    IsModuleTopology.continuous_of_linearMap _
  refine ⟨?_, (L.fstA.toLinearMap : L.Amb →ₗ[F] L.EndW) ⁻¹' ωW ∩
      (L.sndA.toLinearMap : L.Amb →ₗ[F] L.EndV) ⁻¹' ωV,
    inter_mem (hcf.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hωW))
      (hcs.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hωV)), ?_⟩
  · refine ((finW.prod finV).preimage (L.nilOrbitSum X).symm.injective.injOn).subset
      fun O hO => ?_
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hO
    exact ⟨hO.1, hO.2⟩
  intro Y hYω hY hYr Z hZ
  have hYp : L.pair (L.fstA Y) (L.sndA Y) ∈ lieCentralizer L.lie X := hY
  rw [pair_mem_lieCentralizer_iff] at hYp
  have hreg := L.isRegularSS_comp_of_isRegularSS hY hYr
  have eW := expW (L.ofW (L.fstA Y)) hYω.1 hYp.1 hreg.1 (L.soProdEquiv.symm Z).1 (by
    rw [soProdEquiv_symm_fst, hZ, map_add]; rfl)
  have eV := expV (L.ofV (L.sndA Y)) hYω.2 hYp.2 hreg.2 (L.soProdEquiv.symm Z).2 (by
    rw [soProdEquiv_symm_snd, hZ, map_add]; rfl)
  have sW : (Function.support fun O => cW O * jHat (lieGrpCentralizer L.SOW (L.compW X))
      (lieCentralizer L.soW (L.compW X)) L.bW ψ O (L.ofW (L.fstA Y))).Finite :=
    finW.subset fun O hO => by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hO
      exact hO.1
  have sV : (Function.support fun O => cV O * jHat (lieGrpCentralizer L.SOV (L.compV X))
      (lieCentralizer L.soV (L.compV X)) L.bV ψ O (L.ofV (L.sndA Y))).Finite :=
    finV.subset fun O hO => by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hO
      exact hO.1
  change θW (L.soProdEquiv.symm Z).1 * θV (L.soProdEquiv.symm Z).2 = _
  rw [eW, eV, finsum_mul_finsum_prod sW sV, ← finsum_comp_equiv (L.nilOrbitSum X)]
  refine finsum_congr fun O => ?_
  dsimp only
  rw [Equiv.symm_apply_apply, L.jHat_nilOrbitSum ψ hX hss hopenW hopenV hJ O hY hYr]
  ring

end Expansion

/-! ## Tensors of quasi-characters and their germs -/

section QuasiCharacter

/-- The components of a regular semisimple element of `𝔤` are regular semisimple in `so(W)` and
`so(V)` (`isRegularSS_comp_of_isRegularSS` at `X = 0`). -/
theorem isRegularSS_comp_of_mem_regularSetLie {Y : L.Amb} (hY : Y ∈ regularSetLie L.lie) :
    L.ofW (L.fstA Y) ∈ regularSetLie L.soW ∧ L.ofV (L.sndA Y) ∈ regularSetLie L.soV := by
  have hY0 : Y ∈ lieCentralizer L.lie 0 := by rw [lieCentralizer_zero]; exact hY.1
  have hYr0 : IsRegularSS (lieCentralizer L.lie 0) Y := by rw [lieCentralizer_zero]; exact hY.2
  have h := L.isRegularSS_comp_of_isRegularSS hY0 hYr0
  have eW : L.compW 0 = 0 := map_zero L.fstA
  have eV : L.compV 0 = 0 := map_zero L.sndA
  rw [eW, lieCentralizer_zero, eV, lieCentralizer_zero] at h
  exact ⟨⟨hY.1.1, h.1⟩, ⟨hY.1.2, h.2⟩⟩

/-- **`θ_W ⊗ θ_V` is a quasi-character on `𝔤(F)`** when `θ_W` and `θ_V` are quasi-characters on
`so(W)(F)` and `so(V)(F)` (Beuzart-Plessis, Astérisque 418, §4.1, for the product
`Ḡ = SO(W) × SO(V)`): invariance is checked factorwise and the local expansions are
`hasGermExpansionLie_pureTensorLie`. Hypotheses: at every semisimple `X ∈ 𝔤(F)`, the regular
semisimple sets of `so(W)_{X_W}` and `so(V)_{X_V}` are open and every nilpotent orbit of `𝔤_X`
carries an orbit measure and a representative of `f ↦ μ_O(f̂)`. -/
theorem isLieQuasiCharacter_pureTensorLie (ψ : NontrivialAddChar F) {θW : ↥L.soW → ℂ}
    {θV : ↥L.soV → ℂ} (hθW : IsLieQuasiCharacter L.SOW L.soW L.bW ψ θW)
    (hθV : IsLieQuasiCharacter L.SOV L.soV L.bV ψ θV)
    (hopenW : ∀ Y : L.EndW, Y ∈ L.soW → IsSS F Y →
      IsOpen {Z : ↥(lieCentralizer L.soW Y) | IsRegularSS (lieCentralizer L.soW Y) (Z : L.EndW)})
    (hopenV : ∀ Y : L.EndV, Y ∈ L.soV → IsSS F Y →
      IsOpen {Z : ↥(lieCentralizer L.soV Y) | IsRegularSS (lieCentralizer L.soV Y) (Z : L.EndV)})
    (hJ : ∀ X : L.Amb, X ∈ L.lie → IsSS F X →
      ∀ O : NilOrbit (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X),
      (∃ μ, IsOrbitMeasure (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ O
        μ) ∧ ∃ j, IsJHat (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ O j) :
    IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ (L.pureTensorLie θW θV) := by
  refine ⟨fun g hg Y Z hY hZ => ?_, fun X hX => ?_⟩
  · have hreg := L.isRegularSS_comp_of_mem_regularSetLie hY
    change θW (L.soProdEquiv.symm Z).1 * θV (L.soProdEquiv.symm Z).2 =
      θW (L.soProdEquiv.symm Y).1 * θV (L.soProdEquiv.symm Y).2
    congr 1
    · refine hθW.1 (L.unitFst g) hg.1 _ _ hreg.1 ?_
      rw [soProdEquiv_symm_fst, soProdEquiv_symm_fst, hZ]
      change L.fstA (_ * _ * _) = _
      rw [map_mul, map_mul]
      rfl
    · refine hθV.1 (L.unitSnd g) hg.2 _ _ hreg.2 ?_
      rw [soProdEquiv_symm_snd, soProdEquiv_symm_snd, hZ]
      change L.sndA (_ * _ * _) = _
      rw [map_mul, map_mul]
      rfl
  · have hXW := isSS_algHom L.fstA hX
    have hXV := isSS_algHom L.sndA hX
    obtain ⟨cW, hcW⟩ := hθW.2 (L.soProdEquiv.symm X).1 hXW
    obtain ⟨cV, hcV⟩ := hθV.2 (L.soProdEquiv.symm X).2 hXV
    exact ⟨_, L.hasGermExpansionLie_pureTensorLie ψ θW θV X.2 hX
      (hopenW _ X.2.1 hXW) (hopenV _ X.2.2 hXV) (hJ _ X.2 hX) hcW hcV⟩

/-- **The regular germs of `θ_W ⊗ θ_V` are the products of those of `θ_W` and `θ_V`**:
`c_{θ_W ⊗ θ_V, O_W + O_V}(X) = c_{θ_W, O_W}(X_W) c_{θ_V, O_V}(X_V)` for regular nilpotent orbits
`O_W`, `O_V` (the regular coefficients of local expansions are unique, `germLie_unique_SO`). -/
theorem germLie_pureTensorLie (ψ : NontrivialAddChar F) (θW : ↥L.soW → ℂ) (θV : ↥L.soV → ℂ)
    {X : L.Amb} (hX : X ∈ L.lie) (hss : IsSS F X)
    (hopenW : IsOpen {Z : ↥(lieCentralizer L.soW (L.compW X)) |
      IsRegularSS (lieCentralizer L.soW (L.compW X)) (Z : L.EndW)})
    (hopenV : IsOpen {Z : ↥(lieCentralizer L.soV (L.compV X)) |
      IsRegularSS (lieCentralizer L.soV (L.compV X)) (Z : L.EndV)})
    (hJ : ∀ O : NilOrbit (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X),
      (∃ μ, IsOrbitMeasure (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ O
        μ) ∧ ∃ j, IsJHat (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ O j)
    (hexW : ∃ c, HasGermExpansionLie L.SOW L.soW L.bW ψ θW (L.compW X) c)
    (hexV : ∃ c, HasGermExpansionLie L.SOV L.soV L.bV ψ θV (L.compV X) c)
    (O : NilOrbit (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)) ×
        NilOrbit (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)))
    (hO : O.1 ∈ NilReg _ _ ∧ O.2 ∈ NilReg _ _) :
    germLie L.Gbar L.lie L.traceForm ψ (L.pureTensorLie θW θV) X (L.nilOrbitSum X O) =
      germLie L.SOW L.soW L.bW ψ θW (L.compW X) O.1 *
        germLie L.SOV L.soV L.bV ψ θV (L.compV X) O.2 := by
  have hC := L.hasGermExpansionLie_pureTensorLie ψ θW θV hX hss hopenW hopenV hJ
    hexW.choose_spec hexV.choose_spec
  have hex : ∃ c, HasGermExpansionLie L.Gbar L.lie L.traceForm ψ (L.pureTensorLie θW θV) X c :=
    ⟨_, hC⟩
  have hreg : L.nilOrbitSum X O ∈ NilReg _ _ := (L.nilOrbitSum_mem_nilReg_iff X O).mpr hO
  have hu := germLie_unique_SO L L.isNondeg_QV ψ (L.pureTensorLie θW θV) X hX hss _ _
    hex.choose_spec hC _ hreg
  unfold germLie
  rw [ite_eq_left hreg, dite_eq_left hex, ite_eq_left hO.1, dite_eq_left hexW, ite_eq_left hO.2,
    dite_eq_left hexV, hu, Equiv.symm_apply_apply]

end QuasiCharacter

/-! ## Uniqueness of regular germs on `so(W)` and `so(V)` -/

section Unique

/-- The constant `1` on `so(W)` has the local expansion `ĵ(0, ·)` at a regular semisimple `X_W`
(its centralizer `𝔱` is abelian and `ĵ(0, ·) = 1` on `𝔱_reg`). -/
theorem hasGermExpansionLie_one_soW (ψ : NontrivialAddChar F) {Y : L.EndW} (hY : Y ∈ L.soW)
    (hYr : IsRegularSS L.soW Y)
    (hopen : IsOpen {Z : ↥(lieCentralizer L.soW Y) |
      IsRegularSS (lieCentralizer L.soW Y) (Z : L.EndW)}) :
    open Classical in
    HasGermExpansionLie L.SOW L.soW L.bW ψ (fun _ => 1) Y
      (fun O => if O = HypVAux.zeroOrbit _ _ then 1 else 0) := by
  refine ⟨(Set.finite_singleton (HypVAux.zeroOrbit (lieGrpCentralizer L.SOW Y)
      (lieCentralizer L.soW Y))).subset fun O hO => by
        by_contra hne; exact hO (by simp [show O ≠ HypVAux.zeroOrbit _ _ from hne]),
    Set.univ, Filter.univ_mem, fun Z _ hZc hZr _ _ => ?_⟩
  rw [finsum_eq_single _ (HypVAux.zeroOrbit _ _) (fun O hO => by simp [hO])]
  simp only [↓reduceIte, one_mul]
  exact (jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen _ _ _ ψ
      (L.restrictForm_lieCentralizer_soW_nondegenerate hY hYr.1) hopen hZc hZr).symm

/-- The constant `1` on `so(V)` has the local expansion `ĵ(0, ·)` at a regular semisimple `X_V`. -/
theorem hasGermExpansionLie_one_soV (ψ : NontrivialAddChar F) {Y : L.EndV} (hY : Y ∈ L.soV)
    (hYr : IsRegularSS L.soV Y)
    (hopen : IsOpen {Z : ↥(lieCentralizer L.soV Y) |
      IsRegularSS (lieCentralizer L.soV Y) (Z : L.EndV)}) :
    open Classical in
    HasGermExpansionLie L.SOV L.soV L.bV ψ (fun _ => 1) Y
      (fun O => if O = HypVAux.zeroOrbit _ _ then 1 else 0) := by
  refine ⟨(Set.finite_singleton (HypVAux.zeroOrbit (lieGrpCentralizer L.SOV Y)
      (lieCentralizer L.soV Y))).subset fun O hO => by
        by_contra hne; exact hO (by simp [show O ≠ HypVAux.zeroOrbit _ _ from hne]),
    Set.univ, Filter.univ_mem, fun Z _ hZc hZr _ _ => ?_⟩
  rw [finsum_eq_single _ (HypVAux.zeroOrbit _ _) (fun O hO => by simp [hO])]
  simp only [↓reduceIte, one_mul]
  exact (jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen _ _ _ ψ
      (L.restrictForm_lieCentralizer_soV_nondegenerate' hY hYr.1) hopen hZc hZr).symm

/-- **Uniqueness of the regular coefficients of local expansions on `(SO(V), so(V), bV)`**, for
every Luo datum, at the `V`-component `X_V` of a semisimple `X ∈ 𝔤` whose `W`-component `X_W` is
regular semisimple in `so(W)`: two local expansions of `τ` at `X_V` agree on the regular
nilpotent orbits. From Harish-Chandra's uniqueness on `𝔤` (`germLie_unique_SO`) for `1 ⊗ τ` at
`X`, whose local expansions are `ĵ(0, ·) ⊗ c` (`hasGermExpansionLie_pureTensorLie`,
`hasGermExpansionLie_one_soW`); the zero orbit of the abelian `so(W)_{X_W}` is regular.
Hypotheses as for `jHat_nilOrbitSum`. -/
theorem germLie_unique_SOV_of_isRegularSS (ψ : NontrivialAddChar F) (τ : ↥L.soV → ℂ)
    {X : L.Amb} (hX : X ∈ L.lie) (hss : IsSS F X) (hXW : IsRegularSS L.soW (L.compW X))
    (hopenW : IsOpen {Z : ↥(lieCentralizer L.soW (L.compW X)) |
      IsRegularSS (lieCentralizer L.soW (L.compW X)) (Z : L.EndW)})
    (hopenV : IsOpen {Z : ↥(lieCentralizer L.soV (L.compV X)) |
      IsRegularSS (lieCentralizer L.soV (L.compV X)) (Z : L.EndV)})
    (hJ : ∀ O : NilOrbit (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X),
      (∃ μ, IsOrbitMeasure (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ O
        μ) ∧ ∃ j, IsJHat (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ O j)
    (c c' : NilOrbit (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)) → ℂ)
    (hc : HasGermExpansionLie L.SOV L.soV L.bV ψ τ (L.compV X) c)
    (hc' : HasGermExpansionLie L.SOV L.soV L.bV ψ τ (L.compV X) c') :
    ∀ O ∈ NilReg (lieGrpCentralizer L.SOV (L.compV X)) (lieCentralizer L.soV (L.compV X)),
      c O = c' O := by
  classical
  have h₀ : HasGermExpansionLie L.SOW L.soW L.bW ψ (fun _ => 1) (L.compW X)
      (fun O => if O = HypVAux.zeroOrbit (lieGrpCentralizer L.SOW (L.compW X))
        (lieCentralizer L.soW (L.compW X)) then 1 else 0) :=
    L.hasGermExpansionLie_one_soW ψ hX.1 hXW hopenW
  have hC := L.hasGermExpansionLie_pureTensorLie ψ _ τ hX hss hopenW hopenV hJ h₀ hc
  have hC' := L.hasGermExpansionLie_pureTensorLie ψ _ τ hX hss hopenW hopenV hJ h₀ hc'
  intro O hO
  have hz := zeroOrbit_mem_nilReg_of_isLieAbelian (L.conj_mem_soW_centralizer (L.compW X)) hXW.2
  have hreg : L.nilOrbitSum X (HypVAux.zeroOrbit _ _, O) ∈ NilReg _ _ :=
    (L.nilOrbitSum_mem_nilReg_iff X _).mpr ⟨hz, hO⟩
  have h := germLie_unique_SO L L.isNondeg_QV ψ _ X hX hss _ _ hC hC' _ hreg
  simpa only [Equiv.symm_apply_apply, ↓reduceIte, one_mul] using h

/-- **Uniqueness of the regular coefficients of local expansions on `(SO(W), so(W), bW)`**, for
every Luo datum, at the `W`-component of a semisimple `X ∈ 𝔤` whose `V`-component is regular
semisimple in `so(V)` (`germLie_unique_SOV_of_isRegularSS` with the factors exchanged:
`τ ⊗ 1`). -/
theorem germLie_unique_SOW_of_isRegularSS (ψ : NontrivialAddChar F) (τ : ↥L.soW → ℂ)
    {X : L.Amb} (hX : X ∈ L.lie) (hss : IsSS F X) (hXV : IsRegularSS L.soV (L.compV X))
    (hopenW : IsOpen {Z : ↥(lieCentralizer L.soW (L.compW X)) |
      IsRegularSS (lieCentralizer L.soW (L.compW X)) (Z : L.EndW)})
    (hopenV : IsOpen {Z : ↥(lieCentralizer L.soV (L.compV X)) |
      IsRegularSS (lieCentralizer L.soV (L.compV X)) (Z : L.EndV)})
    (hJ : ∀ O : NilOrbit (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X),
      (∃ μ, IsOrbitMeasure (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ O
        μ) ∧ ∃ j, IsJHat (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X) L.traceForm ψ O j)
    (c c' : NilOrbit (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)) → ℂ)
    (hc : HasGermExpansionLie L.SOW L.soW L.bW ψ τ (L.compW X) c)
    (hc' : HasGermExpansionLie L.SOW L.soW L.bW ψ τ (L.compW X) c') :
    ∀ O ∈ NilReg (lieGrpCentralizer L.SOW (L.compW X)) (lieCentralizer L.soW (L.compW X)),
      c O = c' O := by
  classical
  have h₀ : HasGermExpansionLie L.SOV L.soV L.bV ψ (fun _ => 1) (L.compV X)
      (fun O => if O = HypVAux.zeroOrbit (lieGrpCentralizer L.SOV (L.compV X))
        (lieCentralizer L.soV (L.compV X)) then 1 else 0) :=
    L.hasGermExpansionLie_one_soV ψ hX.2 hXV hopenV
  have hC := L.hasGermExpansionLie_pureTensorLie ψ τ _ hX hss hopenW hopenV hJ hc h₀
  have hC' := L.hasGermExpansionLie_pureTensorLie ψ τ _ hX hss hopenW hopenV hJ hc' h₀
  intro O hO
  have hz := zeroOrbit_mem_nilReg_of_isLieAbelian (L.conj_mem_soV_centralizer (L.compV X)) hXV.2
  have hreg : L.nilOrbitSum X (O, HypVAux.zeroOrbit _ _) ∈ NilReg _ _ :=
    (L.nilOrbitSum_mem_nilReg_iff X _).mpr ⟨hO, hz⟩
  have h := germLie_unique_SO L L.isNondeg_QV ψ _ X hX hss _ _ hC hC' _ hreg
  simpa only [Equiv.symm_apply_apply, ↓reduceIte, mul_one] using h

end Unique

end LuoDatum

end GSpinGGP
