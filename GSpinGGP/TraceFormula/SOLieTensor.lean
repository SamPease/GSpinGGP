/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.W1Lie
import GSpinGGP.TraceFormula.SelfDualProd
import GSpinGGP.Foundations.TestFnTensor

/-!
# `so(W) ⊕ so(V)` as a product: tensors and very cuspidal functions

For a Luo datum `L` (an admissible pair `V = W ⊕ D ⊕ Z`), the Lie algebra `𝔤 = so(W) ⊕ so(V)` of
`Ḡ = SO(W) × SO(V)` (`LuoDatum.lie`, inside `End W × End V`) is the product of the Lie algebras
`so(W)` and `so(V)` of Waldspurger 2010 §7 (`LuoDatum.soW`, `LuoDatum.soV`, inside `End W` and
`End V`). This file relates the objects on `𝔤` to those on the two factors.

* `soProdEquiv`: `so(W) × so(V) ≃ 𝔤`; `pureTensorLie f_W f_V`: `(X, Y) ↦ f_W(X) f_V(Y)`.
* `exists_eq_sum_pureTensorLie`: a test function on `𝔤` is a finite sum of tensors of test
  functions.
* `traceForm_pair`, `restrictForm_lie_soProdEquiv`, `restrictForm_bW_nondegenerate`,
  `restrictForm_bV_nondegenerate`, `measLie_eq_map_prod`: the trace form `B = ½(tr_W + tr_V)` is
  the orthogonal sum of W1's forms `⟨X, Y⟩ = ½ tr(XY)` on the factors (Waldspurger 2010 §7.1,
  p. 1211), both nondegenerate, and the self-dual measure of `𝔤` is the product of the self-dual
  measures of `so(W)` and `so(V)`.
* `IsVeryCuspidalW`: very cuspidal functions on `so(W)` (Waldspurger 2010 §6.1 (1), p. 1204), the
  twin on `so(W)` of `IsVeryCuspidal` on `so(V)`.
* `isScusp_iff_exists_sum`: **`f` is strongly cuspidal on `𝔤` iff it is a finite sum of tensors
  `f_W ⊗ f_V` of very cuspidal functions on `so(W)` and `so(V)`.** A proper parabolic subgroup of
  `Ḡ` is `P_W × P_V` with `P_W` or `P_V` proper; the parabolics `P_W × SO(V)` and `SO(W) × P_V`
  (trivial flag on one factor, `IsotropicFlag.bot`) give the slice conditions, and writing `f`
  with linearly independent factors (`exists_sum_mul_linearIndependent_right`) moves them to the
  factors.
-/

noncomputable section

open MeasureTheory Topology Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP

section Bot

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]

/-- The trivial isotropic flag `0` (`len = 0`); its stabilizer is the whole group. -/
def IsotropicFlag.bot (Q : QuadraticForm K V) : IsotropicFlag Q where
  len := 0
  sub _ := ⊥
  sub_zero := rfl
  strictMono i j h := by
    have hi := i.2
    have hj := j.2
    rw [Fin.lt_def] at h
    omega
  isotropic _ u hu := by
    rw [(Submodule.mem_bot K).1 hu]; exact map_zero _

/-- Every endomorphism stabilizes the trivial flag. -/
theorem mem_endFlagStab_bot (Q : QuadraticForm K V) (X : Module.End K V) :
    X ∈ LuoDatum.endFlagStab (IsotropicFlag.bot Q) := fun _ v hv => by
  rw [(Submodule.mem_bot K).1 hv, map_zero]; exact zero_mem _

/-- The nilpotent radical of the stabilizer of the trivial flag is `0`. -/
theorem eq_zero_of_mem_endFlagUnip_bot {Q : QuadraticForm K V} {X : Module.End K V}
    (hX : X ∈ LuoDatum.endFlagUnip (IsotropicFlag.bot Q)) : X = 0 := by
  refine LinearMap.ext fun v => ?_
  have h := hX.2 v (by
    show v ∈ (bform Q).orthogonal ⊥
    refine LinearMap.BilinForm.mem_orthogonal_iff.2 fun u hu => ?_
    rw [(Submodule.mem_bot K).1 hu]
    exact LinearMap.map_zero₂ _ _)
  exact (Submodule.mem_bot K).1 h

theorem zero_mem_endFlagUnip {Q : QuadraticForm K V} (Fl : IsotropicFlag Q) :
    (0 : Module.End K V) ∈ LuoDatum.endFlagUnip Fl := zero_mem _

end Bot

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## `so(W) × so(V) ≃ 𝔤` -/

section Prod

/-- An endomorphism of `W` as an element of `End W`. -/
def ofW (X : Module.End F L.W) : L.EndW := X

theorem pair_mem_lie (X : ↥L.soW) (Y : ↥L.soV) : L.pair (L.asW X) (L.asV Y) ∈ L.lie :=
  ⟨X.2, Y.2⟩

/-- `so(W) × so(V) ≃ 𝔤 = so(W) ⊕ so(V)`, `(X, Y) ↦ (X, Y)`, as `F`-linear spaces. -/
def soProdLinearEquiv : (↥L.soW × ↥L.soV) ≃ₗ[F] ↥L.lie where
  toFun p := ⟨L.pair (L.asW p.1) (L.asV p.2), L.pair_mem_lie p.1 p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Z := (⟨L.ofW (L.fstA Z), Z.2.1⟩, ⟨L.ofV (L.sndA Z), Z.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **`so(W) × so(V) ≃ 𝔤 = so(W) ⊕ so(V)`** (Luo §2.1; Waldspurger 2010 §7.1), a linear
homeomorphism. -/
def soProdEquiv : (↥L.soW × ↥L.soV) ≃L[F] ↥L.lie :=
  haveI := isModuleTopology_lieSubalgebra L.soW
  haveI := isModuleTopology_lieSubalgebra L.soV
  haveI := isModuleTopology_lieSubalgebra L.lie
  haveI := isTopologicalAddGroup_lieSubalgebra L.soW
  haveI := isTopologicalAddGroup_lieSubalgebra L.soV
  haveI := isTopologicalAddGroup_lieSubalgebra L.lie
  haveI : ContinuousSMul F ↥L.lie := IsModuleTopology.toContinuousSMul F ↥L.lie
  haveI : ContinuousSMul F (↥L.soW × ↥L.soV) :=
    IsModuleTopology.toContinuousSMul F (↥L.soW × ↥L.soV)
  { L.soProdLinearEquiv with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap L.soProdLinearEquiv.toLinearMap
    continuous_invFun :=
      IsModuleTopology.continuous_of_linearMap L.soProdLinearEquiv.symm.toLinearMap }

@[simp] theorem coe_soProdEquiv (p : ↥L.soW × ↥L.soV) :
    ((L.soProdEquiv p : ↥L.lie) : L.Amb) = L.pair (L.asW p.1) (L.asV p.2) := rfl

@[simp] theorem soProdEquiv_symm_fst (Z : ↥L.lie) :
    ((L.soProdEquiv.symm Z).1 : L.EndW) = L.ofW (L.fstA Z) := rfl

@[simp] theorem soProdEquiv_symm_snd (Z : ↥L.lie) :
    ((L.soProdEquiv.symm Z).2 : L.EndV) = L.ofV (L.sndA Z) := rfl

/-- The tensor `(X, Y) ↦ f_W(X) f_V(Y)` of functions on `so(W)` and `so(V)`, as a function on
`𝔤 = so(W) ⊕ so(V)`. -/
def pureTensorLie (fW : ↥L.soW → ℂ) (fV : ↥L.soV → ℂ) (Z : ↥L.lie) : ℂ :=
  fW (L.soProdEquiv.symm Z).1 * fV (L.soProdEquiv.symm Z).2

@[simp] theorem pureTensorLie_soProdEquiv (fW : ↥L.soW → ℂ) (fV : ↥L.soV → ℂ)
    (p : ↥L.soW × ↥L.soV) : L.pureTensorLie fW fV (L.soProdEquiv p) = fW p.1 * fV p.2 := by
  simp [pureTensorLie]

/-- A tensor of test functions is a test function. -/
theorem isTestFn_pureTensorLie {fW : ↥L.soW → ℂ} {fV : ↥L.soV → ℂ} (hW : IsTestFn fW)
    (hV : IsTestFn fV) : IsTestFn (L.pureTensorLie fW fV) :=
  (hW.mul_prod hV).comp_isClosedEmbedding L.soProdEquiv.symm.toHomeomorph.isClosedEmbedding

/-- **A test function on `𝔤 = so(W) ⊕ so(V)` is a finite sum of tensors of test functions**
(`IsTestFn.exists_eq_sum_mul`). -/
theorem exists_eq_sum_pureTensorLie {f : ↥L.lie → ℂ} (hf : IsTestFn f) :
    ∃ (n : ℕ) (fW : Fin n → ↥L.soW → ℂ) (fV : Fin n → ↥L.soV → ℂ),
      (∀ i, IsTestFn (fW i)) ∧ (∀ i, IsTestFn (fV i)) ∧
      f = ∑ i, L.pureTensorLie (fW i) (fV i) := by
  haveI := t2Space_of_moduleTopology F L.EndW
  haveI := t2Space_of_moduleTopology F L.EndV
  obtain ⟨hlW, hdW, -, -, -⟩ := lieSubalgebra_topology L.soW
  obtain ⟨hlV, hdV, -, -, -⟩ := lieSubalgebra_topology L.soV
  have hg : IsTestFn (f ∘ L.soProdEquiv) :=
    hf.comp_isClosedEmbedding L.soProdEquiv.toHomeomorph.isClosedEmbedding
  obtain ⟨n, fW, fV, hW, hV, -, -, -, hsum⟩ := IsTestFn.exists_eq_sum_mul hg
  refine ⟨n, fW, fV, hW, hV, funext fun Z => ?_⟩
  obtain ⟨p, rfl⟩ := L.soProdEquiv.surjective Z
  rw [Finset.sum_apply]
  simpa using hsum p

end Prod

/-! ## The trace form and the self-dual measures -/

section Form

/-- **The trace form of `𝔤` is the orthogonal sum of W1's forms on `so(W)` and `so(V)`**:
`½(tr(X_W Y_W) + tr(X_V Y_V)) = ⟨X_W, Y_W⟩ + ⟨X_V, Y_V⟩`. -/
theorem traceForm_pair (a c : Module.End F L.W) (b d : Module.End F L.V) :
    L.traceForm (L.pair a b) (L.pair c d) =
      L.bW (L.ofW a) (L.ofW c) + L.bV (L.ofV b) (L.ofV d) := by
  change ⅟(2 : F) * (LinearMap.trace F L.W (a * c) + LinearMap.trace F L.V (b * d)) =
    ⅟(2 : F) • LinearMap.trace F L.W (a * c) + ⅟(2 : F) • LinearMap.trace F L.V (b * d)
  rw [smul_eq_mul, smul_eq_mul, mul_add]

theorem restrictForm_lie_soProdEquiv (p q : ↥L.soW × ↥L.soV) :
    restrictForm L.lie L.traceForm (L.soProdEquiv p) (L.soProdEquiv q) =
      restrictForm L.soW L.bW p.1 q.1 + restrictForm L.soV L.bV p.2 q.2 :=
  L.traceForm_pair _ _ _ _

theorem bW_comm (X Y : L.EndW) : L.bW X Y = L.bW Y X := by
  change ⅟(2 : F) • LinearMap.trace F L.W (L.asW X * L.asW Y) =
    ⅟(2 : F) • LinearMap.trace F L.W (L.asW Y * L.asW X)
  rw [LinearMap.trace_mul_comm]

theorem bV_comm' (X Y : L.EndV) : L.bV X Y = L.bV Y X := by
  change ⅟(2 : F) • LinearMap.trace F L.V (L.asV X * L.asV Y) =
    ⅟(2 : F) • LinearMap.trace F L.V (L.asV Y * L.asV X)
  rw [LinearMap.trace_mul_comm]

/-- **W1's form `⟨X, Y⟩ = ½ tr(XY)` is nondegenerate on `so(W)`** (Waldspurger 2010 §7.1): it is
the restriction of the nondegenerate trace form of `𝔤` (`restrictForm_lie_traceForm_nondegenerate`)
to the orthogonal summand `so(W) × 0`. -/
theorem restrictForm_bW_nondegenerate : (restrictForm L.soW L.bW).Nondegenerate := by
  have hnd := L.restrictForm_lie_traceForm_nondegenerate L.isNondeg_QV
  have key : ∀ X : ↥L.soW, (∀ Y : ↥L.soW, restrictForm L.soW L.bW X Y = 0) → X = 0 := by
    intro X hX
    have h0 := hnd.1 (L.soProdEquiv (X, 0)) fun Z => by
      obtain ⟨q, rfl⟩ := L.soProdEquiv.surjective Z
      rw [L.restrictForm_lie_soProdEquiv, hX q.1, map_zero, LinearMap.zero_apply, add_zero]
    have := congrArg (fun Z => (L.soProdEquiv.symm Z).1) h0
    simpa using this
  refine ⟨key, fun Y hY => key Y fun X => ?_⟩
  change L.bW Y X = 0
  rw [bW_comm]
  exact hY X

/-- **W1's form `⟨X, Y⟩ = ½ tr(XY)` is nondegenerate on `so(V)`** (Waldspurger 2010 §7.1), as
`restrictForm_bW_nondegenerate`. -/
theorem restrictForm_bV_nondegenerate : (restrictForm L.soV L.bV).Nondegenerate := by
  have hnd := L.restrictForm_lie_traceForm_nondegenerate L.isNondeg_QV
  have key : ∀ X : ↥L.soV, (∀ Y : ↥L.soV, restrictForm L.soV L.bV X Y = 0) → X = 0 := by
    intro X hX
    have h0 := hnd.1 (L.soProdEquiv (0, X)) fun Z => by
      obtain ⟨q, rfl⟩ := L.soProdEquiv.surjective Z
      rw [L.restrictForm_lie_soProdEquiv, hX q.2, map_zero, LinearMap.zero_apply, zero_add]
    have := congrArg (fun Z => (L.soProdEquiv.symm Z).2) h0
    simpa using this
  refine ⟨key, fun Y hY => key Y fun X => ?_⟩
  change L.bV Y X = 0
  rw [bV_comm']
  exact hY X

/-- **The self-dual measure of `𝔤 = so(W) ⊕ so(V)` is the product of the self-dual measures of
`so(W)` and `so(V)`** for W1's forms (`selfDualMeasure_eq_map_prod`): the trace form is their
orthogonal sum (`restrictForm_lie_soProdEquiv`). -/
theorem measLie_eq_map_prod (ψ : NontrivialAddChar F) :
    L.measLie ψ = ((selfDualHaar L.soW L.bW ψ).prod (selfDualHaar L.soV L.bV ψ)).map
      L.soProdEquiv := by
  haveI := isModuleTopology_lieSubalgebra L.soW
  haveI := isModuleTopology_lieSubalgebra L.soV
  haveI := isModuleTopology_lieSubalgebra L.lie
  exact selfDualMeasure_eq_map_prod L.restrictForm_bW_nondegenerate
    L.restrictForm_bV_nondegenerate L.soProdEquiv.toLinearEquiv L.soProdEquiv.continuous
    L.soProdEquiv.symm.continuous (fun x y => L.restrictForm_lie_soProdEquiv x y) ψ

end Form

/-! ## Very cuspidal functions on `so(W)` -/

section VeryCuspidalW

/-- `𝔭 = Lie(P_{F_W}) ∩ so(W)` for an isotropic flag of `W` (Waldspurger 2010 §6.1,
p. 1204). -/
def lieParW (FW : IsotropicFlag L.QW) : Submodule F L.EndW :=
  L.soW.toSubmodule ⊓ (endFlagStab FW : Submodule F (Module.End F L.W))

/-- `𝔲_P = Lie(U_P) ∩ so(W)`, the nilpotent radical of `𝔭` (Waldspurger 2010 §6.1,
p. 1204). -/
def lieUnipW (FW : IsotropicFlag L.QW) : Submodule F L.EndW :=
  L.soW.toSubmodule ⊓ (endFlagUnip FW : Submodule F (Module.End F L.W))

instance instMeasurableSpaceLieUnipW (FW : IsotropicFlag L.QW) :
    MeasurableSpace ↥(L.lieUnipW FW) := borel _

instance instBorelSpaceLieUnipW (FW : IsotropicFlag L.QW) : BorelSpace ↥(L.lieUnipW FW) :=
  ⟨rfl⟩

instance instBorelSpaceLieUnipV (FV : IsotropicFlag L.QV) : BorelSpace ↥(L.lieUnipV FV) :=
  ⟨rfl⟩

instance instBorelSpaceLieUnip (FW : IsotropicFlag L.QW) (FV : IsotropicFlag L.QV) :
    BorelSpace ↥(L.lieUnip FW FV) := ⟨rfl⟩

/-- The stabilizer of the flag is a proper parabolic subgroup of `H = SO(W)`: some `h ∈ H(F)`
does not stabilize it (the proper parabolic subgroups of Waldspurger 2010 §6.1, p. 1204). -/
def IsProperFlagW (FW : IsotropicFlag L.QW) : Prop :=
  ∃ g ∈ L.SOW, ¬ ∀ i, (FW.sub i).map (L.asW ((g : L.EndWˣ) : L.EndW)) ≤ FW.sub i

/-- **Very cuspidal functions on `so(W)(F)`** (Waldspurger 2010 §6.1 (1), p. 1204, for the group
`H = SO(W)`): `f ∈ C_c^∞(so(W)(F))` with `∫_{𝔲(F)} f(X + N) dN = 0` for every proper parabolic
`P = MU` of `SO(W)` and every `X ∈ 𝔪(F)`. As for `IsVeryCuspidal` (the same notion on `so(V)`),
we quantify over `X ∈ 𝔭(F)` (the same condition, since `𝔭 = 𝔪 ⊕ 𝔲` and `dN` is invariant) and
over every Haar measure on `𝔲(F)`, the integrand being integrable. -/
def IsVeryCuspidalW (f : ↥L.soW → ℂ) : Prop :=
  IsTestFn f ∧ ∀ FW : IsotropicFlag L.QW, L.IsProperFlagW FW →
    ∀ X : ↥L.soW, (X : L.EndW) ∈ L.lieParW FW →
      ∀ μ : Measure ↥(L.lieUnipW FW), μ.IsAddHaarMeasure →
        Integrable (fun N : ↥(L.lieUnipW FW) =>
            f ⟨(X : L.EndW) + N, L.soW.add_mem X.2 (Submodule.mem_inf.1 N.2).1⟩) μ ∧
          ∫ N : ↥(L.lieUnipW FW),
            f ⟨(X : L.EndW) + N, L.soW.add_mem X.2 (Submodule.mem_inf.1 N.2).1⟩ ∂μ
            = 0

instance instMeasurableSpaceSOW : MeasurableSpace ↥L.SOW := borel _
instance instBorelSpaceSOW : BorelSpace ↥L.SOW := ⟨rfl⟩

/-- `H(F) = SO(W)(F)` is closed in `GL(W)`: the preimage of the closed `SO(W)`
(`isClosed_SOGrp`) under the homeomorphism `GL(W) ≅ Aut(W)`. -/
theorem isClosed_SOW : IsClosed (L.SOW : Set L.EndWˣ) := by
  have hW : Continuous fun u : L.EndWˣ =>
      LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W u := by
    rw [TauCeti.continuous_linearEquiv_iff]
    exact ⟨Units.continuous_val, Units.continuous_coe_inv⟩
  exact (isClosed_SOGrp L.QW).preimage hW

instance instLocallyCompactSpaceSOW : LocallyCompactSpace ↥L.SOW :=
  subgroup_locallyCompactSpace_of_isClosed F L.EndW L.SOW L.isClosed_SOW

instance instT2SpaceSOW : T2Space ↥L.SOW := subgroup_t2Space F L.EndW L.SOW

/-- A function on `so(W)(F)`, extended by `0` to `End W` (the twin of `extV`). -/
def extW (f : ↥L.soW → ℂ) (X : L.EndW) : ℂ :=
  open Classical in if h : X ∈ L.soW then f ⟨X, h⟩ else 0

/-- **`τ` is `θ_f` on `so(W)`** (Waldspurger 2010 §6.1, pp. 1204–1205, for the group
`H = SO(W)`): the exact twin of `IsThetaFW1` with `(SO(V), so(V))` replaced by
`(SO(W), so(W))`. `τ` is a quasi-character on `𝔥(F)`, locally integrable, continuous on
`𝔥_reg(F)`, and represents the orbital pairing of `f`:
`∫_{𝔥(F)} τ f' dY = ∫_{H(F)} ∫_{𝔥(F)} f(h⁻¹ Y h) f'(Y) dY dh` for every test function `f'`,
with the self-dual measure `dY` for `ψ ∘ ⟨·,·⟩` and the Haar measure `μH` on `H(F)`. -/
def IsThetaFW1W (ψ : NontrivialAddChar F) (μH : Measure ↥L.SOW) (f τ : ↥L.soW → ℂ) : Prop :=
  IsLieQuasiCharacter L.SOW L.soW L.bW ψ τ ∧
    LocallyIntegrable τ (selfDualHaar L.soW L.bW ψ) ∧
    ContinuousOn τ {Y : ↥L.soW | IsRegularSS L.soW (Y : L.EndW)} ∧
    ∀ f' : ↥L.soW → ℂ, IsTestFn f' →
      ∫ Y, τ Y * f' Y ∂selfDualHaar L.soW L.bW ψ =
        ∫ h : ↥L.SOW, (∫ Y : ↥L.soW, L.extW f ((((h⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW) *
          (Y : L.EndW) * (((h : ↥L.SOW) : L.EndWˣ) : L.EndW)) * f' Y
            ∂selfDualHaar L.soW L.bW ψ) ∂μH

end VeryCuspidalW

/-! ## Flag pairs and unipotent radicals of `Ḡ = SO(W) × SO(V)` -/

section Flags

/-- The unit `(g_W, g_V)` of `End W × End V`. -/
def unitPair (a : L.EndWˣ) (b : L.EndVˣ) : L.Ambˣ where
  val := L.pair (L.asW a) (L.asV b)
  inv := L.pair (L.asW (a⁻¹ : L.EndWˣ)) (L.asV (b⁻¹ : L.EndVˣ))
  val_inv := Prod.ext a.val_inv b.val_inv
  inv_val := Prod.ext a.inv_val b.inv_val

theorem unitFst_unitPair (a : L.EndWˣ) (b : L.EndVˣ) : L.unitFst (L.unitPair a b) = a :=
  Units.ext rfl

theorem unitSnd_unitPair (a : L.EndWˣ) (b : L.EndVˣ) : L.unitSnd (L.unitPair a b) = b :=
  Units.ext rfl

theorem unitPair_mem_Gbar {a : L.EndWˣ} {b : L.EndVˣ} (ha : a ∈ L.SOW) (hb : b ∈ L.SOV) :
    L.unitPair a b ∈ L.Gbar := by
  refine ⟨?_, ?_⟩
  · change L.unitFst (L.unitPair a b) ∈ SOu L.QW
    rw [unitFst_unitPair]; exact ha
  · change L.unitSnd (L.unitPair a b) ∈ SOu L.QV
    rw [unitSnd_unitPair]; exact hb

/-- The identity `End W × End V → End W × End V`, as an `F`-linear map from the product of the
type synonyms to `End W × End V` (used for continuity). -/
def pairLin : (L.EndW × L.EndV) →ₗ[F] L.Amb := LinearMap.id

theorem continuous_pairLin : Continuous L.pairLin :=
  IsModuleTopology.continuous_of_linearMap L.pairLin

/-- **`Ḡ(F) = SO(W)(F) × SO(V)(F)`** as topological groups (Luo §2.1, `Ḡ = SO(W) × SO(V)`):
`(g_W, g_V) ↦ (g_W, g_V)`. -/
def gbarProdEquiv : (↥L.SOW × ↥L.SOV) ≃ₜ* ↥L.Gbar where
  toFun p := ⟨L.unitPair p.1 p.2, L.unitPair_mem_Gbar p.1.2 p.2.2⟩
  invFun g := (⟨L.unitFst g, g.2.1⟩, ⟨L.unitSnd g, g.2.2⟩)
  left_inv p := rfl
  right_inv g := Subtype.ext (Units.ext rfl)
  map_mul' p q := Subtype.ext (Units.ext rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hval : Continuous fun p : ↥L.SOW × ↥L.SOV =>
        (((p.1 : L.EndWˣ) : L.EndW), ((p.2 : L.EndVˣ) : L.EndV)) :=
      (Units.continuous_val.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
        (Units.continuous_val.comp (continuous_subtypeVal.comp continuous_snd))
    have hinv : Continuous fun p : ↥L.SOW × ↥L.SOV =>
        ((((p.1 : L.EndWˣ)⁻¹ : L.EndWˣ) : L.EndW), (((p.2 : L.EndVˣ)⁻¹ : L.EndVˣ) : L.EndV)) :=
      (Units.continuous_coe_inv.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
        (Units.continuous_coe_inv.comp (continuous_subtypeVal.comp continuous_snd))
    exact Units.continuous_iff.2 ⟨L.continuous_pairLin.comp hval, L.continuous_pairLin.comp hinv⟩
  continuous_invFun := by
    have hW : Continuous (L.fstA.toLinearMap : L.Amb →ₗ[F] L.EndW) :=
      IsModuleTopology.continuous_of_linearMap _
    have hV : Continuous (L.sndA.toLinearMap : L.Amb →ₗ[F] L.EndV) :=
      IsModuleTopology.continuous_of_linearMap _
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact (Units.continuous_iff (M := L.EndW)).2
        ⟨hW.comp (Units.continuous_val.comp continuous_subtypeVal),
          hW.comp (Units.continuous_coe_inv.comp continuous_subtypeVal)⟩
    · exact (Units.continuous_iff (M := L.EndV)).2
        ⟨hV.comp (Units.continuous_val.comp continuous_subtypeVal),
          hV.comp (Units.continuous_coe_inv.comp continuous_subtypeVal)⟩

@[simp] theorem gbarProdEquiv_apply_coe (p : ↥L.SOW × ↥L.SOV) :
    ((L.gbarProdEquiv p : ↥L.Gbar) : L.Ambˣ) = L.unitPair p.1 p.2 := rfl

@[simp] theorem gbarProdEquiv_symm_fst (g : ↥L.Gbar) :
    ((L.gbarProdEquiv.symm g).1 : L.EndWˣ) = L.unitFst g := rfl

@[simp] theorem gbarProdEquiv_symm_snd (g : ↥L.Gbar) :
    ((L.gbarProdEquiv.symm g).2 : L.EndVˣ) = L.unitSnd g := rfl

/-- **A proper parabolic of `Ḡ` is proper on one factor**: if `g = (g_W, g_V) ∈ Ḡ(F)` does not
stabilize the pair of flags, `g_W` or `g_V` does not stabilize its flag. -/
theorem isProperFlagW_or_isProperFlagV {FW : IsotropicFlag L.QW} {FV : IsotropicFlag L.QV}
    (h : L.IsProperFlagPair FW FV) : L.IsProperFlagW FW ∨ L.IsProperFlagV FV := by
  obtain ⟨g, hg, hn⟩ := h
  by_cases hW : ∀ i, (FW.sub i).map (L.fstA (g : L.Amb)) ≤ FW.sub i
  · right
    exact ⟨L.unitSnd g, hg.2, fun hV => hn ⟨hW, hV⟩⟩
  · left
    exact ⟨L.unitFst g, hg.1, hW⟩

/-- `P_W × SO(V)` is proper if `P_W` is. -/
theorem isProperFlagPair_bot_right {FW : IsotropicFlag L.QW} (h : L.IsProperFlagW FW) :
    L.IsProperFlagPair FW (IsotropicFlag.bot L.QV) := by
  obtain ⟨g, hg, hn⟩ := h
  exact ⟨L.unitPair g 1, L.unitPair_mem_Gbar hg (one_mem _), fun h' => hn h'.1⟩

/-- `SO(W) × P_V` is proper if `P_V` is. -/
theorem isProperFlagPair_bot_left {FV : IsotropicFlag L.QV} (h : L.IsProperFlagV FV) :
    L.IsProperFlagPair (IsotropicFlag.bot L.QW) FV := by
  obtain ⟨g, hg, hn⟩ := h
  exact ⟨L.unitPair 1 g, L.unitPair_mem_Gbar (one_mem _) hg, fun h' => hn h'.2⟩

/-- **`𝔲(P_W × P_V) = 𝔲(P_W) × 𝔲(P_V)`**, a linear homeomorphism. -/
def lieUnipEquiv (FW : IsotropicFlag L.QW) (FV : IsotropicFlag L.QV) :
    ↥(L.lieUnip FW FV) ≃L[F] ↥(L.lieUnipW FW) × ↥(L.lieUnipV FV) :=
  haveI := isTopologicalRing_of_moduleTopology F L.Amb
  haveI := isTopologicalRing_of_moduleTopology F L.EndW
  haveI := isTopologicalRing_of_moduleTopology F L.EndV
  haveI := submodule_isModuleTopology (L.lieUnip FW FV)
  haveI := submodule_isModuleTopology (L.lieUnipW FW)
  haveI := submodule_isModuleTopology (L.lieUnipV FV)
  haveI := submodule_isTopologicalAddGroup (L.lieUnipW FW)
  haveI := submodule_isTopologicalAddGroup (L.lieUnipV FV)
  haveI := submodule_isTopologicalAddGroup (L.lieUnip FW FV)
  haveI : ContinuousSMul F ↥(L.lieUnip FW FV) :=
    IsModuleTopology.toContinuousSMul F ↥(L.lieUnip FW FV)
  haveI : ContinuousSMul F (↥(L.lieUnipW FW) × ↥(L.lieUnipV FV)) :=
    IsModuleTopology.toContinuousSMul F _
  let e : ↥(L.lieUnip FW FV) ≃ₗ[F] ↥(L.lieUnipW FW) × ↥(L.lieUnipV FV) :=
    { toFun := fun N => (⟨L.ofW (L.fstA N), (N.2.1).1, (N.2.2).1⟩,
        ⟨L.ofV (L.sndA N), (N.2.1).2, (N.2.2).2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ⟨L.pair (L.asW p.1) (L.asV p.2),
        ⟨⟨(p.1.2).1, (p.2.2).1⟩, (p.1.2).2, (p.2.2).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  { e with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }

@[simp] theorem lieUnipEquiv_fst (FW : IsotropicFlag L.QW) (FV : IsotropicFlag L.QV)
    (N : ↥(L.lieUnip FW FV)) : ((L.lieUnipEquiv FW FV N).1 : L.EndW) = L.ofW (L.fstA N) := rfl

@[simp] theorem lieUnipEquiv_snd (FW : IsotropicFlag L.QW) (FV : IsotropicFlag L.QV)
    (N : ↥(L.lieUnip FW FV)) : ((L.lieUnipEquiv FW FV N).2 : L.EndV) = L.ofV (L.sndA N) := rfl

end Flags

/-! ## Strongly cuspidal functions on `𝔤` and very cuspidal functions on the factors -/

section Scusp

theorem isClosed_soW : IsClosed (L.soW : Set L.EndW) :=
  haveI := t2Space_of_moduleTopology F L.EndW
  haveI := isTopologicalRing_of_moduleTopology F L.EndW
  Submodule.isClosed_of_finiteDimensional L.soW.toSubmodule

theorem isClosed_soV : IsClosed (L.soV : Set L.EndV) :=
  haveI := t2Space_of_moduleTopology F L.EndV
  haveI := isTopologicalRing_of_moduleTopology F L.EndV
  Submodule.isClosed_of_finiteDimensional L.soV.toSubmodule

/-- The slice `N ↦ f(X + N)` of a test function on `so(W)` along `𝔲_P` is a test function. -/
theorem isTestFn_slice_W {f : ↥L.soW → ℂ} (hf : IsTestFn f) (FW : IsotropicFlag L.QW)
    (X : ↥L.soW) : IsTestFn fun N : ↥(L.lieUnipW FW) =>
      f ⟨(X : L.EndW) + N, L.soW.add_mem X.2 (Submodule.mem_inf.1 N.2).1⟩ :=
  haveI := t2Space_of_moduleTopology F L.EndW
  haveI := isTopologicalRing_of_moduleTopology F L.EndW
  hf.comp_add L.isClosed_soW (Submodule.isClosed_of_finiteDimensional (L.lieUnipW FW))
    (X : L.EndW) (fun _ => rfl)

/-- The slice `N ↦ f(X + N)` of a test function on `so(V)` along `𝔲_P` is a test function. -/
theorem isTestFn_slice_V {f : ↥L.soV → ℂ} (hf : IsTestFn f) (FV : IsotropicFlag L.QV)
    (X : ↥L.soV) : IsTestFn fun N : ↥(L.lieUnipV FV) =>
      f ⟨(X : L.EndV) + N, L.soV.add_mem X.2 (Submodule.mem_inf.1 N.2).1⟩ :=
  haveI := t2Space_of_moduleTopology F L.EndV
  haveI := isTopologicalRing_of_moduleTopology F L.EndV
  hf.comp_add L.isClosed_soV (Submodule.isClosed_of_finiteDimensional (L.lieUnipV FV))
    (X : L.EndV) (fun _ => rfl)

/-- `𝔲(P_W × SO(V)) ≅ 𝔲(P_W)` (the trivial flag of `V` has `𝔲 = 0`). -/
def lieUnipBotRight (FW : IsotropicFlag L.QW) :
    ↥(L.lieUnipW FW) ≃L[F] ↥(L.lieUnip FW (IsotropicFlag.bot L.QV)) :=
  haveI := isTopologicalRing_of_moduleTopology F L.Amb
  haveI := isTopologicalRing_of_moduleTopology F L.EndW
  haveI := submodule_isModuleTopology (L.lieUnip FW (IsotropicFlag.bot L.QV))
  haveI := submodule_isModuleTopology (L.lieUnipW FW)
  haveI := submodule_isTopologicalAddGroup (L.lieUnipW FW)
  haveI := submodule_isTopologicalAddGroup (L.lieUnip FW (IsotropicFlag.bot L.QV))
  haveI : ContinuousSMul F ↥(L.lieUnip FW (IsotropicFlag.bot L.QV)) :=
    IsModuleTopology.toContinuousSMul F _
  haveI : ContinuousSMul F ↥(L.lieUnipW FW) := IsModuleTopology.toContinuousSMul F _
  let e : ↥(L.lieUnipW FW) ≃ₗ[F] ↥(L.lieUnip FW (IsotropicFlag.bot L.QV)) :=
    { toFun := fun N => ⟨L.pair (L.asW N) 0, ⟨(N.2.1 : _), zero_mem _⟩, N.2.2,
        zero_mem_endFlagUnip _⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun c _ => Subtype.ext (Prod.ext rfl (smul_zero c).symm)
      invFun := fun M => ⟨L.ofW (L.fstA M), (M.2.1).1, (M.2.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun M => Subtype.ext (Prod.ext rfl
        (eq_zero_of_mem_endFlagUnip_bot (M.2.2).2).symm) }
  { e with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }

/-- `𝔲(SO(W) × P_V) ≅ 𝔲(P_V)` (the trivial flag of `W` has `𝔲 = 0`). -/
def lieUnipBotLeft (FV : IsotropicFlag L.QV) :
    ↥(L.lieUnipV FV) ≃L[F] ↥(L.lieUnip (IsotropicFlag.bot L.QW) FV) :=
  haveI := isTopologicalRing_of_moduleTopology F L.Amb
  haveI := isTopologicalRing_of_moduleTopology F L.EndV
  haveI := submodule_isModuleTopology (L.lieUnip (IsotropicFlag.bot L.QW) FV)
  haveI := submodule_isModuleTopology (L.lieUnipV FV)
  haveI := submodule_isTopologicalAddGroup (L.lieUnipV FV)
  haveI := submodule_isTopologicalAddGroup (L.lieUnip (IsotropicFlag.bot L.QW) FV)
  haveI : ContinuousSMul F ↥(L.lieUnip (IsotropicFlag.bot L.QW) FV) :=
    IsModuleTopology.toContinuousSMul F _
  haveI : ContinuousSMul F ↥(L.lieUnipV FV) := IsModuleTopology.toContinuousSMul F _
  let e : ↥(L.lieUnipV FV) ≃ₗ[F] ↥(L.lieUnip (IsotropicFlag.bot L.QW) FV) :=
    { toFun := fun N => ⟨L.pair 0 (L.asV N), ⟨zero_mem _, (N.2.1 : _)⟩,
        zero_mem_endFlagUnip _, N.2.2⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext (add_zero 0).symm rfl)
      map_smul' := fun c _ => Subtype.ext (Prod.ext (smul_zero c).symm rfl)
      invFun := fun M => ⟨L.ofV (L.sndA M), (M.2.1).2, (M.2.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun M => Subtype.ext (Prod.ext
        (eq_zero_of_mem_endFlagUnip_bot (M.2.2).1).symm rfl) }
  { e with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }

/-- **The `so(W)`-slices of a strongly cuspidal function are very cuspidal**: for `f` strongly
cuspidal on `𝔤`, a proper parabolic `P_W` of `SO(W)`, `X ∈ 𝔭_W` and `Y ∈ so(V)`,
`N ↦ f(X + N, Y)` is integrable on `𝔲_W` with integral `0` (the parabolic `P_W × SO(V)` of `Ḡ`). -/
theorem IsScusp.slice_W {f : ↥L.lie → ℂ} (hf : L.IsScusp f) {FW : IsotropicFlag L.QW}
    (hFW : L.IsProperFlagW FW) {X : ↥L.soW} (hX : (X : L.EndW) ∈ L.lieParW FW) (Y : ↥L.soV)
    (μ : Measure ↥(L.lieUnipW FW)) [μ.IsAddHaarMeasure] :
    Integrable (fun N : ↥(L.lieUnipW FW) => f (L.soProdEquiv
      (⟨(X : L.EndW) + N, L.soW.add_mem X.2 (Submodule.mem_inf.1 N.2).1⟩, Y))) μ ∧
    ∫ N : ↥(L.lieUnipW FW), f (L.soProdEquiv
      (⟨(X : L.EndW) + N, L.soW.add_mem X.2 (Submodule.mem_inf.1 N.2).1⟩, Y)) ∂μ = 0 := by
  set e := L.lieUnipBotRight FW
  set X' := L.soProdEquiv (X, Y)
  have hX' : (X' : L.Amb) ∈ L.liePar FW (IsotropicFlag.bot L.QV) :=
    ⟨X'.2, (Submodule.mem_inf.1 hX).2, mem_endFlagStab_bot _ _⟩
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  obtain ⟨hint, h0⟩ := hf.2 FW _ (L.isProperFlagPair_bot_right hFW) X' hX' (μ.map e) this
  set em := e.toHomeomorph.toMeasurableEquiv
  have hkey : (fun N : ↥(L.lieUnipW FW) => f (L.soProdEquiv
      (⟨(X : L.EndW) + N, L.soW.add_mem X.2 (Submodule.mem_inf.1 N.2).1⟩, Y))) =
      (fun M : ↥(L.lieUnip FW (IsotropicFlag.bot L.QV)) => f ⟨(X' : L.Amb) + M,
        L.lie.add_mem X'.2 (L.lieUnip_le_lie _ _ M.2)⟩) ∘ em := by
    funext N
    simp only [Function.comp_apply]
    congr 1
    apply Subtype.ext
    exact Prod.ext rfl (add_zero _).symm
  rw [hkey]
  exact ⟨(integrable_map_equiv em _).mp hint, (integral_map_equiv em _).symm.trans h0⟩

/-- **The `so(V)`-slices of a strongly cuspidal function are very cuspidal** (the parabolic
`SO(W) × P_V` of `Ḡ`), as `IsScusp.slice_W`. -/
theorem IsScusp.slice_V {f : ↥L.lie → ℂ} (hf : L.IsScusp f) {FV : IsotropicFlag L.QV}
    (hFV : L.IsProperFlagV FV) {Y : ↥L.soV} (hY : (Y : L.EndV) ∈ L.lieParV FV) (X : ↥L.soW)
    (μ : Measure ↥(L.lieUnipV FV)) [μ.IsAddHaarMeasure] :
    Integrable (fun N : ↥(L.lieUnipV FV) => f (L.soProdEquiv
      (X, ⟨(Y : L.EndV) + N, L.soV.add_mem Y.2 (Submodule.mem_inf.1 N.2).1⟩))) μ ∧
    ∫ N : ↥(L.lieUnipV FV), f (L.soProdEquiv
      (X, ⟨(Y : L.EndV) + N, L.soV.add_mem Y.2 (Submodule.mem_inf.1 N.2).1⟩)) ∂μ = 0 := by
  set e := L.lieUnipBotLeft FV
  set X' := L.soProdEquiv (X, Y)
  have hX' : (X' : L.Amb) ∈ L.liePar (IsotropicFlag.bot L.QW) FV :=
    ⟨X'.2, mem_endFlagStab_bot _ _, (Submodule.mem_inf.1 hY).2⟩
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  obtain ⟨hint, h0⟩ := hf.2 _ FV (L.isProperFlagPair_bot_left hFV) X' hX' (μ.map e) this
  set em := e.toHomeomorph.toMeasurableEquiv
  have hkey : (fun N : ↥(L.lieUnipV FV) => f (L.soProdEquiv
      (X, ⟨(Y : L.EndV) + N, L.soV.add_mem Y.2 (Submodule.mem_inf.1 N.2).1⟩))) =
      (fun M : ↥(L.lieUnip (IsotropicFlag.bot L.QW) FV) => f ⟨(X' : L.Amb) + M,
        L.lie.add_mem X'.2 (L.lieUnip_le_lie _ _ M.2)⟩) ∘ em := by
    funext N
    simp only [Function.comp_apply]
    congr 1
    apply Subtype.ext
    exact Prod.ext (add_zero _).symm rfl
  rw [hkey]
  exact ⟨(integrable_map_equiv em _).mp hint, (integral_map_equiv em _).symm.trans h0⟩

/-- **A strongly cuspidal function on `𝔤` is a finite sum of tensors of very cuspidal functions**
on `so(W)` and `so(V)`. Write `f = Σᵢ aᵢ ⊗ bᵢ` with test functions
(`exists_eq_sum_pureTensorLie`); rewrite it with linearly independent right factors
(`exists_sum_mul_linearIndependent_right`): the slice conditions `IsScusp.slice_W` then say
`Σₖ (∫ a'ₖ(X + N) dN) b'ₖ = 0`, so every `a'ₖ` is very cuspidal; rewrite again with linearly
independent left factors taken among the `a'ₖ` (`exists_sum_mul_linearIndependent_left`), and
`IsScusp.slice_V` makes the right factors very cuspidal. -/
theorem exists_sum_isVeryCuspidal_of_isScusp {f : ↥L.lie → ℂ} (hf : L.IsScusp f) :
    ∃ (n : ℕ) (fW : Fin n → ↥L.soW → ℂ) (fV : Fin n → ↥L.soV → ℂ),
      (∀ i, L.IsVeryCuspidalW (fW i)) ∧ (∀ i, L.IsVeryCuspidal (fV i)) ∧
      f = ∑ i, L.pureTensorLie (fW i) (fV i) := by
  obtain ⟨n, a, b, ha, hb, hfab⟩ := L.exists_eq_sum_pureTensorLie hf.1
  have hsum0 : ∀ x y, f (L.soProdEquiv (x, y)) = ∑ i, a i x * b i y := fun x y => by
    rw [hfab, Finset.sum_apply]
    simp
  -- linearly independent right factors
  obtain ⟨m, a', b', hli, hb'from, ha'span, hsum1⟩ := exists_sum_mul_linearIndependent_right a b
  have ha' : ∀ k, IsTestFn (a' k) := fun k =>
    isTestFn_of_mem_span (by rintro _ ⟨i, rfl⟩; exact ha i) (ha'span k)
  have hcW : ∀ k, L.IsVeryCuspidalW (a' k) := by
    intro k
    refine ⟨ha' k, fun FW hFW X hX μ hμ => ?_⟩
    haveI := hμ
    refine ⟨(L.isTestFn_slice_W (ha' k) FW X).integrable μ, ?_⟩
    refine eq_zero_of_sum_mul_eq_zero (c := fun k' => ∫ N : ↥(L.lieUnipW FW),
      a' k' ⟨(X : L.EndW) + N, L.soW.add_mem X.2 (Submodule.mem_inf.1 N.2).1⟩ ∂μ) hli
      (fun y => ?_) k
    have h0 := (IsScusp.slice_W L hf hFW hX y μ).2
    simp_rw [hsum0, hsum1] at h0
    rw [integral_finsetSum _ fun j _ =>
      ((L.isTestFn_slice_W (ha' j) FW X).integrable μ).mul_const _] at h0
    simpa only [integral_mul_const] using h0
  -- linearly independent left factors, taken among the `a'ₖ`
  obtain ⟨p, a'', b'', hli', ha''from, hb''span, hsum2⟩ :=
    exists_sum_mul_linearIndependent_left a' b'
  have hb' : ∀ k, IsTestFn (b' k) := fun k => by
    obtain ⟨i, hi⟩ := hb'from k
    rw [hi]; exact hb i
  have hb'' : ∀ j, IsTestFn (b'' j) := fun j =>
    isTestFn_of_mem_span (by rintro _ ⟨i, rfl⟩; exact hb' i) (hb''span j)
  have hcW'' : ∀ j, L.IsVeryCuspidalW (a'' j) := fun j => by
    obtain ⟨k, hk⟩ := ha''from j
    rw [hk]; exact hcW k
  have hcV : ∀ j, L.IsVeryCuspidal (b'' j) := by
    intro j
    refine ⟨hb'' j, fun FV hFV Y hY μ hμ => ?_⟩
    haveI := hμ
    refine ⟨(L.isTestFn_slice_V (hb'' j) FV Y).integrable μ, ?_⟩
    refine eq_zero_of_sum_mul_eq_zero (c := fun j' => ∫ N : ↥(L.lieUnipV FV),
      b'' j' ⟨(Y : L.EndV) + N, L.soV.add_mem Y.2 (Submodule.mem_inf.1 N.2).1⟩ ∂μ) hli'
      (fun x => ?_) j
    have h0 := (IsScusp.slice_V L hf hFV hY x μ).2
    simp_rw [hsum0, hsum1, hsum2] at h0
    rw [integral_finsetSum _ fun i _ =>
      ((L.isTestFn_slice_V (hb'' i) FV Y).integrable μ).const_mul _] at h0
    simp only [integral_const_mul] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨p, a'', b'', hcW'', hcV, funext fun Z => ?_⟩
  obtain ⟨q, rfl⟩ := L.soProdEquiv.surjective Z
  rw [hsum0, hsum1, hsum2, Finset.sum_apply]
  simp

/-- **A tensor of very cuspidal functions is strongly cuspidal on `𝔤`**: for a proper parabolic
`P_W × P_V` of `Ḡ` (proper on one factor, `isProperFlagW_or_isProperFlagV`), a Haar measure on
`𝔲 = 𝔲_W × 𝔲_V` (`lieUnipEquiv`) is a multiple of a product of Haar measures, and
`∫ f_W(X_W + N_W) f_V(X_V + N_V) = (∫ f_W(X_W + N_W)) (∫ f_V(X_V + N_V))`
(`integral_prod_mul`), one factor of which vanishes. -/
theorem isScusp_pureTensorLie {fW : ↥L.soW → ℂ} {fV : ↥L.soV → ℂ} (hW : L.IsVeryCuspidalW fW)
    (hV : L.IsVeryCuspidal fV) : L.IsScusp (L.pureTensorLie fW fV) := by
  refine ⟨L.isTestFn_pureTensorLie hW.1 hV.1, fun FW FV hP X hX μ hμ => ?_⟩
  haveI := hμ
  haveI := isTopologicalRing_of_moduleTopology F L.EndW
  haveI := isTopologicalRing_of_moduleTopology F L.EndV
  haveI := submodule_isTopologicalAddGroup (L.lieUnipW FW)
  haveI := submodule_isTopologicalAddGroup (L.lieUnipV FV)
  obtain ⟨_, _, _, _, _⟩ := submodule_topology (L.lieUnipW FW)
  obtain ⟨_, _, _, _, _⟩ := submodule_topology (L.lieUnipV FV)
  set E := L.lieUnipEquiv FW FV
  set μW : Measure ↥(L.lieUnipW FW) := Measure.addHaar
  set μV : Measure ↥(L.lieUnipV FV) := Measure.addHaar
  haveI : (μ.map E).IsAddHaarMeasure := E.isAddHaarMeasure_map μ
  set c := Measure.addHaarScalarFactor (μ.map E) (μW.prod μV)
  have hc : μ.map E = c • (μW.prod μV) := Measure.isAddLeftInvariant_eq_smul _ _
  set XW : ↥L.soW := (L.soProdEquiv.symm X).1
  set XV : ↥L.soV := (L.soProdEquiv.symm X).2
  have hXW : (XW : L.EndW) ∈ L.lieParW FW := ⟨XW.2, (Submodule.mem_inf.1 hX).2.1⟩
  have hXV : (XV : L.EndV) ∈ L.lieParV FV := ⟨XV.2, (Submodule.mem_inf.1 hX).2.2⟩
  set gW : ↥(L.lieUnipW FW) → ℂ := fun N =>
    fW ⟨(XW : L.EndW) + N, L.soW.add_mem XW.2 (Submodule.mem_inf.1 N.2).1⟩
  set gV : ↥(L.lieUnipV FV) → ℂ := fun N =>
    fV ⟨(XV : L.EndV) + N, L.soV.add_mem XV.2 (Submodule.mem_inf.1 N.2).1⟩
  have hkey : (fun N : ↥(L.lieUnip FW FV) => L.pureTensorLie fW fV
      ⟨(X : L.Amb) + N, L.lie.add_mem X.2 (L.lieUnip_le_lie FW FV N.2)⟩) =
      (fun q : ↥(L.lieUnipW FW) × ↥(L.lieUnipV FV) => gW q.1 * gV q.2) ∘ E := rfl
  have hint : Integrable (fun q : ↥(L.lieUnipW FW) × ↥(L.lieUnipV FV) => gW q.1 * gV q.2)
      (μ.map E) := by
    rw [hc]
    exact (((L.isTestFn_slice_W hW.1 FW XW).integrable μW).mul_prod
      ((L.isTestFn_slice_V hV.1 FV XV).integrable μV)).smul_measure ENNReal.coe_ne_top
  set em := E.toHomeomorph.toMeasurableEquiv
  have hem : μ.map E = μ.map em := rfl
  rw [hkey]
  refine ⟨(integrable_map_equiv em _).mp (hem ▸ hint), ?_⟩
  refine (E.toHomeomorph.measurableEmbedding.integral_map
    (fun q : ↥(L.lieUnipW FW) × ↥(L.lieUnipV FV) => gW q.1 * gV q.2)).symm.trans ?_
  change ∫ q, gW q.1 * gV q.2 ∂(μ.map E) = 0
  rw [hc, integral_smul_nnreal_measure, integral_prod_mul]
  rcases L.isProperFlagW_or_isProperFlagV hP with h | h
  · rw [(hW.2 FW h XW hXW μW inferInstance).2, zero_mul, smul_zero]
  · rw [(hV.2 FV h XV hXV μV inferInstance).2, mul_zero, smul_zero]

/-- Strongly cuspidal functions on `𝔤` are closed under finite sums. -/
theorem isScusp_sum {ι : Type*} (t : Finset ι) {f : ι → ↥L.lie → ℂ}
    (hf : ∀ i ∈ t, L.IsScusp (f i)) : L.IsScusp (∑ i ∈ t, f i) := by
  refine ⟨(testFnSubmodule ↥L.lie).sum_mem fun i hi => (hf i hi).1, fun FW FV hP X hX μ hμ => ?_⟩
  simp only [Finset.sum_apply]
  exact ⟨integrable_finsetSum _ fun i hi => ((hf i hi).2 FW FV hP X hX μ hμ).1,
    (integral_finsetSum _ fun i hi => ((hf i hi).2 FW FV hP X hX μ hμ).1).trans
      (Finset.sum_eq_zero fun i hi => ((hf i hi).2 FW FV hP X hX μ hμ).2)⟩

/-- **Strongly cuspidal functions on `𝔤 = so(W) ⊕ so(V)` are the finite sums of tensors of very
cuspidal functions** on `so(W)` and `so(V)` (Waldspurger 2010 §6.1 (1), p. 1204, on each
factor): `exists_sum_isVeryCuspidal_of_isScusp` and `isScusp_pureTensorLie`. -/
theorem isScusp_iff_exists_sum {f : ↥L.lie → ℂ} :
    L.IsScusp f ↔ ∃ (n : ℕ) (fW : Fin n → ↥L.soW → ℂ) (fV : Fin n → ↥L.soV → ℂ),
      (∀ i, L.IsVeryCuspidalW (fW i)) ∧ (∀ i, L.IsVeryCuspidal (fV i)) ∧
      f = ∑ i, L.pureTensorLie (fW i) (fV i) := by
  refine ⟨L.exists_sum_isVeryCuspidal_of_isScusp, ?_⟩
  rintro ⟨n, fW, fV, hW, hV, rfl⟩
  exact L.isScusp_sum _ fun i _ => L.isScusp_pureTensorLie (hW i) (hV i)

end Scusp

end LuoDatum

end GSpinGGP
