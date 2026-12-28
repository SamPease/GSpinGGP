/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.DiagCentralizer
import GSpinGGP.GGP.FixMulTorus

/-!
# Harmonic analysis on `T_x`: parabolics, strong cuspidality, `θ_f` at elliptic points

Let `x ∈ GSpin(W)(F)` and `T_x = torusOf x = GSpin(W''_x)_x`, the elements of `GSpin(W)(F)`
commuting with `x` and acting trivially on `W'_x = ker(P(x) − 1)`.  For semisimple `x` it is the
factor `H''_x` of the centralizer `G_x = G'_x × (H''_x × H''_x)` of `diag x` (Thesis Prop 12.3.1;
Beuzart-Plessis, Astérisque 418, (11.1.1), p. 234; `centProd`, `GGP/DiagCentralizer.lean`).
For semisimple `x`, `T_x` is a connected reductive group (it is `P⁻¹(Z_{SO(W''_x)}(x̄))`,
connected by Steinberg since the derived group of `GSpin` is simply connected), not a torus in
general.  The proof of
Thesis Prop 12.3.1 (= BP Prop 11.6.1) uses on `T_x` the notions of Beuzart-Plessis §5.1–5.2 for
the group `T_x`: strongly cuspidal functions, and `θ_f`, which it reads at elliptic regular points
of `T_x` only.  This file defines them by their printed formulas.

## Parabolic subgroups of `T_x`

Let `x` be semisimple (the case of Thesis Prop 12.3.1; only then is `T_x` reductive).  The proper
parabolic subgroups of `T_x` are the groups `T_x ∩ P_Fl`, `Fl` an isotropic flag of `W`
with `x ∈ P_Fl` (`IsXStableFlag`) and `T_x ⊄ P_Fl` (`IsTxProperFlag`), with unipotent radical
`T_x ∩ N_Fl` (`txParabolic`, `txUnip`).  Both directions, in terms of `F`-rational cocharacters
(`P_G(λ) = {g | lim_{t→0} λ(t) g λ(t)⁻¹ exists}`, `N_G(λ)`: the limit is `1`; every
`F`-parabolic of a connected reductive group is a `P(λ)`, with unipotent radical `N(λ)`):
* *every proper parabolic of `T_x` is of this form.*  Let `μ` be an `F`-cocharacter of `T_x`.
  Since `T_x` is closed in `GSpin(W)`, `P_{T_x}(μ) = T_x ∩ P_{GSpin(W)}(μ)` and
  `N_{T_x}(μ) = T_x ∩ N_{GSpin(W)}(μ)`.  `P_{GSpin(W)}(μ)` is the stabilizer `P_Fl` of the
  isotropic flag `Z_i = ⊕_{n ≥ n_i} W_n` (`n_1 > ⋯ > n_s > 0` the positive weights of `μ` on `W`),
  with unipotent radical `N_Fl` (Thesis §5.1.2); `x` commutes with `μ`, so it preserves the weight
  spaces and `Fl` is `x`-stable.  The parabolic is proper iff `T_x ⊄ P_Fl`.
* *every `x`-stable flag gives a parabolic of `T_x`.*  Let `x ∈ P_Fl`.  As `P(x)` is semisimple and
  preserves the flag, choose `P(x)`-stable complements `Z_i = Z_{i−1} ⊕ Y_i`, a `P(x)`-stable
  complement `Y_0` of `Z_k` in `Z_k^⊥` (nondegenerate), and in the nondegenerate `P(x)`-stable
  `Y_0^⊥ ⊇ Z_k` a `P(x)`-stable complement `C` of `Z_k`; replacing `c` by `c − φ(c)`, where
  `B(φ(c), c') = ½ B(c, c')` (`φ` is `P(x)`-equivariant since `B` is `P(x)`-invariant), makes it
  isotropic, and the decomposition dual to the `Y_i` splits it as `⊕ Y'_i`.  The cocharacter `λ` of
  `SO(W)` acting by `t^{k+1−i}` on `Y_i`, `t^{−(k+1−i)}` on `Y'_i` and trivially on `Y_0` commutes
  with `P(x)`, has `P(λ) = P_Fl`, and lifts to `GSpin(W)` (the kernel `F^×` of `GSpin → SO` is a
  split torus).  It preserves `W'_x` and `W''_x`; write `λ = λ'λ''` with `λ'` acting on `W'_x`
  only and `λ''` on `W''_x` only.  Then `λ''` is a cocharacter of `T_x`, `λ'` centralizes `T_x`
  (both are connected, and commute in `SO(W)`), so for `g ∈ T_x`,
  `λ(t) g λ(t)⁻¹ = λ''(t) g λ''(t)⁻¹`: `T_x ∩ P_Fl = P_{T_x}(λ'')` and
  `T_x ∩ N_Fl = N_{T_x}(λ'')`.

## Strong cuspidality (BP §5.1, p. 107–108)

`f` is strongly cuspidal if `∫_{U(F)} f(m u) du = 0` for every proper parabolic `P = M U` of `T_x`
and every `m ∈ M(F)` (`f^P = 0`).  As for `G` (`IsStronglyCuspidal`), we quantify over
`p ∈ P(F)` instead of `m ∈ M(F)` (equivalent by left invariance of `du`, since `P = M U`), and
include integrability of `u ↦ f(p u)` (automatic for `C_c^∞` functions,
`isTxStronglyCuspidal_iff_of_mem_testFunctions`).

## Main definitions

* `IsXStableFlag`, `IsTxProperFlag`, `txParabolic`, `txUnip`: the proper parabolic subgroups of
  `T_x` and their unipotent radicals.
* `IsTxStronglyCuspidal`: strong cuspidality on `T_x(F)`.
* `txScalar`: the central scalars `F^× ⊆ T_x(F)`.
* `IsTxChiEquivariant`, `HasCompactSupportModTxScalars`, `TxScuspTestFn`: the space
  `C_c^∞` modulo `F^×`, `χ_W`-equivariant and strongly cuspidal, on `T_x(F)`.
-/

noncomputable section

open MeasureTheory
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) (x : ↥(GSpin d.QW))

/-! ## Topology of `T_x(F)` -/

/-- `T_x(F)` is locally compact: closed in `GSpin(W)(F)` (`isClosed_torusOf`), which is closed in
`C(W)^×`. -/
instance locallyCompactSpace_torusOf : LocallyCompactSpace ↥(d.torusOf x) := by
  have := subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin d.QW)
  exact (isClosed_torusOf x).locallyCompactSpace

instance t2Space_torusOf : T2Space ↥(d.torusOf x) := by
  have : T2Space ↥(GSpin d.QW) := subgroup_t2Space F (CliffordAlgebra d.QW) (GSpin d.QW)
  infer_instance

instance secondCountableTopology_torusOf : SecondCountableTopology ↥(d.torusOf x) := by
  have := subgroup_secondCountableTopology F _ (GSpin d.QW)
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-! ## Parabolic subgroups of `T_x` -/

/-- An isotropic flag `Fl` of `W` is **`x`-stable**: `x ∈ P_Fl(F)`, i.e. `P(x)` preserves every
member of the flag. -/
def IsXStableFlag (Fl : IsotropicFlag d.QW) : Prop := x ∈ flagStab Fl

/-- **The parabolic subgroup `T_x ∩ P_Fl` of `T_x`** (module docstring: for semisimple `x` and
`x`-stable `Fl` these are exactly the parabolic subgroups of `T_x`). -/
def txParabolic (Fl : IsotropicFlag d.QW) : Subgroup ↥(d.torusOf x) :=
  (flagStab Fl).subgroupOf (d.torusOf x)

/-- **The unipotent radical `T_x ∩ N_Fl` of `T_x ∩ P_Fl`** (module docstring; for semisimple `x`
and `x`-stable `Fl`). -/
def txUnip (Fl : IsotropicFlag d.QW) : Subgroup ↥(d.torusOf x) :=
  (flagUnip Fl).subgroupOf (d.torusOf x)

/-- `Fl` gives a **proper** parabolic subgroup of `T_x`: it is `x`-stable and `T_x ⊄ P_Fl`
(module docstring: for `x` semisimple these flags give exactly the proper parabolic subgroups of
`T_x`). -/
def IsTxProperFlag (Fl : IsotropicFlag d.QW) : Prop :=
  d.IsXStableFlag x Fl ∧ ¬ d.torusOf x ≤ flagStab Fl

variable {d x}

theorem mem_txParabolic {Fl : IsotropicFlag d.QW} {p : ↥(d.torusOf x)} :
    p ∈ d.txParabolic x Fl ↔ (p : ↥(GSpin d.QW)) ∈ flagStab Fl :=
  Subgroup.mem_subgroupOf

theorem mem_txUnip {Fl : IsotropicFlag d.QW} {u : ↥(d.torusOf x)} :
    u ∈ d.txUnip x Fl ↔ (u : ↥(GSpin d.QW)) ∈ flagUnip Fl :=
  Subgroup.mem_subgroupOf

theorem txUnip_le_txParabolic (Fl : IsotropicFlag d.QW) : d.txUnip x Fl ≤ d.txParabolic x Fl :=
  fun _ hu => mem_txParabolic.2 (mem_txUnip.1 hu).1

/-- A proper flag for `T_x` gives a proper subgroup `T_x ∩ P_Fl ≠ T_x`. -/
theorem IsTxProperFlag.txParabolic_ne_top {Fl : IsotropicFlag d.QW} (h : d.IsTxProperFlag x Fl) :
    d.txParabolic x Fl ≠ ⊤ := by
  intro htop
  exact h.2 fun t ht => Subgroup.mem_subgroupOf.1 (htop.symm ▸
    (Subgroup.mem_top (⟨t, ht⟩ : ↥(d.torusOf x)) :
      (⟨t, ht⟩ : ↥(d.torusOf x)) ∈ (⊤ : Subgroup ↥(d.torusOf x))))

/-- For an `x`-stable flag, properness is `T_x ∩ P_Fl ≠ T_x`. -/
theorem isTxProperFlag_iff {Fl : IsotropicFlag d.QW} (hx : d.IsXStableFlag x Fl) :
    d.IsTxProperFlag x Fl ↔ d.txParabolic x Fl ≠ ⊤ := by
  refine ⟨IsTxProperFlag.txParabolic_ne_top, fun h => ⟨hx, fun hle => h ?_⟩⟩
  rw [eq_top_iff]
  exact fun t _ => mem_txParabolic.2 (hle t.property)

variable (d x)

theorem isClosed_txParabolic (Fl : IsotropicFlag d.QW) :
    IsClosed (d.txParabolic x Fl : Set ↥(d.torusOf x)) :=
  (isClosed_flagStab Fl).preimage continuous_subtypeVal

theorem isClosed_txUnip (Fl : IsotropicFlag d.QW) :
    IsClosed (d.txUnip x Fl : Set ↥(d.torusOf x)) :=
  (isClosed_flagUnip Fl).preimage continuous_subtypeVal

/-- `T_x(F) ∩ N_Fl(F)` is locally compact (closed in `T_x(F)`), so it carries a Haar measure. -/
instance locallyCompactSpace_txUnip (Fl : IsotropicFlag d.QW) :
    LocallyCompactSpace ↥(d.txUnip x Fl) :=
  (d.isClosed_txUnip x Fl).locallyCompactSpace

/-! ## Strong cuspidality on `T_x` -/

/-- **Strongly cuspidal functions on `T_x(F)`** (Beuzart-Plessis, Astérisque 418, §5.1,
pp. 107–108, for the connected reductive group `T_x`, `x` semisimple): for every proper parabolic
subgroup `P = M U` of `T_x`, `f^P = 0`, i.e. `∫_{U(F)} f(m u) du = 0` for all `m ∈ M(F)`.  For
semisimple `x` the proper parabolics of `T_x` are the `T_x ∩ P_Fl` for `IsTxProperFlag` flags,
with unipotent radical `T_x ∩ N_Fl` (module docstring); as for `G` (`IsStronglyCuspidal`) the
condition is stated for all `p ∈ P(F)` (equivalent, `P = M U` and `du` is left invariant), with
integrability of `u ↦ f(p u)` included (automatic on `C_c^∞(T_x(F))`). -/
def IsTxStronglyCuspidal (f : ↥(d.torusOf x) → ℂ) : Prop :=
  ∀ Fl : IsotropicFlag d.QW, d.IsTxProperFlag x Fl → ∀ p ∈ d.txParabolic x Fl,
    Integrable (fun u : ↥(d.txUnip x Fl) => f (p * u)) Measure.haar ∧
      ∫ u : ↥(d.txUnip x Fl), f (p * u) ∂Measure.haar = 0

variable {d x}

/-- For `f ∈ C_c^∞(T_x(F))`, `u ↦ f(p u)` is integrable on `T_x(F) ∩ N_Fl(F)` (continuous with
compact support on a closed subgroup). -/
theorem integrable_txUnip_of_mem_testFunctions {f : ↥(d.torusOf x) → ℂ}
    (hf : f ∈ testFunctions ↥(d.torusOf x)) (Fl : IsotropicFlag d.QW) (p : ↥(d.torusOf x)) :
    Integrable (fun u : ↥(d.txUnip x Fl) => f (p * u)) Measure.haar := by
  have hemb : Topology.IsClosedEmbedding (fun u : ↥(d.txUnip x Fl) => p * (u : ↥(d.torusOf x))) :=
    (Homeomorph.mulLeft p).isClosedEmbedding.comp
      (d.isClosed_txUnip x Fl).isClosedEmbedding_subtypeVal
  exact (hf.1.continuous.comp hemb.continuous).integrable_of_hasCompactSupport
    (hf.2.comp_isClosedEmbedding hemb)

/-- On `C_c^∞(T_x(F))`, strong cuspidality is the vanishing of the constant terms. -/
theorem isTxStronglyCuspidal_iff_of_mem_testFunctions {f : ↥(d.torusOf x) → ℂ}
    (hf : f ∈ testFunctions ↥(d.torusOf x)) :
    d.IsTxStronglyCuspidal x f ↔ ∀ Fl : IsotropicFlag d.QW, d.IsTxProperFlag x Fl →
      ∀ p ∈ d.txParabolic x Fl, ∫ u : ↥(d.txUnip x Fl), f (p * u) ∂Measure.haar = 0 :=
  ⟨fun h Fl hFl p hp => (h Fl hFl p hp).2, fun h Fl hFl p hp =>
    ⟨integrable_txUnip_of_mem_testFunctions hf Fl p, h Fl hFl p hp⟩⟩

theorem isTxStronglyCuspidal_zero : d.IsTxStronglyCuspidal x 0 :=
  fun _ _ _ _ => ⟨integrable_zero _ _ _, by simp⟩

theorem IsTxStronglyCuspidal.add {f g : ↥(d.torusOf x) → ℂ} (hf : d.IsTxStronglyCuspidal x f)
    (hg : d.IsTxStronglyCuspidal x g) : d.IsTxStronglyCuspidal x (f + g) := by
  intro Fl hFl p hp
  obtain ⟨hfi, hf0⟩ := hf Fl hFl p hp
  obtain ⟨hgi, hg0⟩ := hg Fl hFl p hp
  refine ⟨hfi.add hgi, ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hfi hgi, hf0, hg0, add_zero]

theorem IsTxStronglyCuspidal.smul {f : ↥(d.torusOf x) → ℂ} (hf : d.IsTxStronglyCuspidal x f)
    (c : ℂ) : d.IsTxStronglyCuspidal x (c • f) := by
  intro Fl hFl p hp
  obtain ⟨hfi, hf0⟩ := hf Fl hFl p hp
  refine ⟨hfi.const_mul c, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul, hf0, mul_zero]

/-! ## Central character and the test-function space on `T_x` -/

variable (d x)

/-- **The central scalars `F^× ⊆ T_x(F)`** (`scalar_mem_torusOf`): `c ↦ c · 1`. -/
def txScalar : Fˣ →* ↥(d.torusOf x) :=
  (scalarGSpin d.QW).codRestrict (d.torusOf x) (d.scalar_mem_torusOf x)

@[simp] theorem coe_txScalar (c : Fˣ) : (d.txScalar x c : ↥(GSpin d.QW)) = scalarGSpin d.QW c :=
  rfl

/-- `f(c t) = χ_W(c)⁻¹ f(t)` for `c ∈ F^×` (the convention of `IsChiEquivariant` on `G`). -/
def IsTxChiEquivariant (χW : Fˣ →* Circle) (f : ↥(d.torusOf x) → ℂ) : Prop :=
  ∀ (c : Fˣ) (t : ↥(d.torusOf x)), f (d.txScalar x c * t) = (((χW c)⁻¹ : Circle) : ℂ) * f t

/-- `f` is compactly supported modulo `F^×`: `supp f ⊆ F^× · C` for a compact `C`. -/
def HasCompactSupportModTxScalars (f : ↥(d.torusOf x) → ℂ) : Prop :=
  ∃ C : Set ↥(d.torusOf x), IsCompact C ∧
    Function.support f ⊆ ((d.txScalar x).range : Set ↥(d.torusOf x)) * C

section Ultrametric

/-! The test-function space is the `p`-adic one (locally constant functions), as `ScuspTestFn`. -/

/-- **The strongly cuspidal test functions on `T_x(F)` with central character `χ_W`**: locally
constant, `χ_W`-equivariant under `F^×`, compactly supported modulo `F^×` and strongly cuspidal
(the `T_x` analogue of `ScuspTestFn`; for `χ_W` trivial on a compact open subgroup these are the
functions `chiProj φ` of `φ ∈ C_c^∞(T_x(F))` strongly cuspidal). -/
def TxScuspTestFn [IsUltrametricDist F] (χW : Fˣ →* Circle) : Set (↥(d.torusOf x) → ℂ) :=
  {f | IsLocallyConstant f ∧ d.IsTxChiEquivariant x χW f ∧ d.HasCompactSupportModTxScalars x f ∧
    d.IsTxStronglyCuspidal x f}

variable {d x}

theorem zero_mem_txScuspTestFn [IsUltrametricDist F] (χW : Fˣ →* Circle) :
    (0 : ↥(d.torusOf x) → ℂ) ∈
    d.TxScuspTestFn x χW :=
  ⟨IsLocallyConstant.const 0, fun _ _ => by simp, ⟨∅, isCompact_empty, by simp⟩,
    isTxStronglyCuspidal_zero⟩

theorem add_mem_txScuspTestFn [IsUltrametricDist F] {χW : Fˣ →* Circle} {f g : ↥(d.torusOf x) → ℂ}
    (hf : f ∈ d.TxScuspTestFn x χW) (hg : g ∈ d.TxScuspTestFn x χW) :
    f + g ∈ d.TxScuspTestFn x χW := by
  obtain ⟨hf1, hf2, ⟨C₁, hC₁, hs₁⟩, hf4⟩ := hf
  obtain ⟨hg1, hg2, ⟨C₂, hC₂, hs₂⟩, hg4⟩ := hg
  refine ⟨hf1.add hg1, fun c t => ?_, ⟨C₁ ∪ C₂, hC₁.union hC₂, fun t ht => ?_⟩, hf4.add hg4⟩
  · simp only [Pi.add_apply, hf2 c t, hg2 c t, mul_add]
  · rcases Function.support_add f g ht with h | h
    · exact Set.mul_subset_mul_left Set.subset_union_left (hs₁ h)
    · exact Set.mul_subset_mul_left Set.subset_union_right (hs₂ h)

theorem smul_mem_txScuspTestFn [IsUltrametricDist F] {χW : Fˣ →* Circle} {f : ↥(d.torusOf x) → ℂ}
    (hf : f ∈ d.TxScuspTestFn x χW) (c : ℂ) : c • f ∈ d.TxScuspTestFn x χW := by
  obtain ⟨hf1, hf2, ⟨C, hC, hs⟩, hf4⟩ := hf
  refine ⟨hf1.comp (c • ·), fun a t => ?_,
    ⟨C, hC, (Function.support_const_smul_subset c f).trans hs⟩, hf4.smul c⟩
  simp only [Pi.smul_apply, smul_eq_mul, hf2 a t]
  ring

variable (d x) in
/-- `TxScuspTestFn` as a complex vector space. -/
def txScuspTestFnSubmodule [IsUltrametricDist F] (χW : Fˣ →* Circle) :
    Submodule ℂ (↥(d.torusOf x) → ℂ) where
  carrier := d.TxScuspTestFn x χW
  zero_mem' := zero_mem_txScuspTestFn χW
  add_mem' := add_mem_txScuspTestFn
  smul_mem' c _ hf := smul_mem_txScuspTestFn hf c

end Ultrametric

/-! ## The Lie algebra `𝔱_x` and `T_x` as a subgroup of `C(W)^×` -/

/-- **`𝔱_x = Lie(T_x)`**: the `X ∈ gspin(W)` commuting with `x` and killing `W'_x`
(`T_x = Z_{GSpin(W)}(x) ∩ Fix(W'_x)`, and in characteristic `0` the Lie algebra of an intersection
is the intersection of the Lie algebras: `Lie Z(x) = {X | Ad(x) X = X}` and
`Lie Fix(W'_x) = {X | [X, w] = 0 for w ∈ W'_x}`).  It contains the scalars `F · 1`
(`algebraMap_mem_lieTx`), unlike `lieTorus` (`Lie(T_x/F^×) ⊆ so(W)`). -/
def lieTx : LieSubalgebra F (CliffordAlgebra d.QW) where
  carrier := {X | X ∈ gspin d.QW ∧
    X * (((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) =
      (((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) * X ∧
    ∀ w ∈ fixedSub x, adV d.QW X w = 0}
  add_mem' := by
    rintro X Y ⟨hX0, hX1, hX2⟩ ⟨hY0, hY1, hY2⟩
    refine ⟨add_mem hX0 hY0, ?_, fun w hw => ?_⟩
    · rw [add_mul, mul_add, hX1, hY1]
    · rw [map_add, LinearMap.add_apply, hX2 w hw, hY2 w hw, add_zero]
  zero_mem' := ⟨zero_mem _, by simp, fun w _ => by simp⟩
  smul_mem' := by
    rintro c X ⟨hX0, hX1, hX2⟩
    refine ⟨(gspin d.QW).smul_mem c hX0, ?_, fun w hw => ?_⟩
    · rw [smul_mul_assoc, mul_smul_comm, hX1]
    · rw [map_smul, LinearMap.smul_apply, hX2 w hw, smul_zero]
  lie_mem' := by
    rintro X Y ⟨hX0, hX1, hX2⟩ ⟨hY0, hY1, hY2⟩
    refine ⟨(gspin d.QW).lie_mem hX0 hY0, ?_, fun w hw => ?_⟩
    · rw [Ring.lie_def]
      exact (Commute.mul_left (a := X) hX1 hY1).sub_left (Commute.mul_left (a := Y) hY1 hX1)
    · have hXw : X * CliffordAlgebra.ι d.QW w = CliffordAlgebra.ι d.QW w * X := by
        have := ι_adV hX0 w
        rw [hX2 w hw, map_zero] at this
        exact (sub_eq_zero.1 this.symm)
      have hYw : Y * CliffordAlgebra.ι d.QW w = CliffordAlgebra.ι d.QW w * Y := by
        have := ι_adV hY0 w
        rw [hY2 w hw, map_zero] at this
        exact (sub_eq_zero.1 this.symm)
      have e1 : X * Y * CliffordAlgebra.ι d.QW w = CliffordAlgebra.ι d.QW w * X * Y := by
        rw [mul_assoc, hYw, ← mul_assoc, hXw]
      have e2 : Y * X * CliffordAlgebra.ι d.QW w = CliffordAlgebra.ι d.QW w * Y * X := by
        rw [mul_assoc, hXw, ← mul_assoc, hYw]
      rw [adV_apply, Ring.lie_def, sub_mul, mul_sub, e1, e2]
      simp only [mul_assoc, sub_self, map_zero]

variable {d x}

theorem mem_lieTx {X : CliffordAlgebra d.QW} : X ∈ d.lieTx x ↔ X ∈ gspin d.QW ∧
    X * (((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) =
      (((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) * X ∧
    ∀ w ∈ fixedSub x, adV d.QW X w = 0 := Iff.rfl

/-- **Membership in `𝔱_x` by commutation**: `X ∈ gspin(W)` commuting with `x` and with `ι(W'_x)`. -/
theorem mem_lieTx_iff_commute {X : CliffordAlgebra d.QW} : X ∈ d.lieTx x ↔ X ∈ gspin d.QW ∧
    Commute X ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
      ∀ w ∈ fixedSub x, Commute X (CliffordAlgebra.ι d.QW w) :=
  mem_lieTx.trans (and_congr_right fun h => and_congr_right fun _ => forall₂_congr fun w _ => by
    rw [← (CliffordAlgebra.ι_injective d.QW).eq_iff, ι_adV h, map_zero, sub_eq_zero]; rfl)

/-- The scalars `F · 1` lie in `𝔱_x`. -/
theorem algebraMap_mem_lieTx (c : F) : algebraMap F (CliffordAlgebra d.QW) c ∈ d.lieTx x := by
  refine ⟨?_, Algebra.commutes c _, fun w _ => ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact (gspin d.QW).smul_mem c (one_mem_gspin d.QW)
  · rw [adV_apply, Algebra.commutes, sub_self, map_zero]

variable (d x)

/-- **`𝔰_x = 𝔱_x ∩ so(W)`**, the traceless part of `𝔱_x`: the Lie algebra of the image of `T_x`
in `SO(W)` (`gspin(W) = F ⊕ so(W)`, Thesis Prop. 5.1.3.1; `lieTx_eq_span_one_sup_lieTxTraceless`).
The invariant form on `𝔱_x` is the trace form `cliffTraceBilin` of `C(W)`. -/
def lieTxTraceless : LieSubalgebra F (CliffordAlgebra d.QW) := d.lieTx x ⊓ soSub d.QW

variable {d x}

theorem mem_lieTxTraceless {X : CliffordAlgebra d.QW} :
    X ∈ d.lieTxTraceless x ↔ X ∈ d.lieTx x ∧ X ∈ soSub d.QW := Iff.rfl

theorem lieTxTraceless_le_lieTx : d.lieTxTraceless x ≤ d.lieTx x := inf_le_left

variable (d x)

/-- **`𝔱_x = F · 1 ⊕ 𝔰_x`** (sum part; `disjoint_span_one_lieTxTraceless` is the directness): the
splitting `gspin(W) = F ⊕ so(W)` (Thesis Prop. 5.1.3.1) restricted to `𝔱_x ∋ 1`. -/
theorem lieTx_eq_span_one_sup_lieTxTraceless :
    (d.lieTx x).toSubmodule =
      Submodule.span F {(1 : CliffordAlgebra d.QW)} ⊔ (d.lieTxTraceless x).toSubmodule := by
  have h1 : (1 : CliffordAlgebra d.QW) ∈ d.lieTx x := by
    simpa using algebraMap_mem_lieTx (d := d) (x := x) 1
  apply le_antisymm
  · intro X hX
    have hX' : X ∈ (gspin d.QW).toSubmodule := (mem_lieTx.1 hX).1
    rw [gspin_eq_span_one_sup_soSub, Submodule.mem_sup] at hX'
    obtain ⟨y, hy, z, hz, rfl⟩ := hX'
    have hyT : y ∈ d.lieTx x := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      exact (d.lieTx x).smul_mem c h1
    have hzT : z ∈ d.lieTx x := by
      simpa using (d.lieTx x).sub_mem hX hyT
    exact Submodule.add_mem_sup hy ⟨hzT, hz⟩
  · refine sup_le ?_ fun X hX => hX.1
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact h1

/-- `F · 1 ∩ 𝔰_x = 0`. -/
theorem disjoint_span_one_lieTxTraceless :
    Disjoint (Submodule.span F {(1 : CliffordAlgebra d.QW)}) (d.lieTxTraceless x).toSubmodule :=
  (disjoint_span_one_soSub d.QW).mono_right fun _ hX => hX.2

/-- `T_x(F)` as a subgroup of `C(W)^×` (the setting of `regularSet`, `ellipticRegularSet` and the
quasi-character API of `Foundations/LocalGroups`). -/
def txAmb : Subgroup (CliffordAlgebra d.QW)ˣ := (d.torusOf x).map (GSpin d.QW).subtype

/-- `T_x(F) ≃ txAmb`. -/
def txAmbEquiv : ↥(d.torusOf x) ≃* ↥(d.txAmb x) :=
  (d.torusOf x).equivMapOfInjective _ Subtype.val_injective

@[simp] theorem coe_txAmbEquiv (t : ↥(d.torusOf x)) :
    ((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) =
      ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) := rfl

/-- The scalars `F^× ⊆ txAmb`. -/
def txAmbScalars : Subgroup ↥(d.txAmb x) := (d.scalarsIn (d.torusOf x)).map (d.txAmbEquiv x)

/-- **The elliptic regular set of `T_x(F)`** relative to the scalars `F^×`: `t` regular semisimple
for `𝔱_x` whose centralizer in `T_x(F)` is compact modulo `F^×` (`ellipticRegularSet`, BP §1.1).
For semisimple `x` (`T_x` connected reductive), BP's elliptic regular set of `T_x` is defined
with `A_{T_x}`, the maximal split central torus of `T_x`; it contains `F^×` (the scalars, `G_m`).
At a point of this set,
`A_{T_x}(F)/F^× ⊆ (T_x)_t(F)/F^×` is compact, so the split torus `A_{T_x}/G_m` is trivial:
`A_{T_x}(F) = F^×`, and the set is BP's `T_x(F)_ell ∩ T_{x,reg}(F)`.  If `A_{T_x} ≠ G_m` (then
`diag x` is not elliptic in `G`), the set is empty. -/
def txEllRegSet : Set ↥(d.torusOf x) :=
  d.txAmbEquiv x ⁻¹' ellipticRegularSet (d.txAmb x) (d.lieTx x) (d.txAmbScalars x)

/-! ## `d_c a` on the scalars and the measure on `T_x(F)/F^×` -/

/-- The scalars `F^×` are closed in `T_x(F)`. -/
theorem isClosed_scalarsIn_torusOf :
    IsClosed (d.scalarsIn (d.torusOf x) : Set ↥(d.torusOf x)) :=
  (isClosed_range_scalarGSpin d.QW).preimage continuous_subtypeVal

instance locallyCompactSpace_scalarsIn_torusOf :
    LocallyCompactSpace ↥(d.scalarsIn (d.torusOf x)) :=
  (d.isClosed_scalarsIn_torusOf x).locallyCompactSpace

instance t2Space_torusQuot_torusOf : T2Space (d.TorusQuot (d.torusOf x)) :=
  d.t2Space_torusQuot (d.torusOf x)

/-- The Borel σ-algebra on `T_x(F)/F^×` (the same as the local instance of `torusIntegral`, and as
the `G(F)/A_G(F)` precedent `instMeasurableSpaceGmodAG`). -/
instance (priority := 1100) instMeasurableSpaceTorusQuotTorusOf :
    MeasurableSpace (d.TorusQuot (d.torusOf x)) :=
  borel _

instance instBorelSpaceTorusQuotTorusOf : BorelSpace (d.TorusQuot (d.torusOf x)) := ⟨rfl⟩

/-- The integrand `y ↦ f(y⁻¹ t y)` of the orbital integral of `f` at `t`, as a function on
`T_x(F)/F^×` (the scalars are central). -/
def txOrbitFn (f : ↥(d.torusOf x) → ℂ) (t : ↥(d.torusOf x)) :
    d.TorusQuot (d.torusOf x) → ℂ :=
  fun q => Quotient.liftOn' q (fun y => f (y⁻¹ * t * y)) fun y y' h => by
    rw [QuotientGroup.leftRel_apply] at h
    have hy' : y' = y * (y⁻¹ * y') := by rw [mul_inv_cancel_left]
    generalize y⁻¹ * y' = z at h hy'
    obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 h
    have hz : ∀ w : ↥(d.torusOf x), z * w = w * z := fun w => by
      refine Subtype.ext ?_
      rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hc]
      exact (scalarGSpin_commute d.QW c w).eq
    change f (y⁻¹ * t * y) = f (y'⁻¹ * t * y')
    rw [hy', show (y * z)⁻¹ * t * (y * z) = z⁻¹ * ((y⁻¹ * t * y) * z) by group, ← hz,
      inv_mul_cancel_left]

variable {d x} in
@[simp] theorem txOrbitFn_mk (f : ↥(d.torusOf x) → ℂ) (t y : ↥(d.torusOf x)) :
    d.txOrbitFn x f t (QuotientGroup.mk y) = f (y⁻¹ * t * y) := rfl

section Ultrametric

variable [IsUltrametricDist F]

/-- **`d_c a` on `F^× ⊆ T_x(F)`** (Beuzart-Plessis §1.6, p. 30, `p`-adic case: "the unique Haar
measure such that the maximal compact subgroup of `A_T(F)` is of measure 1"; the same rule as
`IsDcMeasureAG` for `A_G`): a Haar measure giving measure `1` to a compact subgroup containing every
compact subgroup. -/
def IsTxDcMeasure [IsUltrametricDist F] (μA : Measure ↥(d.scalarsIn (d.torusOf x))) : Prop :=
  μA.IsHaarMeasure ∧ ∃ K : Subgroup ↥(d.scalarsIn (d.torusOf x)),
    IsCompact (K : Set ↥(d.scalarsIn (d.torusOf x))) ∧
    (∀ K' : Subgroup ↥(d.scalarsIn (d.torusOf x)),
      IsCompact (K' : Set ↥(d.scalarsIn (d.torusOf x))) → K' ≤ K) ∧ μA K = 1

/-- **`m` is the quotient of `dt` by `d_c a`** on `T_x(F)/F^×`: for some `d_c a`
(`IsTxDcMeasure`) and every continuous compactly supported `φ` on `T_x(F)`,
`∫_{T_x} φ dt = ∫_{T_x/F^×} ∫_{F^×} φ(y a) d_c a dm(y)` (Weil's formula; as `IsDcQuotientAG`). -/
def IsTxDcQuotient (m : Measure (d.TorusQuot (d.torusOf x))) : Prop :=
  ∃ μA : Measure ↥(d.scalarsIn (d.torusOf x)), d.IsTxDcMeasure x μA ∧
    ∀ φ : ↥(d.torusOf x) → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ t, φ t ∂Measure.haar =
        ∫ q, ∫ a, φ (Quotient.out q * (a : ↥(d.torusOf x))) ∂μA ∂m

open scoped Classical in
/-- The constant `c ∈ (0, ∞)` with `c • Measure.haar` the quotient of `dt` by `d_c a`
(`IsTxDcQuotient`), chosen by the epsilon pattern (as `dcScaleAG`); fallback `1`.  Such a
constant exists (`exists_isTxDcQuotient`, `TraceFormula/TxMeasure.lean`), so the fallback is not
taken, and it is unique (`txDcScale_eq`). -/
def txDcScale : ENNReal :=
  if h : ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ d.IsTxDcQuotient x (c • Measure.haar) then h.choose
  else 1

/-- **The measure `dt / d_c a` on `T_x(F)/F^×`** (as `measGmodAG` on `G(F)/A_G(F)`), for
`dt = Measure.haar` on `T_x(F)`. -/
def txQuotMeasure : Measure (d.TorusQuot (d.torusOf x)) := d.txDcScale x • Measure.haar

theorem txDcScale_ne_zero : d.txDcScale x ≠ 0 := by
  classical
  unfold txDcScale
  split
  · rename_i h; exact h.choose_spec.1
  · exact one_ne_zero

theorem txDcScale_ne_top : d.txDcScale x ≠ ⊤ := by
  classical
  unfold txDcScale
  split
  · rename_i h; exact h.choose_spec.2.1
  · exact ENNReal.one_ne_top

instance isHaarMeasure_txQuotMeasure : (d.txQuotMeasure x).IsHaarMeasure :=
  Measure.IsHaarMeasure.smul _ (d.txDcScale_ne_zero x) (d.txDcScale_ne_top x)

theorem txQuotMeasure_spec_of_exists
    (h : ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ d.IsTxDcQuotient x (c • Measure.haar)) :
    d.IsTxDcQuotient x (d.txQuotMeasure x) := by
  classical
  unfold txQuotMeasure txDcScale
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.2.2

/-! ## `θ_f` on `T_x` at elliptic regular points -/

/-- **Beuzart-Plessis' `θ_f` on `T_x(F)` at elliptic regular points** (Astérisque 418, §5.2,
p. 109, for the connected reductive group `T_x`, `x` semisimple):
`θ_f(t) = ∫_{T_x(F)/F^×} f(y⁻¹ t y) dy / d_c a` (`txQuotMeasure`).

At `t ∈ txEllRegSet` the minimal Levi `M(t)` (the centralizer of `A_{(T_x)_t}`) is `T_x`, since
`A_{(T_x)_t} = A_{T_x}`; so `a_{T_x} − a_{M(t)} = 0` and the weight is `v_{T_x} = 1`, and BP's
`θ_f(t) = ν((T_x)_t)⁻¹ D(t)^{−1/2} J_{T_x}(t, f) = ∫_{(T_x)_t(F)\T_x(F)} f(y⁻¹ t y) dy/d_c t`
(BP §1.8, `J_G(x, f) = D(x)^{1/2} ∫ f(g⁻¹ x g) dg`; `d_c t = ν dt`, §1.6).  As `A_{T_x}(F) = F^×`
there (`txEllRegSet`) and `d_c t / d_c a` gives `(T_x)_t(F)/F^×` mass `1` (§1.6), the inner
integral over `(T_x)_t(F)/F^×` of the `(T_x)_t`-invariant integrand is the integrand itself, and
`θ_f(t)` is the integral above.  The Haar measure `dt` on `T_x(F)` is `Measure.haar`, which differs
from BP's (exponential of the self-dual measure) by a positive constant; `θ_f` is linear in `dt`.
Away from `txEllRegSet` the value is not BP's `θ_f` and is not used. -/
def txThetaEll (f : ↥(d.torusOf x) → ℂ) (t : ↥(d.torusOf x)) : ℂ :=
  ∫ q, d.txOrbitFn x f t q ∂d.txQuotMeasure x

variable {d x}

/-- `txThetaEll` is invariant under conjugation by `T_x(F)` (left invariance of the Haar
measure on `T_x(F)/F^×`). -/
theorem txThetaEll_conj (f : ↥(d.torusOf x) → ℂ) (s t : ↥(d.torusOf x)) :
    d.txThetaEll x f (s * t * s⁻¹) = d.txThetaEll x f t := by
  unfold txThetaEll
  have e : d.txOrbitFn x f (s * t * s⁻¹) =
      fun q => d.txOrbitFn x f t ((QuotientGroup.mk s⁻¹ : d.TorusQuot (d.torusOf x)) * q) := by
    funext q
    induction q using QuotientGroup.induction_on with | H y => ?_
    rw [← QuotientGroup.mk_mul, txOrbitFn_mk, txOrbitFn_mk]
    congr 1
    group
  rw [e, integral_mul_left_eq_self]

theorem txThetaEll_smul (c : ℂ) (f : ↥(d.torusOf x) → ℂ) (t : ↥(d.torusOf x)) :
    d.txThetaEll x (c • f) t = c * d.txThetaEll x f t := by
  unfold txThetaEll
  rw [← integral_const_mul]
  congr 1
  funext q
  induction q using QuotientGroup.induction_on with | H y => rfl

theorem txThetaEll_zero (t : ↥(d.torusOf x)) : d.txThetaEll x 0 t = 0 := by
  simpa using txThetaEll_smul (d := d) (x := x) 0 0 t

theorem txThetaEll_add {f g : ↥(d.torusOf x) → ℂ} {t : ↥(d.torusOf x)}
    (hf : Integrable (d.txOrbitFn x f t) (d.txQuotMeasure x))
    (hg : Integrable (d.txOrbitFn x g t) (d.txQuotMeasure x)) :
    d.txThetaEll x (f + g) t = d.txThetaEll x f t + d.txThetaEll x g t := by
  unfold txThetaEll
  rw [← integral_add hf hg]
  congr 1
  funext q
  induction q using QuotientGroup.induction_on with | H y => rfl

/-- `θ_f(c t) = χ_W(c)⁻¹ θ_f(t)` for `χ_W`-equivariant `f` (the scalars are central). -/
theorem txThetaEll_txScalar_mul {χW : Fˣ →* Circle} {f : ↥(d.torusOf x) → ℂ}
    (hf : d.IsTxChiEquivariant x χW f) (c : Fˣ) (t : ↥(d.torusOf x)) :
    d.txThetaEll x f (d.txScalar x c * t) = (((χW c)⁻¹ : Circle) : ℂ) * d.txThetaEll x f t := by
  unfold txThetaEll
  rw [← integral_const_mul]
  congr 1
  funext q
  induction q using QuotientGroup.induction_on with | H y => ?_
  rw [txOrbitFn_mk, txOrbitFn_mk, ← hf c]
  congr 1
  have hc : Commute (d.txScalar x c) y⁻¹ :=
    Subtype.ext (scalarGSpin_commute d.QW c _).eq
  rw [← mul_assoc, ← hc.eq, mul_assoc, mul_assoc, mul_assoc]

end Ultrametric

end GGPData

end GSpinGGP
