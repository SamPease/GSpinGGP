/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.Witnesses
import GSpinGGP.Foundations.SelfDualExists
import GSpinGGP.Foundations.FourierSelfDual
import GSpinGGP.Foundations.HaarLocal
import GSpinGGP.Foundations.OrbitChart
import GSpinGGP.Foundations.SquarePushforward
import GSpinGGP.Foundations.TorusIntegrability
import GSpinGGP.TraceFormula.JHatTransport
import TauCeti.MeasureTheory.Constructions.BorelSpace.Ultra
import TauCeti.MeasureTheory.Function.Jacobian.Ultrametric
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.MetricSpace.Ultra.Prod

/-!
# Sanity check: the normalization of `ĵ` on a *nonzero* regular nilpotent orbit

The normalization of `selfDualMeasure` / `orbitMeasure` / `jHat` must match Beuzart-Plessis
§1.6, §4.5, or `rodier_germ_one` would be false as stated. This file checks it on `𝔰𝔩₂` by
constructing the orbit measure explicitly and computing its Fourier transform directly (without
using `hc_exists_isOrbitMeasure_isJHat`).

Test case: `𝔤 = 𝔰𝔩₂(F) ⊆ M₂(F)`, `G = GL₂(F)` (all units of `M₂(F)`, acting by `Ad`; this is the
action of `GSpin(V) ≅ GL₂` for a split 3-dimensional `V`, modulo the centre), the trace form
`b(X,Y) = tr(XY)`, and the regular nilpotent orbit `O_reg = G · E`, `E = [[0,1],[0,0]]`.

## Proved here

* `E` is a regular nilpotent element of `𝔰𝔩₂` (`isRegularNil_E`), with centralizer `F·E`
  (`mem_lieCentralizer_E_iff`, `finrank_lieCentralizer_E`) and `lieRank 𝔰𝔩₂ = 1` (`lieRank_sl2`).
  So `O_reg ∈ Nil_reg(𝔰𝔩₂)` (`regOrbit_mem_nilReg`) and `O_reg ≠ 0` (`regOrbit_ne_zeroOrbit`).
* The Kirillov form at `E` in the basis `H, F` of `𝔤/𝔤_E`: `ω_E(H,F) = 2`, `ω_E(F,H) = -2`,
  `ω_E(H,H) = ω_E(F,F) = 0` (`kirillov_E_*`).
* **Generic non-vanishing** (`ne_zero_of_isOrbitMeasure`, `orbitMeasure_ne_zero`): for any
  `(G, 𝔤, b, ψ)` and any orbit `O`, an orbit measure is nonzero as soon as `O` is nonempty and the
  Kirillov form on one complement of `𝔤_X` has a self-dual measure. So the epsilon `orbitMeasure`
  is never the junk value `0` once `IsOrbitMeasure` is satisfiable.
* `exists_isSelfDual_kirillov_E`: a self-dual measure exists for `ψ ∘ ω_E` on any complement of
  `𝔤_E` (`ω_E` is nondegenerate there, `kirillov_E_compl_nondegenerate`; existence from
  `exists_isSelfDual`, `Foundations/SelfDualExists`).
* `exists_isOrbitMeasure_regOrbit`: `IsOrbitMeasure` is satisfiable for `O_reg` (BP §1.6,
  Thesis §2.4), proved explicitly by pushing forward `μ_F × μ_F` along
  `(t, b) ↦ [[bt, b], [-bt², -bt]]`, where `μ_F` is the self-dual additive Haar measure on `F`
  for `ψ(xy)`, and verifying the chart normalization directly against `selfDualMeasure` of the
  Kirillov form (including the factor `|2|_F` in every residue characteristic, `p = 2` included).
  Together with `orbitMeasure_regOrbit_ne_zero`, this shows `orbitMeasure O_reg ≠ 0`.
* `jHat_regOrbit_split`, `jHat_regOrbit_elliptic`: for `X = x·H` (`x ≠ 0`),
  `ĵ(O_reg, X) = 2 / |α(X)| = 2 / |2x|` (`|·| = absF`, the normalized absolute value), and
  `ĵ(O_reg, ·) = 0` on regular elliptic elements. Proved directly in every residue characteristic
  (`p = 2` included) by computing the Fourier transform of the explicit orbit measure.
* `jHat_regOrbit_not_eventually_zero`: `ĵ(O_reg, ·)` is not identically zero on any neighbourhood
  of `0`, derived from the value of `ĵ` on the split torus.

Combined with the classical character formula for a principal series `π = Ind χ` of `GL₂`
(`θ_π(e^X) = 2/|α(X)|` near `0` on the split torus, `0` on elliptic elements), these values give
`c_{θ_π, O_reg}(1) = 1` and `c_{θ_π, 0}(1) = 0`, which is exactly what Rodier's theorem
(`rodier_germ_one`) predicts for a generic representation. So **no constant is missing** in the
normalization of `IsOrbitMeasure` / `selfDualHaar` / `jHat`.
-/

noncomputable section

open MeasureTheory Filter Topology Module
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace GSpinGGP

namespace Sanity

namespace NilpotentOrbit

/-! ## 1. A generic non-vanishing lemma for orbit measures -/

section Generic

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]
variable {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A]
  [IsModuleTopology F A]

/-- An orbit measure of a nonempty orbit is nonzero, provided the Kirillov form on some complement
of `𝔤_X` (`X ∈ O`) admits a self-dual measure (true whenever that form is nondegenerate, which it
is when `b|_𝔤` is nondegenerate). The chart condition of `IsOrbitMeasure` then gives a set of
positive self-dual measure in the chart. -/
theorem ne_zero_of_isOrbitMeasure {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {O : NilOrbit G 𝔤} {μ : Measure ↥𝔤}
    (hμ : IsOrbitMeasure G 𝔤 b ψ O μ) {X : ↥𝔤} (hX : X ∈ nilOrbitSet O)
    {C : Submodule F ↥𝔤} (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔤 X)))
    (hsd : ∃ ν, IsSelfDual ν ((kirillovForm 𝔤 b X).compl₁₂ C.subtype C.subtype) ψ) :
    μ ≠ 0 := by
  obtain ⟨U, hU, hS⟩ := hμ.2.2 X hX C hC
  set S : Set ↥C := (fun Y : ↥C ↦ ((Y : ↥𝔤) : A)) ⁻¹' interior U with hSdef
  have hcont : Continuous (fun Y : ↥C ↦ ((Y : ↥𝔤) : A)) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have hSopen : IsOpen S := isOpen_interior.preimage hcont
  have hS0 : (0 : ↥C) ∈ S := by
    show ((0 : ↥𝔤) : A) ∈ interior U
    simpa using mem_interior_iff_mem_nhds.mpr hU
  have hSsub : ∀ Y ∈ S, ((Y : ↥𝔤) : A) ∈ U := fun Y hY => interior_subset hY
  have heq := hS S hSopen.measurableSet hSsub
  haveI := selfDualMeasure_isAddHaar hsd
  have hpos : selfDualMeasure ((kirillovForm 𝔤 b X).compl₁₂ C.subtype C.subtype) ψ S ≠ 0 :=
    hSopen.measure_ne_zero _ ⟨0, hS0⟩
  intro h0
  rw [h0, FunLike.coe_zero, Pi.zero_apply] at heq
  exact hpos heq.symm

/-- `orbitMeasure` is not the junk value `0` as soon as an orbit measure exists (under the
hypotheses of `ne_zero_of_isOrbitMeasure`). -/
theorem orbitMeasure_ne_zero {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {O : NilOrbit G 𝔤}
    (h : ∃ μ, IsOrbitMeasure G 𝔤 b ψ O μ) {X : ↥𝔤} (hX : X ∈ nilOrbitSet O)
    {C : Submodule F ↥𝔤} (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔤 X)))
    (hsd : ∃ ν, IsSelfDual ν ((kirillovForm 𝔤 b X).compl₁₂ C.subtype C.subtype) ψ) :
    orbitMeasure G 𝔤 b ψ O ≠ 0 := by
  unfold orbitMeasure
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact ne_zero_of_isOrbitMeasure h.choose_spec hX hC hsd

end Generic

/-! ## 2. The test case `𝔰𝔩₂` -/

section SL2

variable {F : Type*} [NontriviallyNormedField F] [CharZero F]

/-- The ambient algebra `M₂(F)`. -/
abbrev M2 (F : Type*) [Field F] := Matrix (Fin 2) (Fin 2) F

/-- `𝔰𝔩₂(F)`: trace-zero matrices, as a Lie subalgebra of `M₂(F)` with the commutator bracket. -/
def sl2 : LieSubalgebra F (M2 F) where
  carrier := {X | X.trace = 0}
  add_mem' := fun {X Y} (hX : X.trace = 0) (hY : Y.trace = 0) => by
    show (X + Y).trace = 0
    rw [Matrix.trace_add, hX, hY, add_zero]
  zero_mem' := Matrix.trace_zero _ _
  smul_mem' := fun c X (hX : X.trace = 0) => by
    show (c • X).trace = 0
    rw [Matrix.trace_smul, hX, smul_zero]
  lie_mem' := fun {X Y} _ _ => by
    show (⁅X, Y⁆ : M2 F).trace = 0
    rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

lemma mem_sl2 {X : M2 F} : X ∈ (sl2 : LieSubalgebra F (M2 F)) ↔ X.trace = 0 := Iff.rfl

/-- The trace form `b(X,Y) = tr(XY)` on `M₂(F)`. -/
def trForm : LinearMap.BilinForm F (M2 F) :=
  (LinearMap.mul F (M2 F)).compr₂ (Matrix.traceLinearMap (Fin 2) F F)

@[simp] lemma trForm_apply (X Y : M2 F) : trForm X Y = (X * Y).trace := rfl

/-- `E = [[0,1],[0,0]]`. -/
def E : M2 F := !![0, 1; 0, 0]
/-- `H = [[1,0],[0,-1]]`. -/
def H : M2 F := !![1, 0; 0, -1]
/-- `F = [[0,0],[1,0]]` (called `Fm` to avoid a clash with the field). -/
def Fm : M2 F := !![0, 0; 1, 0]

lemma E_mem : (E : M2 F) ∈ (sl2 : LieSubalgebra F (M2 F)) := by
  simp [mem_sl2, E, Matrix.trace_fin_two]
lemma H_mem : (H : M2 F) ∈ (sl2 : LieSubalgebra F (M2 F)) := by
  simp [mem_sl2, H, Matrix.trace_fin_two]
lemma Fm_mem : (Fm : M2 F) ∈ (sl2 : LieSubalgebra F (M2 F)) := by
  simp [mem_sl2, Fm, Matrix.trace_fin_two]

lemma E_mul_E : (E : M2 F) * E = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two]

lemma E_ne_zero : (E : M2 F) ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [E] at this

lemma isNilpotent_E : IsNilpotent (E : M2 F) := ⟨2, by rw [pow_two, E_mul_E]⟩

/-- The centralizer of `E` in `𝔰𝔩₂` is `F·E`. -/
lemma mem_lieCentralizer_E_iff {X : M2 F} :
    X ∈ lieCentralizer (sl2 : LieSubalgebra F (M2 F)) E ↔ ∃ c : F, X = c • E := by
  rw [mem_lieCentralizer, mem_sl2]
  constructor
  · rintro ⟨htr, hc⟩
    refine ⟨X 0 1, ?_⟩
    have h00 := congrFun (congrFun hc 0) 0
    have h01 := congrFun (congrFun hc 0) 1
    simp [E, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    rw [Matrix.trace_fin_two] at htr
    have ha : X 0 0 = 0 := by
      have : (2 : F) * X 0 0 = 0 := by linear_combination htr - h01
      simpa using this
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, ha, h00]
    linear_combination h01 + ha
  · rintro ⟨c, rfl⟩
    refine ⟨(sl2 : LieSubalgebra F (M2 F)).smul_mem c E_mem, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, E_mul_E]

/-- A Lie subalgebra of `M₂(F)` containing a nonzero element has `finrank ≥ 1`. -/
lemma one_le_finrank_of_mem (L : LieSubalgebra F (M2 F)) {Y : M2 F} (hY : Y ∈ L) (hne : Y ≠ 0) :
    1 ≤ Module.finrank F ↥L := by
  haveI : Module.Finite F ↥L.toSubmodule := inferInstance
  haveI : Module.Finite F ↥L := this
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨Y, hY⟩, fun h => hne (congrArg Subtype.val h)⟩

/-- The centralizer in `𝔰𝔩₂` of a conjugate `N = g E g⁻¹` of `E` is the line `F·N`. -/
lemma lieCentralizer_conj_E (g : (M2 F)ˣ) :
    (lieCentralizer (sl2 : LieSubalgebra F (M2 F)) ((g : M2 F) * E * (↑g⁻¹ : M2 F))).toSubmodule =
      Submodule.span F {(g : M2 F) * E * (↑g⁻¹ : M2 F)} := by
  ext Y
  rw [LieSubalgebra.mem_toSubmodule, Submodule.mem_span_singleton]
  constructor
  · intro hY
    rw [mem_lieCentralizer, mem_sl2] at hY
    obtain ⟨htr, hc⟩ := hY
    have hmem : (↑g⁻¹ : M2 F) * Y * (g : M2 F) ∈
        lieCentralizer (sl2 : LieSubalgebra F (M2 F)) E := by
      rw [mem_lieCentralizer, mem_sl2, Matrix.trace_units_conj']
      refine ⟨htr, ?_⟩
      have h1 : (↑g⁻¹ : M2 F) * ((g : M2 F) * E * (↑g⁻¹ : M2 F) * Y) * (g : M2 F) =
          (↑g⁻¹ : M2 F) * (Y * ((g : M2 F) * E * (↑g⁻¹ : M2 F))) * (g : M2 F) := by rw [hc]
      simpa [mul_assoc] using h1
    obtain ⟨c, hc'⟩ := (mem_lieCentralizer_E_iff).mp hmem
    refine ⟨c, ?_⟩
    have : Y = (g : M2 F) * ((↑g⁻¹ : M2 F) * Y * (g : M2 F)) * (↑g⁻¹ : M2 F) := by
      simp [mul_assoc]
    rw [this, hc']
    simp
  · rintro ⟨c, rfl⟩
    rw [mem_lieCentralizer, mem_sl2, Matrix.trace_smul, Matrix.trace_units_conj]
    refine ⟨by simp [E, Matrix.trace_fin_two], ?_⟩
    simp only [Matrix.mul_smul, Matrix.smul_mul]

lemma conj_E_ne_zero (g : (M2 F)ˣ) : (g : M2 F) * E * (↑g⁻¹ : M2 F) ≠ 0 := by
  intro h
  apply E_ne_zero (F := F)
  have : (E : M2 F) = (↑g⁻¹ : M2 F) * ((g : M2 F) * E * (↑g⁻¹ : M2 F)) * (g : M2 F) := by
    simp [mul_assoc]
  rw [this, h]; simp

/-- `dim 𝔤_N = 1` for every conjugate `N` of `E`. -/
lemma finrank_lieCentralizer_conj_E (g : (M2 F)ˣ) :
    Module.finrank F ↥(lieCentralizer (sl2 : LieSubalgebra F (M2 F))
      ((g : M2 F) * E * (↑g⁻¹ : M2 F))) = 1 := by
  show Module.finrank F ↥(lieCentralizer (sl2 : LieSubalgebra F (M2 F))
      ((g : M2 F) * E * (↑g⁻¹ : M2 F))).toSubmodule = 1
  rw [lieCentralizer_conj_E]
  exact finrank_span_singleton (conj_E_ne_zero g)

/-- `dim 𝔤_E = 1`. -/
lemma finrank_lieCentralizer_E :
    Module.finrank F ↥(lieCentralizer (sl2 : LieSubalgebra F (M2 F)) E) = 1 := by
  have h := finrank_lieCentralizer_conj_E (F := F) 1
  rwa [inv_one, Units.val_one, one_mul, mul_one] at h

/-- `rank 𝔰𝔩₂ = 1`. -/
lemma lieRank_sl2 : lieRank (sl2 : LieSubalgebra F (M2 F)) = 1 := by
  unfold lieRank
  apply le_antisymm
  · have h : (⨅ X : ↥(sl2 : LieSubalgebra F (M2 F)),
        Module.finrank F ↥(lieCentralizer (sl2 : LieSubalgebra F (M2 F)) (X : M2 F))) ≤
        Module.finrank F ↥(lieCentralizer (sl2 : LieSubalgebra F (M2 F)) E) :=
      ciInf_le (OrderBot.bddBelow _) (⟨E, E_mem⟩ : ↥(sl2 : LieSubalgebra F (M2 F)))
    rw [finrank_lieCentralizer_E] at h
    exact h
  · haveI : Nonempty ↥(sl2 : LieSubalgebra F (M2 F)) := ⟨0⟩
    refine le_ciInf fun X => ?_
    by_cases hX : (X : M2 F) = 0
    · refine one_le_finrank_of_mem _ (Y := E) ?_ E_ne_zero
      rw [mem_lieCentralizer, hX]
      exact ⟨E_mem, by simp⟩
    · exact one_le_finrank_of_mem _ (Y := X) (mem_lieCentralizer.mpr ⟨X.2, rfl⟩) hX

/-- `E` is a regular nilpotent element of `𝔰𝔩₂` (Thesis §4.2, BP §1.6). -/
theorem isRegularNil_E : IsRegularNil (sl2 : LieSubalgebra F (M2 F)) E :=
  ⟨E_mem, isNilpotent_E, by rw [finrank_lieCentralizer_E, lieRank_sl2]⟩

instance : IsModuleTopology F (M2 F) := inferInstanceAs (IsModuleTopology F (Fin 2 → Fin 2 → F))

/-- The group: all of `GL₂(F)`, acting on `𝔰𝔩₂` by conjugation. -/
abbrev GL2 (F : Type*) [Field F] : Subgroup (M2 F)ˣ := ⊤

/-- The regular nilpotent orbit `O_reg = GL₂(F) · E` (all nonzero nilpotents of `𝔰𝔩₂`). -/
def regOrbit : NilOrbit (GL2 F) (sl2 : LieSubalgebra F (M2 F)) :=
  Quotient.mk (nilSetoid _ _) ⟨E, E_mem, isNilpotent_E⟩

lemma E_mem_regOrbit :
    (⟨E, E_mem⟩ : ↥(sl2 : LieSubalgebra F (M2 F))) ∈ nilOrbitSet (regOrbit (F := F)) :=
  ⟨isNilpotent_E, rfl⟩

/-- `O_reg ∈ Nil_reg(𝔰𝔩₂)`. -/
theorem regOrbit_mem_nilReg :
    regOrbit (F := F) ∈ NilReg (GL2 F) (sl2 : LieSubalgebra F (M2 F)) := by
  show IsRegularNil _ (Quotient.out (regOrbit (F := F))).1
  obtain ⟨g, -, hg⟩ := Quotient.exact (Quotient.out_eq (regOrbit (F := F))).symm
  obtain ⟨hmem, hnil⟩ := (Quotient.out (regOrbit (F := F))).2
  refine ⟨hmem, hnil, ?_⟩
  rw [← hg, finrank_lieCentralizer_conj_E, lieRank_sl2]

/-! ### The Kirillov form at `E` (Thesis §2.4, BP §1.6): `ω_E(Y,Z) = tr(Y [E,Z])` -/

/-- `E`, `H`, `F` as elements of `𝔰𝔩₂`. -/
def sE : ↥(sl2 : LieSubalgebra F (M2 F)) := ⟨E, E_mem⟩
/-- `H` as an element of `𝔰𝔩₂`. -/
def sH : ↥(sl2 : LieSubalgebra F (M2 F)) := ⟨H, H_mem⟩
/-- `F` as an element of `𝔰𝔩₂`. -/
def sF : ↥(sl2 : LieSubalgebra F (M2 F)) := ⟨Fm, Fm_mem⟩

lemma kirillov_apply (Y Z : ↥(sl2 : LieSubalgebra F (M2 F))) :
    kirillovForm sl2 trForm sE Y Z = ((Y : M2 F) * (E * (Z : M2 F) - (Z : M2 F) * E)).trace := rfl

theorem kirillov_E_HF : kirillovForm sl2 trForm (sE (F := F)) sH sF = 2 := by
  rw [kirillov_apply]
  simp [sH, sF, E, H, Fm, Matrix.trace_fin_two]; norm_num

theorem kirillov_E_FH : kirillovForm sl2 trForm (sE (F := F)) sF sH = -2 := by
  rw [kirillov_apply]
  simp [sH, sF, E, H, Fm, Matrix.trace_fin_two]; norm_num

theorem kirillov_E_HH : kirillovForm sl2 trForm (sE (F := F)) sH sH = 0 := by
  rw [kirillov_apply]
  simp [sH, E, H, Matrix.trace_fin_two]

theorem kirillov_E_FF : kirillovForm sl2 trForm (sE (F := F)) sF sF = 0 := by
  rw [kirillov_apply]
  simp [sF, E, Fm, Matrix.trace_fin_two]

/-! ### The analytic statements -/

end SL2

section SL2Analytic

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]

/-- `O_reg` is not the zero orbit. -/
theorem regOrbit_ne_zeroOrbit :
    regOrbit (F := F) ≠ zeroOrbit (GL2 F) (sl2 : LieSubalgebra F (M2 F)) := by
  intro h
  have := E_mem_regOrbit (F := F)
  rw [h, mem_nilOrbitSet_zeroOrbit] at this
  exact E_ne_zero (congrArg Subtype.val this)


/-- `ω_E(Y,Z) = (y₀₀ - y₁₁) z₁₀ - y₁₀ (z₀₀ - z₁₁)`. -/
lemma kirillov_E_formula (Y Z : ↥(sl2 : LieSubalgebra F (M2 F))) :
    kirillovForm sl2 trForm sE Y Z = ((Y : M2 F) 0 0 - (Y : M2 F) 1 1) * (Z : M2 F) 1 0 -
      (Y : M2 F) 1 0 * ((Z : M2 F) 0 0 - (Z : M2 F) 1 1) := by
  rw [kirillov_apply]
  simp [E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.vecMul,
    dotProduct]
  ring

/-- `ω_E` is alternating. -/
lemma kirillov_E_antisymm (Y Z : ↥(sl2 : LieSubalgebra F (M2 F))) :
    kirillovForm sl2 trForm sE Y Z = -kirillovForm sl2 trForm sE Z Y := by
  rw [kirillov_E_formula, kirillov_E_formula]; ring

/-- `ker ad E`: `Y ∈ 𝔤_E` iff `y₁₀ = 0` and `y₀₀ = y₁₁`. -/
lemma mem_ker_ad_E_iff (Y : ↥(sl2 : LieSubalgebra F (M2 F))) :
    Y ∈ LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE) ↔
      (Y : M2 F) 1 0 = 0 ∧ (Y : M2 F) 0 0 = (Y : M2 F) 1 1 := by
  have hc : ((⁅sE (F := F), Y⁆ : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) =
      E * (Y : M2 F) - (Y : M2 F) * E := by
    rw [LieSubalgebra.coe_bracket, Ring.lie_def]; rfl
  rw [LinearMap.mem_ker, LieAlgebra.ad_apply]
  constructor
  · intro h
    have h' : E * (Y : M2 F) - (Y : M2 F) * E = 0 := by rw [← hc, h]; rfl
    have a := congrFun (congrFun h' 0) 0
    have b := congrFun (congrFun h' 0) 1
    simp [E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at a b
    exact ⟨a, by linear_combination -b⟩
  · rintro ⟨h1, h2⟩
    apply Subtype.ext
    rw [hc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, h1, h2]

/-- `ω_E` restricted to a complement `C` of `𝔤_E` is nondegenerate. -/
lemma kirillov_E_compl_nondegenerate (C : Submodule F ↥(sl2 : LieSubalgebra F (M2 F)))
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE))) :
    ((kirillovForm sl2 trForm sE).compl₁₂ C.subtype C.subtype).Nondegenerate := by
  set K := LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE)
  -- `ω_E(Y, k) = 0` for `k ∈ 𝔤_E`
  have hrad : ∀ Y k, k ∈ K → kirillovForm sl2 trForm sE Y k = 0 := fun Y k hk => by
    obtain ⟨h1, h2⟩ := (mem_ker_ad_E_iff k).mp hk
    rw [kirillov_E_formula, h1, h2]; ring
  have hL : ∀ Y : ↥C,
      (∀ Z : ↥C,
        kirillovForm sl2 trForm sE (Y : ↥(sl2 : LieSubalgebra F (M2 F)))
          (Z : ↥(sl2 : LieSubalgebra F (M2 F))) = 0) →
      Y = 0 := by
    intro Y hY
    have hall : ∀ Z,
        kirillovForm sl2 trForm sE (Y : ↥(sl2 : LieSubalgebra F (M2 F))) Z = 0 := fun Z => by
      have hZ : Z ∈ C ⊔ K := by rw [hC.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨c, hc, k, hk, rfl⟩ := Submodule.mem_sup.mp hZ
      rw [map_add, hY ⟨c, hc⟩, hrad _ k hk, add_zero]
    have hH := hall sH
    have hF := hall sF
    rw [kirillov_E_formula] at hH hF
    simp [sH, sF, H, Fm] at hH hF
    have hK : (Y : ↥(sl2 : LieSubalgebra F (M2 F))) ∈ K :=
      (mem_ker_ad_E_iff _).mpr ⟨hH, by linear_combination hF⟩
    have : (Y : ↥(sl2 : LieSubalgebra F (M2 F))) ∈ C ⊓ K := ⟨Y.2, hK⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at this
    exact Subtype.ext this
  refine ⟨fun Y hY => hL Y hY, fun Z hZ => hL Z fun Y => ?_⟩
  have := hZ Y
  simp only [LinearMap.compl₁₂_apply, Submodule.coe_subtype] at this
  rw [kirillov_E_antisymm, this, neg_zero]

/-- Self-dual measures exist for `ψ ∘ ω_E` on any complement `C` of `𝔤_E = F·E` (on which `ω_E`
is nondegenerate, `kirillov_E_compl_nondegenerate`: in the basis `H, F` of `𝔤/𝔤_E` its Gram matrix
is `[[0,2],[-2,0]]`). From `exists_isSelfDual` (`Foundations/SelfDualExists`), with the subspace
topology on `C ⊆ 𝔰𝔩₂ ⊆ M₂(F)`. -/
theorem exists_isSelfDual_kirillov_E (ψ : NontrivialAddChar F)
    (C : Submodule F ↥(sl2 : LieSubalgebra F (M2 F)))
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE))) :
    ∃ ν, IsSelfDual ν ((kirillovForm sl2 trForm sE).compl₁₂ C.subtype C.subtype) ψ :=
  exists_isSelfDual_of_isInducing
    ((sl2 : LieSubalgebra F (M2 F)).incl.toLinearMap ∘ₗ C.subtype)
    (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
    (Subtype.val_injective.comp Subtype.val_injective) _
    (kirillov_E_compl_nondegenerate C hC) ψ

/-! ### Self-dual measures for `𝔰𝔩₂` and its Kirillov form -/

section Helpers

open scoped ENNReal NNReal Pointwise

/-- The alternating form `2 (h f' - f h')` on `F × F` (the Kirillov form `ω_E` in `(h, f)`
coordinates). -/
private def symp2Form : LinearMap.BilinForm F (F × F) :=
  (2 : F) • ((LinearMap.mul F F).compl₁₂ (LinearMap.fst F F F) (LinearMap.snd F F F) -
    (LinearMap.mul F F).compl₁₂ (LinearMap.snd F F F) (LinearMap.fst F F F))

private lemma symp2Form_apply (p q : F × F) :
    symp2Form p q = (2 : F) * (p.1 * q.2 - p.2 * q.1) := by
  simp [symp2Form]

/-- If `μF` is self-dual for `ψ(x y)` on `F`, then `|2|_F • (μF × μF)` is self-dual for
`symp2Form` on `F × F`. -/
private theorem isSelfDual_symp2 [MeasurableSpace F] [BorelSpace F]
    {ψ : NontrivialAddChar F} {μF : Measure F} (hμF : IsSelfDual μF (LinearMap.mul F F) ψ) :
    IsSelfDual (Real.toNNReal (absF (2 : F)) • (μF.prod μF)) symp2Form ψ := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI := hμF.1
  set Bstd := LinearMap.BilinForm.prod (LinearMap.mul F F) (LinearMap.mul F F)
  have hsd_std : IsSelfDual (μF.prod μF) Bstd ψ :=
    isSelfDual_prod mul_nondegenerate mul_nondegenerate hμF hμF
  set c : NNReal := Real.toNNReal (absF (2 : F))
  have hc_val : (c : ℝ) = absF (2 : F) := Real.coe_toNNReal _ (absF_nonneg _)
  have hc0 : c ≠ 0 := by
    intro h
    have : absF (2 : F) = 0 := by rw [← hc_val, h]; rfl
    exact (absF_pos (two_ne_zero : (2 : F) ≠ 0)).ne' this
  let e : (F × F) ≃ₜ (F × F) :=
    { toFun := fun p => ((2 : F) * p.2, -(2 : F) * p.1)
      invFun := fun q => (-(2 : F)⁻¹ * q.2, (2 : F)⁻¹ * q.1)
      left_inv := fun p => Prod.ext (by field_simp) (by field_simp)
      right_inv := fun q => Prod.ext (by field_simp) (by field_simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hBe : ∀ p q : F × F, symp2Form p q = Bstd p (e q) := fun p q => by
    change (2 : F) * (p.1 * q.2 - p.2 * q.1) = p.1 * ((2 : F) * q.2) + p.2 * (-(2 : F) * q.1)
    ring
  have hmap_e : (μF.prod μF).map e = (c ^ 2)⁻¹ • (μF.prod μF) := by
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    have hn2 : (-(2 : F)) ≠ 0 := neg_ne_zero.mpr h2
    have habs_n2 : absF (-(2 : F)) = absF (2 : F) := by
      have : -(2 : F) = (-1 : F) * 2 := by ring
      rw [this, absF_mul, absF_eq_one_of_norm_eq_one (by simp), one_mul]
    have hcomp : (e : F × F → F × F) =
        Prod.map (fun x : F => (2 : F) • x) (fun x : F => (-(2 : F)) • x) ∘ Prod.swap := by
      funext p; simp [e, smul_eq_mul, Prod.map, Prod.swap]
    rw [hcomp, ← Measure.map_map (by fun_prop) measurable_swap, Measure.prod_swap,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      map_addHaar_smul_absF μF h2, map_addHaar_smul_absF μF hn2]
    simp only [Module.finrank_self, pow_one, habs_n2]
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_inv, hc_val,
      Real.coe_toNNReal _ (inv_nonneg.mpr (absF_nonneg _)), sq, mul_inv]
  exact hsd_std.smul_of_bilin_comp_right e hBe hc0 hmap_e

/-- The bilinear form `2 x x' + y z' + z y'` on `F × (F × F)` (the trace form on `𝔰𝔩₂`). -/
private def sl2ProdForm : LinearMap.BilinForm F (F × (F × F)) :=
  (2 : F) • (LinearMap.mul F F).compl₁₂ (LinearMap.fst F F (F × F)) (LinearMap.fst F F (F × F)) +
    ((LinearMap.mul F F).compl₁₂ (LinearMap.fst F F F) (LinearMap.snd F F F) +
      (LinearMap.mul F F).compl₁₂ (LinearMap.snd F F F) (LinearMap.fst F F F)).compl₁₂
      (LinearMap.snd F F (F × F)) (LinearMap.snd F F (F × F))

private lemma sl2ProdForm_apply (p q : F × (F × F)) :
    sl2ProdForm p q = (2 : F) * (p.1 * q.1) + (p.2.1 * q.2.2 + p.2.2 * q.2.1) := by
  simp [sl2ProdForm]

/-- If `μF` is self-dual for `ψ(x y)` on `F`, then `|2|_F^{1/2} • (μF × (μF × μF))` is self-dual
for `sl2ProdForm` on `F × (F × F)`. -/
private theorem isSelfDual_sl2ProdForm [MeasurableSpace F] [BorelSpace F]
    {ψ : NontrivialAddChar F} {μF : Measure F} (hμF : IsSelfDual μF (LinearMap.mul F F) ψ) :
    IsSelfDual (Real.toNNReal (Real.sqrt (absF (2 : F))) • (μF.prod (μF.prod μF)))
      sl2ProdForm ψ := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI := hμF.1
  set B₂ := LinearMap.BilinForm.prod (LinearMap.mul F F) (LinearMap.mul F F)
  set Bstd := LinearMap.BilinForm.prod (LinearMap.mul F F) B₂
  have hsd₂ : IsSelfDual (μF.prod μF) B₂ ψ :=
    isSelfDual_prod mul_nondegenerate mul_nondegenerate hμF hμF
  have hsd_std : IsSelfDual (μF.prod (μF.prod μF)) Bstd ψ :=
    isSelfDual_prod mul_nondegenerate
      (LinearMap.BilinForm.nondegenerate_prod_iff.mpr ⟨mul_nondegenerate, mul_nondegenerate⟩)
      hμF hsd₂
  set c : NNReal := Real.toNNReal (Real.sqrt (absF (2 : F)))
  have hc_val : (c : ℝ) = Real.sqrt (absF (2 : F)) := Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  have hc_sq : (c : ℝ) ^ 2 = absF (2 : F) := by rw [hc_val, Real.sq_sqrt (absF_nonneg _)]
  have hc0 : c ≠ 0 := by
    intro h
    have h0 : (c : ℝ) = 0 := congrArg NNReal.toReal h
    have : absF (2 : F) = 0 := by rw [← hc_sq, h0]; norm_num
    exact (absF_pos (two_ne_zero : (2 : F) ≠ 0)).ne' this
  let e : (F × (F × F)) ≃ₜ (F × (F × F)) :=
    { toFun := fun p => ((2 : F) * p.1, (p.2.2, p.2.1))
      invFun := fun q => ((2 : F)⁻¹ * q.1, (q.2.2, q.2.1))
      left_inv := fun p => Prod.ext (by field_simp) (Prod.ext rfl rfl)
      right_inv := fun q => Prod.ext (by field_simp) (Prod.ext rfl rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hBe : ∀ p q : F × (F × F), sl2ProdForm p q = Bstd p (e q) := fun p q => by
    change (2 : F) * (p.1 * q.1) + (p.2.1 * q.2.2 + p.2.2 * q.2.1) =
      p.1 * ((2 : F) * q.1) + (p.2.1 * q.2.2 + p.2.2 * q.2.1)
    ring
  have hmap_e : (μF.prod (μF.prod μF)).map e = (c ^ 2)⁻¹ • (μF.prod (μF.prod μF)) := by
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    have hcomp : (e : F × (F × F) → F × (F × F)) =
        Prod.map (fun x : F => (2 : F) • x) Prod.swap := by
      funext p; simp [e, smul_eq_mul, Prod.map, Prod.swap]
    rw [hcomp, ← Measure.map_prod_map _ _ (by fun_prop) measurable_swap,
      map_addHaar_smul_absF μF h2]
    simp only [Module.finrank_self, pow_one]
    rw [Measure.prod_swap, Measure.prod_smul_left]
    congr 1
    ext
    simp only [NNReal.coe_inv, NNReal.coe_pow, hc_sq,
      Real.coe_toNNReal _ (inv_nonneg.mpr (absF_nonneg _))]
  exact hsd_std.smul_of_bilin_comp_right e hBe hc0 hmap_e

end Helpers

/-! ### Explicit construction of the orbit measure on `O_reg` -/

section OrbitMeasureConstruction

open scoped ENNReal NNReal Pointwise

/-- Explicit parametrization `(t, b) ↦ [[bt, b], [-bt², -bt]]` of the open dense chart `{b ≠ 0}`
of the regular nilpotent orbit `O_reg ⊆ 𝔰𝔩₂(F)`. -/
private def regOrbitParam (p : F × F) : ↥(sl2 : LieSubalgebra F (M2 F)) :=
  ⟨!![p.2 * p.1, p.2; -(p.2 * p.1 ^ 2), -(p.2 * p.1)], by
    simp [mem_sl2, Matrix.trace_fin_two]⟩

private theorem continuous_regOrbitParam : Continuous (regOrbitParam (F := F)) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [regOrbitParam, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> fun_prop

private theorem regOrbitParam_apply_00 (p : F × F) :
    ((regOrbitParam p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 0 0 = p.2 * p.1 := rfl

private theorem regOrbitParam_apply_01 (p : F × F) :
    ((regOrbitParam p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 0 1 = p.2 := rfl

private theorem regOrbitParam_apply_10 (p : F × F) :
    ((regOrbitParam p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 1 0 = -(p.2 * p.1 ^ 2) := rfl

private theorem regOrbitParam_apply_11 (p : F × F) :
    ((regOrbitParam p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 1 1 = -(p.2 * p.1) := rfl

private theorem regOrbitParam_injOn {p q : F × F} (hp : p.2 ≠ 0)
    (heq : regOrbitParam p = regOrbitParam q) : p = q := by
  have h01 : p.2 = q.2 := by
    have := congrArg (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => (X : M2 F) 0 1) heq
    exact this
  have h00 : p.2 * p.1 = q.2 * q.1 := by
    have := congrArg (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => (X : M2 F) 0 0) heq
    exact this
  rw [← h01] at h00
  exact Prod.ext (mul_left_cancel₀ hp h00) h01

/-- Every nonzero matrix in `𝔰𝔩₂(F)` with determinant `0` lies in `O_reg = GL₂(F) · E`. -/
private theorem mem_nilOrbitSet_regOrbit_iff (X : ↥(sl2 : LieSubalgebra F (M2 F))) :
    X ∈ nilOrbitSet (regOrbit (F := F)) ↔ X ≠ 0 ∧ (X : M2 F).det = 0 := by
  constructor
  · rintro ⟨hXn, hq⟩
    obtain ⟨g, -, hg⟩ := Quotient.exact hq
    have hXeq : (X : M2 F) = (↑g⁻¹ : M2 F) * E * (g : M2 F) := by
      have hg' : (g : M2 F) * (X : M2 F) * (↑g⁻¹ : M2 F) = E := hg
      calc (X : M2 F) = (↑g⁻¹ : M2 F) * ((g : M2 F) * (X : M2 F) * (↑g⁻¹ : M2 F)) * (g : M2 F) := by
            simp [mul_assoc]
        _ = (↑g⁻¹ : M2 F) * E * (g : M2 F) := by rw [hg']
    refine ⟨fun h0 => conj_E_ne_zero g⁻¹ (by simpa [h0] using hXeq.symm), ?_⟩
    rw [hXeq, Matrix.det_mul, Matrix.det_mul]
    have hdetE : (E : M2 F).det = 0 := by simp [E, Matrix.det_fin_two]
    rw [hdetE, mul_zero, zero_mul]
  · rintro ⟨hne, hdet⟩
    have htr : (X : M2 F) 0 0 + (X : M2 F) 1 1 = 0 := by
      have := X.property
      rwa [mem_sl2, Matrix.trace_fin_two] at this
    have h11 : (X : M2 F) 1 1 = -(X : M2 F) 0 0 := eq_neg_of_add_eq_zero_right htr
    have hdet' : -(X : M2 F) 0 0 ^ 2 - (X : M2 F) 0 1 * (X : M2 F) 1 0 = 0 := by
      rw [Matrix.det_fin_two, h11] at hdet
      linear_combination hdet
    have hsq : (X : M2 F) * (X : M2 F) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h11] <;>
        (first | ring1 | linear_combination -hdet')
    have hnil : IsNilpotent (X : M2 F) := ⟨2, by rw [pow_two, hsq]⟩
    refine ⟨hnil, Quotient.sound ?_⟩
    by_cases hb : (X : M2 F) 0 1 ≠ 0
    · set a := (X : M2 F) 0 0
      set b := (X : M2 F) 0 1
      let g : (M2 F)ˣ :=
        { val := !![b⁻¹, 0; a * b⁻¹, 1]
          inv := !![b, 0; -a, 1]
          val_inv := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, hb]
          inv_val := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, hb] }
      refine ⟨g, trivial, ?_⟩
      have hc : (X : M2 F) 1 0 = -(a ^ 2 * b⁻¹) := by
        have : b * (X : M2 F) 1 0 = -a ^ 2 := by linear_combination -hdet'
        calc (X : M2 F) 1 0 = b⁻¹ * (b * (X : M2 F) 1 0) := by
              rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
          _ = b⁻¹ * (-a ^ 2) := by rw [this]
          _ = -(a ^ 2 * b⁻¹) := by ring
      have hgval : (g : M2 F) = !![b⁻¹, 0; a * b⁻¹, 1] := rfl
      have hginv : (↑g⁻¹ : M2 F) = !![b, 0; -a, 1] := rfl
      show (g : M2 F) * (X : M2 F) * (↑g⁻¹ : M2 F) = E
      rw [hgval, hginv]
      have hb' : (X : M2 F) 0 1 ≠ 0 := hb
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h11, hc, a, b] <;>
        try field_simp [hb'] <;> try ring
    · push Not at hb
      have ha : (X : M2 F) 0 0 = 0 := by
        have : (X : M2 F) 0 0 ^ 2 = 0 := by
          rw [hb, zero_mul, sub_zero] at hdet'
          linear_combination -hdet'
        exact sq_eq_zero_iff.mp this
      have hc : (X : M2 F) 1 0 ≠ 0 := by
        intro hc0
        apply hne
        apply Subtype.ext
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc0, h11]
      set c := (X : M2 F) 1 0
      let g : (M2 F)ˣ :=
        { val := !![0, c⁻¹; 1, 0]
          inv := !![0, 1; c, 0]
          val_inv := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, hc]
          inv_val := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, hc] }
      refine ⟨g, trivial, ?_⟩
      have hgval : (g : M2 F) = !![0, c⁻¹; 1, 0] := rfl
      have hginv : (↑g⁻¹ : M2 F) = !![0, 1; c, 0] := rfl
      show (g : M2 F) * (X : M2 F) * (↑g⁻¹ : M2 F) = E
      rw [hgval, hginv]
      have hc' : (X : M2 F) 1 0 ≠ 0 := hc
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ha, hb, h11, c] <;>
        try field_simp [hc'] <;> try ring

private theorem measurableSet_nilOrbitSet_regOrbit :
    MeasurableSet (nilOrbitSet (regOrbit (F := F))) := by
  have heq : nilOrbitSet (regOrbit (F := F)) =
      ({X : ↥(sl2 : LieSubalgebra F (M2 F)) | X ≠ 0} ∩
        {X : ↥(sl2 : LieSubalgebra F (M2 F)) | (X : M2 F).det = 0}) := by
    ext X; exact mem_nilOrbitSet_regOrbit_iff X
  rw [heq]
  haveI := t2Space_of_moduleTopology F (M2 F)
  have h1 : IsOpen {X : ↥(sl2 : LieSubalgebra F (M2 F)) | X ≠ 0} :=
    isClosed_singleton.isOpen_compl
  have h2 : IsClosed {X : ↥(sl2 : LieSubalgebra F (M2 F)) | (X : M2 F).det = 0} :=
    isClosed_singleton.preimage (continuous_subtypeVal.matrix_det)
  exact h1.measurableSet.inter h2.measurableSet

private theorem regOrbitParam_mem_nilOrbitSet_iff (p : F × F) :
    regOrbitParam p ∈ nilOrbitSet (regOrbit (F := F)) ↔ p.2 ≠ 0 := by
  rw [mem_nilOrbitSet_regOrbit_iff]
  have hdet : ((regOrbitParam p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F).det = 0 := by
    simp [regOrbitParam, Matrix.det_fin_two]; ring
  rw [and_iff_left hdet]
  constructor
  · intro hne hb
    apply hne; apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [regOrbitParam, hb]
  · intro hb h0
    have := congrArg (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => (X : M2 F) 0 1) h0
    exact hb this

/-- Explicit orbit measure on `O_reg ⊆ 𝔰𝔩₂(F)`: the pushforward of `μ_F × μ_F` along
`(t, b) ↦ [[bt, b], [-bt², -bt]]`, where `μ_F` is self-dual for `ψ(x y)` on `F`. -/
private def regOrbitMeasure (ψ : NontrivialAddChar F) :
    Measure ↥(sl2 : LieSubalgebra F (M2 F)) :=
  letI : MeasurableSpace F := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  ((selfDualField ψ).prod (selfDualField ψ)).map regOrbitParam

private theorem regOrbitMeasure_eq [MeasurableSpace F] [BorelSpace F] (ψ : NontrivialAddChar F) :
    regOrbitMeasure ψ = ((selfDualField ψ).prod (selfDualField ψ)).map regOrbitParam := by
  have hms : (‹MeasurableSpace F› : MeasurableSpace F) = borel F := ‹BorelSpace F›.measurable_eq
  subst hms
  rfl

/-- Clause 1 of `IsOrbitMeasure`: `regOrbitMeasure` vanishes off `O_reg`. -/
private theorem regOrbitMeasure_compl_eq_zero (ψ : NontrivialAddChar F) :
    regOrbitMeasure ψ (nilOrbitSet (regOrbit (F := F)))ᶜ = 0 := by
  letI : MeasurableSpace F := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hsd := isSelfDual_selfDualField (F := F) ψ
  haveI := hsd.1
  rw [regOrbitMeasure_eq, Measure.map_apply continuous_regOrbitParam.measurable
    measurableSet_nilOrbitSet_regOrbit.compl]
  have hpre : regOrbitParam ⁻¹' (nilOrbitSet (regOrbit (F := F)))ᶜ = Set.univ ×ˢ ({0} : Set F) := by
    ext p
    simp [regOrbitParam_mem_nilOrbitSet_iff]
  rw [hpre, Measure.prod_prod, measure_singleton 0, mul_zero]

/-- Conjugation by `g ∈ GL₂(F)` as a continuous linear equivalence of `𝔰𝔩₂(F)`. -/
private def conjSL2 (g : (M2 F)ˣ) :
    ↥(sl2 : LieSubalgebra F (M2 F)) ≃ₗ[F] ↥(sl2 : LieSubalgebra F (M2 F)) where
  toFun X := ⟨(g : M2 F) * (X : M2 F) * (↑g⁻¹ : M2 F), by
    rw [mem_sl2, Matrix.trace_units_conj]; exact X.property⟩
  invFun X := ⟨(↑g⁻¹ : M2 F) * (X : M2 F) * (g : M2 F), by
    rw [mem_sl2, Matrix.trace_units_conj']; exact X.property⟩
  left_inv X := Subtype.ext (by simp [mul_assoc])
  right_inv X := Subtype.ext (by simp [mul_assoc])
  map_add' X Y := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' c X := Subtype.ext (by simp [Matrix.mul_smul, Matrix.smul_mul])

private theorem continuous_conjSL2 (g : (M2 F)ˣ) : Continuous (conjSL2 g) :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtypeVal).mul continuous_const) _

private theorem conjSL2_mul (g₁ g₂ : (M2 F)ˣ) (X : ↥(sl2 : LieSubalgebra F (M2 F))) :
    conjSL2 (g₁ * g₂) X = conjSL2 g₁ (conjSL2 g₂ X) :=
  Subtype.ext (by simp [conjSL2, mul_assoc])

private theorem conjSL2_one (X : ↥(sl2 : LieSubalgebra F (M2 F))) : conjSL2 1 X = X :=
  Subtype.ext (by simp [conjSL2])

private def gl2Diag {a d : F} (ha : a ≠ 0) (hd : d ≠ 0) : (M2 F)ˣ where
  val := !![a, 0; 0, d]
  inv := !![a⁻¹, 0; 0, d⁻¹]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hd]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hd]

private def gl2Lower (y : F) : (M2 F)ˣ where
  val := !![1, 0; y, 1]
  inv := !![1, 0; -y, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def gl2Weyl : (M2 F)ˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem regOrbitMeasure_map_conjSL2_mul (ψ : NontrivialAddChar F) (g₁ g₂ : (M2 F)ˣ)
    (h₁ : (regOrbitMeasure ψ).map (conjSL2 g₁) = regOrbitMeasure ψ)
    (h₂ : (regOrbitMeasure ψ).map (conjSL2 g₂) = regOrbitMeasure ψ) :
    (regOrbitMeasure ψ).map (conjSL2 (g₁ * g₂)) = regOrbitMeasure ψ := by
  have hcomp : (conjSL2 (g₁ * g₂) : ↥sl2 → ↥sl2) = conjSL2 g₁ ∘ conjSL2 g₂ :=
    funext (conjSL2_mul g₁ g₂)
  rw [hcomp, ← Measure.map_map (continuous_conjSL2 g₁).measurable
    (continuous_conjSL2 g₂).measurable, h₂, h₁]

private theorem regOrbitMeasure_map_conjSL2_diag (ψ : NontrivialAddChar F)
    {a d : F} (ha : a ≠ 0) (hd : d ≠ 0) :
    (regOrbitMeasure ψ).map (conjSL2 (gl2Diag ha hd)) = regOrbitMeasure ψ := by
  letI : MeasurableSpace F := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hsd := isSelfDual_selfDualField (F := F) ψ
  set μF := selfDualField (F := F) ψ
  haveI : μF.IsAddHaarMeasure := hsd.1
  set α : F := a * d⁻¹
  have hα : α ≠ 0 := mul_ne_zero ha (inv_ne_zero hd)
  have hact : (conjSL2 (gl2Diag ha hd) : ↥sl2 → ↥sl2) ∘ regOrbitParam =
      regOrbitParam ∘ Prod.map (fun t => α⁻¹ • t) (fun b => α • b) := by
    funext ⟨t, b⟩
    apply Subtype.ext
    have hgval : (gl2Diag ha hd : M2 F) = !![a, 0; 0, d] := rfl
    have hginv : (↑(gl2Diag ha hd)⁻¹ : M2 F) = !![a⁻¹, 0; 0, d⁻¹] := rfl
    change (gl2Diag ha hd : M2 F) * (regOrbitParam (t, b) : M2 F) * (↑(gl2Diag ha hd)⁻¹ : M2 F) =
      (regOrbitParam (α⁻¹ • t, α • b) : M2 F)
    rw [hgval, hginv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [regOrbitParam, Matrix.mul_apply, Fin.sum_univ_two, α] <;>
      field_simp [ha, hd] <;> ring
  rw [regOrbitMeasure_eq, Measure.map_map (continuous_conjSL2 _).measurable
    continuous_regOrbitParam.measurable, hact,
    ← Measure.map_map continuous_regOrbitParam.measurable (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    map_addHaar_smul_absF μF (inv_ne_zero hα), map_addHaar_smul_absF μF hα]
  simp only [Module.finrank_self, pow_one, absF_inv, inv_inv]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have h1 : Real.toNNReal (absF α) * Real.toNNReal (absF α)⁻¹ = 1 := by
    ext
    simp only [NNReal.coe_mul, NNReal.coe_one, Real.coe_toNNReal _ (absF_nonneg _),
      Real.coe_toNNReal _ (inv_nonneg.mpr (absF_nonneg _)),
      mul_inv_cancel₀ (absF_pos hα).ne']
  rw [h1, one_smul]

private theorem regOrbitMeasure_map_conjSL2_lower (ψ : NontrivialAddChar F) (y : F) :
    (regOrbitMeasure ψ).map (conjSL2 (gl2Lower y)) = regOrbitMeasure ψ := by
  letI : MeasurableSpace F := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hsd := isSelfDual_selfDualField (F := F) ψ
  set μF := selfDualField (F := F) ψ
  haveI : μF.IsAddHaarMeasure := hsd.1
  have hact : (conjSL2 (gl2Lower y) : ↥sl2 → ↥sl2) ∘ regOrbitParam =
      regOrbitParam ∘ Prod.map (fun t => t - y) id := by
    funext ⟨t, b⟩
    apply Subtype.ext
    have hgval : (gl2Lower y : M2 F) = !![1, 0; y, 1] := rfl
    have hginv : (↑(gl2Lower y)⁻¹ : M2 F) = !![1, 0; -y, 1] := rfl
    change (gl2Lower y : M2 F) * (regOrbitParam (t, b) : M2 F) * (↑(gl2Lower y)⁻¹ : M2 F) =
      (regOrbitParam (t - y, b) : M2 F)
    rw [hgval, hginv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [regOrbitParam, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  rw [regOrbitMeasure_eq, Measure.map_map (continuous_conjSL2 _).measurable
    continuous_regOrbitParam.measurable, hact,
    ← Measure.map_map continuous_regOrbitParam.measurable (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    (measurePreserving_sub_right μF y).map_eq, Measure.map_id]

private theorem regOrbitMeasure_map_conjSL2_weyl (ψ : NontrivialAddChar F) :
    (regOrbitMeasure ψ).map (conjSL2 (gl2Weyl (F := F))) = regOrbitMeasure ψ := by
  letI : MeasurableSpace F := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hsd := isSelfDual_selfDualField (F := F) ψ
  set μF := selfDualField (F := F) ψ
  haveI : μF.IsAddHaarMeasure := hsd.1
  set ψw : F × F → F × F := fun p => (p.1⁻¹, -(p.2 * p.1 ^ 2))
  have hψw_meas : Measurable ψw :=
    (measurable_inv.comp measurable_fst).prodMk
      ((measurable_snd.mul (measurable_fst.pow_const 2)).neg)
  have hae : (conjSL2 (gl2Weyl (F := F)) : ↥sl2 → ↥sl2) ∘ regOrbitParam =ᵐ[μF.prod μF]
      regOrbitParam ∘ ψw := by
    have hne : ∀ᵐ p : F × F ∂(μF.prod μF), p.1 ≠ 0 := by
      rw [ae_iff]
      have hset : {p : F × F | ¬ p.1 ≠ 0} = ({0} : Set F) ×ˢ Set.univ := by ext p; simp
      rw [hset, Measure.prod_prod, measure_singleton 0, zero_mul]
    filter_upwards [hne] with ⟨t, b⟩ ht
    apply Subtype.ext
    have hgval : (gl2Weyl (F := F) : M2 F) = !![0, 1; 1, 0] := rfl
    have hginv : (↑(gl2Weyl (F := F))⁻¹ : M2 F) = !![0, 1; 1, 0] := rfl
    change (gl2Weyl (F := F) : M2 F) * (regOrbitParam (t, b) : M2 F) *
        (↑(gl2Weyl (F := F))⁻¹ : M2 F) = (regOrbitParam (ψw (t, b)) : M2 F)
    rw [hgval, hginv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [regOrbitParam, ψw, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [ht] <;> ring
  have hψw_pres : (μF.prod μF).map ψw = μF.prod μF := by
    ext S hS
    rw [Measure.map_apply hψw_meas hS]
    have h1 : (μF.prod μF) (ψw ⁻¹' S) = ∫⁻ p, S.indicator 1 (ψw p) ∂(μF.prod μF) := by
      rw [← lintegral_indicator_one (hψw_meas hS)]
      refine lintegral_congr fun p => ?_
      by_cases hp : ψw p ∈ S <;> simp [hp]
    have h2 : (μF.prod μF) S = ∫⁻ p, S.indicator 1 p ∂(μF.prod μF) :=
      (lintegral_indicator_one hS).symm
    rw [h1, h2,
      lintegral_prod (fun p => S.indicator 1 (ψw p))
        ((measurable_one.indicator hS).comp hψw_meas).aemeasurable,
      lintegral_prod (fun p => S.indicator 1 p) (measurable_one.indicator hS).aemeasurable]
    have hinner : ∀ t : F, t ≠ 0 →
        ∫⁻ b, S.indicator 1 (ψw (t, b)) ∂μF =
          ENNReal.ofReal (absF t ^ 2)⁻¹ * ∫⁻ b, S.indicator 1 (t⁻¹, b) ∂μF := by
      intro t ht
      set c : F := -(t ^ 2)
      have hc : c ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 ht)
      have habsc : absF c = absF t ^ 2 := by
        have : c = (-1 : F) * t ^ 2 := by ring
        rw [this, absF_mul, absF_eq_one_of_norm_eq_one (by simp), one_mul, absF_pow]
      have hmap := lintegral_map (μ := μF)
        (f := fun b => S.indicator (1 : F × F → ℝ≥0∞) (t⁻¹, b)) (g := fun b : F => c • b)
        ((measurable_one.indicator hS).comp (measurable_const.prodMk measurable_id))
        (continuous_const_smul c).measurable
      rw [map_addHaar_smul_absF μF hc, Module.finrank_self, pow_one, habsc,
        lintegral_smul_measure] at hmap
      have hfun : (fun b : F => S.indicator (1 : F × F → ℝ≥0∞) (t⁻¹, c • b)) =
          fun b => S.indicator (1 : F × F → ℝ≥0∞) (ψw (t, b)) := by
        funext b; congr 1; ext <;> simp [ψw, c, smul_eq_mul]; ring
      rw [hfun] at hmap
      rw [← hmap]
      rfl
    have hne0 : ∀ᵐ t ∂μF, t ≠ 0 := μF.ae_ne 0
    calc ∫⁻ t, (∫⁻ b, S.indicator 1 (ψw (t, b)) ∂μF) ∂μF
        = ∫⁻ t, ENNReal.ofReal (absF t ^ 2)⁻¹ * (∫⁻ b, S.indicator 1 (t⁻¹, b) ∂μF) ∂μF :=
          lintegral_congr_ae (hne0.mono fun t ht => hinner t ht)
      _ = ∫⁻ t, (∫⁻ b, S.indicator 1 (t, b) ∂μF) ∂μF :=
          lintegral_inv_mul_absF_sq_inv μF
            (Measurable.lintegral_prod_right' (measurable_one.indicator hS))
  rw [regOrbitMeasure_eq, Measure.map_map (continuous_conjSL2 _).measurable
    continuous_regOrbitParam.measurable, Measure.map_congr hae,
    ← Measure.map_map continuous_regOrbitParam.measurable hψw_meas, hψw_pres]

private theorem regOrbitMeasure_map_conjSL2 (ψ : NontrivialAddChar F) (g : (M2 F)ˣ) :
    (regOrbitMeasure ψ).map (conjSL2 g) = regOrbitMeasure ψ := by
  have hmul := regOrbitMeasure_map_conjSL2_mul ψ
  have hdiag : ∀ {a d : F} (ha : a ≠ 0) (hd : d ≠ 0),
      (regOrbitMeasure ψ).map (conjSL2 (gl2Diag ha hd)) = regOrbitMeasure ψ :=
    fun ha hd => regOrbitMeasure_map_conjSL2_diag ψ ha hd
  have hlow := regOrbitMeasure_map_conjSL2_lower ψ
  have hweyl := regOrbitMeasure_map_conjSL2_weyl ψ
  have hcase_a : ∀ g : (M2 F)ˣ, (g : M2 F) 0 0 ≠ 0 →
      (regOrbitMeasure ψ).map (conjSL2 g) = regOrbitMeasure ψ := by
    intro g ha
    set a := (g : M2 F) 0 0
    set b := (g : M2 F) 0 1
    set c := (g : M2 F) 1 0
    set d := (g : M2 F) 1 1
    set Δ := (g : M2 F).det
    have hΔ : Δ ≠ 0 := by
      intro h0
      have := Matrix.isUnit_det_of_left_inverse (B := (↑g⁻¹ : M2 F)) (Units.inv_mul g)
      exact this.ne_zero h0
    have hΔa : Δ * a⁻¹ ≠ 0 := mul_ne_zero hΔ (inv_ne_zero ha)
    have hfac : g = gl2Lower (c * a⁻¹) * gl2Diag ha hΔa *
        (gl2Weyl * gl2Lower (b * a⁻¹) * gl2Weyl) := by
      apply Units.ext
      simp only [Units.val_mul]
      have h1 : (gl2Lower (c * a⁻¹) : M2 F) = !![1, 0; c * a⁻¹, 1] := rfl
      have h2 : (gl2Diag ha hΔa : M2 F) = !![a, 0; 0, Δ * a⁻¹] := rfl
      have h3 : (gl2Weyl (F := F) : M2 F) = !![0, 1; 1, 0] := rfl
      have h4 : (gl2Lower (b * a⁻¹) : M2 F) = !![1, 0; b * a⁻¹, 1] := rfl
      rw [h1, h2, h3, h4]
      have ha' : (g : M2 F) 0 0 ≠ 0 := ha
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Δ, Matrix.det_fin_two, a, b, c, d] <;>
        try field_simp [ha'] <;> try ring
    rw [hfac]
    exact hmul _ _ (hmul _ _ (hlow _) (hdiag ha hΔa)) (hmul _ _ (hmul _ _ hweyl (hlow _)) hweyl)
  by_cases ha : (g : M2 F) 0 0 ≠ 0
  · exact hcase_a g ha
  · push Not at ha
    have hc : (g : M2 F) 1 0 ≠ 0 := by
      intro hc0
      have hdet0 : (g : M2 F).det = 0 := by
        rw [Matrix.det_fin_two, ha, hc0]; ring
      exact (Matrix.isUnit_det_of_left_inverse (B := (↑g⁻¹ : M2 F))
        (Units.inv_mul g)).ne_zero hdet0
    have hwg : ((gl2Weyl * g : (M2 F)ˣ) : M2 F) 0 0 ≠ 0 := by
      simpa [gl2Weyl, Matrix.mul_apply, Fin.sum_univ_two] using hc
    have hww : gl2Weyl * (gl2Weyl * g) = g := by
      rw [← mul_assoc]
      have hw2 : (gl2Weyl (F := F)) * gl2Weyl = 1 := by
        apply Units.ext
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [gl2Weyl, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hw2, one_mul]
    rw [← hww]
    exact hmul _ _ hweyl (hcase_a _ hwg)

/-- Clause 2 of `IsOrbitMeasure`: `regOrbitMeasure` is `GL₂(F)`-invariant. -/
private theorem regOrbitMeasure_conj_invariant (ψ : NontrivialAddChar F) (g : (M2 F)ˣ)
    (S : Set ↥(sl2 : LieSubalgebra F (M2 F))) (hS : MeasurableSet S) :
    regOrbitMeasure ψ (Subtype.val ⁻¹' (conjAd F g ⁻¹' (Subtype.val '' S))) =
      regOrbitMeasure ψ S := by
  have hpre : Subtype.val ⁻¹' (conjAd F g ⁻¹' (Subtype.val '' S)) = conjSL2 g ⁻¹' S := by
    ext X
    simp only [Set.mem_preimage, Set.mem_image, conjAd_apply]
    constructor
    · rintro ⟨Y, hYS, hYX⟩
      have : conjSL2 g X = Y := Subtype.ext hYX.symm
      rwa [this]
    · intro hX
      exact ⟨conjSL2 g X, hX, rfl⟩
  rw [hpre, ← Measure.map_apply (continuous_conjSL2 g).measurable hS,
    regOrbitMeasure_map_conjSL2 ψ g]

/-- Coordinate linear equivalence `(F × F) ≃ₗ[F] ↥C` for a complement `C` of `ker (ad E)` via
the `(0, 0)` and `(1, 0)` matrix entries. -/
private noncomputable def complEquivProd
    {C : Submodule F ↥(sl2 : LieSubalgebra F (M2 F))}
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE))) :
    (F × F) ≃ₗ[F] ↥C := by
  let πC : ↥C →ₗ[F] (F × F) :=
    { toFun := fun Y => (((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 0 0,
        ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 1 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπC_bij : Function.Bijective πC := by
    constructor
    · intro Y₁ Y₂ hY
      apply Subtype.ext
      have h00 : ((Y₁ - Y₂ : ↥C) : M2 F) 0 0 = 0 := sub_eq_zero.mpr (congrArg Prod.fst hY)
      have h10 : ((Y₁ - Y₂ : ↥C) : M2 F) 1 0 = 0 := sub_eq_zero.mpr (congrArg Prod.snd hY)
      have htr : ((Y₁ - Y₂ : ↥C) : M2 F) 0 0 + ((Y₁ - Y₂ : ↥C) : M2 F) 1 1 = 0 := by
        have := ((Y₁ - Y₂ : ↥C) : ↥(sl2 : LieSubalgebra F (M2 F))).property
        rwa [mem_sl2, Matrix.trace_fin_two] at this
      have h11 : ((Y₁ - Y₂ : ↥C) : M2 F) 1 1 = 0 := by linear_combination htr - h00
      have hK : ((Y₁ - Y₂ : ↥C) : ↥(sl2 : LieSubalgebra F (M2 F))) ∈
          LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE) :=
        (mem_ker_ad_E_iff _).mpr ⟨h10, by rw [h00, h11]⟩
      have hbot : ((Y₁ - Y₂ : ↥C) : ↥(sl2 : LieSubalgebra F (M2 F))) ∈
          C ⊓ LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE) :=
        ⟨(Y₁ - Y₂).property, hK⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at hbot
      exact sub_eq_zero.mp hbot
    · intro ⟨h, f⟩
      set Z : ↥(sl2 : LieSubalgebra F (M2 F)) := h • sH + f • sF
      have hZ : Z ∈ C ⊔ LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE) := by
        rw [hC.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨c, hcC, k, hkK, hck⟩ := Submodule.mem_sup.mp hZ
      obtain ⟨hk10, hkdiag⟩ := (mem_ker_ad_E_iff k).mp hkK
      have hktr : (k : M2 F) 0 0 + (k : M2 F) 1 1 = 0 := by
        have := k.property; rwa [mem_sl2, Matrix.trace_fin_two] at this
      have hk00 : (k : M2 F) 0 0 = 0 := by
        have : (2 : F) * (k : M2 F) 0 0 = 0 := by linear_combination hktr + hkdiag
        simpa using this
      refine ⟨⟨c, hcC⟩, Prod.ext ?_ ?_⟩
      · have h00 : (c : M2 F) 0 0 + (k : M2 F) 0 0 = (Z : M2 F) 0 0 :=
          congrFun (congrFun (congrArg Subtype.val hck) 0) 0
        change (c : M2 F) 0 0 = h
        simpa [Z, sH, sF, H, Fm, hk00] using h00
      · have h10 : (c : M2 F) 1 0 + (k : M2 F) 1 0 = (Z : M2 F) 1 0 :=
          congrFun (congrFun (congrArg Subtype.val hck) 1) 0
        change (c : M2 F) 1 0 = f
        simpa [Z, sH, sF, H, Fm, hk10] using h10
  exact (LinearEquiv.ofBijective πC hπC_bij).symm

private theorem complEquivProd_00 {C : Submodule F ↥(sl2 : LieSubalgebra F (M2 F))}
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE)))
    (p : F × F) :
    ((complEquivProd hC p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 0 0 = p.1 := by
  have h := congrArg Prod.fst ((complEquivProd hC).symm_apply_apply p)
  exact h

private theorem complEquivProd_10 {C : Submodule F ↥(sl2 : LieSubalgebra F (M2 F))}
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE)))
    (p : F × F) :
    ((complEquivProd hC p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 1 0 = p.2 := by
  have h := congrArg Prod.snd ((complEquivProd hC).symm_apply_apply p)
  exact h

private theorem complEquivProd_11 {C : Submodule F ↥(sl2 : LieSubalgebra F (M2 F))}
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE)))
    (p : F × F) :
    ((complEquivProd hC p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 1 1 = -p.1 := by
  have htr : ((complEquivProd hC p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 0 0 +
      ((complEquivProd hC p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 1 1 = 0 := by
    have := (complEquivProd hC p : ↥(sl2 : LieSubalgebra F (M2 F))).property
    rwa [mem_sl2, Matrix.trace_fin_two] at this
  rw [complEquivProd_00 hC p] at htr
  exact eq_neg_of_add_eq_zero_right htr

private theorem selfDualMeasure_kirillov_E_compl [MeasurableSpace F] [BorelSpace F]
    (ψ : NontrivialAddChar F) {C : Submodule F ↥(sl2 : LieSubalgebra F (M2 F))}
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE))) :
    selfDualMeasure ((kirillovForm sl2 trForm sE).compl₁₂ C.subtype C.subtype) ψ =
      (Real.toNNReal (absF (2 : F)) •
        ((selfDualField ψ).prod (selfDualField ψ))).map (complEquivProd hC) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI := t2Space_of_moduleTopology F (M2 F)
  haveI := isModuleTopology_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  haveI := isTopologicalAddGroup_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  haveI : IsTopologicalAddGroup ↥C := IsInducing.subtypeVal.isTopologicalAddGroup C.subtype
  haveI : ContinuousSMul F ↥C :=
    IsInducing.subtypeVal.continuousSMul continuous_id (fun {c x} => C.subtype.map_smul c x)
  haveI : T2Space ↥C := IsEmbedding.subtypeVal.t2Space
  haveI : IsModuleTopology F ↥C := isModuleTopologyOfFiniteDimensional (𝕜 := F) (E := ↥C)
  have hsdF := isSelfDual_selfDualField (F := F) ψ
  have heC_cont : Continuous (complEquivProd hC) :=
    IsModuleTopology.continuous_of_linearMap (complEquivProd hC).toLinearMap
  have heC_symm_cont : Continuous (complEquivProd hC).symm :=
    IsModuleTopology.continuous_of_linearMap (complEquivProd hC).symm.toLinearMap
  have hkir : ∀ p q : F × F,
      ((kirillovForm sl2 trForm sE).compl₁₂ C.subtype C.subtype)
          (complEquivProd hC p) (complEquivProd hC q) = symp2Form p q := fun p q => by
    simp only [LinearMap.compl₁₂_apply, Submodule.coe_subtype, kirillov_E_formula,
      complEquivProd_00, complEquivProd_10, complEquivProd_11, symp2Form_apply]
    ring
  have h1 := selfDualMeasure_map (complEquivProd hC) heC_cont heC_symm_cont hkir ψ
  have h2 : selfDualMeasure symp2Form ψ =
      Real.toNNReal (absF (2 : F)) • ((selfDualField ψ).prod (selfDualField ψ)) := by
    have hex : ∃ μ, IsSelfDual μ symp2Form ψ := ⟨_, isSelfDual_symp2 hsdF⟩
    unfold selfDualMeasure
    rw [dite_eq_left hex]
    exact isSelfDual_unique hex.choose_spec (isSelfDual_symp2 hsdF)
  rw [h1, h2]

/-- A traceless `2 × 2` matrix of determinant `0` with `(0, 1)` entry nonzero lies on the
parameterization `regOrbitParam`. -/
private theorem eq_regOrbitParam_of_trace_det_zero {X : M2 F}
    (htr : X.trace = 0) (hdet : X.det = 0) (h01 : X 0 1 ≠ 0) :
    X = (regOrbitParam (X 0 0 * (X 0 1)⁻¹, X 0 1) : M2 F) := by
  rw [Matrix.trace_fin_two] at htr
  have h11 : X 1 1 = -(X 0 0) := eq_neg_of_add_eq_zero_right htr
  rw [Matrix.det_fin_two, h11] at hdet
  have h10 : X 1 0 = -(X 0 1 * (X 0 0 * (X 0 1)⁻¹) ^ 2) := by
    have hmul : X 0 1 * X 1 0 = -(X 0 0) ^ 2 := by linear_combination -hdet
    calc X 1 0 = (X 0 1)⁻¹ * (X 0 1 * X 1 0) := by
          rw [← mul_assoc, inv_mul_cancel₀ h01, one_mul]
      _ = (X 0 1)⁻¹ * (-(X 0 0) ^ 2) := by rw [hmul]
      _ = -(X 0 1 * (X 0 0 * (X 0 1)⁻¹) ^ 2) := by field_simp [h01]
  ext i j
  match i, j with
  | 0, 0 => simp only [regOrbitParam_apply_00]; field_simp [h01]
  | 0, 1 => rfl
  | 1, 0 => simpa only [regOrbitParam_apply_10] using h10
  | 1, 1 => simp only [regOrbitParam_apply_11, h11]; field_simp [h01]

/-- Linear part `L(h, f) = (-f, 2h)` of the orbit chart at `E`. -/
private def chartLinearEquiv : (F × F) ≃L[F] (F × F) where
  toFun := fun p => (-p.2, (2 : F) * p.1)
  invFun := fun q => ((2 : F)⁻¹ * q.2, -q.1)
  map_add' := fun p q => Prod.ext (by simp; ring) (by simp; ring)
  map_smul' := fun c p => Prod.ext (by simp) (by simp [mul_left_comm])
  left_inv := fun p => Prod.ext (by field_simp) (by ring)
  right_inv := fun q => Prod.ext (by ring) (by field_simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem map_chartLinearEquiv_symm [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] :
    (μF.prod μF).map (chartLinearEquiv (F := F)).symm =
      Real.toNNReal (absF (2 : F)) • (μF.prod μF) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have h2i : (2 : F)⁻¹ ≠ 0 := inv_ne_zero two_ne_zero
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hcomp : ((chartLinearEquiv (F := F)).symm : F × F → F × F) =
      Prod.map (fun x : F => (2 : F)⁻¹ • x) (fun x : F => (-1 : F) • x) ∘ Prod.swap := by
    funext q
    change ((2 : F)⁻¹ * q.2, -q.1) = ((2 : F)⁻¹ • q.2, (-1 : F) • q.1)
    ext <;> simp [smul_eq_mul]
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_swap, Measure.prod_swap,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    map_addHaar_smul_absF μF h2i, map_addHaar_smul_absF μF hn1]
  simp only [Module.finrank_self, pow_one, absF_inv, inv_inv,
    absF_eq_one_of_norm_eq_one (by simp : ‖(-1 : F)‖ = 1), inv_one]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Real.toNNReal_one, one_smul]

/-- Strict Fréchet derivative at `0` of the `(0, 1)` entry and coordinate chart
`Φ(p) = (M p 0 0 / M p 0 1, M p 0 1)` for `M p = orbitMap F E (complEquivProd hC p)`. -/
private theorem hasStrictFDerivAt_orbitMap_E_coords
    {C : Submodule F ↥(sl2 : LieSubalgebra F (M2 F))}
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE))) :
    let jₗ : (F × F) →ₗ[F] M2 F :=
      (sl2 : LieSubalgebra F (M2 F)).incl.toLinearMap ∘ₗ C.subtype ∘ₗ
        (complEquivProd hC).toLinearMap
    let M : (F × F) → M2 F := fun p => orbitMap F (E : M2 F) (jₗ p)
    HasStrictFDerivAt (fun p : F × F => M p 0 1)
        ((2 : F) • ContinuousLinearMap.fst F F F) 0 ∧
      HasStrictFDerivAt (fun p : F × F => (M p 0 0 * (M p 0 1)⁻¹, M p 0 1))
        (chartLinearEquiv (F := F)).toContinuousLinearMap 0 := by
  intro jₗ M
  letI := isTopologicalRing_of_moduleTopology F (M2 F)
  haveI := t2Space_of_moduleTopology F (M2 F)
  have hjc : Continuous jₗ := IsModuleTopology.continuous_of_linearMap jₗ
  set VA := Fin (Module.finrank F (M2 F)) → F
  let L_op : (F × F) →L[F] (VA →L[F] VA) :=
    ⟨lmulPiₗ F ∘ₗ jₗ, (continuous_lmulPi F).comp hjc⟩
  have hL_op : ∀ p, L_op p = lmulPi F (jₗ p) := fun _ => rfl
  obtain ⟨Uaux, hUaux, hUaux_neg, haux⟩ := expA_aux F (A := M2 F)
  let M_op : (F × F) → M2 F := fun p =>
    lmulPiInv F (NormedSpace.exp (L_op p) * lmulPi F (E : M2 F) * NormedSpace.exp (L_op (-p)))
  have hM_ev : M =ᶠ[𝓝 (0 : F × F)] M_op := by
    have hpre : jₗ ⁻¹' Uaux ∈ 𝓝 (0 : F × F) :=
      hjc.continuousAt.preimage_mem_nhds (by simpa using hUaux)
    filter_upwards [hpre] with p hp
    have hnp : -jₗ p ∈ Uaux := hUaux_neg _ hp
    have h1 := (haux _ hp).2.2
    have h2 := (haux _ hnp).2.2
    have h3 : L_op (-p) = lmulPi F (-jₗ p) := by simp [hL_op, map_neg]
    simp only [M, M_op, orbitMap]
    rw [h3, hL_op, ← h1, ← h2, ← lmulPi_mul, ← lmulPi_mul, lmulPiInv_lmulPi]
  have hE_exp : HasStrictFDerivAt (NormedSpace.exp : (VA →L[F] VA) → (VA →L[F] VA))
      (1 : (VA →L[F] VA) →L[F] (VA →L[F] VA)) 0 :=
    hasStrictFDerivAt_exp_zero_of_radius_pos (expSeries_radius_pos_of_pAdic F _)
  have hd_pos : HasStrictFDerivAt (fun p : F × F => NormedSpace.exp (L_op p)) L_op 0 := by
    have h0 : HasStrictFDerivAt (NormedSpace.exp : (VA →L[F] VA) → (VA →L[F] VA))
        (1 : _ →L[F] _) (L_op 0) := by rw [map_zero]; exact hE_exp
    refine (h0.comp (0 : F × F) L_op.hasStrictFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p; simp
  have hd_neg : HasStrictFDerivAt (fun p : F × F => NormedSpace.exp (L_op (-p))) (-L_op) 0 := by
    have h0 : HasStrictFDerivAt (NormedSpace.exp : (VA →L[F] VA) → (VA →L[F] VA))
        (1 : _ →L[F] _) ((-L_op) 0) := by rw [map_zero]; exact hE_exp
    have h1 : HasStrictFDerivAt (fun p : F × F => NormedSpace.exp ((-L_op) p)) (-L_op) 0 :=
      (h0.comp (0 : F × F) (-L_op).hasStrictFDerivAt).congr_fderiv (by
        apply ContinuousLinearMap.ext; intro p; simp)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
    simp [map_neg]
  let dProd : (F × F) →L[F] (VA →L[F] VA) :=
    ⟨{ toFun := fun p => L_op p * lmulPi F (E : M2 F) - lmulPi F (E : M2 F) * L_op p
       map_add' := fun p q => by simp [map_add, add_mul, mul_add]; abel
       map_smul' := fun c p => by ext x; simp [smul_sub] },
      (L_op.continuous.mul continuous_const).sub (continuous_const.mul L_op.continuous)⟩
  have hd_prod : HasStrictFDerivAt
      (fun p : F × F =>
        NormedSpace.exp (L_op p) * lmulPi F (E : M2 F) * NormedSpace.exp (L_op (-p)))
      dProd 0 := by
    refine ((hd_pos.mul' (hasStrictFDerivAt_const (lmulPi F (E : M2 F)) (0 : F × F))).mul'
      hd_neg).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p
    have hexp0 : NormedSpace.exp (L_op (0 : F × F)) = 1 := by
      rw [map_zero, NormedSpace.exp_zero]
    have hneg0 : NormedSpace.exp (L_op (-(0 : F × F))) = 1 := by
      rw [neg_zero, map_zero, NormedSpace.exp_zero]
    simp only [add_apply, zero_apply, neg_apply, smul_apply, Pi.mul_apply,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hexp0, hneg0,
      one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, dProd,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [add_comm, sub_eq_add_neg]
    congr 1; ext x; simp
  have hlmul_dProd : ∀ p : F × F,
      lmulPiInv F (dProd p) = jₗ p * (E : M2 F) - (E : M2 F) * jₗ p := by
    intro p
    have hdP : dProd p = L_op p * lmulPi F (E : M2 F) - lmulPi F (E : M2 F) * L_op p := rfl
    rw [hdP, map_sub, hL_op, ← lmulPi_mul, ← lmulPi_mul, lmulPiInv_lmulPi, lmulPiInv_lmulPi]
  let coord00 : M2 F →L[F] F :=
    ⟨{ toFun := fun X => X 0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      IsModuleTopology.continuous_of_linearMap _⟩
  let coord01 : M2 F →L[F] F :=
    ⟨{ toFun := fun X => X 0 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      IsModuleTopology.continuous_of_linearMap _⟩
  have hM0 : M 0 = E := by simp [M, orbitMap, expA_zero_eq_one]
  have hd_M00 : HasStrictFDerivAt (fun p : F × F => M p 0 0)
      (-ContinuousLinearMap.snd F F F) 0 := by
    have h00_op : HasStrictFDerivAt (fun p : F × F => M_op p 0 0)
        (-ContinuousLinearMap.snd F F F) 0 := by
      refine ((coord00.comp (lmulPiInv F)).hasStrictFDerivAt.comp (0 : F × F)
        hd_prod).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro p
      change coord00 (lmulPiInv F (dProd p)) = -p.2
      rw [hlmul_dProd p]
      change (jₗ p * (E : M2 F) - (E : M2 F) * jₗ p) 0 0 = -p.2
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, E, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h10 : jₗ p 1 0 = p.2 := complEquivProd_10 hC p
      rw [h10]; ring
    exact h00_op.congr_of_eventuallyEq (hM_ev.symm.mono fun p hp => congrFun (congrFun hp 0) 0)
  have hd_M01 : HasStrictFDerivAt (fun p : F × F => M p 0 1)
      ((2 : F) • ContinuousLinearMap.fst F F F) 0 := by
    have h01_op : HasStrictFDerivAt (fun p : F × F => M_op p 0 1)
        ((2 : F) • ContinuousLinearMap.fst F F F) 0 := by
      refine ((coord01.comp (lmulPiInv F)).hasStrictFDerivAt.comp (0 : F × F)
        hd_prod).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro p
      change coord01 (lmulPiInv F (dProd p)) = (2 : F) * p.1
      rw [hlmul_dProd p]
      change (jₗ p * (E : M2 F) - (E : M2 F) * jₗ p) 0 1 = (2 : F) * p.1
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, E, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h00 : jₗ p 0 0 = p.1 := complEquivProd_00 hC p
      have h11 : jₗ p 1 1 = -p.1 := complEquivProd_11 hC p
      rw [h00, h11]; ring
    exact h01_op.congr_of_eventuallyEq (hM_ev.symm.mono fun p hp => congrFun (congrFun hp 0) 1)
  have hM00_0 : M 0 0 0 = 0 := by rw [hM0]; rfl
  have hM01_0 : M 0 0 1 = 1 := by rw [hM0]; rfl
  have hd_inv01 : HasStrictFDerivAt (fun p : F × F => (M p 0 1)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight F F (1 : F)⁻¹ (1 : F)⁻¹).comp
        ((2 : F) • ContinuousLinearMap.fst F F F)) 0 := by
    have hinv1 : HasStrictFDerivAt (Inv.inv : F → F)
        (-ContinuousLinearMap.mulLeftRight F F (1 : F)⁻¹ (1 : F)⁻¹) (M 0 0 1) := by
      rw [hM01_0]; exact hasStrictFDerivAt_inv' (𝕜 := F) (R := F) one_ne_zero
    exact hinv1.comp (0 : F × F) hd_M01
  have hd_t : HasStrictFDerivAt (fun p : F × F => M p 0 0 * (M p 0 1)⁻¹)
      (-ContinuousLinearMap.snd F F F) 0 := by
    refine (hd_M00.mul hd_inv01).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p
    simp [hM00_0, hM01_0]
  refine ⟨hd_M01, (hd_t.prodMk hd_M01).congr_fderiv ?_⟩
  apply ContinuousLinearMap.ext; intro p
  simp [chartLinearEquiv]

/-- Preimage under `regOrbitParam` and measurability of the orbit-map image
of a small set in `C`. -/
private theorem regOrbitParam_preimage_and_measurableSet_orbitMap_E
    [MeasurableSpace F] [BorelSpace F]
    {C : Submodule F ↥(sl2 : LieSubalgebra F (M2 F))}
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE)))
    {S : Set ↥C} {Φ : F × F → F × F}
    (hΦS'_meas : MeasurableSet (Φ '' (complEquivProd hC ⁻¹' S)))
    (hM_eq : ∀ p ∈ complEquivProd hC ⁻¹' S,
      orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)
        (((complEquivProd hC p : ↥C) : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) =
        (regOrbitParam (Φ p) : M2 F))
    (hΦ2 : ∀ p ∈ complEquivProd hC ⁻¹' S, (Φ p).2 ≠ 0) :
    let A : Set ↥(sl2 : LieSubalgebra F (M2 F)) :=
      Subtype.val ⁻¹' ((fun Y : ↥C =>
        orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)
          ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)) '' S)
    regOrbitParam ⁻¹' A = Φ '' (complEquivProd hC ⁻¹' S) ∧ MeasurableSet A := by
  intro A
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  letI := isTopologicalRing_of_moduleTopology F (M2 F)
  haveI := t2Space_of_moduleTopology F (M2 F)
  haveI := isModuleTopology_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  set eC : (F × F) ≃ₗ[F] ↥C := complEquivProd hC
  set S' : Set (F × F) := eC ⁻¹' S
  have hpreA : regOrbitParam ⁻¹' A = Φ '' S' := by
    ext q
    simp only [Set.mem_preimage, A, Set.mem_image]
    constructor
    · rintro ⟨Y, hYS, hYq⟩
      set p := eC.symm Y
      have hpS' : p ∈ S' := by simpa [S', p] using hYS
      have hMp := hM_eq p hpS'
      have hYeq : orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)
          ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) =
          orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)
            (((eC p : ↥C) : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) := by
        simp [p]
      have hparam : regOrbitParam (Φ p) = regOrbitParam q :=
        Subtype.ext (by rw [← hMp, ← hYeq, hYq])
      exact ⟨p, hpS', regOrbitParam_injOn (hΦ2 p hpS') hparam⟩
    · rintro ⟨p, hpS', rfl⟩
      exact ⟨eC p, hpS', hM_eq p hpS'⟩
  let invParam : ↥(sl2 : LieSubalgebra F (M2 F)) → F × F := fun X =>
    ((X : M2 F) 0 0 * ((X : M2 F) 0 1)⁻¹, (X : M2 F) 0 1)
  have h01 : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => (X : M2 F) 0 1) :=
    (continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtypeVal)
  have hinvParam_meas : Measurable invParam := by
    have h00 : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => (X : M2 F) 0 0) :=
      (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtypeVal)
    exact (h00.measurable.mul h01.measurable.inv).prodMk h01.measurable
  have hA_eq : A = {X : ↥(sl2 : LieSubalgebra F (M2 F)) | (X : M2 F) 0 1 ≠ 0} ∩
      {X : ↥(sl2 : LieSubalgebra F (M2 F)) | (X : M2 F).det = 0} ∩
      invParam ⁻¹' (Φ '' S') := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · rintro ⟨Y, hYS, hYX⟩
      dsimp only at hYX
      set p := eC.symm Y
      have hpS' : p ∈ S' := by simpa [S', p] using hYS
      have hMp := hM_eq p hpS'
      have hYeq : orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)
          ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) =
          orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)
            (((eC p : ↥C) : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) := by
        simp [p]
      have hX_param : X = regOrbitParam (Φ p) := Subtype.ext (by rw [← hYX, hYeq, hMp])
      have hΦ2p : (Φ p).2 ≠ 0 := hΦ2 p hpS'
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hX_param, regOrbitParam_apply_01]; exact hΦ2p
      · rw [hX_param]; simp [regOrbitParam, Matrix.det_fin_two]; ring
      · have hinv_eq : invParam X = Φ p := by
          rw [hX_param]
          ext
          · simp only [invParam, regOrbitParam_apply_00, regOrbitParam_apply_01]
            field_simp [hΦ2p]
          · rfl
        rw [hinv_eq]; exact ⟨p, hpS', rfl⟩
    · rintro ⟨⟨h01X, hdet⟩, ⟨p, hpS', hinv_eq⟩⟩
      have hX_param : (X : M2 F) = (regOrbitParam (invParam X) : M2 F) :=
        eq_regOrbitParam_of_trace_det_zero X.property hdet h01X
      refine ⟨eC p, hpS', ?_⟩
      dsimp only
      rw [hM_eq p hpS', hinv_eq, ← hX_param]
  refine ⟨hpreA, ?_⟩
  rw [hA_eq]
  have h1 : IsOpen {X : ↥(sl2 : LieSubalgebra F (M2 F)) | (X : M2 F) 0 1 ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage h01
  have h2 : IsClosed {X : ↥(sl2 : LieSubalgebra F (M2 F)) | (X : M2 F).det = 0} :=
    isClosed_singleton.preimage continuous_subtypeVal.matrix_det
  exact (h1.measurableSet.inter h2.measurableSet).inter (hinvParam_meas hΦS'_meas)

omit [PAdicField F] in
/-- Local measure preservation for a map with strict derivative `id` at `0` on a proper
ultrametric normed space, via Tau Ceti's
`ApproximatesLinearOn.measure_image_closedBall_eq_mul_of_isUltrametricDist` and
`IsUltrametricDist.borel_eq_generateFrom_closedBall`. -/
private theorem exists_measure_image_eq_of_hasStrictFDerivAt_id
    {E : Type*} [NormedAddCommGroup E] [NormedSpace F E] [IsUltrametricDist E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {T : E → E}
    (hTd : HasStrictFDerivAt T (ContinuousLinearMap.id F E) 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ S ⊆ Metric.closedBall (0 : E) r, MeasurableSet S →
      MeasurableSet (T '' S) ∧ μ (T '' S) = μ S := by
  obtain ⟨s, hs, hTs⟩ :=
    hTd.approximates_deriv_on_nhds (Or.inr (by norm_num : (0 : ℝ≥0) < 1 / 2))
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  set D : Set E := Metric.closedBall (0 : E) r
  have hf : ApproximatesLinearOn T ((ContinuousLinearEquiv.refl F E : E ≃L[F] E) : E →L[F] E)
      D (1 / 2 : ℝ≥0) :=
    hTs.mono_set ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hεs)
  have hc :
      ‖((ContinuousLinearEquiv.refl F E).symm : E →L[F] E)‖₊ * (1 / 2 : ℝ≥0) < 1 := by
    have hnorm : ‖((ContinuousLinearEquiv.refl F E).symm : E →L[F] E)‖₊ ≤ 1 := by
      simpa using ContinuousLinearMap.nnNorm_id_le (𝕜 := F) (E := E)
    calc ‖((ContinuousLinearEquiv.refl F E).symm : E →L[F] E)‖₊ * (1 / 2 : ℝ≥0)
        ≤ 1 * (1 / 2 : ℝ≥0) := by gcongr
      _ < 1 := by norm_num
  have hcont : ContinuousOn T D := hf.continuousOn
  have hinj : Set.InjOn T D := hf.injOn <|
    (ContinuousLinearEquiv.refl F E).subsingleton_or_nnNorm_symm_pos.imp id fun hpos =>
      (NNReal.lt_inv_iff_mul_lt hpos.ne').2 (mul_comm (1 / 2 : ℝ≥0) _ ▸ hc)
  have he : MeasurableEmbedding (D.domRestrict T) :=
    hcont.measurableEmbedding measurableSet_closedBall hinj
  set imgMeas : Measure E := (μ.comap (D.domRestrict T)).map ((↑) : D → E) with himgMeas
  have happly : ∀ t, imgMeas t = μ (T '' (t ∩ D)) := fun t => by
    rw [himgMeas, (MeasurableEmbedding.subtypeVal measurableSet_closedBall).map_apply,
      he.comap_apply, Set.image_domRestrict]
  have hball_sub : ∀ {y : E} {t : ℝ}, y ∈ D → t ≤ r → μ (T '' Metric.closedBall y t) =
      μ (Metric.closedBall y t) := fun {y t} hy ht => by
    have hsub : Metric.closedBall y t ⊆ D :=
      (Metric.closedBall_subset_closedBall ht).trans
        (IsUltrametricDist.closedBall_eq_of_mem hy).symm.subset
    simpa using (hf.mono_set hsub).measure_image_closedBall_eq_mul_of_isUltrametricDist
      (A := ContinuousLinearEquiv.refl F E) μ μ hc (J := 1) (by simp)
  have hball : ∀ y t, 0 < t → μ (T '' (Metric.closedBall y t ∩ D)) =
      μ (Metric.closedBall y t ∩ D) := by
    intro y t ht
    by_cases hy : y ∈ D
    · have hinter : Metric.closedBall y t ∩ D = Metric.closedBall y (min t r) := by
        simp only [D, IsUltrametricDist.closedBall_eq_of_mem hy]
        ext z; simp [Metric.mem_closedBall, le_min_iff]
      rw [hinter]; exact hball_sub hy (min_le_right t r)
    rcases IsUltrametricDist.closedBall_subset_trichotomy (x := y) (y := (0 : E)) (r := t) (s := r)
      with h | h | h
    · exact absurd (h (Metric.mem_closedBall_self ht.le)) hy
    · rw [Set.inter_eq_right.2 h]
      exact hball_sub (Metric.mem_closedBall_self hr.le) le_rfl
    · have hD : Metric.closedBall y t ∩ D = ∅ := h.inter_eq
      simp [hD]
  have : IsFiniteMeasure imgMeas := ⟨by
    rw [happly Set.univ, Set.univ_inter]
    exact ((isCompact_closedBall (0 : E) r).image_of_continuousOn hcont).measure_lt_top⟩
  have heq : imgMeas = μ.restrict D := by
    refine ext_of_generate_finite _
      (BorelSpace.measurable_eq.trans IsUltrametricDist.borel_eq_generateFrom_closedBall)
      IsUltrametricDist.isPiSystem_closedBall ?_ ?_
    · rintro _ ⟨y, t, ht, rfl⟩
      rw [happly, hball y t ht, Measure.restrict_apply measurableSet_closedBall]
    · rw [happly, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact hball_sub (Metric.mem_closedBall_self hr.le) le_rfl
  refine ⟨r, hr, fun S hS hSm => ?_⟩
  have himg : T '' S = D.domRestrict T '' (((↑) : D → E) ⁻¹' S) := by
    rw [Set.image_domRestrict, Set.inter_eq_left.2 hS]
  refine ⟨himg ▸ he.measurableSet_image.2 (hSm.preimage continuous_subtypeVal.measurable), ?_⟩
  have h := congrArg (· S) heq
  rw [happly, Set.inter_eq_left.2 hS, Measure.restrict_apply hSm, Set.inter_eq_left.2 hS] at h
  exact h

/-- Clause 3 of `IsOrbitMeasure` at the basepoint `X = E`, for any complement `C` of `ker ad E`. -/
private theorem regOrbitMeasure_chart_at_E (ψ : NontrivialAddChar F)
    (C : Submodule F ↥(sl2 : LieSubalgebra F (M2 F)))
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE))) :
    ∃ U ∈ 𝓝 (0 : M2 F), ∀ S : Set ↥C, MeasurableSet S →
      (∀ Y ∈ S, ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) ∈ U) →
      regOrbitMeasure ψ
          (Subtype.val ⁻¹' ((fun Y : ↥C =>
            orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)
              ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)) '' S)) =
        selfDualMeasure ((kirillovForm sl2 trForm sE).compl₁₂ C.subtype C.subtype) ψ S := by
  letI : MeasurableSpace F := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  letI := isTopologicalRing_of_moduleTopology F (M2 F)
  haveI := t2Space_of_moduleTopology F (M2 F)
  haveI := isModuleTopology_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  haveI := isTopologicalAddGroup_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  haveI : IsTopologicalAddGroup ↥C := IsInducing.subtypeVal.isTopologicalAddGroup C.subtype
  haveI : ContinuousSMul F ↥C :=
    IsInducing.subtypeVal.continuousSMul continuous_id (fun {c x} => C.subtype.map_smul c x)
  haveI : T2Space ↥C := IsEmbedding.subtypeVal.t2Space
  haveI : IsModuleTopology F ↥C := isModuleTopologyOfFiniteDimensional (𝕜 := F) (E := ↥C)
  have hsdF := isSelfDual_selfDualField (F := F) ψ
  set μF := selfDualField (F := F) ψ
  haveI : μF.IsAddHaarMeasure := hsdF.1
  set eC : (F × F) ≃ₗ[F] ↥C := complEquivProd hC
  have heC_cont : Continuous eC := IsModuleTopology.continuous_of_linearMap eC.toLinearMap
  have heC_symm_cont : Continuous eC.symm :=
    IsModuleTopology.continuous_of_linearMap eC.symm.toLinearMap
  have hsdC := selfDualMeasure_kirillov_E_compl ψ hC
  let jₗ : (F × F) →ₗ[F] M2 F :=
    (sl2 : LieSubalgebra F (M2 F)).incl.toLinearMap ∘ₗ C.subtype ∘ₗ eC.toLinearMap
  have hjc : Continuous jₗ := IsModuleTopology.continuous_of_linearMap jₗ
  let M : (F × F) → M2 F := fun p => orbitMap F (E : M2 F) (jₗ p)
  have hM0 : M 0 = E := by simp [M, orbitMap, expA_zero_eq_one]
  have hM00_0 : M 0 0 0 = 0 := by rw [hM0]; rfl
  have hM01_0 : M 0 0 1 = 1 := by rw [hM0]; rfl
  set L : (F × F) ≃L[F] (F × F) := chartLinearEquiv
  set Φ : F × F → F × F := fun p => (M p 0 0 * (M p 0 1)⁻¹, M p 0 1)
  obtain ⟨hd_M01, hd_Φ⟩ := hasStrictFDerivAt_orbitMap_E_coords hC
  change HasStrictFDerivAt (fun p : F × F => M p 0 1)
    ((2 : F) • ContinuousLinearMap.fst F F F) 0 at hd_M01
  change HasStrictFDerivAt Φ L.toContinuousLinearMap 0 at hd_Φ
  set T : F × F → F × F := fun p => L.symm (Φ p - ((0 : F), (1 : F)))
  have hd_T : HasStrictFDerivAt T (ContinuousLinearMap.id F (F × F)) 0 := by
    have h1 := L.symm.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : F × F)
      (hd_Φ.sub_const ((0 : F), (1 : F)))
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p; simp
  obtain ⟨r₁, hr₁, hT_meas⟩ :=
    exists_measure_image_eq_of_hasStrictFDerivAt_id (μF.prod μF) hd_T
  obtain ⟨Uinv, hUinv, hinv⟩ := expA_mul_expA_neg F (A := M2 F)
  have hM01_ne : ∀ᶠ p in 𝓝 (0 : F × F), M p 0 1 ≠ 0 :=
    hd_M01.continuousAt.eventually_ne (by rw [hM01_0]; exact one_ne_zero)
  have hUinv_pre : jₗ ⁻¹' Uinv ∈ 𝓝 (0 : F × F) :=
    hjc.continuousAt.preimage_mem_nhds (by simpa using hUinv)
  have hUinv_neg_pre : (fun p => -jₗ p) ⁻¹' Uinv ∈ 𝓝 (0 : F × F) :=
    hjc.neg.continuousAt.preimage_mem_nhds (by simpa using hUinv)
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem hM01_ne (inter_mem hUinv_pre hUinv_neg_pre))
      (Metric.closedBall_mem_nhds (0 : F × F) hr₁))
  set r : ℝ := min r₁ (r₂ / 2)
  have hr : 0 < r := lt_min hr₁ (half_pos hr₂)
  have hr_sub : ∀ p ∈ Metric.closedBall (0 : F × F) r,
      p ∈ Metric.closedBall (0 : F × F) r₁ ∧ M p 0 1 ≠ 0 ∧ jₗ p ∈ Uinv ∧ -jₗ p ∈ Uinv := by
    intro p hp
    have h1 : p ∈ Metric.closedBall (0 : F × F) r₁ :=
      Metric.closedBall_subset_closedBall (min_le_left _ _) hp
    have h2 : p ∈ Metric.ball (0 : F × F) r₂ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (mem_closedBall_zero_iff.mp hp).trans_lt
        ((min_le_right _ _).trans_lt (half_lt_self hr₂))
    obtain ⟨⟨hm01, huinv, hnuinv⟩, -⟩ := hr₂_sub h2
    exact ⟨h1, hm01, huinv, hnuinv⟩
  have hM_eq_param : ∀ p ∈ Metric.closedBall (0 : F × F) r,
      M p = (regOrbitParam (Φ p) : M2 F) := by
    intro p hp
    obtain ⟨-, hm01, huinv, hnuinv⟩ := hr_sub p hp
    set u : (M2 F)ˣ :=
      { val := expA F (jₗ p), inv := expA F (-jₗ p)
        val_inv := hinv _ huinv, inv_val := by simpa using hinv (-jₗ p) hnuinv }
    have hMu : M p = (u : M2 F) * E * (↑u⁻¹ : M2 F) := rfl
    have htr : (M p).trace = 0 := by rw [hMu, Matrix.trace_units_conj]; exact E_mem
    have hdet : (M p).det = 0 := by
      rw [hMu, Matrix.det_mul, Matrix.det_mul]
      have : (E : M2 F).det = 0 := by simp [E, Matrix.det_fin_two]
      rw [this, mul_zero, zero_mul]
    exact eq_regOrbitParam_of_trace_det_zero htr hdet hm01
  have hpre_ball : eC.symm ⁻¹' Metric.closedBall (0 : F × F) r ∈ 𝓝 (0 : ↥C) :=
    heC_symm_cont.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact Metric.closedBall_mem_nhds (0 : F × F) hr)
  have hind : Topology.IsInducing
      (fun Y : ↥C => ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hind.nhds_eq_comap, Filter.mem_comap] at hpre_ball
  obtain ⟨U, hU, hUsub⟩ := hpre_ball
  refine ⟨U, by simpa using hU, fun S hS hSU => ?_⟩
  set S' : Set (F × F) := eC ⁻¹' S
  have hS'_meas : MeasurableSet S' := hS.preimage heC_cont.measurable
  have hS'_sub : S' ⊆ Metric.closedBall (0 : F × F) r := fun p hp => by
    simpa using hUsub (hSU (eC p) hp)
  have hS'_sub1 : S' ⊆ Metric.closedBall (0 : F × F) r₁ :=
    hS'_sub.trans (Metric.closedBall_subset_closedBall (min_le_left _ _))
  have hΦ_eq : Φ '' S' = ((0 : F), (1 : F)) +ᵥ (L '' (T '' S')) := by
    ext q
    simp only [Set.mem_image, mem_leftAddCoset_iff, exists_exists_and_eq_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p, hp, ?_⟩
      simp only [T, L.apply_symm_apply]; abel
    · rintro ⟨p, hp, hq⟩
      refine ⟨p, hp, ?_⟩
      simp only [T, L.apply_symm_apply] at hq
      have h1 : Φ p = ((0 : F), (1 : F)) + (Φ p - ((0 : F), (1 : F))) := by abel
      rw [h1, hq]; abel
  have hL_meas : ∀ B : Set (F × F), MeasurableSet B →
      (μF.prod μF) (L '' B) = ENNReal.ofReal (absF (2 : F)) * (μF.prod μF) B := by
    intro B hB
    have hBimg : L '' B = L.symm ⁻¹' B :=
      congrFun (Set.image_eq_preimage_of_inverse L.left_inv L.right_inv) B
    rw [hBimg, ← Measure.map_apply L.symm.continuous.measurable hB,
      map_chartLinearEquiv_symm μF, smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal]
  have hT_res := hT_meas S' hS'_sub1 hS'_meas
  have hTS'_meas : MeasurableSet (T '' S') := hT_res.1
  have hLTS'_meas : MeasurableSet (L '' (T '' S')) :=
    L.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hTS'_meas
  have hΦS'_meas : MeasurableSet (Φ '' S') := by
    rw [hΦ_eq]; exact hLTS'_meas.const_vadd ((0 : F), (1 : F))
  obtain ⟨hpreA, hA_meas⟩ := regOrbitParam_preimage_and_measurableSet_orbitMap_E hC hΦS'_meas
    (fun p hp => hM_eq_param p (hS'_sub hp))
    (fun p hp => (hr_sub p (hS'_sub hp)).2.1)
  rw [regOrbitMeasure_eq, Measure.map_apply continuous_regOrbitParam.measurable hA_meas,
    hpreA, hΦ_eq, measure_vadd, hL_meas (T '' S') hTS'_meas, hT_res.2,
    hsdC, Measure.map_apply heC_cont.measurable hS, smul_apply, ENNReal.smul_def,
    smul_eq_mul, ENNReal.ofReal]

/-- Clause 3 of `IsOrbitMeasure` at any `X ∈ O_reg`, transported from `X = E` by `GL₂(F)`. -/
private theorem regOrbitMeasure_chart (ψ : NontrivialAddChar F)
    (X : ↥(sl2 : LieSubalgebra F (M2 F))) (hX : X ∈ nilOrbitSet (regOrbit (F := F)))
    (C : Submodule F ↥(sl2 : LieSubalgebra F (M2 F)))
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) X))) :
    ∃ U ∈ 𝓝 (0 : M2 F), ∀ S : Set ↥C, MeasurableSet S →
      (∀ Y ∈ S, ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) ∈ U) →
      regOrbitMeasure ψ
          (Subtype.val ⁻¹' ((fun Y : ↥C => orbitMap F (X : M2 F)
            ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)) '' S)) =
        selfDualMeasure ((kirillovForm sl2 trForm X).compl₁₂ C.subtype C.subtype) ψ S := by
  letI := isTopologicalRing_of_moduleTopology F (M2 F)
  haveI := t2Space_of_moduleTopology F (M2 F)
  haveI := isModuleTopology_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  haveI := isTopologicalAddGroup_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  -- Choose `g ∈ GL₂(F)` with `g X g⁻¹ = E`
  obtain ⟨hXn, hq⟩ := hX
  obtain ⟨g, -, hg⟩ := Quotient.exact hq
  have hgX : conjSL2 g X = sE := Subtype.ext hg
  let φ := conjSL2 g
  have hφ_lie : ∀ Y Z : ↥(sl2 : LieSubalgebra F (M2 F)), φ ⁅Y, Z⁆ = ⁅φ Y, φ Z⁆ := fun Y Z => by
    apply Subtype.ext
    change (g : M2 F) * ((Y : M2 F) * (Z : M2 F) - (Z : M2 F) * (Y : M2 F)) * (↑g⁻¹ : M2 F) =
      ((g : M2 F) * (Y : M2 F) * (↑g⁻¹ : M2 F)) * ((g : M2 F) * (Z : M2 F) * (↑g⁻¹ : M2 F)) -
      ((g : M2 F) * (Z : M2 F) * (↑g⁻¹ : M2 F)) * ((g : M2 F) * (Y : M2 F) * (↑g⁻¹ : M2 F))
    simp only [mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]
  let φLie : ↥(sl2 : LieSubalgebra F (M2 F)) ≃ₗ⁅F⁆ ↥(sl2 : LieSubalgebra F (M2 F)) :=
    { φ with map_lie' := fun {Y Z} => hφ_lie Y Z }
  have hker : LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE) =
      (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) X)).map
        (φ : ↥(sl2 : LieSubalgebra F (M2 F)) →ₗ[F] ↥(sl2 : LieSubalgebra F (M2 F))) := by
    rw [← hgX]
    exact LieAlgebra.ker_ad_lieEquiv φLie X
  set C' : Submodule F ↥(sl2 : LieSubalgebra F (M2 F)) :=
    C.map (φ : ↥(sl2 : LieSubalgebra F (M2 F)) →ₗ[F] ↥(sl2 : LieSubalgebra F (M2 F)))
  have hC' : IsCompl C' (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE)) := by
    rw [hker]
    exact Submodule.isCompl_map φ hC
  obtain ⟨U', hU', hchart'⟩ := regOrbitMeasure_chart_at_E ψ C' hC'
  have hconj_cont : Continuous (conjAd F g : M2 F → M2 F) :=
    (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨conjAd F g ⁻¹' U', hconj_cont.continuousAt.preimage_mem_nhds (by simpa using hU'),
    fun S hS hSU => ?_⟩
  let eCC' : ↥C ≃ₗ[F] ↥C' := φ.submoduleMap C
  haveI : IsTopologicalAddGroup ↥C := IsInducing.subtypeVal.isTopologicalAddGroup C.subtype
  haveI : ContinuousSMul F ↥C :=
    IsInducing.subtypeVal.continuousSMul continuous_id (fun {c x} => C.subtype.map_smul c x)
  haveI : T2Space ↥C := IsEmbedding.subtypeVal.t2Space
  haveI : IsModuleTopology F ↥C := isModuleTopologyOfFiniteDimensional (𝕜 := F) (E := ↥C)
  haveI : IsTopologicalAddGroup ↥C' := IsInducing.subtypeVal.isTopologicalAddGroup C'.subtype
  haveI : ContinuousSMul F ↥C' :=
    IsInducing.subtypeVal.continuousSMul continuous_id (fun {c x} => C'.subtype.map_smul c x)
  haveI : T2Space ↥C' := IsEmbedding.subtypeVal.t2Space
  haveI : IsModuleTopology F ↥C' := isModuleTopologyOfFiniteDimensional (𝕜 := F) (E := ↥C')
  have heCC'_cont : Continuous eCC' := IsModuleTopology.continuous_of_linearMap eCC'.toLinearMap
  have heCC'_symm_cont : Continuous eCC'.symm :=
    IsModuleTopology.continuous_of_linearMap eCC'.symm.toLinearMap
  set S' : Set ↥C' := eCC' '' S
  have hS'_meas : MeasurableSet S' := by
    rw [show S' = eCC' '' S from rfl, LinearEquiv.image_eq_preimage_symm]
    exact hS.preimage heCC'_symm_cont.measurable
  have hS'_U' : ∀ Y' ∈ S', ((Y' : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) ∈ U' := by
    rintro _ ⟨Y, hYS, rfl⟩
    exact hSU Y hYS
  -- Transport Kirillov form and self-dual measure via `eCC'`
  have hkir : ∀ Y Z : ↥C,
      ((kirillovForm sl2 trForm sE).compl₁₂ C'.subtype C'.subtype) (eCC' Y) (eCC' Z) =
        ((kirillovForm sl2 trForm X).compl₁₂ C.subtype C.subtype) Y Z := fun Y Z => by
    simp only [LinearMap.compl₁₂_apply, Submodule.coe_subtype, kirillovForm, LinearMap.compl₂_apply,
      LieAlgebra.ad_apply, restrictForm]
    change (((φ Y.1 : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) *
        ((⁅(sE : ↥(sl2 : LieSubalgebra F (M2 F))), φ Z.1⁆ :
          ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)).trace =
      (((Y.1 : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) *
        ((⁅X, Z.1⁆ : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)).trace
    rw [← hgX, ← hφ_lie X Z.1]
    change (((g : M2 F) * (Y.1 : M2 F) * (↑g⁻¹ : M2 F)) *
        ((g : M2 F) * ((⁅X, Z.1⁆ : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) *
          (↑g⁻¹ : M2 F))).trace = _
    have hmul : ((g : M2 F) * (Y.1 : M2 F) * (↑g⁻¹ : M2 F)) *
          ((g : M2 F) * ((⁅X, Z.1⁆ : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) * (↑g⁻¹ : M2 F)) =
        (g : M2 F) * ((Y.1 : M2 F) * ((⁅X, Z.1⁆ : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)) *
          (↑g⁻¹ : M2 F) := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [hmul, Matrix.trace_units_conj]
  have hsd_eq : selfDualMeasure ((kirillovForm sl2 trForm sE).compl₁₂ C'.subtype C'.subtype) ψ S' =
      selfDualMeasure ((kirillovForm sl2 trForm X).compl₁₂ C.subtype C.subtype) ψ S := by
    rw [selfDualMeasure_map eCC' heCC'_cont heCC'_symm_cont hkir ψ,
      Measure.map_apply heCC'_cont.measurable hS'_meas,
      Set.preimage_image_eq S eCC'.injective]
  -- Transport orbitMap image by `conjSL2 g`
  have hpre_eq : conjSL2 g ⁻¹'
      (Subtype.val ⁻¹' ((fun Y' : ↥C' => orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)
        ((Y' : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)) '' S')) =
      Subtype.val ⁻¹' ((fun Y : ↥C => orbitMap F (X : M2 F)
        ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)) '' S) := by
    ext Z
    simp only [Set.mem_preimage, Set.mem_image, S', exists_exists_and_eq_and]
    constructor
    · rintro ⟨Y, hYS, hYeq⟩
      refine ⟨Y, hYS, ?_⟩
      have horb : orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)
            ((eCC' Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) =
          (g : M2 F) * orbitMap F (X : M2 F) ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) *
            (↑g⁻¹ : M2 F) := by
        have hgE : (g : M2 F) * (X : M2 F) * (↑g⁻¹ : M2 F) =
            ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) := hg
        change expA F ((g : M2 F) * (Y : M2 F) * (↑g⁻¹ : M2 F)) *
            ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) *
            expA F (-((g : M2 F) * (Y : M2 F) * (↑g⁻¹ : M2 F))) = _
        have hneg : -((g : M2 F) * (Y : M2 F) * (↑g⁻¹ : M2 F)) =
            (g : M2 F) * (-(Y : M2 F)) * (↑g⁻¹ : M2 F) := by simp
        rw [hneg, expA_units_conj, expA_units_conj, ← hgE]
        simp only [orbitMap, mul_assoc, Units.inv_mul_cancel_left]
      rw [horb] at hYeq
      have h1 := congrArg (fun M => (↑g⁻¹ : M2 F) * M * (g : M2 F)) hYeq
      simpa [conjSL2, mul_assoc] using h1
    · rintro ⟨Y, hYS, hYeq⟩
      refine ⟨Y, hYS, ?_⟩
      have hgE : (g : M2 F) * (X : M2 F) * (↑g⁻¹ : M2 F) =
          ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) := hg
      change expA F ((g : M2 F) * (Y : M2 F) * (↑g⁻¹ : M2 F)) *
          ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) *
          expA F (-((g : M2 F) * (Y : M2 F) * (↑g⁻¹ : M2 F))) =
        (g : M2 F) * (Z : M2 F) * (↑g⁻¹ : M2 F)
      have hneg : -((g : M2 F) * (Y : M2 F) * (↑g⁻¹ : M2 F)) =
          (g : M2 F) * (-(Y : M2 F)) * (↑g⁻¹ : M2 F) := by simp
      rw [hneg, expA_units_conj, expA_units_conj, ← hgE, ← hYeq]
      simp only [orbitMap, mul_assoc, Units.inv_mul_cancel_left]
  have hinv_meas : regOrbitMeasure ψ
      (Subtype.val ⁻¹' ((fun Y : ↥C => orbitMap F (X : M2 F)
        ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)) '' S)) =
      regOrbitMeasure ψ
      (Subtype.val ⁻¹' ((fun Y' : ↥C' => orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)
        ((Y' : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)) '' S')) := by
    rw [← hpre_eq]
    let hme := (⟨(conjSL2 g).toEquiv, continuous_conjSL2 g,
      continuous_conjSL2 g⁻¹⟩ : ↥(sl2 : LieSubalgebra F (M2 F)) ≃ₜ
        ↥(sl2 : LieSubalgebra F (M2 F))).toMeasurableEquiv
    have hmap_apply := hme.map_apply
      (Subtype.val ⁻¹' ((fun Y' : ↥C' => orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)
        ((Y' : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)) '' S'))
      (μ := regOrbitMeasure ψ)
    change ((regOrbitMeasure ψ).map (conjSL2 g)) _ = regOrbitMeasure ψ (conjSL2 g ⁻¹' _)
      at hmap_apply
    rw [← hmap_apply, regOrbitMeasure_map_conjSL2 ψ g]
  rw [hinv_meas, hchart' S' hS'_meas hS'_U', hsd_eq]

end OrbitMeasureConstruction

/-- **`IsOrbitMeasure` is satisfiable on a nonzero regular orbit.** The `GL₂(F)`-invariant measure
on `O_reg ≅ GL₂(F)/N(F)`, normalized by the autodual measure for `ψ ∘ ω_E` on `𝔤/𝔤_E` (BP §1.6,
Thesis §2.4): constructed explicitly as the pushforward of `μ_F × μ_F` along
`(t, b) ↦ [[b t, b], [-b t², -b t]]`, where `μ_F` is the self-dual additive Haar measure on `F`. -/
theorem exists_isOrbitMeasure_regOrbit (ψ : NontrivialAddChar F) :
    ∃ μ, IsOrbitMeasure (GL2 F) sl2 trForm ψ regOrbit μ :=
  ⟨regOrbitMeasure ψ, regOrbitMeasure_compl_eq_zero ψ,
    fun g _ S hS => regOrbitMeasure_conj_invariant ψ g S hS,
    fun X hX C hC => regOrbitMeasure_chart ψ X hX C hC⟩

/-- **`orbitMeasure O_reg ≠ 0`**: the epsilon does not fall through to `0` on a nonzero regular
orbit. -/
theorem orbitMeasure_regOrbit_ne_zero (ψ : NontrivialAddChar F) :
    orbitMeasure (GL2 F) sl2 trForm ψ regOrbit ≠ 0 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl
    (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE))
  exact orbitMeasure_ne_zero (exists_isOrbitMeasure_regOrbit ψ) E_mem_regOrbit hC.symm
    (exists_isSelfDual_kirillov_E ψ C hC.symm)

section JHatComputation

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal Pointwise

/-! ### Step 2a: Uniqueness of the orbit measure on `O_reg` -/

/-- Every `IsOrbitMeasure` on `O_reg` agrees with `regOrbitMeasure ψ`, hence `orbitMeasure`
equals `regOrbitMeasure ψ`. -/
private theorem isOrbitMeasure_regOrbit_unique (ψ : NontrivialAddChar F)
    {μ ν : Measure ↥(sl2 : LieSubalgebra F (M2 F))}
    (hμ : IsOrbitMeasure (GL2 F) sl2 trForm ψ regOrbit μ)
    (hν : IsOrbitMeasure (GL2 F) sl2 trForm ψ regOrbit ν) : μ = ν := by
  letI := isTopologicalRing_of_moduleTopology F (M2 F)
  haveI := t2Space_of_moduleTopology F (M2 F)
  have hG : ∀ g ∈ (GL2 F : Subgroup (M2 F)ˣ), ∀ Y ∈ (sl2 : LieSubalgebra F (M2 F)),
      (g : M2 F) * Y * (↑g⁻¹ : M2 F) ∈ (sl2 : LieSubalgebra F (M2 F)) := fun g _ Y hY => by
    rw [mem_sl2, Matrix.trace_units_conj]; exact hY
  -- Exponential maps small elements of `M₂(F)` into `GL₂(F) = ⊤`
  have hexp_top : ∀ᶠ Y in 𝓝 (0 : M2 F), Y ∈ (⊤ : LieSubalgebra F (M2 F)) →
      ∃ g ∈ (GL2 F : Subgroup (M2 F)ˣ), (g : M2 F) = expA F Y := by
    obtain ⟨Uinv, hUinv, hinv⟩ := expA_mul_expA_neg F (A := M2 F)
    have hneg : (fun Y : M2 F => -Y) ⁻¹' Uinv ∈ 𝓝 (0 : M2 F) :=
      continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hUinv)
    filter_upwards [inter_mem hUinv hneg] with Y ⟨hY1, hY2⟩ _
    let u : (M2 F)ˣ :=
      { val := expA F Y
        inv := expA F (-Y)
        val_inv := hinv Y hY1
        inv_val := by simpa using hinv (-Y) hY2 }
    exact ⟨u, trivial, rfl⟩
  have hlog_top : ∀ᶠ Y in 𝓝 (0 : M2 F), ∀ g ∈ (GL2 F : Subgroup (M2 F)ˣ),
      (g : M2 F) = expA F Y → Y ∈ (⊤ : LieSubalgebra F (M2 F)) :=
    Filter.Eventually.of_forall fun _ _ _ _ => trivial
  refine IsOrbitMeasure.eq_of_eventually_conj_eq_orbitMap hG ?_ hμ hν
  intro X _ C hC U hU
  let Xtop : ↥(⊤ : LieSubalgebra F (M2 F)) := ⟨(X : M2 F), trivial⟩
  let ι : ↥(sl2 : LieSubalgebra F (M2 F)) →ₗ[F] ↥(⊤ : LieSubalgebra F (M2 F)) :=
    { toFun := fun Y => ⟨(Y : M2 F), trivial⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Ctop : Submodule F ↥(⊤ : LieSubalgebra F (M2 F)) := C.map ι
  have hCtop : IsCompl Ctop
      (LinearMap.ker (LieAlgebra.ad F ↥(⊤ : LieSubalgebra F (M2 F)) Xtop)) := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro W hW
      obtain ⟨⟨Y, hYC, rfl⟩, hWker⟩ := hW
      have hcomm : (X : M2 F) * (Y : M2 F) - (Y : M2 F) * (X : M2 F) = 0 := by
        have h := congrArg Subtype.val (LinearMap.mem_ker.mp hWker)
        simpa [Xtop, ι, LieAlgebra.ad_apply, Ring.lie_def] using h
      have hYker : Y ∈ LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) X) := by
        rw [LinearMap.mem_ker]
        exact Subtype.ext (by simpa [LieAlgebra.ad_apply, Ring.lie_def] using hcomm)
      have hY0 : Y = 0 := by
        have : Y ∈ C ⊓ LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) X) :=
          ⟨hYC, hYker⟩
        rwa [hC.inf_eq_bot, Submodule.mem_bot] at this
      exact Subtype.ext (by simp [ι, hY0])
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro W
      set t : F := (W : M2 F).trace * (2 : F)⁻¹
      have hW0_mem : (W : M2 F) - t • (1 : M2 F) ∈ (sl2 : LieSubalgebra F (M2 F)) := by
        rw [mem_sl2, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
        simp only [smul_eq_mul, t]
        have h2 : (2 : F) ≠ 0 := two_ne_zero
        field_simp [h2]
        ring
      let W0 : ↥(sl2 : LieSubalgebra F (M2 F)) := ⟨(W : M2 F) - t • (1 : M2 F), hW0_mem⟩
      have hW0_sup :
          W0 ∈ C ⊔ LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) X) := by
        rw [hC.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨c, hcC, k, hkK, hck⟩ := Submodule.mem_sup.mp hW0_sup
      have hc_mem : ι c ∈ Ctop := ⟨c, hcC, rfl⟩
      let ktop : ↥(⊤ : LieSubalgebra F (M2 F)) := ⟨(k : M2 F) + t • (1 : M2 F), trivial⟩
      have hk_mem : ktop ∈ LinearMap.ker (LieAlgebra.ad F ↥(⊤ : LieSubalgebra F (M2 F)) Xtop) := by
        rw [LinearMap.mem_ker]
        have hkcomm : (X : M2 F) * (k : M2 F) - (k : M2 F) * (X : M2 F) = 0 := by
          have h := congrArg Subtype.val (LinearMap.mem_ker.mp hkK)
          simpa [LieAlgebra.ad_apply, Ring.lie_def] using h
        apply Subtype.ext
        change (X : M2 F) * ((k : M2 F) + t • (1 : M2 F)) -
          ((k : M2 F) + t • (1 : M2 F)) * (X : M2 F) = 0
        rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
        calc ((X : M2 F) * (k : M2 F) + t • (X : M2 F)) -
              ((k : M2 F) * (X : M2 F) + t • (X : M2 F))
            = (X : M2 F) * (k : M2 F) - (k : M2 F) * (X : M2 F) := by abel
          _ = 0 := hkcomm
      have hW_eq : W = ι c + ktop := by
        apply Subtype.ext
        have hck' : (c : M2 F) + (k : M2 F) = (W : M2 F) - t • (1 : M2 F) :=
          congrArg Subtype.val hck
        change (W : M2 F) = (c : M2 F) + ((k : M2 F) + t • (1 : M2 F))
        rw [← add_assoc, hck', sub_add_cancel]
      rw [hW_eq]
      exact Submodule.add_mem_sup hc_mem hk_mem
  have hsurj_top := eventually_conj_eq_orbitMap F (H := (GL2 F : Subgroup (M2 F)ˣ))
    (𝔥 := (⊤ : LieSubalgebra F (M2 F))) hexp_top hlog_top Xtop Ctop hCtop hU
  filter_upwards [hsurj_top] with k hk
  obtain ⟨Ytop, hYU, hkeq⟩ := hk
  obtain ⟨Y, hYC, hYeq⟩ := Ytop.property
  have hYval : ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) =
      ((Ytop : ↥(⊤ : LieSubalgebra F (M2 F))) : M2 F) :=
    congrArg Subtype.val hYeq
  exact ⟨⟨Y, hYC⟩, by rwa [hYval], by rwa [hYval]⟩

private theorem orbitMeasure_regOrbit_eq (ψ : NontrivialAddChar F) :
    orbitMeasure (GL2 F) sl2 trForm ψ regOrbit = regOrbitMeasure ψ := by
  have hex := exists_isOrbitMeasure_regOrbit (F := F) ψ
  unfold orbitMeasure
  rw [dite_eq_left hex]
  exact isOrbitMeasure_regOrbit_unique ψ hex.choose_spec
    ⟨regOrbitMeasure_compl_eq_zero ψ,
      fun g _ S hS => regOrbitMeasure_conj_invariant ψ g S hS,
      fun X hX C hC => regOrbitMeasure_chart ψ X hX C hC⟩

/-! ### Step 2c: Identification of `selfDualHaar sl2 trForm ψ` -/

/-- Explicit linear equivalence `F × (F × F) ≃ₗ[F] 𝔰𝔩₂(F)`, `(x, (y, z)) ↦ !![x, y; z, -x]`. -/
private def eSL2 : (F × (F × F)) ≃ₗ[F] ↥(sl2 : LieSubalgebra F (M2 F)) where
  toFun p := ⟨!![p.1, p.2.1; p.2.2, -p.1], by rw [mem_sl2, Matrix.trace_fin_two]; simp⟩
  invFun X := ((X : M2 F) 0 0, ((X : M2 F) 0 1, (X : M2 F) 1 0))
  left_inv p := by ext <;> simp
  right_inv X := by
    apply Subtype.ext
    have htr : (X : M2 F) 0 0 + (X : M2 F) 1 1 = 0 := by
      have := X.property; rwa [mem_sl2, Matrix.trace_fin_two] at this
    have h11 : (X : M2 F) 1 1 = -(X : M2 F) 0 0 := eq_neg_of_add_eq_zero_right htr
    ext i j
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => exact h11.symm
  map_add' p q := by
    apply Subtype.ext
    ext i j
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => show -(p.1 + q.1) = -p.1 + -q.1; ring
  map_smul' c p := by
    apply Subtype.ext
    ext i j
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => simp

private theorem continuous_eSL2 : Continuous (eSL2 (F := F)) := by
  haveI := isModuleTopology_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  exact IsModuleTopology.continuous_of_linearMap eSL2.toLinearMap

private theorem continuous_eSL2_symm : Continuous (eSL2 (F := F)).symm := by
  haveI := isModuleTopology_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  exact IsModuleTopology.continuous_of_linearMap eSL2.symm.toLinearMap

private theorem restrictForm_eSL2 (u v : F × (F × F)) :
    restrictForm sl2 trForm (eSL2 u) (eSL2 v) = sl2ProdForm u v := by
  change (((eSL2 u : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) *
    ((eSL2 v : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)).trace = _
  simp [eSL2, sl2ProdForm_apply, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem eSL2_det (p : F × (F × F)) :
    ((eSL2 p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F).det = -(p.1 ^ 2 + p.2.1 * p.2.2) := by
  simp [eSL2, Matrix.det_fin_two]; ring

private theorem trForm_eSL2_regOrbitParam (p : F × (F × F)) (q : F × F) :
    restrictForm sl2 trForm (eSL2 p) (regOrbitParam q) =
      q.2 * (p.2.2 + 2 * p.1 * q.1 - p.2.1 * q.1 ^ 2) := by
  change (((eSL2 p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) *
    ((regOrbitParam q : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)).trace = _
  simp [eSL2, regOrbitParam, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem isSelfDual_selfDualHaar_sl2 (ψ : NontrivialAddChar F) :
    IsSelfDual (selfDualHaar sl2 trForm ψ) (restrictForm sl2 trForm) ψ := by
  letI : MeasurableSpace F := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI := isTopologicalAddGroup_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  haveI := isModuleTopology_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  have hsd := isSelfDual_sl2ProdForm (isSelfDual_selfDualField (F := F) ψ)
  have hsd_sl2 := hsd.map eSL2 continuous_eSL2 continuous_eSL2_symm restrictForm_eSL2
  have hex : ∃ μ, IsSelfDual μ (restrictForm sl2 trForm) ψ := ⟨_, hsd_sl2⟩
  unfold selfDualHaar selfDualMeasure
  rw [dite_eq_left hex]
  exact hex.choose_spec

private theorem selfDualHaar_sl2_eq [MeasurableSpace F] [BorelSpace F] (ψ : NontrivialAddChar F) :
    selfDualHaar sl2 trForm ψ =
      (Real.toNNReal (Real.sqrt (absF (2 : F))) •
        ((selfDualField ψ).prod ((selfDualField ψ).prod (selfDualField ψ)))).map eSL2 := by
  have hms : (‹MeasurableSpace F› : MeasurableSpace F) = borel F := ‹BorelSpace F›.measurable_eq
  subst hms
  letI : MeasurableSpace F := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI := isTopologicalAddGroup_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  haveI := isModuleTopology_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  have hsd := isSelfDual_sl2ProdForm (isSelfDual_selfDualField (F := F) ψ)
  have hsd_sl2 := hsd.map eSL2 continuous_eSL2 continuous_eSL2_symm restrictForm_eSL2
  exact isSelfDual_unique (isSelfDual_selfDualHaar_sl2 ψ) hsd_sl2

/-! ### Step 2d: The regular semisimple set of `𝔰𝔩₂(F)` -/

/-- An element `X ∈ 𝔰𝔩₂(F)` is regular semisimple iff `det X ≠ 0`. -/
private theorem isRegularSS_sl2_iff_det_ne_zero (X : ↥(sl2 : LieSubalgebra F (M2 F))) :
    IsRegularSS sl2 (X : M2 F) ↔ (X : M2 F).det ≠ 0 := by
  have htr : (X : M2 F) 0 0 + (X : M2 F) 1 1 = 0 := by
    have := X.property; rwa [mem_sl2, Matrix.trace_fin_two] at this
  have h11 : (X : M2 F) 1 1 = -(X : M2 F) 0 0 := eq_neg_of_add_eq_zero_right htr
  have hsq : (X : M2 F) * (X : M2 F) = (-(X : M2 F).det) • (1 : M2 F) := by
    ext i j
    match i, j with
    | 0, 0 =>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h11]; ring
    | 0, 1 =>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h11]; ring
    | 1, 0 =>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h11]; ring
    | 1, 1 =>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h11]; ring
  constructor
  · rintro ⟨hss, hab⟩ hdet
    rw [hdet, neg_zero, zero_smul] at hsq
    have hmul0 : LinearMap.mulLeft F (X : M2 F) = 0 := by
      have hcomp : LinearMap.mulLeft F (X : M2 F) * LinearMap.mulLeft F (X : M2 F) = 0 := by
        ext M
        simp [← mul_assoc, hsq]
      have hc := isCompl_ker_range_of_isSemisimple hss
      have hle : LinearMap.range (LinearMap.mulLeft F (X : M2 F)) ≤
          LinearMap.ker (LinearMap.mulLeft F (X : M2 F)) := by
        rintro _ ⟨M, rfl⟩
        rw [LinearMap.mem_ker]
        have := congrArg (fun f : Module.End F (M2 F) => f M) hcomp
        simpa [mul_apply_eq_comp] using this
      have htop : LinearMap.ker (LinearMap.mulLeft F (X : M2 F)) = ⊤ := by
        rw [← hc.sup_eq_top, sup_eq_left.mpr hle]
      apply LinearMap.ext
      intro M
      exact LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top)
    have hX0 : (X : M2 F) = 0 := by
      have := congrArg (fun f : Module.End F (M2 F) => f 1) hmul0
      simpa using this
    have hcomm := isLieAbelian_iff_forall_commute.mp hab
    have hEH : (E : M2 F) * H = H * E :=
      hcomm E (mem_lieCentralizer.mpr ⟨E_mem, by simp [hX0]⟩)
        H (mem_lieCentralizer.mpr ⟨H_mem, by simp [hX0]⟩)
    have h01 := congrFun (congrFun hEH 0) 1
    simp [E, H, Matrix.mul_apply, Fin.sum_univ_two] at h01
    have : (2 : F) = 0 := by linear_combination -h01
    exact two_ne_zero this
  · intro hdet
    set d : F := -(X : M2 F).det
    have hd : d ≠ 0 := neg_ne_zero.mpr hdet
    constructor
    · -- `X` is annihilated by the separable polynomial `T² - d`
      let p : Polynomial F := Polynomial.X ^ 2 - Polynomial.C d
      have hp_sep : p.Separable := by
        rw [Polynomial.Separable]
        refine ⟨-Polynomial.C d⁻¹, Polynomial.C ((2 : F) * d)⁻¹ * Polynomial.X, ?_⟩
        have hder : Polynomial.derivative p = Polynomial.C (2 : F) * Polynomial.X := by
          simp [p, map_ofNat]
          norm_num
        rw [hder]
        have h2d : (2 : F) * d ≠ 0 := mul_ne_zero two_ne_zero hd
        calc -Polynomial.C d⁻¹ * (Polynomial.X ^ 2 - Polynomial.C d) +
              Polynomial.C ((2 : F) * d)⁻¹ * Polynomial.X * (Polynomial.C (2 : F) * Polynomial.X)
            = Polynomial.C (d⁻¹ * d) +
              Polynomial.C (((2 : F) * d)⁻¹ * 2 - d⁻¹) * Polynomial.X ^ 2 := by
                simp only [map_mul, map_sub]; ring
          _ = 1 := by
                have h1 : d⁻¹ * d = 1 := inv_mul_cancel₀ hd
                have h2 : ((2 : F) * d)⁻¹ * (2 : F) - d⁻¹ = 0 := by
                  field_simp [two_ne_zero, hd]; ring
                rw [h1, h2, map_one, map_zero, zero_mul, add_zero]
      refine isSS_of_aeval_eq_zero hp_sep.squarefree ?_
      simp [p, pow_two, hsq, Algebra.algebraMap_eq_smul_one]
    · -- Every `Y ∈ lieCentralizer sl2 X` is a scalar multiple of `X`
      have hspan : ∀ Y ∈ lieCentralizer sl2 (X : M2 F), ∃ c : F, Y = c • (X : M2 F) := by
        intro Y hY
        obtain ⟨hYsl, hcomm⟩ := mem_lieCentralizer.mp hY
        have hY11 : Y 1 1 = -Y 0 0 :=
          eq_neg_of_add_eq_zero_right (by rwa [mem_sl2, Matrix.trace_fin_two] at hYsl)
        have h00 := congrFun (congrFun hcomm 0) 0
        have h01 := congrFun (congrFun hcomm 0) 1
        have h10 := congrFun (congrFun hcomm 1) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h11, hY11] at h00 h01 h10
        have heq01 : (X : M2 F) 0 0 * Y 0 1 = (X : M2 F) 0 1 * Y 0 0 := by
          have : (2 : F) * ((X : M2 F) 0 0 * Y 0 1 - (X : M2 F) 0 1 * Y 0 0) = 0 := by
            linear_combination h01
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left two_ne_zero)
        have heq10 : (X : M2 F) 1 0 * Y 0 0 = (X : M2 F) 0 0 * Y 1 0 := by
          have : (2 : F) * ((X : M2 F) 1 0 * Y 0 0 - (X : M2 F) 0 0 * Y 1 0) = 0 := by
            linear_combination h10
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left two_ne_zero)
        have heq00 : (X : M2 F) 0 1 * Y 1 0 = (X : M2 F) 1 0 * Y 0 1 := by
          linear_combination h00
        by_cases ha : (X : M2 F) 0 0 ≠ 0
        · refine ⟨Y 0 0 * ((X : M2 F) 0 0)⁻¹, ?_⟩
          ext i j
          match i, j with
          | 0, 0 => simp [Matrix.smul_apply, smul_eq_mul]; field_simp [ha]
          | 0, 1 =>
            simp only [Matrix.smul_apply, smul_eq_mul]
            calc Y 0 1 = ((X : M2 F) 0 0)⁻¹ * ((X : M2 F) 0 0 * Y 0 1) := by
                  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
              _ = ((X : M2 F) 0 0)⁻¹ * ((X : M2 F) 0 1 * Y 0 0) := by rw [heq01]
              _ = Y 0 0 * ((X : M2 F) 0 0)⁻¹ * (X : M2 F) 0 1 := by ring
          | 1, 0 =>
            simp only [Matrix.smul_apply, smul_eq_mul]
            calc Y 1 0 = ((X : M2 F) 0 0)⁻¹ * ((X : M2 F) 0 0 * Y 1 0) := by
                  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
              _ = ((X : M2 F) 0 0)⁻¹ * ((X : M2 F) 1 0 * Y 0 0) := by rw [← heq10]
              _ = Y 0 0 * ((X : M2 F) 0 0)⁻¹ * (X : M2 F) 1 0 := by ring
          | 1, 1 =>
            simp only [Matrix.smul_apply, smul_eq_mul, h11, hY11]
            field_simp [ha]
        · push Not at ha
          have hbc : (X : M2 F) 0 1 * (X : M2 F) 1 0 ≠ 0 := by
            rw [Matrix.det_fin_two, ha, zero_mul, zero_sub] at hdet
            exact neg_ne_zero.mp hdet
          have hb : (X : M2 F) 0 1 ≠ 0 := left_ne_zero_of_mul hbc
          have hY00 : Y 0 0 = 0 := by
            rw [ha, zero_mul] at heq01
            exact (mul_eq_zero.mp heq01.symm).resolve_left hb
          refine ⟨Y 0 1 * ((X : M2 F) 0 1)⁻¹, ?_⟩
          ext i j
          match i, j with
          | 0, 0 => simp [ha, hY00]
          | 0, 1 => simp [Matrix.smul_apply, smul_eq_mul]; field_simp [hb]
          | 1, 0 =>
            simp only [Matrix.smul_apply, smul_eq_mul]
            calc Y 1 0 = ((X : M2 F) 0 1)⁻¹ * ((X : M2 F) 0 1 * Y 1 0) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
              _ = ((X : M2 F) 0 1)⁻¹ * ((X : M2 F) 1 0 * Y 0 1) := by rw [heq00]
              _ = Y 0 1 * ((X : M2 F) 0 1)⁻¹ * (X : M2 F) 1 0 := by ring
          | 1, 1 => simp [h11, hY11, ha, hY00]
      rw [isLieAbelian_iff_forall_commute]
      intro Y₁ hY₁ Y₂ hY₂
      obtain ⟨c₁, rfl⟩ := hspan Y₁ hY₁
      obtain ⟨c₂, rfl⟩ := hspan Y₂ hY₂
      simp [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]

private theorem isOpen_regularSet_sl2 :
    IsOpen {X : ↥(sl2 : LieSubalgebra F (M2 F)) | IsRegularSS sl2 (X : M2 F)} := by
  have heq : {X : ↥(sl2 : LieSubalgebra F (M2 F)) | IsRegularSS sl2 (X : M2 F)} =
      {X : ↥(sl2 : LieSubalgebra F (M2 F)) | (X : M2 F).det ≠ 0} := by
    ext X; exact isRegularSS_sl2_iff_det_ne_zero X
  rw [heq]
  exact isClosed_singleton.isOpen_compl.preimage continuous_subtypeVal.matrix_det

/-! ### Step 2e: Explicit `ĵ` representative `jReg` and verification of `IsJHat` -/

/-- Key Tonelli finiteness bound on a compact box `B = closedBall 0 R`:
`∫⁻ t, ∫⁻ x ∈ B, ∫⁻ y ∈ B, 1_B(y t² - 2 x t) dy dx dt < ∞`. -/
private theorem lintegral_quadratic_box_lt_top [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] {R : ℝ} (_hR : 0 < R) :
    ∫⁻ t : F, (∫⁻ x in Metric.closedBall (0 : F) R,
      ∫⁻ y in Metric.closedBall (0 : F) R,
        (Metric.closedBall (0 : F) R).indicator (1 : F → ℝ≥0∞)
          (y * t ^ 2 - 2 * x * t) ∂μF ∂μF) ∂μF < ∞ := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  set B : Set F := Metric.closedBall (0 : F) R
  set B1 : Set F := Metric.closedBall (0 : F) 1
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hB1_meas : MeasurableSet B1 := isClosed_closedBall.measurableSet
  have hB_fin : μF B < ∞ := (isCompact_closedBall (0 : F) R).measure_lt_top
  have hB1_fin : μF B1 < ∞ := (isCompact_closedBall (0 : F) 1).measure_lt_top
  set G : F → ℝ≥0∞ := fun t =>
    ∫⁻ x in B, ∫⁻ y in B, B.indicator (1 : F → ℝ≥0∞) (y * t ^ 2 - 2 * x * t) ∂μF ∂μF
  have hsplit : ∫⁻ t : F, G t ∂μF = (∫⁻ t in B1, G t ∂μF) + ∫⁻ t in B1ᶜ, G t ∂μF := by
    rw [← lintegral_add_compl G hB1_meas]
  rw [hsplit]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · -- Region `‖t‖ ≤ 1`: trivial bound by `μF B * μF B * μF B1`
    have hle : ∀ t : F, G t ≤ μF B * μF B := fun t => by
      calc G t ≤ ∫⁻ _ in B, (∫⁻ _ in B, (1 : ℝ≥0∞) ∂μF) ∂μF := by
            refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun x _ => ?_)
            refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun y _ => ?_)
            by_cases h : y * t ^ 2 - 2 * x * t ∈ B <;> simp [h]
        _ = μF B * μF B := by simp [setLIntegral_const, mul_comm]
    calc ∫⁻ t in B1, G t ∂μF ≤ ∫⁻ _ in B1, (μF B * μF B) ∂μF :=
          setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun t _ => hle t)
      _ = μF B * μF B * μF B1 := by rw [setLIntegral_const]
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hB_fin hB_fin) hB1_fin
  · -- Region `‖t‖ > 1`: for each `t ≠ 0` and `x`, the `y`-slice has measure `≤ |t|⁻² μF B`
    have hle_out : ∀ t ∈ B1ᶜ, G t ≤ ENNReal.ofReal (absF t ^ 2)⁻¹ * (μF B * μF B) := by
      intro t ht
      have ht_gt : 1 < ‖t‖ := by
        simpa [B1, Set.mem_compl_iff, mem_closedBall_zero_iff] using ht
      have ht0 : t ≠ 0 := norm_ne_zero_iff.mp (lt_trans zero_lt_one ht_gt).ne'
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
      have hinner : ∀ x : F,
          ∫⁻ y in B, B.indicator (1 : F → ℝ≥0∞) (y * t ^ 2 - 2 * x * t) ∂μF ≤
            ENNReal.ofReal (absF t ^ 2)⁻¹ * μF B := fun x => by
        calc ∫⁻ y in B, B.indicator (1 : F → ℝ≥0∞) (y * t ^ 2 - 2 * x * t) ∂μF
            ≤ ∫⁻ y : F, B.indicator (1 : F → ℝ≥0∞) (y * t ^ 2 - 2 * x * t) ∂μF :=
              setLIntegral_le_lintegral _ _
          _ = μF ((fun y : F => y * t ^ 2 - 2 * x * t) ⁻¹' B) := by
              rw [← lintegral_indicator_one
                (hB_meas.preimage
                  (by fun_prop : Continuous fun y : F => y * t ^ 2 - 2 * x * t).measurable)]
              refine lintegral_congr fun y => ?_
              by_cases hy : y * t ^ 2 - 2 * x * t ∈ B <;> simp [hy]
          _ = μF ((2 * x * t⁻¹) +ᵥ ((t ^ 2)⁻¹ • B)) := by
              congr 1
              ext y
              simp only [Set.mem_preimage, mem_leftAddCoset_iff, Set.mem_smul_set, smul_eq_mul]
              constructor
              · intro hy
                refine ⟨y * t ^ 2 - 2 * x * t, hy, ?_⟩
                field_simp [ht0]; ring
              · rintro ⟨b, hb, hby⟩
                have : y * t ^ 2 - 2 * x * t = b := by
                  have := congrArg (fun z : F => z * t ^ 2) hby
                  field_simp [ht0] at this
                  linear_combination -this
                rwa [this]
          _ = ENNReal.ofReal (absF t ^ 2)⁻¹ * μF B := by
              rw [measure_vadd, absF_haar μF (inv_ne_zero ht2), absF_inv, absF_pow]
      calc G t ≤ ∫⁻ _ in B, (ENNReal.ofReal (absF t ^ 2)⁻¹ * μF B) ∂μF :=
            setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun x _ => hinner x)
        _ = ENNReal.ofReal (absF t ^ 2)⁻¹ * (μF B * μF B) := by
            rw [setLIntegral_const, mul_assoc]
    have hinv_int : ∫⁻ t in B1ᶜ, ENNReal.ofReal (absF t ^ 2)⁻¹ ∂μF ≤ μF B1 :=
      lintegral_inv_absF_sq_compl_unitBall_le μF
    have hm_abs : Measurable (fun t : F => ENNReal.ofReal (absF t ^ 2)⁻¹) :=
      ((continuous_absF.measurable.pow_const 2).inv).ennreal_ofReal
    calc ∫⁻ t in B1ᶜ, G t ∂μF
        ≤ ∫⁻ t in B1ᶜ, ENNReal.ofReal (absF t ^ 2)⁻¹ * (μF B * μF B) ∂μF :=
          setLIntegral_mono_ae (hm_abs.mul_const _).aemeasurable
            (Filter.Eventually.of_forall hle_out)
      _ = (∫⁻ t in B1ᶜ, ENNReal.ofReal (absF t ^ 2)⁻¹ ∂μF) * (μF B * μF B) :=
          lintegral_mul_const (μF B * μF B) hm_abs
      _ ≤ μF B1 * (μF B * μF B) := by gcongr
      _ < ∞ := ENNReal.mul_lt_top hB1_fin (ENNReal.mul_lt_top hB_fin hB_fin)

/-- Explicit representative `ĵ(O_reg, X)` on `𝔰𝔩₂(F)`:
`2 / (|2|_F √|-det X|_F)` if `-det X ∈ (Fˣ)²`, and `0` otherwise. -/
private def jReg (X : ↥(sl2 : LieSubalgebra F (M2 F))) : ℂ :=
  ((sqDensity (-(X : M2 F).det) : ℝ) : ℂ)

/-- Clause (i) of `IsJHat`: `jReg` is continuous on the regular semisimple set of `𝔰𝔩₂(F)`. -/
private theorem continuousOn_jReg :
    ContinuousOn (jReg (F := F))
      {X : ↥(sl2 : LieSubalgebra F (M2 F)) | IsRegularSS sl2 (X : M2 F)} := by
  have hdet_cont : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => -(X : M2 F).det) :=
    continuous_subtypeVal.matrix_det.neg
  have hmaps : Set.MapsTo (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => -(X : M2 F).det)
      {X : ↥(sl2 : LieSubalgebra F (M2 F)) | IsRegularSS sl2 (X : M2 F)} {w : F | w ≠ 0} :=
    fun X hX => neg_ne_zero.mpr ((isRegularSS_sl2_iff_det_ne_zero X).mp hX)
  exact Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_sqDensity.comp hdet_cont.continuousOn hmaps)

/-- Integrability of `jReg ∘ eSL2` on any compact box `B × (B × B)` in `F × (F × F)`. -/
private theorem integrableOn_jReg_box [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun p : F × (F × F) => jReg (eSL2 p))
      (Metric.closedBall (0 : F) R ×ˢ (Metric.closedBall (0 : F) R ×ˢ Metric.closedBall (0 : F) R))
      (μF.prod (μF.prod μF)) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  set B : Set F := Metric.closedBall (0 : F) R
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hj_meas : Measurable (fun p : F × (F × F) => jReg (eSL2 p)) := by
    have hdet_eq : ∀ p : F × (F × F), -(eSL2 p : M2 F).det = p.1 ^ 2 + p.2.1 * p.2.2 := fun p => by
      rw [eSL2_det, neg_neg]
    have hcont_poly : Continuous (fun p : F × (F × F) => p.1 ^ 2 + p.2.1 * p.2.2) := by fun_prop
    show Measurable (fun p : F × (F × F) => ((sqDensity (-(eSL2 p : M2 F).det) : ℝ) : ℂ))
    simp_rw [hdet_eq]
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_sqDensity.comp hcont_poly.measurable)
  refine ⟨hj_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  -- Evaluate the `lintegral` via Tonelli + `lintegral_comp_sq` + `lintegral_quadratic_box_lt_top`
  have hnorm_eq : ∀ p : F × (F × F),
      ‖jReg (eSL2 p)‖ₑ = ENNReal.ofReal (sqDensity (p.1 ^ 2 + p.2.1 * p.2.2)) := fun p => by
    simp only [jReg, eSL2_det, neg_neg]
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sqDensity_nonneg _)]
  have hmeas_int : Measurable (fun p : F × (F × F) =>
      ENNReal.ofReal (sqDensity (p.1 ^ 2 + p.2.1 * p.2.2))) :=
    (measurable_sqDensity.comp (by fun_prop : Continuous fun p : F × (F × F) =>
      p.1 ^ 2 + p.2.1 * p.2.2).measurable).ennreal_ofReal
  have hset_eq : ∫⁻ p in B ×ˢ (B ×ˢ B), ‖jReg (eSL2 p)‖ₑ ∂(μF.prod (μF.prod μF)) =
      ∫⁻ x in B, ∫⁻ y in B, ∫⁻ z in B,
        ENNReal.ofReal (sqDensity (x ^ 2 + y * z)) ∂μF ∂μF ∂μF := by
    rw [setLIntegral_congr_fun (hB_meas.prod (hB_meas.prod hB_meas)) fun p _ => hnorm_eq p]
    rw [← Measure.prod_restrict, ← Measure.prod_restrict,
      lintegral_prod _ hmeas_int.aemeasurable]
    refine setLIntegral_congr_fun hB_meas fun x _ => ?_
    rw [lintegral_prod (fun p : F × F => ENNReal.ofReal (sqDensity (x ^ 2 + p.1 * p.2)))
      (hmeas_int.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  rw [hset_eq]
  -- For fixed `x` and `y ≠ 0`, rewrite the `z`-integral as a `t`-integral via `lintegral_comp_sq`
  have hslice : ∀ x y : F, y ≠ 0 →
      ∫⁻ z in B, ENNReal.ofReal (sqDensity (x ^ 2 + y * z)) ∂μF =
        ∫⁻ t : F, B.indicator (1 : F → ℝ≥0∞) (y * t ^ 2 - 2 * x * t) ∂μF := by
    intro x y hy
    have h1 : ∫⁻ z in B, ENNReal.ofReal (sqDensity (x ^ 2 + y * z)) ∂μF =
        ∫⁻ z : F,
          ENNReal.ofReal (sqDensity (x ^ 2 + y * z)) * B.indicator (1 : F → ℝ≥0∞) z ∂μF := by
      rw [← lintegral_indicator hB_meas]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ B <;> simp [hz]
    -- Change of variables `w = x² + y z`, i.e., `z = (w - x²) y⁻¹`
    have h2 : ∫⁻ z : F,
          ENNReal.ofReal (sqDensity (x ^ 2 + y * z)) * B.indicator (1 : F → ℝ≥0∞) z ∂μF =
        ENNReal.ofReal (absF y)⁻¹ *
          ∫⁻ w : F,
            ENNReal.ofReal (sqDensity w) * B.indicator (1 : F → ℝ≥0∞) ((w - x ^ 2) * y⁻¹) ∂μF := by
      set g : F → ℝ≥0∞ := fun w =>
        ENNReal.ofReal (sqDensity w) * B.indicator (1 : F → ℝ≥0∞) ((w - x ^ 2) * y⁻¹)
      have hg_meas : Measurable g :=
        measurable_sqDensity.ennreal_ofReal.mul
          ((measurable_one.indicator hB_meas).comp
            ((continuous_id.sub continuous_const).mul continuous_const).measurable)
      have hmap := lintegral_map (μ := μF) (f := fun u : F => g (x ^ 2 + u))
        (hg_meas.comp (continuous_const.add continuous_id).measurable)
        (continuous_const_smul y).measurable
      rw [map_addHaar_smul_absF μF hy, Module.finrank_self, pow_one,
        lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
        show (Real.toNNReal (absF y)⁻¹ : ℝ≥0∞) = ENNReal.ofReal (absF y)⁻¹ from rfl,
        lintegral_add_left_eq_self g (x ^ 2)] at hmap
      calc ∫⁻ z : F, ENNReal.ofReal (sqDensity (x ^ 2 + y * z)) * B.indicator (1 : F → ℝ≥0∞) z ∂μF
          = ∫⁻ z : F, g (x ^ 2 + y • z) ∂μF := by
            refine lintegral_congr fun z => ?_
            simp only [g, smul_eq_mul]
            congr 2
            field_simp [hy]; ring
        _ = ENNReal.ofReal (absF y)⁻¹ * ∫⁻ w : F, g w ∂μF := hmap.symm
    -- Apply `lintegral_comp_sq` to turn `w` into `s²`
    have h3 : ∫⁻ w : F,
          ENNReal.ofReal (sqDensity w) * B.indicator (1 : F → ℝ≥0∞) ((w - x ^ 2) * y⁻¹) ∂μF =
        ∫⁻ s : F, B.indicator (1 : F → ℝ≥0∞) ((s ^ 2 - x ^ 2) * y⁻¹) ∂μF :=
      (lintegral_comp_sq μF (g := fun w => B.indicator (1 : F → ℝ≥0∞) ((w - x ^ 2) * y⁻¹))
        ((measurable_one.indicator hB_meas).comp
          ((continuous_id.sub continuous_const).mul continuous_const).measurable)).symm
    -- Change of variables `s = y t - x`
    have h4 : ENNReal.ofReal (absF y)⁻¹ *
        ∫⁻ s : F, B.indicator (1 : F → ℝ≥0∞) ((s ^ 2 - x ^ 2) * y⁻¹) ∂μF =
        ∫⁻ t : F, B.indicator (1 : F → ℝ≥0∞) (y * t ^ 2 - 2 * x * t) ∂μF := by
      set k : F → ℝ≥0∞ := fun s => B.indicator (1 : F → ℝ≥0∞) ((s ^ 2 - x ^ 2) * y⁻¹)
      have hk_meas : Measurable k :=
        (measurable_one.indicator hB_meas).comp
          (((continuous_pow 2).sub continuous_const).mul continuous_const).measurable
      have hmap := lintegral_map (μ := μF) (f := fun u : F => k (u - x))
        (hk_meas.comp (continuous_id.sub continuous_const).measurable)
        (continuous_const_smul y).measurable
      rw [map_addHaar_smul_absF μF hy, Module.finrank_self, pow_one,
        lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
        show (Real.toNNReal (absF y)⁻¹ : ℝ≥0∞) = ENNReal.ofReal (absF y)⁻¹ from rfl,
        lintegral_sub_right_eq_self k x] at hmap
      rw [hmap]
      refine lintegral_congr fun t => ?_
      simp only [k, smul_eq_mul]
      congr 1
      field_simp [hy]; ring
    rw [h1, h2, h3, h4]
  have hne0 : ∀ᵐ y ∂(μF.restrict B), y ≠ 0 := by
    rw [ae_iff]
    refine le_antisymm ?_ bot_le
    calc (μF.restrict B) {y | ¬ y ≠ 0} ≤ μF {y | ¬ y ≠ 0} := Measure.restrict_apply_le _ _
      _ = 0 := by simp [measure_singleton 0]
  have hxy : ∀ x : F,
      ∫⁻ y in B, ∫⁻ z in B, ENNReal.ofReal (sqDensity (x ^ 2 + y * z)) ∂μF ∂μF =
        ∫⁻ y in B, ∫⁻ t : F, B.indicator (1 : F → ℝ≥0∞) (y * t ^ 2 - 2 * x * t) ∂μF ∂μF :=
    fun x => lintegral_congr_ae (hne0.mono fun y hy => hslice x y hy)
  simp_rw [hxy]
  -- Swap `∫⁻ t` out past `∫⁻ y` and `∫⁻ x` using Tonelli
  have hmeas_txy : Measurable (fun p : (F × F) × F =>
      B.indicator (1 : F → ℝ≥0∞) (p.1.2 * p.2 ^ 2 - 2 * p.1.1 * p.2)) :=
    (measurable_one.indicator hB_meas).comp
      (by fun_prop : Continuous fun p : (F × F) × F =>
        p.1.2 * p.2 ^ 2 - 2 * p.1.1 * p.2).measurable
  have hton : ∫⁻ x in B, ∫⁻ y in B, ∫⁻ t : F,
        B.indicator (1 : F → ℝ≥0∞) (y * t ^ 2 - 2 * x * t) ∂μF ∂μF ∂μF =
      ∫⁻ t : F, ∫⁻ x in B, ∫⁻ y in B,
        B.indicator (1 : F → ℝ≥0∞) (y * t ^ 2 - 2 * x * t) ∂μF ∂μF ∂μF := by
    have hL : ∫⁻ x in B, ∫⁻ y in B, ∫⁻ t : F,
          B.indicator (1 : F → ℝ≥0∞) (y * t ^ 2 - 2 * x * t) ∂μF ∂μF ∂μF =
        ∫⁻ p : F × F in B ×ˢ B, ∫⁻ t : F,
          B.indicator (1 : F → ℝ≥0∞) (p.2 * t ^ 2 - 2 * p.1 * t) ∂μF ∂(μF.prod μF) := by
      rw [← Measure.prod_restrict,
        lintegral_prod _ hmeas_txy.lintegral_prod_right'.aemeasurable]
    have hR : ∫⁻ t : F, ∫⁻ x in B, ∫⁻ y in B,
          B.indicator (1 : F → ℝ≥0∞) (y * t ^ 2 - 2 * x * t) ∂μF ∂μF ∂μF =
        ∫⁻ t : F, ∫⁻ p : F × F in B ×ˢ B,
          B.indicator (1 : F → ℝ≥0∞) (p.2 * t ^ 2 - 2 * p.1 * t) ∂(μF.prod μF) ∂μF := by
      refine lintegral_congr fun t => ?_
      rw [← Measure.prod_restrict,
        lintegral_prod (fun p : F × F => B.indicator (1 : F → ℝ≥0∞) (p.2 * t ^ 2 - 2 * p.1 * t))
          (hmeas_txy.comp (measurable_id.prodMk measurable_const)).aemeasurable]
    rw [hL, hR]
    exact lintegral_lintegral_swap hmeas_txy.aemeasurable
  rw [hton]
  exact lintegral_quadratic_box_lt_top μF hR

/-- Clause (ii) of `IsJHat`: `jReg` is locally integrable for `selfDualHaar sl2 trForm ψ`. -/
private theorem locallyIntegrable_jReg (ψ : NontrivialAddChar F) :
    LocallyIntegrable (jReg (F := F)) (selfDualHaar sl2 trForm ψ) := by
  letI : MeasurableSpace F := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology (sl2 : LieSubalgebra F (M2 F))
  haveI := t2Space_of_moduleTopology F (M2 F)
  haveI := isModuleTopology_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  haveI := isTopologicalAddGroup_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  have hsd := isSelfDual_selfDualField (F := F) ψ
  set μF := selfDualField (F := F) ψ
  haveI : μF.IsAddHaarMeasure := hsd.1
  let h : (F × (F × F)) ≃ₜ ↥(sl2 : LieSubalgebra F (M2 F)) :=
    ⟨eSL2.toEquiv, continuous_eSL2, continuous_eSL2_symm⟩
  rw [selfDualHaar_sl2_eq ψ, locallyIntegrable_iff]
  intro K hK
  have hK' : IsCompact (h ⁻¹' K) := h.isCompact_preimage.mpr hK
  obtain ⟨R, hRsub⟩ := hK'.isBounded.subset_closedBall (0 : F × (F × F))
  set R' : ℝ := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub_box : h ⁻¹' K ⊆
      Metric.closedBall (0 : F) R' ×ˢ
        (Metric.closedBall (0 : F) R' ×ˢ Metric.closedBall (0 : F) R') := by
    intro p hp
    have hnorm : ‖p‖ ≤ R' :=
      (mem_closedBall_zero_iff.mp (hRsub hp)).trans (le_max_left R 1)
    have h1 : ‖p.1‖ ≤ R' := (norm_fst_le p).trans hnorm
    have h2 : ‖p.2‖ ≤ R' := (norm_snd_le p).trans hnorm
    exact ⟨mem_closedBall_zero_iff.mpr h1,
      mem_closedBall_zero_iff.mpr ((norm_fst_le p.2).trans h2),
      mem_closedBall_zero_iff.mpr ((norm_snd_le p.2).trans h2)⟩
  have hint_box : IntegrableOn (fun p : F × (F × F) => jReg (eSL2 p)) (h ⁻¹' K)
      (Real.toNNReal (Real.sqrt (absF (2 : F))) • (μF.prod (μF.prod μF))) := by
    have h1 := (integrableOn_jReg_box μF hR').mono_set hsub_box
    rw [IntegrableOn, Measure.restrict_smul]
    exact h1.smul_measure ENNReal.coe_ne_top
  rw [IntegrableOn] at hint_box ⊢
  have hme : MeasurableEmbedding (eSL2 : F × (F × F) → ↥(sl2 : LieSubalgebra F (M2 F))) :=
    h.measurableEmbedding
  have hres :
      ((Real.toNNReal (Real.sqrt (absF (2 : F))) •
        (μF.prod (μF.prod μF))).map eSL2).restrict K =
      ((Real.toNNReal (Real.sqrt (absF (2 : F))) •
        (μF.prod (μF.prod μF))).restrict (h ⁻¹' K)).map eSL2 := by
    ext A hA
    rw [Measure.restrict_apply hA,
      Measure.map_apply hme.measurable (hA.inter hK.isClosed.measurableSet),
      Measure.map_apply hme.measurable hA, Measure.restrict_apply (hme.measurable hA)]
    rfl
  rw [hres]
  exact hme.integrable_map_iff.mpr hint_box

/-- `trForm` restricted to `𝔰𝔩₂` is nondegenerate. -/
private theorem restrictForm_sl2_nondegenerate :
    (restrictForm (sl2 : LieSubalgebra F (M2 F)) (trForm (F := F))).Nondegenerate := by
  refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
  · have h0 : sl2ProdForm (eSL2.symm X) = 0 := by
      apply LinearMap.ext; intro v
      have := hX (eSL2 v)
      rw [← LinearEquiv.apply_symm_apply eSL2 X, restrictForm_eSL2] at this
      exact this
    have hsymm0 : eSL2.symm X = 0 := by
      have h1 : sl2ProdForm (eSL2.symm X) (1, (0, 0)) = 0 := by rw [h0]; rfl
      have h2 : sl2ProdForm (eSL2.symm X) (0, (0, 1)) = 0 := by rw [h0]; rfl
      have h3 : sl2ProdForm (eSL2.symm X) (0, (1, 0)) = 0 := by rw [h0]; rfl
      simp only [sl2ProdForm_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3
      ext
      · exact (mul_eq_zero.mp h1).resolve_left two_ne_zero
      · exact h2
      · exact h3
    exact eSL2.symm.injective (hsymm0.trans (map_zero _).symm)
  · have hsymm0 : eSL2.symm Y = 0 := by
      have h1 := hY (eSL2 (1, (0, 0)))
      have h2 := hY (eSL2 (0, (0, 1)))
      have h3 := hY (eSL2 (0, (1, 0)))
      rw [← LinearEquiv.apply_symm_apply eSL2 Y, restrictForm_eSL2] at h1 h2 h3
      simp only [sl2ProdForm_apply, mul_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2 h3
      ext
      · exact (mul_eq_zero.mp h1).resolve_left two_ne_zero
      · exact h2
      · exact h3
    exact eSL2.symm.injective (hsymm0.trans (map_zero _).symm)

/-- The parameter-space region `{(t, b) : ‖b‖ ≤ R ∧ ‖b t²‖ ≤ R}` has finite product Haar measure. -/
private theorem prod_measure_regOrbit_region_lt_top [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] (R : ℝ) :
    (μF.prod μF) {p : F × F | ‖p.2‖ ≤ R ∧ ‖p.2 * p.1 ^ 2‖ ≤ R} < ∞ := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  set SR : Set (F × F) := {p : F × F | ‖p.2‖ ≤ R ∧ ‖p.2 * p.1 ^ 2‖ ≤ R}
  have hSR_meas : MeasurableSet SR :=
    (isClosed_le (continuous_snd.norm) continuous_const).measurableSet.inter
      (isClosed_le (continuous_snd.mul (continuous_fst.pow 2)).norm continuous_const).measurableSet
  set B : Set F := Metric.closedBall (0 : F) R
  set B1 : Set F := Metric.closedBall (0 : F) 1
  have hB_fin : μF B < ∞ := (isCompact_closedBall (0 : F) R).measure_lt_top
  have hB1_fin : μF B1 < ∞ := (isCompact_closedBall (0 : F) 1).measure_lt_top
  have hB1_meas : MeasurableSet B1 := isClosed_closedBall.measurableSet
  rw [← lintegral_indicator_one hSR_meas,
    lintegral_prod _ (measurable_one.indicator hSR_meas).aemeasurable,
    ← lintegral_add_compl _ hB1_meas]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · calc ∫⁻ t in B1, ∫⁻ b : F, SR.indicator (1 : F × F → ℝ≥0∞) (t, b) ∂μF ∂μF
        ≤ ∫⁻ _ in B1, μF B ∂μF := by
          refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun t _ => ?_)
          calc ∫⁻ b : F, SR.indicator (1 : F × F → ℝ≥0∞) (t, b) ∂μF
              ≤ ∫⁻ b : F, B.indicator (1 : F → ℝ≥0∞) b ∂μF := by
                refine lintegral_mono fun b => ?_
                by_cases h : (t, b) ∈ SR
                · have hb : b ∈ B := mem_closedBall_zero_iff.mpr h.1
                  simp [h, hb]
                · simp [h]
            _ = μF B := lintegral_indicator_one isClosed_closedBall.measurableSet
      _ = μF B * μF B1 := by rw [setLIntegral_const]
      _ < ∞ := ENNReal.mul_lt_top hB_fin hB1_fin
  · have hle_out : ∀ t ∈ B1ᶜ,
        ∫⁻ b : F, SR.indicator (1 : F × F → ℝ≥0∞) (t, b) ∂μF ≤
          ENNReal.ofReal (absF t ^ 2)⁻¹ * μF B := by
      intro t ht
      have ht_gt : 1 < ‖t‖ := by simpa [B1, Set.mem_compl_iff, mem_closedBall_zero_iff] using ht
      have ht0 : t ≠ 0 := norm_ne_zero_iff.mp (lt_trans zero_lt_one ht_gt).ne'
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
      calc ∫⁻ b : F, SR.indicator (1 : F × F → ℝ≥0∞) (t, b) ∂μF
          ≤ ∫⁻ b : F, ((t ^ 2)⁻¹ • B).indicator (1 : F → ℝ≥0∞) b ∂μF := by
            refine lintegral_mono fun b => ?_
            by_cases h : (t, b) ∈ SR
            · have hb : b ∈ (t ^ 2)⁻¹ • B := by
                refine ⟨b * t ^ 2, mem_closedBall_zero_iff.mpr h.2, ?_⟩
                simp only [smul_eq_mul]; field_simp [ht0]
              simp [h, hb]
            · simp [h]
        _ = μF ((t ^ 2)⁻¹ • B) :=
            lintegral_indicator_one ((isClosed_closedBall.smul₀ _).measurableSet)
        _ = ENNReal.ofReal (absF t ^ 2)⁻¹ * μF B := by
            rw [absF_haar μF (inv_ne_zero ht2), absF_inv, absF_pow]
    have hinv_int : ∫⁻ t in B1ᶜ, ENNReal.ofReal (absF t ^ 2)⁻¹ ∂μF ≤ μF B1 :=
      lintegral_inv_absF_sq_compl_unitBall_le μF
    have hm_abs : Measurable (fun t : F => ENNReal.ofReal (absF t ^ 2)⁻¹) :=
      ((continuous_absF.measurable.pow_const 2).inv).ennreal_ofReal
    calc ∫⁻ t in B1ᶜ, ∫⁻ b : F, SR.indicator (1 : F × F → ℝ≥0∞) (t, b) ∂μF ∂μF
        ≤ ∫⁻ t in B1ᶜ, ENNReal.ofReal (absF t ^ 2)⁻¹ * μF B ∂μF :=
          setLIntegral_mono_ae (hm_abs.mul_const _).aemeasurable
            (Filter.Eventually.of_forall hle_out)
      _ = (∫⁻ t in B1ᶜ, ENNReal.ofReal (absF t ^ 2)⁻¹ ∂μF) * μF B :=
          lintegral_mul_const (μF B) hm_abs
      _ ≤ μF B1 * μF B := by gcongr
      _ < ∞ := ENNReal.mul_lt_top hB1_fin hB_fin

/-- `f̂ ∘ regOrbitParam` is integrable on `(F × F, μ_F × μ_F)` for any test function `f`
on `𝔰𝔩₂`. -/
private theorem integrable_fourierLie_comp_regOrbitParam [MeasurableSpace F] [BorelSpace F]
    (ψ : NontrivialAddChar F) {f : ↥(sl2 : LieSubalgebra F (M2 F)) → ℂ} (hf : IsTestFn f) :
    Integrable (fun p : F × F => fourierLie sl2 trForm ψ f (regOrbitParam p))
      ((selfDualField ψ).prod (selfDualField ψ)) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology (sl2 : LieSubalgebra F (M2 F))
  haveI := t2Space_of_moduleTopology F (M2 F)
  haveI := isModuleTopology_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  haveI := isTopologicalAddGroup_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  have hsd := isSelfDual_selfDualField (F := F) ψ
  set μF := selfDualField (F := F) ψ
  haveI : μF.IsAddHaarMeasure := hsd.1
  have hsd_sl2 := isSelfDual_selfDualHaar_sl2 (F := F) ψ
  haveI : (selfDualHaar sl2 trForm ψ).IsAddHaarMeasure := hsd_sl2.1
  have hnd := restrictForm_sl2_nondegenerate (F := F)
  set fhat : ↥(sl2 : LieSubalgebra F (M2 F)) → ℂ := fourierLie sl2 trForm ψ f
  have hfhat_cont : Continuous fhat :=
    continuous_fourierWRT (μ := selfDualHaar sl2 trForm ψ) (restrictForm sl2 trForm) ψ hf
  have hfhat_cs : HasCompactSupport fhat :=
    hasCompactSupport_fourierWRT (μ := selfDualHaar sl2 trForm ψ) hnd ψ hf
  obtain ⟨M, hM⟩ := hfhat_cont.bounded_above_of_compact_support hfhat_cs
  set M' : ℝ := max M 0
  have hK : IsCompact (tsupport fhat) := hfhat_cs.isCompact
  have h01_cont : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => ‖(X : M2 F) 0 1‖) := by
    have hval : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => (X : M2 F)) :=
      continuous_subtypeVal
    exact ((continuous_apply 1).comp ((continuous_apply 0).comp hval)).norm
  have h10_cont : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => ‖(X : M2 F) 1 0‖) := by
    have hval : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => (X : M2 F)) :=
      continuous_subtypeVal
    exact ((continuous_apply 0).comp ((continuous_apply 1).comp hval)).norm
  obtain ⟨R₁, hR₁⟩ := (hK.image h01_cont).isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨R₂, hR₂⟩ := (hK.image h10_cont).isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max (max R₁ R₂) 1
  set SR : Set (F × F) := {p : F × F | ‖p.2‖ ≤ R ∧ ‖p.2 * p.1 ^ 2‖ ≤ R}
  have hSR_meas : MeasurableSet SR :=
    (isClosed_le (continuous_snd.norm) continuous_const).measurableSet.inter
      (isClosed_le (continuous_snd.mul (continuous_fst.pow 2)).norm continuous_const).measurableSet
  have hsupp_sub : Function.support (fun p : F × F => fhat (regOrbitParam p)) ⊆ SR := by
    intro p hp
    have hmem : regOrbitParam p ∈ tsupport fhat := subset_tsupport fhat hp
    have h1 : ‖((regOrbitParam p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 0 1‖ ≤ R₁ := by
      have := hR₁ ⟨regOrbitParam p, hmem, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this
    have h2 : ‖((regOrbitParam p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 1 0‖ ≤ R₂ := by
      have := hR₂ ⟨regOrbitParam p, hmem, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this
    rw [regOrbitParam_apply_01] at h1
    rw [regOrbitParam_apply_10, norm_neg] at h2
    exact ⟨h1.trans ((le_max_left R₁ R₂).trans (le_max_left _ _)),
      h2.trans ((le_max_right R₁ R₂).trans (le_max_left _ _))⟩
  have hSR_fin : (μF.prod μF) SR < ∞ := prod_measure_regOrbit_region_lt_top μF R
  refine ⟨(hfhat_cont.comp continuous_regOrbitParam).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ p : F × F, ‖fhat (regOrbitParam p)‖ₑ ∂(μF.prod μF)
      ≤ ∫⁻ p : F × F, SR.indicator (fun _ => ENNReal.ofReal M') p ∂(μF.prod μF) := by
        refine lintegral_mono fun p => ?_
        by_cases hp : p ∈ SR
        · rw [Set.indicator_of_mem hp, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((hM (regOrbitParam p)).trans (le_max_left M 0))
        · have hf0 : fhat (regOrbitParam p) = 0 := by
            by_contra hne
            exact hp (hsupp_sub hne)
          simp [hp, hf0]
    _ = ENNReal.ofReal M' * (μF.prod μF) SR := by
        rw [lintegral_indicator hSR_meas, setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSR_fin

/-- Step 2 of `integral_fourierLie_regOrbitMeasure`: unwrap `fourierLie` at `regOrbitParam (t, b)`
in `eSL2`-coordinates and split off the inner `z`-integral. -/
private theorem fourierLie_regOrbitParam_eq [MeasurableSpace F] [BorelSpace F]
    (ψ : NontrivialAddChar F) {f : ↥(sl2 : LieSubalgebra F (M2 F)) → ℂ} (hf : IsTestFn f)
    (t b : F) :
    fourierLie sl2 trForm ψ f (regOrbitParam (t, b)) =
      ((Real.sqrt (absF (2 : F)) : ℝ) : ℂ) *
        ∫ p : F × F,
          (∫ z : F, (f ∘ eSL2) (p.1, (p.2, z)) *
            (ψ (b * (z + 2 * p.1 * t - p.2 * t ^ 2)) : ℂ) ∂(selfDualField ψ))
        ∂((selfDualField ψ).prod (selfDualField ψ)) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology (sl2 : LieSubalgebra F (M2 F))
  haveI := t2Space_of_moduleTopology F (M2 F)
  haveI := isModuleTopology_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  haveI := isTopologicalAddGroup_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  have hsdF := isSelfDual_selfDualField (F := F) ψ
  set μF := selfDualField (F := F) ψ
  haveI : μF.IsAddHaarMeasure := hsdF.1
  let h : (F × (F × F)) ≃ₜ ↥(sl2 : LieSubalgebra F (M2 F)) :=
    ⟨eSL2.toEquiv, continuous_eSL2, continuous_eSL2_symm⟩
  let em : (F × (F × F)) ≃ᵐ ↥(sl2 : LieSubalgebra F (M2 F)) := h.toMeasurableEquiv
  have hem : (em : F × (F × F) → ↥(sl2 : LieSubalgebra F (M2 F))) = eSL2 := rfl
  set f₀ : F × (F × F) → ℂ := f ∘ eSL2
  have hf₀ : IsTestFn f₀ := ⟨hf.1.comp_continuous continuous_eSL2, hf.2.comp_homeomorph h⟩
  have hf₀_cont : Continuous f₀ := hf₀.1.continuous
  unfold fourierLie fourierWRT
  rw [selfDualHaar_sl2_eq ψ, ← hem, integral_map_equiv em]
  simp only [hem, trForm_eSL2_regOrbitParam]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    Complex.real_smul]
  congr 1
  have hswap : ∫ p : F × (F × F),
        f₀ p * (ψ (b * (p.2.2 + 2 * p.1 * t - p.2.1 * t ^ 2)) : ℂ) ∂(μF.prod (μF.prod μF)) =
      ∫ q : (F × F) × F,
        f₀ (q.1.1, (q.1.2, q.2)) * (ψ (b * (q.2 + 2 * q.1.1 * t - q.1.2 * t ^ 2)) : ℂ)
        ∂((μF.prod μF).prod μF) := by
    rw [← Measure.prodAssoc_prod,
      integral_map_equiv (MeasurableEquiv.prodAssoc (α := F) (β := F) (γ := F))]
    rfl
  change ∫ p : F × (F × F),
    f₀ p * (ψ (b * (p.2.2 + 2 * p.1 * t - p.2.1 * t ^ 2)) : ℂ) ∂(μF.prod (μF.prod μF)) = _
  rw [hswap]
  have hint_q : Integrable (fun q : (F × F) × F =>
      f₀ (q.1.1, (q.1.2, q.2)) * (ψ (b * (q.2 + 2 * q.1.1 * t - q.1.2 * t ^ 2)) : ℂ))
      ((μF.prod μF).prod μF) := by
    have hcont_q : Continuous (fun q : (F × F) × F =>
        f₀ (q.1.1, (q.1.2, q.2)) * (ψ (b * (q.2 + 2 * q.1.1 * t - q.1.2 * t ^ 2)) : ℂ)) :=
      (hf₀_cont.comp (by fun_prop)).mul (ψ.continuous_val.comp (by fun_prop))
    have hcs_q : HasCompactSupport (fun q : (F × F) × F =>
        f₀ (q.1.1, (q.1.2, q.2)) * (ψ (b * (q.2 + 2 * q.1.1 * t - q.1.2 * t ^ 2)) : ℂ)) :=
      (hf₀.2.comp_homeomorph (Homeomorph.prodAssoc F F F)).mul_right
    exact hcont_q.integrable_of_hasCompactSupport hcs_q
  rw [integral_prod _ hint_q]

/-- Cutoff lemma for the inner `z`-Fourier integral: if `f₀` is `z`-invariant on `‖h‖ < δ`,
then the inner `z`-integral vanishes whenever `‖b‖ > ‖a₀‖ / (δ / 2) + 1`. -/
private theorem inner_z_fourier_vanishes_outside [MeasurableSpace F] [BorelSpace F]
    (ψ : NontrivialAddChar F) {f₀ : F × (F × F) → ℂ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hf₀_per : ∀ h : F, ‖h‖ < δ → ∀ x y z : F, f₀ (x, (y, z + h)) = f₀ (x, (y, z)))
    {a₀ : F} (ha₀ : ψ a₀ ≠ 1) (t x y b : F)
    (hb : b ∉ Metric.closedBall (0 : F) (‖a₀‖ / (δ / 2) + 1)) :
    ∫ z : F, f₀ (x, (y, z)) * (ψ (b * (z + 2 * x * t - y * t ^ 2)) : ℂ)
      ∂(selfDualField ψ) = 0 := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hsdF := isSelfDual_selfDualField (F := F) ψ
  set μF := selfDualField (F := F) ψ
  haveI : μF.IsAddHaarMeasure := hsdF.1
  set Rb : ℝ := ‖a₀‖ / (δ / 2) + 1
  have hRb_pos : 0 < Rb := by positivity
  have hb_gt : Rb < ‖b‖ := by simpa [Rb, mem_closedBall_zero_iff] using hb
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (lt_trans hRb_pos hb_gt).ne'
  set h₀ : F := a₀ * b⁻¹
  have hh₀_lt : ‖h₀‖ < δ := by
    rw [norm_mul, norm_inv]
    have hpos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
    have h1 : ‖a₀‖ / (δ / 2) < ‖b‖ := lt_of_le_of_lt (by simp only [Rb]; linarith) hb_gt
    have h2 : ‖a₀‖ < ‖b‖ * (δ / 2) := (div_lt_iff₀ (half_pos hδ_pos)).mp h1
    calc ‖a₀‖ * ‖b‖⁻¹ < (‖b‖ * (δ / 2)) * ‖b‖⁻¹ :=
          mul_lt_mul_of_pos_right h2 (inv_pos.mpr hpos)
      _ = δ / 2 := by field_simp [hpos.ne']
      _ < δ := half_lt_self hδ_pos
  set I := ∫ z : F, f₀ (x, (y, z)) * (ψ (b * (z + 2 * x * t - y * t ^ 2)) : ℂ) ∂μF
  have hshift : I = (ψ (b * h₀) : ℂ) * I := by
    calc I
        = ∫ z : F, f₀ (x, (y, z + h₀)) *
            (ψ (b * ((z + h₀) + 2 * x * t - y * t ^ 2)) : ℂ) ∂μF :=
          (integral_add_right_eq_self
            (fun z : F => f₀ (x, (y, z)) * (ψ (b * (z + 2 * x * t - y * t ^ 2)) : ℂ)) h₀).symm
      _ = ∫ z : F, (ψ (b * h₀) : ℂ) *
            (f₀ (x, (y, z)) * (ψ (b * (z + 2 * x * t - y * t ^ 2)) : ℂ)) ∂μF := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [hf₀_per h₀ hh₀_lt x y z]
          have harg : b * ((z + h₀) + 2 * x * t - y * t ^ 2) =
              b * h₀ + b * (z + 2 * x * t - y * t ^ 2) := by ring
          rw [harg, NontrivialAddChar.map_add]
          ring
      _ = (ψ (b * h₀) : ℂ) * I := integral_const_mul _ _
  have hψ_ne : (ψ (b * h₀) : ℂ) ≠ 1 := by
    have hbh : b * h₀ = a₀ := by simp only [h₀]; field_simp [hb0]
    rw [hbh]
    exact ha₀
  have hmul0 : (1 - (ψ (b * h₀) : ℂ)) * I = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hψ_ne.symm)

/-- Step 3 of `integral_fourierLie_regOrbitMeasure`: for fixed `t`, swap `∫ b` with `∫ (x, y)`
and apply 1D Fourier inversion in `(b, z)`. -/
private theorem integral_b_inner_z_fourier [MeasurableSpace F] [BorelSpace F]
    (ψ : NontrivialAddChar F) {f₀ : F × (F × F) → ℂ} (hf₀ : IsTestFn f₀)
    {R M' : ℝ} (hM : ∀ p, ‖f₀ p‖ ≤ M')
    (hf₀_zero : ∀ x y z : F,
      ¬ (x ∈ Metric.closedBall (0 : F) R ∧ y ∈ Metric.closedBall (0 : F) R ∧
        z ∈ Metric.closedBall (0 : F) R) → f₀ (x, (y, z)) = 0)
    (t : F) :
    ∫ b : F, (∫ p : F × F,
        (∫ z : F, f₀ (p.1, (p.2, z)) * (ψ (b * (z + 2 * p.1 * t - p.2 * t ^ 2)) : ℂ)
          ∂(selfDualField ψ))
        ∂((selfDualField ψ).prod (selfDualField ψ))) ∂(selfDualField ψ) =
      ∫ p : F × F, f₀ (p.1, (p.2, p.2 * t ^ 2 - 2 * p.1 * t))
        ∂((selfDualField ψ).prod (selfDualField ψ)) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hsdF := isSelfDual_selfDualField (F := F) ψ
  set μF := selfDualField (F := F) ψ
  haveI : μF.IsAddHaarMeasure := hsdF.1
  have hf₀_cont : Continuous f₀ := hf₀.1.continuous
  set B : Set F := Metric.closedBall (0 : F) R
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hB_fin : μF B < ∞ := (isCompact_closedBall (0 : F) R).measure_lt_top
  have hstab_open := TauCeti.isOpen_addRightTranslationStabilizer_of_hasCompactSupport hf₀.1 hf₀.2
  have hstab_nhds : ((TauCeti.addRightTranslationStabilizer f₀ : AddSubgroup (F × (F × F))) :
      Set (F × (F × F))) ∈ 𝓝 (0 : F × (F × F)) :=
    hstab_open.mem_nhds (zero_mem _)
  have hinj_z : Continuous (fun h : F => ((0 : F), ((0 : F), h))) := by fun_prop
  have hz_nhds : (fun h : F => ((0 : F), ((0 : F), h))) ⁻¹'
      ((TauCeti.addRightTranslationStabilizer f₀ : AddSubgroup (F × (F × F))) :
        Set (F × (F × F))) ∈ 𝓝 (0 : F) :=
    hinj_z.continuousAt.preimage_mem_nhds hstab_nhds
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hz_nhds
  have hf₀_per : ∀ h : F, ‖h‖ < δ → ∀ x y z : F, f₀ (x, (y, z + h)) = f₀ (x, (y, z)) := by
    intro h hh x y z
    have hmem : ((0 : F), ((0 : F), h)) ∈ TauCeti.addRightTranslationStabilizer f₀ :=
      hδ_sub (by simpa [Metric.mem_ball, dist_zero_right] using hh)
    simpa using TauCeti.mem_addRightTranslationStabilizer.mp hmem (x, (y, z))
  have ⟨a₀, ha₀⟩ : ∃ a₀ : F, ψ a₀ ≠ 1 := by
    by_contra h; push Not at h; exact ψ.ne_one (by ext x; exact h x)
  set Bb : Set F := Metric.closedBall (0 : F) (‖a₀‖ / (δ / 2) + 1)
  have hBb_meas : MeasurableSet Bb := isClosed_closedBall.measurableSet
  have hBb_fin : μF Bb < ∞ := (isCompact_closedBall (0 : F) _).measure_lt_top
  set Iz : F → F → F → ℂ := fun x y b =>
    ∫ z : F, f₀ (x, (y, z)) * (ψ (b * (z + 2 * x * t - y * t ^ 2)) : ℂ) ∂μF
  have hIz_zero_xy : ∀ x y b : F, ¬ (x ∈ B ∧ y ∈ B) → Iz x y b = 0 := by
    intro x y b hnot
    have h0 : (fun z : F => f₀ (x, (y, z)) * (ψ (b * (z + 2 * x * t - y * t ^ 2)) : ℂ)) =
        fun _ => 0 := by
      funext z; rw [hf₀_zero x y z (fun h => hnot ⟨h.1, h.2.1⟩), zero_mul]
    show ∫ z : F, f₀ (x, (y, z)) * (ψ (b * (z + 2 * x * t - y * t ^ 2)) : ℂ) ∂μF = 0
    rw [h0, integral_zero]
  have hIz_bound : ∀ x y b : F, ‖Iz x y b‖ ≤ M' * (μF B).toReal := by
    intro x y b
    calc ‖Iz x y b‖
        ≤ ∫ z : F, ‖f₀ (x, (y, z)) * (ψ (b * (z + 2 * x * t - y * t ^ 2)) : ℂ)‖ ∂μF :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z : F, B.indicator (fun _ => M') z ∂μF := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            ((integrable_indicator_iff hB_meas).mpr (integrableOn_const hB_fin.ne)) ?_
          filter_upwards with z
          rw [norm_mul, NontrivialAddChar.norm_apply, mul_one]
          by_cases hz : z ∈ B
          · rw [Set.indicator_of_mem hz]; exact hM (x, (y, z))
          · rw [Set.indicator_of_notMem hz, hf₀_zero x y z (fun h => hz h.2.2), norm_zero]
      _ = M' * (μF B).toReal := by
          rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_comm, Measure.real]
  have hsm_all : StronglyMeasurable (fun q : (F × (F × F)) × F =>
      f₀ (q.1.2.1, (q.1.2.2, q.2)) *
        (ψ (q.1.1 * (q.2 + 2 * q.1.2.1 * t - q.1.2.2 * t ^ 2)) : ℂ)) :=
    ((hf₀_cont.comp (by fun_prop)).mul (ψ.continuous_val.comp (by fun_prop))).stronglyMeasurable
  have hint_Iz : Integrable (fun q : F × (F × F) => Iz q.2.1 q.2.2 q.1)
      (μF.prod (μF.prod μF)) := by
    refine ⟨hsm_all.integral_prod_right'.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    set box : Set (F × (F × F)) := Bb ×ˢ (B ×ˢ B)
    have hbox_meas : MeasurableSet box := hBb_meas.prod (hB_meas.prod hB_meas)
    have hbox_fin : (μF.prod (μF.prod μF)) box < ∞ := by
      rw [Measure.prod_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top hBb_fin (ENNReal.mul_lt_top hB_fin hB_fin)
    calc ∫⁻ q : F × (F × F), ‖Iz q.2.1 q.2.2 q.1‖ₑ ∂(μF.prod (μF.prod μF))
        ≤ ∫⁻ q : F × (F × F), box.indicator (fun _ => ENNReal.ofReal (M' * (μF B).toReal)) q
            ∂(μF.prod (μF.prod μF)) := by
          refine lintegral_mono fun ⟨b, x, y⟩ => ?_
          by_cases hq : (b, (x, y)) ∈ box
          · rw [Set.indicator_of_mem hq, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hIz_bound x y b)
          · have h0 : Iz x y b = 0 := by
              by_cases hb : b ∈ Bb
              · exact hIz_zero_xy x y b (fun hxy => hq ⟨hb, hxy.1, hxy.2⟩)
              · exact inner_z_fourier_vanishes_outside ψ hδ_pos hf₀_per ha₀ t x y b hb
            simp [hq, h0]
      _ = ENNReal.ofReal (M' * (μF B).toReal) * (μF.prod (μF.prod μF)) box := by
          rw [lintegral_indicator hbox_meas, setLIntegral_const]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbox_fin
  rw [integral_integral_swap hint_Iz]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨x, y⟩ => ?_)
  set g : F → ℂ := fun z => f₀ (x, (y, z))
  have hg_test : IsTestFn g := by
    have hinj : Continuous (fun z : F => (x, (y, z))) := by fun_prop
    refine ⟨hf₀.1.comp_continuous hinj, HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : F) R) fun z hz => ?_⟩
    by_contra hnot
    exact hz (hf₀_zero x y z (fun h => hnot h.2.2))
  have hinv1 := hsdF.2 g hg_test (y * t ^ 2 - 2 * x * t)
  have hIz_eq_four : ∀ b : F, Iz x y b =
      fourierWRT μF (LinearMap.mul F F) ψ g b *
        (ψ (-((LinearMap.mul F F) (y * t ^ 2 - 2 * x * t) b)) : ℂ) := fun b => by
    unfold fourierWRT
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [g, LinearMap.mul_apply']
    rw [mul_assoc (f₀ (x, (y, z))), ← NontrivialAddChar.map_add]
    congr 2; ring
  change ∫ b : F, Iz x y b ∂μF = _
  simp_rw [hIz_eq_four]
  exact hinv1

/-- Step 4 of `integral_fourierLie_regOrbitMeasure`:
integrability of `(t, (x, y)) ↦ f₀(x, (y, y t² - 2 x t))`. -/
private theorem integrable_testFn_quadratic_slice [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure]
    {f₀ : F × (F × F) → ℂ} (hf₀_cont : Continuous f₀)
    {R M' : ℝ} (hR : 0 < R) (hM : ∀ p, ‖f₀ p‖ ≤ M')
    (hf₀_zero : ∀ x y z : F,
      ¬ (x ∈ Metric.closedBall (0 : F) R ∧ y ∈ Metric.closedBall (0 : F) R ∧
        z ∈ Metric.closedBall (0 : F) R) → f₀ (x, (y, z)) = 0) :
    Integrable
      (fun q : F × (F × F) => f₀ (q.2.1, (q.2.2, q.2.2 * q.1 ^ 2 - 2 * q.2.1 * q.1)))
      (μF.prod (μF.prod μF)) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  set B : Set F := Metric.closedBall (0 : F) R
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hcont_txy : Continuous
      (fun q : F × (F × F) => f₀ (q.2.1, (q.2.2, q.2.2 * q.1 ^ 2 - 2 * q.2.1 * q.1))) :=
    hf₀_cont.comp (by fun_prop)
  refine ⟨hcont_txy.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  set ind3 : F × (F × F) → ℝ≥0∞ := fun q =>
    B.indicator (1 : F → ℝ≥0∞) q.2.1 *
      (B.indicator (1 : F → ℝ≥0∞) q.2.2 *
        B.indicator (1 : F → ℝ≥0∞) (q.2.2 * q.1 ^ 2 - 2 * q.2.1 * q.1))
  have hmeas_ind : Measurable ind3 := by
    refine ((measurable_one.indicator hB_meas).comp (measurable_fst.comp measurable_snd)).mul
      (((measurable_one.indicator hB_meas).comp (measurable_snd.comp measurable_snd)).mul
        ((measurable_one.indicator hB_meas).comp
          (by fun_prop : Continuous fun q : F × (F × F) =>
            q.2.2 * q.1 ^ 2 - 2 * q.2.1 * q.1).measurable))
  calc ∫⁻ q : F × (F × F), ‖f₀ (q.2.1, (q.2.2, q.2.2 * q.1 ^ 2 - 2 * q.2.1 * q.1))‖ₑ
        ∂(μF.prod (μF.prod μF))
      ≤ ∫⁻ q : F × (F × F), ENNReal.ofReal M' * ind3 q ∂(μF.prod (μF.prod μF)) := by
        refine lintegral_mono fun ⟨t, x, y⟩ => ?_
        by_cases hmem : x ∈ B ∧ y ∈ B ∧ y * t ^ 2 - 2 * x * t ∈ B
        · simp only [ind3, Set.indicator_of_mem hmem.1, Set.indicator_of_mem hmem.2.1,
            Set.indicator_of_mem hmem.2.2, Pi.one_apply, mul_one, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hM _)
        · rw [hf₀_zero x y (y * t ^ 2 - 2 * x * t) hmem, eNorm_zero]
          exact bot_le
    _ = ENNReal.ofReal M' * ∫⁻ q : F × (F × F), ind3 q ∂(μF.prod (μF.prod μF)) :=
        lintegral_const_mul _ hmeas_ind
    _ = ENNReal.ofReal M' * ∫⁻ t : F, (∫⁻ x in B, ∫⁻ y in B,
          B.indicator (1 : F → ℝ≥0∞) (y * t ^ 2 - 2 * x * t) ∂μF ∂μF) ∂μF := by
        congr 1
        rw [lintegral_prod _ hmeas_ind.aemeasurable]
        refine lintegral_congr fun t => ?_
        rw [lintegral_prod (fun p : F × F => ind3 (t, p))
            (hmeas_ind.comp (measurable_const.prodMk measurable_id)).aemeasurable,
          ← lintegral_indicator hB_meas]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ B
        · simp only [ind3, Set.indicator_of_mem hx, Pi.one_apply, one_mul,
            ← lintegral_indicator hB_meas]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ B <;> simp [hy]
        · simp [ind3, hx]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_quadratic_box_lt_top μF hR)

/-- Step 5 of `integral_fourierLie_regOrbitMeasure`: for fixed `x` and `y ≠ 0`, evaluate the
quadratic `t`-integral as `∫ z, f₀(x, (y, z)) * jReg(eSL2(x, (y, z))) dz`. -/
private theorem integral_quadratic_slice_eq_jReg [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure]
    {f₀ : F × (F × F) → ℂ} (hf₀_cont : Continuous f₀) (x y : F) (hy : y ≠ 0) :
    ∫ t : F, f₀ (x, (y, y * t ^ 2 - 2 * x * t)) ∂μF =
      ∫ z : F, f₀ (x, (y, z)) * jReg (eSL2 (x, (y, z))) ∂μF := by
  have hcomplete : (fun t : F => f₀ (x, (y, y * t ^ 2 - 2 * x * t))) =
      fun t => f₀ (x, (y, ((y * (t - x * y⁻¹)) ^ 2 - x ^ 2) * y⁻¹)) := by
    funext t; congr 3; field_simp [hy]; ring
  rw [hcomplete, integral_sub_right_eq_self
    (fun u : F => f₀ (x, (y, ((y * u) ^ 2 - x ^ 2) * y⁻¹))) (x * y⁻¹)]
  have hsmul1 := integral_comp_smul_absF μF hy
    (fun s : F => f₀ (x, (y, (s ^ 2 - x ^ 2) * y⁻¹)))
  simp only [Module.finrank_self, pow_one, smul_eq_mul] at hsmul1
  rw [hsmul1]
  have hg_cont : Continuous (fun w : F => f₀ (x, (y, (w - x ^ 2) * y⁻¹))) :=
    hf₀_cont.comp (by fun_prop)
  rw [integral_comp_sq μF hg_cont]
  have hsmul2 := integral_comp_smul_absF μF hy
    (fun u : F => ((sqDensity (u + x ^ 2) : ℝ) : ℂ) * f₀ (x, (y, ((u + x ^ 2) - x ^ 2) * y⁻¹)))
  simp only [Module.finrank_self, pow_one, smul_eq_mul] at hsmul2
  rw [← integral_add_right_eq_self
    (fun w : F => ((sqDensity w : ℝ) : ℂ) * f₀ (x, (y, (w - x ^ 2) * y⁻¹))) (x ^ 2),
    ← hsmul2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have harg : (y * z + x ^ 2 - x ^ 2) * y⁻¹ = z := by field_simp [hy]; ring
  rw [harg, mul_comm]
  simp only [jReg, eSL2_det, neg_neg, add_comm]

/-- Step 6 of `integral_fourierLie_regOrbitMeasure`: unwrap `∫ X, f X * jReg X` on `𝔰𝔩₂` into an
iterated `(x, y)` and `z` integral in `eSL2`-coordinates. -/
private theorem integral_sl2_mul_jReg_eq [MeasurableSpace F] [BorelSpace F]
    (ψ : NontrivialAddChar F) {f : ↥(sl2 : LieSubalgebra F (M2 F)) → ℂ} (hf : IsTestFn f)
    {R M' : ℝ} (hR : 0 < R) (hM : ∀ p, ‖(f ∘ eSL2) p‖ ≤ M')
    (hf₀_zero : ∀ x y z : F,
      ¬ (x ∈ Metric.closedBall (0 : F) R ∧ y ∈ Metric.closedBall (0 : F) R ∧
        z ∈ Metric.closedBall (0 : F) R) → (f ∘ eSL2) (x, (y, z)) = 0) :
    ∫ X, f X * jReg X ∂(selfDualHaar sl2 trForm ψ) =
      ((Real.sqrt (absF (2 : F)) : ℝ) : ℂ) *
        ∫ p : F × F,
          (∫ z : F, (f ∘ eSL2) (p.1, (p.2, z)) * jReg (eSL2 (p.1, (p.2, z)))
            ∂(selfDualField ψ))
        ∂((selfDualField ψ).prod (selfDualField ψ)) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology (sl2 : LieSubalgebra F (M2 F))
  haveI := t2Space_of_moduleTopology F (M2 F)
  haveI := isModuleTopology_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  haveI := isTopologicalAddGroup_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  have hsdF := isSelfDual_selfDualField (F := F) ψ
  set μF := selfDualField (F := F) ψ
  haveI : μF.IsAddHaarMeasure := hsdF.1
  let h : (F × (F × F)) ≃ₜ ↥(sl2 : LieSubalgebra F (M2 F)) :=
    ⟨eSL2.toEquiv, continuous_eSL2, continuous_eSL2_symm⟩
  let em : (F × (F × F)) ≃ᵐ ↥(sl2 : LieSubalgebra F (M2 F)) := h.toMeasurableEquiv
  have hem : (em : F × (F × F) → ↥(sl2 : LieSubalgebra F (M2 F))) = eSL2 := rfl
  set f₀ : F × (F × F) → ℂ := f ∘ eSL2
  have hf₀_cont : Continuous f₀ := hf.1.continuous.comp continuous_eSL2
  set B : Set F := Metric.closedBall (0 : F) R
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  rw [selfDualHaar_sl2_eq ψ, ← hem, integral_map_equiv em]
  simp only [hem]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    Complex.real_smul]
  congr 1
  have hint_fj : Integrable (fun p : F × (F × F) => f₀ p * jReg (eSL2 p))
      (μF.prod (μF.prod μF)) := by
    have hbox_int := integrableOn_jReg_box μF hR
    have hbd : Integrable (fun p : F × (F × F) =>
        (B ×ˢ (B ×ˢ B)).indicator (fun p => M' • ‖jReg (eSL2 p)‖) p)
        (μF.prod (μF.prod μF)) := by
      rw [integrable_indicator_iff (hB_meas.prod (hB_meas.prod hB_meas))]
      exact Integrable.smul M' hbox_int.norm
    refine hbd.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hj_meas : Measurable (fun p : F × (F × F) => jReg (eSL2 p)) := by
        have hdet_eq : ∀ p : F × (F × F), -(eSL2 p : M2 F).det = p.1 ^ 2 + p.2.1 * p.2.2 :=
          fun p => by rw [eSL2_det, neg_neg]
        show Measurable (fun p : F × (F × F) => ((sqDensity (-(eSL2 p : M2 F).det) : ℝ) : ℂ))
        simp_rw [hdet_eq]
        exact Complex.continuous_ofReal.measurable.comp
          (measurable_sqDensity.comp (by fun_prop : Continuous fun p : F × (F × F) =>
            p.1 ^ 2 + p.2.1 * p.2.2).measurable)
      exact (hf₀_cont.aestronglyMeasurable.mul hj_meas.aestronglyMeasurable)
    · by_cases hp : p ∈ B ×ˢ (B ×ˢ B)
      · rw [Set.indicator_of_mem hp, norm_mul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hM p) (norm_nonneg _)
      · have hf0 : f₀ p = 0 := hf₀_zero p.1 p.2.1 p.2.2 (fun h => hp ⟨h.1, h.2.1, h.2.2⟩)
        rw [Set.indicator_of_notMem hp, hf0, zero_mul, norm_zero]
  have hswap : ∫ p : F × (F × F), f₀ p * jReg (eSL2 p) ∂(μF.prod (μF.prod μF)) =
      ∫ q : (F × F) × F, f₀ (q.1.1, (q.1.2, q.2)) * jReg (eSL2 (q.1.1, (q.1.2, q.2)))
        ∂((μF.prod μF).prod μF) := by
    rw [← Measure.prodAssoc_prod,
      integral_map_equiv (MeasurableEquiv.prodAssoc (α := F) (β := F) (γ := F))]
    rfl
  change ∫ p : F × (F × F), f₀ p * jReg (eSL2 p) ∂(μF.prod (μF.prod μF)) = _
  rw [hswap]
  have hint_q : Integrable (fun q : (F × F) × F =>
      f₀ (q.1.1, (q.1.2, q.2)) * jReg (eSL2 (q.1.1, (q.1.2, q.2))))
      ((μF.prod μF).prod μF) := by
    have := (MeasureTheory.measurePreserving_prodAssoc μF μF μF).integrable_comp_emb
      (MeasurableEquiv.prodAssoc (α := F) (β := F) (γ := F)).measurableEmbedding
      (g := fun p : F × (F × F) => f₀ p * jReg (eSL2 p))
    exact this.mpr hint_fj
  rw [integral_prod _ hint_q]

/-- Clause (iii) of `IsJHat`: explicit Fourier transform computation
`∫ N, f̂(N) d(regOrbitMeasure ψ)(N) = ∫ X, f(X) * jReg(X) d(selfDualHaar sl2 trForm ψ)(X)`. -/
private theorem integral_fourierLie_regOrbitMeasure (ψ : NontrivialAddChar F)
    (f : ↥(sl2 : LieSubalgebra F (M2 F)) → ℂ) (hf : IsTestFn f) :
    ∫ N, fourierLie sl2 trForm ψ f N ∂(regOrbitMeasure ψ) =
      ∫ X, f X * jReg X ∂(selfDualHaar sl2 trForm ψ) := by
  letI : MeasurableSpace F := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology (sl2 : LieSubalgebra F (M2 F))
  haveI := t2Space_of_moduleTopology F (M2 F)
  haveI := isModuleTopology_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  haveI := isTopologicalAddGroup_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  have hsdF := isSelfDual_selfDualField (F := F) ψ
  set μF := selfDualField (F := F) ψ
  haveI : μF.IsAddHaarMeasure := hsdF.1
  have hsd_sl2 := isSelfDual_selfDualHaar_sl2 (F := F) ψ
  haveI : (selfDualHaar sl2 trForm ψ).IsAddHaarMeasure := hsd_sl2.1
  let h : (F × (F × F)) ≃ₜ ↥(sl2 : LieSubalgebra F (M2 F)) :=
    ⟨eSL2.toEquiv, continuous_eSL2, continuous_eSL2_symm⟩
  set f₀ : F × (F × F) → ℂ := f ∘ eSL2
  have hf₀ : IsTestFn f₀ := ⟨hf.1.comp_continuous continuous_eSL2, hf.2.comp_homeomorph h⟩
  have hf₀_cont : Continuous f₀ := hf₀.1.continuous
  obtain ⟨M, hM⟩ := hf₀_cont.bounded_above_of_compact_support hf₀.2
  set M' : ℝ := max M 0
  have hM_le : ∀ p, ‖f₀ p‖ ≤ M' := fun p => (hM p).trans (le_max_left M 0)
  obtain ⟨R₀, hR₀⟩ := hf₀.2.isCompact.isBounded.subset_closedBall (0 : F × (F × F))
  set R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  set B : Set F := Metric.closedBall (0 : F) R
  have htsupp_box : tsupport f₀ ⊆ B ×ˢ (B ×ˢ B) := by
    intro p hp
    have hnorm : ‖p‖ ≤ R := (mem_closedBall_zero_iff.mp (hR₀ hp)).trans (le_max_left R₀ 1)
    have h1 : ‖p.1‖ ≤ R := (norm_fst_le p).trans hnorm
    have h2 : ‖p.2‖ ≤ R := (norm_snd_le p).trans hnorm
    exact ⟨mem_closedBall_zero_iff.mpr h1,
      mem_closedBall_zero_iff.mpr ((norm_fst_le p.2).trans h2),
      mem_closedBall_zero_iff.mpr ((norm_snd_le p.2).trans h2)⟩
  have hf₀_zero : ∀ x y z : F, ¬ (x ∈ B ∧ y ∈ B ∧ z ∈ B) → f₀ (x, (y, z)) = 0 := by
    intro x y z hnot
    by_contra hne
    have := htsupp_box (subset_tsupport f₀ hne)
    exact hnot ⟨this.1, this.2.1, this.2.2⟩
  have hLHS1 : ∫ N, fourierLie sl2 trForm ψ f N ∂(regOrbitMeasure ψ) =
      ∫ t : F, ∫ b : F, fourierLie sl2 trForm ψ f (regOrbitParam (t, b)) ∂μF ∂μF := by
    have hcont_fl : Continuous (fourierLie sl2 trForm ψ f) :=
      continuous_fourierWRT (μ := selfDualHaar sl2 trForm ψ) (restrictForm sl2 trForm) ψ hf
    rw [regOrbitMeasure_eq,
      integral_map continuous_regOrbitParam.measurable.aemeasurable hcont_fl.aestronglyMeasurable,
      integral_prod _ (integrable_fourierLie_comp_regOrbitParam ψ hf)]
  have hint_txy := integrable_testFn_quadratic_slice μF hf₀_cont hR hM_le hf₀_zero
  have hne0_prod : ∀ᵐ p : F × F ∂(μF.prod μF), p.2 ≠ 0 := by
    rw [ae_iff]
    have hset : {p : F × F | ¬ p.2 ≠ 0} = Set.univ ×ˢ ({0} : Set F) := by ext p; simp
    rw [hset, Measure.prod_prod, measure_singleton 0, mul_zero]
  rw [hLHS1, integral_sl2_mul_jReg_eq ψ hf hR hM_le hf₀_zero]
  simp_rw [fourierLie_regOrbitParam_eq ψ hf, integral_const_mul]
  congr 1
  calc ∫ t : F, ∫ b : F, (∫ p : F × F,
          (∫ z : F, (f ∘ eSL2) (p.1, (p.2, z)) *
            (ψ (b * (z + 2 * p.1 * t - p.2 * t ^ 2)) : ℂ) ∂(selfDualField ψ))
          ∂((selfDualField ψ).prod (selfDualField ψ))) ∂μF ∂μF
      = ∫ t : F, ∫ p : F × F, f₀ (p.1, (p.2, p.2 * t ^ 2 - 2 * p.1 * t)) ∂(μF.prod μF) ∂μF :=
        integral_congr_ae (Filter.Eventually.of_forall fun t =>
          integral_b_inner_z_fourier ψ hf₀ hM_le hf₀_zero t)
    _ = ∫ p : F × F, ∫ t : F, f₀ (p.1, (p.2, p.2 * t ^ 2 - 2 * p.1 * t)) ∂μF ∂(μF.prod μF) :=
        integral_integral_swap hint_txy
    _ = ∫ p : F × F, ∫ z : F, f₀ (p.1, (p.2, z)) * jReg (eSL2 (p.1, (p.2, z))) ∂μF ∂(μF.prod μF) :=
        integral_congr_ae (hne0_prod.mono fun ⟨x, y⟩ hy =>
          integral_quadratic_slice_eq_jReg μF hf₀_cont x y hy)

/-- **`jReg` satisfies `IsJHat` for `O_reg`**, proved directly without
`hc_exists_isOrbitMeasure_isJHat`. -/
private theorem isJHat_regOrbit_jReg (ψ : NontrivialAddChar F) :
    IsJHat (GL2 F) sl2 trForm ψ regOrbit jReg := by
  refine ⟨continuousOn_jReg, locallyIntegrable_jReg ψ, fun f hf => ?_⟩
  rw [orbitMeasure_regOrbit_eq ψ]
  exact integral_fourierLie_regOrbitMeasure ψ f hf

/-- On every regular semisimple `X ∈ 𝔰𝔩₂(F)`, `jHat ... X = jReg X`. -/
private theorem jHat_regOrbit_eq_jReg (ψ : NontrivialAddChar F)
    (X : ↥(sl2 : LieSubalgebra F (M2 F))) (hdet : (X : M2 F).det ≠ 0) :
    jHat (GL2 F) sl2 trForm ψ regOrbit (X : M2 F) = jReg X := by
  have hj := isJHat_regOrbit_jReg (F := F) ψ
  have hex : ∃ j, IsJHat (GL2 F) sl2 trForm ψ regOrbit j := ⟨jReg, hj⟩
  unfold jHat
  rw [dite_eq_left hex, dite_eq_left X.property]
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology (sl2 : LieSubalgebra F (M2 F))
  haveI := t2Space_of_moduleTopology F (M2 F)
  haveI := isTopologicalAddGroup_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  have hμ := isSelfDual_selfDualHaar_sl2 (F := F) ψ
  haveI := hμ.1
  have hreg : X ∈ {Z : ↥(sl2 : LieSubalgebra F (M2 F)) | IsRegularSS sl2 (Z : M2 F)} :=
    (isRegularSS_sl2_iff_det_ne_zero X).mpr hdet
  exact eqOn_of_isJHat hμ hex.choose_spec hj isOpen_regularSet_sl2 le_rfl hreg

end JHatComputation

/-- **`ĵ(O_reg, ·)` on the split torus**: for `X = x·H`,
`x ≠ 0`, `ĵ(O_reg, X) = 2 / |α(X)|` with `α(X) = 2x`. Independent of `ψ` (rescaling `ψ` or `b`
does not change `ĵ` for this orbit, since `O_reg` is stable under `F^×`). `|·|` is the normalized
absolute value `absF` (Thesis §2.1); the field norm `‖·‖` of a `PAdicField` need not be normalized.
Holds for every residue characteristic, `p = 2` included.

Because `jHat` is defined by three nested epsilons, this statement also *contains* the claims that
(a) a self-dual measure exists for `tr` on `𝔰𝔩₂`, (b) `IsOrbitMeasure` is satisfiable for `O_reg`
(`exists_isOrbitMeasure_regOrbit`), and (c) `IsJHat` is satisfiable, i.e. Harish-Chandra's theorem
that `μ̂_O` is a locally integrable function, continuous on `𝔤_reg` (Harish-Chandra 1973; BP §1.8).
If any of these failed, `jHat` would be `0` and this statement would be false. -/
theorem jHat_regOrbit_split (ψ : NontrivialAddChar F) {x : F} (hx : x ≠ 0) :
    jHat (GL2 F) sl2 trForm ψ regOrbit (x • H) = ((2 / absF ((2 : F) * x) : ℝ) : ℂ) := by
  have hmem : (x • H : M2 F) ∈ (sl2 : LieSubalgebra F (M2 F)) := sl2.smul_mem x H_mem
  let X : ↥(sl2 : LieSubalgebra F (M2 F)) := ⟨x • H, hmem⟩
  have hdet : (X : M2 F).det = -(x ^ 2) := by
    simp [X, H, Matrix.det_fin_two]; ring
  have hdet_ne : (X : M2 F).det ≠ 0 := by
    rw [hdet]; exact neg_ne_zero.mpr (pow_ne_zero 2 hx)
  rw [show (x • H : M2 F) = (X : M2 F) from rfl, jHat_regOrbit_eq_jReg ψ X hdet_ne]
  simp only [jReg, hdet, neg_neg, sqDensity]
  have hcond : IsSquare (x ^ 2) ∧ x ^ 2 ≠ 0 := ⟨⟨x, sq x⟩, pow_ne_zero 2 hx⟩
  rw [ite_eq_left hcond, absF_pow, Real.sqrt_sq (absF_nonneg x), ← absF_mul]

/-- **`ĵ(O_reg, ·)` vanishes on regular elliptic elements**: `μ_{O_reg}` is the
measure on the whole regular nilpotent cone, parabolically induced from `0` on the Borel, so its
Fourier transform is induced from the split torus. Any residue characteristic. -/
theorem jHat_regOrbit_elliptic (ψ : NontrivialAddChar F) {ε x : F}
    (hε : ¬ IsSquare ε) (hx : x ≠ 0) :
    jHat (GL2 F) sl2 trForm ψ regOrbit (x • !![0, 1; ε, 0]) = 0 := by
  have hmem : (x • !![0, 1; ε, 0] : M2 F) ∈ (sl2 : LieSubalgebra F (M2 F)) := by
    rw [mem_sl2, Matrix.trace_fin_two]; simp
  let X : ↥(sl2 : LieSubalgebra F (M2 F)) := ⟨x • !![0, 1; ε, 0], hmem⟩
  have hε0 : ε ≠ 0 := by
    intro h0; exact hε ⟨0, by rw [h0, mul_zero]⟩
  have hdet : (X : M2 F).det = -(ε * x ^ 2) := by
    simp [X, Matrix.det_fin_two]; ring
  have hdet_ne : (X : M2 F).det ≠ 0 := by
    rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero hε0 (pow_ne_zero 2 hx))
  rw [show (x • !![0, 1; ε, 0] : M2 F) = (X : M2 F) from rfl,
    jHat_regOrbit_eq_jReg ψ X hdet_ne]
  simp only [jReg, hdet, neg_neg, sqDensity]
  have hnsq : ¬ IsSquare (ε * x ^ 2) := by
    rintro ⟨y, hy⟩
    refine hε ⟨y * x⁻¹, ?_⟩
    have : ε = y * y * (x ^ 2)⁻¹ := by
      have := congrArg (fun z : F => z * (x ^ 2)⁻¹) hy
      field_simp [hx] at this ⊢
      linear_combination this
    rw [this]; field_simp [hx]
  have hnot : ¬ (IsSquare (ε * x ^ 2) ∧ ε * x ^ 2 ≠ 0) := fun h => hnsq h.1
  rw [ite_eq_right hnot]
  rfl

/-- **`ĵ(O_reg, ·)` is not identically zero near `0`** (so `rodier_germ_one` is not
made vacuous by the normalization), from the split-torus value. -/
theorem jHat_regOrbit_not_eventually_zero (ψ : NontrivialAddChar F) :
    ∀ U ∈ 𝓝 (0 : M2 F), ∃ X ∈ U, jHat (GL2 F) sl2 trForm ψ regOrbit X ≠ 0 := by
  intro U hU
  have ht : Tendsto (fun x : F => x • (H : M2 F)) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous (fun x : F => x • (H : M2 F)) := continuous_id.smul continuous_const
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨x, hxU, hx0⟩ := ((ht.eventually hU).and self_mem_nhdsWithin).exists
  refine ⟨x • H, hxU, ?_⟩
  rw [jHat_regOrbit_split ψ hx0]
  have : (0 : ℝ) < absF ((2 : F) * x) := absF_pos (mul_ne_zero two_ne_zero hx0)
  exact_mod_cast (div_pos two_pos this).ne'

end SL2Analytic

end NilpotentOrbit

end Sanity

end GSpinGGP

