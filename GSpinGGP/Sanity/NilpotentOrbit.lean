/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.Witnesses
import GSpinGGP.Literature.Fourier
import GSpinGGP.Foundations.HaarLocal
import GSpinGGP.Foundations.OrbitChart
import GSpinGGP.Foundations.TorusIntegrability
import GSpinGGP.TraceFormula.JHatTransport
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Sanity check: the normalization of `ĵ` on a *nonzero* regular nilpotent orbit

The normalization of `selfDualMeasure` / `orbitMeasure` / `jHat` must match Beuzart-Plessis
§1.6, §4.5, or `rodier_germ_one` would be false as stated. This file checks it on `𝔰𝔩₂`; the
analytic values are stated with `sorry`, being hand computations.

Test case: `𝔤 = 𝔰𝔩₂(F) ⊆ M₂(F)`, `G = GL₂(F)` (all units of `M₂(F)`, acting by `Ad`; this is the
action of `GSpin(V) ≅ GL₂` for a split 3-dimensional `V`, modulo the centre), the trace form
`b(X,Y) = tr(XY)`, and the regular nilpotent orbit `O_reg = G · E`, `E = [[0,1],[0,0]]`.

## Proved here

* `E` is a regular nilpotent element of `𝔰𝔩₂` (`isRegularNil_E`), with centralizer `F·E`
  (`mem_lieCentralizer_E_iff`, `finrank_lieCentralizer_E`) and `lieRank 𝔰𝔩₂ = 1` (`lieRank_sl2`).
  So `O_reg ∈ Nil_reg(𝔰𝔩₂)` (`regOrbit_mem_nilReg`) and `O_reg ≠ 0` (`regOrbit_ne_zeroOrbit`).
* The Kirillov form at `E` in the basis `H, F` of `𝔤/𝔤_E`: `ω_E(H,F) = 2`, `ω_E(F,H) = -2`,
  `ω_E(H,H) = ω_E(F,F) = 0` (`kirillov_E_*`). This is the input of the hand computation.
* **Generic non-vanishing** (`ne_zero_of_isOrbitMeasure`, `orbitMeasure_ne_zero`): for any
  `(G, 𝔤, b, ψ)` and any orbit `O`, an orbit measure is nonzero as soon as `O` is nonempty and the
  Kirillov form on one complement of `𝔤_X` has a self-dual measure. So the epsilon `orbitMeasure`
  is never the junk value `0` once `IsOrbitMeasure` is satisfiable.
* `jHat_regOrbit_not_eventually_zero`: `ĵ(O_reg, ·)` is not identically zero on any neighbourhood
  of `0`, derived from the value of `ĵ` on the split torus (below).

* `exists_isSelfDual_kirillov_E`: a self-dual measure exists for `ψ ∘ ω_E` on any complement of
  `𝔤_E` (`ω_E` is nondegenerate there, `kirillov_E_compl_nondegenerate`; existence from the
  literature axiom `exists_isSelfDual`, Tate's thesis / Weil, `Literature/Fourier`).

## Stated with `sorry` (true; hand computation)

* `exists_isOrbitMeasure_regOrbit`: `IsOrbitMeasure` is satisfiable for `O_reg` (existence of the
  autodual invariant measure on a symplectic `F`-analytic manifold, BP §1.6).
* `jHat_regOrbit_split`, `jHat_regOrbit_elliptic`: for `X = x·H` (`x ≠ 0`),
  `ĵ(O_reg, X) = 2 / |α(X)| = 2 / |2x|` (`|·| = absF`, the normalized absolute value), and
  `ĵ(O_reg, ·) = 0` on regular elliptic elements. Any residue characteristic, `p = 2` included.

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
    have hmem : (↑g⁻¹ : M2 F) * Y * (g : M2 F) ∈ lieCentralizer (sl2 : LieSubalgebra F (M2 F)) E := by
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

lemma E_mem_regOrbit : (⟨E, E_mem⟩ : ↥(sl2 : LieSubalgebra F (M2 F))) ∈ nilOrbitSet (regOrbit (F := F)) :=
  ⟨isNilpotent_E, rfl⟩

/-- `O_reg ∈ Nil_reg(𝔰𝔩₂)`. -/
theorem regOrbit_mem_nilReg : regOrbit (F := F) ∈ NilReg (GL2 F) (sl2 : LieSubalgebra F (M2 F)) := by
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

/-! ### The analytic statements (sorried; hand computations) -/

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
  have hc : ((⁅sE (F := F), Y⁆ : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) = E * (Y : M2 F) - (Y : M2 F) * E := by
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
  have hL : ∀ Y : ↥C, (∀ Z : ↥C, kirillovForm sl2 trForm sE (Y : ↥(sl2 : LieSubalgebra F (M2 F))) (Z : ↥(sl2 : LieSubalgebra F (M2 F))) = 0) →
      Y = 0 := by
    intro Y hY
    have hall : ∀ Z, kirillovForm sl2 trForm sE (Y : ↥(sl2 : LieSubalgebra F (M2 F))) Z = 0 := fun Z => by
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
is `[[0,2],[-2,0]]`). From the literature axiom `exists_isSelfDual` (Tate's thesis; Weil,
*Basic Number Theory*; `Literature/Fourier`), with the subspace topology on `C ⊆ 𝔰𝔩₂ ⊆ M₂(F)`. -/
theorem exists_isSelfDual_kirillov_E (ψ : NontrivialAddChar F)
    (C : Submodule F ↥(sl2 : LieSubalgebra F (M2 F)))
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE))) :
    ∃ ν, IsSelfDual ν ((kirillovForm sl2 trForm sE).compl₁₂ C.subtype C.subtype) ψ :=
  exists_isSelfDual_of_isInducing
    ((sl2 : LieSubalgebra F (M2 F)).incl.toLinearMap ∘ₗ C.subtype)
    (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
    (Subtype.val_injective.comp Subtype.val_injective) _
    (kirillov_E_compl_nondegenerate C hC) ψ

/-! ### Analytic helpers: ultrametric local isometry, multiplicative Haar, Fourier on products -/

section Helpers

open scoped ENNReal NNReal Pointwise

private instance prod_isUltrametricDist {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    [IsUltrametricDist α] [IsUltrametricDist β] : IsUltrametricDist (α × β) where
  dist_triangle_max x y z := by
    simp only [Prod.dist_eq]
    exact max_le
      ((IsUltrametricDist.dist_triangle_max x.1 y.1 z.1).trans
        (max_le_max (le_max_left _ _) (le_max_left _ _)))
      ((IsUltrametricDist.dist_triangle_max x.2 y.2 z.2).trans
        (max_le_max (le_max_right _ _) (le_max_right _ _)))

/-- A map on an ultrametric finite-dimensional `F`-vector space with `T 0 = 0` and strict
derivative `id` at `0` is an exact measure-preserving isometry on a sufficiently small closed ball
around `0`. -/
private theorem ultrametric_strictFDeriv_measure_image {E : Type*} [NormedAddCommGroup E]
    [NormedSpace F E] [FiniteDimensional F E] [IsUltrametricDist E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {T : E → E} (hT0 : T 0 = 0)
    (hTd : HasStrictFDerivAt T (ContinuousLinearMap.id F E) 0) :
    ∃ r : ℝ, 0 < r ∧
      (∀ x ∈ Metric.closedBall (0 : E) r, ∀ y ∈ Metric.closedBall (0 : E) r,
        ‖T x - T y‖ = ‖x - y‖) ∧
      T '' Metric.closedBall (0 : E) r = Metric.closedBall (0 : E) r ∧
      ∀ S ⊆ Metric.closedBall (0 : E) r, MeasurableSet S →
        MeasurableSet (T '' S) ∧ μ (T '' S) = μ S := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI : ProperSpace E := FiniteDimensional.proper F E
  have hbound := (hasStrictFDerivAt_iff_isLittleO.mp hTd).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨r', hr', hball⟩ := Metric.mem_nhds_iff.mp hbound
  set r : ℝ := r' / 2 with hr_def
  have hr : 0 < r := half_pos hr'
  have hcontr : ∀ x ∈ Metric.closedBall (0 : E) r, ∀ y ∈ Metric.closedBall (0 : E) r,
      ‖(T x - T y) - (x - y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    have hmem : (x, y) ∈ Metric.ball ((0 : E), (0 : E)) r' := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      rw [mem_closedBall_zero_iff] at hx hy
      exact max_lt (hx.trans_lt (half_lt_self hr')) (hy.trans_lt (half_lt_self hr'))
    simpa [ContinuousLinearMap.id_apply] using hball hmem
  have hiso : ∀ x ∈ Metric.closedBall (0 : E) r, ∀ y ∈ Metric.closedBall (0 : E) r,
      ‖T x - T y‖ = ‖x - y‖ := by
    intro x hx y hy
    by_cases hxy : x = y
    · simp [hxy]
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hlt : ‖(T x - T y) - (x - y)‖ < ‖x - y‖ :=
      (hcontr x hx y hy).trans_lt (by linarith)
    have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
    rw [sub_add_cancel, max_eq_right hlt.le] at hmax
    exact hmax
  have h0mem : (0 : E) ∈ Metric.closedBall (0 : E) r := Metric.mem_closedBall_self hr.le
  have hmaps : Set.MapsTo T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r) := by
    intro x hx
    have h := hiso x hx 0 h0mem
    rw [hT0, sub_zero, sub_zero] at h
    rw [mem_closedBall_zero_iff, h]
    exact mem_closedBall_zero_iff.mp hx
  -- Surjectivity onto `closedBall 0 r` via Banach fixed point theorem on `x ↦ w - (T x - x)`
  have hsurj : ∀ w ∈ Metric.closedBall (0 : E) r, ∃ x ∈ Metric.closedBall (0 : E) r, T x = w := by
    intro w hw
    set g : E → E := fun x => w - (T x - x)
    have hg_maps : Set.MapsTo g (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r) := by
      intro x hx
      have h1 : ‖T x - x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
        simpa [hT0] using hcontr x hx 0 h0mem
      rw [mem_closedBall_zero_iff] at hw hx ⊢
      have h2 : ‖-(T x - x)‖ ≤ r := by
        rw [norm_neg]; linarith
      simpa [g, sub_eq_add_neg] using
        (IsUltrametricDist.norm_add_le_max w (-(T x - x))).trans (max_le hw h2)
    have hK : (⟨1 / 2, by norm_num⟩ : ℝ≥0) < 1 := by
      exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)
    have hlip : ContractingWith ⟨1 / 2, by norm_num⟩
        (hg_maps.restrict g (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r)) := by
      refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      simp only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, dist_eq_norm, NNReal.coe_mk]
      have hsub : g x.val - g y.val = -((T x.val - T y.val) - (x.val - y.val)) := by
        simp only [g]; abel
      rw [hsub, norm_neg]
      exact hcontr x.val x.property y.val y.property
    obtain ⟨x, hx, hfix, -, -⟩ := hlip.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
      hg_maps h0mem (edist_ne_top _ _)
    refine ⟨x, hx, ?_⟩
    have hfix' : w - (T x - x) = x := hfix
    rw [sub_eq_iff_eq_add] at hfix'
    calc T x = (T x - x) + x := by abel
      _ = x + (T x - x) := add_comm _ _
      _ = w := hfix'.symm
  have himg_ball : T '' Metric.closedBall (0 : E) r = Metric.closedBall (0 : E) r :=
    Set.Subset.antisymm (Set.image_subset_iff.mpr hmaps) fun w hw => hsurj w hw
  -- `T` maps cosets of smaller closed balls onto cosets of the same radius
  have hcoset : ∀ {s : ℝ}, 0 < s → s ≤ r → ∀ x₀ ∈ Metric.closedBall (0 : E) r,
      T '' (x₀ +ᵥ Metric.closedBall (0 : E) s) = T x₀ +ᵥ Metric.closedBall (0 : E) s := by
    intro s hs hsr x₀ hx₀
    ext w
    simp only [Set.mem_image, mem_leftAddCoset_iff, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_r : x ∈ Metric.closedBall (0 : E) r := by
        rw [mem_closedBall_zero_iff]
        have heq : x = x₀ + (-x₀ + x) := by abel
        rw [heq]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (mem_closedBall_zero_iff.mp hx₀) (hx.trans hsr))
      rw [show -T x₀ + T x = T x - T x₀ by abel, hiso x hx_r x₀ hx₀,
        show x - x₀ = -x₀ + x by abel]
      exact hx
    · intro hw
      have hw_r : w ∈ Metric.closedBall (0 : E) r := by
        rw [mem_closedBall_zero_iff]
        have heq : w = T x₀ + (-T x₀ + w) := by abel
        rw [heq]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (mem_closedBall_zero_iff.mp (hmaps hx₀)) (hw.trans hsr))
      obtain ⟨x, hx_r, rfl⟩ := hsurj w hw_r
      refine ⟨x, ?_, rfl⟩
      rw [show -x₀ + x = x - x₀ by abel, ← hiso x hx_r x₀ hx₀,
        show T x - T x₀ = -T x₀ + T x by abel]
      exact hw
  -- Open additive subgroups `L n = closedBall 0 (r / 2^n)`
  let L : ℕ → AddSubgroup E := fun n =>
    { carrier := Metric.closedBall (0 : E) (r / 2 ^ n)
      zero_mem' := Metric.mem_closedBall_self (by positivity)
      add_mem' := fun {a b} ha hb => by
        rw [mem_closedBall_zero_iff] at ha hb ⊢
        exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
      neg_mem' := fun {a} ha => by
        rw [mem_closedBall_zero_iff] at ha ⊢
        rwa [norm_neg] }
  have hL0 : (L 0 : Set E) = Metric.closedBall (0 : E) r := by simp [L]
  have hLanti : Antitone L := fun m n hmn x hx => by
    change x ∈ Metric.closedBall (0 : E) (r / 2 ^ n) at hx
    change x ∈ Metric.closedBall (0 : E) (r / 2 ^ m)
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact hx.trans (div_le_div_of_nonneg_left hr.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hmn))
  have hLopen : ∀ n, IsOpen (L n : Set E) := fun n =>
    IsUltrametricDist.isOpen_closedBall (0 : E) (by positivity : r / 2 ^ n ≠ 0)
  have hLclopen : IsClopen (L 0 : Set E) := ⟨Metric.isClosed_closedBall, hLopen 0⟩
  have hLcpt : IsCompact (L 0 : Set E) := by rw [hL0]; exact isCompact_closedBall (0 : E) r
  have hLbasis : ∀ U ∈ 𝓝 (0 : E), ∃ n, (L n : Set E) ⊆ U := by
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hr) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n, fun x hx => hεU ?_⟩
    change x ∈ Metric.closedBall (0 : E) (r / 2 ^ n) at hx
    rw [mem_closedBall_zero_iff] at hx
    rw [Metric.mem_ball, dist_zero_right]
    have hlt : r / 2 ^ n < ε := by
      rw [one_div_pow, one_div] at hn
      rwa [div_eq_mul_inv, mul_comm, ← lt_div_iff₀ hr]
    exact hx.trans_lt hlt
  -- Piecewise extension `T'` equal to `T` on clopen `L 0` and `id` outside: a homeomorphism!
  let T' : E → E := (L 0 : Set E).piecewise T id
  have hT'_on : ∀ x ∈ (L 0 : Set E), T' x = T x := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hT'_off : ∀ x ∉ (L 0 : Set E), T' x = x := fun x hx => Set.piecewise_eq_of_notMem _ _ _ hx
  have hT'_cont : Continuous T' := by
    have hTon : ContinuousOn T (L 0 : Set E) := by
      rw [hL0, Metric.continuousOn_iff]
      intro x hx ε hε
      exact ⟨ε, hε, fun y hy hxy => by
        rw [dist_eq_norm, hiso y hy x hx, ← dist_eq_norm]
        exact hxy⟩
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ (L 0 : Set E)
    · have hTAt : ContinuousAt T x := hTon.continuousAt ((hLopen 0).mem_nhds hx)
      exact hTAt.congr (Filter.eventually_of_mem ((hLopen 0).mem_nhds hx) fun y hy =>
        (hT'_on y hy).symm)
    · exact continuous_id.continuousAt.congr
        (Filter.eventually_of_mem (hLclopen.isClosed.isOpen_compl.mem_nhds hx) fun y hy =>
          (hT'_off y hy).symm)
  have hT'_inj : Function.Injective T' := by
    intro x y hxy
    by_cases hx : x ∈ (L 0 : Set E) <;> by_cases hy : y ∈ (L 0 : Set E)
    · rw [hT'_on x hx, hT'_on y hy] at hxy
      have h0 := hiso x (hL0 ▸ hx) y (hL0 ▸ hy)
      rw [hxy, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at h0
      exact h0
    · exfalso
      rw [hT'_on x hx, hT'_off y hy] at hxy
      exact hy (hxy ▸ (hL0 ▸ hmaps (hL0 ▸ hx)))
    · exfalso
      rw [hT'_off x hx, hT'_on y hy] at hxy
      exact hx (hxy.symm ▸ (hL0 ▸ hmaps (hL0 ▸ hy)))
    · rwa [hT'_off x hx, hT'_off y hy] at hxy
  have hT'_surj : Function.Surjective T' := by
    intro w
    by_cases hw : w ∈ (L 0 : Set E)
    · obtain ⟨x, hx, rfl⟩ := hsurj w (hL0 ▸ hw)
      exact ⟨x, hT'_on x (hL0 ▸ hx)⟩
    · exact ⟨w, hT'_off w hw⟩
  -- `T'` is a closed map on `L 0` (compact → T2) and `id` on `(L 0)ᶜ`, so measurable embedding
  have hT'_inv_cont : Continuous (Equiv.ofBijective T' ⟨hT'_inj, hT'_surj⟩).symm := by
    let e := Equiv.ofBijective T' ⟨hT'_inj, hT'_surj⟩
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : e.symm ⁻¹' C = T' '' C := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hy; exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        have h1 : e.symm (T' x) = x := e.symm_apply_apply x
        rwa [h1]
    rw [hpre]
    have hsplit : T' '' C = T' '' (C ∩ (L 0 : Set E)) ∪ T' '' (C ∩ (L 0 : Set E)ᶜ) := by
      rw [← Set.image_union, Set.inter_union_compl]
    rw [hsplit]
    refine IsClosed.union ?_ ?_
    · exact ((hLcpt.inter_left hC).image hT'_cont).isClosed
    · have hid : T' '' (C ∩ (L 0 : Set E)ᶜ) = C ∩ (L 0 : Set E)ᶜ := by
        ext y
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_compl_iff]
        constructor
        · rintro ⟨x, ⟨hxC, hxL⟩, rfl⟩
          rw [hT'_off x hxL]; exact ⟨hxC, hxL⟩
        · rintro ⟨hyC, hyL⟩
          exact ⟨y, ⟨hyC, hyL⟩, hT'_off y hyL⟩
      rw [hid]
      exact hC.inter hLclopen.isOpen.isClosed_compl
  let hT'homeo : E ≃ₜ E := ⟨Equiv.ofBijective T' ⟨hT'_inj, hT'_surj⟩, hT'_cont, hT'_inv_cont⟩
  -- Compare `μ₁ = μ.restrict (L 0)` and `μ₂ = μ₁.map T'` using `eq_of_forall_vadd_coset`
  set μ₁ : Measure E := μ.restrict (L 0 : Set E)
  set μ₂ : Measure E := μ₁.map T'
  haveI : IsFiniteMeasure μ₁ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hLcpt.measure_lt_top⟩
  have hμ₁_compl : μ₁ (L 0 : Set E)ᶜ = 0 := by
    rw [Measure.restrict_apply (hLopen 0).isClosed_compl.measurableSet, Set.compl_inter_self,
      measure_empty]
  have hpreL0 : T' ⁻¹' (L 0 : Set E) = (L 0 : Set E) := by
    ext x
    simp only [Set.mem_preimage]
    by_cases hx : x ∈ (L 0 : Set E)
    · rw [hT'_on x hx]
      exact iff_of_true (hL0.symm ▸ hmaps (hL0 ▸ hx)) hx
    · rw [hT'_off x hx]
  have hμ₂_compl : μ₂ (L 0 : Set E)ᶜ = 0 := by
    rw [Measure.map_apply hT'_cont.measurable (hLopen 0).isClosed_compl.measurableSet,
      Set.preimage_compl, hpreL0]
    exact hμ₁_compl
  have hμ₁_coset : ∀ n, ∀ x ∈ L 0, μ₁ (x +ᵥ (L n : Set E)) = μ₁ (L n : Set E) := by
    intro n x hx
    have hsub1 : x +ᵥ (L n : Set E) ⊆ (L 0 : Set E) := by
      rintro _ ⟨y, hy, rfl⟩
      exact (L 0).add_mem hx (hLanti (Nat.zero_le n) hy)
    have hsub2 : (L n : Set E) ⊆ (L 0 : Set E) := fun y hy => hLanti (Nat.zero_le n) hy
    rw [Measure.restrict_apply ((hLopen n).vadd x).measurableSet,
      Measure.restrict_apply (hLopen n).measurableSet,
      Set.inter_eq_left.mpr hsub1, Set.inter_eq_left.mpr hsub2, measure_vadd]
  have hμ₂_coset : ∀ n, ∀ y ∈ L 0, μ₂ (y +ᵥ (L n : Set E)) = μ₂ (L n : Set E) := by
    intro n y hy
    obtain ⟨x, hx, hxy⟩ := hsurj y (hL0 ▸ (SetLike.mem_coe.mpr hy))
    have hxL : x ∈ L 0 := SetLike.mem_coe.mp (hL0.symm ▸ hx)
    have hsn : 0 < r / 2 ^ n := by positivity
    have hsnle : r / 2 ^ n ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
    have hLn_eq : (L n : Set E) = Metric.closedBall (0 : E) (r / 2 ^ n) := rfl
    have himg_cos : T' '' (x +ᵥ (L n : Set E)) = y +ᵥ (L n : Set E) := by
      have hsub : x +ᵥ (L n : Set E) ⊆ (L 0 : Set E) := by
        rintro _ ⟨u, hu, rfl⟩
        exact (L 0).add_mem hxL (hLanti (Nat.zero_le n) hu)
      have heq : T' '' (x +ᵥ (L n : Set E)) = T '' (x +ᵥ (L n : Set E)) :=
        Set.image_congr fun u hu => hT'_on u (hsub hu)
      rw [heq, ← hxy, hLn_eq]
      exact hcoset hsn hsnle x hx
    have himg_0 : T' '' (L n : Set E) = (L n : Set E) := by
      have hsub : (L n : Set E) ⊆ (L 0 : Set E) := fun u hu => hLanti (Nat.zero_le n) hu
      have heq : T' '' (L n : Set E) = T '' (L n : Set E) :=
        Set.image_congr fun u hu => hT'_on u (hsub hu)
      rw [heq, hLn_eq]
      simpa [hT0] using hcoset hsn hsnle 0 h0mem
    rw [Measure.map_apply hT'_cont.measurable ((hLopen n).vadd y).measurableSet,
      Measure.map_apply hT'_cont.measurable (hLopen n).measurableSet]
    conv_lhs => rw [← himg_cos, Set.preimage_image_eq _ hT'_inj]
    conv_rhs => rw [← himg_0, Set.preimage_image_eq _ hT'_inj]
    exact hμ₁_coset n x hxL
  have h0eq : μ₁ (L 0 : Set E) = μ₂ (L 0 : Set E) := by
    rw [Measure.map_apply hT'_cont.measurable (hLopen 0).measurableSet, hpreL0]
  have hμeq : μ₁ = μ₂ := Measure.eq_of_forall_vadd_coset L hLanti hLopen hLcpt hLbasis μ₁ μ₂
    hμ₁_compl hμ₂_compl hμ₁_coset hμ₂_coset h0eq
  refine ⟨r, hr, hiso, himg_ball, fun S hS hSm => ?_⟩
  have hS0 : S ⊆ (L 0 : Set E) := hL0.symm ▸ hS
  have hTS : T '' S = T' '' S := (Set.image_congr fun x hx => hT'_on x (hS0 hx)).symm
  have hTS_sub : T' '' S ⊆ (L 0 : Set E) := by
    rw [← hTS, hL0]
    exact (Set.image_mono hS).trans himg_ball.subset
  have hTS_meas : MeasurableSet (T' '' S) :=
    hT'homeo.measurableEmbedding.measurableSet_image.mpr hSm
  rw [hTS]
  refine ⟨hTS_meas, ?_⟩
  calc μ (T' '' S) = μ₁ (T' '' S) := by
        rw [Measure.restrict_apply hTS_meas, Set.inter_eq_left.mpr hTS_sub]
    _ = μ₂ (T' '' S) := by rw [← hμeq]
    _ = μ₁ (T' ⁻¹' (T' '' S)) := Measure.map_apply hT'_cont.measurable hTS_meas
    _ = μ₁ S := by rw [Set.preimage_image_eq S hT'_inj]
    _ = μ S := by rw [Measure.restrict_apply hSm, Set.inter_eq_left.mpr hS0]

/-- Every additive Haar measure on a `p`-adic field gives `{0}` measure `0`. -/
private theorem measure_singleton_zero_eq_zero [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] : μ ({0} : Set F) = 0 := by
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one F
  have hne : c ≠ 0 := norm_pos_iff.mp hc0
  have hlt : absF c < 1 := absF_lt_one_of_norm_lt_one hc1
  have hsmul : c • ({0} : Set F) = ({0} : Set F) := by simp
  have h := absF_haar μ hne ({0} : Set F)
  rw [hsmul] at h
  have hfin : μ ({0} : Set F) ≠ ⊤ := (isCompact_singleton.measure_lt_top (μ := μ)).ne
  by_contra h0
  have h1 : ENNReal.ofReal (absF c) = 1 := (ENNReal.mul_eq_right h0 hfin).mp h.symm
  rw [ENNReal.ofReal_eq_one] at h1
  linarith

/-- Multiplicative Haar measure `|t|⁻¹ dt` on `Fˣ`, pulled back from `F`. -/
private def mulHaarF [MeasurableSpace F] [MeasurableSpace Fˣ] (μF : Measure F) : Measure Fˣ :=
  (μF.withDensity fun t : F => ENNReal.ofReal (absF t)⁻¹).comap (Units.val : Fˣ → F)

private theorem isOpenEmbedding_unitsVal_F :
    Topology.IsOpenEmbedding (Units.val : Fˣ → F) :=
  IsOpenUnits.isOpenEmbedding_unitsVal

private theorem measurableEmbedding_unitsVal_F [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] :
    MeasurableEmbedding (Units.val : Fˣ → F) :=
  (isOpenEmbedding_unitsVal_F (F := F)).measurableEmbedding

private theorem mulHaarF_apply [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Fˣ]
    [BorelSpace Fˣ] (μF : Measure F) {s : Set Fˣ} (hs : MeasurableSet s) :
    mulHaarF μF s = ∫⁻ x in (Units.val : Fˣ → F) '' s, ENNReal.ofReal (absF x)⁻¹ ∂μF := by
  have hemb := measurableEmbedding_unitsVal_F (F := F)
  rw [mulHaarF, hemb.comap_apply, withDensity_apply _ (hemb.measurableSet_image.mpr hs)]

private theorem isHaarMeasure_mulHaarF [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Fˣ]
    [BorelSpace Fˣ] (μF : Measure F) [μF.IsAddHaarMeasure] :
    (mulHaarF μF).IsHaarMeasure := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hopen := isOpenEmbedding_unitsVal_F (F := F)
  have hemb := measurableEmbedding_unitsVal_F (F := F)
  have hd_meas : Measurable fun t : F => ENNReal.ofReal (absF t)⁻¹ :=
    ENNReal.measurable_ofReal.comp continuous_absF.measurable.inv
  refine
    { toIsFiniteMeasureOnCompacts := ⟨fun K hK => ?_⟩
      toIsMulLeftInvariant := ⟨fun a => ?_⟩
      toIsOpenPosMeasure := ⟨fun U hU hUne => ?_⟩ }
  · have hKc : IsCompact ((Units.val : Fˣ → F) '' K) := hK.image Units.continuous_val
    have hcont : ContinuousOn (fun x : F => (absF x)⁻¹) ((Units.val : Fˣ → F) '' K) := by
      rintro _ ⟨u, -, rfl⟩
      exact ((continuousAt_absF u.ne_zero).inv₀ (absF_pos u.ne_zero).ne').continuousWithinAt
    rcases ((Units.val : Fˣ → F) '' K).eq_empty_or_nonempty with hemp | hne
    · have hKemp : K = ∅ := Set.image_eq_empty.mp hemp
      simp [hKemp]
    · obtain ⟨x₀, -, hmax⟩ := hKc.exists_isMaxOn hne hcont
      rw [mulHaarF_apply μF hK.isClosed.measurableSet]
      calc ∫⁻ x in (Units.val : Fˣ → F) '' K, ENNReal.ofReal (absF x)⁻¹ ∂μF
          ≤ ∫⁻ _ in (Units.val : Fˣ → F) '' K, ENNReal.ofReal (absF x₀)⁻¹ ∂μF :=
            setLIntegral_mono' (hKc.isClosed.measurableSet) fun x hx =>
              ENNReal.ofReal_le_ofReal (hmax hx)
        _ = ENNReal.ofReal (absF x₀)⁻¹ * μF ((Units.val : Fˣ → F) '' K) := by
            rw [setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKc.measure_lt_top
  · ext s hs
    rw [Measure.map_apply (measurable_const_mul a) hs,
      mulHaarF_apply μF ((measurable_const_mul a) hs), mulHaarF_apply μF hs]
    set c : F := ((a⁻¹ : Fˣ) : F)
    have hc : c ≠ 0 := a⁻¹.ne_zero
    have himg : (Units.val : Fˣ → F) '' ((fun x : Fˣ => a * x) ⁻¹' s) =
        c • ((Units.val : Fˣ → F) '' s) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨(a * u : Fˣ), ⟨a * u, hu, rfl⟩, ?_⟩
        simp [c, ← mul_assoc]
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨a⁻¹ * v, by simpa using hv, ?_⟩
        simp [c]
    rw [himg]
    have hsm := map_addHaar_smul_absF μF hc
    have hmeas_sm : Measurable (fun y : F => c • y) := continuous_const_smul c |>.measurable
    have hset : MeasurableSet ((Units.val : Fˣ → F) '' s) := hemb.measurableSet_image.mpr hs
    have hsetc : MeasurableSet (c • ((Units.val : Fˣ → F) '' s)) :=
      (Homeomorph.smulOfNeZero c hc).measurableEmbedding.measurableSet_image.mpr hset
    have hmap_int : ∫⁻ y, (c • ((Units.val : Fˣ → F) '' s)).indicator
          (fun x => ENNReal.ofReal (absF x)⁻¹) (c • y) ∂μF =
        ENNReal.ofReal (absF c)⁻¹ *
          ∫⁻ x, (c • ((Units.val : Fˣ → F) '' s)).indicator
            (fun x => ENNReal.ofReal (absF x)⁻¹) x ∂μF := by
      have h1 := lintegral_map (μ := μF) (hd_meas.indicator hsetc) hmeas_sm
      rw [hsm, Module.finrank_self, pow_one, lintegral_smul_measure] at h1
      rw [← h1]
      rfl
    have hind : (fun y : F => (c • ((Units.val : Fˣ → F) '' s)).indicator
          (fun x => ENNReal.ofReal (absF x)⁻¹) (c • y)) =
        fun y => ENNReal.ofReal (absF c)⁻¹ *
          ((Units.val : Fˣ → F) '' s).indicator (fun x => ENNReal.ofReal (absF x)⁻¹) y := by
      funext y
      by_cases hy : y ∈ (Units.val : Fˣ → F) '' s
      · have hcy : c • y ∈ c • ((Units.val : Fˣ → F) '' s) := Set.smul_mem_smul_set hy
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hcy]
        simp only [smul_eq_mul, absF_mul, mul_inv]
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr (absF_nonneg c))]
      · have hcy : c • y ∉ c • ((Units.val : Fˣ → F) '' s) := fun h => by
          obtain ⟨z, hz, hzc⟩ := h
          exact hy ((smul_right_injective F hc hzc) ▸ hz)
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hcy, mul_zero]
    rw [hind, lintegral_const_mul _ (hd_meas.indicator hset)] at hmap_int
    have hcpos : ENNReal.ofReal (absF c)⁻¹ ≠ 0 := by
      simp [absF_pos hc]
    have hctop : ENNReal.ofReal (absF c)⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
    have heq := (ENNReal.mul_right_inj hcpos hctop).mp hmap_int
    rw [← lintegral_indicator hsetc, ← lintegral_indicator hset]
    exact heq.symm
  · obtain ⟨u, hu⟩ := hUne
    have hUopen : IsOpen ((Units.val : Fˣ → F) '' U) := hopen.isOpenMap U hU
    have hev : ∀ᶠ x in 𝓝 (u : F), absF x = absF (u : F) := eventually_absF_eq u.ne_zero
    obtain ⟨V, hVnhds, hVeq⟩ := hev.exists_mem
    set W : Set F := interior (((Units.val : Fˣ → F) '' U) ∩ V)
    have hWopen : IsOpen W := isOpen_interior
    have huW : (u : F) ∈ W := mem_interior_iff_mem_nhds.mpr
      (inter_mem (hUopen.mem_nhds ⟨u, hu, rfl⟩) hVnhds)
    have hWsub : W ⊆ (Units.val : Fˣ → F) '' U := interior_subset.trans Set.inter_subset_left
    have hWpos : 0 < μF W := hWopen.measure_pos μF ⟨(u : F), huW⟩
    rw [mulHaarF_apply μF hU.measurableSet]
    have hle : ENNReal.ofReal (absF (u : F))⁻¹ * μF W ≤
        ∫⁻ x in (Units.val : Fˣ → F) '' U, ENNReal.ofReal (absF x)⁻¹ ∂μF := by
      calc ENNReal.ofReal (absF (u : F))⁻¹ * μF W
          = ∫⁻ _ in W, ENNReal.ofReal (absF (u : F))⁻¹ ∂μF := (setLIntegral_const W _).symm
        _ = ∫⁻ x in W, ENNReal.ofReal (absF x)⁻¹ ∂μF := setLIntegral_congr_fun hWopen.measurableSet
            fun x hx => by rw [hVeq x (interior_subset hx).2]
        _ ≤ ∫⁻ x in (Units.val : Fˣ → F) '' U, ENNReal.ofReal (absF x)⁻¹ ∂μF :=
            lintegral_mono_set hWsub
    exact (lt_of_lt_of_le (ENNReal.mul_pos (by simp [absF_pos u.ne_zero]) hWpos.ne') hle).ne'

/-- Inversion change of variables on `F`: `∫⁻ |t|⁻² g(t⁻¹) dt = ∫⁻ g(t) dt`. -/
private theorem lintegral_inv_mul_absF_sq_inv [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] {g : F → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, ENNReal.ofReal (absF t ^ 2)⁻¹ * g t⁻¹ ∂μF = ∫⁻ t, g t ∂μF := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  letI : MeasurableSpace Fˣ := borel Fˣ
  haveI : BorelSpace Fˣ := ⟨rfl⟩
  have hopen := isOpenEmbedding_unitsVal_F (F := F)
  have hemb := measurableEmbedding_unitsVal_F (F := F)
  haveI : LocallyCompactSpace Fˣ := hopen.locallyCompactSpace
  haveI : SecondCountableTopology Fˣ := hopen.isEmbedding.secondCountableTopology
  haveI : T2Space Fˣ := hopen.isEmbedding.t2Space
  haveI : (mulHaarF μF).IsHaarMeasure := isHaarMeasure_mulHaarF μF
  haveI : (mulHaarF μF).IsInvInvariant := inferInstance
  have habs_meas : Measurable fun t : F => ENNReal.ofReal (absF t) :=
    ENNReal.measurable_ofReal.comp continuous_absF.measurable
  have hd_meas : Measurable fun t : F => ENNReal.ofReal (absF t)⁻¹ :=
    ENNReal.measurable_ofReal.comp continuous_absF.measurable.inv
  have hinv := lintegral_inv_eq_self (μ := mulHaarF μF)
    (fun u : Fˣ => ENNReal.ofReal (absF (u : F)) * g (u : F))
  -- Direct calculation via `Measure.map_comap`
  have hmap_eq : (mulHaarF μF).map (Units.val : Fˣ → F) =
      μF.withDensity fun t => ENNReal.ofReal (absF t)⁻¹ := by
    ext s hs
    rw [Measure.map_apply hemb.measurable hs, mulHaarF_apply μF (hemb.measurable hs),
      withDensity_apply _ hs]
    have himg : (Units.val : Fˣ → F) '' ((Units.val : Fˣ → F) ⁻¹' s) = s \ {0} := by
      ext t
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_diff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨hu, u.ne_zero⟩
      · rintro ⟨ht, hne⟩; exact ⟨Units.mk0 t hne, ht, rfl⟩
    rw [himg]
    exact setLIntegral_congr (diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right
      (measure_singleton_zero_eq_zero μF)))
  have hrhs : ∫⁻ u : Fˣ, ENNReal.ofReal (absF (u : F)) * g (u : F) ∂(mulHaarF μF) =
      ∫⁻ t : F, g t ∂μF := by
    have h1 := lintegral_map (μ := mulHaarF μF) (habs_meas.mul hg) hemb.measurable
    rw [hmap_eq, lintegral_withDensity_eq_lintegral_mul _ hd_meas (habs_meas.mul hg)] at h1
    simp only [Pi.mul_apply] at h1
    rw [← h1]
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ t ∂μF, t ≠ 0 := by
      rw [ae_iff]; simpa using measure_singleton_zero_eq_zero μF
    filter_upwards [hne] with t ht
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (absF_nonneg t)),
      inv_mul_cancel₀ (absF_pos ht).ne', ENNReal.ofReal_one, one_mul]
  have hlhs : ∫⁻ u : Fˣ, ENNReal.ofReal (absF ((u⁻¹ : Fˣ) : F)) * g ((u⁻¹ : Fˣ) : F) ∂(mulHaarF μF) =
      ∫⁻ t : F, ENNReal.ofReal (absF t ^ 2)⁻¹ * g t⁻¹ ∂μF := by
    have hmeas_lhs : Measurable fun t : F => ENNReal.ofReal (absF t⁻¹) * g t⁻¹ :=
      (habs_meas.comp measurable_inv).mul (hg.comp measurable_inv)
    have h1 := lintegral_map (μ := mulHaarF μF) hmeas_lhs hemb.measurable
    rw [hmap_eq, lintegral_withDensity_eq_lintegral_mul _ hd_meas hmeas_lhs] at h1
    simp only [Pi.mul_apply] at h1
    have h2 : ∫⁻ u : Fˣ, ENNReal.ofReal (absF ((u⁻¹ : Fˣ) : F)) * g ((u⁻¹ : Fˣ) : F) ∂(mulHaarF μF) =
        ∫⁻ u : Fˣ, ENNReal.ofReal (absF (u : F)⁻¹) * g (u : F)⁻¹ ∂(mulHaarF μF) := by
      refine lintegral_congr fun u => ?_
      simp [Units.val_inv_eq_inv_val]
    rw [h2, ← h1]
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ t ∂μF, t ≠ 0 := by
      rw [ae_iff]; simpa using measure_singleton_zero_eq_zero μF
    filter_upwards [hne] with t ht
    rw [← mul_assoc, absF_inv, ← ENNReal.ofReal_mul (inv_nonneg.mpr (absF_nonneg t)),
      ← mul_inv, ← sq]
  rw [← hlhs, ← hrhs]
  exact hinv

/-! #### Fourier transform of test functions and products of self-dual measures -/

private theorem norm_addChar_apply (ψ : NontrivialAddChar F) (t : F) :
    ‖(ψ t : ℂ)‖ = 1 :=
  Circle.norm_coe (ψ.toAddChar t)

private theorem continuous_addChar_val (ψ : NontrivialAddChar F) :
    Continuous (fun t : F => (ψ t : ℂ)) :=
  continuous_subtype_val.comp ψ.continuous

private theorem continuous_fourierWRT {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
    (B : LinearMap.BilinForm F V) (ψ : NontrivialAddChar F) {f : V → ℂ} (hf : IsTestFn f) :
    Continuous (fourierWRT μ B ψ f) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI := IsModuleTopology.isTopologicalAddGroup F V
  haveI := TauCeti.ModuleTopology.locallyCompactSpace (Module.finBasis F V)
  haveI := secondCountableTopology_of_finiteDimensional F V
  haveI : T2Space V := (TauCeti.ModuleTopology.equivFunHomeomorph (Module.finBasis F V)).isEmbedding.t2Space
  -- Uniform bound on compact support `K = tsupport f`
  set K : Set V := tsupport f
  have hKc : IsCompact K := hf.2
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : V, ‖f X‖ ≤ K.indicator (fun _ => C) X := by
    rcases K.eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, le_rfl, fun X => ?_⟩
      have h0 : f X = 0 := image_eq_zero_of_notMem_tsupport (by
        change X ∉ K; rw [hemp]; exact Set.notMem_empty X)
      simp [h0]
    · obtain ⟨x₀, -, hmax⟩ := hKc.exists_isMaxOn hne hf.1.continuous.norm.continuousOn
      refine ⟨‖f x₀‖, norm_nonneg _, fun X => ?_⟩
      by_cases hX : X ∈ K
      · rw [Set.indicator_of_mem hX]; exact hmax hX
      · rw [Set.indicator_of_notMem hX, image_eq_zero_of_notMem_tsupport hX, norm_zero]
  have hBcont : ∀ X : V, Continuous (fun Y : V => B X Y) := fun X =>
    IsModuleTopology.continuous_of_linearMap (B X)
  have hBcont' : ∀ Y : V, Continuous (fun X : V => B X Y) := fun Y =>
    IsModuleTopology.continuous_of_linearMap (B.flip Y)
  have hbound_int : Integrable (K.indicator (fun _ : V => C)) μ :=
    (integrableOn_const hKc.measure_lt_top.ne).integrable_indicator hKc.isClosed.measurableSet
  refine MeasureTheory.continuous_of_dominated
    (F := fun Y X => f X * ψ (B X Y)) (bound := K.indicator (fun _ => C)) ?_ ?_ hbound_int ?_
  · intro Y
    exact (hf.1.continuous.mul ((continuous_addChar_val ψ).comp (hBcont' Y))).aestronglyMeasurable
  · intro Y
    refine Filter.Eventually.of_forall fun X => ?_
    rw [norm_mul, norm_addChar_apply, mul_one]
    exact hC X
  · refine Filter.Eventually.of_forall fun X => ?_
    exact continuous_const.mul ((continuous_addChar_val ψ).comp (hBcont X))

private theorem hasCompactSupport_fourierWRT {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
    {B : LinearMap.BilinForm F V} (hB : B.Nondegenerate) (ψ : NontrivialAddChar F)
    {f : V → ℂ} (hf : IsTestFn f) : HasCompactSupport (fourierWRT μ B ψ f) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI := IsModuleTopology.isTopologicalAddGroup F V
  haveI : ContinuousSMul F V := IsModuleTopology.toContinuousSMul F V
  haveI := TauCeti.ModuleTopology.locallyCompactSpace (Module.finBasis F V)
  haveI := secondCountableTopology_of_finiteDimensional F V
  -- Pick `a : F` with `ψ a ≠ 1`
  obtain ⟨a, ha⟩ : ∃ a : F, ψ a ≠ 1 := by
    by_contra h
    push_neg at h
    apply ψ.ne_one
    ext t
    simpa [NontrivialAddChar.toFun] using h t
  -- Open translation stabilizer `S` of `f`
  set S : Set V := (TauCeti.addRightTranslationStabilizer f : Set V)
  have hSopen : IsOpen S := TauCeti.isOpen_addRightTranslationStabilizer_of_hasCompactSupport hf.1 hf.2
  have hS0 : (0 : V) ∈ S := (TauCeti.addRightTranslationStabilizer f).zero_mem
  have hSnhds : S ∈ 𝓝 (0 : V) := hSopen.mem_nhds hS0
  -- If `f̂(Y) ≠ 0`, then `ψ (B l Y) = 1` for every `l ∈ S`
  have hperp : ∀ Y : V, fourierWRT μ B ψ f Y ≠ 0 → ∀ l ∈ S, ψ (B l Y) = 1 := by
    intro Y hY l hl
    have hshift : fourierWRT μ B ψ f Y = ψ (B l Y) * fourierWRT μ B ψ f Y := by
      unfold fourierWRT
      conv_lhs => rw [← integral_add_right_eq_self (μ := μ) (fun X => f X * ψ (B X Y)) l]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
      dsimp only
      have hfl : f (X + l) = f X := hl X
      rw [hfl, map_add, LinearMap.add_apply, NontrivialAddChar.map_add]
      ring
    exact mul_right_cancel₀ hY (hshift.symm.trans (one_mul _).symm)
  -- Basis `b` and radius `δ > 0` such that `‖c‖ ≤ δ → c • b i ∈ S`
  let b := Module.finBasis F V
  have hδ_each : ∀ i : Fin (Module.finrank F V),
      ∃ δ : ℝ, 0 < δ ∧ ∀ c : F, ‖c‖ ≤ δ → c • b i ∈ S := by
    intro i
    have hcont : Continuous (fun c : F => c • b i) := continuous_id.smul continuous_const
    have hpre : (fun c : F => c • b i) ⁻¹' S ∈ 𝓝 (0 : F) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hSnhds)
    obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨ε / 2, half_pos hε, fun c hc => hεS ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact hc.trans_lt (half_lt_self hε)
  choose δ hδpos hδS using hδ_each
  by_cases hdim : Module.finrank F V = 0
  · haveI : Subsingleton V := Module.finrank_zero_iff.mp hdim
    exact HasCompactSupport.of_compactSpace _
  haveI : Nonempty (Fin (Module.finrank F V)) := ⟨⟨0, Nat.pos_of_ne_zero hdim⟩⟩
  set δmin : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff _).mpr fun i _ => hδpos i
  have hδmin_S : ∀ i (c : F), ‖c‖ ≤ δmin → c • b i ∈ S := fun i c hc =>
    hδS i c (hc.trans (Finset.inf'_le δ (Finset.mem_univ i)))
  -- Linear equivalence `L : V ≃ₗ[F] (Fin d → F)` given by `L Y i = B (b i) Y`
  let L : V →ₗ[F] (Fin (Module.finrank F V) → F) :=
    LinearMap.pi fun i => B (b i)
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro Y hY
    refine hB.2 Y fun X => ?_
    rw [← b.sum_repr X, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hi : B (b i) Y = 0 := congrFun hY i
    rw [hi, mul_zero]
  have hLbij : Function.Bijective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hLinj
    |> fun hsurj => ⟨hLinj, hsurj⟩
  let eL : V ≃ₗ[F] (Fin (Module.finrank F V) → F) := LinearEquiv.ofBijective L hLbij
  let hL : V ≃ₜ (Fin (Module.finrank F V) → F) :=
    { toEquiv := eL.toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap eL.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap eL.symm.toLinearMap }
  -- Support is contained in `hL ⁻¹' closedBall 0 (‖a‖ / δmin)`
  have hK : IsCompact (hL ⁻¹' Metric.closedBall (0 : Fin (Module.finrank F V) → F) (‖a‖ / δmin)) :=
    hL.isCompact_preimage.mpr (isCompact_closedBall _ _)
  refine HasCompactSupport.of_support_subset_isCompact hK fun Y hY => ?_
  rw [Set.mem_preimage, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  by_contra hgt
  push_neg at hgt
  have hLY_ne : B (b i) Y ≠ 0 := by
    intro h0
    have hnorm0 : ‖hL Y i‖ = 0 := by show ‖B (b i) Y‖ = 0; simp [h0]
    have hnonneg : (0 : ℝ) ≤ ‖a‖ / δmin := by positivity
    linarith
  set c : F := a / B (b i) Y
  have hc_norm : ‖c‖ ≤ δmin := by
    rw [norm_div]
    have hpos : (0 : ℝ) < ‖B (b i) Y‖ := norm_pos_iff.mpr hLY_ne
    have hgt' : ‖a‖ / δmin < ‖B (b i) Y‖ := hgt
    rw [div_le_iff₀ hpos]
    rw [div_lt_iff₀ hδmin_pos] at hgt'
    linarith
  have hmemS : c • b i ∈ S := hδmin_S i c hc_norm
  have h1 := hperp Y hY (c • b i) hmemS
  have hBc : B (c • b i) Y = a := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hLY_ne]
  rw [hBc] at h1
  exact ha h1

/-- Direct sum of two bilinear forms on `V₁ × V₂`. -/
private def bilinProd {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂]
    (B₁ : LinearMap.BilinForm F V₁) (B₂ : LinearMap.BilinForm F V₂) :
    LinearMap.BilinForm F (V₁ × V₂) :=
  B₁.compl₁₂ (LinearMap.fst F V₁ V₂) (LinearMap.fst F V₁ V₂) +
    B₂.compl₁₂ (LinearMap.snd F V₁ V₂) (LinearMap.snd F V₁ V₂)

private lemma bilinProd_apply {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂]
    (B₁ : LinearMap.BilinForm F V₁) (B₂ : LinearMap.BilinForm F V₂)
    (x y : V₁ × V₂) : bilinProd B₁ B₂ x y = B₁ x.1 y.1 + B₂ x.2 y.2 := rfl

private theorem bilinProd_nondegenerate {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂]
    {B₁ : LinearMap.BilinForm F V₁} {B₂ : LinearMap.BilinForm F V₂}
    (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate) :
    (bilinProd B₁ B₂).Nondegenerate := by
  refine ⟨fun x hx => Prod.ext (hB₁.1 x.1 fun y₁ => ?_) (hB₂.1 x.2 fun y₂ => ?_),
    fun y hy => Prod.ext (hB₁.2 y.1 fun x₁ => ?_) (hB₂.2 y.2 fun x₂ => ?_)⟩
  · simpa [bilinProd_apply] using hx (y₁, 0)
  · simpa [bilinProd_apply] using hx (0, y₂)
  · simpa [bilinProd_apply] using hy (x₁, 0)
  · simpa [bilinProd_apply] using hy (0, x₂)

/-- Product of two self-dual measures is self-dual for the orthogonal sum bilinear form. -/
private theorem isSelfDual_prod {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [FiniteDimensional F V₁] [TopologicalSpace V₁] [IsModuleTopology F V₁]
    [MeasurableSpace V₁] [BorelSpace V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂] [TopologicalSpace V₂]
    [IsModuleTopology F V₂] [MeasurableSpace V₂] [BorelSpace V₂]
    {B₁ : LinearMap.BilinForm F V₁} {B₂ : LinearMap.BilinForm F V₂}
    (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate) {ψ : NontrivialAddChar F}
    {μ₁ : Measure V₁} {μ₂ : Measure V₂}
    (hμ₁ : IsSelfDual μ₁ B₁ ψ) (hμ₂ : IsSelfDual μ₂ B₂ ψ) :
    IsSelfDual (μ₁.prod μ₂) (bilinProd B₁ B₂) ψ := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI := IsModuleTopology.isTopologicalAddGroup F V₁
  haveI := IsModuleTopology.isTopologicalAddGroup F V₂
  haveI := TauCeti.ModuleTopology.locallyCompactSpace (Module.finBasis F V₁)
  haveI := TauCeti.ModuleTopology.locallyCompactSpace (Module.finBasis F V₂)
  haveI := secondCountableTopology_of_finiteDimensional F V₁
  haveI := secondCountableTopology_of_finiteDimensional F V₂
  haveI := hμ₁.1
  haveI := hμ₂.1
  refine ⟨inferInstance, fun f hf Z => ?_⟩
  have hBprod_nd : (bilinProd B₁ B₂).Nondegenerate := bilinProd_nondegenerate hB₁ hB₂
  -- `f̂` is continuous with compact support, hence integrable on `V₁ × V₂`
  have hf_hat_cont : Continuous (fourierWRT (μ₁.prod μ₂) (bilinProd B₁ B₂) ψ f) :=
    continuous_fourierWRT (bilinProd B₁ B₂) ψ hf
  have hf_hat_cpt : HasCompactSupport (fourierWRT (μ₁.prod μ₂) (bilinProd B₁ B₂) ψ f) :=
    hasCompactSupport_fourierWRT hBprod_nd ψ hf
  have hBcont : Continuous (fun Y : V₁ × V₂ => bilinProd B₁ B₂ Z Y) :=
    IsModuleTopology.continuous_of_linearMap (bilinProd B₁ B₂ Z)
  have hout_int : Integrable (fun Y : V₁ × V₂ =>
      fourierWRT (μ₁.prod μ₂) (bilinProd B₁ B₂) ψ f Y * ψ (-(bilinProd B₁ B₂ Z Y)))
      (μ₁.prod μ₂) :=
    (hf_hat_cont.mul ((continuous_addChar_val ψ).comp hBcont.neg)).integrable_of_hasCompactSupport
      hf_hat_cpt.mul_right
  -- Express `f̂(y₁, y₂)` as iterated Fourier transform
  set F₂ : V₁ → V₂ → ℂ := fun x₁ y₂ => fourierWRT μ₂ B₂ ψ (fun x₂ => f (x₁, x₂)) y₂
  have hf_hat_eq : ∀ y₁ y₂,
      fourierWRT (μ₁.prod μ₂) (bilinProd B₁ B₂) ψ f (y₁, y₂) =
        fourierWRT μ₁ B₁ ψ (fun x₁ => F₂ x₁ y₂) y₁ := by
    intro y₁ y₂
    have hB_in : Continuous (fun X : V₁ × V₂ => bilinProd B₁ B₂ X (y₁, y₂)) :=
      IsModuleTopology.continuous_of_linearMap ((bilinProd B₁ B₂).flip (y₁, y₂))
    have hin_int : Integrable (fun X : V₁ × V₂ => f X * ψ (bilinProd B₁ B₂ X (y₁, y₂)))
        (μ₁.prod μ₂) :=
      (hf.1.continuous.mul ((continuous_addChar_val ψ).comp hB_in)).integrable_of_hasCompactSupport
        hf.2.mul_right
    unfold fourierWRT
    rw [integral_prod _ hin_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ => ?_)
    simp only [F₂, fourierWRT, bilinProd_apply, NontrivialAddChar.map_add, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₂ => ?_)
    ring
  -- For fixed `y₂`, `x₁ ↦ F₂ x₁ y₂` is a test function on `V₁`
  have hF₂_test : ∀ y₂, IsTestFn (fun x₁ => F₂ x₁ y₂) := by
    intro y₂
    refine ⟨?_, ?_⟩
    · have hev := TauCeti.eventually_forall_apply_addAct_eq_of_hasCompactSupport (G := V₁)
        hf.1 hf.2 (act := fun p v => (p.1 + v, p.2)) (by fun_prop) (fun p => by simp)
        (fun p v => by simp)
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₁ => ?_
      have ht : Tendsto (fun x₁' : V₁ => x₁' - x₁) (𝓝 x₁) (𝓝 0) :=
        (continuous_id.sub continuous_const).tendsto' x₁ 0 (sub_self x₁)
      filter_upwards [ht hev] with x₁' hx₁'
      simp only [F₂, fourierWRT]
      congr 1; funext x₂
      have := hx₁' (x₁, x₂)
      congr 1
      simpa using this
    · refine HasCompactSupport.intro (hf.2.isCompact.image continuous_fst) fun x₁ hx₁ => ?_
      simp only [F₂, fourierWRT]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x₂ => ?_)
      have h0 : f (x₁, x₂) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx₁ ⟨(x₁, x₂), h, rfl⟩
      simp [h0]
  -- For fixed `x₁`, `x₂ ↦ f (x₁, x₂)` is a test function on `V₂`
  have hf_slice : ∀ x₁, IsTestFn (fun x₂ => f (x₁, x₂)) := by
    intro x₁
    refine ⟨hf.1.comp_continuous (continuous_const.prodMk continuous_id), ?_⟩
    refine HasCompactSupport.intro (hf.2.isCompact.image continuous_snd) fun x₂ hx₂ => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => hx₂ ⟨(x₁, x₂), h, rfl⟩
  -- Apply Fubini (`integral_prod_symm`) and the two 1D inversions
  rw [integral_prod_symm _ hout_int]
  calc ∫ y₂, (∫ y₁, fourierWRT (μ₁.prod μ₂) (bilinProd B₁ B₂) ψ f (y₁, y₂) *
          ψ (-(bilinProd B₁ B₂ Z (y₁, y₂))) ∂μ₁) ∂μ₂
      = ∫ y₂, (∫ y₁, fourierWRT μ₁ B₁ ψ (fun x₁ => F₂ x₁ y₂) y₁ * ψ (-(B₁ Z.1 y₁)) ∂μ₁) *
          ψ (-(B₂ Z.2 y₂)) ∂μ₂ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y₂ => ?_)
        dsimp only
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y₁ => ?_)
        dsimp only
        rw [hf_hat_eq y₁ y₂, bilinProd_apply, neg_add, NontrivialAddChar.map_add]
        ring
    _ = ∫ y₂, F₂ Z.1 y₂ * ψ (-(B₂ Z.2 y₂)) ∂μ₂ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y₂ => ?_)
        dsimp only
        rw [hμ₁.2 _ (hF₂_test y₂) Z.1]
    _ = f Z := hμ₂.2 _ (hf_slice Z.1) Z.2

/-- The standard pairing `(x, y) ↦ x * y` on `F` is nondegenerate. -/
private theorem mul_nondegenerate : (LinearMap.mul F F).Nondegenerate :=
  ⟨fun x hx => by simpa using hx 1, fun y hy => by simpa using hy 1⟩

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
  set Bstd := bilinProd (LinearMap.mul F F) (LinearMap.mul F F)
  have hsd_std : IsSelfDual (μF.prod μF) Bstd ψ :=
    isSelfDual_prod mul_nondegenerate mul_nondegenerate hμF hμF
  set c : NNReal := Real.toNNReal (absF (2 : F))
  have hc_val : (c : ℝ) = absF (2 : F) := Real.coe_toNNReal _ (absF_nonneg _)
  have hc0 : c ≠ 0 := by
    intro h
    have : absF (2 : F) = 0 := by rw [← hc_val, h]; rfl
    exact (absF_pos (two_ne_zero : (2 : F) ≠ 0)).ne' this
  -- Linear homeomorphism `e (h, f) = (2 f, -2 h)` intertwining `symp2Form` and `Bstd`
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
    simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_pow, hc_val,
      Real.coe_toNNReal _ (inv_nonneg.mpr (absF_nonneg _)), sq, mul_inv]
  refine ⟨Measure.IsAddHaarMeasure.nnreal_smul (μF.prod μF) hc0, fun f hf Z => ?_⟩
  have hfour : ∀ Y, fourierWRT (c • (μF.prod μF)) symp2Form ψ f Y =
      ((c : ℝ) : ℂ) * fourierWRT (μF.prod μF) Bstd ψ f (e Y) := fun Y => by
    unfold fourierWRT
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    dsimp only
    rw [hBe X Y]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  simp only [hfour, hBe, mul_assoc]
  rw [integral_const_mul]
  have hch := integral_map_equiv e.toMeasurableEquiv
    (fun W : F × F => fourierWRT (μF.prod μF) Bstd ψ f W * ψ (-(Bstd Z W))) (μ := μF.prod μF)
  change ∫ W, fourierWRT (μF.prod μF) Bstd ψ f W * ψ (-(Bstd Z W)) ∂((μF.prod μF).map e) =
      ∫ W, fourierWRT (μF.prod μF) Bstd ψ f (e W) * ψ (-(Bstd Z (e W))) ∂(μF.prod μF) at hch
  rw [hmap_e, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul] at hch
  rw [← hch, hsd_std.2 f hf Z, ← mul_assoc, ← mul_assoc]
  have hc_cancel : ((c : ℝ) : ℂ) * ((c : ℝ) : ℂ) * ((((c ^ 2)⁻¹ : ℝ≥0) : ℝ) : ℂ) = 1 := by
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc0
    push_cast
    field_simp [hcR]
  rw [hc_cancel, one_mul]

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
  set B₂ := bilinProd (LinearMap.mul F F) (LinearMap.mul F F)
  set Bstd := bilinProd (LinearMap.mul F F) B₂
  have hsd₂ : IsSelfDual (μF.prod μF) B₂ ψ :=
    isSelfDual_prod mul_nondegenerate mul_nondegenerate hμF hμF
  have hsd_std : IsSelfDual (μF.prod (μF.prod μF)) Bstd ψ :=
    isSelfDual_prod mul_nondegenerate (bilinProd_nondegenerate mul_nondegenerate mul_nondegenerate)
      hμF hsd₂
  haveI : (μF.prod (μF.prod μF)).IsAddHaarMeasure := hsd_std.1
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
  refine ⟨Measure.IsAddHaarMeasure.nnreal_smul (μF.prod (μF.prod μF)) hc0, fun f hf Z => ?_⟩
  have hfour : ∀ Y, fourierWRT (c • (μF.prod (μF.prod μF))) sl2ProdForm ψ f Y =
      ((c : ℝ) : ℂ) * fourierWRT (μF.prod (μF.prod μF)) Bstd ψ f (e Y) := fun Y => by
    unfold fourierWRT
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    dsimp only
    rw [hBe X Y]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  simp only [hfour, hBe, mul_assoc]
  rw [integral_const_mul]
  have hch := integral_map_equiv e.toMeasurableEquiv
    (fun W : F × (F × F) => fourierWRT (μF.prod (μF.prod μF)) Bstd ψ f W * ψ (-(Bstd Z W)))
    (μ := μF.prod (μF.prod μF))
  change ∫ W, fourierWRT (μF.prod (μF.prod μF)) Bstd ψ f W * ψ (-(Bstd Z W))
        ∂((μF.prod (μF.prod μF)).map e) =
      ∫ W, fourierWRT (μF.prod (μF.prod μF)) Bstd ψ f (e W) * ψ (-(Bstd Z (e W)))
        ∂(μF.prod (μF.prod μF)) at hch
  rw [hmap_e, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul] at hch
  rw [← hch, hsd_std.2 f hf Z, ← mul_assoc, ← mul_assoc]
  have hc_cancel : ((c : ℝ) : ℂ) * ((c : ℝ) : ℂ) * ((((c ^ 2)⁻¹ : ℝ≥0) : ℝ) : ℂ) = 1 := by
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc0
    push_cast
    field_simp [hcR]
  rw [hc_cancel, one_mul]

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
    · push_neg at hb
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
    isClosed_singleton.preimage (continuous_subtype_val.matrix_det)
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

/-- The self-dual additive Haar measure on `F` for `(x, y) ↦ ψ(x y)` (with the Borel σ-algebra). -/
private def selfDualField [MeasurableSpace F] [BorelSpace F] (ψ : NontrivialAddChar F) :
    Measure F :=
  selfDualMeasure (LinearMap.mul F F) ψ

private theorem isSelfDual_selfDualField [MeasurableSpace F] [BorelSpace F]
    (ψ : NontrivialAddChar F) : IsSelfDual (selfDualField ψ) (LinearMap.mul F F) ψ := by
  have hex : ∃ μ : Measure F, IsSelfDual μ (LinearMap.mul F F) ψ :=
    exists_isSelfDual (LinearMap.mul F F) mul_nondegenerate ψ
  unfold selfDualField selfDualMeasure
  rw [dite_eq_left hex]
  exact hex.choose_spec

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
  rw [hpre, Measure.prod_prod, measure_singleton_zero_eq_zero (selfDualField ψ), mul_zero]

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
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

private theorem conjSL2_mul (g₁ g₂ : (M2 F)ˣ) (X : ↥(sl2 : LieSubalgebra F (M2 F))) :
    conjSL2 (g₁ * g₂) X = conjSL2 g₁ (conjSL2 g₂ X) :=
  Subtype.ext (by simp [conjSL2, mul_assoc])

private theorem conjSL2_one (X : ↥(sl2 : LieSubalgebra F (M2 F))) : conjSL2 1 X = X :=
  Subtype.ext (by simp [conjSL2])

private def gl2Diag {a d : F} (ha : a ≠ 0) (hd : d ≠ 0) : (M2 F)ˣ where
  val := !![a, 0; 0, d]
  inv := !![a⁻¹, 0; 0, d⁻¹]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hd]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hd]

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

private theorem regOrbitMeasure_map_conjSL2 (ψ : NontrivialAddChar F) (g : (M2 F)ˣ) :
    (regOrbitMeasure ψ).map (conjSL2 g) = regOrbitMeasure ψ := by
  letI : MeasurableSpace F := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hsd := isSelfDual_selfDualField (F := F) ψ
  set μF := selfDualField (F := F) ψ
  haveI : μF.IsAddHaarMeasure := hsd.1
  have hmul : ∀ g₁ g₂ : (M2 F)ˣ,
      (regOrbitMeasure ψ).map (conjSL2 g₁) = regOrbitMeasure ψ →
      (regOrbitMeasure ψ).map (conjSL2 g₂) = regOrbitMeasure ψ →
      (regOrbitMeasure ψ).map (conjSL2 (g₁ * g₂)) = regOrbitMeasure ψ := by
    intro g₁ g₂ h₁ h₂
    have hcomp : (conjSL2 (g₁ * g₂) : ↥sl2 → ↥sl2) = conjSL2 g₁ ∘ conjSL2 g₂ :=
      funext (conjSL2_mul g₁ g₂)
    rw [hcomp, ← Measure.map_map (continuous_conjSL2 g₁).measurable
      (continuous_conjSL2 g₂).measurable, h₂, h₁]
  -- 1. Diagonal matrices
  have hdiag : ∀ {a d : F} (ha : a ≠ 0) (hd : d ≠ 0),
      (regOrbitMeasure ψ).map (conjSL2 (gl2Diag ha hd)) = regOrbitMeasure ψ := by
    intro a d ha hd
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
  -- 2. Lower triangular unipotent matrices
  have hlow : ∀ y : F, (regOrbitMeasure ψ).map (conjSL2 (gl2Lower y)) = regOrbitMeasure ψ := by
    intro y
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
  -- 3. The Weyl element `w = [[0, 1], [1, 0]]`
  have hweyl : (regOrbitMeasure ψ).map (conjSL2 (gl2Weyl (F := F))) = regOrbitMeasure ψ := by
    set ψw : F × F → F × F := fun p => (p.1⁻¹, -(p.2 * p.1 ^ 2))
    have hψw_meas : Measurable ψw :=
      (measurable_inv.comp measurable_fst).prodMk
        ((measurable_snd.mul (measurable_fst.pow_const 2)).neg)
    have hae : (conjSL2 (gl2Weyl (F := F)) : ↥sl2 → ↥sl2) ∘ regOrbitParam =ᵐ[μF.prod μF]
        regOrbitParam ∘ ψw := by
      have hne : ∀ᵐ p : F × F ∂(μF.prod μF), p.1 ≠ 0 := by
        rw [ae_iff]
        have hset : {p : F × F | ¬ p.1 ≠ 0} = ({0} : Set F) ×ˢ Set.univ := by ext p; simp
        rw [hset, Measure.prod_prod, measure_singleton_zero_eq_zero μF, zero_mul]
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
      have hne0 : ∀ᵐ t ∂μF, t ≠ 0 := by
        rw [ae_iff]; simpa using measure_singleton_zero_eq_zero μF
      calc ∫⁻ t, (∫⁻ b, S.indicator 1 (ψw (t, b)) ∂μF) ∂μF
          = ∫⁻ t, ENNReal.ofReal (absF t ^ 2)⁻¹ * (∫⁻ b, S.indicator 1 (t⁻¹, b) ∂μF) ∂μF :=
            lintegral_congr_ae (hne0.mono fun t ht => hinner t ht)
        _ = ∫⁻ t, (∫⁻ b, S.indicator 1 (t, b) ∂μF) ∂μF :=
            lintegral_inv_mul_absF_sq_inv μF (Measurable.lintegral_prod_right' (measurable_one.indicator hS))
    rw [regOrbitMeasure_eq, Measure.map_map (continuous_conjSL2 _).measurable
      continuous_regOrbitParam.measurable, Measure.map_congr hae,
      ← Measure.map_map continuous_regOrbitParam.measurable hψw_meas, hψw_pres]
  -- 4. Factor arbitrary `g = !![a, b; c, d] ∈ GL₂(F)` via Bruhat decomposition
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
  · push_neg at ha
    have hc : (g : M2 F) 1 0 ≠ 0 := by
      intro hc0
      have hdet0 : (g : M2 F).det = 0 := by
        rw [Matrix.det_fin_two, ha, hc0]; ring
      exact (Matrix.isUnit_det_of_left_inverse (B := (↑g⁻¹ : M2 F)) (Units.inv_mul g)).ne_zero hdet0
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

/-- Clause 3 of `IsOrbitMeasure` at the basepoint `X = E`, for any complement `C` of `ker ad E`. -/
private theorem regOrbitMeasure_chart_at_E (ψ : NontrivialAddChar F)
    (C : Submodule F ↥(sl2 : LieSubalgebra F (M2 F)))
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) sE))) :
    ∃ U ∈ 𝓝 (0 : M2 F), ∀ S : Set ↥C, MeasurableSet S →
      (∀ Y ∈ S, ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) ∈ U) →
      regOrbitMeasure ψ
          (Subtype.val ⁻¹' ((fun Y : ↥C => orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)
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
  -- Linear equivalence `eC : F × F ≃ₗ[F] ↥C` via `(Y 0 0, Y 1 0)`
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
  let eC : (F × F) ≃ₗ[F] ↥C := (LinearEquiv.ofBijective πC hπC_bij).symm
  have heC_00 : ∀ p : F × F, ((eC p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 0 0 = p.1 := fun p =>
    congrArg Prod.fst ((LinearEquiv.ofBijective πC hπC_bij).apply_symm_apply p)
  have heC_10 : ∀ p : F × F, ((eC p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 1 0 = p.2 := fun p =>
    congrArg Prod.snd ((LinearEquiv.ofBijective πC hπC_bij).apply_symm_apply p)
  have heC_11 : ∀ p : F × F, ((eC p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 1 1 = -p.1 := by
    intro p
    have htr : ((eC p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 0 0 +
        ((eC p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) 1 1 = 0 := by
      have := (eC p : ↥(sl2 : LieSubalgebra F (M2 F))).property
      rwa [mem_sl2, Matrix.trace_fin_two] at this
    rw [heC_00 p] at htr
    exact eq_neg_of_add_eq_zero_right htr
  have heC_cont : Continuous eC := IsModuleTopology.continuous_of_linearMap eC.toLinearMap
  have heC_symm_cont : Continuous eC.symm :=
    IsModuleTopology.continuous_of_linearMap eC.symm.toLinearMap
  -- Identify `selfDualMeasure (ω_E|_C) ψ` via `eC` and `isSelfDual_symp2`
  have hkir : ∀ p q : F × F,
      ((kirillovForm sl2 trForm sE).compl₁₂ C.subtype C.subtype) (eC p) (eC q) =
        symp2Form p q := fun p q => by
    simp only [LinearMap.compl₁₂_apply, Submodule.coe_subtype, kirillov_E_formula,
      heC_00, heC_10, heC_11, symp2Form_apply]
    ring
  have hsdC : selfDualMeasure ((kirillovForm sl2 trForm sE).compl₁₂ C.subtype C.subtype) ψ =
      (Real.toNNReal (absF (2 : F)) • (μF.prod μF)).map eC := by
    have h1 := selfDualMeasure_map eC heC_cont heC_symm_cont hkir ψ
    have h2 : selfDualMeasure symp2Form ψ = Real.toNNReal (absF (2 : F)) • (μF.prod μF) := by
      have hex : ∃ μ, IsSelfDual μ symp2Form ψ := ⟨_, isSelfDual_symp2 hsdF⟩
      unfold selfDualMeasure
      rw [dite_eq_left hex]
      exact isSelfDual_unique hex.choose_spec (isSelfDual_symp2 hsdF)
    rw [h1, h2]
  -- Strict Fréchet derivative of `p ↦ orbitMap F E (eC p)` at `(0, 0)`
  let jₗ : (F × F) →ₗ[F] M2 F := (sl2 : LieSubalgebra F (M2 F)).incl.toLinearMap ∘ₗ
    C.subtype ∘ₗ eC.toLinearMap
  have hjc : Continuous jₗ := IsModuleTopology.continuous_of_linearMap jₗ
  set VA := Fin (Module.finrank F (M2 F)) → F
  let L_op : (F × F) →L[F] (VA →L[F] VA) :=
    ⟨lmulPiₗ F ∘ₗ jₗ, (continuous_lmulPi F).comp hjc⟩
  have hL_op : ∀ p, L_op p = lmulPi F (jₗ p) := fun _ => rfl
  obtain ⟨Uaux, hUaux, hUaux_neg, haux⟩ := expA_aux F (A := M2 F)
  obtain ⟨Uinv, hUinv, hinv⟩ := expA_mul_expA_neg F (A := M2 F)
  let M : (F × F) → M2 F := fun p => orbitMap F (E : M2 F) (jₗ p)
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
      (fun p : F × F => NormedSpace.exp (L_op p) * lmulPi F (E : M2 F) * NormedSpace.exp (L_op (-p)))
      dProd 0 := by
    refine ((hd_pos.mul' (hasStrictFDerivAt_const (lmulPi F (E : M2 F)) (0 : F × F))).mul'
      hd_neg).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p
    have hexp0 : NormedSpace.exp (L_op (0 : F × F)) = 1 := by
      rw [map_zero, NormedSpace.exp_zero]
    have hneg0 : NormedSpace.exp (L_op (-(0 : F × F))) = 1 := by
      rw [neg_zero, map_zero, NormedSpace.exp_zero]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hexp0, hneg0,
      one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, dProd,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [add_comm, sub_eq_add_neg]
    congr 1
    ext x
    simp
  have hlmul_dProd : ∀ p : F × F, lmulPiInv F (dProd p) = jₗ p * (E : M2 F) - (E : M2 F) * jₗ p := by
    intro p
    have hdP : dProd p = L_op p * lmulPi F (E : M2 F) - lmulPi F (E : M2 F) * L_op p := rfl
    rw [hdP, map_sub, hL_op, ← lmulPi_mul, ← lmulPi_mul, lmulPiInv_lmulPi, lmulPiInv_lmulPi]
  -- Coordinate projections `(0, 0)` and `(0, 1)`
  let coord00 : M2 F →L[F] F :=
    ⟨{ toFun := fun X => X 0 0
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl },
      IsModuleTopology.continuous_of_linearMap _⟩
  let coord01 : M2 F →L[F] F :=
    ⟨{ toFun := fun X => X 0 1
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl },
      IsModuleTopology.continuous_of_linearMap _⟩
  have hM0 : M 0 = E := by
    simp [M, orbitMap, expA_zero_eq_one]
  have hd_M00 : HasStrictFDerivAt (fun p : F × F => M p 0 0)
      (-ContinuousLinearMap.snd F F F) 0 := by
    have h00_op : HasStrictFDerivAt (fun p : F × F => M_op p 0 0)
        (-ContinuousLinearMap.snd F F F) 0 := by
      refine ((coord00.comp (lmulPiInv F)).hasStrictFDerivAt.comp (0 : F × F) hd_prod).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro p
      change coord00 (lmulPiInv F (dProd p)) = -p.2
      rw [hlmul_dProd p]
      change (jₗ p * (E : M2 F) - (E : M2 F) * jₗ p) 0 0 = -p.2
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, E, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h10 : jₗ p 1 0 = p.2 := heC_10 p
      rw [h10]; ring
    exact h00_op.congr_of_eventuallyEq (hM_ev.symm.mono fun p hp => congrFun (congrFun hp 0) 0)
  have hd_M01 : HasStrictFDerivAt (fun p : F × F => M p 0 1)
      ((2 : F) • ContinuousLinearMap.fst F F F) 0 := by
    have h01_op : HasStrictFDerivAt (fun p : F × F => M_op p 0 1)
        ((2 : F) • ContinuousLinearMap.fst F F F) 0 := by
      refine ((coord01.comp (lmulPiInv F)).hasStrictFDerivAt.comp (0 : F × F) hd_prod).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro p
      change coord01 (lmulPiInv F (dProd p)) = (2 : F) * p.1
      rw [hlmul_dProd p]
      change (jₗ p * (E : M2 F) - (E : M2 F) * jₗ p) 0 1 = (2 : F) * p.1
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, E, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h00 : jₗ p 0 0 = p.1 := heC_00 p
      have h11 : jₗ p 1 1 = -p.1 := heC_11 p
      rw [h00, h11]; ring
    exact h01_op.congr_of_eventuallyEq (hM_ev.symm.mono fun p hp => congrFun (congrFun hp 0) 1)
  have hM00_0 : M 0 0 0 = 0 := by rw [hM0]; rfl
  have hM01_0 : M 0 0 1 = 1 := by rw [hM0]; rfl
  -- Strict derivative of `Φ(h, f) = (M(h, f) 0 0 / M(h, f) 0 1, M(h, f) 0 1)` is `L(h, f) = (-f, 2h)`
  set Φ : F × F → F × F := fun p => (M p 0 0 * (M p 0 1)⁻¹, M p 0 1)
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
  let L : (F × F) ≃L[F] (F × F) :=
    { toFun := fun p => (-p.2, (2 : F) * p.1)
      invFun := fun q => ((2 : F)⁻¹ * q.2, -q.1)
      map_add' := fun p q => Prod.ext (by simp; ring) (by simp; ring)
      map_smul' := fun c p => Prod.ext (by simp) (by simp [mul_left_comm])
      left_inv := fun p => Prod.ext (by field_simp) (by ring)
      right_inv := fun q => Prod.ext (by ring) (by field_simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hd_Φ : HasStrictFDerivAt Φ L.toContinuousLinearMap 0 := by
    refine (hd_t.prodMk hd_M01).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p
    simp [L]
  set T : F × F → F × F := fun p => L.symm (Φ p - ((0 : F), (1 : F)))
  have hT0 : T 0 = 0 := by
    simp [T, Φ, hM00_0, hM01_0, L]
  have hd_T : HasStrictFDerivAt T (ContinuousLinearMap.id F (F × F)) 0 := by
    have h1 := L.symm.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : F × F)
      (hd_Φ.sub_const ((0 : F), (1 : F)))
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p
    simp
  -- Apply our ultrametric local isometry theorem to `T`!
  obtain ⟨r₁, hr₁, -, -, hT_meas⟩ := ultrametric_strictFDeriv_measure_image (μF.prod μF) hT0 hd_T
  -- Shrink to a ball where `e^Y e^{-Y} = 1`, `e^{-Y} e^Y = 1`, and `M p 0 1 ≠ 0`
  have hM01_cont : ContinuousAt (fun p : F × F => M p 0 1) 0 := hd_M01.continuousAt
  have hM01_ne : ∀ᶠ p in 𝓝 (0 : F × F), M p 0 1 ≠ 0 :=
    hM01_cont.eventually_ne (by rw [hM01_0]; exact one_ne_zero)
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
  -- For `p ∈ closedBall 0 r`, `M p = regOrbitParam (Φ p)`!
  have hM_eq_param : ∀ p ∈ Metric.closedBall (0 : F × F) r,
      M p = (regOrbitParam (Φ p) : M2 F) := by
    intro p hp
    obtain ⟨-, hm01, huinv, hnuinv⟩ := hr_sub p hp
    set u : (M2 F)ˣ :=
      { val := expA F (jₗ p)
        inv := expA F (-jₗ p)
        val_inv := hinv _ huinv
        inv_val := by simpa using hinv (-jₗ p) hnuinv }
    have hMu : M p = (u : M2 F) * E * (↑u⁻¹ : M2 F) := rfl
    have htr : (M p).trace = 0 := by
      rw [hMu, Matrix.trace_units_conj]; exact E_mem
    have hdet : (M p).det = 0 := by
      rw [hMu, Matrix.det_mul, Matrix.det_mul]
      have : (E : M2 F).det = 0 := by simp [E, Matrix.det_fin_two]
      rw [this, mul_zero, zero_mul]
    rw [Matrix.trace_fin_two] at htr
    have h11 : M p 1 1 = -(M p 0 0) := eq_neg_of_add_eq_zero_right htr
    rw [Matrix.det_fin_two, h11] at hdet
    have h10 : M p 1 0 = -(M p 0 1 * (M p 0 0 * (M p 0 1)⁻¹) ^ 2) := by
      have hmul : M p 0 1 * M p 1 0 = -(M p 0 0) ^ 2 := by linear_combination -hdet
      calc M p 1 0 = (M p 0 1)⁻¹ * (M p 0 1 * M p 1 0) := by
            rw [← mul_assoc, inv_mul_cancel₀ hm01, one_mul]
        _ = (M p 0 1)⁻¹ * (-(M p 0 0) ^ 2) := by rw [hmul]
        _ = -(M p 0 1 * (M p 0 0 * (M p 0 1)⁻¹) ^ 2) := by field_simp [hm01]
    ext i j
    match i, j with
    | 0, 0 => simp only [regOrbitParam_apply_00, Φ]; field_simp [hm01]
    | 0, 1 => rfl
    | 1, 0 => simpa only [regOrbitParam_apply_10, Φ] using h10
    | 1, 1 => simp only [regOrbitParam_apply_11, Φ, h11]; field_simp [hm01]
  -- Pull back `closedBall 0 r` to a neighbourhood `U` of `0` in `M2 F`
  have hpre_ball : eC.symm ⁻¹' Metric.closedBall (0 : F × F) r ∈ 𝓝 (0 : ↥C) :=
    heC_symm_cont.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact Metric.closedBall_mem_nhds (0 : F × F) hr)
  have hind : Topology.IsInducing (fun Y : ↥C => ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hind.nhds_eq_comap, Filter.mem_comap] at hpre_ball
  obtain ⟨U, hU, hUsub⟩ := hpre_ball
  refine ⟨U, by simpa using hU, fun S hS hSU => ?_⟩
  set S' : Set (F × F) := eC ⁻¹' S
  have hS'_meas : MeasurableSet S' := hS.preimage heC_cont.measurable
  have hS'_sub : S' ⊆ Metric.closedBall (0 : F × F) r := by
    intro p hp
    have hYU : ((eC p : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) ∈ U := hSU (eC p) hp
    have := hUsub hYU
    simpa using this
  have hS'_sub1 : S' ⊆ Metric.closedBall (0 : F × F) r₁ :=
    hS'_sub.trans (Metric.closedBall_subset_closedBall (min_le_left _ _))
  -- Compute preimage of the chart image under `regOrbitParam`
  set A : Set ↥(sl2 : LieSubalgebra F (M2 F)) :=
    Subtype.val ⁻¹' ((fun Y : ↥C => orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)
      ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)) '' S)
  have hpreA : regOrbitParam ⁻¹' A = Φ '' S' := by
    ext q
    simp only [Set.mem_preimage, A, Set.mem_image]
    constructor
    · rintro ⟨Y, hYS, hYq⟩
      set p := eC.symm Y
      have hpS' : p ∈ S' := by simpa [S', p] using hYS
      have hMp : M p = (regOrbitParam (Φ p) : M2 F) := hM_eq_param p (hS'_sub hpS')
      have hYeq : orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) = M p := by
        simp [M, jₗ, p]; rfl
      have hparam : regOrbitParam (Φ p) = regOrbitParam q := Subtype.ext (by
        rw [← hMp, ← hYeq, hYq])
      have hΦp2 : (Φ p).2 ≠ 0 := (hr_sub p (hS'_sub hpS')).2.1
      exact ⟨p, hpS', regOrbitParam_injOn hΦp2 hparam⟩
    · rintro ⟨p, hpS', rfl⟩
      refine ⟨eC p, hpS', ?_⟩
      change M p = (regOrbitParam (Φ p) : M2 F)
      exact hM_eq_param p (hS'_sub hpS')
  -- `Φ '' S' = (0, 1) +ᵥ (L '' (T '' S'))`
  have hΦ_eq : Φ '' S' = ((0 : F), (1 : F)) +ᵥ (L '' (T '' S')) := by
    ext q
    simp only [Set.mem_image, mem_leftAddCoset_iff, exists_exists_and_eq_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p, hp, ?_⟩
      simp only [T, L.apply_symm_apply]
      abel
    · rintro ⟨p, hp, hq⟩
      refine ⟨p, hp, ?_⟩
      simp only [T, L.apply_symm_apply] at hq
      have h1 : Φ p = ((0 : F), (1 : F)) + (Φ p - ((0 : F), (1 : F))) := by abel
      rw [h1, hq]; abel
  -- `L '' B` scales `μF × μF` by `|2|_F`
  have hL_map : (μF.prod μF).map L.symm = Real.toNNReal (absF (2 : F)) • (μF.prod μF) := by
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    have h2i : (2 : F)⁻¹ ≠ 0 := inv_ne_zero h2
    have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hcomp : (L.symm : F × F → F × F) =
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
  have hL_meas : ∀ B : Set (F × F), MeasurableSet B →
      (μF.prod μF) (L '' B) = ENNReal.ofReal (absF (2 : F)) * (μF.prod μF) B := by
    intro B hB
    have himg : L '' B = L.symm ⁻¹' B := L.toEquiv.image_eq_preimage_symm B
    rw [himg, ← Measure.map_apply L.symm.continuous.measurable hB, hL_map, Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal]
  -- Measurability of `T '' S'`, `Φ '' S'`, and `A`
  have hT_res := hT_meas S' hS'_sub1 hS'_meas
  have hTS'_meas : MeasurableSet (T '' S') := hT_res.1
  have hLTS'_meas : MeasurableSet (L '' (T '' S')) :=
    L.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hTS'_meas
  have hΦS'_meas : MeasurableSet (Φ '' S') := by
    rw [hΦ_eq]
    exact hLTS'_meas.const_vadd ((0 : F), (1 : F))
  -- `A = {X : ↥sl2 | X 0 1 ≠ 0 ∧ det X = 0 ∧ invParam X ∈ Φ '' S'}` is measurable
  let invParam : ↥(sl2 : LieSubalgebra F (M2 F)) → F × F := fun X =>
    ((X : M2 F) 0 0 * ((X : M2 F) 0 1)⁻¹, (X : M2 F) 0 1)
  have hinvParam_meas : Measurable invParam := by
    have h00 : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => (X : M2 F) 0 0) :=
      (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)
    have h01 : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => (X : M2 F) 0 1) :=
      (continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtype_val)
    exact (h00.measurable.mul h01.measurable.inv).prodMk h01.measurable
  have hA_eq : A = {X : ↥(sl2 : LieSubalgebra F (M2 F)) | (X : M2 F) 0 1 ≠ 0} ∩
      {X : ↥(sl2 : LieSubalgebra F (M2 F)) | (X : M2 F).det = 0} ∩
      invParam ⁻¹' (Φ '' S') := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · intro hXA
      obtain ⟨Y, hYS, hYX⟩ := hXA
      dsimp only at hYX
      set p := eC.symm Y
      have hpS' : p ∈ S' := by simpa [S', p] using hYS
      have hMp : M p = (regOrbitParam (Φ p) : M2 F) := hM_eq_param p (hS'_sub hpS')
      have hYeq : orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) = M p := by
        simp [M, jₗ, p]; rfl
      have hX_param : X = regOrbitParam (Φ p) := Subtype.ext (by rw [← hYX, hYeq, hMp])
      have hΦ2 : (Φ p).2 ≠ 0 := (hr_sub p (hS'_sub hpS')).2.1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hX_param, regOrbitParam_apply_01]; exact hΦ2
      · rw [hX_param]; simp [regOrbitParam, Matrix.det_fin_two]; ring
      · have hinv_eq : invParam X = Φ p := by
          rw [hX_param]
          ext
          · simp only [invParam, regOrbitParam_apply_00, regOrbitParam_apply_01]
            field_simp [hΦ2]
          · rfl
        rw [hinv_eq]
        exact ⟨p, hpS', rfl⟩
    · rintro ⟨⟨h01, hdet⟩, ⟨p, hpS', hinv_eq⟩⟩
      have htr : (X : M2 F) 0 0 + (X : M2 F) 1 1 = 0 := by
        have := X.property; rwa [mem_sl2, Matrix.trace_fin_two] at this
      have h11 : (X : M2 F) 1 1 = -(X : M2 F) 0 0 := eq_neg_of_add_eq_zero_right htr
      have h10 : (X : M2 F) 1 0 = -((X : M2 F) 0 1 * ((X : M2 F) 0 0 * ((X : M2 F) 0 1)⁻¹) ^ 2) := by
        rw [Matrix.det_fin_two, h11] at hdet
        have hmul : (X : M2 F) 0 1 * (X : M2 F) 1 0 = -((X : M2 F) 0 0) ^ 2 := by
          linear_combination -hdet
        calc (X : M2 F) 1 0 = ((X : M2 F) 0 1)⁻¹ * ((X : M2 F) 0 1 * (X : M2 F) 1 0) := by
              rw [← mul_assoc, inv_mul_cancel₀ h01, one_mul]
          _ = ((X : M2 F) 0 1)⁻¹ * (-((X : M2 F) 0 0) ^ 2) := by rw [hmul]
          _ = -((X : M2 F) 0 1 * ((X : M2 F) 0 0 * ((X : M2 F) 0 1)⁻¹) ^ 2) := by
              field_simp [h01]
      have hX_param : X = regOrbitParam (invParam X) := by
        apply Subtype.ext
        ext i j
        match i, j with
        | 0, 0 => simp only [regOrbitParam_apply_00, invParam]; field_simp [h01]
        | 0, 1 => rfl
        | 1, 0 => simpa only [regOrbitParam_apply_10, invParam] using h10
        | 1, 1 => simp only [regOrbitParam_apply_11, invParam, h11]; field_simp [h01]
      have hX_eq : (X : M2 F) = M p := by
        rw [hM_eq_param p (hS'_sub hpS'), hinv_eq, ← hX_param]
      exact ⟨eC p, hpS', hX_eq.symm⟩
  have hA_meas : MeasurableSet A := by
    rw [hA_eq]
    have h01 : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => (X : M2 F) 0 1) :=
      (continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtype_val)
    have h1 : IsOpen {X : ↥(sl2 : LieSubalgebra F (M2 F)) | (X : M2 F) 0 1 ≠ 0} :=
      isClosed_singleton.isOpen_compl.preimage h01
    have h2 : IsClosed {X : ↥(sl2 : LieSubalgebra F (M2 F)) | (X : M2 F).det = 0} :=
      isClosed_singleton.preimage continuous_subtype_val.matrix_det
    exact (h1.measurableSet.inter h2.measurableSet).inter (hinvParam_meas hΦS'_meas)
  -- Final chain of measure equalities
  rw [regOrbitMeasure_eq, Measure.map_apply continuous_regOrbitParam.measurable hA_meas,
    hpreA, hΦ_eq, measure_vadd, hL_meas (T '' S') hTS'_meas, hT_res.2,
    hsdC, Measure.map_apply heC_cont.measurable hS, Measure.smul_apply, ENNReal.smul_def,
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
        ((⁅(sE : ↥(sl2 : LieSubalgebra F (M2 F))), φ Z.1⁆ : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)).trace =
      (((Y.1 : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) *
        ((⁅X, Z.1⁆ : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)).trace
    rw [← hgX, ← hφ_lie X Z.1]
    change (((g : M2 F) * (Y.1 : M2 F) * (↑g⁻¹ : M2 F)) *
        ((g : M2 F) * ((⁅X, Z.1⁆ : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) * (↑g⁻¹ : M2 F))).trace = _
    have hmul : ((g : M2 F) * (Y.1 : M2 F) * (↑g⁻¹ : M2 F)) *
          ((g : M2 F) * ((⁅X, Z.1⁆ : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) * (↑g⁻¹ : M2 F)) =
        (g : M2 F) * ((Y.1 : M2 F) * ((⁅X, Z.1⁆ : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F)) * (↑g⁻¹ : M2 F) := by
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
      have horb : orbitMap F ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) ((eCC' Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) =
          (g : M2 F) * orbitMap F (X : M2 F) ((Y : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) *
            (↑g⁻¹ : M2 F) := by
        have hgE : (g : M2 F) * (X : M2 F) * (↑g⁻¹ : M2 F) =
            ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) := hg
        change expA F ((g : M2 F) * (Y : M2 F) * (↑g⁻¹ : M2 F)) * ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) *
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
      change expA F ((g : M2 F) * (Y : M2 F) * (↑g⁻¹ : M2 F)) * ((sE : ↥(sl2 : LieSubalgebra F (M2 F))) : M2 F) *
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

/-- **`ĵ(O_reg, ·)` on the split torus** (hand computation): for `X = x·H`,
`x ≠ 0`, `ĵ(O_reg, X) = 2 / |α(X)|` with `α(X) = 2x`. Independent of `ψ` (rescaling `ψ` or `b`
does not change `ĵ` for this orbit, since `O_reg` is stable under `F^×`). `|·|` is the normalized
absolute value `absF` (Thesis §2.1); the field norm `‖·‖` of a `PAdicField` need not be normalized.
Checked by hand for every residue characteristic, `p = 2` included. Own `sorry`.

Because `jHat` is defined by three nested epsilons, this statement also *contains* the claims that
(a) a self-dual measure exists for `tr` on `𝔰𝔩₂`, (b) `IsOrbitMeasure` is satisfiable for `O_reg`
(`exists_isOrbitMeasure_regOrbit`), and (c) `IsJHat` is satisfiable, i.e. Harish-Chandra's theorem
that `μ̂_O` is a locally integrable function, continuous on `𝔤_reg` (Harish-Chandra 1973; BP §1.8).
If any of these failed, `jHat` would be `0` and this statement would be false. -/
theorem jHat_regOrbit_split (ψ : NontrivialAddChar F) {x : F} (hx : x ≠ 0) :
    jHat (GL2 F) sl2 trForm ψ regOrbit (x • H) = ((2 / absF ((2 : F) * x) : ℝ) : ℂ) := by
  sorry

/-- **`ĵ(O_reg, ·)` vanishes on regular elliptic elements** (hand computation): `μ_{O_reg}` is the
measure on the whole regular nilpotent cone, parabolically induced from `0` on the Borel, so its
Fourier transform is induced from the split torus. Any residue characteristic.
Own `sorry`. -/
theorem jHat_regOrbit_elliptic (ψ : NontrivialAddChar F) {ε x : F}
    (hε : ¬ IsSquare ε) (hx : x ≠ 0) :
    jHat (GL2 F) sl2 trForm ψ regOrbit (x • !![0, 1; ε, 0]) = 0 := by
  sorry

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

