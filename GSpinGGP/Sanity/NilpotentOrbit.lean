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
  `𝔤_E` (`ω_E` is nondegenerate there, `kirillov_E_compl_nondegenerate`; existence from the
  literature axiom `exists_isSelfDual`, Tate's thesis / Weil, `Literature/Fourier`).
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
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨hu, u.ne_zero⟩
      · rintro ⟨ht, hne⟩; exact ⟨Units.mk0 t hne, ht, rfl⟩
    rw [himg]
    exact setLIntegral_congr (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right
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
  continuous_subtypeVal.comp ψ.continuous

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
    push Not at h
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
  push Not at hgt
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
  Continuous.subtype_mk ((continuous_const.mul continuous_subtypeVal).mul continuous_const) _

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
  · push Not at ha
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
    rw [himg, ← Measure.map_apply L.symm.continuous.measurable hB, hL_map, smul_apply,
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
      (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtypeVal)
    have h01 : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => (X : M2 F) 0 1) :=
      (continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtypeVal)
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
      (continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtypeVal)
    have h1 : IsOpen {X : ↥(sl2 : LieSubalgebra F (M2 F)) | (X : M2 F) 0 1 ≠ 0} :=
      isClosed_singleton.isOpen_compl.preimage h01
    have h2 : IsClosed {X : ↥(sl2 : LieSubalgebra F (M2 F)) | (X : M2 F).det = 0} :=
      isClosed_singleton.preimage continuous_subtypeVal.matrix_det
    exact (h1.measurableSet.inter h2.measurableSet).inter (hinvParam_meas hΦS'_meas)
  -- Final chain of measure equalities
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
      have hW0_sup : W0 ∈ C ⊔ LinearMap.ker (LieAlgebra.ad F ↥(sl2 : LieSubalgebra F (M2 F)) X) := by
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

/-! ### Step 2b: 1D squaring change-of-variables formula on `F` -/

/-- The squaring endomorphism `u ↦ u²` of `Fˣ`. -/
private def sqHom : Fˣ →* Fˣ where
  toFun u := u ^ 2
  map_one' := one_pow 2
  map_mul' u v := mul_pow u v 2

/-- The subgroup `(Fˣ)²` of nonzero squares in `Fˣ`. -/
private def sqSubgroup : Subgroup Fˣ := sqHom.range

private theorem mem_sqSubgroup_iff (u : Fˣ) : u ∈ (sqSubgroup : Subgroup Fˣ) ↔ IsSquare u := by
  simp only [sqSubgroup, MonoidHom.mem_range, sqHom, MonoidHom.coe_mk, OneHom.coe_mk, IsSquare,
    sq]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

private theorem mem_sqSubgroup_iff_val (u : Fˣ) :
    u ∈ (sqSubgroup : Subgroup Fˣ) ↔ IsSquare (u : F) := by
  rw [mem_sqSubgroup_iff]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨(a : F), by simpa [Units.ext_iff] using ha⟩
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hx; exact u.ne_zero hx
    exact ⟨Units.mk0 x hx0, Units.ext (by simpa using hx)⟩

/-- Hensel lifting for square roots near `1` (valid in every residue characteristic, `p = 2`
included): for `0 < r ≤ ‖2‖ / 2`, every `1 + w` with `‖w‖ ≤ ‖2‖ * r` is `(1 + x)²` for a
unique `x ∈ closedBall 0 r`. -/
private theorem exists_sq_add_one_of_norm_le {r : ℝ} (hr0 : 0 < r)
    (hr2 : r ≤ ‖(2 : F)‖ / 2) {w : F} (hw : ‖w‖ ≤ ‖(2 : F)‖ * r) :
    ∃ x ∈ Metric.closedBall (0 : F) r, (1 + x) ^ 2 = 1 + w := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI : CompleteSpace F := complete_of_proper
  have hc0 : 0 < ‖(2 : F)‖ := norm_pos_iff.mpr two_ne_zero
  set g : F → F := fun x => (w - x ^ 2) * (2 : F)⁻¹
  have hg_maps : Set.MapsTo g (Metric.closedBall (0 : F) r) (Metric.closedBall (0 : F) r) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    have hx2 : ‖x ^ 2‖ ≤ ‖(2 : F)‖ * r := by
      rw [norm_pow, sq]
      calc ‖x‖ * ‖x‖ ≤ r * r := mul_le_mul hx hx (norm_nonneg _) hr0.le
        _ ≤ ‖(2 : F)‖ * r := mul_le_mul_of_nonneg_right (hr2.trans (half_le_self hc0.le)) hr0.le
    have hsub : ‖w - x ^ 2‖ ≤ ‖(2 : F)‖ * r :=
      (IsUltrametricDist.norm_sub_le_max w (x ^ 2)).trans (max_le hw hx2)
    rw [norm_mul, norm_inv]
    calc ‖w - x ^ 2‖ * ‖(2 : F)‖⁻¹ ≤ (‖(2 : F)‖ * r) * ‖(2 : F)‖⁻¹ :=
          mul_le_mul_of_nonneg_right hsub (inv_nonneg.mpr hc0.le)
      _ = r := by field_simp [hc0.ne']
  set K : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hK : K < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hcont : ContractingWith K (hg_maps.restrict g _ _) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, dist_eq_norm, g]
    have hdiff : (w - (x : F) ^ 2) * (2 : F)⁻¹ - (w - (y : F) ^ 2) * (2 : F)⁻¹ =
        -((x : F) + (y : F)) * ((x : F) - (y : F)) * (2 : F)⁻¹ := by ring
    rw [hdiff, norm_mul, norm_mul, norm_neg, norm_inv]
    have hxy : ‖(x : F) + (y : F)‖ ≤ r :=
      (IsUltrametricDist.norm_add_le_max (x : F) (y : F)).trans
        (max_le (mem_closedBall_zero_iff.mp x.2) (mem_closedBall_zero_iff.mp y.2))
    have hrc : r * ‖(2 : F)‖⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [mul_inv_le_iff₀ hc0]
      linarith
    calc ‖(x : F) + (y : F)‖ * ‖(x : F) - (y : F)‖ * ‖(2 : F)‖⁻¹
        = (‖(x : F) + (y : F)‖ * ‖(2 : F)‖⁻¹) * ‖(x : F) - (y : F)‖ := by ring
      _ ≤ (r * ‖(2 : F)‖⁻¹) * ‖(x : F) - (y : F)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hxy (inv_nonneg.mpr hc0.le)) (norm_nonneg _)
      _ ≤ (K : ℝ) * ‖(x : F) - (y : F)‖ :=
          mul_le_mul_of_nonneg_right hrc (norm_nonneg _)
  haveI : CompleteSpace ↥(Metric.closedBall (0 : F) r) := isClosed_closedBall.completeSpace_coe
  haveI : Nonempty ↥(Metric.closedBall (0 : F) r) := ⟨⟨0, mem_closedBall_self hr0.le⟩⟩
  let x := hcont.fixedPoint
  have hxfix : hg_maps.restrict g _ _ x = x := hcont.fixedPoint_isFixedPt
  refine ⟨x.1, x.2, ?_⟩
  have hgx : (w - x.1 ^ 2) * (2 : F)⁻¹ = x.1 := congrArg Subtype.val hxfix
  have h2x : (2 : F) * x.1 = w - x.1 ^ 2 := by
    have := congrArg (fun z : F => (2 : F) * z) hgx
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    field_simp [h2] at this
    linear_combination -this
  linear_combination h2x

private theorem isOpen_sqSubgroup : IsOpen ((sqSubgroup : Subgroup Fˣ) : Set Fˣ) := by
  have hc0 : 0 < ‖(2 : F)‖ := norm_pos_iff.mpr two_ne_zero
  set r : ℝ := min (‖(2 : F)‖ / 2) (1 / (2 * max ‖(2 : F)‖ 1))
  have hr0 : 0 < r := lt_min (half_pos hc0) (by positivity)
  have hr2 : r ≤ ‖(2 : F)‖ / 2 := min_le_left _ _
  have hcr0 : 0 < ‖(2 : F)‖ * r := mul_pos hc0 hr0
  have hopen_ball : IsOpen ((1 : F) +ᵥ Metric.closedBall (0 : F) (‖(2 : F)‖ * r)) :=
    (IsUltrametricDist.isOpen_closedBall (x := (0 : F)) hcr0.ne').vadd (1 : F)
  have hU_open : IsOpen (Units.val ⁻¹' ((1 : F) +ᵥ Metric.closedBall (0 : F) (‖(2 : F)‖ * r))) :=
    hopen_ball.preimage Units.continuous_val
  have h1_mem : (1 : Fˣ) ∈ Units.val ⁻¹' ((1 : F) +ᵥ Metric.closedBall (0 : F) (‖(2 : F)‖ * r)) := by
    simp only [Set.mem_preimage, Units.val_one, mem_leftAddCoset_iff, neg_add_cancel,
      mem_closedBall_self hcr0.le]
  have hU_sub : Units.val ⁻¹' ((1 : F) +ᵥ Metric.closedBall (0 : F) (‖(2 : F)‖ * r)) ⊆
      ((sqSubgroup (F := F) : Subgroup Fˣ) : Set Fˣ) := by
    intro u hu
    rw [SetLike.mem_coe, mem_sqSubgroup_iff_val]
    simp only [Set.mem_preimage, mem_leftAddCoset_iff, mem_closedBall_zero_iff] at hu
    set w : F := -(1 : F) + (u : F)
    have hw : ‖w‖ ≤ ‖(2 : F)‖ * r := hu
    obtain ⟨x, -, hx⟩ := exists_sq_add_one_of_norm_le hr0 hr2 hw
    refine ⟨1 + x, ?_⟩
    rw [← sq, hx]
    simp [w]
  exact Subgroup.isOpen_of_mem_nhds sqSubgroup (Filter.mem_of_superset (hU_open.mem_nhds h1_mem) hU_sub)

private theorem isClopen_sqSubgroup : IsClopen ((sqSubgroup : Subgroup Fˣ) : Set Fˣ) :=
  ⟨Subgroup.isClosed_of_isOpen sqSubgroup isOpen_sqSubgroup, isOpen_sqSubgroup⟩

private theorem isOpen_isSquare_ne_zero : IsOpen {w : F | IsSquare w ∧ w ≠ 0} := by
  have heq : {w : F | IsSquare w ∧ w ≠ 0} = Units.val '' ((sqSubgroup (F := F) : Subgroup Fˣ) : Set Fˣ) := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_image, SetLike.mem_coe, mem_sqSubgroup_iff_val]
    constructor
    · rintro ⟨hsq, hw0⟩; exact ⟨Units.mk0 w hw0, by simpa using hsq, rfl⟩
    · rintro ⟨u, hsq, rfl⟩; exact ⟨hsq, u.ne_zero⟩
  rw [heq]
  exact (isOpenEmbedding_unitsVal_F (F := F)).isOpenMap _ isOpen_sqSubgroup

private theorem isOpen_not_isSquare_ne_zero : IsOpen {w : F | ¬ IsSquare w ∧ w ≠ 0} := by
  have heq : {w : F | ¬ IsSquare w ∧ w ≠ 0} =
      Units.val '' (((sqSubgroup (F := F) : Subgroup Fˣ) : Set Fˣ)ᶜ) := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_compl_iff, SetLike.mem_coe,
      mem_sqSubgroup_iff_val]
    constructor
    · rintro ⟨hnsq, hw0⟩; exact ⟨Units.mk0 w hw0, by simpa using hnsq, rfl⟩
    · rintro ⟨u, hnsq, rfl⟩; exact ⟨hnsq, u.ne_zero⟩
  rw [heq]
  exact (isOpenEmbedding_unitsVal_F (F := F)).isOpenMap _ isClopen_sqSubgroup.isClosed.isOpen_compl

/-- Pushforward of the multiplicative Haar measure `mulHaarF μF` under `u ↦ u²` on `Fˣ`:
`(mulHaarF μF).map (· ^ 2) = (2 / |2|_F) • (mulHaarF μF).restrict (Fˣ)²`. -/
private theorem map_sq_mulHaarF [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (μF : Measure F) [μF.IsAddHaarMeasure] :
    (mulHaarF μF).map (fun u : Fˣ => u ^ 2) =
      ENNReal.ofReal (2 / absF (2 : F)) •
        (mulHaarF μF).restrict ((sqSubgroup (F := F) : Subgroup Fˣ) : Set Fˣ) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI : (mulHaarF μF).IsHaarMeasure := isHaarMeasure_mulHaarF μF
  set S : Subgroup Fˣ := sqSubgroup
  have hS_open : IsOpen (S : Set Fˣ) := isOpen_sqSubgroup
  have hS_emb : Topology.IsOpenEmbedding (Subtype.val : ↥S → Fˣ) :=
    hS_open.isOpenEmbedding_subtypeVal
  have hS_memb : MeasurableEmbedding (Subtype.val : ↥S → Fˣ) := hS_emb.measurableEmbedding
  have hsq_cont : Continuous (fun u : Fˣ => u ^ 2) := continuous_pow 2
  -- Choose `r > 0` small enough that `1 + closedBall 0 r` and `1 + closedBall 0 (‖2‖ * r)`
  -- lie in `{‖y‖ = 1}` and `±(1 + closedBall 0 r)` are disjoint.
  have hc0 : 0 < ‖(2 : F)‖ := norm_pos_iff.mpr two_ne_zero
  set r : ℝ := min (‖(2 : F)‖ / 2) (1 / (2 * max ‖(2 : F)‖ 1))
  have hr0 : 0 < r := lt_min (half_pos hc0) (by positivity)
  have hr2 : r ≤ ‖(2 : F)‖ / 2 := min_le_left _ _
  have hr1 : r < 1 := by
    calc r ≤ 1 / (2 * max ‖(2 : F)‖ 1) := min_le_right _ _
      _ < 1 := by
        have h1 : (1 : ℝ) ≤ max ‖(2 : F)‖ 1 := le_max_right _ _
        rw [div_lt_one (by positivity)]; linarith
  have hcr0 : 0 < ‖(2 : F)‖ * r := mul_pos hc0 hr0
  have hcr1 : ‖(2 : F)‖ * r < 1 := by
    calc ‖(2 : F)‖ * r ≤ ‖(2 : F)‖ * (1 / (2 * max ‖(2 : F)‖ 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hc0.le
      _ ≤ max ‖(2 : F)‖ 1 * (1 / (2 * max ‖(2 : F)‖ 1)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = 1 / 2 := by
          have hm : (0 : ℝ) < max ‖(2 : F)‖ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
          field_simp [hm.ne']
      _ < 1 := by norm_num
  set E₁ : Set F := (1 : F) +ᵥ Metric.closedBall (0 : F) r
  set E₂ : Set F := (1 : F) +ᵥ Metric.closedBall (0 : F) (‖(2 : F)‖ * r)
  have hnorm_one : ∀ {ρ : ℝ}, ρ < 1 → ∀ y ∈ (1 : F) +ᵥ Metric.closedBall (0 : F) ρ, ‖y‖ = 1 := by
    intro ρ hρ y hy
    rw [mem_leftAddCoset_iff, mem_closedBall_zero_iff] at hy
    have hlt : ‖-(1 : F) + y‖ < ‖(1 : F)‖ := by rw [norm_one]; exact hy.trans_lt hρ
    have hEq := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : F))
      (y := -(1 : F) + y) hlt.ne'
    rw [add_neg_cancel_left] at hEq
    rw [hEq, max_eq_left hlt.le, norm_one]
  set B₁ : Set Fˣ := Units.val ⁻¹' E₁
  set B₂ : Set Fˣ := Units.val ⁻¹' E₂
  have hE₁_open : IsOpen E₁ := (IsUltrametricDist.isOpen_closedBall (x := (0 : F)) hr0.ne').vadd 1
  have hE₂_open : IsOpen E₂ := (IsUltrametricDist.isOpen_closedBall (x := (0 : F)) hcr0.ne').vadd 1
  have hB₁_meas : MeasurableSet B₁ := (hE₁_open.preimage Units.continuous_val).measurableSet
  have hB₂_open : IsOpen B₂ := hE₂_open.preimage Units.continuous_val
  have hB₂_meas : MeasurableSet B₂ := hB₂_open.measurableSet
  have hB₂_sub : B₂ ⊆ (S : Set Fˣ) := by
    intro u hu
    rw [SetLike.mem_coe, mem_sqSubgroup_iff_val]
    rw [Set.mem_preimage, mem_leftAddCoset_iff, mem_closedBall_zero_iff] at hu
    obtain ⟨x, -, hx⟩ := exists_sq_add_one_of_norm_le hr0 hr2 hu
    exact ⟨1 + x, by rw [← sq, hx]; abel⟩
  have hE₁_img : Units.val '' B₁ = E₁ := by
    ext y
    simp only [Set.mem_image, B₁, Set.mem_preimage]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hy
      have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_one hr1 y hy]; exact one_ne_zero)
      exact ⟨Units.mk0 y hy0, hy, rfl⟩
  have hE₂_img : Units.val '' B₂ = E₂ := by
    ext y
    simp only [Set.mem_image, B₂, Set.mem_preimage]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hy
      have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_one hcr1 y hy]; exact one_ne_zero)
      exact ⟨Units.mk0 y hy0, hy, rfl⟩
  -- `mulHaarF μF B₁ = μF (closedBall 0 r)` and `mulHaarF μF B₂ = μF (closedBall 0 (‖2‖ * r))`
  have hμB₁ : mulHaarF μF B₁ = μF (Metric.closedBall (0 : F) r) := by
    rw [mulHaarF_apply μF hB₁_meas, hE₁_img]
    have hcongr : Set.EqOn (fun x : F => ENNReal.ofReal (absF x)⁻¹) (fun _ => 1) E₁ := by
      intro x hx
      dsimp only
      rw [absF_eq_one_of_norm_eq_one (hnorm_one hr1 x hx), inv_one, ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun hE₁_open.measurableSet hcongr, setLIntegral_one, measure_vadd]
  have hμB₂ : mulHaarF μF B₂ = μF (Metric.closedBall (0 : F) (‖(2 : F)‖ * r)) := by
    rw [mulHaarF_apply μF hB₂_meas, hE₂_img]
    have hcongr : Set.EqOn (fun x : F => ENNReal.ofReal (absF x)⁻¹) (fun _ => 1) E₂ := by
      intro x hx
      dsimp only
      rw [absF_eq_one_of_norm_eq_one (hnorm_one hcr1 x hx), inv_one, ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun hE₂_open.measurableSet hcongr, setLIntegral_one, measure_vadd]
  have hball_scale : Metric.closedBall (0 : F) (‖(2 : F)‖ * r) =
      (2 : F) • Metric.closedBall (0 : F) r := by
    ext x
    simp only [mem_closedBall_zero_iff, Set.mem_smul_set, smul_eq_mul]
    constructor
    · intro hx
      refine ⟨(2 : F)⁻¹ * x, ?_, mul_inv_cancel_left₀ two_ne_zero x⟩
      rw [norm_mul, norm_inv]
      calc ‖(2 : F)‖⁻¹ * ‖x‖ ≤ ‖(2 : F)‖⁻¹ * (‖(2 : F)‖ * r) :=
            mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hc0.le)
        _ = r := by field_simp [hc0.ne']
    · rintro ⟨y, hy, rfl⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hy hc0.le
  have hμB₂_eq : mulHaarF μF B₂ = ENNReal.ofReal (absF (2 : F)) * mulHaarF μF B₁ := by
    rw [hμB₂, hμB₁, hball_scale, absF_haar μF two_ne_zero]
  -- Preimage of `B₂` under `u ↦ u²` is the disjoint union `B₁ ∪ (-1) • B₁`
  have hdisj : Disjoint B₁ ((-1 : Fˣ) • B₁) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    obtain ⟨v, hv1, huv⟩ := hu2
    have hv_val : (u : F) = -(v : F) := by
      have := congrArg Units.val huv
      simpa using this.symm
    rw [Set.mem_preimage, mem_leftAddCoset_iff, mem_closedBall_zero_iff] at hu1 hv1
    have h2eq : (2 : F) = -(-(1 : F) + (u : F)) + -(-(1 : F) + (v : F)) := by
      rw [hv_val]; ring
    have hle : ‖(2 : F)‖ ≤ r := by
      rw [h2eq]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_neg]; exact hu1
      · rw [norm_neg]; exact hv1
    linarith
  have hpre : (fun u : Fˣ => u ^ 2) ⁻¹' B₂ = B₁ ∪ (-1 : Fˣ) • B₁ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_union]
    constructor
    · intro hu
      rw [Set.mem_preimage, mem_leftAddCoset_iff, mem_closedBall_zero_iff] at hu
      obtain ⟨x, hx, hxsq⟩ := exists_sq_add_one_of_norm_le hr0 hr2 hu
      have hu2 : (u : F) ^ 2 = (1 + x) ^ 2 := by
        rw [hxsq]; simp
      have hor : (u : F) = 1 + x ∨ (u : F) = -(1 + x) := sq_eq_sq_iff_eq_or_eq_neg.mp hu2
      rcases hor with hpos | hneg
      · left
        rw [Set.mem_preimage, mem_leftAddCoset_iff, hpos, neg_add_cancel_left]
        exact hx
      · right
        refine ⟨(-1 : Fˣ) * u, ?_, by simp⟩
        rw [Set.mem_preimage, mem_leftAddCoset_iff]
        have : (((-1 : Fˣ) * u : Fˣ) : F) = 1 + x := by simp [hneg]
        rw [this, neg_add_cancel_left]
        exact hx
    · rintro (hu | ⟨v, hv, rfl⟩)
      · rw [Set.mem_preimage, mem_leftAddCoset_iff, mem_closedBall_zero_iff] at hu ⊢
        set x : F := -(1 : F) + (u : F)
        have hux : (u : F) = 1 + x := by simp [x]
        have hval : -(1 : F) + ((u ^ 2 : Fˣ) : F) = (2 : F) * x + x ^ 2 := by
          simp only [Units.val_pow_eq_pow_val, hux]; ring
        rw [hval]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hu hc0.le
        · rw [norm_pow, sq]
          calc ‖x‖ * ‖x‖ ≤ r * r := mul_le_mul hu hu (norm_nonneg _) hr0.le
            _ ≤ ‖(2 : F)‖ * r := mul_le_mul_of_nonneg_right (hr2.trans (half_le_self hc0.le)) hr0.le
      · rw [Set.mem_preimage, mem_leftAddCoset_iff, mem_closedBall_zero_iff] at hv ⊢
        set x : F := -(1 : F) + (v : F)
        have hvx : (v : F) = 1 + x := by simp [x]
        have hval : -(1 : F) + (((((-1 : Fˣ) • v) ^ 2 : Fˣ) : F)) = (2 : F) * x + x ^ 2 := by
          simp only [smul_eq_mul, mul_pow, neg_one_sq, one_mul, Units.val_pow_eq_pow_val, hvx]
          ring
        rw [hval]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hv hc0.le
        · rw [norm_pow, sq]
          calc ‖x‖ * ‖x‖ ≤ r * r := mul_le_mul hv hv (norm_nonneg _) hr0.le
            _ ≤ ‖(2 : F)‖ * r := mul_le_mul_of_nonneg_right (hr2.trans (half_le_self hc0.le)) hr0.le
  have hmap_B₂ : ((mulHaarF μF).map (fun u : Fˣ => u ^ 2)) B₂ = 2 * mulHaarF μF B₁ := by
    rw [Measure.map_apply hsq_cont.measurable hB₂_meas, hpre,
      measure_union hdisj (hB₁_meas.const_smul (-1 : Fˣ)), measure_smul, two_mul]
  -- Compare the restricted pushforward and `mulHaarF μF` on the open subgroup `S = (Fˣ)²`
  let ν₁ : Measure ↥S := ((mulHaarF μF).map (fun u : Fˣ => u ^ 2)).comap Subtype.val
  let ν₂ : Measure ↥S := (mulHaarF μF).comap Subtype.val
  haveI : LocallyCompactSpace Fˣ := isOpenEmbedding_unitsVal_F.locallyCompactSpace
  haveI : LocallyCompactSpace ↥S := hS_emb.locallyCompactSpace
  haveI : SecondCountableTopology Fˣ := isOpenEmbedding_unitsVal_F.isInducing.secondCountableTopology
  haveI : SecondCountableTopology ↥S := hS_emb.isInducing.secondCountableTopology
  haveI : ν₂.IsMulLeftInvariant := ⟨fun s => by
    ext A hA
    rw [Measure.map_apply (continuous_const_mul s).measurable hA,
      Measure.comap_apply _ Subtype.val_injective (fun t ht => hS_memb.measurableSet_image' ht) _
        (hA.preimage (continuous_const_mul s).measurable),
      Measure.comap_apply _ Subtype.val_injective (fun t ht => hS_memb.measurableSet_image' ht) _ hA]
    have himg : Subtype.val '' ((s * ·) ⁻¹' A) = ((s : Fˣ) * ·) ⁻¹' (Subtype.val '' A) := by
      ext u
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨s * t, ht, rfl⟩
      · rintro ⟨t, ht, htu⟩
        have huS : u ∈ S := by
          have : u = (s : Fˣ)⁻¹ * (t : Fˣ) := eq_inv_mul_of_mul_eq htu.symm
          rw [this]; exact S.mul_mem (S.inv_mem s.2) t.2
        refine ⟨⟨u, huS⟩, ?_, rfl⟩
        have : s * ⟨u, huS⟩ = t := Subtype.ext htu.symm
        rwa [this]
    rw [himg, measure_preimage_mul]⟩
  haveI : IsFiniteMeasureOnCompacts ν₂ := ⟨fun K hK => by
    rw [Measure.comap_apply _ Subtype.val_injective (fun t ht => hS_memb.measurableSet_image' ht) _
      hK.measurableSet]
    exact (hK.image continuous_subtypeVal).measure_lt_top⟩
  haveI : ν₂.IsOpenPosMeasure := ⟨fun U hU hUne => by
    rw [Measure.comap_apply _ Subtype.val_injective (fun t ht => hS_memb.measurableSet_image' ht) _
      hU.measurableSet]
    exact (hS_emb.isOpenMap _ hU).measure_ne_zero (mulHaarF μF) (hUne.image Subtype.val)⟩
  haveI : ν₂.IsHaarMeasure := ⟨⟩
  haveI : ν₁.IsMulLeftInvariant := ⟨fun s => by
    ext A hA
    rw [Measure.map_apply (continuous_const_mul s).measurable hA,
      Measure.comap_apply _ Subtype.val_injective (fun t ht => hS_memb.measurableSet_image' ht) _
        (hA.preimage (continuous_const_mul s).measurable),
      Measure.comap_apply _ Subtype.val_injective (fun t ht => hS_memb.measurableSet_image' ht) _ hA,
      Measure.map_apply hsq_cont.measurable
        (hS_memb.measurableSet_image' (hA.preimage (continuous_const_mul s).measurable)),
      Measure.map_apply hsq_cont.measurable (hS_memb.measurableSet_image' hA)]
    obtain ⟨a, ha⟩ := s.property
    have ha' : a ^ 2 = (s : Fˣ) := ha
    have hpre_eq : (fun u : Fˣ => u ^ 2) ⁻¹' (Subtype.val '' ((s * ·) ⁻¹' A)) =
        (a * ·) ⁻¹' ((fun u : Fˣ => u ^ 2) ⁻¹' (Subtype.val '' A)) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨t, ht, htu⟩
        refine ⟨s * t, ht, ?_⟩
        change (s : Fˣ) * (t : Fˣ) = (a * u) ^ 2
        rw [mul_pow, ha', htu]
      · rintro ⟨t, ht, htu⟩
        have hst : (s : Fˣ)⁻¹ * (t : Fˣ) = u ^ 2 := by
          have : (s : Fˣ) * u ^ 2 = (t : Fˣ) := by
            calc (s : Fˣ) * u ^ 2 = a ^ 2 * u ^ 2 := by rw [ha']
              _ = (a * u) ^ 2 := (mul_pow a u 2).symm
              _ = (t : Fˣ) := htu.symm
          exact inv_mul_eq_of_eq_mul this.symm
        refine ⟨s⁻¹ * t, ?_, ?_⟩
        · simpa using ht
        · exact hst
    rw [hpre_eq, measure_preimage_mul]⟩
  set B₂' : Set ↥S := Subtype.val ⁻¹' B₂
  have hB₂'_open : IsOpen B₂' := hB₂_open.preimage continuous_subtypeVal
  have hB₂'_img : Subtype.val '' B₂' = B₂ := Set.image_preimage_eq_iff.mpr (by simpa using hB₂_sub)
  have hν₁_B₂' : ν₁ B₂' = 2 * mulHaarF μF B₁ := by
    rw [Measure.comap_apply _ Subtype.val_injective (fun t ht => hS_memb.measurableSet_image' ht) _
      hB₂'_open.measurableSet, hB₂'_img, hmap_B₂]
  have hν₂_B₂' : ν₂ B₂' = mulHaarF μF B₂ := by
    rw [Measure.comap_apply _ Subtype.val_injective (fun t ht => hS_memb.measurableSet_image' ht) _
      hB₂'_open.measurableSet, hB₂'_img]
  have hμB₁_lt : mulHaarF μF B₁ < ∞ := by
    rw [hμB₁]; exact (isCompact_closedBall (0 : F) r).measure_lt_top
  have hμB₁_pos : 0 < mulHaarF μF B₁ := by
    rw [hμB₁]
    exact Measure.measure_pos_of_mem_nhds μF (Metric.closedBall_mem_nhds (0 : F) hr0)
  haveI : IsFiniteMeasureOnCompacts ν₁ := ⟨fun K hK => by
    have h1B₂' : (1 : ↥S) ∈ B₂' := by
      simp only [B₂', Set.mem_preimage, OneMemClass.coe_one, B₂, Units.val_one, E₂,
        mem_leftAddCoset_iff, neg_add_cancel, mem_closedBall_self hcr0.le]
    have hcov : K ⊆ ⋃ s ∈ K, (s * ·) '' B₂' := fun s hs =>
      Set.mem_iUnion₂.mpr ⟨s, hs, 1, h1B₂', mul_one s⟩
    obtain ⟨t, -, htf, ht⟩ := hK.elim_finite_subcover_image
      (fun s _ => (Homeomorph.mulLeft s).isOpenMap _ hB₂'_open) hcov
    let tf : Finset ↥S := htf.toFinset
    have ht' : K ⊆ ⋃ s ∈ tf, (s * ·) '' B₂' := by
      intro x hx
      obtain ⟨s, hst, hxs⟩ := Set.mem_iUnion₂.mp (ht hx)
      exact Set.mem_iUnion₂.mpr ⟨s, htf.mem_toFinset.mpr hst, hxs⟩
    calc ν₁ K ≤ ν₁ (⋃ s ∈ tf, (s * ·) '' B₂') := measure_mono ht'
      _ ≤ ∑ s ∈ tf, ν₁ ((s * ·) '' B₂') := measure_biUnion_finset_le _ _
      _ = ∑ _s ∈ tf, ν₁ B₂' := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have : (s * ·) '' B₂' = (s⁻¹ * ·) ⁻¹' B₂' := by
            ext x; simp [Set.mem_image, eq_inv_mul_iff_mul_eq]
          rw [this, measure_preimage_mul]
      _ < ∞ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ?_
          rw [hν₁_B₂']
          exact ENNReal.mul_lt_top (by norm_num) hμB₁_lt⟩
  have hsmul := Measure.isMulLeftInvariant_eq_smul ν₁ ν₂
  set κ : ℝ≥0 := Measure.haarScalarFactor ν₁ ν₂
  have hκ_eq : (κ : ℝ≥0∞) = ENNReal.ofReal (2 / absF (2 : F)) := by
    have hB := congrArg (fun m : Measure ↥S => m B₂') hsmul
    rw [hν₁_B₂', smul_apply, hν₂_B₂', hμB₂_eq, ENNReal.smul_def, smul_eq_mul] at hB
    have hB2_ne0 : mulHaarF μF B₁ ≠ 0 := hμB₁_pos.ne'
    have hB2_top : mulHaarF μF B₁ ≠ ∞ := hμB₁_lt.ne
    have hmul : (2 : ℝ≥0∞) = (κ : ℝ≥0∞) * ENNReal.ofReal (absF (2 : F)) := by
      have hB' : (2 : ℝ≥0∞) * mulHaarF μF B₁ =
          ((κ : ℝ≥0∞) * ENNReal.ofReal (absF (2 : F))) * mulHaarF μF B₁ := by
        rw [hB, mul_assoc]
      exact (ENNReal.mul_left_inj hB2_ne0 hB2_top).mp hB'
    have habs2_pos : (0 : ℝ) < absF (2 : F) := absF_pos two_ne_zero
    have habs2_ne0 : ENNReal.ofReal (absF (2 : F)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr habs2_pos).ne'
    have habs2_top : ENNReal.ofReal (absF (2 : F)) ≠ ∞ := ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_div_of_pos habs2_pos, ENNReal.ofReal_ofNat]
    exact (ENNReal.eq_div_iff habs2_ne0 habs2_top).mpr (by rw [mul_comm]; exact hmul.symm)
  -- Push `ν₁ = κ • ν₂` back to `Fˣ` along `Subtype.val : ↥S → Fˣ`
  ext A hA
  have hmap_comap : ∀ (m : Measure Fˣ),
      (m.comap (Subtype.val : ↥S → Fˣ)) ((Subtype.val : ↥S → Fˣ) ⁻¹' A) = m (A ∩ (S : Set Fˣ)) := by
    intro m
    rw [Measure.comap_apply _ Subtype.val_injective (fun t ht => hS_memb.measurableSet_image' ht) _
      (hA.preimage continuous_subtypeVal.measurable)]
    congr 1
    ext u
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun ⟨t, ht, htu⟩ => ⟨htu ▸ ht, htu ▸ t.2⟩, fun ⟨huA, huS⟩ => ⟨⟨u, huS⟩, huA, rfl⟩⟩
  have hA_sq : ((mulHaarF μF).map (fun u : Fˣ => u ^ 2)) (A ∩ (S : Set Fˣ)) =
      ((mulHaarF μF).map (fun u : Fˣ => u ^ 2)) A := by
    rw [Measure.map_apply hsq_cont.measurable (hA.inter hS_open.measurableSet),
      Measure.map_apply hsq_cont.measurable hA]
    congr 1
    ext u
    simp only [Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe, and_iff_left_iff_imp]
    intro _
    exact ⟨u, rfl⟩
  have hval := congrArg (fun m : Measure ↥S => m (Subtype.val ⁻¹' A)) hsmul
  rw [hmap_comap, hA_sq, smul_apply, hmap_comap, ENNReal.smul_def, smul_eq_mul, hκ_eq] at hval
  rw [smul_apply, Measure.restrict_apply hA, smul_eq_mul, ← hval]

/-- The Radon–Nikodym density of the pushforward of additive Haar measure `μ_F` under `s ↦ s²`:
`ρ(w) = 2 / (|2|_F √|w|_F)` if `w ∈ (Fˣ)²`, and `0` otherwise. -/
private def sqDensity (w : F) : ℝ :=
  if IsSquare w ∧ w ≠ 0 then 2 / (absF (2 : F) * Real.sqrt (absF w)) else 0

private theorem sqDensity_nonneg (w : F) : 0 ≤ sqDensity w := by
  unfold sqDensity
  split_ifs
  · exact div_nonneg (by norm_num) (mul_nonneg (absF_nonneg _) (Real.sqrt_nonneg _))
  · exact le_rfl

private theorem measurable_sqDensity [MeasurableSpace F] [BorelSpace F] :
    Measurable (sqDensity (F := F)) := by
  unfold sqDensity
  refine Measurable.ite isOpen_isSquare_ne_zero.measurableSet ?_ measurable_const
  exact measurable_const.div (measurable_const.mul (continuous_absF.measurable.sqrt))

private theorem lintegral_eq_lintegral_mulHaarF [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (μF : Measure F) [μF.IsAddHaarMeasure] {h : F → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ s : F, h s ∂μF =
      ∫⁻ u : Fˣ, ENNReal.ofReal (absF (u : F)) * h (u : F) ∂(mulHaarF μF) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have h1 : ∫⁻ s : F, h s ∂μF = ∫⁻ s in ({0} : Set F)ᶜ, h s ∂μF := by
    have hcompl : ({0} : Set F)ᶜ =ᵐ[μF] Set.univ := by
      rw [ae_eq_univ, compl_compl]
      exact measure_singleton_zero_eq_zero μF
    rw [Measure.restrict_congr_set hcompl, Measure.restrict_univ]
  have hrange : Set.range (Units.val : Fˣ → F) = ({0} : Set F)ᶜ := by
    ext x
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.ne_zero, fun hx => ⟨Units.mk0 x hx, rfl⟩⟩
  have hme := measurableEmbedding_unitsVal_F (F := F)
  have hmap_mulHaar : (mulHaarF μF).map (Units.val : Fˣ → F) =
      (μF.withDensity fun x => ENNReal.ofReal (absF x)⁻¹).restrict (Set.range (Units.val : Fˣ → F)) := by
    ext A hA
    rw [Measure.map_apply hme.measurable hA, Measure.restrict_apply hA,
      mulHaarF, hme.comap_apply, Set.image_preimage_eq_inter_range]
  have h2 : ∫⁻ u : Fˣ, ENNReal.ofReal (absF (u : F)) * h (u : F) ∂(mulHaarF μF) =
      ∫⁻ s in Set.range (Units.val : Fˣ → F),
        ENNReal.ofReal (absF s) * h s * ENNReal.ofReal (absF s)⁻¹ ∂μF := by
    rw [← lintegral_map (f := fun s : F => ENNReal.ofReal (absF s) * h s)
        (continuous_absF.measurable.ennreal_ofReal.mul hh) hme.measurable,
      hmap_mulHaar, setLIntegral_withDensity_eq_setLIntegral_mul _
        (f := fun x : F => ENNReal.ofReal (absF x)⁻¹)
        (g := fun s : F => ENNReal.ofReal (absF s) * h s)
        (continuous_absF.measurable.inv.ennreal_ofReal)
        (continuous_absF.measurable.ennreal_ofReal.mul hh)
        hme.measurableSet_range]
    refine setLIntegral_congr_fun hme.measurableSet_range fun s _ => ?_
    simp only [Pi.mul_apply, mul_comm]
  rw [h1, h2, hrange]
  refine setLIntegral_congr_fun isOpen_compl_singleton.measurableSet fun s hs => ?_
  have hs0 : s ≠ 0 := hs
  have habs_pos : 0 < absF s := absF_pos hs0
  rw [mul_right_comm, ← ENNReal.ofReal_mul habs_pos.le, mul_inv_cancel₀ habs_pos.ne',
    ENNReal.ofReal_one, one_mul]

/-- **1D squaring pushforward of additive Haar measure on `F`**:
`μ_F.map (s ↦ s²) = μ_F.withDensity (w ↦ ENNReal.ofReal (sqDensity w))`. -/
private theorem map_sq_addHaar [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] :
    μF.map (fun s : F => s ^ 2) =
      μF.withDensity (fun w => ENNReal.ofReal (sqDensity w)) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  letI : MeasurableSpace Fˣ := borel Fˣ
  haveI : BorelSpace Fˣ := ⟨rfl⟩
  have hsq_meas : Measurable (fun s : F => s ^ 2) := (continuous_pow 2).measurable
  have hsqU_meas : Measurable (fun u : Fˣ => u ^ 2) := (continuous_pow 2).measurable
  ext A hA
  rw [Measure.map_apply hsq_meas hA,
    withDensity_apply _ hA]
  have hL : μF ((fun s : F => s ^ 2) ⁻¹' A) = ∫⁻ s : F, A.indicator 1 (s ^ 2) ∂μF := by
    rw [← lintegral_indicator_one (hsq_meas hA)]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ^ 2 ∈ A <;> simp [hs]
  have hR : ∫⁻ w in A, ENNReal.ofReal (sqDensity w) ∂μF =
      ∫⁻ w : F, ENNReal.ofReal (sqDensity w) * A.indicator 1 w ∂μF := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ A <;> simp [hw]
  rw [hL, hR]
  rw [lintegral_eq_lintegral_mulHaarF μF (h := fun s => A.indicator 1 (s ^ 2))
        ((measurable_one.indicator hA).comp hsq_meas),
    lintegral_eq_lintegral_mulHaarF μF
      (h := fun w => ENNReal.ofReal (sqDensity w) * A.indicator 1 w)
      (measurable_sqDensity.ennreal_ofReal.mul (measurable_one.indicator hA))]
  have hLHS : ∫⁻ u : Fˣ, ENNReal.ofReal (absF (u : F)) * A.indicator 1 ((u : F) ^ 2) ∂(mulHaarF μF) =
      ∫⁻ v : Fˣ, ENNReal.ofReal (Real.sqrt (absF (v : F))) * A.indicator 1 (v : F)
        ∂((mulHaarF μF).map (fun u : Fˣ => u ^ 2)) := by
    rw [lintegral_map
      (f := fun v : Fˣ => ENNReal.ofReal (Real.sqrt (absF (v : F))) * A.indicator 1 (v : F))
      (((continuous_absF.comp Units.continuous_val).measurable.sqrt.ennreal_ofReal).mul
        ((measurable_one.indicator hA).comp Units.continuous_val.measurable))
      hsqU_meas]
    refine lintegral_congr fun u => ?_
    simp only [Units.val_pow_eq_pow_val, absF_pow, Real.sqrt_sq (absF_nonneg _)]
  rw [hLHS, map_sq_mulHaarF μF, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ (f := fun v : Fˣ =>
      ENNReal.ofReal (Real.sqrt (absF (v : F))) * A.indicator 1 (v : F))
      (((continuous_absF.comp Units.continuous_val).measurable.sqrt.ennreal_ofReal).mul
        ((measurable_one.indicator hA).comp Units.continuous_val.measurable)),
    ← lintegral_indicator isOpen_sqSubgroup.measurableSet]
  refine lintegral_congr fun v => ?_
  by_cases hv : v ∈ ((sqSubgroup (F := F) : Subgroup Fˣ) : Set Fˣ)
  · have hvsq : IsSquare (v : F) := (mem_sqSubgroup_iff_val v).mp hv
    have hcond : IsSquare (v : F) ∧ (v : F) ≠ 0 := ⟨hvsq, v.ne_zero⟩
    simp only [Set.indicator_of_mem hv, sqDensity, if_pos hcond]
    have habs_pos : 0 < absF (v : F) := absF_pos v.ne_zero
    have hsqrt_pos : 0 < Real.sqrt (absF (v : F)) := Real.sqrt_pos.mpr habs_pos
    have h2_pos : 0 < absF (2 : F) := absF_pos two_ne_zero
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (by norm_num) h2_pos.le),
      ← mul_assoc, ← ENNReal.ofReal_mul habs_pos.le]
    congr 2
    have hsq_eq : Real.sqrt (absF (v : F)) * Real.sqrt (absF (v : F)) = absF (v : F) :=
      Real.mul_self_sqrt habs_pos.le
    field_simp [h2_pos.ne', hsqrt_pos.ne']
    linarith [hsq_eq]
  · have hvnsq : ¬ IsSquare (v : F) := fun h => hv ((mem_sqSubgroup_iff_val v).mpr h)
    simp [Set.indicator_of_notMem hv, sqDensity, hvnsq]

private theorem lintegral_comp_sq [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] {g : F → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s : F, g (s ^ 2) ∂μF = ∫⁻ w : F, ENNReal.ofReal (sqDensity w) * g w ∂μF := by
  have h1 := lintegral_map (μ := μF) hg (continuous_pow 2).measurable
  rw [map_sq_addHaar μF, lintegral_withDensity_eq_lintegral_mul _
    measurable_sqDensity.ennreal_ofReal hg] at h1
  exact h1.symm

private theorem integral_comp_sq [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] {g : F → ℂ} (hg : Continuous g) :
    ∫ s : F, g (s ^ 2) ∂μF = ∫ w : F, ((sqDensity w : ℝ) : ℂ) * g w ∂μF := by
  have h1 := integral_map (μ := μF) (continuous_pow 2).measurable.aemeasurable
    hg.aestronglyMeasurable
  rw [map_sq_addHaar μF,
    integral_withDensity_eq_integral_toReal_smul measurable_sqDensity.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
  rw [← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sqDensity_nonneg w), Complex.real_smul]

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
                have h2 : ((2 : F) * d)⁻¹ * (2 : F) - d⁻¹ = 0 := by field_simp [two_ne_zero, hd]; ring
                rw [h1, h2, map_one, map_zero, zero_mul, add_zero]
      refine isSS_of_aeval_eq_zero hp_sep.squarefree ?_
      simp [p, pow_two, hsq, Algebra.algebraMap_eq_smul_one]
    · -- Every `Y ∈ lieCentralizer sl2 X` is a scalar multiple of `X`
      have hspan : ∀ Y ∈ lieCentralizer sl2 (X : M2 F), ∃ c : F, Y = c • (X : M2 F) := by
        intro Y hY
        obtain ⟨hYsl, hcomm⟩ := mem_lieCentralizer.mp hY
        have hY11 : Y 1 1 = -Y 0 0 := eq_neg_of_add_eq_zero_right (by rwa [mem_sl2, Matrix.trace_fin_two] at hYsl)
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
                (hB_meas.preimage (by fun_prop : Continuous fun y : F => y * t ^ 2 - 2 * x * t).measurable)]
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
    have hinv_int : ∫⁻ t in B1ᶜ, ENNReal.ofReal (absF t ^ 2)⁻¹ ∂μF ≤ μF B1 := by
      rw [← lintegral_indicator hB1_meas.compl]
      have heq : (fun t : F => B1ᶜ.indicator (fun t => ENNReal.ofReal (absF t ^ 2)⁻¹) t) =
          fun t => ENNReal.ofReal (absF t ^ 2)⁻¹ *
            (fun u : F => B1ᶜ.indicator (1 : F → ℝ≥0∞) u⁻¹) t⁻¹ := by
        funext t; dsimp only; rw [inv_inv]; by_cases ht : t ∈ B1ᶜ <;> simp [ht]
      rw [heq, lintegral_inv_mul_absF_sq_inv μF (g := fun u : F => B1ᶜ.indicator (1 : F → ℝ≥0∞) u⁻¹)
        ((measurable_one.indicator hB1_meas.compl).comp measurable_inv)]
      calc ∫⁻ t : F, B1ᶜ.indicator (1 : F → ℝ≥0∞) t⁻¹ ∂μF
          ≤ ∫⁻ t : F, B1.indicator (1 : F → ℝ≥0∞) t ∂μF := by
            refine lintegral_mono fun t => ?_
            by_cases ht : t⁻¹ ∈ B1ᶜ
            · have ht1 : 1 < ‖t⁻¹‖ := by
                simpa [B1, Set.mem_compl_iff, mem_closedBall_zero_iff] using ht
              have ht0 : t ≠ 0 := by
                intro h0; rw [h0, inv_zero, norm_zero] at ht1; linarith
              have htB1 : t ∈ B1 := by
                rw [mem_closedBall_zero_iff]
                rw [norm_inv] at ht1
                have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
                have : ‖t‖ < 1 := by
                  have := (one_lt_inv₀ hpos).mp ht1; exact this
                exact this.le
              simp [ht, htB1]
            · simp [ht]
        _ = μF B1 := lintegral_indicator_one hB1_meas
    have hm_abs : Measurable (fun t : F => ENNReal.ofReal (absF t ^ 2)⁻¹) :=
      ((continuous_absF.measurable.pow_const 2).inv).ennreal_ofReal
    calc ∫⁻ t in B1ᶜ, G t ∂μF
        ≤ ∫⁻ t in B1ᶜ, ENNReal.ofReal (absF t ^ 2)⁻¹ * (μF B * μF B) ∂μF :=
          setLIntegral_mono_ae (hm_abs.mul_const _).aemeasurable (Filter.Eventually.of_forall hle_out)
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
  have hsq_cont : ContinuousOn (sqDensity (F := F)) {w : F | w ≠ 0} := by
    intro w hw
    have hw0 : w ≠ 0 := hw
    by_cases hsq : IsSquare w
    · have hmem : w ∈ {v : F | IsSquare v ∧ v ≠ 0} := ⟨hsq, hw0⟩
      have hopen : {v : F | IsSquare v ∧ v ≠ 0} ∈ 𝓝 w :=
        isOpen_isSquare_ne_zero.mem_nhds hmem
      have hcont_at : ContinuousAt (fun v : F => 2 / (absF (2 : F) * Real.sqrt (absF v))) w := by
        have habs_pos : 0 < absF w := absF_pos hw0
        have hden : absF (2 : F) * Real.sqrt (absF w) ≠ 0 :=
          mul_ne_zero (absF_pos two_ne_zero).ne' (Real.sqrt_pos.mpr habs_pos).ne'
        exact continuousAt_const.div
          (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp (continuousAt_absF hw0)))
          hden
      have hev : sqDensity =ᶠ[𝓝 w] fun v : F => 2 / (absF (2 : F) * Real.sqrt (absF v)) := by
        filter_upwards [hopen] with v hv
        simp only [sqDensity, if_pos hv]
      exact (hcont_at.congr hev.symm).continuousWithinAt
    · have hmem : w ∈ {v : F | ¬ IsSquare v ∧ v ≠ 0} := ⟨hsq, hw0⟩
      have hopen : {v : F | ¬ IsSquare v ∧ v ≠ 0} ∈ 𝓝 w :=
        isOpen_not_isSquare_ne_zero.mem_nhds hmem
      have hev : sqDensity =ᶠ[𝓝 w] fun _ : F => (0 : ℝ) := by
        filter_upwards [hopen] with v hv
        have hnot : ¬ (IsSquare v ∧ v ≠ 0) := fun h => hv.1 h.1
        simp only [sqDensity, if_neg hnot]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hdet_cont : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => -(X : M2 F).det) :=
    continuous_subtypeVal.matrix_det.neg
  have hmaps : Set.MapsTo (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => -(X : M2 F).det)
      {X : ↥(sl2 : LieSubalgebra F (M2 F)) | IsRegularSS sl2 (X : M2 F)} {w : F | w ≠ 0} := by
    intro X hX
    exact neg_ne_zero.mpr ((isRegularSS_sl2_iff_det_ne_zero X).mp hX)
  exact Complex.continuous_ofReal.comp_continuousOn (hsq_cont.comp hdet_cont.continuousOn hmaps)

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
    exact Complex.continuous_ofReal.measurable.comp (measurable_sqDensity.comp hcont_poly.measurable)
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
        ∫⁻ z : F, ENNReal.ofReal (sqDensity (x ^ 2 + y * z)) * B.indicator (1 : F → ℝ≥0∞) z ∂μF := by
      rw [← lintegral_indicator hB_meas]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ B <;> simp [hz]
    -- Change of variables `w = x² + y z`, i.e., `z = (w - x²) y⁻¹`
    have h2 : ∫⁻ z : F, ENNReal.ofReal (sqDensity (x ^ 2 + y * z)) * B.indicator (1 : F → ℝ≥0∞) z ∂μF =
        ENNReal.ofReal (absF y)⁻¹ *
          ∫⁻ w : F, ENNReal.ofReal (sqDensity w) * B.indicator (1 : F → ℝ≥0∞) ((w - x ^ 2) * y⁻¹) ∂μF := by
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
    have h3 : ∫⁻ w : F, ENNReal.ofReal (sqDensity w) * B.indicator (1 : F → ℝ≥0∞) ((w - x ^ 2) * y⁻¹) ∂μF =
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
      _ = 0 := by simp [measure_singleton_zero_eq_zero μF]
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
      Metric.closedBall (0 : F) R' ×ˢ (Metric.closedBall (0 : F) R' ×ˢ Metric.closedBall (0 : F) R') := by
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
  have hres : ((Real.toNNReal (Real.sqrt (absF (2 : F))) • (μF.prod (μF.prod μF))).map eSL2).restrict K =
      ((Real.toNNReal (Real.sqrt (absF (2 : F))) • (μF.prod (μF.prod μF))).restrict (h ⁻¹' K)).map eSL2 := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.map_apply hme.measurable (hA.inter hK.isClosed.measurableSet),
      Measure.map_apply hme.measurable hA, Measure.restrict_apply (hme.measurable hA)]
    rfl
  rw [hres]
  exact hme.integrable_map_iff.mpr hint_box

/-- `f̂ ∘ regOrbitParam` is integrable on `(F × F, μ_F × μ_F)` for any test function `f` on `𝔰𝔩₂`. -/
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
  have hnd : (restrictForm (sl2 : LieSubalgebra F (M2 F)) (trForm (F := F))).Nondegenerate := by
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
        simp only [sl2ProdForm_apply, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2 h3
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
        simp only [sl2ProdForm_apply, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2 h3
        ext
        · exact (mul_eq_zero.mp h1).resolve_left two_ne_zero
        · exact h2
        · exact h3
      exact eSL2.symm.injective (hsymm0.trans (map_zero _).symm)
  set fhat : ↥(sl2 : LieSubalgebra F (M2 F)) → ℂ := fourierLie sl2 trForm ψ f
  have hfhat_cont : Continuous fhat :=
    continuous_fourierWRT (μ := selfDualHaar sl2 trForm ψ) (restrictForm sl2 trForm) ψ hf
  have hfhat_cs : HasCompactSupport fhat :=
    hasCompactSupport_fourierWRT (μ := selfDualHaar sl2 trForm ψ) hnd ψ hf
  obtain ⟨M, hM⟩ := hfhat_cont.bounded_above_of_compact_support hfhat_cs
  set M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  have hK : IsCompact (tsupport fhat) := hfhat_cs.isCompact
  have h01_cont : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => ‖(X : M2 F) 0 1‖) := by
    have hval : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => (X : M2 F)) := continuous_subtypeVal
    exact ((continuous_apply 1).comp ((continuous_apply 0).comp hval)).norm
  have h10_cont : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => ‖(X : M2 F) 1 0‖) := by
    have hval : Continuous (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) => (X : M2 F)) := continuous_subtypeVal
    exact ((continuous_apply 0).comp ((continuous_apply 1).comp hval)).norm
  obtain ⟨R₁, hR₁⟩ := (hK.image h01_cont).isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨R₂, hR₂⟩ := (hK.image h10_cont).isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max (max R₁ R₂) 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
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
  -- Bound `(μF.prod μF) SR < ∞`
  have hSR_fin : (μF.prod μF) SR < ∞ := by
    set B : Set F := Metric.closedBall (0 : F) R
    set B1 : Set F := Metric.closedBall (0 : F) 1
    have hB_fin : μF B < ∞ := (isCompact_closedBall (0 : F) R).measure_lt_top
    have hB1_fin : μF B1 < ∞ := (isCompact_closedBall (0 : F) 1).measure_lt_top
    have hB1_meas : MeasurableSet B1 := isClosed_closedBall.measurableSet
    rw [← lintegral_indicator_one hSR_meas, lintegral_prod _ (measurable_one.indicator hSR_meas).aemeasurable]
    rw [← lintegral_add_compl _ hB1_meas]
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
      have hinv_int : ∫⁻ t in B1ᶜ, ENNReal.ofReal (absF t ^ 2)⁻¹ ∂μF ≤ μF B1 := by
        rw [← lintegral_indicator hB1_meas.compl]
        have heq : (fun t : F => B1ᶜ.indicator (fun t => ENNReal.ofReal (absF t ^ 2)⁻¹) t) =
            fun t => ENNReal.ofReal (absF t ^ 2)⁻¹ *
              (fun u : F => B1ᶜ.indicator (1 : F → ℝ≥0∞) u⁻¹) t⁻¹ := by
          funext t; dsimp only; rw [inv_inv]; by_cases ht : t ∈ B1ᶜ <;> simp [ht]
        rw [heq, lintegral_inv_mul_absF_sq_inv μF (g := fun u : F => B1ᶜ.indicator (1 : F → ℝ≥0∞) u⁻¹)
          ((measurable_one.indicator hB1_meas.compl).comp measurable_inv)]
        calc ∫⁻ t : F, B1ᶜ.indicator (1 : F → ℝ≥0∞) t⁻¹ ∂μF
            ≤ ∫⁻ t : F, B1.indicator (1 : F → ℝ≥0∞) t ∂μF := by
              refine lintegral_mono fun t => ?_
              by_cases ht : t⁻¹ ∈ B1ᶜ
              · have ht1 : 1 < ‖t⁻¹‖ := by
                  simpa [B1, Set.mem_compl_iff, mem_closedBall_zero_iff] using ht
                have ht0 : t ≠ 0 := by
                  intro h0; rw [h0, inv_zero, norm_zero] at ht1; linarith
                have htB1 : t ∈ B1 := by
                  rw [mem_closedBall_zero_iff]
                  rw [norm_inv] at ht1
                  exact ((one_lt_inv₀ (norm_pos_iff.mpr ht0)).mp ht1).le
                simp [ht, htB1]
              · simp [ht]
          _ = μF B1 := lintegral_indicator_one hB1_meas
      have hm_abs : Measurable (fun t : F => ENNReal.ofReal (absF t ^ 2)⁻¹) :=
        ((continuous_absF.measurable.pow_const 2).inv).ennreal_ofReal
      calc ∫⁻ t in B1ᶜ, ∫⁻ b : F, SR.indicator (1 : F × F → ℝ≥0∞) (t, b) ∂μF ∂μF
          ≤ ∫⁻ t in B1ᶜ, ENNReal.ofReal (absF t ^ 2)⁻¹ * μF B ∂μF :=
            setLIntegral_mono_ae (hm_abs.mul_const _).aemeasurable (Filter.Eventually.of_forall hle_out)
        _ = (∫⁻ t in B1ᶜ, ENNReal.ofReal (absF t ^ 2)⁻¹ ∂μF) * μF B :=
            lintegral_mul_const (μF B) hm_abs
        _ ≤ μF B1 * μF B := by gcongr
        _ < ∞ := ENNReal.mul_lt_top hB1_fin hB_fin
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
  let em : (F × (F × F)) ≃ᵐ ↥(sl2 : LieSubalgebra F (M2 F)) := h.toMeasurableEquiv
  have hem : (em : F × (F × F) → ↥(sl2 : LieSubalgebra F (M2 F))) = eSL2 := rfl
  set f₀ : F × (F × F) → ℂ := f ∘ eSL2
  have hf₀ : IsTestFn f₀ := ⟨hf.1.comp_continuous continuous_eSL2, hf.2.comp_homeomorph h⟩
  have hf₀_cont : Continuous f₀ := hf₀.1.continuous
  set c₂ : ℝ := Real.sqrt (absF (2 : F))
  have hc₂_nonneg : 0 ≤ c₂ := Real.sqrt_nonneg _
  -- Bound `f₀` on a compact box `B × (B × B)` and extract a uniform `z`-period `δ > 0`
  obtain ⟨M, hM⟩ := hf₀_cont.bounded_above_of_compact_support hf₀.2
  set M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  obtain ⟨R₀, hR₀⟩ := hf₀.2.isCompact.isBounded.subset_closedBall (0 : F × (F × F))
  set R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  set B : Set F := Metric.closedBall (0 : F) R
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hB_fin : μF B < ∞ := (isCompact_closedBall (0 : F) R).measure_lt_top
  have htsupp_box : tsupport f₀ ⊆ B ×ˢ (B ×ˢ B) := by
    intro p hp
    have hnorm : ‖p‖ ≤ R := (mem_closedBall_zero_iff.mp (hR₀ hp)).trans (le_max_left R₀ 1)
    have h1 : ‖p.1‖ ≤ R := (norm_fst_le p).trans hnorm
    have h2 : ‖p.2‖ ≤ R := (norm_snd_le p).trans hnorm
    exact ⟨mem_closedBall_zero_iff.mpr h1,
      mem_closedBall_zero_iff.mpr ((norm_fst_le p.2).trans h2),
      mem_closedBall_zero_iff.mpr ((norm_snd_le p.2).trans h2)⟩
  have hf₀_zero_of_notMem : ∀ x y z : F, ¬ (x ∈ B ∧ y ∈ B ∧ z ∈ B) → f₀ (x, (y, z)) = 0 := by
    intro x y z hnot
    by_contra hne
    have := htsupp_box (subset_tsupport f₀ hne)
    exact hnot ⟨this.1, this.2.1, this.2.2⟩
  -- Uniform `z`-periodicity of `f₀` from `TauCeti.isOpen_addRightTranslationStabilizer_of_hasCompactSupport`
  have hstab_open := TauCeti.isOpen_addRightTranslationStabilizer_of_hasCompactSupport hf₀.1 hf₀.2
  have hstab_nhds : ((TauCeti.addRightTranslationStabilizer f₀ : AddSubgroup (F × (F × F))) :
      Set (F × (F × F))) ∈ 𝓝 (0 : F × (F × F)) :=
    hstab_open.mem_nhds (zero_mem _)
  have hinj_z : Continuous (fun h : F => ((0 : F), ((0 : F), h))) := by fun_prop
  have hz_nhds : (fun h : F => ((0 : F), ((0 : F), h))) ⁻¹'
      ((TauCeti.addRightTranslationStabilizer f₀ : AddSubgroup (F × (F × F))) : Set (F × (F × F))) ∈
      𝓝 (0 : F) :=
    hinj_z.continuousAt.preimage_mem_nhds hstab_nhds
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hz_nhds
  have hf₀_per : ∀ h : F, ‖h‖ < δ → ∀ x y z : F, f₀ (x, (y, z + h)) = f₀ (x, (y, z)) := by
    intro h hh x y z
    have hmem : ((0 : F), ((0 : F), h)) ∈ TauCeti.addRightTranslationStabilizer f₀ :=
      hδ_sub (by simpa [Metric.mem_ball, dist_zero_right] using hh)
    have hact := TauCeti.mem_addRightTranslationStabilizer.mp hmem (x, (y, z))
    simpa using hact
  -- Cutoff radius `Rb` in `b` beyond which all `z`-Fourier integrals vanish
  have haddChar_add : ∀ u v : F, ψ (u + v) = ψ u * ψ v := fun u v => by
    change ((ψ.toAddChar (u + v) : Circle) : ℂ) =
      ((ψ.toAddChar u : Circle) : ℂ) * ((ψ.toAddChar v : Circle) : ℂ)
    rw [AddChar.map_add_eq_mul]
    rfl
  have ⟨a₀, ha₀⟩ : ∃ a₀ : F, ψ a₀ ≠ 1 := by
    by_contra h
    push Not at h
    exact ψ.ne_one (by ext x; exact h x)
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0; rw [h0] at ha₀
    exact ha₀ (by show ((ψ.toAddChar 0 : Circle) : ℂ) = 1; simp)
  set Rb : ℝ := ‖a₀‖ / (δ / 2) + 1
  have hRb_pos : 0 < Rb := by positivity
  set Bb : Set F := Metric.closedBall (0 : F) Rb
  have hBb_meas : MeasurableSet Bb := isClosed_closedBall.measurableSet
  have hBb_fin : μF Bb < ∞ := (isCompact_closedBall (0 : F) Rb).measure_lt_top
  -- Step 1: Unwrap LHS along `regOrbitParam` into `∫ t, ∫ b, ...`
  have hfhat_int := integrable_fourierLie_comp_regOrbitParam ψ hf
  have hLHS1 : ∫ N, fourierLie sl2 trForm ψ f N ∂(regOrbitMeasure ψ) =
      ∫ t : F, ∫ b : F, fourierLie sl2 trForm ψ f (regOrbitParam (t, b)) ∂μF ∂μF := by
    have hcont_fl : Continuous (fourierLie sl2 trForm ψ f) :=
      continuous_fourierWRT (μ := selfDualHaar sl2 trForm ψ) (restrictForm sl2 trForm) ψ hf
    rw [regOrbitMeasure_eq,
      integral_map continuous_regOrbitParam.measurable.aemeasurable hcont_fl.aestronglyMeasurable,
      integral_prod _ hfhat_int]
  -- Step 2: Unwrap `fourierLie` at `regOrbitParam (t, b)` using `selfDualHaar_sl2_eq`
  set Iz : F → F → F → F → ℂ := fun t x y b =>
    ∫ z : F, f₀ (x, (y, z)) * (ψ (b * (z + 2 * x * t - y * t ^ 2)) : ℂ) ∂μF
  have hfourier_eq : ∀ t b : F,
      fourierLie sl2 trForm ψ f (regOrbitParam (t, b)) =
        (c₂ : ℂ) * ∫ p : F × F, Iz t p.1 p.2 b ∂(μF.prod μF) := by
    intro t b
    unfold fourierLie fourierWRT
    rw [selfDualHaar_sl2_eq ψ, ← hem, integral_map_equiv em]
    simp only [hem, trForm_eSL2_regOrbitParam]
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ hc₂_nonneg,
      Complex.real_smul]
    congr 1
    -- Reassociate `(x, (y, z))` to `((x, y), z)` via `MeasurableEquiv.prodAssoc`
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
        (hf₀_cont.comp (by fun_prop)).mul ((continuous_addChar_val ψ).comp (by fun_prop))
      have hcs_q : HasCompactSupport (fun q : (F × F) × F =>
          f₀ (q.1.1, (q.1.2, q.2)) * (ψ (b * (q.2 + 2 * q.1.1 * t - q.1.2 * t ^ 2)) : ℂ)) :=
        (hf₀.2.comp_homeomorph (Homeomorph.prodAssoc F F F)).mul_right
      exact hcont_q.integrable_of_hasCompactSupport hcs_q
    rw [integral_prod _ hint_q]
  -- Step 3: For fixed `t`, swap `∫ b` with `∫ (x, y)` and apply 1D Fourier inversion in `(b, z)`
  have hIz_zero_b : ∀ t x y b : F, b ∉ Bb → Iz t x y b = 0 := by
    intro t x y b hb
    have hb_gt : Rb < ‖b‖ := by simpa [Bb, mem_closedBall_zero_iff] using hb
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
    have hshift : Iz t x y b = (ψ (b * h₀) : ℂ) * Iz t x y b := by
      calc Iz t x y b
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
            rw [harg, haddChar_add]
            ring
        _ = (ψ (b * h₀) : ℂ) * Iz t x y b := integral_const_mul _ _
    have hψ_ne : (ψ (b * h₀) : ℂ) ≠ 1 := by
      have hbh : b * h₀ = a₀ := by simp only [h₀]; field_simp [hb0]
      rw [hbh]
      exact ha₀
    have hmul0 : (1 - (ψ (b * h₀) : ℂ)) * Iz t x y b = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hψ_ne.symm)
  have hIz_zero_xy : ∀ t x y b : F, ¬ (x ∈ B ∧ y ∈ B) → Iz t x y b = 0 := by
    intro t x y b hnot
    have h0 : (fun z : F => f₀ (x, (y, z)) * (ψ (b * (z + 2 * x * t - y * t ^ 2)) : ℂ)) =
        fun _ => 0 := by
      funext z
      rw [hf₀_zero_of_notMem x y z (fun h => hnot ⟨h.1, h.2.1⟩), zero_mul]
    show ∫ z : F, f₀ (x, (y, z)) * (ψ (b * (z + 2 * x * t - y * t ^ 2)) : ℂ) ∂μF = 0
    rw [h0, integral_zero]
  have hIz_bound : ∀ t x y b : F, ‖Iz t x y b‖ ≤ M' * (μF B).toReal := by
    intro t x y b
    calc ‖Iz t x y b‖
        ≤ ∫ z : F, ‖f₀ (x, (y, z)) * (ψ (b * (z + 2 * x * t - y * t ^ 2)) : ℂ)‖ ∂μF :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z : F, B.indicator (fun _ => M') z ∂μF := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            ((integrable_indicator_iff hB_meas).mpr (integrableOn_const hB_fin.ne)) ?_
          filter_upwards with z
          rw [norm_mul, norm_addChar_apply, mul_one]
          by_cases hz : z ∈ B
          · rw [Set.indicator_of_mem hz]
            exact (hM (x, (y, z))).trans (le_max_left M 0)
          · rw [Set.indicator_of_notMem hz,
              hf₀_zero_of_notMem x y z (fun h => hz h.2.2), norm_zero]
      _ = M' * (μF B).toReal := by
          rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_comm, Measure.real]
  have hstep3 : ∀ t : F,
      ∫ b : F, (∫ p : F × F, Iz t p.1 p.2 b ∂(μF.prod μF)) ∂μF =
        ∫ p : F × F, f₀ (p.1, (p.2, p.2 * t ^ 2 - 2 * p.1 * t)) ∂(μF.prod μF) := by
    intro t
    have hsm_all : StronglyMeasurable (fun q : (F × (F × F)) × F =>
        f₀ (q.1.2.1, (q.1.2.2, q.2)) *
          (ψ (q.1.1 * (q.2 + 2 * q.1.2.1 * t - q.1.2.2 * t ^ 2)) : ℂ)) :=
      ((hf₀_cont.comp (by fun_prop)).mul ((continuous_addChar_val ψ).comp (by fun_prop))).stronglyMeasurable
    have hsm_Iz : StronglyMeasurable (fun q : F × (F × F) => Iz t q.2.1 q.2.2 q.1) :=
      hsm_all.integral_prod_right'
    have hint_Iz : Integrable (fun q : F × (F × F) => Iz t q.2.1 q.2.2 q.1)
        (μF.prod (μF.prod μF)) := by
      refine ⟨hsm_Iz.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      set box : Set (F × (F × F)) := Bb ×ˢ (B ×ˢ B)
      have hbox_meas : MeasurableSet box := hBb_meas.prod (hB_meas.prod hB_meas)
      have hbox_fin : (μF.prod (μF.prod μF)) box < ∞ := by
        rw [Measure.prod_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top hBb_fin (ENNReal.mul_lt_top hB_fin hB_fin)
      calc ∫⁻ q : F × (F × F), ‖Iz t q.2.1 q.2.2 q.1‖ₑ ∂(μF.prod (μF.prod μF))
          ≤ ∫⁻ q : F × (F × F), box.indicator (fun _ => ENNReal.ofReal (M' * (μF B).toReal)) q
              ∂(μF.prod (μF.prod μF)) := by
            refine lintegral_mono fun ⟨b, x, y⟩ => ?_
            by_cases hq : (b, (x, y)) ∈ box
            · rw [Set.indicator_of_mem hq, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hIz_bound t x y b)
            · have h0 : Iz t x y b = 0 := by
                by_cases hb : b ∈ Bb
                · exact hIz_zero_xy t x y b (fun hxy => hq ⟨hb, hxy.1, hxy.2⟩)
                · exact hIz_zero_b t x y b hb
              simp [hq, h0]
        _ = ENNReal.ofReal (M' * (μF B).toReal) * (μF.prod (μF.prod μF)) box := by
            rw [lintegral_indicator hbox_meas, setLIntegral_const]
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbox_fin
    rw [integral_integral_swap hint_Iz]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨x, y⟩ => ?_)
    -- Apply 1D Fourier inversion for `g z = f₀ (x, (y, z))`
    set g : F → ℂ := fun z => f₀ (x, (y, z))
    have hg_test : IsTestFn g := by
      have hinj : Continuous (fun z : F => (x, (y, z))) := by fun_prop
      refine ⟨hf₀.1.comp_continuous hinj, HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : F) R) fun z hz => ?_⟩
      by_contra hnot
      exact hz (hf₀_zero_of_notMem x y z (fun h => hnot h.2.2))
    have hinv1 := hsdF.2 g hg_test (y * t ^ 2 - 2 * x * t)
    have hIz_eq_four : ∀ b : F, Iz t x y b =
        fourierWRT μF (LinearMap.mul F F) ψ g b *
          (ψ (-((LinearMap.mul F F) (y * t ^ 2 - 2 * x * t) b)) : ℂ) := fun b => by
      unfold fourierWRT
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only [g, LinearMap.mul_apply']
      rw [mul_assoc (f₀ (x, (y, z))), ← haddChar_add]
      congr 2
      ring
    simp_rw [hIz_eq_four]
    exact hinv1
  -- Step 4: Swap `∫ t` with `∫ (x, y)` using `lintegral_quadratic_box_lt_top`
  have hint_txy : Integrable
      (fun q : F × (F × F) => f₀ (q.2.1, (q.2.2, q.2.2 * q.1 ^ 2 - 2 * q.2.1 * q.1)))
      (μF.prod (μF.prod μF)) := by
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
            exact ENNReal.ofReal_le_ofReal ((hM _).trans (le_max_left M 0))
          · rw [hf₀_zero_of_notMem x y (y * t ^ 2 - 2 * x * t) hmem, eNorm_zero]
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
  -- Step 5: For fixed `x` and `y ≠ 0`, compute `∫ t, f₀ (x, (y, y t² - 2 x t)) dt`
  have hstep5 : ∀ x y : F, y ≠ 0 →
      ∫ t : F, f₀ (x, (y, y * t ^ 2 - 2 * x * t)) ∂μF =
        ∫ z : F, f₀ (x, (y, z)) * jReg (eSL2 (x, (y, z))) ∂μF := by
    intro x y hy
    have hcomplete : (fun t : F => f₀ (x, (y, y * t ^ 2 - 2 * x * t))) =
        fun t => f₀ (x, (y, ((y * (t - x * y⁻¹)) ^ 2 - x ^ 2) * y⁻¹)) := by
      funext t; congr 3; field_simp [hy]; ring
    rw [hcomplete, integral_sub_right_eq_self (fun u : F => f₀ (x, (y, ((y * u) ^ 2 - x ^ 2) * y⁻¹)))
      (x * y⁻¹)]
    have hsmul1 := integral_comp_smul_absF μF hy
      (fun s : F => f₀ (x, (y, (s ^ 2 - x ^ 2) * y⁻¹)))
    simp only [Module.finrank_self, pow_one, smul_eq_mul] at hsmul1
    rw [hsmul1]
    have hg_cont : Continuous (fun w : F => f₀ (x, (y, (w - x ^ 2) * y⁻¹))) :=
      hf₀_cont.comp (by fun_prop)
    rw [integral_comp_sq μF hg_cont]
    -- Substitute `w = y z + x²` via `integral_add_right_eq_self` and `integral_comp_smul_absF`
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
  -- Step 6: Assemble the full chain from LHS to RHS
  have hRHS : ∫ X, f X * jReg X ∂(selfDualHaar sl2 trForm ψ) =
      (c₂ : ℂ) * ∫ p : F × F, (∫ z : F, f₀ (p.1, (p.2, z)) * jReg (eSL2 (p.1, (p.2, z))) ∂μF)
        ∂(μF.prod μF) := by
    rw [selfDualHaar_sl2_eq ψ, ← hem, integral_map_equiv em]
    simp only [hem]
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ hc₂_nonneg,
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
          have hdet_eq : ∀ p : F × (F × F), -(eSL2 p : M2 F).det = p.1 ^ 2 + p.2.1 * p.2.2 := fun p => by
            rw [eSL2_det, neg_neg]
          show Measurable (fun p : F × (F × F) => ((sqDensity (-(eSL2 p : M2 F).det) : ℝ) : ℂ))
          simp_rw [hdet_eq]
          exact Complex.continuous_ofReal.measurable.comp
            (measurable_sqDensity.comp (by fun_prop : Continuous fun p : F × (F × F) =>
              p.1 ^ 2 + p.2.1 * p.2.2).measurable)
        exact (hf₀_cont.aestronglyMeasurable.mul hj_meas.aestronglyMeasurable)
      · by_cases hp : p ∈ B ×ˢ (B ×ˢ B)
        · rw [Set.indicator_of_mem hp, norm_mul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right ((hM p).trans (le_max_left M 0)) (norm_nonneg _)
        · have hf0 : f₀ p = 0 := hf₀_zero_of_notMem p.1 p.2.1 p.2.2 (fun h => hp ⟨h.1, h.2.1, h.2.2⟩)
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
  have hne0_prod : ∀ᵐ p : F × F ∂(μF.prod μF), p.2 ≠ 0 := by
    rw [ae_iff]
    have hset : {p : F × F | ¬ p.2 ≠ 0} = Set.univ ×ˢ ({0} : Set F) := by ext p; simp
    rw [hset, Measure.prod_prod, measure_singleton_zero_eq_zero μF, mul_zero]
  rw [hLHS1, hRHS]
  simp_rw [hfourier_eq, integral_const_mul, hstep3]
  rw [integral_integral_swap hint_txy]
  congr 1
  exact integral_congr_ae (hne0_prod.mono fun ⟨x, y⟩ hy => hstep5 x y hy)

/-- **`jReg` satisfies `IsJHat` for `O_reg`**, proved directly without `hc_exists_isOrbitMeasure_isJHat`. -/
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
  rw [if_pos hcond, absF_pow, Real.sqrt_sq (absF_nonneg x), ← absF_mul]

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
  rw [if_neg hnot]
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

