import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.OperatorIdeal.Nuclear.Comparison
import GSpinGGP.Foundations.NuclearTraceHilbert

/-!
# The trace of a nuclear operator on a Hilbert space

Let `E` be a Hilbert space over `𝕜 = ℝ` or `ℂ`. An operator `T : E →L[𝕜] E` is *nuclear*
(`TauCeti.nuclearOperators`) when `T v = ∑ n, f n v • y n` for functionals `f n` and vectors `y n`
with `∑ n, ‖f n‖ * ‖y n‖ < ∞`. Tau Ceti defines the nuclear trace
`TauCeti.NuclearOperator.trace`, `∑ n, f n (y n)`, on every Banach space for which the tensor trace
vanishes on the kernel of `E* ⊗̂π E → (E →L[𝕜] E)`; by Grothendieck this is the approximation
property. A Hilbert space has the metric approximation property, being isometric to `ℓ²(ι, 𝕜)`
through a Hilbert basis, so the nuclear trace is defined on every Hilbert space
(`GSpinGGP/Foundations/NuclearTraceHilbert.lean`).

`GSpinGGP.hilbertTrace T` is that trace when `T` is nuclear and `0` otherwise. The definition
involves no choice of basis or of series representation. For every Hilbert basis `b` of `E` and
every nuclear `T`, `∑ i, ⟪b i, T (b i)⟫` converges unconditionally to `hilbertTrace T`
(`GSpinGGP.hasSum_hilbertTrace`): the familiar definition of the trace through a basis is a
theorem, and in particular it does not depend on the basis.

On a Hilbert space the nuclear operators are exactly the trace-class operators (summable
approximation numbers, `ContinuousLinearMap.nuclearENorm ≠ ∞`; the converse inclusion is the
Schmidt decomposition). Only the inclusion nuclear ⊆ trace class (finite nuclear norm) is
formalized (Tau Ceti `ContinuousLinearMap.nuclearENorm_le_nuclearGauge`), and the definition is
guarded by nuclearity, so that every statement here is proved. An operator of infinite
`nuclearENorm` has trace `0` (`GSpinGGP.hilbertTrace_eq_zero_of_nuclearENorm_eq_top`).

Off the nuclear operators the value is the junk value `0`. A statement that uses `hilbertTrace T`
as the trace of `T` should therefore carry `T ∈ TauCeti.nuclearOperators 𝕜 E E` as a hypothesis;
additivity (`GSpinGGP.hilbertTrace_add`) needs both operands nuclear.

## Main declarations

* `GSpinGGP.hilbertTrace`: the trace, with junk value `0` off the nuclear operators.
* `GSpinGGP.hasSum_hilbertTrace`: the trace is `∑ i, ⟪b i, T (b i)⟫` for every Hilbert basis `b`.
* `GSpinGGP.hasSum_hilbertTrace_of_hasSum`: the trace of `∑ n, f n (·) • y n` is `∑ n, f n (y n)`.
* `GSpinGGP.hilbertTrace_add`, `GSpinGGP.hilbertTrace_smul`, `GSpinGGP.hilbertTrace_sum`:
  linearity on nuclear operators.
* `GSpinGGP.hilbertTrace_eq_add_orthogonal`: orthogonal splitting
  `tr A = tr (p_W A|_W) + tr (p_{Wᗮ} A|_{Wᗮ})` for nuclear `A` and closed `W`.
* `GSpinGGP.hasSum_innerSL_smul_of_orthogonal`, `GSpinGGP.mem_nuclearOperators_of_orthogonal`,
  `GSpinGGP.hilbertTrace_eq_sum_of_orthogonal`: finite-rank expansion, nuclearity, and basis trace
  for operators vanishing on the orthogonal complement of a finite-dimensional subspace.
* `GSpinGGP.hilbertTrace_smulRight`, `GSpinGGP.hilbertTrace_innerSL_smulRight`: rank-one operators.
* `GSpinGGP.hilbertTrace_comp_comm`: `tr (A T) = tr (T A)` for `T` nuclear.
* `GSpinGGP.hilbertTrace_comp_equiv`: `tr (T U) = tr (U T)` for `U` invertible, `T` bounded.
* `GSpinGGP.hilbertTrace_adjoint`: `tr T* = conj (tr T)` for every bounded `T`.
* `GSpinGGP.hilbertTrace_eq_trace`: in finite dimension, `hilbertTrace` is `LinearMap.trace`.
* `GSpinGGP.hilbertTrace_id_of_not_finiteDimensional`: the identity of an infinite-dimensional
  Hilbert space is not trace class, so its trace is the junk value `0`.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapters 1–3.
-/

noncomputable section

open scoped InnerProductSpace ENNReal

open TauCeti

namespace GSpinGGP

section Trace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

open Classical in
/-- The **trace** of a bounded operator `T` on a Hilbert space: the nuclear trace
`∑ n, f n (y n)` of any representation `T v = ∑ n, f n v • y n` with `∑ n, ‖f n‖ * ‖y n‖ < ∞`
when `T` is nuclear (trace class: on Hilbert spaces the classes coincide; only one inclusion is
formalized), and the junk value `0` otherwise. For every Hilbert basis `b`
it equals `∑ i, ⟪b i, T (b i)⟫` (`hasSum_hilbertTrace`). -/
def hilbertTrace (T : E →L[𝕜] E) : 𝕜 :=
  if hT : T ∈ nuclearOperators 𝕜 E E then
    NuclearOperator.trace (InnerProductSpace.ker_toContinuousLinearMap_le_ker_trace 𝕜 E)
      (NuclearOperator.mk' hT)
  else 0

theorem hilbertTrace_of_mem {T : E →L[𝕜] E} (hT : T ∈ nuclearOperators 𝕜 E E) :
    hilbertTrace T =
      NuclearOperator.trace (InnerProductSpace.ker_toContinuousLinearMap_le_ker_trace 𝕜 E)
        (NuclearOperator.mk' hT) :=
  dite_eq_left hT

/-- The junk value: the trace of an operator that is not nuclear is `0`. -/
theorem hilbertTrace_of_notMem {T : E →L[𝕜] E} (hT : T ∉ nuclearOperators 𝕜 E E) :
    hilbertTrace T = 0 :=
  dite_eq_right hT

/-- On `TauCeti.NuclearOperator 𝕜 E E`, `hilbertTrace` is Tau Ceti's nuclear trace. -/
theorem hilbertTrace_toContinuousLinearMap (T : NuclearOperator 𝕜 E E) :
    hilbertTrace T.toContinuousLinearMap =
      NuclearOperator.trace (InnerProductSpace.ker_toContinuousLinearMap_le_ker_trace 𝕜 E) T := by
  rw [hilbertTrace_of_mem T.toContinuousLinearMap_mem]
  rfl

/-- An operator whose approximation numbers are not summable has trace `0`. -/
theorem hilbertTrace_eq_zero_of_nuclearENorm_eq_top {T : E →L[𝕜] E} (h : T.nuclearENorm = ∞) :
    hilbertTrace T = 0 := by
  refine hilbertTrace_of_notMem fun hT ↦ ?_
  have := (nuclearGauge_lt_top_iff.2 hT).trans_le' T.nuclearENorm_le_nuclearGauge
  simp [h] at this

/-- **Trace of a nuclear series.** If `T v = ∑ i, f i v • y i` with `∑ i, ‖f i‖ * ‖y i‖ < ∞`, then
`T` is nuclear and its trace is `∑ i, f i (y i)`. -/
theorem hasSum_hilbertTrace_of_hasSum {ι : Type*} {T : E →L[𝕜] E} {f : ι → StrongDual 𝕜 E}
    {y : ι → E} (hfy : Summable fun i ↦ ‖f i‖ * ‖y i‖)
    (hT : ∀ v, HasSum (fun i ↦ f i v • y i) (T v)) :
    HasSum (fun i ↦ f i (y i)) (hilbertTrace T) := by
  rw [hilbertTrace_of_mem (mem_nuclearOperators_of_hasSum hfy hT)]
  exact NuclearOperator.hasSum_trace _ hfy hT

/-- **Basis independence.** For every Hilbert basis `b` and every nuclear operator `T`, the
diagonal sum `∑ i, ⟪b i, T (b i)⟫` converges unconditionally to `hilbertTrace T`
(`TauCeti.NuclearOperator.hasSum_trace_hilbertBasis`). -/
theorem hasSum_hilbertTrace {ι : Type*} (b : HilbertBasis ι 𝕜 E) {T : E →L[𝕜] E}
    (hT : T ∈ nuclearOperators 𝕜 E E) :
    HasSum (fun i ↦ ⟪b i, T (b i)⟫_𝕜) (hilbertTrace T) := by
  rw [hilbertTrace_of_mem hT]
  exact NuclearOperator.hasSum_trace_hilbertBasis _ b (NuclearOperator.mk' hT)

/-- `hilbertTrace T = ∑' i, ⟪b i, T (b i)⟫` for every Hilbert basis `b` and nuclear `T`. -/
theorem hilbertTrace_eq_tsum {ι : Type*} (b : HilbertBasis ι 𝕜 E) {T : E →L[𝕜] E}
    (hT : T ∈ nuclearOperators 𝕜 E E) :
    hilbertTrace T = ∑' i, ⟪b i, T (b i)⟫_𝕜 :=
  (hasSum_hilbertTrace b hT).tsum_eq.symm

/-- The trace of the rank-one operator `v ↦ f v • y` is `f y`. -/
@[simp]
theorem hilbertTrace_smulRight (f : StrongDual 𝕜 E) (y : E) :
    hilbertTrace (f.smulRight y) = f y := by
  rw [hilbertTrace_of_mem (smulRight_mem_nuclearOperators f y)]
  exact NuclearOperator.trace_smulRight _ f y

/-- The trace of the rank-one operator `v ↦ ⟪x, v⟫ • y` is `⟪x, y⟫`. -/
theorem hilbertTrace_innerSL_smulRight (x y : E) :
    hilbertTrace ((innerSL 𝕜 x).smulRight y) = ⟪x, y⟫_𝕜 := by
  simp

@[simp]
theorem hilbertTrace_zero : hilbertTrace (0 : E →L[𝕜] E) = 0 := by
  rw [hilbertTrace_of_mem (zero_mem _)]
  convert map_zero
    (NuclearOperator.trace (InnerProductSpace.ker_toContinuousLinearMap_le_ker_trace 𝕜 E))
  exact OperatorGauge.Carrier.ext (by simp)

theorem hilbertTrace_add {S T : E →L[𝕜] E} (hS : S ∈ nuclearOperators 𝕜 E E)
    (hT : T ∈ nuclearOperators 𝕜 E E) :
    hilbertTrace (S + T) = hilbertTrace S + hilbertTrace T := by
  rw [hilbertTrace_of_mem hS, hilbertTrace_of_mem hT, hilbertTrace_of_mem (add_mem hS hT),
    ← map_add]
  rfl

/-- The trace is homogeneous on all operators (both sides vanish off the nuclear operators). -/
@[simp]
theorem hilbertTrace_smul (c : 𝕜) (T : E →L[𝕜] E) :
    hilbertTrace (c • T) = c * hilbertTrace T := by
  by_cases hT : T ∈ nuclearOperators 𝕜 E E
  · rw [hilbertTrace_of_mem hT, hilbertTrace_of_mem (Submodule.smul_mem _ c hT), ← smul_eq_mul,
      ← map_smul]
    rfl
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [hilbertTrace_of_notMem hT, hilbertTrace_of_notMem fun h ↦ hT ?_, mul_zero]
      simpa [hc] using Submodule.smul_mem _ c⁻¹ h

@[simp]
theorem hilbertTrace_neg (T : E →L[𝕜] E) : hilbertTrace (-T) = -hilbertTrace T := by
  simpa using hilbertTrace_smul (-1 : 𝕜) T

theorem hilbertTrace_sub {S T : E →L[𝕜] E} (hS : S ∈ nuclearOperators 𝕜 E E)
    (hT : T ∈ nuclearOperators 𝕜 E E) :
    hilbertTrace (S - T) = hilbertTrace S - hilbertTrace T := by
  rw [sub_eq_add_neg, hilbertTrace_add hS (neg_mem hT), hilbertTrace_neg, ← sub_eq_add_neg]

/-- **Cyclicity.** For a bounded operator `A : E → D` and a nuclear operator `T : D → E` between
Hilbert spaces, `tr (A T) = tr (T A)`. -/
theorem hilbertTrace_comp_comm {D : Type*} [NormedAddCommGroup D] [InnerProductSpace 𝕜 D]
    [CompleteSpace D] (A : E →L[𝕜] D) {T : D →L[𝕜] E} (hT : T ∈ nuclearOperators 𝕜 D E) :
    hilbertTrace (A ∘L T) = hilbertTrace (T ∘L A) := by
  rw [hilbertTrace_of_mem (comp_left_mem_nuclearOperators A hT),
    hilbertTrace_of_mem (comp_right_mem_nuclearOperators hT A)]
  exact NuclearOperator.trace_mk'_comp_comm _ _ A hT

/-- **The trace is invariant under conjugation** by a continuous linear equivalence `U : E ≃ D` of
Hilbert spaces: `tr (U T U⁻¹) = tr T`, for every bounded `T` (both sides are `0` when `T` is not
nuclear). -/
theorem hilbertTrace_conj {D : Type*} [NormedAddCommGroup D] [InnerProductSpace 𝕜 D]
    [CompleteSpace D] (U : E ≃L[𝕜] D) (T : E →L[𝕜] E) :
    hilbertTrace ((U : E →L[𝕜] D) ∘L T ∘L (U.symm : D →L[𝕜] E)) = hilbertTrace T := by
  have h1 : (T ∘L (U.symm : D →L[𝕜] E)) ∘L (U : E →L[𝕜] D) = T := by ext v; simp
  by_cases hT : T ∈ nuclearOperators 𝕜 E E
  · rw [hilbertTrace_comp_comm _ (comp_right_mem_nuclearOperators hT _), h1]
  · rw [hilbertTrace_of_notMem hT, hilbertTrace_of_notMem fun h => hT ?_]
    have h2 := comp_right_mem_nuclearOperators
      (comp_left_mem_nuclearOperators (U.symm : D →L[𝕜] E) h) (U : E →L[𝕜] D)
    convert h2 using 1
    ext v
    simp

/-- **Cyclicity for an invertible operator** `U : E ≃ D` and every bounded `T : D → E`, nuclear or
not: `tr (T U) = tr (U T)`. -/
theorem hilbertTrace_comp_equiv {D : Type*} [NormedAddCommGroup D] [InnerProductSpace 𝕜 D]
    [CompleteSpace D] (T : D →L[𝕜] E) (U : E ≃L[𝕜] D) :
    hilbertTrace (T ∘L (U : E →L[𝕜] D)) = hilbertTrace ((U : E →L[𝕜] D) ∘L T) := by
  rw [← hilbertTrace_conj U]
  congr 1
  ext v
  simp

/-- `tr (T ρ(g)) = tr (ρ(g) T)` for a homomorphism `ρ` from a group to the bounded operators. -/
theorem hilbertTrace_comp_monoidHom {G : Type*} [Group G] (ρ : G →* (E →L[𝕜] E)) (T : E →L[𝕜] E)
    (g : G) : hilbertTrace (T ∘L ρ g) = hilbertTrace (ρ g ∘L T) := by
  have hinv (k : G) : ρ k⁻¹ ∘L ρ k = ContinuousLinearMap.id 𝕜 E := by
    change ρ k⁻¹ * ρ k = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  exact hilbertTrace_comp_equiv T (.ofContinuousLinearMap (ρ g) (ρ g⁻¹)
    (by simpa only [inv_inv] using hinv g⁻¹) (hinv g))

/-- The adjoint of a nuclear operator on a Hilbert space is nuclear. -/
theorem adjoint_mem_nuclearOperators {T : E →L[𝕜] E} (hT : T ∈ nuclearOperators 𝕜 E E) :
    ContinuousLinearMap.adjoint T ∈ nuclearOperators 𝕜 E E := by
  obtain ⟨f, y, hs, hsum, -⟩ :=
    exists_hasSum_smulRight_of_nuclearGauge_lt (nuclearGauge_lt_top_iff.2 hT)
  refine mem_nuclearOperators_of_hasSum (f := fun n ↦ innerSL 𝕜 (y n))
    (y := fun n ↦ (InnerProductSpace.toDual 𝕜 E).symm (f n)) ?_ fun v ↦ ?_
  · simpa [mul_comm] using hsum
  · have h := (hs.map (ContinuousLinearMap.adjoint (𝕜 := 𝕜) (E := E) (F := E))
      (ContinuousLinearMap.adjoint (𝕜 := 𝕜) (E := E) (F := E)).continuous).mapL
        (ContinuousLinearMap.apply 𝕜 E v)
    refine h.congr_fun fun n ↦ ext_inner_right 𝕜 fun w ↦ ?_
    simp [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, inner_smul_right, mul_comm]

/-- `tr T* = conj (tr T)` for every bounded `T` (both sides are `0` when `T` is not nuclear). -/
theorem hilbertTrace_adjoint (T : E →L[𝕜] E) :
    hilbertTrace (ContinuousLinearMap.adjoint T) = starRingEnd 𝕜 (hilbertTrace T) := by
  by_cases hT : T ∈ nuclearOperators 𝕜 E E
  · obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
    rw [hilbertTrace_eq_tsum b (adjoint_mem_nuclearOperators hT), hilbertTrace_eq_tsum b hT,
      RCLike.conj_tsum]
    simp only [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  · rw [hilbertTrace_of_notMem hT, map_zero, hilbertTrace_of_notMem fun h ↦ hT ?_]
    simpa only [ContinuousLinearMap.adjoint_adjoint] using adjoint_mem_nuclearOperators h

/-- The identity of an infinite-dimensional Hilbert space is not trace class; its trace is the
junk value `0`. -/
theorem hilbertTrace_id_of_not_finiteDimensional (hE : ¬ FiniteDimensional 𝕜 E) :
    hilbertTrace (ContinuousLinearMap.id 𝕜 E) = 0 :=
  hilbertTrace_eq_zero_of_nuclearENorm_eq_top (ContinuousLinearMap.nuclearENorm_id_eq_top hE)

/-- Finite additivity of `hilbertTrace` on nuclear operators. -/
theorem hilbertTrace_sum {ι : Type*} (s : Finset ι) {f : ι → E →L[𝕜] E}
    (hf : ∀ i ∈ s, f i ∈ nuclearOperators 𝕜 E E) :
    hilbertTrace (∑ i ∈ s, f i) = ∑ i ∈ s, hilbertTrace (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hilbertTrace_add (hf a (Finset.mem_insert_self a s))
        (Submodule.sum_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Orthogonal splitting of the nuclear trace**: for any closed subspace `W` of a Hilbert space
and any nuclear operator `A`, `tr A = tr (p_W A|_W) + tr (p_{Wᗮ} A|_{Wᗮ})`. -/
theorem hilbertTrace_eq_add_orthogonal (W : Submodule 𝕜 E) [CompleteSpace W]
    {A : E →L[𝕜] E} (hA : A ∈ nuclearOperators 𝕜 E E) :
    hilbertTrace A =
      hilbertTrace (W.orthogonalProjectionOnto ∘L A ∘L W.subtypeL) +
      hilbertTrace (Wᗮ.orthogonalProjectionOnto ∘L A ∘L Wᗮ.subtypeL) := by
  have h1 : W.starProjection ∘L A = W.subtypeL ∘L (W.orthogonalProjectionOnto ∘L A) := by
    ext v; rfl
  have h2 : Wᗮ.starProjection ∘L A = Wᗮ.subtypeL ∘L (Wᗮ.orthogonalProjectionOnto ∘L A) := by
    ext v; rfl
  have hsplit : A = W.starProjection ∘L A + Wᗮ.starProjection ∘L A := by
    ext v; exact (W.starProjection_add_starProjection_orthogonal (A v)).symm
  conv_lhs => rw [hsplit]
  rw [hilbertTrace_add (comp_left_mem_nuclearOperators _ hA)
        (comp_left_mem_nuclearOperators _ hA),
    h1, h2,
    hilbertTrace_comp_comm _ (comp_left_mem_nuclearOperators _ hA),
    hilbertTrace_comp_comm _ (comp_left_mem_nuclearOperators _ hA),
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]

omit [CompleteSpace E] in
/-- Rank-one expansion of an operator vanishing on the orthogonal complement of a
finite-dimensional subspace `V`, in any orthonormal basis of `V`. -/
theorem hasSum_innerSL_smul_of_orthogonal {V : Submodule 𝕜 E} [FiniteDimensional 𝕜 V]
    {S : E →L[𝕜] E} (hS : ∀ v ∈ Vᗮ, S v = 0) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 V)
    (v : E) : HasSum (fun i => innerSL 𝕜 (b i : E) v • S (b i)) (S v) := by
  have h1 : S v = S (V.starProjection v) := by
    rw [← sub_eq_zero, ← map_sub]
    exact hS _ (V.sub_starProjection_mem_orthogonal v)
  have h2 : V.starProjection v = ∑ i, ⟪(b i : E), v⟫_𝕜 • (b i : E) := by
    rw [b.starProjection_eq_sum_rankOne, sum_apply]
    rfl
  rw [h1, h2, map_sum]
  simp only [map_smul]
  exact hasSum_fintype _

/-- An operator vanishing on the orthogonal complement of a finite-dimensional subspace is
nuclear. -/
theorem mem_nuclearOperators_of_orthogonal {V : Submodule 𝕜 E} [FiniteDimensional 𝕜 V]
    {S : E →L[𝕜] E} (hS : ∀ v ∈ Vᗮ, S v = 0) :
    S ∈ nuclearOperators 𝕜 E E :=
  mem_nuclearOperators_of_hasSum (.of_finite)
    (hasSum_innerSL_smul_of_orthogonal hS (stdOrthonormalBasis 𝕜 V))

/-- The trace of an operator that vanishes on the orthogonal complement of a finite-dimensional
subspace equals its sum of diagonal matrix entries in any orthonormal basis of that subspace. -/
theorem hilbertTrace_eq_sum_of_orthogonal {V : Submodule 𝕜 E} [FiniteDimensional 𝕜 V]
    {S : E →L[𝕜] E} (hS : ∀ v ∈ Vᗮ, S v = 0) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 V) :
    hilbertTrace S = ∑ i, ⟪(b i : E), S (b i)⟫_𝕜 :=
  (hasSum_hilbertTrace_of_hasSum (.of_finite)
    (hasSum_innerSL_smul_of_orthogonal hS b)).unique (hasSum_fintype _)

section FiniteDimensional

variable [FiniteDimensional 𝕜 E]

/-- In finite dimension, `hilbertTrace` is the trace of linear maps. -/
theorem hilbertTrace_eq_trace (T : E →L[𝕜] E) :
    hilbertTrace T = LinearMap.trace 𝕜 E (T : E →ₗ[𝕜] E) := by
  let b := stdOrthonormalBasis 𝕜 E
  have h := hasSum_hilbertTrace b.toHilbertBasis (mem_nuclearOperators_of_finiteDimensional T)
  rw [h.unique (hasSum_fintype _), LinearMap.trace_eq_sum_inner _ b]
  simp

end FiniteDimensional

end Trace

end GSpinGGP
