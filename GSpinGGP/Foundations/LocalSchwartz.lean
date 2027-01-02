/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalAnalysis
import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Lie.TestFunction.Topology

/-!
# Schwartz and weak Schwartz functions on `G(F)`, by case on the field

Let `F` be a local field, `G` a subgroup of `Aˣ` for a finite-dimensional `F`-algebra `A`, and
`Ξ, σ : G → ℝ` two weights (in the applications Harish-Chandra's function `Ξ^G` and the log-norm).
This file defines the conditions of Beuzart-Plessis, Astérisque 418, §1.5, pp. 25–27, on a function
`f : G → ℂ`, with `p_n(f) = sup_g |f(g)| Ξ(g)⁻¹ σ(g)ⁿ`:

* `LocalIsSchwartz F Ξ σ f` (the space `𝒞(G(F))`, pp. 25–26). For `F` non-archimedean: `f` is
  bi-invariant under a compact open subgroup and `p_n(f) < ∞` for all `n`. For `F` archimedean: `f`
  is smooth and `p_n(R(u) L(v) f) < ∞` for all `u, v ∈ U(𝔤)` and all `n`.
* `LocalIsWeakSchwartz F Ξ σ f` (the space `𝒞^w(G(F))`, pp. 26–27). For `F` non-archimedean: `f` is
  bi-invariant under a compact open subgroup and `p_{-n}(f) < ∞` for some `n`. For `F`
  archimedean: `f` is smooth and there is one `n` with `p_{-n}(R(u) L(v) f) < ∞` for all
  `u, v ∈ U(𝔤)`.
* `LocalIsWeakContinuous F Ξ σ W ℓ`: the linear form `ℓ` on a space `W` of weak Schwartz functions
  is continuous for the LF topology of `𝒞^w(G(F))` (p. 27), written with the seminorms on each step.

The source takes real exponents `d > 0`; for `σ ≥ 1` natural exponents give the same conditions.
It takes `F` to be `p`-adic or `ℝ`; for `F = ℂ` the archimedean definition is used with `G`
regarded as a real Lie group and `𝔤` its real Lie algebra, as in
`GSpinGGP/Foundations/LocalAnalysis.lean`.

## The derivatives `R(u) L(v) f`

`U(𝔤)` is spanned by the products `X₁ ⋯ X_k` of elements of `𝔤`, so a bound for all `u, v ∈ U(𝔤)`
is the same as a bound for all pairs of finite words in `𝔤`. `LieRep.rightDerivWord L [X₁, …, X_k]`
is `R(X₁ ⋯ X_k)`: `(R(X) f)(g) = d/dt|₀ f(g exp(tX))` is the derivative along the left-invariant
field of `X`. `LieRep.leftDerivWord L [Y₁, …, Y_k]` is `(-1)^k L(Y₁ ⋯ Y_k)`: the source's
`(L(Y) f)(g) = d/dt|₀ f(exp(-tY) g)` is minus the derivative along the right-invariant field of `Y`.
The sign does not affect any of the bounds.

In the archimedean case the Lie structure is the one `archLieStructure?` fixes; that the three
conditions do not depend on the choices inside it is not yet proved.  The cited source takes `F` to
be `p`-adic or `ℝ`; for `F = ℂ` the group is regarded as a real Lie group.

## Main results

* `localIsSchwartz_iff`, `localIsWeakSchwartz_iff`, `localIsWeakContinuous_iff`: the conditions for
  `F` non-archimedean; `…_iff_of_not_isUltrametricDist`: for `F` archimedean and `G` closed.
* `LocalIsSchwartz.zero`, `.add`, `.smul`: Schwartz functions form a vector space.
* `LocalIsWeakSchwartz.zero`, `.add`, `.smul`: weak Schwartz functions form a vector space.
* `LocalIsSchwartz.localIsWeakSchwartz`: `𝒞 ⊆ 𝒞^w`.
* `LocalIsSchwartz.of_le_weight`, `LocalIsWeakSchwartz.of_le_weight`,
  `LocalIsWeakContinuous.of_le_weight`: monotonicity in the weight `Ξ`, hence invariance under
  equivalent weights.
* `LieRep.IsSchwartz.of_mem_testFunctions`: `C_c^∞(G) ⊆ 𝒞(G)` for a real Lie group. -/

open Manifold
open scoped ContDiff Manifold

namespace GSpinGGP

universe u

/-! ### Growth conditions for a pair of weights -/

section Weights

variable {G : Type*}

/-- The seminorm `p_n(f) = sup_g |f(g)| Ξ(g)⁻¹ σ(g)ⁿ` (Beuzart-Plessis, Astérisque 418, §1.5,
p. 25). It is meaningful for `f` with `HasDecay Ξ σ n f`. -/
noncomputable def decaySeminorm (Ξ σ : G → ℝ) (n : ℕ) (f : G → ℂ) : ℝ :=
  ⨆ g, ‖f g‖ * (Ξ g)⁻¹ * σ g ^ n

/-- `p_n(f) < ∞`, i.e. `|f| ≤ C Ξ σ⁻ⁿ` for some `C`. -/
def HasDecay (Ξ σ : G → ℝ) (n : ℕ) (f : G → ℂ) : Prop :=
  BddAbove (Set.range fun g => ‖f g‖ * (Ξ g)⁻¹ * σ g ^ n)

/-- The seminorm `p_{-n}(f) = sup_g |f(g)| Ξ(g)⁻¹ σ(g)⁻ⁿ` (Beuzart-Plessis, Astérisque 418, §1.5,
pp. 25, 27). It is meaningful for `f` with `HasGrowth Ξ σ n f`. -/
noncomputable def growthSeminorm (Ξ σ : G → ℝ) (n : ℕ) (f : G → ℂ) : ℝ :=
  ⨆ g, ‖f g‖ * (Ξ g)⁻¹ * (σ g ^ n)⁻¹

/-- `p_{-n}(f) < ∞`, i.e. `|f| ≤ C Ξ σⁿ` for some `C`. -/
def HasGrowth (Ξ σ : G → ℝ) (n : ℕ) (f : G → ℂ) : Prop :=
  BddAbove (Set.range fun g => ‖f g‖ * (Ξ g)⁻¹ * (σ g ^ n)⁻¹)

variable {Ξ σ : G → ℝ} {n m : ℕ} {f f' : G → ℂ}

/-- Decay of order `0` is growth of order `0`. -/
theorem HasDecay.hasGrowth_zero (hf : HasDecay Ξ σ 0 f) : HasGrowth Ξ σ 0 f := by
  simpa only [HasGrowth, HasDecay, pow_zero, inv_one] using hf

/-- The pointwise form of `p_n(f) < ∞`: `|f| ≤ C Ξ σ⁻ⁿ` for some `C ≥ 0`. -/
theorem HasDecay.exists_norm_le (hΞ : ∀ g, 0 < Ξ g) (hσ : ∀ g, 0 < σ g) (hf : HasDecay Ξ σ n f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖f g‖ ≤ C * (Ξ g * (σ g ^ n)⁻¹) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨max C 0, le_max_right _ _, fun g => ?_⟩
  have h : ‖f g‖ * (Ξ g)⁻¹ * σ g ^ n ≤ max C 0 := (hC ⟨g, rfl⟩).trans (le_max_left _ _)
  rwa [← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ (pow_pos (hσ g) n), ← div_le_iff₀ (hΞ g),
    mul_div_right_comm, div_eq_mul_inv]

theorem HasGrowth.zero (Ξ σ : G → ℝ) (n : ℕ) : HasGrowth Ξ σ n (0 : G → ℂ) :=
  ⟨0, by rintro _ ⟨g, rfl⟩; simp⟩

theorem HasGrowth.add (hΞ : ∀ g, 0 ≤ Ξ g) (hσ : ∀ g, 0 ≤ σ g) (hf : HasGrowth Ξ σ n f)
    (hf' : HasGrowth Ξ σ n f') : HasGrowth Ξ σ n (f + f') := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hf'
  refine ⟨C + C', ?_⟩
  rintro _ ⟨g, rfl⟩
  refine le_trans ?_ (add_le_add (hC ⟨g, rfl⟩) (hC' ⟨g, rfl⟩))
  have h1 := inv_nonneg.2 (hΞ g)
  have h2 := inv_nonneg.2 (pow_nonneg (hσ g) n)
  simp only [← add_mul]
  gcongr
  exact norm_add_le _ _

theorem HasGrowth.smul (a : ℂ) (hf : HasGrowth Ξ σ n f) : HasGrowth Ξ σ n (a • f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨‖a‖ * C, ?_⟩
  rintro _ ⟨g, rfl⟩
  simp only [Pi.smul_apply, norm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
  rw [← mul_assoc]
  exact hC ⟨g, rfl⟩

theorem HasDecay.zero (Ξ σ : G → ℝ) (n : ℕ) : HasDecay Ξ σ n (0 : G → ℂ) :=
  ⟨0, by rintro _ ⟨g, rfl⟩; simp⟩

theorem HasDecay.add (hf : HasDecay Ξ σ n f) (hf' : HasDecay Ξ σ n f') :
    HasDecay Ξ σ n (f + f') := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hf'
  refine ⟨max C 0 + max C' 0, Set.forall_mem_range.2 fun g => ?_⟩
  have h1 := (hC ⟨g, rfl⟩).trans (le_max_left C 0)
  have h2 := (hC' ⟨g, rfl⟩).trans (le_max_left C' 0)
  simp only [mul_assoc] at h1 h2 ⊢
  rcases le_or_gt 0 ((Ξ g)⁻¹ * σ g ^ n) with h | h
  · refine le_trans ?_ (add_le_add h1 h2)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) h
  · exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h.le).trans
      (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem HasDecay.smul (a : ℂ) (hf : HasDecay Ξ σ n f) : HasDecay Ξ σ n (a • f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨‖a‖ * C, ?_⟩
  rintro _ ⟨g, rfl⟩
  simp only [Pi.smul_apply, norm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
  rw [← mul_assoc]
  exact hC ⟨g, rfl⟩

/-- The growth condition weakens as `n` grows, for `σ ≥ 1`. -/
theorem HasGrowth.mono (hΞ : ∀ g, 0 ≤ Ξ g) (hσ : ∀ g, 1 ≤ σ g) (hnm : n ≤ m)
    (hf : HasGrowth Ξ σ n f) : HasGrowth Ξ σ m f := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, ?_⟩
  rintro _ ⟨g, rfl⟩
  refine le_trans ?_ (hC ⟨g, rfl⟩)
  have h0 := zero_lt_one.trans_le (hσ g)
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h0 n) (pow_le_pow_right₀ (hσ g) hnm))
    (mul_nonneg (norm_nonneg _) (inv_nonneg.2 (hΞ g)))

/-- The seminorm `p_{-n}(f)` is nonnegative for nonnegative weights. -/
theorem growthSeminorm_nonneg (hΞ : ∀ g, 0 ≤ Ξ g) (hσ : ∀ g, 0 ≤ σ g) (n : ℕ) (f : G → ℂ) :
    0 ≤ growthSeminorm Ξ σ n f :=
  Real.iSup_nonneg fun g =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.2 (hΞ g)))
      (inv_nonneg.2 (pow_nonneg (hσ g) n))

private theorem mul_inv_mul_le_of_le {a s c x x' : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hc : 0 < c)
    (hx' : 0 < x') (hle : c * x' ≤ x) : a * x⁻¹ * s ≤ c⁻¹ * (a * x'⁻¹ * s) := by
  have h : x⁻¹ ≤ c⁻¹ * x'⁻¹ := mul_inv c x' ▸ inv_anti₀ (mul_pos hc hx') hle
  calc a * x⁻¹ * s ≤ a * (c⁻¹ * x'⁻¹) * s := by gcongr
    _ = _ := by ring

/-- Decay passes to a larger weight `Ξ ≥ c Ξ'`. -/
theorem HasDecay.of_le_weight {Ξ' : G → ℝ} (hΞ' : ∀ g, 0 < Ξ' g) (hσ : ∀ g, 0 ≤ σ g) {c : ℝ}
    (hc : 0 < c) (hle : ∀ g, c * Ξ' g ≤ Ξ g) (hf : HasDecay Ξ' σ n f) : HasDecay Ξ σ n f := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨c⁻¹ * M, Set.forall_mem_range.2 fun g => (mul_inv_mul_le_of_le (norm_nonneg _)
    (pow_nonneg (hσ g) n) hc (hΞ' g) (hle g)).trans
      (mul_le_mul_of_nonneg_left (hM ⟨g, rfl⟩) (inv_nonneg.2 hc.le))⟩

/-- Growth passes to a larger weight `Ξ ≥ c Ξ'`. -/
theorem HasGrowth.of_le_weight {Ξ' : G → ℝ} (hΞ' : ∀ g, 0 < Ξ' g) (hσ : ∀ g, 0 ≤ σ g) {c : ℝ}
    (hc : 0 < c) (hle : ∀ g, c * Ξ' g ≤ Ξ g) (hf : HasGrowth Ξ' σ n f) : HasGrowth Ξ σ n f := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨c⁻¹ * M, Set.forall_mem_range.2 fun g => (mul_inv_mul_le_of_le (norm_nonneg _)
    (inv_nonneg.2 (pow_nonneg (hσ g) n)) hc (hΞ' g) (hle g)).trans
      (mul_le_mul_of_nonneg_left (hM ⟨g, rfl⟩) (inv_nonneg.2 hc.le))⟩

/-- Comparison of growth seminorms for `Ξ ≥ c Ξ'`. -/
theorem growthSeminorm_le_of_le_weight {Ξ' : G → ℝ} (hΞ' : ∀ g, 0 < Ξ' g) (hσ : ∀ g, 0 ≤ σ g)
    {c : ℝ} (hc : 0 < c) (hle : ∀ g, c * Ξ' g ≤ Ξ g) (hf : HasGrowth Ξ' σ n f) :
    growthSeminorm Ξ σ n f ≤ c⁻¹ * growthSeminorm Ξ' σ n f :=
  Real.iSup_le (fun g => (mul_inv_mul_le_of_le (norm_nonneg _)
      (inv_nonneg.2 (pow_nonneg (hσ g) n)) hc (hΞ' g) (hle g)).trans
      (mul_le_mul_of_nonneg_left (le_ciSup hf g) (inv_nonneg.2 hc.le)))
    (mul_nonneg (inv_nonneg.2 hc.le) (growthSeminorm_nonneg (fun g => (hΞ' g).le) hσ n f))

/-- Decay is preserved by `f ↦ (g ↦ conj f(g⁻¹))` for inversion-invariant weights. -/
theorem HasDecay.conj_inv [Group G] (hΞ : ∀ g, Ξ g⁻¹ = Ξ g) (hσ : ∀ g, σ g⁻¹ = σ g)
    (hf : HasDecay Ξ σ n f) : HasDecay Ξ σ n fun g => star (f g⁻¹) := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨M, Set.forall_mem_range.2 fun g => ?_⟩
  simpa only [norm_star, ← hΞ g, ← hσ g] using hM ⟨g⁻¹, rfl⟩

/-- Growth is preserved by `f ↦ (g ↦ conj f(g⁻¹))` for inversion-invariant weights. -/
theorem HasGrowth.conj_inv [Group G] (hΞ : ∀ g, Ξ g⁻¹ = Ξ g) (hσ : ∀ g, σ g⁻¹ = σ g)
    (hf : HasGrowth Ξ σ n f) : HasGrowth Ξ σ n fun g => star (f g⁻¹) := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨M, Set.forall_mem_range.2 fun g => ?_⟩
  simpa only [norm_star, ← hΞ g, ← hσ g] using hM ⟨g⁻¹, rfl⟩

/-- The growth seminorm is preserved by `f ↦ (g ↦ conj f(g⁻¹))` for inversion-invariant weights. -/
theorem growthSeminorm_conj_inv [Group G] (hΞ : ∀ g, Ξ g⁻¹ = Ξ g) (hσ : ∀ g, σ g⁻¹ = σ g)
    (n : ℕ) (f : G → ℂ) :
    growthSeminorm Ξ σ n (fun g => star (f g⁻¹)) = growthSeminorm Ξ σ n f := by
  have heq : (fun g => ‖star (f g⁻¹)‖ * (Ξ g)⁻¹ * (σ g ^ n)⁻¹) =
      fun g => ‖f g⁻¹‖ * (Ξ g⁻¹)⁻¹ * (σ g⁻¹ ^ n)⁻¹ := by
    funext g; simp only [norm_star, hΞ g, hσ g]
  unfold growthSeminorm
  rw [heq]
  exact (Equiv.inv G).iSup_comp (g := fun g => ‖f g‖ * (Ξ g)⁻¹ * (σ g ^ n)⁻¹)

end Weights

/-! ### Real Lie groups -/

namespace LieRep

attribute [local instance] RealLieStructure.normedAddCommGroup RealLieStructure.normedSpace
  RealLieStructure.finiteDimensional RealLieStructure.chartedSpace RealLieStructure.lieGroup

variable {G : Type u} [Group G] [TopologicalSpace G] (L : RealLieStructure G)

/-! #### Iterated derivatives along vector fields -/

/-- The iterated derivative `V_{X₁} (⋯ (V_{X_k} f))` of `f : G → ℂ` along a word `[X₁, …, X_k]` in
the index set of a family `V` of vector fields on `G`. It is used for the two families of invariant
fields (`rightDerivWord`, `leftDerivWord`). -/
noncomputable def derivWord {ι : Type*} (V : ι → ∀ g : G, TangentSpace 𝓘(ℝ, L.E) g) :
    List ι → (G → ℂ) → G → ℂ
  | [], f => f
  | X :: Xs, f => fun g => mvfderiv 𝓘(ℝ, L.E) (derivWord V Xs f) g (V X g)

/-- `R(X₁ ⋯ X_k) f` for `X_i ∈ 𝔤`: the iterated derivative of `f` along the left-invariant fields,
`(R(X) f)(g) = d/dt|₀ f(g exp(tX))` (Beuzart-Plessis, Astérisque 418, §1.1, p. 13; §1.5, p. 26). -/
noncomputable def rightDerivWord :
    List (GroupLieAlgebra 𝓘(ℝ, L.E) G) → (G → ℂ) → G → ℂ :=
  derivWord L mulInvariantVectorField

/-- `(-1)^k L(Y₁ ⋯ Y_k) f` for `Y_i ∈ 𝔤`: the iterated derivative of `f` along the right-invariant
fields. The source's `(L(Y) f)(g) = d/dt|₀ f(exp(-tY) g)` (Beuzart-Plessis, Astérisque 418, §1.5,
p. 26) is minus the derivative along the right-invariant field of `Y`; the sign does not affect
bounds. -/
noncomputable def leftDerivWord :
    List (GroupLieAlgebra 𝓘(ℝ, L.E) G) → (G → ℂ) → G → ℂ :=
  derivWord L mulRightInvariantVectorField

@[simp]
theorem rightDerivWord_nil (f : G → ℂ) : rightDerivWord L [] f = f := rfl

@[simp]
theorem leftDerivWord_nil (f : G → ℂ) : leftDerivWord L [] f = f := rfl

theorem rightDerivWord_cons (X : GroupLieAlgebra 𝓘(ℝ, L.E) G)
    (Xs : List (GroupLieAlgebra 𝓘(ℝ, L.E) G)) (f : G → ℂ) (g : G) :
    rightDerivWord L (X :: Xs) f g =
      mvfderiv 𝓘(ℝ, L.E) (rightDerivWord L Xs f) g (mulInvariantVectorField X g) := rfl

theorem leftDerivWord_cons (Y : GroupLieAlgebra 𝓘(ℝ, L.E) G)
    (Ys : List (GroupLieAlgebra 𝓘(ℝ, L.E) G)) (f : G → ℂ) (g : G) :
    leftDerivWord L (Y :: Ys) f g =
      mvfderiv 𝓘(ℝ, L.E) (leftDerivWord L Ys f) g (mulRightInvariantVectorField Y g) := rfl

section DerivWord

variable {ι : Type*} {V : ι → ∀ g : G, TangentSpace 𝓘(ℝ, L.E) g} {f f' : G → ℂ}

theorem derivWord_smul (a : ℂ) (f : G → ℂ) (Xs : List ι) :
    derivWord L V Xs (a • f) = a • derivWord L V Xs f := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    funext g
    simp only [derivWord, ih, Pi.smul_apply]
    rw [TauCeti.mvfderiv_const_smul_field, smul_apply]

variable (hV : ∀ X, ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, L.E).tangent ∞
  (fun g => (V X g : TangentBundle 𝓘(ℝ, L.E) G)))
include hV

theorem contMDiff_derivWord (hf : ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, ℂ) ∞ f) (Xs : List ι) :
    ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, ℂ) ∞ (derivWord L V Xs f) := by
  induction Xs with
  | nil => exact hf
  | cons X Xs ih => exact (ih.contMDiff_mvfderiv_apply (by simp)).comp (hV X)

theorem derivWord_add (hf : ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, ℂ) ∞ f)
    (hf' : ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, ℂ) ∞ f') (Xs : List ι) :
    derivWord L V Xs (f + f') = derivWord L V Xs f + derivWord L V Xs f' := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    funext g
    simp only [derivWord, ih, Pi.add_apply]
    rw [mvfderiv_add ((contMDiff_derivWord L hV hf Xs).mdifferentiable (by simp) g)
      ((contMDiff_derivWord L hV hf' Xs).mdifferentiable (by simp) g)]
    rfl

/-- Derivatives along smooth fields preserve `C_c^∞(G)`. -/
theorem derivWord_mem_testFunctions (hf : f ∈ testFunctions L) (Xs : List ι) :
    derivWord L V Xs f ∈ testFunctions L := by
  induction Xs with
  | nil => exact hf
  | cons X Xs ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨TauCeti.LieTestFunction.vectorFieldDeriv (V X) (hV X) a, ?_⟩
    simp only [derivWord, ← ha]
    rfl

end DerivWord

/-! #### Schwartz and weak Schwartz functions -/

/-- **`𝒞(G)` for a real Lie group `G`** (Beuzart-Plessis, Astérisque 418, §1.5, p. 26, `F = ℝ`): `f`
is smooth and `p_n(R(u) L(v) f) < ∞` for all `u, v ∈ U(𝔤)` and all `n`. The derivatives are taken
along words in `𝔤`, which span `U(𝔤)`; `leftDerivWord` is `L(v)` up to sign. -/
def IsSchwartz (Ξ σ : G → ℝ) (f : G → ℂ) : Prop :=
  ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, ℂ) ∞ f ∧
    ∀ Xs Ys n, HasDecay Ξ σ n (rightDerivWord L Xs (leftDerivWord L Ys f))

/-- **`𝒞^w_n(G)` for a real Lie group `G`** (Beuzart-Plessis, Astérisque 418, §1.5, p. 27, `F = ℝ`):
`f` is smooth and `p_{-n}(R(u) L(v) f) < ∞` for all `u, v ∈ U(𝔤)`, with the same `n` for all
derivatives. The space `𝒞^w(G)` is the union over `n`. -/
def IsWeakSchwartzOfDegree (Ξ σ : G → ℝ) (n : ℕ) (f : G → ℂ) : Prop :=
  ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, ℂ) ∞ f ∧
    ∀ Xs Ys, HasGrowth Ξ σ n (rightDerivWord L Xs (leftDerivWord L Ys f))

/-- The linear form `ℓ` on a space `W` of weak Schwartz functions is continuous for the LF topology
of `𝒞^w(G) = ⋃_n 𝒞^w_n(G)` (Beuzart-Plessis, Astérisque 418, §1.5, p. 27, `F = ℝ`): on each step
`𝒞^w_n(G)` it is bounded by finitely many of the seminorms `p_{-n}(R(u) L(v) f)`. -/
def IsWeakContinuous (Ξ σ : G → ℝ) (W : Submodule ℂ (G → ℂ)) (ℓ : ↥W →ₗ[ℂ] ℂ) : Prop :=
  ∀ n, ∃ (s : Finset (List (GroupLieAlgebra 𝓘(ℝ, L.E) G) × List (GroupLieAlgebra 𝓘(ℝ, L.E) G)))
    (C : ℝ), ∀ f : ↥W, IsWeakSchwartzOfDegree L Ξ σ n f →
      ‖ℓ f‖ ≤ C * ∑ w ∈ s, growthSeminorm Ξ σ n (rightDerivWord L w.1 (leftDerivWord L w.2 f))

variable {L} {Ξ σ : G → ℝ} {n m : ℕ} {f f' : G → ℂ}

/-- `𝒞(G) ⊆ 𝒞^w_0(G)`. -/
theorem IsSchwartz.isWeakSchwartzOfDegree_zero (hf : IsSchwartz L Ξ σ f) :
    IsWeakSchwartzOfDegree L Ξ σ 0 f :=
  ⟨hf.1, fun Xs Ys => (hf.2 Xs Ys 0).hasGrowth_zero⟩

theorem IsSchwartz.smul (a : ℂ) (hf : IsSchwartz L Ξ σ f) : IsSchwartz L Ξ σ (a • f) := by
  refine ⟨(a • ContinuousLinearMap.id ℝ ℂ).contDiff.contMDiff.comp hf.1, fun Xs Ys n => ?_⟩
  rw [leftDerivWord, derivWord_smul, rightDerivWord, derivWord_smul]
  exact (hf.2 Xs Ys n).smul a

theorem IsSchwartz.add (hf : IsSchwartz L Ξ σ f) (hf' : IsSchwartz L Ξ σ f') :
    IsSchwartz L Ξ σ (f + f') := by
  refine ⟨hf.1.add hf'.1, fun Xs Ys n => ?_⟩
  have h := fun {f₀ : G → ℂ} (h₀ : ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, ℂ) ∞ f₀) =>
    contMDiff_derivWord L contMDiff_mulRightInvariantVectorField_infty h₀ Ys
  rw [leftDerivWord, derivWord_add L contMDiff_mulRightInvariantVectorField_infty hf.1 hf'.1,
    rightDerivWord, derivWord_add L contMDiff_mulInvariantVectorField_infty (h hf.1) (h hf'.1)]
  exact (hf.2 Xs Ys n).add (hf'.2 Xs Ys n)

private theorem derivWord_zero (L : RealLieStructure G)
    (V : GroupLieAlgebra 𝓘(ℝ, L.E) G → ∀ g : G, TangentSpace 𝓘(ℝ, L.E) g) (Xs) :
    derivWord L V Xs 0 = 0 := by
  simpa only [zero_smul] using derivWord_smul L (V := V) 0 0 Xs

/-- The zero function is a Schwartz function. -/
theorem IsSchwartz.zero (L : RealLieStructure G) (Ξ σ : G → ℝ) : IsSchwartz L Ξ σ 0 := by
  refine ⟨contMDiff_const, fun Xs Ys n => ?_⟩
  rw [leftDerivWord, derivWord_zero, rightDerivWord, derivWord_zero]
  exact .zero Ξ σ n

/-- The zero function is a weak Schwartz function. -/
theorem IsWeakSchwartzOfDegree.zero (L : RealLieStructure G) (Ξ σ : G → ℝ) (n : ℕ) :
    IsWeakSchwartzOfDegree L Ξ σ n 0 := by
  refine ⟨contMDiff_const, fun Xs Ys => ?_⟩
  rw [leftDerivWord, derivWord_zero, rightDerivWord, derivWord_zero]
  exact .zero Ξ σ n

theorem IsWeakSchwartzOfDegree.add (hΞ : ∀ g, 0 ≤ Ξ g) (hσ : ∀ g, 0 ≤ σ g)
    (hf : IsWeakSchwartzOfDegree L Ξ σ n f) (hf' : IsWeakSchwartzOfDegree L Ξ σ n f') :
    IsWeakSchwartzOfDegree L Ξ σ n (f + f') := by
  refine ⟨hf.1.add hf'.1, fun Xs Ys => ?_⟩
  have h := fun {f₀ : G → ℂ} (h₀ : ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, ℂ) ∞ f₀) =>
    contMDiff_derivWord L contMDiff_mulRightInvariantVectorField_infty h₀ Ys
  rw [leftDerivWord, derivWord_add L contMDiff_mulRightInvariantVectorField_infty hf.1 hf'.1,
    rightDerivWord, derivWord_add L contMDiff_mulInvariantVectorField_infty (h hf.1) (h hf'.1)]
  exact (hf.2 Xs Ys).add hΞ hσ (hf'.2 Xs Ys)

theorem IsWeakSchwartzOfDegree.smul (a : ℂ) (hf : IsWeakSchwartzOfDegree L Ξ σ n f) :
    IsWeakSchwartzOfDegree L Ξ σ n (a • f) := by
  refine ⟨(a • ContinuousLinearMap.id ℝ ℂ).contDiff.contMDiff.comp hf.1, fun Xs Ys => ?_⟩
  rw [leftDerivWord, derivWord_smul, rightDerivWord, derivWord_smul]
  exact (hf.2 Xs Ys).smul a

theorem IsWeakSchwartzOfDegree.mono (hΞ : ∀ g, 0 ≤ Ξ g) (hσ : ∀ g, 1 ≤ σ g) (hnm : n ≤ m)
    (hf : IsWeakSchwartzOfDegree L Ξ σ n f) : IsWeakSchwartzOfDegree L Ξ σ m f :=
  ⟨hf.1, fun Xs Ys => (hf.2 Xs Ys).mono hΞ hσ hnm⟩

/-- `C_c^∞(G) ⊆ 𝒞(G)`, for continuous weights with `Ξ` nowhere zero. -/
theorem IsSchwartz.of_mem_testFunctions (hΞ : Continuous Ξ) (hΞ0 : ∀ g, Ξ g ≠ 0)
    (hσ : Continuous σ) (hf : f ∈ testFunctions L) : IsSchwartz L Ξ σ f := by
  refine ⟨((mem_testFunctions L).1 hf).1, fun Xs Ys n => ?_⟩
  have h := (mem_testFunctions L).1 (derivWord_mem_testFunctions L
    contMDiff_mulInvariantVectorField_infty (derivWord_mem_testFunctions L
      contMDiff_mulRightInvariantVectorField_infty hf Ys) Xs)
  exact ((h.1.continuous.norm.mul (hΞ.inv₀ hΞ0)).mul
    (hσ.pow n)).bddAbove_range_of_hasCompactSupport
    ((h.2.norm.mul_right (f' := fun g => (Ξ g)⁻¹)).mul_right (f' := fun g => σ g ^ n))

/-- The Schwartz condition passes to a larger weight `Ξ ≥ c Ξ'`. -/
theorem IsSchwartz.of_le_weight {Ξ' : G → ℝ} (hΞ' : ∀ g, 0 < Ξ' g) (hσ : ∀ g, 0 ≤ σ g) {c : ℝ}
    (hc : 0 < c) (hle : ∀ g, c * Ξ' g ≤ Ξ g) (hf : IsSchwartz L Ξ' σ f) : IsSchwartz L Ξ σ f :=
  ⟨hf.1, fun Xs Ys n => (hf.2 Xs Ys n).of_le_weight hΞ' hσ hc hle⟩

/-- The weak Schwartz condition of degree `n` passes to a larger weight `Ξ ≥ c Ξ'`. -/
theorem IsWeakSchwartzOfDegree.of_le_weight {Ξ' : G → ℝ} (hΞ' : ∀ g, 0 < Ξ' g) (hσ : ∀ g, 0 ≤ σ g)
    {c : ℝ} (hc : 0 < c) (hle : ∀ g, c * Ξ' g ≤ Ξ g) (hf : IsWeakSchwartzOfDegree L Ξ' σ n f) :
    IsWeakSchwartzOfDegree L Ξ σ n f :=
  ⟨hf.1, fun Xs Ys => (hf.2 Xs Ys).of_le_weight hΞ' hσ hc hle⟩

/-- Continuity of a linear form passes to a smaller weight `Ξ' ≤ c⁻¹ Ξ`. -/
theorem IsWeakContinuous.of_le_weight {Ξ' : G → ℝ} {W : Submodule ℂ (G → ℂ)} {ℓ : ↥W →ₗ[ℂ] ℂ}
    (hΞ' : ∀ g, 0 < Ξ' g) (hσ : ∀ g, 0 ≤ σ g) {c : ℝ} (hc : 0 < c) (hle : ∀ g, c * Ξ' g ≤ Ξ g)
    (hℓ : IsWeakContinuous L Ξ σ W ℓ) : IsWeakContinuous L Ξ' σ W ℓ := by
  intro n
  obtain ⟨s, C, hC⟩ := hℓ n
  refine ⟨s, max C 0 * c⁻¹, fun f hf' => ?_⟩
  have hΞ0 : ∀ g, 0 ≤ Ξ g := fun g => (mul_pos hc (hΞ' g)).le.trans (hle g)
  calc ‖ℓ f‖ ≤ C * ∑ w ∈ s, growthSeminorm Ξ σ n
          (rightDerivWord L w.1 (leftDerivWord L w.2 f.val)) :=
        hC f (hf'.of_le_weight hΞ' hσ hc hle)
    _ ≤ max C 0 * ∑ w ∈ s, growthSeminorm Ξ σ n
          (rightDerivWord L w.1 (leftDerivWord L w.2 f.val)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.sum_nonneg fun w _ => growthSeminorm_nonneg hΞ0 hσ n _)
    _ ≤ max C 0 * ∑ w ∈ s, (c⁻¹ * growthSeminorm Ξ' σ n
          (rightDerivWord L w.1 (leftDerivWord L w.2 f.val))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ =>
          growthSeminorm_le_of_le_weight hΞ' hσ hc hle (hf'.2 w.1 w.2)) (le_max_right _ _)
    _ = max C 0 * c⁻¹ * ∑ w ∈ s, growthSeminorm Ξ' σ n
          (rightDerivWord L w.1 (leftDerivWord L w.2 f.val)) := by
        rw [← Finset.mul_sum, mul_assoc]

end LieRep

/-! ### By case on the field -/

section Local

variable (F : Type*) [NontriviallyNormedField F] [LocalField F]
  {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A]
  {G : Subgroup Aˣ}

/-- **Schwartz functions on `G(F)`** (Beuzart-Plessis, Astérisque 418, §1.5, pp. 25–26), for the
weights `Ξ` and `σ`. For `F` non-archimedean: `f` is bi-invariant under a compact open subgroup and
all `p_n(f) = sup |f| Ξ⁻¹ σⁿ` are finite. For `F` archimedean: `LieRep.IsSchwartz`, i.e. `f` is
smooth and all `p_n(R(u) L(v) f)`, `u, v ∈ U(𝔤)`, are finite (`False` in the unreachable case
without a Lie structure). -/
def LocalIsSchwartz (Ξ σ : ↥G → ℝ) (f : ↥G → ℂ) : Prop :=
  open scoped Classical in
  if IsUltrametricDist F then
    (∃ K : Subgroup ↥G, IsOpen (K : Set ↥G) ∧ IsCompact (K : Set ↥G) ∧ IsBiInvariant K f) ∧
      ∀ n, HasDecay Ξ σ n f
  else (archLieStructure? F G).elim False fun L => LieRep.IsSchwartz L Ξ σ f

/-- **Weak Schwartz functions on `G(F)`** (Beuzart-Plessis, Astérisque 418, §1.5, pp. 26–27), for
the weights `Ξ` and `σ`. For `F` non-archimedean: `f` is bi-invariant under a compact open subgroup
and `p_{-n}(f) = sup |f| Ξ⁻¹ σ⁻ⁿ` is finite for some `n`. For `F` archimedean:
`LieRep.IsWeakSchwartzOfDegree` for some `n`, i.e. `f` is smooth and `p_{-n}(R(u) L(v) f)` is finite
for all `u, v ∈ U(𝔤)`, with one `n` for all derivatives (`False` in the unreachable case without a
Lie structure). -/
def LocalIsWeakSchwartz (Ξ σ : ↥G → ℝ) (f : ↥G → ℂ) : Prop :=
  open scoped Classical in
  if IsUltrametricDist F then
    (∃ K : Subgroup ↥G, IsOpen (K : Set ↥G) ∧ IsCompact (K : Set ↥G) ∧ IsBiInvariant K f) ∧
      ∃ n, HasGrowth Ξ σ n f
  else (archLieStructure? F G).elim False fun L => ∃ n, LieRep.IsWeakSchwartzOfDegree L Ξ σ n f

/-- The linear form `ℓ` on a space `W` of weak Schwartz functions is continuous for the LF topology
of `𝒞^w(G(F))` (Beuzart-Plessis, Astérisque 418, §1.5, p. 27): a linear form on an inductive limit
is continuous when its restriction to each step is. For `F` non-archimedean the steps are the
normed spaces of the bi-`K`-invariant `f` with `p_{-n}(f) < ∞`, for `K` compact open and `n : ℕ`;
for `F` archimedean see `LieRep.IsWeakContinuous` (`False` in the unreachable case without a Lie
structure). -/
def LocalIsWeakContinuous (Ξ σ : ↥G → ℝ) (W : Submodule ℂ (↥G → ℂ)) (ℓ : ↥W →ₗ[ℂ] ℂ) : Prop :=
  open scoped Classical in
  if IsUltrametricDist F then
    ∀ K : Subgroup ↥G, IsOpen (K : Set ↥G) → IsCompact (K : Set ↥G) → ∀ n, ∃ C : ℝ,
      ∀ f : ↥W, IsBiInvariant K (f : ↥G → ℂ) → HasGrowth Ξ σ n f →
        ‖ℓ f‖ ≤ C * growthSeminorm Ξ σ n f
  else (archLieStructure? F G).elim False fun L => LieRep.IsWeakContinuous L Ξ σ W ℓ

variable {F} {Ξ σ : ↥G → ℝ} {f f' : ↥G → ℂ} {W : Submodule ℂ (↥G → ℂ)} {ℓ : ↥W →ₗ[ℂ] ℂ}

/-! #### Reduction in the non-archimedean case -/

theorem localIsSchwartz_iff [IsUltrametricDist F] :
    LocalIsSchwartz F Ξ σ f ↔
      (∃ K : Subgroup ↥G, IsOpen (K : Set ↥G) ∧ IsCompact (K : Set ↥G) ∧ IsBiInvariant K f) ∧
        ∀ n, HasDecay Ξ σ n f :=
  iff_of_eq (ite_eq_left ‹_›)

theorem localIsWeakSchwartz_iff [IsUltrametricDist F] :
    LocalIsWeakSchwartz F Ξ σ f ↔
      (∃ K : Subgroup ↥G, IsOpen (K : Set ↥G) ∧ IsCompact (K : Set ↥G) ∧ IsBiInvariant K f) ∧
        ∃ n, HasGrowth Ξ σ n f :=
  iff_of_eq (ite_eq_left ‹_›)

theorem localIsWeakContinuous_iff [IsUltrametricDist F] :
    LocalIsWeakContinuous F Ξ σ W ℓ ↔
      ∀ K : Subgroup ↥G, IsOpen (K : Set ↥G) → IsCompact (K : Set ↥G) → ∀ n, ∃ C : ℝ,
        ∀ f : ↥W, IsBiInvariant K (f : ↥G → ℂ) → HasGrowth Ξ σ n f →
          ‖ℓ f‖ ≤ C * growthSeminorm Ξ σ n f :=
  iff_of_eq (ite_eq_left ‹_›)

/-! #### Reduction in the archimedean case

As in `GSpinGGP/Foundations/LocalAnalysis.lean`, the real embedding `φ` is an optional argument. -/

section Archimedean

variable (h : ¬ IsUltrametricDist F) (hG : IsClosed (G : Set Aˣ))

theorem localIsSchwartz_iff_of_not_isUltrametricDist
    (φ : RealEmbedding F := (nonempty_realEmbedding_of_not_isUltrametricDist h).some) :
    LocalIsSchwartz F Ξ σ f ↔ LieRep.IsSchwartz (φ.realLieStructure G hG) Ξ σ f := by
  rw [LocalIsSchwartz, ite_eq_right h, archLieStructure?_eq_some F φ G hG]
  rfl

theorem localIsWeakSchwartz_iff_of_not_isUltrametricDist
    (φ : RealEmbedding F := (nonempty_realEmbedding_of_not_isUltrametricDist h).some) :
    LocalIsWeakSchwartz F Ξ σ f ↔
      ∃ n, LieRep.IsWeakSchwartzOfDegree (φ.realLieStructure G hG) Ξ σ n f := by
  rw [LocalIsWeakSchwartz, ite_eq_right h, archLieStructure?_eq_some F φ G hG]
  rfl

theorem localIsWeakContinuous_iff_of_not_isUltrametricDist
    (φ : RealEmbedding F := (nonempty_realEmbedding_of_not_isUltrametricDist h).some) :
    LocalIsWeakContinuous F Ξ σ W ℓ ↔
      LieRep.IsWeakContinuous (φ.realLieStructure G hG) Ξ σ W ℓ := by
  rw [LocalIsWeakContinuous, ite_eq_right h, archLieStructure?_eq_some F φ G hG]
  rfl

end Archimedean

/-! #### The vector space of weak Schwartz functions -/

/-- `𝒞(G(F)) ⊆ 𝒞^w(G(F))` (Beuzart-Plessis, Astérisque 418, §1.5, p. 27). -/
theorem LocalIsSchwartz.localIsWeakSchwartz (hf : LocalIsSchwartz F Ξ σ f) :
    LocalIsWeakSchwartz F Ξ σ f := by
  unfold LocalIsSchwartz at hf
  unfold LocalIsWeakSchwartz
  split_ifs at hf ⊢
  · exact ⟨hf.1, 0, (hf.2 0).hasGrowth_zero⟩
  · cases hL : archLieStructure? F G with
    | none => rw [hL] at hf; exact hf
    | some L => rw [hL] at hf; exact ⟨0, hf.isWeakSchwartzOfDegree_zero⟩

variable (F Ξ σ) in
/-- `0` is a weak Schwartz function, for closed `G`. -/
theorem LocalIsWeakSchwartz.zero (hG : IsClosed (G : Set Aˣ)) :
    LocalIsWeakSchwartz F Ξ σ (0 : ↥G → ℂ) := by
  by_cases h : IsUltrametricDist F
  · have := isTopologicalRing_of_moduleTopology F A
    have := t2Space_of_moduleTopology F A
    have := subgroup_locallyCompactSpace_of_isClosed F A G hG
    have := totallyDisconnectedSpace_subgroup F A G
    obtain ⟨K, hKo, hKc, -⟩ := exists_compactOpenSubgroup_subset (Set.univ : Set ↥G)
      Filter.univ_mem
    exact localIsWeakSchwartz_iff.2 ⟨⟨K, hKo, hKc, fun _ _ _ => ⟨rfl, rfl⟩⟩, 0, .zero Ξ σ 0⟩
  · exact (localIsWeakSchwartz_iff_of_not_isUltrametricDist h hG).2 ⟨0, .zero _ Ξ σ 0⟩

theorem LocalIsWeakSchwartz.add (hΞ : ∀ g, 0 ≤ Ξ g) (hσ : ∀ g, 1 ≤ σ g)
    (hf : LocalIsWeakSchwartz F Ξ σ f) (hf' : LocalIsWeakSchwartz F Ξ σ f') :
    LocalIsWeakSchwartz F Ξ σ (f + f') := by
  have hσ0 : ∀ g, 0 ≤ σ g := fun g => zero_le_one.trans (hσ g)
  unfold LocalIsWeakSchwartz at hf hf' ⊢
  split_ifs at hf hf' ⊢
  · have := isTopologicalRing_of_moduleTopology F A
    obtain ⟨⟨K₁, h₁o, h₁c, h₁⟩, n, hn⟩ := hf
    obtain ⟨⟨K₂, h₂o, -, h₂⟩, m, hm⟩ := hf'
    exact ⟨⟨K₁ ⊓ K₂, h₁o.inter h₂o, h₁c.inter_right (K₂.isClosed_of_isOpen h₂o), fun k hk g =>
      ⟨congrArg₂ (· + ·) (h₁ k hk.1 g).1 (h₂ k hk.2 g).1,
        congrArg₂ (· + ·) (h₁ k hk.1 g).2 (h₂ k hk.2 g).2⟩⟩,
      max n m, (hn.mono hΞ hσ (le_max_left _ _)).add hΞ hσ0 (hm.mono hΞ hσ (le_max_right _ _))⟩
  · cases hL : archLieStructure? F G with
    | none => rw [hL] at hf; exact hf
    | some L =>
      rw [hL] at hf hf'
      obtain ⟨n, hn⟩ := hf
      obtain ⟨m, hm⟩ := hf'
      exact ⟨max n m,
        (hn.mono hΞ hσ (le_max_left _ _)).add hΞ hσ0 (hm.mono hΞ hσ (le_max_right _ _))⟩

theorem LocalIsWeakSchwartz.smul (a : ℂ) (hf : LocalIsWeakSchwartz F Ξ σ f) :
    LocalIsWeakSchwartz F Ξ σ (a • f) := by
  unfold LocalIsWeakSchwartz at hf ⊢
  split_ifs at hf ⊢
  · obtain ⟨⟨K, hKo, hKc, hK⟩, n, hn⟩ := hf
    exact ⟨⟨K, hKo, hKc, fun k hk g =>
      ⟨congrArg (a • ·) (hK k hk g).1, congrArg (a • ·) (hK k hk g).2⟩⟩, n, hn.smul a⟩
  · cases hL : archLieStructure? F G with
    | none => rw [hL] at hf; exact hf
    | some L =>
      rw [hL] at hf
      obtain ⟨n, hn⟩ := hf
      exact ⟨n, hn.smul a⟩

theorem LocalIsSchwartz.smul (a : ℂ) (hf : LocalIsSchwartz F Ξ σ f) :
    LocalIsSchwartz F Ξ σ (a • f) := by
  unfold LocalIsSchwartz at hf ⊢
  split_ifs at hf ⊢
  · obtain ⟨⟨K, hKo, hKc, hK⟩, hf⟩ := hf
    exact ⟨⟨K, hKo, hKc, fun k hk g =>
      ⟨congrArg (a • ·) (hK k hk g).1, congrArg (a • ·) (hK k hk g).2⟩⟩, fun n => (hf n).smul a⟩
  · cases hL : archLieStructure? F G with
    | none => rw [hL] at hf; exact hf
    | some L => rw [hL] at hf; exact LieRep.IsSchwartz.smul a hf

variable (F Ξ σ) in
/-- `0` is a Schwartz function, for closed `G`. -/
theorem LocalIsSchwartz.zero (hG : IsClosed (G : Set Aˣ)) :
    LocalIsSchwartz F Ξ σ (0 : ↥G → ℂ) := by
  by_cases h : IsUltrametricDist F
  · obtain ⟨hK, -⟩ := localIsWeakSchwartz_iff.1 (LocalIsWeakSchwartz.zero F Ξ σ hG)
    exact localIsSchwartz_iff.2 ⟨hK, .zero Ξ σ⟩
  · exact (localIsSchwartz_iff_of_not_isUltrametricDist h hG).2 (.zero _ Ξ σ)

theorem LocalIsSchwartz.add (hf : LocalIsSchwartz F Ξ σ f) (hf' : LocalIsSchwartz F Ξ σ f') :
    LocalIsSchwartz F Ξ σ (f + f') := by
  unfold LocalIsSchwartz at hf hf' ⊢
  split_ifs at hf hf' ⊢
  · have := isTopologicalRing_of_moduleTopology F A
    obtain ⟨⟨K₁, h₁o, h₁c, h₁⟩, hn⟩ := hf
    obtain ⟨⟨K₂, h₂o, -, h₂⟩, hm⟩ := hf'
    exact ⟨⟨K₁ ⊓ K₂, h₁o.inter h₂o, h₁c.inter_right (K₂.isClosed_of_isOpen h₂o), fun k hk g =>
      ⟨congrArg₂ (· + ·) (h₁ k hk.1 g).1 (h₂ k hk.2 g).1,
        congrArg₂ (· + ·) (h₁ k hk.1 g).2 (h₂ k hk.2 g).2⟩⟩, fun n => (hn n).add (hm n)⟩
  · cases hL : archLieStructure? F G with
    | none => rw [hL] at hf; exact hf
    | some L => rw [hL] at hf hf'; exact LieRep.IsSchwartz.add hf hf'

/-! #### Monotonicity in the weight `Ξ` -/

/-- The Schwartz condition passes to a larger weight `Ξ ≥ c Ξ'`. -/
theorem LocalIsSchwartz.of_le_weight {Ξ' : ↥G → ℝ} (hΞ' : ∀ g, 0 < Ξ' g) (hσ : ∀ g, 0 ≤ σ g)
    {c : ℝ} (hc : 0 < c) (hle : ∀ g, c * Ξ' g ≤ Ξ g) (hf : LocalIsSchwartz F Ξ' σ f) :
    LocalIsSchwartz F Ξ σ f := by
  unfold LocalIsSchwartz at hf ⊢
  split_ifs at hf ⊢
  · exact ⟨hf.1, fun n => (hf.2 n).of_le_weight hΞ' hσ hc hle⟩
  · cases hL : archLieStructure? F G with
    | none => rw [hL] at hf; exact hf
    | some L => rw [hL] at hf; exact hf.of_le_weight hΞ' hσ hc hle

/-- The weak Schwartz condition passes to a larger weight `Ξ ≥ c Ξ'`. -/
theorem LocalIsWeakSchwartz.of_le_weight {Ξ' : ↥G → ℝ} (hΞ' : ∀ g, 0 < Ξ' g) (hσ : ∀ g, 0 ≤ σ g)
    {c : ℝ} (hc : 0 < c) (hle : ∀ g, c * Ξ' g ≤ Ξ g) (hf : LocalIsWeakSchwartz F Ξ' σ f) :
    LocalIsWeakSchwartz F Ξ σ f := by
  unfold LocalIsWeakSchwartz at hf ⊢
  split_ifs at hf ⊢
  · obtain ⟨hK, n, hn⟩ := hf
    exact ⟨hK, n, hn.of_le_weight hΞ' hσ hc hle⟩
  · cases hL : archLieStructure? F G with
    | none => rw [hL] at hf; exact hf
    | some L =>
      rw [hL] at hf
      obtain ⟨n, hn⟩ := hf
      exact ⟨n, hn.of_le_weight hΞ' hσ hc hle⟩

/-- Continuity of a linear form passes to a smaller weight `Ξ' ≤ c⁻¹ Ξ`. -/
theorem LocalIsWeakContinuous.of_le_weight {Ξ' : ↥G → ℝ} (hΞ' : ∀ g, 0 < Ξ' g) (hσ : ∀ g, 0 ≤ σ g)
    {c : ℝ} (hc : 0 < c) (hle : ∀ g, c * Ξ' g ≤ Ξ g) (hℓ : LocalIsWeakContinuous F Ξ σ W ℓ) :
    LocalIsWeakContinuous F Ξ' σ W ℓ := by
  unfold LocalIsWeakContinuous at hℓ ⊢
  split_ifs at hℓ ⊢
  · intro K hKo hKc n
    obtain ⟨C, hC⟩ := hℓ K hKo hKc n
    have hΞ0 : ∀ g, 0 ≤ Ξ g := fun g => (mul_pos hc (hΞ' g)).le.trans (hle g)
    refine ⟨max C 0 * c⁻¹, fun f hfK hf' => ?_⟩
    calc ‖ℓ f‖ ≤ C * growthSeminorm Ξ σ n f.val := hC f hfK (hf'.of_le_weight hΞ' hσ hc hle)
      _ ≤ max C 0 * growthSeminorm Ξ σ n f.val :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (growthSeminorm_nonneg hΞ0 hσ n f.val)
      _ ≤ max C 0 * (c⁻¹ * growthSeminorm Ξ' σ n f.val) :=
          mul_le_mul_of_nonneg_left (growthSeminorm_le_of_le_weight hΞ' hσ hc hle hf')
            (le_max_right _ _)
      _ = max C 0 * c⁻¹ * growthSeminorm Ξ' σ n f.val := by ring
  · cases hL : archLieStructure? F G with
    | none => rw [hL] at hℓ; exact hℓ
    | some L => rw [hL] at hℓ; exact hℓ.of_le_weight hΞ' hσ hc hle

/-- Transport of `LocalIsWeakContinuous` across an equality of submodules. -/
theorem LocalIsWeakContinuous.congr_submodule {W' : Submodule ℂ (↥G → ℂ)} (hW : W = W') :
    LocalIsWeakContinuous F Ξ σ W ℓ ↔
      LocalIsWeakContinuous F Ξ σ W' (ℓ.comp (LinearEquiv.ofEq W W' hW).symm.toLinearMap) := by
  subst hW
  rfl

variable (F Ξ σ W) in
/-- The zero linear form is continuous on any space of weak Schwartz functions, for closed `G`. -/
theorem LocalIsWeakContinuous.zero (hG : IsClosed (G : Set Aˣ)) :
    LocalIsWeakContinuous F Ξ σ W 0 := by
  by_cases h : IsUltrametricDist F
  · exact localIsWeakContinuous_iff.2 fun _ _ _ _ => ⟨0, fun _ _ _ => by simp⟩
  · exact (localIsWeakContinuous_iff_of_not_isUltrametricDist h hG).2 fun _ =>
      ⟨∅, 0, fun _ _ => by simp⟩

end Local

end GSpinGGP
