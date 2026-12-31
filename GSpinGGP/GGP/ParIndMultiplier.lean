/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndCompact

/-!
# Multiplication operators on an induced representation

Let `h : G(F) → a_M` be locally constant and left `P(F)`-invariant.  Then `h` takes finitely many
values, multiplication by a function `u ∘ h` is a bounded operator on the space of `i_P^G(σ)`
(`ParIndData.mulPre`), and multiplication by `e^{i⟨ν, h⟩}` is the finite sum
`∑_x e^{i⟨ν, x⟩} Π_x`, with `Π_x` the multiplication by the indicator function of `h = x`
(`ParIndData.twistMul`, `twistMul_coe`).  So it is smooth in `ν ∈ a*_M` for the operator norm
(`contDiff_twistMul`).

**Three cases.**  The file is non-archimedean.  Over `ℝ` and `ℂ`, `h` is a smooth function on `P\G`
and the family of operators is smooth without being a finite sum.
-/

noncomputable section

open Topology MeasureTheory
open scoped InnerProductSpace ContDiff

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace ParIndData

variable (D : d.ParIndData) {L : d.ReducedLeviDatum} {h : ↥d.G → L.aM}

variable (L) in
/-- `H_P` is locally constant: it is continuous with values in a lattice. -/
theorem isLocallyConstant_hP (hL : d.IsLevi D.FW D.FV L.M) :
    IsLocallyConstant (L.hP hL D.K D.isCompact_K D.mul_eq) := by
  have : DiscreteTopology ↥L.rangeHM := L.rangeHM_isLattice.1
  have hmem (g : ↥d.G) : L.hP hL D.K D.isCompact_K D.mul_eq g ∈ L.rangeHM := by
    obtain ⟨p, hp, k, hk, rfl⟩ := D.mul_eq g
    exact ⟨_, (L.hP_eq hL D.isCompact_K D.mul_eq ⟨p, hp⟩ hk).symm⟩
  have h : IsLocallyConstant fun g => (⟨_, hmem g⟩ : ↥L.rangeHM) :=
    (IsLocallyConstant.iff_continuous _).2 ((D.continuous_hP L hL).subtype_mk _)
  exact h.comp Subtype.val

/-- A locally constant left `P(F)`-invariant function takes finitely many values, those on the
compact `K`. -/
theorem finite_range_of_invariant (hP : ∀ (p : ↥D.P) (g : ↥d.G), h ((p : ↥d.G) * g) = h g)
    (hc : IsLocallyConstant h) : (Set.range h).Finite := by
  have : CompactSpace ↥D.K := isCompact_iff_compactSpace.1 D.isCompact_K
  refine (hc.comp_continuous (continuous_subtypeVal (p := (· ∈ D.K)))).range_finite.subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨p, hp, k, hk, rfl⟩ := D.mul_eq g
  exact ⟨⟨k, hk⟩, (hP ⟨p, hp⟩ k).symm⟩

variable (hP : ∀ (p : ↥D.P) (g : ↥d.G), h ((p : ↥d.G) * g) = h g) (hc : IsLocallyConstant h)

/-- Multiplication by `u ∘ h` on continuous induced functions, for `u` of absolute value at most
`1`. -/
def mulPre (u : L.aM → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) : D.Pre →L[ℂ] D.Pre :=
  LinearMap.mkContinuous
    { toFun := fun f => (⟨fun g => u (h g) • D.toFun f g, fun p g => by
          let p' : ↥D.P := p
          change u (h ((p' : ↥d.G) * g)) • D.toFun f ((p' : ↥d.G) * g) = _
          rw [hP p' g, (D.toFun_mem f).1 p g, map_smul, smul_comm],
          (hc.comp u).continuous.smul (D.continuous_toFun f)⟩ : ↥D.contSpace)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => smul_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => smul_comm _ _ _) } 1 fun f => by
    rw [one_mul, norm_def, norm_def]
    refine Real.sqrt_le_sqrt ?_
    change RCLike.re (∫ k : ↥D.K, ⟪D.toFun _ k, D.toFun _ k⟫_ℂ ∂Measure.haar) ≤
      RCLike.re (∫ k : ↥D.K, ⟪D.toFun f k, D.toFun f k⟫_ℂ ∂Measure.haar)
    rw [← integral_re (D.integrable_inner _ _), ← integral_re (D.integrable_inner _ _)]
    refine integral_mono (D.integrable_inner _ _).re (D.integrable_inner _ _).re fun k => ?_
    change RCLike.re ⟪u (h k) • D.toFun f k, u (h k) • D.toFun f k⟫_ℂ ≤
      RCLike.re ⟪D.toFun f k, D.toFun f k⟫_ℂ
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq, norm_smul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hu _)) 2

theorem toFun_mulPre (u : L.aM → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) (f : D.Pre) (g : ↥d.G) :
    D.toFun (D.mulPre hP hc u hu f) g = u (h g) • D.toFun f g := rfl

private theorem norm_indicator_one_le (x y : L.aM) :
    ‖({x} : Set L.aM).indicator (1 : L.aM → ℂ) y‖ ≤ 1 :=
  (norm_indicator_le_norm_self _ _).trans (by simp)

/-- **Multiplication by `e^{i⟨ν, h⟩}`** on the Hilbert space of `i_P^G(σ)`, written as
`∑_x e^{i⟨ν, x⟩} Π_x`, with `Π_x` the multiplication by the indicator function of `h = x`
(`twistMul_coe`). -/
def twistMul (ν : L.aMDual) : (d.parInd D).H →L[ℂ] (d.parInd D).H :=
  (∑ x ∈ (D.finite_range_of_invariant hP hc).toFinset,
    (Circle.exp (L.dualPair ν x) : ℂ) •
      (D.mulPre hP hc (({x} : Set L.aM).indicator 1) (norm_indicator_one_le x)).completion :
        D.Hil →L[ℂ] D.Hil)

/-- `twistMul` is smooth in `ν` for the operator norm. -/
theorem contDiff_twistMul : ContDiff ℝ ∞ (D.twistMul hP hc) := by
  unfold twistMul
  refine ContDiff.sum fun x _ => ?_
  refine ContDiff.smul (f := fun ν : L.aMDual => (Circle.exp (L.dualPair ν x) : ℂ)) ?_
    contDiff_const
  simp only [Circle.coe_exp]
  have h : ContDiff ℝ ∞ fun ν : L.aMDual => L.dualPair ν x := by
    unfold ReducedLeviDatum.dualPair
    exact ContDiff.sum fun c _ => ContDiff.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L.Coord => ℝ) c).contDiff contDiff_const
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const)

/-- On continuous induced functions, `twistMul` is multiplication by `e^{i⟨ν, h⟩}`. -/
theorem twistMul_coe (ν : L.aMDual) (f : D.Pre) :
    D.twistMul hP hc ν (f : D.Hil) =
      ((D.mulPre hP hc (fun x => (Circle.exp (L.dualPair ν x) : ℂ))
        (fun _ => (Circle.norm_coe _).le) f : D.Pre) : D.Hil) := by
  have h1 : D.mulPre hP hc (fun x => (Circle.exp (L.dualPair ν x) : ℂ))
        (fun _ => (Circle.norm_coe _).le) f =
      ∑ x ∈ (D.finite_range_of_invariant hP hc).toFinset, (Circle.exp (L.dualPair ν x) : ℂ) •
        D.mulPre hP hc (({x} : Set L.aM).indicator 1) (norm_indicator_one_le x) f := by
    refine Subtype.ext (funext fun g => ?_)
    have hsum (s : Finset L.aM) (φ : L.aM → D.Pre) :
        D.toFun (∑ x ∈ s, φ x) g = ∑ x ∈ s, D.toFun (φ x) g :=
      map_sum (({ toFun := fun f => D.toFun f g, map_zero' := rfl, map_add' := fun _ _ => rfl } :
        D.Pre →+ D.σ.H)) φ s
    refine Eq.trans ?_ (hsum _ _).symm
    rw [Finset.sum_eq_single (h g)]
    · change _ = (Circle.exp _ : ℂ) • ({h g} : Set L.aM).indicator (1 : L.aM → ℂ) (h g) •
        D.toFun f g
      rw [Set.indicator_of_mem rfl, Pi.one_apply, one_smul]
      rfl
    · intro x _ hx
      change (Circle.exp _ : ℂ) • ({x} : Set L.aM).indicator (1 : L.aM → ℂ) (h g) •
        D.toFun f g = 0
      rw [Set.indicator_of_notMem (fun h0 => hx (Set.mem_singleton_iff.1 h0).symm), zero_smul,
        smul_zero]
    · intro hx
      exact (hx ((D.finite_range_of_invariant hP hc).mem_toFinset.2 ⟨g, rfl⟩)).elim
  have h' (S : L.aM → D.Hil →L[ℂ] D.Hil) (s : Finset L.aM) (v : D.Hil) :
      (∑ x ∈ s, S x) v = ∑ x ∈ s, S x v := sum_apply _ _ _
  rw [h1]
  refine (h' _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
    (map_sum (UniformSpace.Completion.toComplL : D.Pre →L[ℂ] D.Hil) _ _).symm)
  rw [smul_apply, ContinuousLinearMap.completion_apply_coe]
  exact (UniformSpace.Completion.coe_smul _ _).symm

/-- `twistMul (-ν)` is the inverse of `twistMul ν`. -/
theorem twistMul_neg_apply (ν : L.aMDual) (v : (d.parInd D).H) :
    D.twistMul hP hc (-ν) (D.twistMul hP hc ν v) = v := by
  induction v using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq ((D.twistMul hP hc (-ν)).continuous.comp
            (D.twistMul hP hc ν).continuous) continuous_id
  | ih f =>
    rw [twistMul_coe, twistMul_coe]
    refine congrArg _ (Subtype.ext (funext fun g => ?_))
    change (Circle.exp _ : ℂ) • (Circle.exp _ : ℂ) • D.toFun f g = D.toFun f g
    rw [smul_smul, L.dualPair_neg_left, ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel,
      Circle.exp_zero, Circle.coe_one, one_smul]

end ParIndData

end GGPData

end GSpinGGP
