/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.HeckeDensity
import GSpinGGP.GGP.ParIndMultiplier
import GSpinGGP.GGP.TwistSlice

/-!
# The sections `ν ↦ π_ν(f)` attached to test functions

Let `π_ν = i_P^G(σ_{iν})`, `ν ∈ a*_M`.  For `f ∈ C_c^∞(G(F))` the operators `π_ν(f)`, seen on the
space of `π_0` through the compact picture, form a section `ParIndData.testSection f` of
`ν ↦ End(π_ν)` which is

* smooth in `ν` for the operator norm (`contDiff_testSection`);
* invariant under all intertwining operators (`isIntertwiningInvariant_testSection`);
* bi-invariant under every `K'` under which `f` is bi-invariant
  (`isBiInvariantSection_testSection`);

and at a given `ν₀` it can be given any value allowed by these conditions
(`exists_testSection_eq`), if `π_{ν₀}` is admissible.

The smoothness: `H_P(x k) = H_P(x)` for all `x ∈ G(F)` and `k` in a small open `K₁`
(`exists_hP_mul_right_eq`), so `π_ν(k)` does not depend on `ν` for `k ∈ K₁`, and `π_ν(f)` is a
finite sum of operators `π_ν(g) π_0(1_{K₁})`; and `π_ν(g)` is `π_0(g)` followed by multiplication by
the function `x ↦ e^{i⟨ν, H_P(x g) − H_P(x)⟩}` (`compactRho_eq_twistMul_comp`), which takes finitely
many values.

**Three cases.**  `testSection` and its invariance under intertwining operators are the same over
`ℝ` and `ℂ`.  What is non-archimedean:

* the proof of the smoothness by finite sums.  Over `ℝ` and `ℂ` one differentiates
  `ν ↦ ∫ f(g) π_ν(g) dg` under the integral sign: `f` has compact support, and the derivatives of
  `e^{i⟨ν, H_P(x g) − H_P(x)⟩}` in `ν` are bounded for `g` in a compact set;
* the bi-invariance under a compact open subgroup `K'`.  Its counterpart is that `f` is `K`-finite
  on both sides, for `K` maximal compact, and `π^{K'}` is replaced by a finite sum of `K`-types;
* `exists_testSection_eq`, whose counterpart prescribes an operator on such a finite sum of
  `K`-types.
-/

noncomputable section

open Topology MeasureTheory
open scoped InnerProductSpace ContDiff

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace ParIndData

variable (D : d.ParIndData) (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-! ## 1. `H_P` on small subgroups -/

/-- **`H_P` is right invariant under a compact open subgroup.** -/
theorem exists_hP_mul_right_eq : ∃ K₁ : Subgroup ↥d.G, IsOpen (K₁ : Set ↥d.G) ∧
    IsCompact (K₁ : Set ↥d.G) ∧ ∀ x : ↥d.G, ∀ k ∈ K₁,
      L.hP hL D.K D.isCompact_K D.mul_eq (x * k) = L.hP hL D.K D.isCompact_K D.mul_eq x := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨K₁, h1, h2, h3⟩ := exists_subgroup_biInvariant_on _ (D.isLocallyConstant_hP L hL) _
    D.isCompact_K
  refine ⟨K₁, h1, h2, fun x k hk => ?_⟩
  obtain ⟨p, hp, k₀, hk₀, rfl⟩ := D.mul_eq x
  have h4 := h3 k₀ hk₀ 1 K₁.one_mem k hk
  rw [one_mul] at h4
  rw [mul_assoc, L.hP_mul_left hL D.isCompact_K D.mul_eq ⟨p, hp⟩ (k₀ * k), h4,
    L.hP_mul_left hL D.isCompact_K D.mul_eq ⟨p, hp⟩ k₀]

/-- On a small compact open subgroup, **`π_ν(k)` does not depend on `ν`** in the compact picture. -/
theorem exists_compactRho_eq : ∃ K₁ : Subgroup ↥d.G, IsOpen (K₁ : Set ↥d.G) ∧
    IsCompact (K₁ : Set ↥d.G) ∧ ∀ ν, ∀ k ∈ K₁, D.compactRho L hL ν k = (d.parInd D).ρ k := by
  obtain ⟨K₁, hK₁o, hK₁c, hK₁⟩ := D.exists_hP_mul_right_eq L hL
  refine ⟨K₁, hK₁o, hK₁c, fun ν k hk => ?_⟩
  have h := D.compactRho_add L hL (β := ν) (g := k) (z := 1) (fun x => by
    rw [one_mul, twistFun, twistFun, hK₁ x k hk]) 0
  rwa [zero_add, Circle.coe_one, one_smul, compactRho_zero] at h

/-! ## 2. Smoothness of `ν ↦ π_ν(g)` -/

/-- The function `x ↦ H_P(x g) − H_P(x)`. -/
private def hShift (g x : ↥d.G) : L.aM :=
  L.hP hL D.K D.isCompact_K D.mul_eq (x * g) - L.hP hL D.K D.isCompact_K D.mul_eq x

private theorem hShift_mul (g : ↥d.G) (p : ↥D.P) (x : ↥d.G) :
    D.hShift L hL g ((p : ↥d.G) * x) = D.hShift L hL g x := by
  rw [hShift, hShift, mul_assoc, L.hP_mul_left hL D.isCompact_K D.mul_eq p,
    L.hP_mul_left hL D.isCompact_K D.mul_eq p, add_sub_add_left_eq_sub]

private theorem isLocallyConstant_hShift (g : ↥d.G) : IsLocallyConstant (D.hShift L hL g) :=
  ((D.isLocallyConstant_hP L hL).comp_continuous (continuous_mul_const g)).sub
    (D.isLocallyConstant_hP L hL)

/-- **`π_ν(g)` in the compact picture** is `π_0(g)` followed by multiplication by
`x ↦ e^{i⟨ν, H_P(x g) − H_P(x)⟩}`. -/
private theorem compactRho_eq_twistMul_comp (ν : L.aMDual) (g : ↥d.G) :
    D.compactRho L hL ν g =
      D.twistMul (D.hShift_mul L hL g) (D.isLocallyConstant_hShift L hL g) ν ∘L
        (d.parInd D).ρ g := by
  have hs (x : ↥d.G) : (D.twistFun L hL ν x)⁻¹ * D.twistFun L hL ν (x * g) =
      Circle.exp (L.dualPair ν (D.hShift L hL g x)) := by
    have h : L.dualPair ν (D.hShift L hL g x) =
        L.dualPair ν (L.hP hL D.K D.isCompact_K D.mul_eq (x * g)) -
          L.dualPair ν (L.hP hL D.K D.isCompact_K D.mul_eq x) := map_sub (L.dualPairₗ ν) _ _
    rw [twistFun, twistFun, h, Circle.exp_sub, div_eq_mul_inv]
    exact mul_comm _ _
  refine D.rho_ext fun f => ?_
  have h1 := D.twistMul_coe (D.hShift_mul L hL g) (D.isLocallyConstant_hShift L hL g) ν
    (D.rightTransLin g f)
  have h2 : (d.parInd D).ρ g (f : D.Hil) = ((D.rightTransLin g f : D.Pre) : D.Hil) :=
    D.rho_coe g f
  refine (D.compactRho_coe L hL ν g f).trans (Eq.trans ?_ (h1.symm.trans (congrArg
    (D.twistMul (D.hShift_mul L hL g) (D.isLocallyConstant_hShift L hL g) ν) h2.symm)))
  exact congrArg (fun f : D.Pre => (f : D.Hil)) (Subtype.ext (funext fun x =>
    (smul_smul _ _ _).trans (congrArg (· • D.toFun f (x * g)) (hs x))))

/-- `ν ↦ π_ν(g)`, in the compact picture, is smooth for the operator norm. -/
theorem contDiff_compactRho (g : ↥d.G) : ContDiff ℝ ∞ fun ν => D.compactRho L hL ν g := by
  simp only [compactRho_eq_twistMul_comp]
  exact (D.contDiff_twistMul _ _).clm_comp_restrictScalars contDiff_const

/-! ## 3. The section -/

/-- **The section `ν ↦ π_ν(f)`** in the compact picture. -/
def testSection (f : ↥d.G → ℂ) (ν : L.aMDual) : (d.parInd D).H →L[ℂ] (d.parInd D).H :=
  (D.twistEquiv L hL ν).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    opOf (d.parInd (D.unramTwist L hL ν)) f ∘L
      (D.twistEquiv L hL ν).toContinuousLinearEquiv.toContinuousLinearMap

/-- The value at `ν` of the section `testSection f` is `π_ν(f)`. -/
theorem twistConj_testSection (f : ↥d.G → ℂ) (ν : L.aMDual) :
    D.twistConj L hL ν (D.testSection L hL f ν) = opOf (d.parInd (D.unramTwist L hL ν)) f := by
  refine ContinuousLinearMap.ext fun v => ?_
  change D.twistEquiv L hL ν ((D.twistEquiv L hL ν).symm (opOf _ f (D.twistEquiv L hL ν
    ((D.twistEquiv L hL ν).symm v)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

variable {f : ↥d.G → ℂ}

/-- If `π_ν(k) = π_0(k)` in the compact picture for `k ∈ K₁`, then `π_ν(1_{K₁}) = π_0(1_{K₁})`. -/
private theorem testSection_indicator {K₁ : Subgroup ↥d.G} (hKo : IsOpen (K₁ : Set ↥d.G))
    (hKc : IsCompact (K₁ : Set ↥d.G)) {ν : L.aMDual}
    (h : ∀ k ∈ K₁, D.compactRho L hL ν k = (d.parInd D).ρ k) :
    D.testSection L hL ((K₁ : Set ↥d.G).indicator 1) ν =
      opOf (d.parInd D) ((K₁ : Set ↥d.G).indicator 1) := by
  have ht := indicator_mem_testFunctions_of_isOpen hKo hKc
  refine ContinuousLinearMap.ext fun v => ?_
  have hint := opIntegrable_of_mem_testFunctions (d.parInd (D.unramTwist L hL ν)) ht
    (D.twistEquiv L hL ν v)
  change (D.twistEquiv L hL ν).symm.toContinuousLinearEquiv.toContinuousLinearMap
    (opOf _ _ (D.twistEquiv L hL ν v)) = _
  rw [opOf_apply _ (opIntegrable_of_mem_testFunctions _ ht), opOf_apply _
    (opIntegrable_of_mem_testFunctions _ ht), ← ContinuousLinearMap.integral_comp_comm _ hint]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [map_smul]
  by_cases hg : g ∈ K₁
  · exact congrArg (_ • ·) (congrArg (fun S => S v) (h g hg))
  · rw [Set.indicator_of_notMem (show g ∉ (K₁ : Set ↥d.G) from hg), zero_smul, zero_smul]

/-- **`ν ↦ π_ν(f)` is smooth** for the operator norm, for `f ∈ C_c^∞(G(F))`. -/
theorem contDiff_testSection (hf : f ∈ testFunctions ↥d.G) :
    ContDiff ℝ ∞ (D.testSection L hL f) := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  -- a small compact open subgroup
  obtain ⟨K₁, hK₁o, hK₁c, hK₁⟩ := D.exists_compactRho_eq L hL
  obtain ⟨K₂, hK₂o, -, hK₂⟩ := exists_biInvariant exists_compactOpenSubgroup_subset hf
  let K := K₁ ⊓ K₂
  have hKo : IsOpen (K : Set ↥d.G) := hK₁o.inter hK₂o
  have hKc : IsCompact (K : Set ↥d.G) :=
    hK₁c.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hKo) inf_le_left
  have hρ (ν : L.aMDual) (k : ↥d.G) (hk : k ∈ K) :
      D.compactRho L hL ν k = (d.parInd D).ρ k := hK₁ ν k hk.1
  have hfin := finite_setOf_out_ne_zero (K := K) hKo hf.2
  have key : D.testSection L hL f = fun ν => ∑ c ∈ hfin.toFinset, f c.out •
      (D.compactRho L hL ν c.out ∘L opOf (d.parInd D) ((K : Set ↥d.G).indicator 1)) := by
    funext ν
    have hsum (w : (d.parInd (D.unramTwist L hL ν)).H) :
        opOf (d.parInd (D.unramTwist L hL ν)) f w = ∑ c ∈ hfin.toFinset, f c.out •
          (d.parInd (D.unramTwist L hL ν)).ρ c.out
            (opOf (d.parInd (D.unramTwist L hL ν)) ((K : Set ↥d.G).indicator 1) w) := by
      rw [opOf_eq_sum_comp hKo hKc hf (fun k hk g => (hK₂ k hk.2 g).2)
        (s := hfin.toFinset) fun c hc => hfin.mem_toFinset.2 hc, sum_apply]
      rfl
    rw [← D.testSection_indicator L hL hKo hKc (hρ ν)]
    refine ContinuousLinearMap.ext fun v => ?_
    change (D.twistEquiv L hL ν).symm (opOf _ f (D.twistEquiv L hL ν v)) = _
    rw [hsum, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine (map_smul (D.twistEquiv L hL ν).symm _ _).trans (congrArg (f c.out • ·) ?_)
    exact congrArg (fun w => (D.twistEquiv L hL ν).symm
      ((d.parInd (D.unramTwist L hL ν)).ρ c.out w)) (LinearIsometryEquiv.apply_symm_apply _ _).symm
  rw [key]
  exact ContDiff.sum fun c _ => ((D.contDiff_compactRho L hL c.out).clm_comp_restrictScalars
    contDiff_const).const_smul (f c.out)

/-- **`ν ↦ π_ν(f)` is invariant under intertwining operators.** -/
theorem isIntertwiningInvariant_testSection (hf : f ∈ testFunctions ↥d.G) :
    D.IsIntertwiningInvariant L hL (D.testSection L hL f) := by
  intro ν ν' A hA
  rw [twistConj_testSection, twistConj_testSection]
  exact comp_opOf_of_intertwines (opIntegrable_of_mem_testFunctions _ hf)
    (opIntegrable_of_mem_testFunctions _ hf) A hA

/-- **`ν ↦ π_ν(f)` is bi-invariant under `K'`** if `f` is. -/
theorem isBiInvariantSection_testSection (hf : f ∈ testFunctions ↥d.G) {K' : Subgroup ↥d.G}
    (hKc : IsCompact (K' : Set ↥d.G)) (hK' : IsBiInvariant K' f) :
    D.IsBiInvariantSection L hL K' (D.testSection L hL f) := by
  intro ν k hk
  rw [twistConj_testSection]
  exact ⟨ContinuousLinearMap.ext fun v =>
    rho_opOf_of_leftInvariant _ (fun k hk g => (hK' k hk g).1) hk v,
    opOf_comp_rho_of_rightInvariant hKc hf (fun k hk g => (hK' k hk g).2) hk⟩

/-! ## 4. Prescribed value at one point -/

/-- **A section with a prescribed value at one point.**  Let `K'` be a compact open subgroup such
that `π_{ν₀}^{K'}` is finite-dimensional, and let `A` be a bi-`K'`-invariant operator on `π_{ν₀}`
that commutes with the bounded `G(F)`-endomorphisms of `π_{ν₀}`.  Then there is a bi-`K'`-invariant
`f ∈ C_c^∞(G(F))` with `π_{ν₀}(f) = A`; the section `ν ↦ π_ν(f)` is smooth, bi-`K'`-invariant and
invariant under intertwining operators, with value `A` at `ν₀`. -/
theorem exists_testSection_eq {K' : Subgroup ↥d.G} (hKo : IsOpen (K' : Set ↥d.G))
    (hKc : IsCompact (K' : Set ↥d.G)) (ν₀ : L.aMDual)
    [FiniteDimensional ℂ ↥(fixedSpace (d.parInd (D.unramTwist L hL ν₀)) K')]
    {A : (d.parInd (D.unramTwist L hL ν₀)).H →L[ℂ] (d.parInd (D.unramTwist L hL ν₀)).H}
    (hA : ∀ k ∈ K', (d.parInd (D.unramTwist L hL ν₀)).ρ k ∘L A = A ∧
      A ∘L (d.parInd (D.unramTwist L hL ν₀)).ρ k = A)
    (hcomm : ∀ B : (d.parInd (D.unramTwist L hL ν₀)).H →L[ℂ] (d.parInd (D.unramTwist L hL ν₀)).H,
      (∀ g, B ∘L (d.parInd (D.unramTwist L hL ν₀)).ρ g =
        (d.parInd (D.unramTwist L hL ν₀)).ρ g ∘L B) → B ∘L A = A ∘L B) :
    ∃ f ∈ testFunctions ↥d.G, opOf (d.parInd (D.unramTwist L hL ν₀)) f = A ∧
      ContDiff ℝ ∞ (D.testSection L hL f) ∧
      D.IsBiInvariantSection L hL K' (D.testSection L hL f) ∧
      D.IsIntertwiningInvariant L hL (D.testSection L hL f) ∧
      D.twistConj L hL ν₀ (D.testSection L hL f ν₀) = A := by
  obtain ⟨f, hf, hbi, hfA⟩ := exists_opOf_eq_of_commute hKo hKc hA hcomm
  exact ⟨f, hf, hfA, D.contDiff_testSection L hL hf,
    D.isBiInvariantSection_testSection L hL hf hKc hbi,
    D.isIntertwiningInvariant_testSection L hL hf,
    (D.twistConj_testSection L hL f ν₀).trans hfA⟩

end ParIndData

end GGPData

end GSpinGGP
