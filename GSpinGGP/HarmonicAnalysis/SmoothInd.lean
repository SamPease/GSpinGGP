/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.HarmonicAnalysis.UnitaryInd
import Mathlib.RepresentationTheory.Coinduced

/-!
# Normalized smooth induction for an Iwasawa decomposition

Let `I` be an Iwasawa decomposition `G = P K` (`IwasawaDecomp`).  For a representation `τ` of `P`
on a complex vector space, `I.smoothInd τ` is `Ind_P^G(τ δ_P^{1/2})`, the space of functions
`f : G → V` with `f(pg) = δ_P(p)^{1/2} τ(p) f(g)` that are right invariant under an open subgroup
(W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups*, §2.4, p. 26, and §3.1, p. 32).  It depends only on `P`, not on `K`.  For
`G = GSpin(W) × GSpin(V)` it is `GGPData.ParIndData.smoothInd` (`GGP/ParIndLevi.lean`).

* `IwasawaDecomp.smoothIndToUnitaryInd`: an injective `P`-map `j` from `τ` to a unitary
  representation `σ` gives the `G`-map `f ↦ j ∘ f` from `Ind_P^G(τ δ_P^{1/2})` to the smooth vectors
  of `unitaryInd I σ`; it is injective
  (`IwasawaDecomp.exists_injective_smoothInd_unitaryInd`).
* `UnitaryInd.eq_zero_of_norm_eq_zero`: the `L²(K)` seminorm on the continuous induced functions is
  a norm.
* Frobenius reciprocity when `δ_P = 1`: an injective `P`-map from a representation `π` of `G` to `τ`
  gives an injective `G`-map from `π` to the induced representation, `v ↦ (g ↦ j(π(g) v))`, for
  smooth induction (`IwasawaDecomp.exists_injective_smoothInd_of_delta_eq_one`) and for unitary
  induction (`UnitaryInd.exists_isometry_of_delta_eq_one`, for an isometric `j`).  For `P = G`
  unimodular, `δ_P = 1` (`IwasawaDecomp.delta_eq_one_of_P_eq_top`).

**Three cases.**  The statements are about topological groups.  Functions with an open stabilizer
are the right notion for totally disconnected `G`; over `ℝ` and `ℂ` smooth induction consists of
`C^∞` functions, and the definition here is not used there.  The statements on unitary induction
alone (`UnitaryInd.…`) and on `δ_P` hold for every locally compact `G`.
-/

noncomputable section

open MeasureTheory Topology
open scoped InnerProductSpace

namespace GSpinGGP

universe u

namespace UnitaryInd

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (I : IwasawaDecomp G) (σ : UnitaryRep ↥I.P)

/-- **The seminorm of `Pre I σ` is a norm**: `∫_K ‖f(k)‖² dk = 0` for a continuous `f` forces
`f = 0` on `K` (Haar measure charges open sets), hence on `G = P K`. -/
theorem eq_zero_of_norm_eq_zero {f : Pre I σ} (h : ‖f‖ = 0) : f = 0 := by
  have hcn : Continuous fun k : ↥I.K => ‖toFun I σ f k‖ ^ 2 :=
    (((continuous_toFun I σ f).comp continuous_subtypeVal).norm).pow 2
  have hint : Integrable (fun k : ↥I.K => ‖toFun I σ f k‖ ^ 2) (Measure.haar : Measure ↥I.K) :=
    integrableOn_univ.1 (hcn.continuousOn.integrableOn_compact isCompact_univ)
  have h0 : ∫ k : ↥I.K, ‖toFun I σ f k‖ ^ 2 ∂(Measure.haar : Measure ↥I.K) = 0 := by
    rw [← norm_sq_eq, h, zero_pow two_ne_zero]
  have hae := (integral_eq_zero_iff_of_nonneg (fun k => by positivity) hint).1 h0
  have hK (k : ↥I.K) : toFun I σ f k = 0 := by
    have := congrFun ((hcn.ae_eq_iff_eq (μ := (Measure.haar : Measure ↥I.K))
      (continuous_const : Continuous fun _ : ↥I.K => (0 : ℝ))).1 hae) k
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨p, hp, k, hk, rfl⟩ := I.mul_eq x
  change toFun I σ f ((⟨p, hp⟩ : ↥I.P) * k) = 0
  rw [apply_mul_of_mem I σ (toFun_mem I σ f), hK ⟨k, hk⟩, map_zero, smul_zero]

/-- **Frobenius reciprocity for unitary induction when `δ_P = 1`**: an isometric `P`-map `j` from a
unitary representation `π` of `G` to `σ` gives an isometric `G`-map from `π` to `unitaryInd I σ`, a
multiple of `v ↦ (g ↦ j(π(g) v))`. -/
theorem exists_isometry_of_delta_eq_one [SecondCountableTopology G]
    [(Measure.haar : Measure G).IsMulRightInvariant] (hδ : ∀ p, I.delta p = 1)
    {π : UnitaryRep G} (j : π.H →ₗᵢ[ℂ] σ.H) (hj : ∀ (p : ↥I.P) v, j (π.ρ p v) = σ.ρ p (j v)) :
    ∃ S : π.H →ₗᵢ[ℂ] (unitaryInd I σ).H, ∀ g v, S (π.ρ g v) = (unitaryInd I σ).ρ g (S v) := by
  -- `S₀ v = (g ↦ j(π(g) v))`, with `‖S₀ v‖² = vol(K) ‖v‖²`
  let S₀ : π.H →ₗ[ℂ] Pre I σ :=
    { toFun := fun v => mkPre I σ (fun g => j (π.ρ g v))
        ⟨fun p g => by
            change j (π.ρ (p * g) v) = _
            rw [hδ, Real.sqrt_one, Complex.ofReal_one, one_smul, ← hj, map_mul]
            rfl,
          j.continuous.comp (π.strongCont v)⟩
      map_add' := fun v w => Subtype.ext (funext fun g => by
        change j (π.ρ g (v + w)) = j (π.ρ g v) + j (π.ρ g w)
        rw [map_add, map_add])
      map_smul' := fun c v => Subtype.ext (funext fun g => by
        change j (π.ρ g (c • v)) = c • j (π.ρ g v)
        rw [map_smul, map_smul]) }
  have hc : 0 < (Measure.haar : Measure ↥I.K).real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ ⟨1, trivial⟩)
      isCompact_univ.measure_lt_top.ne
  set c : ℝ := (Measure.haar : Measure ↥I.K).real Set.univ
  have hS₀ (v : π.H) : ‖S₀ v‖ = Real.sqrt c * ‖v‖ := by
    have h1 : ‖S₀ v‖ ^ 2 = c * ‖v‖ ^ 2 := by
      have h2 (k : ↥I.K) : ‖toFun I σ (S₀ v) k‖ ^ 2 = ‖v‖ ^ 2 :=
        congrArg (· ^ 2) ((j.norm_map _).trans (π.isUnitary.norm_map _ v))
      rw [norm_sq_eq, integral_congr_ae (.of_forall h2), integral_const, smul_eq_mul]
    rw [← Real.sqrt_sq (norm_nonneg (S₀ v)), h1, Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg v)]
  have hs := Real.sqrt_pos.2 hc
  refine ⟨⟨(((Real.sqrt c)⁻¹ : ℝ) : ℂ) •
    ((UniformSpace.Completion.toComplL : Pre I σ →L[ℂ] Hil I σ).toLinearMap ∘ₗ S₀), fun v => ?_⟩,
    fun g v => ?_⟩
  · change ‖(((Real.sqrt c)⁻¹ : ℝ) : ℂ) • ((S₀ v : Pre I σ) : Hil I σ)‖ = ‖v‖
    rw [norm_smul, UniformSpace.Completion.norm_coe, hS₀, Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.2 hs).le, inv_mul_cancel_left₀ hs.ne']
  · change (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • ((S₀ (π.ρ g v) : Pre I σ) : Hil I σ) =
      rho I σ g ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • ((S₀ v : Pre I σ) : Hil I σ))
    rw [map_smul, rho_coe]
    congr 2
    refine Subtype.ext (funext fun x => ?_)
    change j (π.ρ x (π.ρ g v)) = j (π.ρ (x * g) v)
    rw [map_mul]
    rfl

end UnitaryInd

namespace IwasawaDecomp

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] (I : IwasawaDecomp G)

/-- `δ_P = 1` if `P = G` and `G` is unimodular. -/
theorem delta_eq_one_of_P_eq_top [MeasurableSpace G] [BorelSpace G]
    [(Measure.haar : Measure G).IsMulRightInvariant] (hP : I.P = ⊤) (p : ↥I.P) :
    I.delta p = 1 := by
  let e : ↥I.P ≃ₜ* G := (subgroupEquivOfEqCME hP).trans Subgroup.topContinuousMulEquiv
  change (Measure.modularCharacter p : ℝ) = 1
  rw [← e.modularCharacter_apply p,
    Measure.modularCharacter_eq_one_of_isMulRightInvariant Measure.haar, one_apply,
    NNReal.coe_one]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `τ δ_P^{1/2}`: `p ↦ δ_P(p)^{1/2} τ(p)`. -/
def normTwist (τ : Representation ℂ ↥I.P V) : Representation ℂ ↥I.P V where
  toFun p := ((Real.sqrt (I.delta p) : ℝ) : ℂ) • τ p
  map_one' := by simp
  map_mul' p q := by
    rw [I.delta_mul, Real.sqrt_mul (I.delta_pos p).le, Complex.ofReal_mul, map_mul,
      smul_mul_smul_comm]

/-- **Normalized smooth induction** `Ind_P^G(τ δ_P^{1/2})`: the functions `f : G → V` with
`f(pg) = δ_P(p)^{1/2} τ(p) f(g)` and open stabilizer under right translation. -/
def smoothInd (τ : Representation ℂ ↥I.P V) :
    Representation ℂ G ↥((I.normTwist τ).coind I.P.subtype).smoothVectors.toSubmodule :=
  ((I.normTwist τ).coind I.P.subtype).smoothVectors.toRepresentation

/-- **Frobenius reciprocity for smooth induction when `δ_P = 1`**: an injective `P`-map `j` from a
smooth representation `π` of `G` to `τ` gives the injective `G`-map `v ↦ (g ↦ j(π(g) v))` from `π`
to the induced representation. -/
theorem exists_injective_smoothInd_of_delta_eq_one (hδ : ∀ p, I.delta p = 1)
    {W : Type*} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ G W} [π.IsSmooth]
    {τ : Representation ℂ ↥I.P V} (j : W →ₗ[ℂ] V) (hj : ∀ (p : ↥I.P) w, j (π p w) = τ p (j w))
    (hji : Function.Injective j) :
    ∃ f : π.IntertwiningMap (I.smoothInd τ), Function.Injective f := by
  let φ (w : W) : ↥(Representation.coindV I.P.subtype (I.normTwist τ)) :=
    ⟨fun g => j (π g w), fun p g => by
      change j (π (p * g) w) = ((Real.sqrt (I.delta p) : ℝ) : ℂ) • τ p (j (π g w))
      rw [hδ, Real.sqrt_one, Complex.ofReal_one, one_smul, ← hj, map_mul]
      rfl⟩
  have hφ (g : G) (w : W) : φ (π g w) = (I.normTwist τ).coind I.P.subtype g (φ w) :=
    Subtype.ext (funext fun x => by
      change j (π x (π g w)) = j (π (x * g) w)
      rw [map_mul]
      rfl)
  have hs (w : W) : φ w ∈ ((I.normTwist τ).coind I.P.subtype).smoothVectors :=
    Subgroup.isOpen_mono (fun k hk => Representation.mem_stabilizer.2 <|
      (hφ k w).symm.trans (congrArg φ (Representation.mem_stabilizer.1 hk)))
      (Representation.IsSmooth.isOpen_stabilizer (ρ := π) w)
  refine ⟨⟨{ toFun := fun w => ⟨φ w, hs w⟩
             map_add' := fun v w => Subtype.ext (Subtype.ext (funext fun g => by
              change j (π g (v + w)) = j (π g v) + j (π g w)
              rw [map_add, map_add]))
             map_smul' := fun c w => Subtype.ext (Subtype.ext (funext fun g => by
              change j (π g (c • w)) = c • j (π g w)
              rw [map_smul, map_smul])) },
    fun g => LinearMap.ext fun w => Subtype.ext (hφ g w)⟩, fun v w h => hji ?_⟩
  have h1 : j (π 1 v) = j (π 1 w) := congrFun (congrArg (fun f => f.val.val) h) 1
  rwa [map_one] at h1

/-! ### From smooth to unitary induction -/

section ToUnitary

variable {τ : Representation ℂ ↥I.P V} {σ : UnitaryRep ↥I.P}
  (j : V →ₗ[ℂ] σ.H) (hj : ∀ p v, j (τ p v) = σ.ρ p (j v))

/-- `f ↦ j ∘ f`, from smooth induced functions to continuous ones, for a `P`-map `j : τ → σ`. -/
def smoothIndToPre :
    ↥((I.normTwist τ).coind I.P.subtype).smoothVectors.toSubmodule →ₗ[ℂ] UnitaryInd.Pre I σ where
  toFun f := UnitaryInd.mkPre I σ (fun g => j (f.val.val g)) <| by
    refine ⟨fun p g => ?_, (isLocallyConstant_of_mul_right_invariant f.property
      fun g k hk => ?_).continuous⟩
    · rw [← hj, ← map_smul]
      exact congrArg j (f.val.property p g)
    · exact congrArg (fun φ : ↥(Representation.coindV I.P.subtype (I.normTwist τ)) => j (φ.val g))
        (Representation.mem_stabilizer.1 hk)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add j _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul j _ _)

theorem smoothIndToPre_smoothInd (g : G)
    (f : ↥((I.normTwist τ).coind I.P.subtype).smoothVectors.toSubmodule) :
    I.smoothIndToPre j hj (I.smoothInd τ g f) =
      UnitaryInd.rightTransLin I σ g (I.smoothIndToPre j hj f) := rfl

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [(Measure.haar : Measure G).IsMulRightInvariant]

/-- **The comparison map** `f ↦ j ∘ f` from `Ind_P^G(τ δ_P^{1/2})` to the smooth vectors of
`unitaryInd I σ`, for a `P`-map `j : τ → σ`. -/
def smoothIndToUnitaryInd : (I.smoothInd τ).IntertwiningMap (smoothRep (unitaryInd I σ)) :=
  have hcoe (g : G) (f : ↥((I.normTwist τ).coind I.P.subtype).smoothVectors.toSubmodule) :
      ((I.smoothIndToPre j hj (I.smoothInd τ g f) : UnitaryInd.Pre I σ) : UnitaryInd.Hil I σ) =
        UnitaryInd.rho I σ g (I.smoothIndToPre j hj f : UnitaryInd.Pre I σ) :=
    (UnitaryInd.rho_coe I σ g (I.smoothIndToPre j hj f)).symm
  ⟨((UniformSpace.Completion.toComplL : UnitaryInd.Pre I σ →L[ℂ] UnitaryInd.Hil I σ).toLinearMap ∘ₗ
      I.smoothIndToPre j hj).codRestrict (smoothVectors (unitaryInd I σ)) fun f =>
        (mem_smoothVectors_iff _).2
          ⟨((I.normTwist τ).coind I.P.subtype).stabilizer f.val, f.property, fun k hk =>
            (hcoe k f).symm.trans (congrArg
              (fun φ => ((I.smoothIndToPre j hj φ : UnitaryInd.Pre I σ) : UnitaryInd.Hil I σ))
              (Subtype.ext (Representation.mem_stabilizer.1 hk)))⟩,
    fun g => LinearMap.ext fun f => Subtype.ext (hcoe g f)⟩

theorem injective_smoothIndToUnitaryInd (hji : Function.Injective j) :
    Function.Injective (I.smoothIndToUnitaryInd j hj) := by
  change Function.Injective (I.smoothIndToUnitaryInd j hj).toLinearMap
  refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun f hf => ?_)
  have h1 : ((I.smoothIndToPre j hj f : UnitaryInd.Pre I σ) : UnitaryInd.Hil I σ) = 0 :=
    congrArg Subtype.val hf
  have h2 : I.smoothIndToPre j hj f = 0 := UnitaryInd.eq_zero_of_norm_eq_zero I σ <| by
    rw [← UniformSpace.Completion.norm_coe, h1, norm_zero]
  exact Subtype.ext <| Subtype.ext <| funext fun g =>
    hji ((congrFun (congrArg Subtype.val h2) g).trans (map_zero j).symm)

include hj in
/-- **Smooth induction maps injectively to unitary induction.**  Let `σ` be a unitary
representation of `P` and `j : τ → σ` an injective `P`-map from a representation on a complex
vector space.  Then `f ↦ j ∘ f` is an injective `G`-map from `Ind_P^G(τ δ_P^{1/2})` to the smooth
vectors of `unitaryInd I σ`. -/
theorem exists_injective_smoothInd_unitaryInd (hji : Function.Injective j) :
    ∃ f : (I.smoothInd τ).IntertwiningMap (smoothRep (unitaryInd I σ)), Function.Injective f :=
  ⟨I.smoothIndToUnitaryInd j hj, I.injective_smoothIndToUnitaryInd j hj hji⟩

end ToUnitary

end IwasawaDecomp

end GSpinGGP
