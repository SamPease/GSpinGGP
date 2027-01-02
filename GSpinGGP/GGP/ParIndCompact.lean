/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.Unramified
import GSpinGGP.Foundations.HilbertTrace
import GSpinGGP.Foundations.SquareIntegrable
import TauCeti.Algebra.Module.ZLattice.Quotient

/-!
# The compact picture of `i_P^G(σ_λ)`, and wave packets

Let `P` be a parabolic subgroup of `G(F)` with Levi subgroup `M`, `K` a compact subgroup with
`G(F) = P(F) K`, and `σ` a unitary representation of `M(F)`.  Restriction to `K` identifies the
spaces of all the `i_P^G(σ_λ)`, `λ ∈ i a*_M`, with one space of functions on `K`
(Beuzart-Plessis, Astérisque 418, §2.3, p. 45, and §2.6, p. 52: `End(π_λ)^∞ ≃ End(π_K)^∞`;
Waldspurger, *La formule de Plancherel pour les groupes p-adiques*, §VI.1, p. 296: "`L(ω ⊗ χ, P)`
s'identifie à `L_K(ω, P)` par restriction à `K`").  Here the common space is that of `i_P^G(σ)`:

* `ParIndData.twistEquiv L hL ν : i_P^G(σ) ≃ i_P^G(σ_{iν})` is the unitary map
  `f ↦ (g ↦ e^{i⟨ν, H_P(g)⟩} f(g))`; the two functions agree on `K` (`toFun_twistPre_of_mem_K`), so
  this is the identification by restriction to `K`.
* `ParIndData.twistConj L hL ν` transports an operator on `i_P^G(σ)` to `i_P^G(σ_{iν})`.  A family
  `ν ↦ T_ν ∈ End(i_P^G(σ_{iν}))` is thus the same as a function of `ν` with values in the fixed
  Banach space `End(i_P^G(σ))`, and its smoothness in `ν` makes sense.

This file also defines

* `ParIndData.leviRep`: the inducing representation, on `M(F)` instead of `P/U`;
* `ReducedLeviDatum.IsSquareIntegrable`: square-integrability modulo `A_M(F)`;
* `ParIndData.wavePacket L hL μ T`: the function
  `f_T(g) = ∫_{i a*_{M,F}} μ(ν) Trace(π_ν(g⁻¹) T_ν) dν`, with `π_ν = i_P^G(σ_{iν})`;
* `ParIndData.IsIntertwiningInvariant L hL T`: `T` commutes with the intertwining operators
  `π_ν → π_{ν'}`; such a `T` depends only on the class of `ν` (`IsIntertwiningInvariant.map_add`);
* `ParIndData.IsBiInvariantSection L hL K' T`: every `T_ν` is bi-invariant under `K'`; then so is
  `f_T` (`isBiInvariant_wavePacket`).

The torus `i a*_{M,F}` is a compact Hausdorff group (`ReducedLeviDatum.compactSpace_iaMF`,
`isClosed_dualLattice`).

**Three cases.**  The identification and its proof are the same over `ℝ` and `ℂ`; the file has the
binder `[PAdicField F]` because it is that of `GGP/Unramified.lean` and
`TraceFormula/Analytic.lean`, on which the statements depend.  By declaration:

* `twistEquiv`, `twistConj`, `leviRep`, `IsSquareIntegrable`, `IsIntertwiningInvariant`: unified,
  the same definitions make sense over the three fields;
* `wavePacket`, `compactSpace_iaMF`: non-archimedean; over `ℝ` and `ℂ` the integral is over `i a*_M`
  itself;
* `IsBiInvariantSection`: non-archimedean; it says that the `T_ν` lie in `End(π_ν)^∞` uniformly in
  `ν`.  Its real counterpart is the finiteness of the seminorms
  `sup_σ |||(D T)_σ|||_{u,v} N(σ)^k` of Beuzart-Plessis §2.6, p. 53, for `u, v ∈ U(𝔨)`.
-/

noncomputable section

open Topology MeasureTheory Module

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace ReducedLeviDatum

variable (L : d.ReducedLeviDatum)

/-! ## 1. The torus `i a*_{M,F}` -/

/-- `𝒜^∨_{M,F}` is closed in `a*_M`, being discrete. -/
instance isClosed_dualLattice : IsClosed (L.dualLattice : Set L.aMDual) :=
  have : DiscreteTopology ↥L.dualLattice := L.dualLattice_isLattice.1
  AddSubgroup.isClosed_of_discreteTopology

/-- **`i a*_{M,F} = i a*_M / i 𝒜^∨_{M,F}` is compact** (Beuzart-Plessis §1.1, p. 12): the
lattice has full rank. -/
instance compactSpace_iaMF : CompactSpace L.iaMF :=
  have : DiscreteTopology L.dualLattice := L.dualLattice_isLattice.1
  have : IsZLattice ℝ L.dualLattice.toIntSubmodule := ⟨L.dualLattice_isLattice.2⟩
  QuotientAddGroup.instCompactSpaceOfIsZLattice L.dualLattice

/-! ## 2. Square-integrable representations of `M(F)` -/

instance normal_AMF_subgroupOf : (L.AMF.subgroupOf L.M).Normal :=
  ⟨fun _ ha m => L.conj_mem_AMF m.property ha⟩

/-- **Square-integrable representations of the Levi subgroup `M(F)`** (`Π₂(M)`;
Beuzart-Plessis §2.2, p. 44; Waldspurger 2003, §III.1, p. 263): irreducible unitary, with matrix
coefficients square-integrable modulo `A_M(F)`, the split component of the centre of `M`. -/
def IsSquareIntegrable (ω : UnitaryRep ↥L.M) : Prop :=
  IsSquareIntegrableMod (L.AMF.subgroupOf L.M) ω

theorem isSquareIntegrable_congr {ω ω' : UnitaryRep ↥L.M} (h : ω.IsEquivalent ω') :
    L.IsSquareIntegrable ω ↔ L.IsSquareIntegrable ω' :=
  isSquareIntegrableMod_congr h

end ReducedLeviDatum

namespace ParIndData

variable (D : d.ParIndData)

/-- **The inducing representation as a representation of `M(F)`**: the pull-back of `σ` along
`M ≅ P/U`. -/
abbrev leviRep {M : Subgroup ↥d.G} (hL : d.IsLevi D.FW D.FV M) : UnitaryRep ↥M :=
  D.σ.comapCME hL.leviQuotContinuousMulEquiv

variable (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-! ## 3. The compact picture -/

/-- The function `g ↦ e^{i⟨ν, H_P(g)⟩}` on `G(F)`, where `H_P(m u k) = H_M(m)`. -/
def twistFun (ν : L.aMDual) (g : ↥d.G) : Circle :=
  Circle.exp (L.dualPair ν (L.hP hL D.K D.isCompact_K D.mul_eq g))

/-- `H_P` is continuous. -/
theorem continuous_hP : Continuous (L.hP hL D.K D.isCompact_K D.mul_eq) :=
  D.toIwasawaDecomp.continuous_extend
    (fun p q hq => L.HM_proj_mul_of_mem hL D.isCompact_K p q hq)
    (L.continuous_HM.comp hL.continuous_proj)

theorem continuous_twistFun (ν : L.aMDual) : Continuous (D.twistFun L hL ν) :=
  Circle.exp.continuous.comp <| continuous_finsetSum _ fun c _ =>
    continuous_const.mul ((continuous_apply c).comp (D.continuous_hP L hL))

/-- `e^{i⟨ν, H_P(p g)⟩} = χ_{iν}(proj p) e^{i⟨ν, H_P(g)⟩}` for `p ∈ P`. -/
theorem twistFun_mul (ν : L.aMDual) (p : ↥D.P) (g : ↥d.G) :
    D.twistFun L hL ν ((p : ↥d.G) * g) =
      L.unitaryUnramChar ν (hL.proj p) * D.twistFun L hL ν g := by
  rw [twistFun, L.hP_mul_left hL D.isCompact_K D.mul_eq p g, L.dualPair_add_right, Circle.exp_add]
  rfl

/-- `e^{i⟨ν, H_P(k)⟩} = 1` for `k ∈ K`. -/
theorem twistFun_of_mem_K (ν : L.aMDual) {k : ↥d.G} (hk : k ∈ D.K) :
    D.twistFun L hL ν k = 1 := by
  have h := L.hP_mul hL D.isCompact_K D.mul_eq 1 (d.whittU D.FW D.FV).one_mem hk
  rw [OneMemClass.coe_one, one_mul, one_mul, L.HM_one] at h
  rw [twistFun, h, L.dualPair_zero_right, Circle.exp_zero]

@[simp] theorem twistFun_zero (g : ↥d.G) : D.twistFun L hL 0 g = 1 := by simp [twistFun]

/-- Moving unitary scalars through a linear map: the identity behind the two lemmas below. -/
private theorem circle_smul_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : E →L[ℂ] E) (r : ℂ) (a c : Circle) (v : E) :
    (a * c) • r • S v = r • (a : ℂ) • S (c • v) := by
  simp only [Circle.smul_def, Circle.coe_mul, map_smul, smul_smul]
  congr 1
  ring

/-- Multiplication by `e^{i⟨ν, H_P⟩}` takes the space of `i_P^G(σ)` into that of
`i_P^G(σ_{iν})`. -/
private theorem twistFun_smul_mem_contSpace (ν : L.aMDual) {f : ↥d.G → D.σ.H}
    (hf : f ∈ D.contSpace) :
    (fun g => D.twistFun L hL ν g • f g) ∈ (D.unramTwist L hL ν).contSpace := by
  refine ⟨fun p g => ?_, (D.continuous_twistFun L hL ν).smul hf.2⟩
  have h := circle_smul_aux (D.σ.ρ (QuotientGroup.mk p))
    ((Real.sqrt (D.toIwasawaDecomp.delta p) : ℝ) : ℂ) (L.unitaryUnramChar ν (hL.proj p))
    (D.twistFun L hL ν g) (f g)
  rw [← D.twistFun_mul L hL ν p g] at h
  exact (congrArg (D.twistFun L hL ν ((p : ↥d.G) * g) • ·) (hf.1 p g)).trans h

/-- Multiplication by `e^{-i⟨ν, H_P⟩}` takes the space of `i_P^G(σ_{iν})` into that of
`i_P^G(σ)`. -/
private theorem twistFun_inv_smul_mem_contSpace (ν : L.aMDual) {f : ↥d.G → D.σ.H}
    (hf : f ∈ (D.unramTwist L hL ν).contSpace) :
    (fun g => (D.twistFun L hL ν g)⁻¹ • f g) ∈ D.contSpace := by
  refine ⟨fun p g => ?_, (D.continuous_twistFun L hL ν).inv.smul hf.2⟩
  have h := circle_smul_aux (D.σ.ρ (QuotientGroup.mk p))
    ((Real.sqrt (D.toIwasawaDecomp.delta p) : ℝ) : ℂ) (L.unitaryUnramChar ν (hL.proj p))
    (D.twistFun L hL ν g) ((D.twistFun L hL ν g)⁻¹ • f g)
  rw [← D.twistFun_mul L hL ν p g, smul_inv_smul] at h
  have h' : f ((p : ↥d.G) * g) = D.twistFun L hL ν ((p : ↥d.G) * g) •
      ((Real.sqrt (D.toIwasawaDecomp.delta p) : ℝ) : ℂ) •
        D.σ.ρ (QuotientGroup.mk p) ((D.twistFun L hL ν g)⁻¹ • f g) := (hf.1 p g).trans h.symm
  exact (congrArg ((D.twistFun L hL ν ((p : ↥d.G) * g))⁻¹ • ·) h').trans (inv_smul_smul _ _)

/-- **`f ↦ e^{i⟨ν, H_P⟩} f`** as a linear equivalence of the spaces of continuous induced
functions. -/
def twistPre (ν : L.aMDual) : D.Pre ≃ₗ[ℂ] (D.unramTwist L hL ν).Pre where
  toFun f := (⟨_, D.twistFun_smul_mem_contSpace L hL ν (D.toFun_mem f)⟩ :
    ↥(D.unramTwist L hL ν).contSpace)
  invFun f := (⟨_, D.twistFun_inv_smul_mem_contSpace L hL ν
    ((D.unramTwist L hL ν).toFun_mem f)⟩ : ↥D.contSpace)
  map_add' f₁ f₂ := Subtype.ext (funext fun g =>
    smul_add (D.twistFun L hL ν g) (D.toFun f₁ g) (D.toFun f₂ g))
  map_smul' c f := Subtype.ext (funext fun g =>
    smul_comm (D.twistFun L hL ν g) c (D.toFun f g))
  left_inv f := Subtype.ext (funext fun g => inv_smul_smul (D.twistFun L hL ν g) (D.toFun f g))
  right_inv f := Subtype.ext (funext fun g =>
    smul_inv_smul (D.twistFun L hL ν g) ((D.unramTwist L hL ν).toFun f g))

theorem toFun_twistPre (ν : L.aMDual) (f : D.Pre) (g : ↥d.G) :
    (D.unramTwist L hL ν).toFun (D.twistPre L hL ν f) g =
      D.twistFun L hL ν g • D.toFun f g := rfl

/-- **`twistPre` is the identification by restriction to `K`**: `f` and its image have the same
values on `K`. -/
theorem toFun_twistPre_of_mem_K (ν : L.aMDual) (f : D.Pre) {k : ↥d.G} (hk : k ∈ D.K) :
    (D.unramTwist L hL ν).toFun (D.twistPre L hL ν f) k = D.toFun f k := by
  rw [toFun_twistPre, twistFun_of_mem_K D L hL ν hk]
  exact one_smul Circle (D.toFun f k)

theorem norm_twistPre (ν : L.aMDual) (f : D.Pre) : ‖D.twistPre L hL ν f‖ = ‖f‖ := by
  rw [norm_def, norm_def]
  congr 2
  refine integral_congr_ae (.of_forall fun k => ?_)
  exact congrArg (fun v : D.σ.H => inner ℂ v v) (D.toFun_twistPre_of_mem_K L hL ν f k.property)

/-- **The compact picture**: the unitary map `i_P^G(σ) ≃ i_P^G(σ_{iν})` which on continuous
functions is `f ↦ e^{i⟨ν, H_P⟩} f` (`twistEquiv_coe`), that is, the identification by restriction to
`K` (`toFun_twistPre_of_mem_K`).  It is not `G(F)`-equivariant unless `σ_{iν} = σ`; it is
`K`-equivariant (`twistEquiv_ρ_of_mem_K`). -/
def twistEquiv (ν : L.aMDual) : (d.parInd D).H ≃ₗᵢ[ℂ] (d.parInd (D.unramTwist L hL ν)).H :=
  (D.twistPre L hL ν).extendOfIsometry
    (UniformSpace.Completion.toComplL : D.Pre →L[ℂ] D.Hil).toLinearMap
    (UniformSpace.Completion.toComplL :
      (D.unramTwist L hL ν).Pre →L[ℂ] (D.unramTwist L hL ν).Hil).toLinearMap
    UniformSpace.Completion.denseRange_coe UniformSpace.Completion.denseRange_coe
    (fun f => (UniformSpace.Completion.norm_coe _).trans
      ((D.norm_twistPre L hL ν f).trans (UniformSpace.Completion.norm_coe _).symm))

theorem twistEquiv_coe (ν : L.aMDual) (f : D.Pre) :
    D.twistEquiv L hL ν (f : D.Hil) =
      ((D.twistPre L hL ν f : (D.unramTwist L hL ν).Pre) : (D.unramTwist L hL ν).Hil) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

theorem twistEquiv_symm_coe (ν : L.aMDual) (f : (D.unramTwist L hL ν).Pre) :
    (D.twistEquiv L hL ν).symm (f : (D.unramTwist L hL ν).Hil) =
      (((D.twistPre L hL ν).symm f : D.Pre) : D.Hil) := by
  refine (D.twistEquiv L hL ν).symm_apply_eq.2 ?_
  exact ((D.twistEquiv_coe L hL ν _).trans
    (congrArg _ ((D.twistPre L hL ν).apply_symm_apply f))).symm

/-- On continuous functions, `f ↦ e^{i⟨ν, H_P⟩} f` commutes with right translation by `K`. -/
private theorem twistPre_rightTransLin (ν : L.aMDual) {k : ↥d.G} (hk : k ∈ D.K) (f : D.Pre) :
    D.twistPre L hL ν (D.rightTransLin k f) =
      (D.unramTwist L hL ν).rightTransLin k (D.twistPre L hL ν f) := by
  refine Subtype.ext (funext fun g => ?_)
  change D.twistFun L hL ν g • D.toFun f (g * k) = D.twistFun L hL ν (g * k) • D.toFun f (g * k)
  rw [twistFun, twistFun, L.hP_mul_right hL D.isCompact_K D.mul_eq g hk]

/-- Commutation with the actions of `g` and `g` may be checked on continuous induced functions. -/
theorem comm_rho_of_coe {D₁ D₂ : d.ParIndData} (U : (d.parInd D₁).H →L[ℂ] (d.parInd D₂).H)
    (g : ↥d.G)
    (h : ∀ f : D₁.Pre, U ((d.parInd D₁).ρ g (f : D₁.Hil)) = (d.parInd D₂).ρ g (U (f : D₁.Hil)))
    (v : (d.parInd D₁).H) :
    U ((d.parInd D₁).ρ g v) = (d.parInd D₂).ρ g (U v) := by
  induction v using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (U.continuous.comp ((d.parInd D₁).ρ g).continuous)
            (((d.parInd D₂).ρ g).continuous.comp U.continuous)
  | ih f => exact h f

/-- `H_P` is right `K`-invariant, so the compact picture is `K`-equivariant: in it, the action of
`K` does not depend on `ν`. -/
theorem twistEquiv_ρ_of_mem_K (ν : L.aMDual) {k : ↥d.G} (hk : k ∈ D.K) (v : (d.parInd D).H) :
    D.twistEquiv L hL ν ((d.parInd D).ρ k v) =
      (d.parInd (D.unramTwist L hL ν)).ρ k (D.twistEquiv L hL ν v) := by
  refine comm_rho_of_coe (D₂ := D.unramTwist L hL ν)
    (D.twistEquiv L hL ν).toContinuousLinearEquiv.toContinuousLinearMap k (fun f => ?_) v
  change D.twistEquiv L hL ν (D.rho k (f : D.Hil)) =
    (D.unramTwist L hL ν).rho k (D.twistEquiv L hL ν (f : D.Hil))
  rw [D.rho_coe, twistEquiv_coe, twistEquiv_coe, (D.unramTwist L hL ν).rho_coe,
    twistPre_rightTransLin D L hL ν hk]

/-- **Transport of operators to `i_P^G(σ_{iν})`** through the compact picture:
`T ↦ twistEquiv ∘ T ∘ twistEquiv⁻¹`. -/
def twistConj (ν : L.aMDual) (T : (d.parInd D).H →L[ℂ] (d.parInd D).H) :
    (d.parInd (D.unramTwist L hL ν)).H →L[ℂ] (d.parInd (D.unramTwist L hL ν)).H :=
  (D.twistEquiv L hL ν).toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
    (D.twistEquiv L hL ν).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem twistConj_apply (ν : L.aMDual) (T : (d.parInd D).H →L[ℂ] (d.parInd D).H)
    (v : (d.parInd (D.unramTwist L hL ν)).H) :
    D.twistConj L hL ν T v = D.twistEquiv L hL ν (T ((D.twistEquiv L hL ν).symm v)) := rfl

@[simp]
theorem twistConj_zero (ν : L.aMDual) : D.twistConj L hL ν 0 = 0 :=
  ContinuousLinearMap.ext fun _ => map_zero (D.twistEquiv L hL ν)

@[simp]
theorem twistConj_smul (ν : L.aMDual) (c : ℂ) (S : (d.parInd D).H →L[ℂ] (d.parInd D).H) :
    D.twistConj L hL ν (c • S) = c • D.twistConj L hL ν S :=
  ContinuousLinearMap.ext fun _ => by simp [twistConj_apply]

theorem twistConj_sum {ι : Type*} (s : Finset ι) (ν : L.aMDual)
    (S : ι → (d.parInd D).H →L[ℂ] (d.parInd D).H) :
    D.twistConj L hL ν (∑ i ∈ s, S i) = ∑ i ∈ s, D.twistConj L hL ν (S i) :=
  ContinuousLinearMap.ext fun _ => by simp [twistConj_apply, map_sum]

/-! ## 4. Wave packets -/

/-- **The wave packet** `f_T(g) = ∫_{i a*_{M,F}} μ(ν) Trace(π_ν(g⁻¹) T_ν) dν`, where
`π_ν = i_P^G(σ_{iν})` and `T_ν ∈ End(π_ν)` is given in the compact picture
(Beuzart-Plessis, Theorem 2.6.1(ii), p. 53, on one connected component of `𝒳_temp(G)`).
`dν` is a Haar measure of the compact group `i a*_{M,F}`.  The integrand is read off at the
representative `q.out` of a class `q`; in the uses it depends only on the class. -/
def wavePacket (μ : L.aMDual → ℝ) (T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H)
    (g : ↥d.G) : ℂ :=
  letI : MeasurableSpace L.iaMF := borel L.iaMF
  haveI : BorelSpace L.iaMF := ⟨rfl⟩
  ∫ q : L.iaMF, (μ q.out : ℂ) *
    hilbertTrace ((d.parInd (D.unramTwist L hL q.out)).ρ g⁻¹ ∘L D.twistConj L hL q.out (T q.out))
    ∂(Measure.addHaar : Measure L.iaMF)

/-- **`T` is a section of `ν ↦ End(π_ν)` invariant under intertwining operators**: for all `ν`,
`ν'` and every bounded `G(F)`-map `A : π_ν → π_{ν'}`, `A T_ν = T_{ν'} A`.  Equivalently, `T` comes
from a function on isomorphism classes of irreducible representations, extended to direct sums by
`T_{π₁ ⊕ ⋯ ⊕ π_k} = T_{π₁} ⊕ ⋯ ⊕ T_{π_k}` (Beuzart-Plessis §2.6, p. 52).  The operators
`T_ν = π_ν(f)` have this property.  For `ν' − ν ∈ 𝒜^∨_{M,F}` and `A = 1` it says that `T_ν` depends
only on the class of `ν` in `i a*_{M,F}`. -/
def IsIntertwiningInvariant (T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H) : Prop :=
  ∀ (ν ν' : L.aMDual) (A : (d.parInd (D.unramTwist L hL ν)).H →L[ℂ]
      (d.parInd (D.unramTwist L hL ν')).H),
    (∀ g v, A ((d.parInd (D.unramTwist L hL ν)).ρ g v) =
      (d.parInd (D.unramTwist L hL ν')).ρ g (A v)) →
    A ∘L D.twistConj L hL ν (T ν) = D.twistConj L hL ν' (T ν') ∘L A

/-- **`T_ν` is bi-invariant under `K'`** for every `ν`: `π_ν(k) T_ν = T_ν = T_ν π_ν(k)` for
`k ∈ K'`. -/
def IsBiInvariantSection (K' : Subgroup ↥d.G)
    (T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H) : Prop :=
  ∀ ν, ∀ k ∈ K',
    (d.parInd (D.unramTwist L hL ν)).ρ k ∘L D.twistConj L hL ν (T ν) = D.twistConj L hL ν (T ν) ∧
    D.twistConj L hL ν (T ν) ∘L (d.parInd (D.unramTwist L hL ν)).ρ k = D.twistConj L hL ν (T ν)

variable {D L hL} {T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}

/-- For `γ ∈ 𝒜^∨_{M,F}` the functions `e^{i⟨ν, H_P⟩}` of `ν` and `ν + γ` are equal. -/
theorem twistFun_add_of_mem {γ : L.aMDual} (hγ : γ ∈ L.dualLattice) (ν : L.aMDual) (g : ↥d.G) :
    D.twistFun L hL (ν + γ) g = D.twistFun L hL ν g := by
  obtain ⟨p, hp, k, hk, rfl⟩ := D.mul_eq g
  have h : L.unitaryUnramChar (ν + γ) = L.unitaryUnramChar ν :=
    (L.unitaryUnramChar_eq_iff _ _).2 (by rwa [add_sub_cancel_left])
  rw [D.twistFun_mul L hL _ ⟨p, hp⟩, D.twistFun_mul L hL _ ⟨p, hp⟩, h,
    twistFun_of_mem_K D L hL _ hk, twistFun_of_mem_K D L hL _ hk]

/-- For `γ ∈ 𝒜^∨_{M,F}`, the identity map from the functions of `i_P^G(σ_{iν})` to those of
`i_P^G(σ_{i(ν+γ)})` commutes with right translation. -/
private theorem twistPre_add_symm {γ : L.aMDual} (hγ : γ ∈ L.dualLattice) (ν : L.aMDual)
    (g : ↥d.G) (f : (D.unramTwist L hL ν).Pre) :
    D.twistPre L hL (ν + γ) ((D.twistPre L hL ν).symm ((D.unramTwist L hL ν).rightTransLin g f)) =
      (D.unramTwist L hL (ν + γ)).rightTransLin g
        (D.twistPre L hL (ν + γ) ((D.twistPre L hL ν).symm f)) := by
  obtain ⟨f, rfl⟩ := (D.twistPre L hL ν).surjective f
  obtain ⟨f', hf'⟩ := (D.twistPre L hL ν).surjective
    ((D.unramTwist L hL ν).rightTransLin g (D.twistPre L hL ν f))
  rw [← hf', LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  refine Subtype.ext (funext fun x => ?_)
  -- both sides are `e^{i⟨ν, H_P(x g)⟩} f(x g)`
  have h : D.twistFun L hL ν x • D.toFun f' x =
      D.twistFun L hL ν (x * g) • D.toFun f (x * g) :=
    congrArg (fun φ => (D.unramTwist L hL ν).toFun φ x) hf'
  change D.twistFun L hL (ν + γ) x • D.toFun f' x =
    D.twistFun L hL (ν + γ) (x * g) • D.toFun f (x * g)
  rw [twistFun_add_of_mem hγ, twistFun_add_of_mem hγ, h]

/-- For `γ ∈ 𝒜^∨_{M,F}`, `π_ν = π_{ν+γ}`, and the identity map between them (written as
`twistEquiv (ν + γ) ∘ twistEquiv(ν)⁻¹`) is equivariant. -/
theorem twistEquiv_add_symm_ρ {γ : L.aMDual} (hγ : γ ∈ L.dualLattice) (ν : L.aMDual) (g : ↥d.G)
    (v : (d.parInd (D.unramTwist L hL ν)).H) :
    D.twistEquiv L hL (ν + γ) ((D.twistEquiv L hL ν).symm
      ((d.parInd (D.unramTwist L hL ν)).ρ g v)) =
    (d.parInd (D.unramTwist L hL (ν + γ))).ρ g
      (D.twistEquiv L hL (ν + γ) ((D.twistEquiv L hL ν).symm v)) := by
  refine comm_rho_of_coe (D₁ := D.unramTwist L hL ν) (D₂ := D.unramTwist L hL (ν + γ))
    ((D.twistEquiv L hL (ν + γ)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (D.twistEquiv L hL ν).symm.toContinuousLinearEquiv.toContinuousLinearMap) g (fun f => ?_) v
  change D.twistEquiv L hL (ν + γ) ((D.twistEquiv L hL ν).symm ((D.unramTwist L hL ν).rho g
      (f : (D.unramTwist L hL ν).Hil))) = (D.unramTwist L hL (ν + γ)).rho g
      (D.twistEquiv L hL (ν + γ) ((D.twistEquiv L hL ν).symm (f : (D.unramTwist L hL ν).Hil)))
  rw [(D.unramTwist L hL ν).rho_coe, twistEquiv_symm_coe, twistEquiv_symm_coe, twistEquiv_coe,
    twistEquiv_coe, (D.unramTwist L hL (ν + γ)).rho_coe, twistPre_add_symm hγ]

/-- For `γ ∈ 𝒜^∨_{M,F}`, `π_ν` and `π_{ν + γ}` are unitarily equivalent. -/
theorem isEquivalent_unramTwist_add_dualLattice {γ : L.aMDual} (hγ : γ ∈ L.dualLattice)
    (ν : L.aMDual) :
    (d.parInd (D.unramTwist L hL ν)).IsEquivalent (d.parInd (D.unramTwist L hL (ν + γ))) :=
  ⟨(D.twistEquiv L hL ν).symm.trans (D.twistEquiv L hL (ν + γ)), twistEquiv_add_symm_ρ hγ ν⟩

/-- **An intertwining-invariant section depends only on the class of `ν` in `i a*_{M,F}`.** -/
theorem IsIntertwiningInvariant.map_add (hT : D.IsIntertwiningInvariant L hL T) {γ : L.aMDual}
    (hγ : γ ∈ L.dualLattice) (ν : L.aMDual) : T (ν + γ) = T ν := by
  have h := hT ν (ν + γ)
    ((D.twistEquiv L hL (ν + γ)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (D.twistEquiv L hL ν).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (twistEquiv_add_symm_ρ hγ ν)
  ext v
  have h1 := congrArg (fun S => S (D.twistEquiv L hL ν v)) h
  change D.twistEquiv L hL (ν + γ) ((D.twistEquiv L hL ν).symm (D.twistEquiv L hL ν
      (T ν ((D.twistEquiv L hL ν).symm (D.twistEquiv L hL ν v))))) =
    D.twistEquiv L hL (ν + γ) (T (ν + γ) ((D.twistEquiv L hL (ν + γ)).symm
      (D.twistEquiv L hL (ν + γ) ((D.twistEquiv L hL ν).symm (D.twistEquiv L hL ν v))))) at h1
  simp only [LinearIsometryEquiv.symm_apply_apply] at h1
  exact ((D.twistEquiv L hL (ν + γ)).injective h1).symm

/-- **`f_T` is bi-invariant under `K'` when `T` is.** -/
theorem isBiInvariant_wavePacket {μ : L.aMDual → ℝ} {K' : Subgroup ↥d.G}
    (hT : D.IsBiInvariantSection L hL K' T) : IsBiInvariant K' (D.wavePacket L hL μ T) := by
  intro k hk g
  let _ : MeasurableSpace L.iaMF := borel L.iaMF
  have _ : BorelSpace L.iaMF := ⟨rfl⟩
  constructor <;>
    refine integral_congr_ae (.of_forall fun q => ?_) <;>
    refine congrArg (((μ q.out : ℝ) : ℂ) * ·) ?_ <;>
    set π := d.parInd (D.unramTwist L hL q.out) <;>
    set S := D.twistConj L hL q.out (T q.out)
  · -- `π((k g)⁻¹) T = π(g⁻¹) π(k⁻¹) T = π(g⁻¹) T`
    have h : π.ρ k⁻¹ ∘L S = S := (hT q.out _ (K'.inv_mem hk)).1
    have h2 : π.ρ (k * g)⁻¹ ∘L S = π.ρ g⁻¹ ∘L (π.ρ k⁻¹ ∘L S) := by
      rw [mul_inv_rev, map_mul]; rfl
    rw [h2, h]
  · -- `Trace(π((g k)⁻¹) T) = Trace(π(k⁻¹) π(g⁻¹) T) = Trace(π(g⁻¹) T π(k⁻¹))`
    have h : S ∘L π.ρ k⁻¹ = S := (hT q.out _ (K'.inv_mem hk)).2
    have h2 : π.ρ (g * k)⁻¹ ∘L S = π.ρ k⁻¹ ∘L (π.ρ g⁻¹ ∘L S) := by
      rw [mul_inv_rev, map_mul]; rfl
    rw [h2, ← hilbertTrace_comp_monoidHom, ContinuousLinearMap.comp_assoc, h]

end ParIndData

end GGPData

end GSpinGGP
