/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CompactApprox
import GSpinGGP.HarmonicAnalysis.UnitaryInd
import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# Induction in stages for normalized unitary induction

Let `G` be a locally compact, Hausdorff, second-countable, unimodular topological group with an
Iwasawa decomposition `I : IwasawaDecomp G` (`G = P K`), a closed subgroup `Q ≥ P`, a closed
normal subgroup `U ≤ P` of `Q`, and an open quotient homomorphism `π : Q →* M` onto a unimodular
group `M` with kernel `U`.

## Main definitions and results

* `IwasawaDecomp.of_le`: coarsening `G = P K` to `G = Q K`.
* `IwasawaDecomp.quotientDecomp`: induced decomposition `M = (P/U) · π(K ∩ Q)`.
* `IwasawaDecomp.delta_eq_mul_of_isOpenQuotientMap`: `δ_P(p) = δ_{P/U}(π p) · δ_Q(p)`.
* `unitaryInd_stages`, `unitaryInd_stages_of_iwasawaDecomp`: **induction in stages**, a unitary
  equivalence `unitaryInd I (σ ∘ π|_P) ≃ unitaryInd IQ ((unitaryInd IM σ) ∘ π)` (Beuzart-Plessis,
  Astérisque 418, §2.4 (2.4.5), p. 49, and §7.4, p. 180).
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped InnerProductSpace NNReal ENNReal Pointwise

namespace GSpinGGP

universe u

variable {G M : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Coarsen an Iwasawa decomposition `G = P K` to `G = Q K` for a closed `Q ≥ P`. -/
abbrev IwasawaDecomp.of_le {G : Type*} [Group G] [TopologicalSpace G] (I : IwasawaDecomp G)
    {Q : Subgroup G} (hQc : IsClosed (Q : Set G)) (hPQ : I.P ≤ Q) : IwasawaDecomp G where
  P := Q
  K := I.K
  isClosed_P := hQc
  isCompact_K := I.isCompact_K
  mul_eq g := let ⟨p, hp, k, hk, h⟩ := I.mul_eq g; ⟨p, hPQ hp, k, hk, h⟩

/-- The induced Iwasawa decomposition `M = (P/U) · (π(K ∩ Q))` on the quotient `M = Q / U`. -/
def IwasawaDecomp.quotientDecomp (I : IwasawaDecomp G) {Q U : Subgroup G}
    (hQc : IsClosed (Q : Set G)) (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U) :
    IwasawaDecomp M where
  P := (I.P.subgroupOf Q).map π
  K := (I.K.subgroupOf Q).map π
  isClosed_P := isClosed_map_of_ker_le I.isClosed_P hUP hπ hker
  isCompact_K := by
    rw [Subgroup.coe_map]
    exact (hQc.isClosedEmbedding_subtypeVal.isCompact_preimage I.isCompact_K).image hπ.continuous
  mul_eq m := by
    obtain ⟨q, rfl⟩ := hπ.surjective m
    obtain ⟨p, hp, k, hk, hq⟩ := I.mul_eq q
    have hkQ : k ∈ Q := by
      have := Q.mul_mem (Q.inv_mem (hPQ hp)) q.property
      rwa [hq, inv_mul_cancel_left] at this
    refine ⟨π ⟨p, hPQ hp⟩, ⟨⟨p, hPQ hp⟩, hp, rfl⟩, π ⟨k, hkQ⟩, ⟨⟨k, hkQ⟩, hk, rfl⟩, ?_⟩
    rw [← map_mul]; congr 1; exact Subtype.ext hq

omit [SecondCountableTopology G] [T2Space M] [SecondCountableTopology M] in
/-- **Two-step modular character formula for an open quotient onto a unimodular group**:
for closed `U ≤ P ≤ Q` with `U ◁ Q` and an open quotient homomorphism `π : Q → M` onto a
unimodular group `M` with kernel `U`, `δ_P(p) = δ_{P/U}(π p) · δ_Q(p)` for every `p ∈ P`. -/
theorem IwasawaDecomp.delta_eq_mul_of_isOpenQuotientMap (I : IwasawaDecomp G)
    {Q U : Subgroup G} (hQc : IsClosed (Q : Set G)) (hUc : IsClosed (U : Set G))
    (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U)
    [(Measure.haar : Measure M).IsMulRightInvariant] (p : ↥I.P) :
    let IQ := I.of_le hQc hPQ
    let IM := I.quotientDecomp hQc hPQ hUP hπ hker
    let πP : ↥I.P →* ↥IM.P :=
      (π.comp (Subgroup.inclusion hPQ)).codRestrict _ fun x =>
        ⟨⟨x, hPQ x.property⟩, x.property, rfl⟩
    I.delta p = IM.delta (πP p) * IQ.delta ⟨p, hPQ p.property⟩ := by
  intro IQ IM πP
  have : LocallyCompactSpace ↥U := hUc.locallyCompactSpace
  have : LocallyCompactSpace ↥Q := hQc.locallyCompactSpace
  have : LocallyCompactSpace ↥((I.P.subgroupOf Q).map π) := IM.isClosed_P.locallyCompactSpace
  have hnorm : (p : G) ∈ Subgroup.normalizer (U : Set G) := fun u => by
    have hconj : ∀ {x : ↥Q} {y : G}, y ∈ U → (x : G) * y * (x : G)⁻¹ ∈ U := fun {x y} hy => by
      have hyQ : y ∈ Q := hPQ (hUP hy)
      have := (hker (x * ⟨y, hyQ⟩ * x⁻¹)).1 (by
        rw [map_mul, map_mul, map_inv, (hker ⟨y, hyQ⟩).2 hy, mul_one, mul_inv_cancel])
      simpa using this
    exact ⟨fun hu => hconj (x := ⟨p, hPQ p.property⟩) hu,
      fun hu => by simpa [mul_assoc] using hconj (x := ⟨p, hPQ p.property⟩⁻¹) hu⟩
  let α : ↥U ≃ₜ* ↥U := U.normalizerConj ⟨p, hnorm⟩
  have hα : ∀ a : ↥U, (α a : G) = (p : G) * a * (p : G)⁻¹ :=
    fun a => Subgroup.coe_normalizerConj_apply U ⟨p, hnorm⟩ a
  have hQ := TopologicalGroup.IsSES.modularCharacter_eq_mul_mulEquivHaarChar_of_le
    hUc (hUP.trans hPQ) hπ hker ⟨p, hPQ p.property⟩ α hα
  have hM1 : Measure.modularCharacter (π ⟨p, hPQ p.property⟩) = 1 :=
    DFunLike.congr_fun
      (Measure.modularCharacter_eq_one_of_isMulRightInvariant (Measure.haar : Measure M)) _
  rw [hM1, one_mul] at hQ
  have hP := TopologicalGroup.IsSES.modularCharacter_eq_mul_mulEquivHaarChar_of_le
    hUc hUP (isOpenQuotientMap_restrict_of_ker_le hPQ hUP hπ hker)
    (fun x => Subtype.ext_iff.trans (hker ⟨x, hPQ x.property⟩)) p α hα
  rw [← hQ] at hP
  unfold IwasawaDecomp.delta
  exact_mod_cast congrArg NNReal.toReal hP

/-! ## Private setup and stages construction -/

section StagesProof

variable [(Measure.haar : Measure G).IsMulRightInvariant]
  [(Measure.haar : Measure M).IsMulRightInvariant]

/-- Bundled hypotheses for the stages construction. -/
private structure StagesData (G M : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] where
  I : IwasawaDecomp G
  Q : Subgroup G
  U : Subgroup G
  hQc : IsClosed (Q : Set G)
  hUc : IsClosed (U : Set G)
  hPQ : I.P ≤ Q
  hUP : U ≤ I.P
  π : ↥Q →* M
  hπ : IsOpenQuotientMap π
  hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U

namespace StagesData

local instance {S : StagesData G M} : LocallyCompactSpace ↥S.Q := S.hQc.locallyCompactSpace

variable (S : StagesData G M)

abbrev IQ : IwasawaDecomp G := S.I.of_le S.hQc S.hPQ
abbrev IM : IwasawaDecomp M := S.I.quotientDecomp S.hQc S.hPQ S.hUP S.hπ S.hker

abbrev πP : ↥S.I.P →* ↥S.IM.P :=
  (S.π.comp (Subgroup.inclusion S.hPQ)).codRestrict _ fun x =>
    ⟨⟨x, S.hPQ x.property⟩, x.property, rfl⟩

omit [(Measure.haar : Measure G).IsMulRightInvariant]
  [(Measure.haar : Measure M).IsMulRightInvariant] in
theorem continuous_πP : Continuous S.πP :=
  (S.hπ.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _

abbrev σP (σ : UnitaryRep ↥S.IM.P) : UnitaryRep ↥S.I.P :=
  σ.comap S.πP S.continuous_πP

abbrev τ (σ : UnitaryRep ↥S.IM.P) : UnitaryRep M := unitaryInd S.IM σ

abbrev τQ (σ : UnitaryRep ↥S.IM.P) : UnitaryRep ↥S.IQ.P :=
  (S.τ σ).comap S.π S.hπ.continuous

/-- Coercion `Pre IM σ → (S.τ σ).H`, keeping the codomain syntactically `(S.τ σ).H`. -/
def coeH (σ : UnitaryRep ↥S.IM.P) (u : UnitaryInd.Pre S.IM σ) : (S.τ σ).H :=
  (u : UnitaryInd.Hil S.IM σ)

abbrev KQ : Subgroup ↥S.Q := S.I.K.subgroupOf S.Q

omit [(Measure.haar : Measure G).IsMulRightInvariant]
  [(Measure.haar : Measure M).IsMulRightInvariant] in
theorem isCompact_KQ : IsCompact (S.KQ : Set ↥S.Q) :=
  S.hQc.isClosedEmbedding_subtypeVal.isCompact_preimage S.I.isCompact_K

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
theorem delta_eq (p : ↥S.I.P) :
    S.I.delta p = S.IM.delta (S.πP p) * S.IQ.delta ⟨p, S.hPQ p.property⟩ :=
  S.I.delta_eq_mul_of_isOpenQuotientMap S.hQc S.hUc S.hPQ S.hUP S.hπ S.hker p

omit [(Measure.haar : Measure G).IsMulRightInvariant]
  [(Measure.haar : Measure M).IsMulRightInvariant] in
/-- Shared compact-support and integrability lemma for `q ↦ (α (q g) * √δ_Q q) • v q`. -/
theorem integrable_alpha_sqrt_delta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : G → ℂ} (hαc : Continuous α) (hαs : HasCompactSupport α) (g : G)
    {v : ↥S.IQ.P → E} (hvc : Continuous v) :
    Integrable (fun q : ↥S.IQ.P =>
        (α ((q : G) * g) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) • v q)
      (Measure.haar : Measure ↥S.IQ.P) :=
  (((hαc.comp (continuous_subtypeVal.mul continuous_const)).mul
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp S.IQ.continuous_delta))).smul
    hvc).integrable_of_hasCompactSupport
    (((hαs.comp_homeomorph (Homeomorph.mulRight g)).comp_isClosedEmbedding
      S.hQc.isClosedEmbedding_subtypeVal).mul_right.smul_right)

/-! ### Fibre map `stagesFibre` and `stagesMap` -/

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
/-- Descent identity for `stagesFibre`: if `π q₁ = π q₂`, then
`δ_Q(q₁)^{-1/2} • f(q₁ g) = δ_Q(q₂)^{-1/2} • f(q₂ g)`. -/
theorem fibre_desc (σ : UnitaryRep ↥S.IM.P) (f : UnitaryInd.Pre S.I (S.σP σ)) (g : G)
    {q₁ q₂ : ↥S.IQ.P} (h12 : S.π q₁ = S.π q₂) :
    (((Real.sqrt (S.IQ.delta q₁))⁻¹ : ℝ) : ℂ) • UnitaryInd.toFun S.I (S.σP σ) f ((q₁ : G) * g) =
      (((Real.sqrt (S.IQ.delta q₂))⁻¹ : ℝ) : ℂ) •
        UnitaryInd.toFun S.I (S.σP σ) f ((q₂ : G) * g) := by
  have hu : ((q₁ * q₂⁻¹ : ↥S.IQ.P) : G) ∈ S.U :=
    (S.hker _).1 (by rw [map_mul, map_inv, h12, mul_inv_cancel])
  let u : ↥S.I.P := ⟨(q₁ * q₂⁻¹ : ↥S.IQ.P), S.hUP hu⟩
  have hπPu : S.πP u = 1 := Subtype.ext ((S.hker ⟨u, S.hPQ u.property⟩).2 hu)
  have hδu : S.I.delta u = S.IQ.delta ⟨u, S.hPQ u.property⟩ := by
    have := S.delta_eq u; rw [hπPu, S.IM.delta_one, one_mul] at this; exact this
  have hq1 : (q₁ : G) = (u : G) * (q₂ : G) := by simp [u]
  have hq1' : q₁ = (⟨u, S.hPQ u.property⟩ : ↥S.IQ.P) * q₂ := Subtype.ext hq1
  rw [hq1, mul_assoc, UnitaryInd.apply_mul_of_mem S.I (S.σP σ) (UnitaryInd.toFun_mem _ _ f), hq1',
    S.IQ.delta_mul, Real.sqrt_mul (S.IQ.delta_pos _).le, mul_inv, Complex.ofReal_mul, hδu]
  change ((((Real.sqrt (S.IQ.delta ⟨u, S.hPQ u.property⟩))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (S.IQ.delta q₂))⁻¹ : ℝ) : ℂ)) •
    ((Real.sqrt (S.IQ.delta ⟨u, S.hPQ u.property⟩) : ℝ) : ℂ) • σ.ρ (S.πP u) _ = _
  rw [hπPu, map_one]
  change _ • _ • UnitaryInd.toFun S.I (S.σP σ) f _ = _
  have hpos_u : Real.sqrt (S.IQ.delta (⟨u, S.hPQ u.property⟩ : ↥S.IQ.P)) ≠ 0 :=
    (Real.sqrt_pos.2 (S.IQ.delta_pos _)).ne'
  rw [smul_smul, mul_assoc, mul_comm (((Real.sqrt (S.IQ.delta q₂))⁻¹ : ℝ) : ℂ), ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hpos_u, Complex.ofReal_one, one_mul]

/-- The raw fibre function `m ↦ δ_Q(q)^{-1/2} • f(q g)` for `π q = m`. -/
def rawFibre (σ : UnitaryRep ↥S.IM.P) (f : UnitaryInd.Pre S.I (S.σP σ)) (g : G) (m : M) : σ.H :=
  let q : ↥S.IQ.P := Function.surjInv S.hπ.surjective m
  (((Real.sqrt (S.IQ.delta q))⁻¹ : ℝ) : ℂ) • UnitaryInd.toFun S.I (S.σP σ) f ((q : G) * g)

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
theorem rawFibre_apply (σ : UnitaryRep ↥S.IM.P) (f : UnitaryInd.Pre S.I (S.σP σ)) (g : G)
    (q : ↥S.IQ.P) :
    S.rawFibre σ f g (S.π q) =
      (((Real.sqrt (S.IQ.delta q))⁻¹ : ℝ) : ℂ) • UnitaryInd.toFun S.I (S.σP σ) f ((q : G) * g) :=
  S.fibre_desc σ f g (Function.surjInv_eq S.hπ.surjective (S.π q))

/-- The fibre function `ψ_f(g) ∈ Pre IM σ` defined by `ψ_f(g)(π q) = δ_Q(q)^{-1/2} f(q g)`. -/
def fibre (σ : UnitaryRep ↥S.IM.P) (f : UnitaryInd.Pre S.I (S.σP σ)) (g : G) :
    UnitaryInd.Pre S.IM σ :=
  UnitaryInd.mkPre S.IM σ (S.rawFibre σ f g) ⟨fun pm m => by
    obtain ⟨q₀, hq₀, hq₀m⟩ := pm.property
    let p : ↥S.I.P := ⟨q₀, hq₀⟩
    have hp : S.πP p = pm := Subtype.ext hq₀m
    obtain ⟨q, rfl⟩ := S.hπ.surjective m
    have hmul : ((S.πP p : M) * S.π q) = S.π ((⟨p, S.hPQ p.property⟩ : ↥S.IQ.P) * q) :=
      (map_mul S.π _ _).symm
    rw [← hp, hmul, S.rawFibre_apply, S.rawFibre_apply, Subgroup.coe_mul, mul_assoc,
      S.IQ.delta_mul, Real.sqrt_mul (S.IQ.delta_pos _).le, mul_inv]
    dsimp only
    rw [UnitaryInd.apply_mul_of_mem S.I (S.σP σ) (UnitaryInd.toFun_mem _ _ f), S.delta_eq p,
      Real.sqrt_mul (S.IM.delta_pos _).le, map_smul, smul_smul, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 2
    have hpos : Real.sqrt (S.IQ.delta (⟨p, S.hPQ p.property⟩ : ↥S.IQ.P)) ≠ 0 :=
      (Real.sqrt_pos.2 (S.IQ.delta_pos _)).ne'
    have hpos_q : Real.sqrt (S.IQ.delta (q : ↥S.IQ.P)) ≠ 0 :=
      (Real.sqrt_pos.2 (S.IQ.delta_pos _)).ne'
    change (Real.sqrt (S.IQ.delta (⟨p, S.hPQ p.property⟩ : ↥S.IQ.P)))⁻¹ *
        (Real.sqrt (S.IQ.delta (q : ↥S.IQ.P)))⁻¹ *
        (Real.sqrt (S.IM.delta (S.πP p)) *
          Real.sqrt (S.IQ.delta (⟨p, S.hPQ p.property⟩ : ↥S.IQ.P))) =
      Real.sqrt (S.IM.delta (S.πP p)) * (Real.sqrt (S.IQ.delta (q : ↥S.IQ.P)))⁻¹
    field_simp,
  S.hπ.isQuotientMap.continuous_iff.2 ((continuous_congr fun q => (S.rawFibre_apply σ f g q).symm).1
    ((Complex.continuous_ofReal.comp
      ((Real.continuous_sqrt.comp S.IQ.continuous_delta).inv₀
        fun q => (Real.sqrt_pos.2 (S.IQ.delta_pos q)).ne')).smul
      ((UnitaryInd.continuous_toFun S.I (S.σP σ) f).comp
        (continuous_subtypeVal.mul continuous_const))))⟩

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
theorem fibre_apply (σ : UnitaryRep ↥S.IM.P) (f : UnitaryInd.Pre S.I (S.σP σ)) (g : G)
    (q : ↥S.IQ.P) :
    UnitaryInd.toFun S.IM σ (S.fibre σ f g) (S.π q) =
      (((Real.sqrt (S.IQ.delta q))⁻¹ : ℝ) : ℂ) • UnitaryInd.toFun S.I (S.σP σ) f ((q : G) * g) :=
  S.rawFibre_apply σ f g q

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
/-- `g ↦ (fibre f g : Hil IM σ)` is continuous. -/
theorem continuous_fibre (σ : UnitaryRep ↥S.IM.P) (f : UnitaryInd.Pre S.I (S.σP σ)) :
    Continuous fun g : G => (S.fibre σ f g : UnitaryInd.Hil S.IM σ) := by
  refine continuous_iff_continuousAt.2 fun g₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  set C : ℝ := Real.sqrt ((Measure.haar : Measure ↥S.IM.K).real Set.univ)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  set δ : ℝ := ε / (C + 1)
  have hδp : 0 < δ := div_pos hε (by linarith)
  have hδC : δ * C < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  have hKsub : IsCompact ((Subtype.val : ↥S.Q → G) '' (S.KQ : Set ↥S.Q)) :=
    S.isCompact_KQ.image continuous_subtypeVal
  filter_upwards [UnitaryInd.eventually_forall_mem_K_norm_sub_lt hKsub
    (UnitaryInd.continuous_toFun S.I (S.σP σ) f) g₀ hδp] with g hg
  rw [dist_eq_norm, ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
  refine (UnitaryInd.norm_le_of_forall_mem_K S.IM σ (f := S.fibre σ f g - S.fibre σ f g₀) hδp.le
    fun kM => ?_).trans_lt hδC
  obtain ⟨k, hk, hkm⟩ := kM.property
  change ‖UnitaryInd.toFun S.IM σ (S.fibre σ f g) kM -
    UnitaryInd.toFun S.IM σ (S.fibre σ f g₀) kM‖ ≤ δ
  rw [← hkm, S.fibre_apply, S.fibre_apply, S.IQ.delta_eq_one_of_mem k hk, Real.sqrt_one, inv_one,
    Complex.ofReal_one, one_smul, one_smul]
  exact (hg k ⟨k, hk, rfl⟩).le

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
/-- `Q`-equivariance of `g ↦ (fibre f g : Hil IM σ)`. -/
theorem fibre_mul_left (σ : UnitaryRep ↥S.IM.P) (f : UnitaryInd.Pre S.I (S.σP σ))
    (q₀ : ↥S.IQ.P) (g : G) :
    (S.fibre σ f ((q₀ : G) * g) : UnitaryInd.Hil S.IM σ) =
      ((Real.sqrt (S.IQ.delta q₀) : ℝ) : ℂ) •
        (S.τQ σ).ρ q₀ (S.fibre σ f g : UnitaryInd.Hil S.IM σ) := by
  change (S.fibre σ f ((q₀ : G) * g) : UnitaryInd.Hil S.IM σ) =
    ((Real.sqrt (S.IQ.delta q₀) : ℝ) : ℂ) •
      UnitaryInd.rho S.IM σ (S.π q₀) (S.fibre σ f g : UnitaryInd.Hil S.IM σ)
  rw [UnitaryInd.rho_coe]
  refine Eq.trans ?_ (UniformSpace.Completion.coe_smul _ _)
  congr 1; apply Subtype.ext; funext m
  obtain ⟨q, rfl⟩ := S.hπ.surjective m
  let q' : ↥S.IQ.P := q
  change UnitaryInd.toFun S.IM σ (S.fibre σ f ((q₀ : G) * g)) (S.π q') =
    ((Real.sqrt (S.IQ.delta q₀) : ℝ) : ℂ) •
      UnitaryInd.toFun S.IM σ (S.fibre σ f g) (S.π q' * S.π q₀)
  rw [← map_mul, S.fibre_apply, S.fibre_apply, Subgroup.coe_mul, mul_assoc,
    S.IQ.delta_mul q' q₀, Real.sqrt_mul (S.IQ.delta_pos q').le, mul_inv, smul_smul,
    ← Complex.ofReal_mul]
  congr 2
  have hpos : Real.sqrt (S.IQ.delta q₀) ≠ 0 := (Real.sqrt_pos.2 (S.IQ.delta_pos q₀)).ne'
  field_simp

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
/-- Norm identity `∫_K ‖fibre f k‖² dk = μ_{K_M}(K_M) · ‖f‖²` (using `average_haar_comp` and
Fubini on `K × (K ∩ Q)`). -/
theorem integral_norm_sq_fibre (σ : UnitaryRep ↥S.IM.P) (f : UnitaryInd.Pre S.I (S.σP σ)) :
    ∫ k : ↥S.I.K, ‖S.fibre σ f k‖ ^ 2 ∂(Measure.haar : Measure ↥S.I.K) =
      ((Measure.haar : Measure ↥S.IM.K) Set.univ).toReal * ‖f‖ ^ 2 := by
  have : CompactSpace ↥S.KQ := isCompact_iff_compactSpace.1 S.isCompact_KQ
  have : SecondCountableTopology ↥S.KQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ↥S.IM.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let qK : ↥S.KQ →* ↥S.IM.K :=
    (S.π.comp S.KQ.subtype).codRestrict _ fun k => ⟨k.val, k.property, rfl⟩
  have hqKc : Continuous qK := (S.hπ.continuous.comp continuous_subtypeVal).subtype_mk _
  have hqKs : Function.Surjective qK := by
    rintro ⟨m, q, hq, rfl⟩; exact ⟨⟨q, hq⟩, Subtype.ext rfl⟩
  set mKM : ℝ := ((Measure.haar : Measure ↥S.IM.K) Set.univ).toReal
  set mKQ : ℝ := ((Measure.haar : Measure ↥S.KQ) Set.univ).toReal
  have hmKM : 0 < mKM := S.IM.haar_K_toReal_pos
  have hmKQ : 0 < mKQ := ENNReal.toReal_pos
    (isOpen_univ.measure_ne_zero Measure.haar ⟨1, trivial⟩) isCompact_univ.measure_lt_top.ne
  have hfib_avg : ∀ k : ↥S.I.K,
      mKM⁻¹ * ‖S.fibre σ f k‖ ^ 2 =
        mKQ⁻¹ * ∫ k' : ↥S.KQ, ‖UnitaryInd.toFun S.I (S.σP σ) f ((k'.val : G) * k)‖ ^ 2
          ∂(Measure.haar : Measure ↥S.KQ) := fun k => by
    rw [UnitaryInd.norm_sq_eq]
    have havg := IwasawaDecomp.average_haar_comp qK hqKc hqKs
      (((UnitaryInd.continuous_toFun S.IM σ (S.fibre σ f k)).comp
        continuous_subtypeVal).norm.pow 2)
    refine havg.trans (congrArg (mKQ⁻¹ * ·) (integral_congr_ae (.of_forall fun k' => ?_)))
    change ‖UnitaryInd.toFun S.IM σ (S.fibre σ f k) (S.π k'.val)‖ ^ 2 = _
    rw [S.fibre_apply, S.IQ.delta_eq_one_of_mem k'.val k'.property, Real.sqrt_one, inv_one,
      Complex.ofReal_one, one_smul]
  have hcont_prod : Continuous (Function.uncurry fun (k : ↥S.I.K) (k' : ↥S.KQ) =>
      ‖UnitaryInd.toFun S.I (S.σP σ) f ((k'.val : G) * k)‖ ^ 2) :=
    ((UnitaryInd.continuous_toFun S.I (S.σP σ) f).comp
      ((continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)).mul
        (continuous_subtypeVal.comp continuous_fst))).norm.pow 2
  have hswap : ∫ k : ↥S.I.K, ∫ k' : ↥S.KQ,
        ‖UnitaryInd.toFun S.I (S.σP σ) f ((k'.val : G) * k)‖ ^ 2
        ∂(Measure.haar : Measure ↥S.KQ) ∂(Measure.haar : Measure ↥S.I.K) =
      mKQ * ‖f‖ ^ 2 := by
    rw [integral_integral_swap_of_hasCompactSupport hcont_prod
      (HasCompactSupport.of_compactSpace _)]
    have hin : ∀ k' : ↥S.KQ,
        ∫ k : ↥S.I.K, ‖UnitaryInd.toFun S.I (S.σP σ) f ((k'.val : G) * k)‖ ^ 2 ∂Measure.haar =
          ‖f‖ ^ 2 := fun k' => by
      rw [UnitaryInd.norm_sq_eq]
      simpa only [Subgroup.coe_mul] using
        integral_mul_left_eq_self (μ := (Measure.haar : Measure ↥S.I.K))
          (fun k : ↥S.I.K => ‖UnitaryInd.toFun S.I (S.σP σ) f k‖ ^ 2) ⟨k'.val, k'.property⟩
    simp_rw [hin]
    rw [integral_const, smul_eq_mul, Measure.real]
  refine mul_left_cancel₀ (inv_ne_zero hmKM.ne') ?_
  rw [← integral_const_mul]
  simp_rw [hfib_avg]
  rw [integral_const_mul, hswap, ← mul_assoc, inv_mul_cancel₀ hmKQ.ne', one_mul,
    ← mul_assoc, inv_mul_cancel₀ hmKM.ne', one_mul]

/-- The normalizing scalar `μ_{K_M}(K_M)^{-1/2}` for `stagesMap`. -/
def scaleK : ℝ := (Real.sqrt ((Measure.haar : Measure ↥S.IM.K) Set.univ).toReal)⁻¹

omit [(Measure.haar : Measure G).IsMulRightInvariant]
  [(Measure.haar : Measure M).IsMulRightInvariant] in
theorem scaleK_pos : 0 < S.scaleK :=
  inv_pos.2 (Real.sqrt_pos.2 S.IM.haar_K_toReal_pos)

/-- The normalized linear isometry `Φ : Pre I σP →ₗᵢ[ℂ] Pre IQ τQ` of induction in stages. -/
def stagesMap (σ : UnitaryRep ↥S.IM.P) :
    UnitaryInd.Pre S.I (S.σP σ) →ₗᵢ[ℂ] UnitaryInd.Pre S.IQ (S.τQ σ) where
  toFun f := UnitaryInd.mkPre S.IQ (S.τQ σ)
    (fun g => (S.scaleK : ℂ) • (S.fibre σ f g : UnitaryInd.Hil S.IM σ))
    ⟨fun q₀ g => by
      dsimp only
      let v : (S.τQ σ).H := (S.fibre σ f g : UnitaryInd.Hil S.IM σ)
      have h1 : (S.scaleK : ℂ) • (S.fibre σ f ((q₀ : G) * g) : UnitaryInd.Hil S.IM σ) =
          (S.scaleK : ℂ) • ((Real.sqrt (S.IQ.delta q₀) : ℝ) : ℂ) • (S.τQ σ).ρ q₀ v :=
        congrArg ((S.scaleK : ℂ) • ·) (S.fibre_mul_left σ f q₀ g)
      have h2 : (S.τQ σ).ρ q₀ ((S.scaleK : ℂ) • v) = (S.scaleK : ℂ) • (S.τQ σ).ρ q₀ v :=
        ((S.τQ σ).ρ q₀).map_smul (S.scaleK : ℂ) v
      have h3 : (S.scaleK : ℂ) • ((Real.sqrt (S.IQ.delta q₀) : ℝ) : ℂ) • (S.τQ σ).ρ q₀ v =
          ((Real.sqrt (S.IQ.delta q₀) : ℝ) : ℂ) • (S.scaleK : ℂ) • (S.τQ σ).ρ q₀ v := by
        rw [smul_smul, mul_comm, ← smul_smul]
      exact h1.trans (h3.trans (congrArg (((Real.sqrt (S.IQ.delta q₀) : ℝ) : ℂ) • ·) h2.symm)),
     (continuous_const (y := (S.scaleK : ℂ))).smul (S.continuous_fibre σ f)⟩
  map_add' f₁ f₂ := Subtype.ext (funext fun g => by
    change (S.scaleK : ℂ) • (S.fibre σ (f₁ + f₂) g : UnitaryInd.Hil S.IM σ) =
      (S.scaleK : ℂ) • (S.fibre σ f₁ g : UnitaryInd.Hil S.IM σ) +
        (S.scaleK : ℂ) • (S.fibre σ f₂ g : UnitaryInd.Hil S.IM σ)
    rw [← smul_add, ← UniformSpace.Completion.coe_add]
    congr 2; apply Subtype.ext; funext m
    obtain ⟨q, rfl⟩ := S.hπ.surjective m
    change UnitaryInd.toFun S.IM σ (S.fibre σ (f₁ + f₂) g) (S.π q) =
      UnitaryInd.toFun S.IM σ (S.fibre σ f₁ g) (S.π q) +
        UnitaryInd.toFun S.IM σ (S.fibre σ f₂ g) (S.π q)
    rw [S.fibre_apply, S.fibre_apply, S.fibre_apply, UnitaryInd.toFun_add, Pi.add_apply, smul_add])
  map_smul' c f := Subtype.ext (funext fun g => by
    change (S.scaleK : ℂ) • (S.fibre σ (c • f) g : UnitaryInd.Hil S.IM σ) =
      c • (S.scaleK : ℂ) • (S.fibre σ f g : UnitaryInd.Hil S.IM σ)
    rw [smul_comm c (S.scaleK : ℂ)]
    congr 1
    refine Eq.trans ?_ (UniformSpace.Completion.coe_smul c (S.fibre σ f g))
    congr 1; apply Subtype.ext; funext m
    obtain ⟨q, rfl⟩ := S.hπ.surjective m
    change UnitaryInd.toFun S.IM σ (S.fibre σ (c • f) g) (S.π q) =
      c • UnitaryInd.toFun S.IM σ (S.fibre σ f g) (S.π q)
    rw [S.fibre_apply, S.fibre_apply, UnitaryInd.toFun_smul, Pi.smul_apply, smul_comm])
  norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [UnitaryInd.norm_sq_eq]
    have hsK_sq : S.scaleK ^ 2 * ((Measure.haar : Measure ↥S.IM.K) Set.univ).toReal = 1 := by
      rw [scaleK, inv_pow, Real.sq_sqrt S.IM.haar_K_toReal_pos.le,
        inv_mul_cancel₀ S.IM.haar_K_toReal_pos.ne']
    calc ∫ k : ↥S.I.K, ‖(S.scaleK : ℂ) • (S.fibre σ f k : UnitaryInd.Hil S.IM σ)‖ ^ 2 ∂Measure.haar
        = S.scaleK ^ 2 * ∫ k : ↥S.I.K, ‖S.fibre σ f k‖ ^ 2 ∂Measure.haar := by
          rw [← integral_const_mul]; congr 1; funext k
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg S.scaleK_pos.le, mul_pow,
            UniformSpace.Completion.norm_coe]
      _ = ‖f‖ ^ 2 := by rw [S.integral_norm_sq_fibre σ f, ← mul_assoc, hsK_sq, one_mul]

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
theorem stagesMap_toFun (σ : UnitaryRep ↥S.IM.P) (f : UnitaryInd.Pre S.I (S.σP σ)) (g : G) :
    UnitaryInd.toFun S.IQ (S.τQ σ) (S.stagesMap σ f) g =
      (S.scaleK : ℂ) • (S.fibre σ f g : UnitaryInd.Hil S.IM σ) := rfl

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
theorem stagesMap_rightTrans (σ : UnitaryRep ↥S.IM.P) (g : G) (f : UnitaryInd.Pre S.I (S.σP σ)) :
    S.stagesMap σ (UnitaryInd.rightTransLin S.I (S.σP σ) g f) =
      UnitaryInd.rightTransLin S.IQ (S.τQ σ) g (S.stagesMap σ f) :=
  Subtype.ext (funext fun x => by
    change UnitaryInd.toFun S.IQ (S.τQ σ)
        (S.stagesMap σ (UnitaryInd.rightTransLin S.I (S.σP σ) g f)) x =
      UnitaryInd.toFun S.IQ (S.τQ σ) (S.stagesMap σ f) (x * g)
    rw [S.stagesMap_toFun, S.stagesMap_toFun]
    congr 2; apply Subtype.ext; funext m
    obtain ⟨q, rfl⟩ := S.hπ.surjective m
    change UnitaryInd.toFun S.IM σ (S.fibre σ (UnitaryInd.rightTransLin S.I (S.σP σ) g f) x)
        (S.π q) =
      UnitaryInd.toFun S.IM σ (S.fibre σ f (x * g)) (S.π q)
    rw [S.fibre_apply, S.fibre_apply, UnitaryInd.toFun_rightTransLin, mul_assoc])

/-! ### Elementary fibre-integral lifts `elemPre` -/

/-- Underlying function `g ↦ ∫_Q α(q g) √δ_Q(q) • h((π q)⁻¹) dq`. -/
def elemFun (σ : UnitaryRep ↥S.IM.P) (α : G → ℂ) (h : UnitaryInd.Pre S.IM σ) (g : G) : σ.H :=
  ∫ q : ↥S.IQ.P, (α ((q : G) * g) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) •
    UnitaryInd.toFun S.IM σ h (S.π q)⁻¹ ∂(Measure.haar : Measure ↥S.IQ.P)

omit [(Measure.haar : Measure G).IsMulRightInvariant]
  [(Measure.haar : Measure M).IsMulRightInvariant] in
theorem continuous_elemFun (σ : UnitaryRep ↥S.IM.P) {α : G → ℂ} (hαc : Continuous α)
    (hαs : HasCompactSupport α) (h : UnitaryInd.Pre S.IM σ) :
    Continuous (S.elemFun σ α h) := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds g₀
  let C : Set ↥S.IQ.P := Subtype.val ⁻¹' (tsupport α * N⁻¹)
  have hCc : IsCompact C :=
    S.hQc.isClosedEmbedding_subtypeVal.isCompact_preimage (hαs.mul hNc.inv)
  have hjoint : Continuous fun p : G × ↥S.IQ.P =>
      (α ((p.2 : G) * p.1) * ((Real.sqrt (S.IQ.delta p.2) : ℝ) : ℂ)) •
        UnitaryInd.toFun S.IM σ h (S.π p.2)⁻¹ :=
    ((hαc.comp ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst)).mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (S.IQ.continuous_delta.comp continuous_snd)))).smul
      ((UnitaryInd.continuous_toFun S.IM σ h).comp
        (continuous_inv.comp (S.hπ.continuous.comp continuous_snd)))
  obtain ⟨M0, hM0⟩ := (hNc.prod hCc).exists_bound_of_continuousOn hjoint.continuousOn
  let B : ↥S.IQ.P → ℝ := C.indicator fun _ => max M0 0
  have hBint : Integrable B (Measure.haar : Measure ↥S.IQ.P) :=
    (integrableOn_const (hs := hCc.measure_lt_top.ne)).integrable_indicator hCc.measurableSet
  refine continuousAt_of_dominated (bound := B)
    (Eventually.of_forall fun g =>
      (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.mem_of_superset hN fun g hg => ae_of_all _ fun q => ?_)
    hBint (.of_forall fun q =>
      (hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt)
  by_cases hqC : q ∈ C
  · simp only [B, Set.indicator_of_mem hqC]; exact (hM0 (g, q) ⟨hg, hqC⟩).trans (le_max_left _ _)
  · have hα0 : α ((q : G) * g) = 0 := by
      by_contra hne
      exact hqC ⟨(q : G) * g, subset_tsupport α hne, g⁻¹, Set.inv_mem_inv.2 hg, by simp⟩
    simp only [B, Set.indicator_of_notMem hqC, hα0, zero_mul, zero_smul, norm_zero, le_rfl]

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
theorem elemFun_mul_left (σ : UnitaryRep ↥S.IM.P) {α : G → ℂ} (hαc : Continuous α)
    (hαs : HasCompactSupport α) (h : UnitaryInd.Pre S.IM σ) (p : ↥S.I.P) (g : G) :
    S.elemFun σ α h ((p : G) * g) =
      ((Real.sqrt (S.I.delta p) : ℝ) : ℂ) • (S.σP σ).ρ p (S.elemFun σ α h g) := by
  have : SecondCountableTopology ↥S.IQ.P := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let qP : ↥S.IQ.P := ⟨p, S.hPQ p.property⟩
  let cP : ℂ := ((Real.sqrt (S.IM.delta (S.πP p)) * (Real.sqrt (S.IQ.delta qP))⁻¹ : ℝ) : ℂ)
  let T : σ.H →L[ℂ] σ.H := cP • σ.ρ (S.πP p)
  have hpt : ∀ q : ↥S.IQ.P,
      (α ((q : G) * ((p : G) * g)) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) •
        UnitaryInd.toFun S.IM σ h (S.π q)⁻¹ =
      T ((α (((q * qP : ↥S.IQ.P) : G) * g) * ((Real.sqrt (S.IQ.delta (q * qP)) : ℝ) : ℂ)) •
        UnitaryInd.toFun S.IM σ h (S.π (q * qP))⁻¹) := fun q => by
    have hinv : (S.π q)⁻¹ = (S.πP p : M) * (S.π (q * qP))⁻¹ := by
      rw [map_mul, mul_inv_rev]; change _ = S.π qP * ((S.π qP)⁻¹ * (S.π q)⁻¹)
      rw [mul_inv_cancel_left]
    rw [show T _ = cP • σ.ρ (S.πP p) _ from rfl, hinv,
      UnitaryInd.apply_mul_of_mem S.IM σ (UnitaryInd.toFun_mem S.IM σ h), map_smul, smul_smul,
      smul_smul,
      show ((q * qP : ↥S.IQ.P) : G) * g = (q : G) * ((p : G) * g) by simp [qP, mul_assoc],
      S.IQ.delta_mul q qP, Real.sqrt_mul (S.IQ.delta_pos q).le]
    congr 1
    have hpos : Real.sqrt (S.IQ.delta qP) ≠ 0 := (Real.sqrt_pos.2 (S.IQ.delta_pos qP)).ne'
    dsimp only [cP]; push_cast; field_simp
  have hintR : Integrable (fun q : ↥S.IQ.P =>
      (α (((q * qP : ↥S.IQ.P) : G) * g) * ((Real.sqrt (S.IQ.delta (q * qP)) : ℝ) : ℂ)) •
        UnitaryInd.toFun S.IM σ h (S.π (q * qP))⁻¹) (Measure.haar : Measure ↥S.IQ.P) :=
    ((((hαc.comp (continuous_subtypeVal.mul continuous_const)).mul
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp S.IQ.continuous_delta))).smul
      ((UnitaryInd.continuous_toFun S.IM σ h).comp
        (continuous_inv.comp S.hπ.continuous))).comp
      (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
      ((((hαs.comp_homeomorph (Homeomorph.mulRight g)).comp_isClosedEmbedding
        S.hQc.isClosedEmbedding_subtypeVal).mul_right.smul_right).comp_homeomorph
        (Homeomorph.mulRight qP))
  change ∫ q : ↥S.IQ.P, _ ∂(Measure.haar : Measure ↥S.IQ.P) = _
  simp_rw [hpt]
  rw [T.integral_comp_comm hintR,
    TauCeti.integral_mul_right_eq_modularCharacter_smul_of_regular
      (μ := (Measure.haar : Measure ↥S.IQ.P))
      (fun q : ↥S.IQ.P => (α ((q : G) * g) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) •
        UnitaryInd.toFun S.IM σ h (S.π q)⁻¹) qP]
  change cP • σ.ρ (S.πP p) (((Measure.modularCharacter qP : NNReal) : ℝ) • S.elemFun σ α h g) = _
  rw [← Complex.coe_smul, map_smul, smul_smul, S.delta_eq p, Real.sqrt_mul (S.IM.delta_pos _).le]
  change _ • σ.ρ (S.πP p) (S.elemFun σ α h g) = _ • σ.ρ (S.πP p) (S.elemFun σ α h g)
  congr 1
  have hdp : 0 < S.IQ.delta qP := S.IQ.delta_pos qP
  have hpos : Real.sqrt (S.IQ.delta qP) ≠ 0 := (Real.sqrt_pos.2 hdp).ne'
  have hmod : ((Measure.modularCharacter qP : NNReal) : ℝ) =
      Real.sqrt (S.IQ.delta qP) * Real.sqrt (S.IQ.delta qP) :=
    (Real.mul_self_sqrt hdp.le).symm
  dsimp only [cP]; rw [hmod]; push_cast; field_simp; rfl

/-- Elementary fibre-integral lift `elemPre α h ∈ Pre I σP`. -/
def elemPre (σ : UnitaryRep ↥S.IM.P) {α : G → ℂ} (hαc : Continuous α)
    (hαs : HasCompactSupport α) (h : UnitaryInd.Pre S.IM σ) : UnitaryInd.Pre S.I (S.σP σ) :=
  UnitaryInd.mkPre S.I (S.σP σ) (S.elemFun σ α h)
    ⟨S.elemFun_mul_left σ hαc hαs h, S.continuous_elemFun σ hαc hαs h⟩

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
/-- Pointwise formula for the fibre of `elemPre α h`. -/
theorem fibre_elemPre_apply (σ : UnitaryRep ↥S.IM.P) {α : G → ℂ} (hαc : Continuous α)
    (hαs : HasCompactSupport α) (h : UnitaryInd.Pre S.IM σ) (g : G) (m : M) :
    UnitaryInd.toFun S.IM σ (S.fibre σ (S.elemPre σ hαc hαs h) g) m =
      ∫ q : ↥S.IQ.P, (α ((q : G) * g) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) •
        UnitaryInd.toFun S.IM σ h (m * (S.π q)⁻¹) ∂(Measure.haar : Measure ↥S.IQ.P) := by
  have : SecondCountableTopology ↥S.IQ.P := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨q₀, rfl⟩ := S.hπ.surjective m
  let q₀' : ↥S.IQ.P := q₀
  rw [S.fibre_apply]
  change (((Real.sqrt (S.IQ.delta q₀'))⁻¹ : ℝ) : ℂ) •
    ∫ q : ↥S.IQ.P, (α ((q : G) * ((q₀' : G) * g)) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) •
      UnitaryInd.toFun S.IM σ h (S.π q)⁻¹ ∂Measure.haar = _
  rw [← integral_smul]
  have hstep : ∀ q : ↥S.IQ.P,
      (((Real.sqrt (S.IQ.delta q₀'))⁻¹ : ℝ) : ℂ) •
        ((α ((q : G) * ((q₀' : G) * g)) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) •
          UnitaryInd.toFun S.IM σ h (S.π q)⁻¹) =
      ((S.IQ.delta q₀' : ℝ)⁻¹ : ℂ) •
        ((α (((q * q₀' : ↥S.IQ.P) : G) * g) * ((Real.sqrt (S.IQ.delta (q * q₀')) : ℝ) : ℂ)) •
          UnitaryInd.toFun S.IM σ h (S.π q₀' * (S.π (q * q₀'))⁻¹)) := fun q => by
    have hinv : (S.π q)⁻¹ = S.π q₀' * (S.π (q * q₀'))⁻¹ := by
      rw [map_mul, mul_inv_rev, mul_inv_cancel_left]
    rw [hinv, Subgroup.coe_mul, mul_assoc, S.IQ.delta_mul q q₀',
      Real.sqrt_mul (S.IQ.delta_pos q).le, smul_smul, smul_smul]
    congr 1
    have hdp : 0 < S.IQ.delta q₀' := S.IQ.delta_pos q₀'
    have hpos : ((Real.sqrt (S.IQ.delta q₀') : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hdp).ne'
    have hsq : ((S.IQ.delta q₀' : ℝ) : ℂ) =
        ((Real.sqrt (S.IQ.delta q₀') : ℝ) : ℂ) * ((Real.sqrt (S.IQ.delta q₀') : ℝ) : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt hdp.le).symm
    push_cast; rw [hsq]; field_simp
  simp_rw [hstep]
  rw [integral_smul,
    TauCeti.integral_mul_right_eq_modularCharacter_smul_of_regular
      (μ := (Measure.haar : Measure ↥S.IQ.P))
      (fun q : ↥S.IQ.P => (α ((q : G) * g) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) •
        UnitaryInd.toFun S.IM σ h (S.π q₀' * (S.π q)⁻¹)) q₀',
    show ((Measure.modularCharacter q₀' : NNReal) : ℝ) • _ = ((S.IQ.delta q₀' : ℝ) : ℂ) • _ from
      (Complex.coe_smul (S.IQ.delta q₀') _).symm,
    smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (S.IQ.delta_pos q₀').ne'), one_smul]

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
/-- Bochner-integral identity in `(S.τ σ).H` for `fibre (elemPre α h) g`. -/
theorem fibre_elemPre_eq_integral (σ : UnitaryRep ↥S.IM.P) {α : G → ℂ} (hαc : Continuous α)
    (hαs : HasCompactSupport α) (h : UnitaryInd.Pre S.IM σ) (g : G) :
    S.coeH σ (S.fibre σ (S.elemPre σ hαc hαs h) g) =
      ∫ q : ↥S.IQ.P, (α ((q : G) * g) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) •
        (S.τ σ).ρ (S.π q)⁻¹ (S.coeH σ h) ∂(Measure.haar : Measure ↥S.IQ.P) := by
  have : SecondCountableTopology ↥S.IQ.P := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ↥S.IM.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hcont_orb : Continuous (fun q : ↥S.IQ.P => (S.τ σ).ρ (S.π q)⁻¹ (S.coeH σ h)) :=
    ((S.τ σ).strongCont (S.coeH σ h)).comp (continuous_inv.comp S.hπ.continuous)
  have hint_vec := S.integrable_alpha_sqrt_delta hαc hαs g hcont_orb
  -- by density it suffices to compare inner products with `w ∈ Pre I_M σ`
  refine ext_inner_left ℂ fun v => ?_
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
  | ih w =>
    change ⟪S.coeH σ w, S.coeH σ (S.fibre σ (S.elemPre σ hαc hαs h) g)⟫_ℂ =
      innerSL ℂ (S.coeH σ w) _
    rw [← (innerSL ℂ (S.coeH σ w)).integral_comp_comm hint_vec]
    change ⟪(w : UnitaryInd.Hil S.IM σ),
        (S.fibre σ (S.elemPre σ hαc hαs h) g : UnitaryInd.Hil S.IM σ)⟫_ℂ =
      ∫ q : ↥S.IQ.P, ⟪(w : UnitaryInd.Hil S.IM σ),
        (α ((q : G) * g) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) •
          UnitaryInd.rho S.IM σ (S.π q)⁻¹ (h : UnitaryInd.Hil S.IM σ)⟫_ℂ ∂Measure.haar
    rw [UniformSpace.Completion.inner_coe, UnitaryInd.inner_def, UnitaryInd.preInner]
    -- the right-hand side is a double integral over `Q × K_M`
    have hker_int : ∀ q : ↥S.IQ.P,
        ⟪(w : UnitaryInd.Hil S.IM σ),
          (α ((q : G) * g) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) •
            UnitaryInd.rho S.IM σ (S.π q)⁻¹ (h : UnitaryInd.Hil S.IM σ)⟫_ℂ =
        ∫ kM : ↥S.IM.K, (α ((q : G) * g) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) *
          ⟪UnitaryInd.toFun S.IM σ w kM, UnitaryInd.toFun S.IM σ h ((kM : M) * (S.π q)⁻¹)⟫_ℂ
          ∂Measure.haar := fun q => by
      rw [inner_smul_right, UnitaryInd.rho_coe, UniformSpace.Completion.inner_coe,
        UnitaryInd.inner_def, UnitaryInd.preInner, integral_const_mul]; rfl
    simp_rw [hker_int]
    -- its integrand is continuous with compact support, so the integrals can be exchanged
    have hcont2 : Continuous (Function.uncurry fun (q : ↥S.IQ.P) (kM : ↥S.IM.K) =>
        (α ((q : G) * g) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) *
          ⟪UnitaryInd.toFun S.IM σ w kM, UnitaryInd.toFun S.IM σ h ((kM : M) * (S.π q)⁻¹)⟫_ℂ) :=
      (((hαc.comp ((continuous_subtypeVal.comp continuous_fst).mul continuous_const)).mul
        (Complex.continuous_ofReal.comp
          (Real.continuous_sqrt.comp (S.IQ.continuous_delta.comp continuous_fst)))).mul
        (((UnitaryInd.continuous_toFun S.IM σ w).comp
          (continuous_subtypeVal.comp continuous_snd)).inner
          ((UnitaryInd.continuous_toFun S.IM σ h).comp
            ((continuous_subtypeVal.comp continuous_snd).mul
              (continuous_inv.comp (S.hπ.continuous.comp continuous_fst))))))
    have hsupp2 : HasCompactSupport (Function.uncurry fun (q : ↥S.IQ.P) (kM : ↥S.IM.K) =>
        (α ((q : G) * g) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) *
          ⟪UnitaryInd.toFun S.IM σ w kM, UnitaryInd.toFun S.IM σ h ((kM : M) * (S.π q)⁻¹)⟫_ℂ) :=
      HasCompactSupport.of_support_subset_isCompact
        ((S.hQc.isClosedEmbedding_subtypeVal.isCompact_preimage
          (hαs.mul isCompact_singleton)).prod isCompact_univ) fun ⟨q, _⟩ hq =>
        ⟨⟨(q : G) * g, subset_tsupport α fun h0 => by
          rw [Function.mem_support, Function.uncurry_apply_pair, h0, zero_mul, zero_mul] at hq
          exact hq rfl, g⁻¹, rfl, by simp⟩, trivial⟩
    rw [integral_integral_swap_of_hasCompactSupport hcont2 hsupp2]
    refine integral_congr_ae (.of_forall fun kM => ?_)
    dsimp only
    -- for fixed `k_M ∈ K_M` this is the pointwise formula `fibre_elemPre_apply`
    rw [S.fibre_elemPre_apply σ hαc hαs h g kM]
    have hint_pt := S.integrable_alpha_sqrt_delta hαc hαs g
      (v := fun q : ↥S.IQ.P => UnitaryInd.toFun S.IM σ h ((kM : M) * (S.π q)⁻¹))
      ((UnitaryInd.continuous_toFun S.IM σ h).comp
        (continuous_const.mul (continuous_inv.comp S.hπ.continuous)))
    change innerSL ℂ (UnitaryInd.toFun S.IM σ w kM) _ = _
    rw [← (innerSL ℂ (UnitaryInd.toFun S.IM σ w kM)).integral_comp_comm hint_pt]
    exact integral_congr_ae (.of_forall fun q => inner_smul_right _ _ _)

/-! ### Density of the range of `stagesMap` -/

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
/-- Pointwise evaluation of `stagesMap` on a finite sum of `elemPre` lifts. -/
theorem stagesMap_sum_elemPre_apply (σ : UnitaryRep ↥S.IM.P) {n : ℕ}
    {α : Fin n → G → ℂ} (hαc : ∀ i, Continuous (α i)) (hαs : ∀ i, HasCompactSupport (α i))
    (hpre : Fin n → UnitaryInd.Pre S.IM σ) (g : G) :
    UnitaryInd.toFun S.IQ (S.τQ σ)
        (S.stagesMap σ ((S.scaleK⁻¹ : ℂ) • ∑ i : Fin n, S.elemPre σ (hαc i) (hαs i) (hpre i))) g =
      ∫ q : ↥S.IQ.P, ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ) •
        (S.τ σ).ρ (S.π q)⁻¹ (∑ i : Fin n, α i ((q : G) * g) • S.coeH σ (hpre i))
        ∂(Measure.haar : Measure ↥S.IQ.P) := by
  let fi : Fin n → UnitaryInd.Pre S.I (S.σP σ) := fun i => S.elemPre σ (hαc i) (hαs i) (hpre i)
  change UnitaryInd.toFun S.IQ (S.τQ σ) (S.stagesMap σ ((S.scaleK⁻¹ : ℂ) • ∑ i, fi i)) g = _
  rw [map_smul, map_sum, UnitaryInd.toFun_smul, Pi.smul_apply]
  have hsum_val : ∀ s : Finset (Fin n),
      UnitaryInd.toFun S.IQ (S.τQ σ) (∑ i ∈ s, S.stagesMap σ (fi i)) g =
        ∑ i ∈ s, UnitaryInd.toFun S.IQ (S.τQ σ) (S.stagesMap σ (fi i)) g := fun s => by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, UnitaryInd.toFun_add, Pi.add_apply, ih]
  rw [hsum_val Finset.univ]
  simp_rw [S.stagesMap_toFun]
  change (S.scaleK⁻¹ : ℂ) • ∑ i : Fin n, (S.scaleK : ℂ) • S.coeH σ (S.fibre σ (fi i) g) = _
  rw [← Finset.smul_sum, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 S.scaleK_pos.ne'),
    one_smul]
  simp_rw [fi, S.fibre_elemPre_eq_integral]
  have hint_i : ∀ i : Fin n,
      Integrable (fun q : ↥S.IQ.P =>
        (α i ((q : G) * g) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) •
          (S.τ σ).ρ (S.π q)⁻¹ (S.coeH σ (hpre i))) (Measure.haar : Measure ↥S.IQ.P) := fun i =>
    S.integrable_alpha_sqrt_delta (hαc i) (hαs i) g
      (((S.τ σ).strongCont (S.coeH σ (hpre i))).comp (continuous_inv.comp S.hπ.continuous))
  rw [← integral_finsetSum Finset.univ fun i _ => hint_i i]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_smul, mul_comm]

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
/-- Pointwise bound on `K` for approximating `F ∈ Pre IQ τQ` by `stagesMap` of a finite sum of
`elemPre` lifts using a normalized right-`K`-invariant cutoff `β0`. -/
theorem norm_stagesMap_sum_sub_le (σ : UnitaryRep ↥S.IM.P) (F : UnitaryInd.Pre S.IQ (S.τQ σ))
    {β0 : G → ℝ} (hβ0c : Continuous β0) (hβ0s : HasCompactSupport β0)
    (hβ0K : ∀ g, ∀ k ∈ S.IQ.K, β0 (g * k) = β0 g)
    (hβ0_int : ∫ q : ↥S.IQ.P, β0 q * S.IQ.delta q ∂(Measure.haar : Measure ↥S.IQ.P) = 1)
    {n : ℕ} {α : Fin n → G → ℂ} (hαc : ∀ i, Continuous (α i)) (hαs : ∀ i, HasCompactSupport (α i))
    (hpre : Fin n → UnitaryInd.Pre S.IM σ) {δ : ℝ}
    (happrox : ∀ x : G, ‖(∑ i, α i x • S.coeH σ (hpre i)) -
      (β0 x : ℂ) • UnitaryInd.toFun S.IQ (S.τQ σ) F x‖ ≤ β0 x * δ)
    (k : ↥S.IQ.K) :
    ‖UnitaryInd.toFun S.IQ (S.τQ σ)
      (S.stagesMap σ ((S.scaleK⁻¹ : ℂ) • ∑ i : Fin n, S.elemPre σ (hαc i) (hαs i) (hpre i)) - F)
      k‖ ≤ (∫ q : ↥S.IQ.P, β0 q * Real.sqrt (S.IQ.delta q) ∂(Measure.haar : Measure ↥S.IQ.P)) *
      δ := by
  -- equivariance of `F` under `Q`: `δ_Q(q)^{1/2} τ(π q)⁻¹ F(q k) = δ_Q(q) F(k)`
  have hptF : ∀ q : ↥S.IQ.P,
      ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ) • (S.τ σ).ρ (S.π q)⁻¹
        ((β0 ((q : G) * k) : ℂ) • UnitaryInd.toFun S.IQ (S.τQ σ) F ((q : G) * k)) =
      (β0 ((q : G) * k) * S.IQ.delta q : ℝ) • UnitaryInd.toFun S.IQ (S.τQ σ) F k := fun q => by
    rw [UnitaryInd.apply_mul_of_mem S.IQ (S.τQ σ) (UnitaryInd.toFun_mem _ _ F) q k, map_smul,
      map_smul]
    have hinv : (S.τ σ).ρ (S.π q)⁻¹ ((S.τQ σ).ρ q (UnitaryInd.toFun S.IQ (S.τQ σ) F k)) =
        UnitaryInd.toFun S.IQ (S.τQ σ) F k := by
      change ((S.τ σ).ρ (S.π q)⁻¹ * (S.τ σ).ρ (S.π q)) _ = _
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hinv, smul_smul, smul_smul]
    refine (congrArg (· • UnitaryInd.toFun S.IQ (S.τQ σ) F k) ?_).trans (Complex.coe_smul _ _)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    calc Real.sqrt (S.IQ.delta q) * β0 ((q : G) * k) * Real.sqrt (S.IQ.delta q)
        = β0 ((q : G) * k) * (Real.sqrt (S.IQ.delta q) * Real.sqrt (S.IQ.delta q)) := by ring
      _ = β0 ((q : G) * k) * S.IQ.delta q := by rw [Real.mul_self_sqrt (S.IQ.delta_pos q).le]
  -- hence `F(k)` is an integral over `Q` of the same shape as `stagesMap_sum_elemPre_apply`
  have hFk : UnitaryInd.toFun S.IQ (S.τQ σ) F k =
      ∫ q : ↥S.IQ.P, ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ) • (S.τ σ).ρ (S.π q)⁻¹
        ((β0 ((q : G) * k) : ℂ) • UnitaryInd.toFun S.IQ (S.τQ σ) F ((q : G) * k))
        ∂(Measure.haar : Measure ↥S.IQ.P) := by
    simp_rw [hptF, hβ0K _ k k.property]
    rw [integral_smul_const, hβ0_int, one_smul]
  -- integrability of the two integrands and of the bound
  have hint1 : Integrable (fun q : ↥S.IQ.P => ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ) •
      (S.τ σ).ρ (S.π q)⁻¹ (∑ i : Fin n, α i ((q : G) * k) • S.coeH σ (hpre i)))
      (Measure.haar : Measure ↥S.IQ.P) := by
    have heq : (fun q : ↥S.IQ.P => ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ) •
        (S.τ σ).ρ (S.π q)⁻¹ (∑ i : Fin n, α i ((q : G) * k) • S.coeH σ (hpre i))) =
      fun q : ↥S.IQ.P => ∑ i : Fin n, (α i ((q : G) * k) * ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ)) •
        (S.τ σ).ρ (S.π q)⁻¹ (S.coeH σ (hpre i)) := funext fun q => by
      rw [map_sum ((S.τ σ).ρ (S.π q)⁻¹), Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_smul, mul_comm]
    rw [heq]
    exact integrable_finsetSum _ fun i _ =>
      S.integrable_alpha_sqrt_delta (hαc i) (hαs i) k
        (((S.τ σ).strongCont (S.coeH σ (hpre i))).comp (continuous_inv.comp S.hπ.continuous))
  have hint2 : Integrable (fun q : ↥S.IQ.P => ((Real.sqrt (S.IQ.delta q) : ℝ) : ℂ) •
      (S.τ σ).ρ (S.π q)⁻¹ ((β0 ((q : G) * k) : ℂ) • UnitaryInd.toFun S.IQ (S.τQ σ) F ((q : G) * k)))
      (Measure.haar : Measure ↥S.IQ.P) := by
    simp_rw [hptF, hβ0K _ k k.property]
    exact (((hβ0c.comp continuous_subtypeVal).mul S.IQ.continuous_delta).smul
      continuous_const).integrable_of_hasCompactSupport
      ((hβ0s.comp_isClosedEmbedding S.hQc.isClosedEmbedding_subtypeVal).mul_right.smul_right)
  have hBint : Integrable (fun q : ↥S.IQ.P => β0 q * Real.sqrt (S.IQ.delta q) * δ)
      (Measure.haar : Measure ↥S.IQ.P) :=
    (((hβ0c.comp continuous_subtypeVal).mul
      (Real.continuous_sqrt.comp S.IQ.continuous_delta)).mul
      continuous_const).integrable_of_hasCompactSupport
      ((hβ0s.comp_isClosedEmbedding S.hQc.isClosedEmbedding_subtypeVal).mul_right.mul_right)
  -- subtract the two integrals and bound the integrand by `happrox`, `τ` being unitary
  rw [UnitaryInd.toFun_sub, Pi.sub_apply, S.stagesMap_sum_elemPre_apply, hFk,
    ← integral_sub hint1 hint2]
  simp_rw [← smul_sub, ← map_sub]
  calc ‖∫ q : ↥S.IQ.P, _ ∂Measure.haar‖
      ≤ ∫ q : ↥S.IQ.P, ‖_‖ ∂Measure.haar := norm_integral_le_integral_norm _
    _ ≤ ∫ q : ↥S.IQ.P, β0 q * Real.sqrt (S.IQ.delta q) * δ ∂Measure.haar := by
        refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hBint
          (.of_forall fun q => ?_)
        dsimp only
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hnorm_eq : ‖(S.τ σ).ρ (S.π q)⁻¹
            (∑ x, α x ((q : G) * k) • S.coeH σ (hpre x) -
              (β0 ((q : G) * k) : ℂ) • UnitaryInd.toFun S.IQ (S.τQ σ) F ((q : G) * k))‖ =
            ‖∑ x, α x ((q : G) * k) • S.coeH σ (hpre x) -
              (β0 ((q : G) * k) : ℂ) • UnitaryInd.toFun S.IQ (S.τQ σ) F ((q : G) * k)‖ :=
          (S.τ σ).isUnitary.norm_map (S.π q)⁻¹ _
        rw [hnorm_eq]
        have ha := (happrox ((q : G) * k)).trans_eq (by rw [hβ0K q k k.property])
        calc Real.sqrt (S.IQ.delta q) * ‖_‖ ≤ Real.sqrt (S.IQ.delta q) * (β0 q * δ) :=
              mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)
          _ = β0 q * Real.sqrt (S.IQ.delta q) * δ := by ring
    _ = _ := integral_mul_const _ _

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
/-- The linear isometry `extendPreIsom (S.stagesMap σ)` is surjective. -/
theorem surjective_stagesMap_completion (σ : UnitaryRep ↥S.IM.P) :
    Function.Surjective (UnitaryInd.extendPreIsom (S.stagesMap σ)) := by
  let Φ := S.stagesMap σ
  have hcl : IsClosed (Set.range (UnitaryInd.extendPreIsom Φ)) :=
    (UnitaryInd.extendPreIsom Φ).isometry.isClosedEmbedding.isClosed_range
  rw [← Set.range_eq_univ, ← hcl.closure_eq]
  refine Set.eq_univ_of_univ_subset ?_
  rw [← UniformSpace.Completion.denseRange_coe.closure_eq]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨F, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨β0, hβ0c, hβ0s, hβ0n, hβ0K, hβ0_int⟩ := S.IQ.exists_rightK_cutoff
  set B0 : ℝ := ∫ q : ↥S.IQ.P, β0 q * Real.sqrt (S.IQ.delta q) ∂(Measure.haar : Measure ↥S.IQ.P)
  have hB0 : 0 ≤ B0 := integral_nonneg fun q => mul_nonneg (hβ0n q) (Real.sqrt_nonneg _)
  set MK : ℝ := Real.sqrt ((Measure.haar : Measure ↥S.IQ.K).real Set.univ)
  have hMK : 0 ≤ MK := Real.sqrt_nonneg _
  set δ : ℝ := ε / ((B0 + 1) * (MK + 1))
  have hδp : 0 < δ := div_pos hε (mul_pos (by linarith) (by linarith))
  have hdense : DenseRange (S.coeH σ) := UniformSpace.Completion.denseRange_coe
  obtain ⟨n, α, h, hprop, happrox⟩ := exists_approx_of_dense hβ0c hβ0s hβ0n
    (UnitaryInd.continuous_toFun S.IQ (S.τQ σ) F) hdense hδp
  choose hpre hhpre using fun i => (hprop i).2.2
  have hαc : ∀ i, Continuous (α i) := fun i => (hprop i).1
  have hαs : ∀ i, HasCompactSupport (α i) := fun i =>
    HasCompactSupport.of_support_subset_isCompact hβ0s
      ((subset_tsupport (α i)).trans (hprop i).2.1)
  have happrox' : ∀ x : G, ‖(∑ i, α i x • S.coeH σ (hpre i)) -
      (β0 x : ℂ) • UnitaryInd.toFun S.IQ (S.τQ σ) F x‖ ≤ β0 x * δ := fun x => by
    simpa only [hhpre] using happrox x
  let fSum : UnitaryInd.Pre S.I (S.σP σ) :=
    (S.scaleK⁻¹ : ℂ) • ∑ i : Fin n, S.elemPre σ (hαc i) (hαs i) (hpre i)
  refine ⟨UnitaryInd.extendPreIsom Φ (fSum : UnitaryInd.Hil S.I (S.σP σ)), ⟨_, rfl⟩, ?_⟩
  rw [UnitaryInd.extendPreIsom_coe, dist_comm, dist_eq_norm]
  change ‖(Φ fSum : UnitaryInd.Hil S.IQ (S.τQ σ)) - (F : UnitaryInd.Hil S.IQ (S.τQ σ))‖ < ε
  rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
  refine (UnitaryInd.norm_le_of_forall_mem_K S.IQ (S.τQ σ) (f := Φ fSum - F)
    (mul_nonneg hB0 hδp.le) fun k =>
      S.norm_stagesMap_sum_sub_le σ F hβ0c hβ0s hβ0K hβ0_int hαc hαs hpre happrox' k).trans_lt ?_
  have hden : 0 < (B0 + 1) * (MK + 1) := mul_pos (by linarith) (by linarith)
  have hnum : B0 * MK < (B0 + 1) * (MK + 1) := by nlinarith
  calc B0 * δ * MK = (B0 * MK) * ε / ((B0 + 1) * (MK + 1)) := by dsimp [δ]; ring
    _ < ((B0 + 1) * (MK + 1)) * ε / ((B0 + 1) * (MK + 1)) := by gcongr
    _ = ε := mul_div_cancel_left₀ ε hden.ne'

end StagesData

/-! ## Public induction-in-stages theorems -/

/-- **Induction in stages** (Beuzart-Plessis, Astérisque 418, §2.4 (2.4.5), p. 49, and §7.4,
p. 180): for an Iwasawa decomposition `I : IwasawaDecomp G` (`G = P K`), a closed `Q ≥ P`, a
closed normal subgroup `U ≤ P` of `Q`, an open quotient homomorphism `π : Q → M` onto a unimodular
group `M` with kernel `U`, the induced decomposition `IM` of `M = (P/U)(π(K ∩ Q))`, and
`σ : UnitaryRep (P/U)`: `unitaryInd I (σ ∘ π|_P)` is unitarily equivalent to
`unitaryInd (I.of_le Q) ((unitaryInd IM σ) ∘ π)`. -/
theorem unitaryInd_stages (I : IwasawaDecomp G) {Q U : Subgroup G}
    (hQc : IsClosed (Q : Set G)) (hUc : IsClosed (U : Set G))
    (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U)
    (σ : UnitaryRep ↥(I.quotientDecomp hQc hPQ hUP hπ hker).P) :
    let IQ := I.of_le hQc hPQ
    let IM := I.quotientDecomp hQc hPQ hUP hπ hker
    let πP : ↥I.P →* ↥IM.P :=
      (π.comp (Subgroup.inclusion hPQ)).codRestrict _ fun x =>
        ⟨⟨x, hPQ x.property⟩, x.property, rfl⟩
    let hπPc : Continuous πP :=
      (hπ.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
    (unitaryInd I (σ.comap πP hπPc)).IsEquivalent
      (unitaryInd IQ ((unitaryInd IM σ).comap π hπ.continuous)) := by
  let S : StagesData G M := ⟨I, Q, U, hQc, hUc, hPQ, hUP, π, hπ, hker⟩
  exact ⟨LinearIsometryEquiv.ofSurjective (UnitaryInd.extendPreIsom (S.stagesMap σ))
      (S.surjective_stagesMap_completion σ),
    UnitaryInd.extendPreIsom_intertwines (S.stagesMap σ) (S.stagesMap_rightTrans σ)⟩

/-- **Induction in stages for arbitrary compact subgroups `KQ`, `KM`**: given `IQ'` with `IQ'.P = Q`
and `IM'` with `IM'.P = (P.subgroupOf Q).map π`, `unitaryInd I (σ ∘ π|_P)` is unitarily equivalent
to `unitaryInd IQ' ((unitaryInd IM' σ) ∘ π)`. -/
theorem unitaryInd_stages_of_iwasawaDecomp (I : IwasawaDecomp G) {Q U : Subgroup G}
    (hQc : IsClosed (Q : Set G)) (hUc : IsClosed (U : Set G))
    (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U)
    (IQ' : IwasawaDecomp G) (hIQ' : IQ'.P = Q)
    (IM' : IwasawaDecomp M) (hIM' : IM'.P = (I.P.subgroupOf Q).map π)
    (σ : UnitaryRep ↥IM'.P) :
    let πP : ↥I.P →* ↥IM'.P :=
      (π.comp (Subgroup.inclusion hPQ)).codRestrict _ fun x =>
        hIM'.symm ▸ ⟨⟨x, hPQ x.property⟩, x.property, rfl⟩
    let hπPc : Continuous πP :=
      (hπ.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
    let πQ : ↥IQ'.P →* M := π.comp (subgroupEquivOfEqCME hIQ').toMonoidHom
    let hπQc : Continuous πQ := hπ.continuous.comp (subgroupEquivOfEqCME hIQ').continuous
    (unitaryInd I (σ.comap πP hπPc)).IsEquivalent
      (unitaryInd IQ' ((unitaryInd IM' σ).comap πQ hπQc)) := by
  intro πP hπPc πQ hπQc
  let IQ := I.of_le hQc hPQ
  let IM := I.quotientDecomp hQc hPQ hUP hπ hker
  let ePM : ↥IM.P ≃ₜ* ↥IM'.P := subgroupEquivOfEqCME hIM'.symm
  let σ₀ : UnitaryRep ↥IM.P := σ.comap ePM.toMonoidHom ePM.continuous
  have h1 := unitaryInd_stages I hQc hUc hPQ hUP hπ hker σ₀
  have hM : (unitaryInd IM σ₀).IsEquivalent (unitaryInd IM' σ) :=
    (unitaryInd_isEquivalent_of_P_eq (I := IM) (J := IM') hIM'.symm σ₀).trans
      (unitaryInd_isEquivalent_of_isEquivalent IM' ⟨LinearIsometryEquiv.refl ℂ σ.H, fun p v => by
        change σ.ρ (ePM (ePM.symm p)) v = σ.ρ p v; rw [ePM.apply_symm_apply]⟩)
  have hM_comap : ((unitaryInd IM σ₀).comap π hπ.continuous).IsEquivalent
      ((unitaryInd IM' σ).comap π hπ.continuous) := by
    obtain ⟨U, hU⟩ := hM; exact ⟨U, fun q v => hU (π q) v⟩
  have h2 := unitaryInd_isEquivalent_of_isEquivalent IQ hM_comap
  have h3 := unitaryInd_isEquivalent_of_P_eq (I := IQ) (J := IQ') hIQ'.symm
    ((unitaryInd IM' σ).comap π hπ.continuous)
  have h4 : (((unitaryInd IM' σ).comap π hπ.continuous).comap
      (subgroupEquivOfEqCME hIQ').toMonoidHom (subgroupEquivOfEqCME hIQ').continuous).IsEquivalent
      ((unitaryInd IM' σ).comap πQ hπQc) :=
    ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩
  exact h1.trans (h2.trans (h3.trans (unitaryInd_isEquivalent_of_isEquivalent IQ' h4)))

end StagesProof

end GSpinGGP
