import GSpinGGP.GGP.Triple
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Transporting torus integrals

The integrals `∫_{T(F)/A(F)} f` of `m_{geom,s}` (`torusIntegral`, Thesis §6.5) are taken against the
probability Haar measure `probHaar`.  A continuous group isomorphism `e : T ≃ T'` carrying the
scalars onto the scalars induces a continuous isomorphism `T(F)/A(F) ≃ T'(F)/A'(F)` (Tau Ceti
`ContinuousMulEquiv.quotientCongr`), which carries
probability Haar measure to probability Haar measure (uniqueness of Haar measure).  So
`torusIntegral` is transported along `e`, given the pointwise relation of the integrands
(`torusIntegral_eq_of_mulEquiv`).  Used for the stable rearrangement (Thesis (6.7.2)–(6.7.5)).
`exists_nhds_map_eq_probHaar` transports a measure matched with `probHaar` near `0` through a
relation such as `t = e^X` along such isomorphisms.
-/

open MeasureTheory

namespace GSpinGGP

section ProbHaar

variable (Q : Type*) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [MeasurableSpace Q] [BorelSpace Q]

variable {Q}

/-- A continuous group isomorphism of compact groups carries probability Haar measure to
probability Haar measure (`Measure.isHaarMeasure_eq_of_isProbabilityMeasure`). -/
theorem map_probHaar {R : Type*} [CompactSpace Q] [Group R] [TopologicalSpace R]
    [IsTopologicalGroup R] [MeasurableSpace R] [BorelSpace R] [CompactSpace R] (e : Q ≃ₜ* R) :
    (probHaar Q).map e = probHaar R := by
  have : IsProbabilityMeasure ((probHaar Q).map e) :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- `probHaar Q (e⁻¹ t) = probHaar R t` for a continuous group isomorphism `e` of compact groups
(`map_probHaar`). -/
theorem probHaar_preimage {R : Type*} [CompactSpace Q] [Group R] [TopologicalSpace R]
    [IsTopologicalGroup R] [MeasurableSpace R] [BorelSpace R] [CompactSpace R] (e : Q ≃ₜ* R)
    (t : Set R) : probHaar Q (e ⁻¹' t) = probHaar R t := by
  rw [← map_probHaar e]
  exact (MeasurableEquiv.map_apply e.toHomeomorph.toMeasurableEquiv t).symm

/-- **Transport of measures matched with `probHaar` near `0`**: let `e : 𝔞 ≃ₜ 𝔟` be a
homeomorphism with `e 0 = 0`, `E : Q ≃ₜ* R` a continuous isomorphism of compact groups, and
`ρ_Q`, `ρ_R` relations (`t = e^X`) with `ρ_R (E t) (e X) ↔ ρ_Q t X` for `X` near `0`.  If
`μ S = probHaar Q {t | ∃ X ∈ S, ρ_Q t X}` for every measurable `S` in a neighbourhood of `0`,
then `(e_* μ) S' = probHaar R {u | ∃ Y ∈ S', ρ_R u Y}` for every measurable `S'` in a
neighbourhood of `0` (`probHaar_preimage`).  This is how a measure on the Lie algebra of a compact
torus, deduced through `exp` from its probability Haar measure, is carried along an isomorphism of
tori. -/
theorem exists_nhds_map_eq_probHaar {𝔞 𝔟 : Type*} [Zero 𝔞] [Zero 𝔟] [TopologicalSpace 𝔞]
    [TopologicalSpace 𝔟] [MeasurableSpace 𝔞] [OpensMeasurableSpace 𝔞] [MeasurableSpace 𝔟]
    [BorelSpace 𝔟] {R : Type*} [CompactSpace Q] [Group R] [TopologicalSpace R]
    [IsTopologicalGroup R] [MeasurableSpace R] [BorelSpace R] [CompactSpace R]
    (e : 𝔞 ≃ₜ 𝔟) (he : e 0 = 0) (E : Q ≃ₜ* R) {ρQ : Q → 𝔞 → Prop} {ρR : R → 𝔟 → Prop}
    {O : Set 𝔞} (hO : O ∈ nhds 0) (hρ : ∀ t, ∀ X ∈ O, ρR (E t) (e X) ↔ ρQ t X)
    {μ : Measure 𝔞} {U : Set 𝔞} (hU : U ∈ nhds 0)
    (hUS : ∀ S, MeasurableSet S → S ⊆ U → μ S = probHaar Q {t | ∃ X ∈ S, ρQ t X}) :
    ∃ U' ∈ nhds (0 : 𝔟), ∀ S', MeasurableSet S' → S' ⊆ U' →
      μ.map e S' = probHaar R {u | ∃ Y ∈ S', ρR u Y} := by
  have he' : e.symm 0 = 0 := by rw [← he, e.symm_apply_apply]
  refine ⟨e.symm ⁻¹' (U ∩ O), e.symm.continuous.continuousAt.preimage_mem_nhds
    (by rw [he']; exact Filter.inter_mem hU hO), fun S' hS' hS'U => ?_⟩
  have hSU : e ⁻¹' S' ⊆ U ∩ O := fun X hX => by simpa using hS'U hX
  rw [Measure.map_apply e.continuous.measurable hS', hUS _ (e.continuous.measurable hS')
    (hSU.trans Set.inter_subset_left), ← probHaar_preimage E]
  congr 1
  ext t
  constructor
  · rintro ⟨X, hX, ht⟩
    exact ⟨e X, hX, (hρ t X (hSU hX).2).mpr ht⟩
  · rintro ⟨Y, hY, ht⟩
    obtain ⟨X, rfl⟩ := e.surjective Y
    exact ⟨X, hY, (hρ t X (hSU hY).2).mp ht⟩

end ProbHaar

namespace GGPData

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]

/-- **Transport of `torusIntegral`** along a continuous group isomorphism `e : T ≃ T'` carrying the
scalars `A(F) ⊆ T` onto the scalars `A'(F) ⊆ T'`: if the integrands satisfy
`f'(e t) = c · f(t)` on `T` and `f'` is `A'(F)`-invariant on `T'`, then
`∫_{T'/A'} f' = c ∫_{T/A} f` for the probability Haar measures (`map_probHaar`). -/
theorem torusIntegral_eq_of_mulEquiv {d d' : GGPData F} (ψ : NontrivialAddChar F)
    {θ : ↥d.G → ℂ} {θ' : ↥d'.G → ℂ} {T : Subgroup ↥(GSpin d.QW)}
    {T' : Subgroup ↥(GSpin d'.QW)} {s : ℝ} [CompactSpace (d.TorusQuot T)]
    [CompactSpace (d'.TorusQuot T')] (e : ↥T ≃ₜ* ↥T')
    (he : (d.scalarsIn T).map e.toMulEquiv.toMonoidHom = d'.scalarsIn T') (c : ℂ)
    (hrel : ∀ t : ↥T, gammaIntegrand ψ d' θ' T' s (e t : ↥(GSpin d'.QW)) =
      c * gammaIntegrand ψ d θ T s (t : ↥(GSpin d.QW)))
    (hinv : ∀ t a : ↥T', a ∈ d'.scalarsIn T' →
      gammaIntegrand ψ d' θ' T' s ((t * a : ↥T') : ↥(GSpin d'.QW)) =
        gammaIntegrand ψ d' θ' T' s (t : ↥(GSpin d'.QW))) :
    torusIntegral ψ d' θ' T' s = c * torusIntegral ψ d θ T s := by
  let _ : MeasurableSpace (d.TorusQuot T) := borel _
  have _ : BorelSpace (d.TorusQuot T) := ⟨rfl⟩
  let _ : MeasurableSpace (d'.TorusQuot T') := borel _
  have _ : BorelSpace (d'.TorusQuot T') := ⟨rfl⟩
  let E := e.quotientCongr _ _ he
  have hval : ∀ q : d.TorusQuot T,
      gammaIntegrand ψ d' θ' T' s ((Quotient.out (E q) : ↥T') : ↥(GSpin d'.QW)) =
        c * gammaIntegrand ψ d θ T s ((Quotient.out q : ↥T) : ↥(GSpin d.QW)) := by
    intro q
    have hq : ((e (Quotient.out q) : ↥T') : d'.TorusQuot T') = E q := by
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    obtain ⟨a, ha, hout⟩ : ∃ a ∈ d'.scalarsIn T', Quotient.out (E q) = e (Quotient.out q) * a := by
      have h := QuotientGroup.leftRel_apply.mp (Quotient.exact (hq.trans (QuotientGroup.out_eq' _).symm))
      exact ⟨_, h, by group⟩
    rw [hout, hinv _ _ ha, hrel]
  change (∫ q, gammaIntegrand ψ d' θ' T' s ((Quotient.out q : ↥T') : ↥(GSpin d'.QW))
      ∂(probHaar (d'.TorusQuot T'))) =
    c * ∫ q, gammaIntegrand ψ d θ T s ((Quotient.out q : ↥T) : ↥(GSpin d.QW))
      ∂(probHaar (d.TorusQuot T))
  rw [← map_probHaar E, ← integral_const_mul]
  exact ((E.toHomeomorph.measurableEmbedding).integral_map _).trans
    (integral_congr_ae (Filter.Eventually.of_forall hval))

end GGPData

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F] in
/-- A generator `x` of the torus class `c` (`T = T_x`, `x ∈ Γ(G,H)`). -/
noncomputable def gammaGen (d : GGPData F) (c : GammaClass d) : ↥(GSpin d.QW) :=
  (Quot.out c).2.choose

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F] in
theorem gammaGen_spec (d : GGPData F) (c : GammaClass d) :
    d.IsGammaElt (gammaGen d c) ∧ d.torusOf (gammaGen d c) = (Quot.out c).1 :=
  (Quot.out c).2.choose_spec

end GSpinGGP
