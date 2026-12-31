/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.HarmonicAnalysis.HarishChandraXi
import GSpinGGP.Foundations.ModularCharacter
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# Change of the Iwasawa decomposition in `Ξ`

For an Iwasawa decomposition `G = P K` and `k ∈ K`, also `G = (k P k⁻¹) K`, and the two
decompositions have the same function `Ξ` (`IwasawaDecomp.xi_conj`).  Since every conjugate of `P`
is of the form `k P k⁻¹`, decompositions with conjugate subgroups `P` (and any compact `K`) have
equivalent functions `Ξ` (`IwasawaDecomp.exists_xi_equiv_of_conj`; Beuzart-Plessis, Astérisque 418,
§1.5, p. 24, remarks without proof that `Ξ^G` is independent of the choices up to equivalence).

`IwasawaDecomp.xi_map` compares the functions `Ξ` of two groups along a homomorphism.

The results are for general locally compact groups.
-/

noncomputable section

open MeasureTheory

namespace GSpinGGP

namespace IwasawaDecomp

variable {G : Type*} [Group G] [TopologicalSpace G] (I : IwasawaDecomp G)

/-- The Iwasawa decomposition `G = (k P k⁻¹) K` for `k ∈ K`. -/
def conj [IsTopologicalGroup G] {k : G} (hk : k ∈ I.K) : IwasawaDecomp G where
  P := I.P.map (MulAut.conj k).toMonoidHom
  K := I.K
  isClosed_P := (Homeomorph.mulLeft k |>.trans (Homeomorph.mulRight k⁻¹)).isClosedMap _ I.isClosed_P
  isCompact_K := I.isCompact_K
  mul_eq g := by
    obtain ⟨p, hp, k', hk', h⟩ := I.mul_eq (k⁻¹ * g)
    refine ⟨k * p * k⁻¹, ⟨p, hp, rfl⟩, k * k', I.K.mul_mem hk hk', ?_⟩
    rw [inv_mul_eq_iff_eq_mul] at h
    rw [h]; group

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

variable [MeasurableSpace G] [BorelSpace G]

/-- **Haar averages along a continuous surjection of compact groups**: for compact topological
groups `K₁, K₂` with `K₂` second countable, a continuous surjective homomorphism `ψ : K₁ →* K₂`,
and a continuous function `h : K₂ → E` into a normed space, the normalized Haar average of `h`
over `K₂` equals the normalized Haar average of `h ∘ ψ` over `K₁`. -/
theorem average_haar_comp {K₁ K₂ E : Type*} [Group K₁] [TopologicalSpace K₁]
    [IsTopologicalGroup K₁] [CompactSpace K₁] [MeasurableSpace K₁] [BorelSpace K₁]
    [Group K₂] [TopologicalSpace K₂] [IsTopologicalGroup K₂] [CompactSpace K₂]
    [SecondCountableTopology K₂] [MeasurableSpace K₂] [BorelSpace K₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : K₁ →* K₂) (hψ : Continuous ψ) (hψs : Function.Surjective ψ)
    {h : K₂ → E} (hh : Continuous h) :
    ((Measure.haar : Measure K₂) Set.univ).toReal⁻¹ • ∫ k : K₂, h k ∂Measure.haar =
      ((Measure.haar : Measure K₁) Set.univ).toReal⁻¹ • ∫ k : K₁, h (ψ k) ∂Measure.haar := by
  have : (Measure.map ψ (Measure.haar : Measure K₁)).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure Measure.haar ψ hψ hψs
  set ν := Measure.map ψ (Measure.haar : Measure K₁) with hν
  have hc : (Measure.haar : Measure K₂) = Measure.haarScalarFactor Measure.haar ν • ν :=
    Measure.isMulLeftInvariant_eq_smul _ _
  set c := Measure.haarScalarFactor (Measure.haar : Measure K₂) ν
  have hc0 : (c : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.2 (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne'
  have hint : ∫ k : K₂, h k ∂ν = ∫ k : K₁, h (ψ k) ∂Measure.haar :=
    integral_map hψ.measurable.aemeasurable hh.aestronglyMeasurable
  have huniv : ν Set.univ = (Measure.haar : Measure K₁) Set.univ := by
    rw [hν, Measure.map_apply hψ.measurable MeasurableSet.univ, Set.preimage_univ]
  rw [hc, integral_smul_nnreal_measure, hint, Measure.smul_apply, huniv, NNReal.smul_def,
    ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_inv,
    smul_smul, mul_assoc, mul_comm ((Measure.haar : Measure K₁) Set.univ).toReal⁻¹,
    ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]

omit [LocallyCompactSpace G] in
/-- **Averages over `K` along a homomorphism (normed-space valued)**: for `φ : G → M` continuous
with `K' = φ(K)`, the average over `K'` of a continuous `h : M → E` equals the average over `K`
of `h ∘ φ`. -/
theorem average_K_comp_smul {M E : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : IwasawaDecomp M) (φ : G →* M) (hφ : Continuous φ) (hK : J.K = I.K.map φ)
    {h : M → E} (hh : Continuous h) :
    ((Measure.haar : Measure ↥J.K) Set.univ).toReal⁻¹ • ∫ k : ↥J.K, h k ∂Measure.haar =
      ((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ • ∫ k : ↥I.K, h (φ k) ∂Measure.haar := by
  have hKmem : ∀ k : ↥I.K, φ k ∈ J.K := fun k => hK ▸ Subgroup.mem_map_of_mem φ k.2
  let ψ : ↥I.K →* ↥J.K := (φ.comp I.K.subtype).codRestrict J.K hKmem
  have hψ : Continuous ψ := (hφ.comp continuous_subtypeVal).subtype_mk _
  have hψs : Function.Surjective ψ := fun ⟨x, hx⟩ => by
    obtain ⟨k, hk, rfl⟩ := hK ▸ hx
    exact ⟨⟨k, hk⟩, rfl⟩
  have : SecondCountableTopology ↥J.K :=
    TopologicalSpace.Subtype.secondCountableTopology (J.K : Set M)
  exact average_haar_comp ψ hψ hψs (hh.comp continuous_subtypeVal)

omit [LocallyCompactSpace G] in
/-- **Averages over `K` along a homomorphism**: for `φ : G → M` continuous with `K' = φ(K)`, the
average over `K'` of a continuous function `h` is the average over `K` of `h ∘ φ`. -/
theorem average_K_comp {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (J : IwasawaDecomp M) (φ : G →* M) (hφ : Continuous φ) (hK : J.K = I.K.map φ)
    {h : M → ℝ} (hh : Continuous h) :
    ((Measure.haar : Measure ↥J.K) Set.univ).toReal⁻¹ * ∫ k : ↥J.K, h k ∂Measure.haar =
      ((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ * ∫ k : ↥I.K, h (φ k) ∂Measure.haar :=
  I.average_K_comp_smul J φ hφ hK hh

/-- **`Ξ` along a homomorphism**: let `G = P K`, `M = P' K'` and `φ : G → M` a continuous
homomorphism with `φ(P) ⊆ P'`, `δ_{P'} ∘ φ = δ_P` on `P` and `K' = φ(K)`.  Then `Ξ^M ∘ φ = Ξ^G`. -/
theorem xi_map {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (J : IwasawaDecomp M) (φ : G →* M) (hφ : Continuous φ) (hP : ∀ p : ↥I.P, φ p ∈ J.P)
    (hδ : ∀ p : ↥I.P, J.delta ⟨φ p, hP p⟩ = I.delta p) (hK : J.K = I.K.map φ) (g : G) :
    J.xi (φ g) = I.xi g := by
  have hrho : ∀ x, J.rho (φ x) = I.rho x := fun x => by
    have h : φ x = φ (I.iwP x) * φ (I.iwK x) := by rw [← map_mul, I.iwP_mul_iwK]
    rw [J.rho_eq_delta (p := ⟨φ (I.iwP x), hP _⟩) (hK ▸ Subgroup.mem_map_of_mem φ (I.iwK x).2) h,
      hδ]
    rfl
  refine (I.average_K_comp J φ hφ hK (h := fun m => Real.sqrt (J.rho (m * φ g)))
    (Real.continuous_sqrt.comp (J.continuous_rho.comp
      (continuous_id.mul continuous_const)))).trans ?_
  simp only [← map_mul, hrho]
  rfl

/-- **`Ξ` is the same for `G = P K` and `G = (k P k⁻¹) K`**, `k ∈ K`. -/
theorem xi_conj [SecondCountableTopology G] {k : G} (hk : k ∈ I.K) (g : G) :
    (I.conj hk).xi g = I.xi g := by
  have hK : I.K = I.K.map (MulAut.conj k).toMonoidHom := by
    ext x
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    exact ⟨fun h => I.K.mul_mem (I.K.mul_mem (I.K.inv_mem hk) h) hk, fun h => by
      simpa [mul_assoc] using I.K.mul_mem (I.K.mul_mem hk h) (I.K.inv_mem hk)⟩
  let e : ↥I.P ≃ₜ* ↥(I.conj hk).P := (TauCeti.ContinuousAut.conj k).subgroupMap I.P
  have h := I.xi_map (I.conj hk) (MulAut.conj k).toMonoidHom
    (TauCeti.ContinuousAut.conj k).continuous (fun p => (e p).2)
    (fun p => congrArg NNReal.toReal (e.modularCharacter_apply p)) hK g
  rw [← h]
  exact (((I.conj hk).xi_mul_right_mem_K (k * g) (I.K.inv_mem hk)).trans
    ((I.conj hk).xi_mul_left_mem_K hk g)).symm

/-- **Conjugate parabolics give equivalent `Ξ`**: if `J.P = y I.P y⁻¹`, then
`c Ξ_J ≤ Ξ_I ≤ C Ξ_J`, for any compact `I.K`, `J.K`. -/
theorem exists_xi_equiv_of_conj [T2Space G] [SecondCountableTopology G] (J : IwasawaDecomp G)
    {y : G} (hP : J.P = I.P.map (MulAut.conj y).toMonoidHom) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g, c * J.xi g ≤ I.xi g ∧ I.xi g ≤ C * J.xi g := by
  obtain ⟨p, hp, k, hk, h⟩ := I.mul_eq y⁻¹
  have hy : y = k⁻¹ * p⁻¹ := by rw [← mul_inv_rev, ← h, inv_inv]
  have hP' : (I.conj (I.K.inv_mem hk)).P = J.P := by
    rw [hP]
    change I.P.map _ = I.P.map _
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨p * q * p⁻¹, I.P.mul_mem (I.P.mul_mem hp hq) (I.P.inv_mem hp), by rw [hy]; group⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨p⁻¹ * q * p, I.P.mul_mem (I.P.mul_mem (I.P.inv_mem hp) hq) hp, by rw [hy]; group⟩
  obtain ⟨c, C, hc, hC, h⟩ := (I.conj (I.K.inv_mem hk)).exists_xi_equiv J hP'
  exact ⟨c, C, hc, hC, fun g => by simpa only [xi_conj] using h g⟩

end IwasawaDecomp

end GSpinGGP
