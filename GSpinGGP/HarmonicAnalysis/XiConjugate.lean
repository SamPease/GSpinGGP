/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.HarmonicAnalysis.HarishChandraXi
import GSpinGGP.Foundations.ModularCharacter

/-!
# `Ξ` and conjugate parabolic subgroups

For an Iwasawa decomposition `G = P K` and `k ∈ K`, also `G = (k P k⁻¹) K`, and the two
decompositions have the same function `Ξ` (`IwasawaDecomp.xi_conj`).  Since every conjugate of `P`
is of the form `k P k⁻¹`, decompositions with conjugate subgroups `P` (and any compact `K`) have
equivalent functions `Ξ` (`IwasawaDecomp.exists_xi_equiv_of_conj`; Beuzart-Plessis, Astérisque 418,
§1.5, p. 24, remarks without proof that `Ξ^G` is independent of the choices up to equivalence).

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

/-- `ρ` of `G = (k P k⁻¹) K` is `ρ(k⁻¹ ·)`. -/
theorem rho_conj {k : G} (hk : k ∈ I.K) (g : G) : (I.conj hk).rho g = I.rho (k⁻¹ * g) := by
  let e : ↥I.P ≃ₜ* ↥(I.conj hk).P :=
    { toMulEquiv := I.P.equivMapOfInjective _ (MulAut.conj k).injective
      continuous_toFun := ((continuous_const.mul continuous_subtypeVal).mul
        continuous_const).subtype_mk _
      continuous_invFun := by
        refine continuous_induced_rng.2 ?_
        have h : ∀ x : ↥(I.conj hk).P,
            (((I.P.equivMapOfInjective _ (MulAut.conj k).injective).symm x : ↥I.P) : G) =
              k⁻¹ * x * k := fun x => by
          obtain ⟨y, rfl⟩ := (I.P.equivMapOfInjective _ (MulAut.conj k).injective).surjective x
          rw [MulEquiv.symm_apply_apply]
          change (y : G) = k⁻¹ * (k * y * k⁻¹) * k
          group
        exact ((continuous_const.mul continuous_subtypeVal).mul continuous_const).congr
          fun x => (h x).symm }
  have hdec : g = (e (I.iwP (k⁻¹ * g)) : G) * (k * I.iwK (k⁻¹ * g)) := by
    change g = k * (I.iwP (k⁻¹ * g) : G) * k⁻¹ * (k * I.iwK (k⁻¹ * g))
    rw [show k * (I.iwP (k⁻¹ * g) : G) * k⁻¹ * (k * I.iwK (k⁻¹ * g)) =
      k * ((I.iwP (k⁻¹ * g) : G) * I.iwK (k⁻¹ * g)) by group, I.iwP_mul_iwK]
    group
  rw [(I.conj hk).rho_eq_delta (I.K.mul_mem hk (I.iwK _).2) hdec]
  exact congrArg NNReal.toReal (Measure.modularCharacter_continuousMulEquiv e _)

variable [MeasurableSpace G] [BorelSpace G]

/-- **`Ξ` is the same for `G = P K` and `G = (k P k⁻¹) K`**, `k ∈ K`. -/
theorem xi_conj {k : G} (hk : k ∈ I.K) (g : G) : (I.conj hk).xi g = I.xi g := by
  unfold xi
  refine congrArg _ ?_
  simp_rw [rho_conj]
  rw [← integral_mul_left_eq_self (μ := (Measure.haar : Measure ↥I.K))
    (fun x : ↥I.K => Real.sqrt (I.rho ((x : G) * g))) (⟨k, hk⟩⁻¹ : ↥I.K)]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
  rfl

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
