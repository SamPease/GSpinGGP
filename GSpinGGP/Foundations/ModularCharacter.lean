/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Haar.Extension
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Modular character of short exact sequences, products, and `GL_n`

General lemmas on `MeasureTheory.Measure.modularCharacter` for locally compact topological groups:

* `MeasureTheory.Measure.modularCharacter_eq_one_of_isMulRightInvariant`: a group carrying a
  right-invariant Haar measure has trivial modular character.
* `MeasureTheory.Measure.isMulRightInvariant_haar_of_modularCharacter_eq_one`: conversely, a group
  with trivial modular character has right-invariant `Measure.haar` (no second countability needed,
  via `Measure.map_right_mul_eq_modularCharacter_smul_of_regular`).
* `TopologicalGroup.IsSES.modularCharacter_eq_mul_mulEquivHaarChar`: for a short exact sequence
  `1 → A →^φ B →^ψ C → 1` of locally compact groups with `B` Hausdorff,
  `Δ_B(b) = Δ_C(ψ b) · mulEquivHaarChar (conj_b|_A)` (Bourbaki, *Intégration*, Ch. VII, §2,
  n° 9, Prop. 14).
* `TopologicalGroup.IsSES.modularCharacter_eq_of_commute`: specialization when `b` commutes with
  `φ(A)`.
* `MeasureTheory.Measure.modularCharacter_prod`, `MeasureTheory.Measure.modularCharacter_pi`:
  product formulas for the modular character.
* `MeasureTheory.Measure.modularCharacter_GL_eq_one`,
  `MeasureTheory.Measure.isMulRightInvariant_haar_GL`: `GL_n(K)` is unimodular over every locally
  compact Hausdorff topological field `K`.
-/

noncomputable section

open MeasureTheory Topology

namespace MeasureTheory.Measure

/-- A locally compact group admitting a right-invariant Haar measure has trivial modular
character. -/
theorem modularCharacter_eq_one_of_isMulRightInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (g : G) :
    Measure.modularCharacter g = 1 := by
  simp [TauCeti.modularCharacter_apply, Measure.modularCharacterFun_eq_haarScalarFactor μ g,
    map_mul_right_eq_self]

/-- A locally compact group with trivial modular character has right-invariant `Measure.haar`. -/
theorem isMulRightInvariant_haar_of_modularCharacter_eq_one {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (h : ∀ g : G, Measure.modularCharacter g = 1) :
    (Measure.haar : Measure G).IsMulRightInvariant :=
  ⟨fun g => by rw [Measure.map_right_mul_eq_modularCharacter_smul_of_regular, h g, one_smul]⟩

end MeasureTheory.Measure

namespace TopologicalGroup.IsSES

/-- **Modular character along a short exact sequence** (Bourbaki, *Intégration*, Ch. VII, §2,
n° 9, Prop. 14): for a short exact sequence `1 → A →^φ B →^ψ C → 1` of locally compact topological
groups with `B` Hausdorff, if `α : A ≃ₜ* A` is the automorphism induced by conjugation by `b : B`
(`φ (α a) = b * φ a * b⁻¹`), then `Δ_B(b) = Δ_C(ψ b) · mulEquivHaarChar α`. -/
theorem modularCharacter_eq_mul_mulEquivHaarChar {A B C : Type*} [Group A] [Group B] [Group C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    [LocallyCompactSpace A] [LocallyCompactSpace B] [LocallyCompactSpace C] [T2Space B]
    [MeasurableSpace A] [BorelSpace A]
    {φ : A →* B} {ψ : B →* C} (H : TopologicalGroup.IsSES φ ψ) (b : B) (α : A ≃ₜ* A)
    (hα : ∀ a : A, φ (α a) = b * φ a * b⁻¹) :
    Measure.modularCharacter b = Measure.modularCharacter (ψ b) * mulEquivHaarChar α := by
  sorry

/-- **Modular character along a short exact sequence at an element commuting with the kernel**:
for a short exact sequence `1 → A →^φ B →^ψ C → 1` of locally compact topological groups with `B`
Hausdorff, if `b : B` commutes with every `φ a`, then `Δ_B(b) = Δ_C(ψ b)`.

Proof: on `B`, the induced Haar measure `ν = H.inducedMeasure haar haar` integrates `f ∈ C_c(B)` as
`∫_C (H.pushforward haar f) d(haar)`.  Since `b` commutes with `φ(A)`, the pushforward of
`x ↦ f (x * b)` is `c ↦ (H.pushforward haar f) (c * ψ b)`.  Comparing the right-translation
formulas (`TauCeti.integral_mul_right_eq_modularCharacter_smul`) on `B` and `C` for a nonnegative
`f ∈ C_c(B)` with `∫ f dν > 0` gives `Δ_B(b) = Δ_C(ψ b)`. -/
theorem modularCharacter_eq_of_commute {A B C : Type*} [Group A] [Group B] [Group C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    [LocallyCompactSpace B] [LocallyCompactSpace C] [T2Space B] {φ : A →* B} {ψ : B →* C}
    (H : TopologicalGroup.IsSES φ ψ) {b : B} (hb : ∀ a : A, Commute (φ a) b) :
    Measure.modularCharacter b = Measure.modularCharacter (ψ b) := by
  have : LocallyCompactSpace A := H.isClosedEmbedding.locallyCompactSpace
  borelize A B C
  set ν : Measure B := H.inducedMeasure Measure.haar Measure.haar
  obtain ⟨f, hfc, hfn, hf1⟩ := exists_continuous_nonneg_pos (1 : B)
  have hfi : ∫ x, f x ∂ν ≠ 0 :=
    (f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc hfn hf1).ne'
  set g : CompactlySupportedContinuousMap B ℝ := ⟨f, hfc⟩
  set gR : CompactlySupportedContinuousMap B ℝ := g.comp (Homeomorph.mulRight b).toCocompactMap
  have hpush : ∀ c : C, H.pushforward Measure.haar gR c =
      H.pushforward Measure.haar g (c * ψ b) := fun c => by
    obtain ⟨x, rfl⟩ := H.isOpenQuotientMap.surjective c
    rw [← map_mul, H.pushforward_apply_apply, H.pushforward_apply_apply]
    congr 1
    ext a
    change f ((x * φ a) * b) = f ((x * b) * φ a)
    rw [mul_assoc, (hb a).eq, ← mul_assoc]
  have hL : ∫ x, gR x ∂ν = (Measure.modularCharacter b : ℝ) * ∫ x, g x ∂ν := by
    simpa [gR, smul_eq_mul] using
      TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := ν)
        g.continuous g.hasCompactSupport b
  have hR : ∫ x, gR x ∂ν = (Measure.modularCharacter (ψ b) : ℝ) * ∫ x, g x ∂ν := by
    rw [H.integral_inducedMeasure, H.integral_inducedMeasure, H.integrate_apply, H.integrate_apply]
    simp_rw [hpush]
    simpa [smul_eq_mul] using
      TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := (Measure.haar : Measure C))
        (H.pushforward Measure.haar g).continuous (H.pushforward Measure.haar g).hasCompactSupport
        (ψ b)
  exact NNReal.coe_injective (mul_right_cancel₀ hfi (hL.symm.trans hR))

end TopologicalGroup.IsSES

namespace MeasureTheory.Measure

/-- **Product formula for the modular character**: for locally compact Hausdorff topological groups
`G` and `H`, `Δ_{G × H}(g, h) = Δ_G(g) · Δ_H(h)`.

Proved by applying `TopologicalGroup.IsSES.modularCharacter_eq_of_commute` to the two split short
exact sequences `1 → G → G × H → H → 1` and `1 → H → G × H → G → 1`. -/
theorem modularCharacter_prod {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [T2Space G] [T2Space H] (p : G × H) :
    Measure.modularCharacter p = Measure.modularCharacter p.1 * Measure.modularCharacter p.2 := by
  have hSES₁ : TopologicalGroup.IsSES (MonoidHom.inl G H) (MonoidHom.snd G H) :=
    { isClosedEmbedding := by
        refine ⟨⟨Topology.IsInducing.of_comp (continuous_id.prodMk continuous_const)
          continuous_fst Topology.IsInducing.id, fun _ _ h => congrArg Prod.fst h⟩, ?_⟩
        convert isClosed_univ.prod (isClosed_singleton (x := (1 : H))) using 1
        ext ⟨g, h⟩
        simp [MonoidHom.inl, eq_comm]
      isOpenQuotientMap := isOpenQuotientMap_snd
      mulExact := fun ⟨g, h⟩ => by simp [MonoidHom.inl, MonoidHom.snd, eq_comm] }
  have hSES₂ : TopologicalGroup.IsSES (MonoidHom.inr G H) (MonoidHom.fst G H) :=
    { isClosedEmbedding := by
        refine ⟨⟨Topology.IsInducing.of_comp (continuous_const.prodMk continuous_id)
          continuous_snd Topology.IsInducing.id, fun _ _ h => congrArg Prod.snd h⟩, ?_⟩
        convert (isClosed_singleton (x := (1 : G))).prod isClosed_univ using 1
        ext ⟨g, h⟩
        simp [MonoidHom.inr, eq_comm]
      isOpenQuotientMap := isOpenQuotientMap_fst
      mulExact := fun ⟨g, h⟩ => by simp [MonoidHom.inr, MonoidHom.fst, eq_comm] }
  have h1 : Measure.modularCharacter (p.1, (1 : H)) = Measure.modularCharacter p.1 :=
    hSES₂.modularCharacter_eq_of_commute fun h => by
      change ((1 : G), h) * (p.1, (1 : H)) = (p.1, (1 : H)) * ((1 : G), h)
      simp
  have h2 : Measure.modularCharacter ((1 : G), p.2) = Measure.modularCharacter p.2 :=
    hSES₁.modularCharacter_eq_of_commute fun g => by
      change (g, (1 : H)) * ((1 : G), p.2) = ((1 : G), p.2) * (g, (1 : H))
      simp
  have hp : p = (p.1, (1 : H)) * ((1 : G), p.2) := by ext <;> simp
  conv_lhs => rw [hp]
  rw [map_mul, h1, h2]

/-- **Finite product formula for the modular character**: for a finite family of locally compact
Hausdorff topological groups `G i`, `Δ_{Π i, G i}(x) = ∏ i, Δ_{G i}(x i)`. -/
theorem modularCharacter_pi {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)] (x : ∀ i, G i) :
    Measure.modularCharacter x = ∏ i, Measure.modularCharacter (x i) := by
  sorry

/-- **`GL_n(K)` is unimodular** over every locally compact Hausdorff topological field `K`. -/
theorem modularCharacter_GL_eq_one {K ι : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [T2Space K]
    [Fintype ι] [DecidableEq ι] (g : GL ι K) :
    Measure.modularCharacter g = 1 := by
  sorry

/-- The Haar measure of `GL_n(K)` is right invariant over every locally compact Hausdorff
topological field `K`. -/
theorem isMulRightInvariant_haar_GL {K ι : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [T2Space K]
    [Fintype ι] [DecidableEq ι] [MeasurableSpace (GL ι K)] [BorelSpace (GL ι K)] :
    (Measure.haar : Measure (GL ι K)).IsMulRightInvariant :=
  isMulRightInvariant_haar_of_modularCharacter_eq_one modularCharacter_GL_eq_one

end MeasureTheory.Measure
