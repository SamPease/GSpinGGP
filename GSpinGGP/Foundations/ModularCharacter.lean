/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Haar.Extension
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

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

/-- The modular character is invariant under isomorphisms of topological groups. -/
theorem modularCharacter_continuousMulEquiv {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] (e : G ≃ₜ* H) (g : G) :
    Measure.modularCharacter (e g) = Measure.modularCharacter g := by
  borelize G H
  set μ : Measure G := Measure.haar
  set ν : Measure H := Measure.map e μ
  have : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  have hmeas : Measurable e := e.continuous.measurable
  have h1 : Measure.map (· * e g) ν = Measure.map e (Measure.map (· * g) μ) := by
    rw [Measure.map_map (measurable_mul_const _) hmeas,
      Measure.map_map hmeas (measurable_mul_const _)]
    congr 1; funext x; exact (map_mul e x g).symm
  have h2 : Measure.map (· * e g) ν = Measure.modularCharacter g • ν := by
    rw [h1, Measure.map_right_mul_eq_modularCharacter_smul_of_regular,
      Measure.map_smul _ hmeas.aemeasurable]
  have h3 : Measure.haarScalarFactor (Measure.map (· * e g) ν) ν =
      Measure.haarScalarFactor (Measure.modularCharacter g • ν) ν := by congr 1
  change Measure.modularCharacterFun (e g) = Measure.modularCharacter g
  rw [Measure.modularCharacterFun_eq_haarScalarFactor ν, h3, Measure.haarScalarFactor_smul,
    Measure.haarScalarFactor_self, smul_eq_mul, mul_one]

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
  borelize B C
  set ν : Measure B := H.inducedMeasure Measure.haar Measure.haar
  obtain ⟨f, hfc, hfn, hf1⟩ := exists_continuous_nonneg_pos (1 : B)
  have hfi : ∫ x, f x ∂ν ≠ 0 :=
    (f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc hfn hf1).ne'
  set g : CompactlySupportedContinuousMap B ℝ := ⟨f, hfc⟩
  set gR : CompactlySupportedContinuousMap B ℝ := g.comp (Homeomorph.mulRight b).toCocompactMap
  have hα_symm : ∀ a : A, φ (α.symm a) = b⁻¹ * φ a * b := fun a => by
    have h := hα (α.symm a)
    rw [α.apply_symm_apply] at h
    calc φ (α.symm a) = b⁻¹ * (b * φ (α.symm a) * b⁻¹) * b := by group
      _ = b⁻¹ * φ a * b := by rw [← h]
  have hpush : ∀ c : C, H.pushforward Measure.haar gR c =
      (mulEquivHaarChar α : ℝ) * H.pushforward Measure.haar g (c * ψ b) := fun c => by
    obtain ⟨x, rfl⟩ := H.isOpenQuotientMap.surjective c
    rw [← map_mul, H.pushforward_apply_apply, H.pushforward_apply_apply]
    change ∫ a : A, gR (x * φ a) ∂Measure.haar =
      (mulEquivHaarChar α : ℝ) * ∫ a : A, g ((x * b) * φ a) ∂Measure.haar
    have hfn' : (fun a : A => gR (x * φ a)) = fun a : A => g ((x * b) * φ (α.symm a)) := by
      ext a
      change f ((x * φ a) * b) = f ((x * b) * φ (α.symm a))
      rw [hα_symm a]; group
    rw [hfn']
    have hcont : Continuous (fun a : A => g ((x * b) * φ a)) :=
      g.continuous.comp (continuous_const.mul H.isClosedEmbedding.continuous)
    have hmeas : Measurable (⇑α.symm : A → A) := α.symm.continuous.measurable
    have hmap := mulEquivHaarChar_smul_integral_map (μ := (Measure.haar : Measure A))
      (f := fun a : A => g ((x * b) * φ a)) α.symm
    rw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable,
      mulEquivHaarChar_symm, NNReal.smul_def, NNReal.coe_inv] at hmap
    have hpos : (mulEquivHaarChar α : ℝ) ≠ 0 := (NNReal.coe_pos.2 (mulEquivHaarChar_pos α)).ne'
    calc ∫ a : A, g ((x * b) * φ (α.symm a)) ∂Measure.haar
        = (mulEquivHaarChar α : ℝ) *
            ((mulEquivHaarChar α : ℝ)⁻¹ * ∫ a : A, g ((x * b) * φ (α.symm a)) ∂Measure.haar) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
      _ = (mulEquivHaarChar α : ℝ) * ∫ a : A, g ((x * b) * φ a) ∂Measure.haar := by
          rw [smul_eq_mul] at hmap; rw [hmap]
  have hL : ∫ x, gR x ∂ν = (Measure.modularCharacter b : ℝ) * ∫ x, g x ∂ν := by
    simpa [gR, smul_eq_mul] using
      TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := ν)
        g.continuous g.hasCompactSupport b
  have hR : ∫ x, gR x ∂ν =
      (mulEquivHaarChar α : ℝ) * ((Measure.modularCharacter (ψ b) : ℝ) * ∫ x, g x ∂ν) := by
    rw [H.integral_inducedMeasure, H.integral_inducedMeasure, H.integrate_apply, H.integrate_apply]
    simp_rw [hpush]
    rw [integral_const_mul]
    congr 1
    simpa [smul_eq_mul] using
      TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := (Measure.haar : Measure C))
        (H.pushforward Measure.haar g).continuous (H.pushforward Measure.haar g).hasCompactSupport
        (ψ b)
  have hEq : (Measure.modularCharacter b : ℝ) * ∫ x, g x ∂ν =
      ((Measure.modularCharacter (ψ b) : ℝ) * (mulEquivHaarChar α : ℝ)) * ∫ x, g x ∂ν := by
    linarith [hL, hR]
  exact NNReal.coe_injective (by simpa [NNReal.coe_mul] using mul_right_cancel₀ hfi hEq)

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

/-- Finite product formula for `Fin n`-indexed families of locally compact Hausdorff groups. -/
private theorem modularCharacter_pi_fin : ∀ (n : ℕ) (G : Fin n → Type*)
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)] (x : ∀ i, G i),
    Measure.modularCharacter x = ∏ i, Measure.modularCharacter (x i)
  | 0, G, _, _, _, _, _, x => by
    have : DiscreteTopology (∀ i : Fin 0, G i) := inferInstance
    rw [TauCeti.modularCharacter_eq_one_of_discreteTopology]
    simp
  | n + 1, G, _, _, _, _, _, x => by
    let e : (G 0 × (∀ i : Fin n, G i.succ)) ≃ₜ* (∀ i : Fin (n + 1), G i) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun y => (y 0, fun i => y i.succ)
        left_inv := fun ⟨a, b⟩ => Prod.ext rfl (funext fun i => rfl)
        right_inv := fun y => funext (Fin.cases rfl fun i => rfl)
        map_mul' := fun p q => funext (Fin.cases rfl fun i => rfl)
        continuous_toFun := continuous_pi (Fin.cases continuous_fst fun i =>
          (continuous_apply i).comp continuous_snd)
        continuous_invFun := (continuous_apply 0).prodMk
          (continuous_pi fun i => continuous_apply i.succ) }
    have hx : x = e (x 0, fun i => x i.succ) := (e.right_inv x).symm
    conv_lhs => rw [hx]
    rw [modularCharacter_continuousMulEquiv e, modularCharacter_prod,
      modularCharacter_pi_fin n (fun i => G i.succ), Fin.prod_univ_succ]

/-- **Finite product formula for the modular character**: for a finite family of locally compact
Hausdorff topological groups `G i`, `Δ_{Π i, G i}(x) = ∏ i, Δ_{G i}(x i)`. -/
theorem modularCharacter_pi {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)] (x : ∀ i, G i) :
    Measure.modularCharacter x = ∏ i, Measure.modularCharacter (x i) := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e : (∀ i, G i) ≃ₜ* (∀ k, G (σ k)) :=
    { toMulEquiv := (MulEquiv.piCongrLeft G σ).symm
      continuous_toFun := continuous_pi fun k => continuous_apply (σ k)
      continuous_invFun := continuous_pi fun i => by
        obtain ⟨k, rfl⟩ := σ.surjective i
        change Continuous fun y : (∀ k, G (σ k)) => (Equiv.piCongrLeft G σ y) (σ k)
        simp_rw [Equiv.piCongrLeft_apply_apply]
        exact continuous_apply k }
  rw [← modularCharacter_continuousMulEquiv e, modularCharacter_pi_fin (Fintype.card ι)]
  exact Fintype.prod_equiv σ _ _ fun _ => rfl

/-- **`GL_n(K)` is unimodular** over every locally compact Hausdorff topological field `K`.

Every invertible matrix is a product of diagonal matrices and elementary transvections
(`Matrix.diagonal_transvection_induction_of_det_ne_zero`).  The continuous involutive automorphism
`g ↦ (g⁻¹)ᵀ` inverts every diagonal matrix, forcing `Δ(diag d) = 1`.  If `K` has at least three
elements (`∃ u ≠ 0, 1 + u ≠ 0`), conjugating a transvection `x_{ij}(c)` by diagonal matrices shows
`Δ(x_{ij}(c))² = Δ(x_{ij}(c) x_{ij}(u c)) = Δ(x_{ij}((1 + u) c)) = Δ(x_{ij}(c))`, so
`Δ(x_{ij}(c)) = 1`; if `|K| = 2`, then `GL_n(K)` is finite hence compact, so `Δ ≡ 1`. -/
theorem modularCharacter_GL_eq_one {K ι : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [T2Space K]
    [Fintype ι] [DecidableEq ι] (g : GL ι K) :
    Measure.modularCharacter g = 1 := by
  by_cases hsmall : ∃ u : K, u ≠ 0 ∧ 1 + u ≠ 0
  · obtain ⟨u, hu0, h1u0⟩ := hsmall
    have hcontT : Continuous (Matrix.transpose : Matrix ι ι K → Matrix ι ι K) :=
      continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply i).comp (continuous_apply j)
    -- Continuous involutive automorphism `g ↦ (g⁻¹)ᵀ`.
    have hcontIT : Continuous (Matrix.GeneralLinearGroup.inverseTranspose (n := ι) (A := K)) := by
      rw [Units.isInducing_embedProduct.continuous_iff]
      refine Continuous.prodMk ?_ ?_
      · change Continuous fun x : GL ι K =>
          (((x⁻¹ : GL ι K) : Matrix ι ι K)).transpose
        exact hcontT.comp Units.continuous_coe_inv
      · change Continuous fun x : GL ι K =>
          MulOpposite.op (((Matrix.GeneralLinearGroup.inverseTranspose x)⁻¹ : GL ι K) :
            Matrix ι ι K)
        have hinv : ∀ x : GL ι K,
            (((Matrix.GeneralLinearGroup.inverseTranspose x)⁻¹ : GL ι K) : Matrix ι ι K) =
              ((x : Matrix ι ι K)).transpose := fun x => by
          rw [← map_inv, Matrix.GeneralLinearGroup.coe_inverseTranspose, inv_inv]
        simp_rw [hinv]
        exact MulOpposite.continuous_op.comp (hcontT.comp Units.continuous_val)
    let eIT : GL ι K ≃ₜ* GL ι K :=
      { toMulEquiv := Matrix.GeneralLinearGroup.inverseTranspose
        continuous_toFun := hcontIT
        continuous_invFun := by
          change Continuous (Matrix.GeneralLinearGroup.inverseTranspose (n := ι) (A := K)).symm
          rw [Matrix.GeneralLinearGroup.inverseTranspose_symm]
          exact hcontIT }
    have hdiag : ∀ d : ι → Kˣ,
        Measure.modularCharacter (Matrix.GeneralLinearGroup.diagonal d) = 1 :=
      fun d => by
        have h1 := modularCharacter_continuousMulEquiv eIT (Matrix.GeneralLinearGroup.diagonal d)
        have he : eIT (Matrix.GeneralLinearGroup.diagonal d) =
            (Matrix.GeneralLinearGroup.diagonal d)⁻¹ := by
          change Matrix.GeneralLinearGroup.inverseTranspose _ = _
          rw [TauCeti.inverseTranspose_diagGL, ← map_inv]
          rfl
        rw [he, map_inv] at h1
        have hsq : Measure.modularCharacter (Matrix.GeneralLinearGroup.diagonal d) ^ 2 = 1 := by
          rw [sq]
          conv_lhs => arg 1; rw [← h1]
          exact inv_mul_cancel₀ (Measure.modularCharacterFun_pos _).ne'
        exact (pow_eq_one_iff_of_nonneg bot_le two_ne_zero).mp hsq
    have htrans : ∀ {i j : ι} (hij : i ≠ j) (c : K),
        Measure.modularCharacter (TauCeti.transvectionUnit hij c) = 1 := by
      intro i j hij c
      have hscale : ∀ (w : Kˣ),
          Measure.modularCharacter (TauCeti.transvectionUnit hij ((w : K) * c)) =
            Measure.modularCharacter (TauCeti.transvectionUnit hij c) := fun w => by
        let t : ι → Kˣ := Function.update 1 i w
        have hconj := TauCeti.diagGL_mul_transvectionUnit_mul_inv hij t c
        have hti : (t i : K) = (w : K) := by simp [t]
        have htj : ((t j)⁻¹ : Kˣ) = 1 := by simp [t, hij.symm]
        rw [hti, htj, Units.val_one, mul_one] at hconj
        have hm := congrArg Measure.modularCharacter hconj
        simp only [map_mul, map_inv, hdiag t, one_mul, inv_one, mul_one] at hm
        exact hm.symm
      have hmul : TauCeti.transvectionUnit hij c * TauCeti.transvectionUnit hij (u * c) =
          TauCeti.transvectionUnit hij ((1 + u) * c) := by
        apply Units.ext
        rw [Units.val_mul, TauCeti.coe_transvectionUnit, TauCeti.coe_transvectionUnit,
          TauCeti.coe_transvectionUnit]
        ext a b
        simp only [Matrix.transvection, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.single_apply, Finset.sum_add_distrib, mul_add, add_mul]
        by_cases ha : i = a <;> by_cases hb : j = b
        · subst ha; subst hb; simp [hij.symm]; ring
        · simp [hb]
        · have h0 : ∀ x : ι, (if a = x then (1 : K) else 0) *
              (if i = x ∧ j = b then u * c else 0) = 0 := fun x => by
            split_ifs <;> simp_all
          simp [ha, h0]
        · simp [ha, hb]
      have h1 := congrArg Measure.modularCharacter hmul
      have hu1 := hscale (Units.mk0 u hu0)
      have h1u1 := hscale (Units.mk0 (1 + u) h1u0)
      simp only [Units.val_mk0] at hu1 h1u1
      rw [map_mul, hu1, h1u1] at h1
      exact mul_left_cancel₀ (Measure.modularCharacterFun_pos _).ne' (h1.trans (mul_one _).symm)
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero
      (fun M => ∀ x : GL ι K, (x : Matrix ι ι K) = M → Measure.modularCharacter x = 1)
      g ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
      (fun D hD x hx => ?_) (fun t x hx => ?_) (fun M N hM hN hPM hPN x hx => ?_) g rfl
    · have hD' : ∀ i, D i ≠ 0 := by
        simpa [Matrix.det_diagonal, Finset.prod_ne_zero_iff] using hD
      have hx' : x = Matrix.GeneralLinearGroup.diagonal fun i => Units.mk0 (D i) (hD' i) :=
        Units.ext (by simp [hx])
      rw [hx']; exact hdiag _
    · obtain ⟨i, j, hij, c⟩ := t
      have hx' : x = TauCeti.transvectionUnit hij c :=
        Units.ext (by rw [hx, Matrix.TransvectionStruct.toMatrix_mk, TauCeti.coe_transvectionUnit])
      rw [hx']; exact htrans hij c
    · have hx' : x = Matrix.GeneralLinearGroup.mkOfDetNeZero M hM *
          Matrix.GeneralLinearGroup.mkOfDetNeZero N hN :=
        Units.ext (by rw [hx, Units.val_mul, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
          Matrix.GeneralLinearGroup.val_mkOfDetNeZero])
      rw [hx', map_mul, hPM _ (Matrix.GeneralLinearGroup.val_mkOfDetNeZero M hM),
        hPN _ (Matrix.GeneralLinearGroup.val_mkOfDetNeZero N hN), one_mul]
  · -- `|K| = 2`: every element is `0` or `-1`, so `K` and `GL ι K` are finite, hence compact.
    classical
    push Not at hsmall
    have hKfin : Finite K := by
      refine Finite.of_injective (fun x : K => decide (x = 0)) fun x y hxy => ?_
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · exact hx.trans hy.symm
      · simp [hx, hy] at hxy
      · simp [hx, hy] at hxy
      · have hx1 : x = -1 := eq_neg_of_add_eq_zero_right (hsmall x hx)
        have hy1 : y = -1 := eq_neg_of_add_eq_zero_right (hsmall y hy)
        exact hx1.trans hy1.symm
    have : Finite (GL ι K) := inferInstance
    exact TauCeti.modularCharacter_eq_one_of_mem_of_isCompact (K := ⊤) isCompact_univ trivial

/-- The Haar measure of `GL_n(K)` is right invariant over every locally compact Hausdorff
topological field `K`. -/
theorem isMulRightInvariant_haar_GL {K ι : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [T2Space K]
    [Fintype ι] [DecidableEq ι] [MeasurableSpace (GL ι K)] [BorelSpace (GL ι K)] :
    (Measure.haar : Measure (GL ι K)).IsMulRightInvariant :=
  isMulRightInvariant_haar_of_modularCharacter_eq_one modularCharacter_GL_eq_one

end MeasureTheory.Measure
