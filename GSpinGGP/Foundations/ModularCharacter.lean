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
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# Modular character of short exact sequences, products, and `GL_n`

General lemmas on `MeasureTheory.Measure.modularCharacter` for locally compact topological groups:

* `MeasureTheory.Measure.modularCharacter_eq_one_of_isMulRightInvariant`: a group carrying a
  right-invariant Haar measure has trivial modular character.
* `MeasureTheory.Measure.isMulRightInvariant_haar_of_modularCharacter_eq_one`: conversely, a group
  with trivial modular character has right-invariant `Measure.haar` (no second countability needed,
  via `Measure.map_right_mul_eq_modularCharacter_smul_of_regular`).
* `MeasureTheory.Measure.modularCharacter_continuousMulEquiv`: invariance of the modular character
  under continuous group isomorphisms.
* `MeasureTheory.Measure.modularCharacter_eq_one_of_zpow_mem_compact`: elements whose `ℤ`-powers
  lie in a compact set have trivial modular character.
* `TopologicalGroup.IsSES.modularCharacter_eq_mul_mulEquivHaarChar`: for a short exact sequence
  `1 → A →^φ B →^ψ C → 1` of locally compact groups with `B` Hausdorff,
  `Δ_B(b) = Δ_C(ψ b) · mulEquivHaarChar (conj_b|_A)` (Bourbaki, *Intégration*, Ch. VII, §2,
  n° 7, Corollary of Prop. 11). Bourbaki's modulus is the inverse of Mathlib's, and his `i_x` is
  `s ↦ x⁻¹ s x`, so both sides are inverted and the formula is the same.
* `TopologicalGroup.IsSES.modularCharacter_eq_mul_mulEquivHaarChar_of_le`: the same formula for
  closed `N ≤ D` inside a topological group and an open quotient map `D → C` with kernel `N`.
* `TopologicalGroup.IsSES.modularCharacter_eq_of_commute`: specialization when `b` commutes with
  `φ(A)`.
* `MeasureTheory.Measure.modularCharacter_prod`, `MeasureTheory.Measure.modularCharacter_pi`:
  product formulas for the modular character.
* `MeasureTheory.Measure.modularCharacter_GL_eq_one`,
  `MeasureTheory.Measure.isMulRightInvariant_haar_GL`: `GL_n(K)` is unimodular over every locally
  compact Hausdorff topological field `K`.
* `GSpinGGP.modularCharacter_eq_one_of_mul_self_mem_center`: `δ(a) = 1` if `a²` is central.
* `GSpinGGP.isMulRightInvariant_of_forall_commute`: a left invariant measure on a commutative group
  is right invariant.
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

/-- The modular character of a locally compact Hausdorff group is trivial at `q` when all powers
`q^k`, `k ∈ ℤ`, lie in a compact set (the closure of `⟨q⟩` is then a compact subgroup). -/
theorem modularCharacter_eq_one_of_zpow_mem_compact {Q : Type*} [Group Q]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [LocallyCompactSpace Q] [T2Space Q] {q : Q}
    {C : Set Q} (hC : IsCompact C) (hq : ∀ k : ℤ, q ^ k ∈ C) :
    Measure.modularCharacter q = 1 :=
  TauCeti.modularCharacter_eq_one_of_mem_of_isCompact
    (K := (Subgroup.zpowers q).topologicalClosure)
    (hC.of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro _ ⟨k, rfl⟩; exact hq k) hC.isClosed))
    (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers q))

end MeasureTheory.Measure

namespace TopologicalGroup.IsSES

/-- **Modular character along a short exact sequence** (Bourbaki, *Intégration*, Ch. VII, §2,
n° 7, Corollary of Prop. 11): for a short exact sequence `1 → A →^φ B →^ψ C → 1` of locally compact
topological groups with `B` Hausdorff, if `α : A ≃ₜ* A` is the automorphism induced by conjugation
by `b : B` (`φ (α a) = b * φ a * b⁻¹`), then `Δ_B(b) = Δ_C(ψ b) · mulEquivHaarChar α`.
Bourbaki's modulus is the inverse of Mathlib's, and his `i_x` is `s ↦ x⁻¹ s x`, so both sides are
inverted and the formula is the same. -/
theorem modularCharacter_eq_mul_mulEquivHaarChar {A B C : Type*} [Group A] [Group B] [Group C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    [LocallyCompactSpace A] [LocallyCompactSpace B] [LocallyCompactSpace C] [T2Space B]
    [MeasurableSpace A] [BorelSpace A]
    {φ : A →* B} {ψ : B →* C} (H : TopologicalGroup.IsSES φ ψ) (b : B) (α : A ≃ₜ* A)
    (hα : ∀ a : A, φ (α a) = b * φ a * b⁻¹) :
    Measure.modularCharacter b = Measure.modularCharacter (ψ b) * mulEquivHaarChar α := by
  -- Step 1: set up a nonnegative compactly supported test function `f` on `B` with `∫ f dν ≠ 0`.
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
  -- Step 2: compute the pushforward of `gR` along `ψ` using `mulEquivHaarChar_smul_integral_map`.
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
  -- Step 3: compare the right-translation formulas on `B` and `C` and cancel `∫ g dν ≠ 0`.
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

/-- **Modular character of a group with a closed normal subgroup**, inside a topological group `G`:
for `N ≤ D ≤ G`, `N` closed, an open quotient homomorphism `ψ : D → C` with kernel `N`, and `y ∈ D`
acting on `N` by the automorphism `α : a ↦ y a y⁻¹`, `Δ_D(y) = Δ_C(ψ y) · mulEquivHaarChar α`. -/
theorem modularCharacter_eq_mul_mulEquivHaarChar_of_le {G C : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [LocallyCompactSpace C] {N D : Subgroup G} [LocallyCompactSpace ↥D] [T2Space ↥D]
    [LocallyCompactSpace ↥N] [MeasurableSpace ↥N] [BorelSpace ↥N]
    (hNc : IsClosed (N : Set G)) (hN : N ≤ D) {ψ : ↥D →* C} (hψ : IsOpenQuotientMap ψ)
    (hker : ∀ y, ψ y = 1 ↔ (y : G) ∈ N) (y : ↥D) (α : ↥N ≃ₜ* ↥N)
    (hα : ∀ a, (α a : G) = y * a * (y : G)⁻¹) :
    Measure.modularCharacter y = Measure.modularCharacter (ψ y) * mulEquivHaarChar α := by
  have H : TopologicalGroup.IsSES (Subgroup.inclusion hN) ψ :=
    { isClosedEmbedding := .inclusion hN (hNc.preimage continuous_subtypeVal)
      isOpenQuotientMap := hψ
      mulExact := fun x => (hker x).trans
        ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨u, rfl⟩; exact u.property⟩ }
  exact H.modularCharacter_eq_mul_mulEquivHaarChar y _ fun a => Subtype.ext (hα a)

/-- **Modular character along a short exact sequence at an element commuting with the kernel**:
for a short exact sequence `1 → A →^φ B →^ψ C → 1` of locally compact topological groups with `B`
Hausdorff, if `b : B` commutes with every `φ a`, then `Δ_B(b) = Δ_C(ψ b)`. -/
theorem modularCharacter_eq_of_commute {A B C : Type*} [Group A] [Group B] [Group C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    [LocallyCompactSpace B] [LocallyCompactSpace C] [T2Space B] {φ : A →* B} {ψ : B →* C}
    (H : TopologicalGroup.IsSES φ ψ) {b : B} (hb : ∀ a : A, Commute (φ a) b) :
    Measure.modularCharacter b = Measure.modularCharacter (ψ b) := by
  have : LocallyCompactSpace A := H.isClosedEmbedding.locallyCompactSpace
  borelize A
  have h := H.modularCharacter_eq_mul_mulEquivHaarChar b (ContinuousMulEquiv.refl A)
    fun a => by
      change φ a = b * φ a * b⁻¹
      rw [← (hb a).eq, mul_inv_cancel_right]
  rwa [mulEquivHaarChar_refl, mul_one] at h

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
`g ↦ (g⁻¹)ᵀ` (`Matrix.GeneralLinearGroup.continuous_inverseTranspose`) inverts every diagonal
matrix, forcing `Δ(diag d) = 1`.  For a transvection `x_{ij}(c)`: if `2 = 0` in `K` then
`x_{ij}(c)² = 1`, while if `2 ≠ 0` then conjugating by `diag(2, 1, …)` maps `x_{ij}(c)` to
`x_{ij}(2 c) = x_{ij}(c)²`, so `TauCeti.modularCharacter_eq_one_of_isConj_mul_self` gives
`Δ(x_{ij}(c)) = 1`. -/
theorem modularCharacter_GL_eq_one {K ι : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [T2Space K]
    [Fintype ι] [DecidableEq ι] (g : GL ι K) :
    Measure.modularCharacter g = 1 := by
  -- Step 1: `Δ = 1` on diagonal matrices via the continuous involution `g ↦ (g⁻¹)ᵀ`.
  let eIT : GL ι K ≃ₜ* GL ι K :=
    { toMulEquiv := Matrix.GeneralLinearGroup.inverseTranspose
      continuous_toFun := Matrix.GeneralLinearGroup.continuous_inverseTranspose
      continuous_invFun := by
        change Continuous (Matrix.GeneralLinearGroup.inverseTranspose (n := ι) (A := K)).symm
        rw [Matrix.GeneralLinearGroup.inverseTranspose_symm]
        exact Matrix.GeneralLinearGroup.continuous_inverseTranspose }
  have hdiag : ∀ d : ι → Kˣ,
      Measure.modularCharacter (Matrix.GeneralLinearGroup.diagonal d) = 1 := fun d => by
    have h1 := modularCharacter_continuousMulEquiv eIT (Matrix.GeneralLinearGroup.diagonal d)
    have he : eIT (Matrix.GeneralLinearGroup.diagonal d) =
        (Matrix.GeneralLinearGroup.diagonal d)⁻¹ := by
      change Matrix.GeneralLinearGroup.inverseTranspose _ = _
      rw [TauCeti.inverseTranspose_diagGL, ← map_inv]; rfl
    rw [he, map_inv] at h1
    have hsq : Measure.modularCharacter (Matrix.GeneralLinearGroup.diagonal d) ^ 2 = 1 := by
      rw [sq]
      conv_lhs => arg 1; rw [← h1]
      exact inv_mul_cancel₀ (Measure.modularCharacterFun_pos _).ne'
    exact (pow_eq_one_iff_of_nonneg bot_le two_ne_zero).mp hsq
  -- Step 2: `Δ = 1` on elementary transvections (`char = 2` vs `char ≠ 2`).
  have htrans : ∀ {i j : ι} (hij : i ≠ j) (c : K),
      Measure.modularCharacter (TauCeti.transvectionUnit hij c) = 1 := by
    intro i j hij c
    by_cases h2 : (2 : K) = 0
    · have hsq : TauCeti.transvectionUnit hij c * TauCeti.transvectionUnit hij c = 1 := by
        rw [← TauCeti.transvectionUnit_add, ← two_mul, h2, zero_mul, TauCeti.transvectionUnit_zero]
      have h1 : Measure.modularCharacter (TauCeti.transvectionUnit hij c) ^ 2 = 1 := by
        rw [sq, ← map_mul, hsq, map_one]
      exact (pow_eq_one_iff_of_nonneg bot_le two_ne_zero).mp h1
    · refine TauCeti.modularCharacter_eq_one_of_isConj_mul_self ?_
      let t : ι → Kˣ := Function.update 1 i (Units.mk0 (2 : K) h2)
      refine isConj_iff.2 ⟨Matrix.GeneralLinearGroup.diagonal t, ?_⟩
      rw [TauCeti.diagGL_mul_transvectionUnit_mul_inv]
      have hti : (t i : K) = 2 := by simp [t]
      have htj : ((t j)⁻¹ : Kˣ) = 1 := by simp [t, hij.symm]
      rw [hti, htj, Units.val_one, mul_one, two_mul, TauCeti.transvectionUnit_add]
  -- Step 3: conclude for all `g : GL ι K` by diagonal–transvection generation.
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

/-- The Haar measure of `GL_n(K)` is right invariant over every locally compact Hausdorff
topological field `K`. -/
theorem isMulRightInvariant_haar_GL {K ι : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [T2Space K]
    [Fintype ι] [DecidableEq ι] [MeasurableSpace (GL ι K)] [BorelSpace (GL ι K)] :
    (Measure.haar : Measure (GL ι K)).IsMulRightInvariant :=
  isMulRightInvariant_haar_of_modularCharacter_eq_one modularCharacter_GL_eq_one

/-- The modular character of a subgroup depends only on the subgroup. -/
theorem modularCharacter_congr {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {P P' : Subgroup G} [LocallyCompactSpace ↥P] [LocallyCompactSpace ↥P']
    (h : P = P') (x : G) (hx : x ∈ P) (hx' : x ∈ P') :
    modularCharacter (⟨x, hx⟩ : ↥P) = modularCharacter (⟨x, hx'⟩ : ↥P') := by
  subst h; rfl

end MeasureTheory.Measure

namespace GSpinGGP

open MeasureTheory.Measure

/-- If `a` is central up to central elements of square `1`, then `a²` is central. -/
theorem mul_self_mem_center_of_sign {G : Type*} [Group G] {a : G}
    (hc : ∀ g, ∃ z ∈ Subgroup.center G, z * z = 1 ∧ g * a = z * a * g) :
    a * a ∈ Subgroup.center G := Subgroup.mem_center_iff.2 fun g => by
  obtain ⟨z, hz, hzz, h⟩ := hc g
  have hz' := Subgroup.mem_center_iff.1 hz a
  calc g * (a * a) = z * a * (g * a) :=
        (mul_assoc _ _ _).symm.trans ((congrArg (· * a) h).trans (mul_assoc _ _ _))
    _ = z * a * (z * a * g) := congrArg (z * a * ·) h
    _ = z * (a * z) * a * g := by group
    _ = z * z * (a * a) * g := by rw [hz']; group
    _ = a * a * g := by rw [hzz, one_mul]

/-- `δ(a) = 1` if `a²` is central. -/
theorem modularCharacter_eq_one_of_mul_self_mem_center {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {a : G} (h : a * a ∈ Subgroup.center G) :
    modularCharacter a = 1 := by
  have h1 := TauCeti.modularCharacter_eq_one_of_mem_center h
  rw [map_mul, ← sq] at h1
  exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 h1

/-- A left invariant measure on a group whose elements commute is right invariant. -/
theorem isMulRightInvariant_of_forall_commute {H : Type*} [Group H] [MeasurableSpace H]
    (hc : ∀ a b : H, Commute a b) (μ : Measure H) [μ.IsMulLeftInvariant] :
    μ.IsMulRightInvariant := by
  refine ⟨fun c => ?_⟩
  have e : (fun a : H => a * c) = (fun a => c * a) := funext fun a => (hc a c).eq
  rw [e]
  exact map_mul_left_eq_self μ c

end GSpinGGP
