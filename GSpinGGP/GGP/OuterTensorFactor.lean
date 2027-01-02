/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.FiniteLengthFixed
import GSpinGGP.Foundations.TemperedSubfactor
import GSpinGGP.Foundations.UnitarySchur
import GSpinGGP.GGP.OuterTensorComap

/-!
# Factorization of an irreducible tempered representation of a product

* `isAdmissible_comapCME_iff`, `isAdmissible_smoothRep_comapCME_iff`: admissibility does not change
  under an isomorphism of groups.
* `exists_isOuterTensor_isTempered`: an irreducible tempered representation of `A × C` with
  admissible smooth part is `μ ⊠ π` with `μ` and `π` irreducible tempered and `π` admissible.
* `IsOuterTensor.exists_isometry_right`: an irreducible representation of a group `D` contained in
  `μ ⊠ π` through a homomorphism `D → C` is contained in `π`.

Unified: no field occurs.  The second statement is for groups with small compact open subgroups.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology

open scoped InnerProductSpace

namespace GSpinGGP

section Admissible

variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

/-- `(π ∘ e)^K = π^{e(K)}`, for all topological groups (`UnitaryRep.fixedSpace_comapCME` is for
locally compact groups with a Borel structure). -/
private theorem fixedSpace_comapCME_aux (e : G ≃ₜ* G') (π : UnitaryRep G') (K : Subgroup G) :
    fixedSpace (π.comapCME e) K = fixedSpace π (K.map (e : G ≃* G').toMonoidHom) :=
  Submodule.ext fun _ =>
    ⟨by rintro hv _ ⟨k, hk, rfl⟩; exact hv k hk, fun hv k hk => hv _ ⟨k, hk, rfl⟩⟩

/-- Admissibility transports along an isomorphism of topological groups. -/
theorem isAdmissible_comapCME_iff (e : G ≃ₜ* G') (π : UnitaryRep G') :
    IsAdmissible (π.comapCME e) ↔ IsAdmissible π := by
  have hmapo : ∀ K : Subgroup G, IsOpen (K : Set G) →
      IsOpen ((K.map (e : G ≃* G').toMonoidHom : Subgroup G') : Set G') := fun K hK => by
    rw [Subgroup.coe_map]
    exact e.toHomeomorph.isOpenMap _ hK
  have hmapc : ∀ K : Subgroup G, IsCompact (K : Set G) →
      IsCompact ((K.map (e : G ≃* G').toMonoidHom : Subgroup G') : Set G') := fun K hK => by
    rw [Subgroup.coe_map]
    exact hK.image e.continuous
  constructor
  · intro h K' hKo hKc
    have := h (K'.comap (e : G ≃* G').toMonoidHom) (hKo.preimage e.continuous)
      (e.toHomeomorph.isCompact_preimage.2 hKc)
    rw [fixedSpace_comapCME_aux, Subgroup.map_comap_eq_self_of_surjective
      (e : G ≃* G').surjective K'] at this
    exact this
  · intro h K hKo hKc
    rw [fixedSpace_comapCME_aux]
    exact h _ (hmapo K hKo) (hmapc K hKc)

/-- Admissibility of the smooth part transports along an isomorphism of topological groups. -/
theorem isAdmissible_smoothRep_comapCME_iff [IsTopologicalGroup G] [IsTopologicalGroup G']
    (e : G ≃ₜ* G') (π : UnitaryRep G') :
    (smoothRep (π.comapCME e)).IsAdmissible ↔ (smoothRep π).IsAdmissible := by
  rw [← isAdmissible_iff_isAdmissible_smoothRep, ← isAdmissible_iff_isAdmissible_smoothRep,
    isAdmissible_comapCME_iff]

end Admissible

/-- **A nonzero intertwining operator from an irreducible representation gives an isometric one**
(Tau Ceti's `exists_unitarilyEquivalent_subrepresentation`).  The target is a representation of a
group `C`, restricted along a homomorphism `ι : D → C`; continuity of `ι` is not used. -/
theorem exists_isometry_of_intertwines {C D : Type*} [Group C] [TopologicalSpace C] [Group D]
    [TopologicalSpace D] {ρ : UnitaryRep D} (hρ : ρ.IsIrreducible) {π : UnitaryRep C} (ι : D →* C)
    (A : ρ.H →L[ℂ] π.H) (hA0 : A ≠ 0) (hA : ∀ d v, A (ρ.ρ d v) = π.ρ (ι d) (A v)) :
    ∃ T : ρ.H →ₗᵢ[ℂ] π.H, ∀ d v, T (ρ.ρ d v) = π.ρ (ι d) (T v) := by
  have : Nontrivial ρ.H := hρ.1
  have hirr : ρ.toContRepresentation.IsTopologicallyIrreducible :=
    (ContRepresentation.isTopologicallyIrreducible_iff_forall_closed_invariant _).2 hρ
  let S : ContIntertwiningMap ρ.toContRepresentation (π.toContRepresentation.restrict ι) :=
    ⟨A, fun d => ContinuousLinearMap.ext fun v => hA d v⟩
  have hS0 : S ≠ 0 := fun h => hA0 (congrArg ContIntertwiningMap.toContinuousLinearMap h)
  obtain ⟨W, hW, -, heq⟩ := hirr.exists_unitarilyEquivalent_subrepresentation ρ.isUnitary
    (π.isUnitary.restrict ι) hS0
  obtain ⟨U, hU⟩ := ContRepresentation.unitarilyEquivalent_iff.1 heq
  exact ⟨W.subtypeₗᵢ.comp U.toLinearIsometry, fun d v => congrArg Subtype.val (hU d v)⟩

/-- The adjoint of `v ↦ w ⊗ v` intertwines `(μ ⊠ π)|_C` with `π`. -/
theorem IsOuterTensor.adjoint_left_rho {A C : Type*} [Group A] [TopologicalSpace A] [Group C]
    [TopologicalSpace C] {μ : UnitaryRep A} {π : UnitaryRep C} {σ : UnitaryRep (A × C)}
    {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H} (hB : IsOuterTensor (MonoidHom.id (A × C)) μ π σ B) (w : μ.H)
    (c : C) (x : σ.H) : ContinuousLinearMap.adjoint (hB.left w) (σ.ρ (1, c) x) =
      π.ρ c (ContinuousLinearMap.adjoint (hB.left w) x) := by
  let L := (hB.leftInt w).adjoint π.isUnitary (σ.isUnitary.restrict _)
  exact DFunLike.congr_fun (L.isIntertwining' c) x

/-- **An irreducible representation contained in `μ ⊠ π` through `ι : D → C` is contained in
`π ∘ ι`**: for a suitable `w` the adjoint of `v ↦ w ⊗ v` does not vanish on it, and a nonzero
intertwining operator on an irreducible representation is a multiple of an isometry. -/
theorem IsOuterTensor.exists_isometry_right {A C D : Type*} [Group A] [TopologicalSpace A]
    [Group C] [TopologicalSpace C] [Group D] [TopologicalSpace D] {μ : UnitaryRep A}
    {π : UnitaryRep C} {σ : UnitaryRep (A × C)} {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H}
    (hB : IsOuterTensor (MonoidHom.id (A × C)) μ π σ B) {ρ : UnitaryRep D} (hρ : ρ.IsIrreducible)
    (ι : D →* C) (T : ρ.H →ₗᵢ[ℂ] σ.H) (hT : ∀ d v, T (ρ.ρ d v) = σ.ρ (1, ι d) (T v)) :
    ∃ T' : ρ.H →ₗᵢ[ℂ] π.H, ∀ d v, T' (ρ.ρ d v) = π.ρ (ι d) (T' v) := by
  have := hρ.1
  let S (w : μ.H) : ρ.H →L[ℂ] π.H :=
    (ContinuousLinearMap.adjoint (hB.left w)) ∘L T.toContinuousLinearMap
  have hSi : ∀ w d v, S w (ρ.ρ d v) = π.ρ (ι d) (S w v) := fun w d v => by
    change ContinuousLinearMap.adjoint (hB.left w) (T (ρ.ρ d v)) =
      π.ρ (ι d) (ContinuousLinearMap.adjoint (hB.left w) (T v))
    rw [hT, hB.adjoint_left_rho]
  obtain ⟨w, hw⟩ : ∃ w, S w ≠ 0 := by
    by_contra! h
    obtain ⟨v, hv⟩ := exists_ne (0 : ρ.H)
    have h0 : innerSL ℂ (T v) = 0 := hB.clm_ext fun w v' => by
      have h1 := ContinuousLinearMap.adjoint_inner_right (hB.left w) v' (T v)
      have h2 : ContinuousLinearMap.adjoint (hB.left w) (T v) = 0 := DFunLike.congr_fun (h w) v
      rw [h2, inner_zero_right, hB.left_apply] at h1
      rw [innerSL_apply_apply, ← inner_conj_symm, ← h1, map_zero]
      rfl
    exact hv (T.injective ((inner_self_eq_zero.1 (DFunLike.congr_fun h0 (T v))).trans
      (map_zero T).symm))
  exact exists_isometry_of_intertwines hρ ι (S w) hw (hSi w)

section Factor

variable {A C : Type}
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
  [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [LocallyCompactSpace C] [T2Space C]
  [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]

/-- **Factorization of an irreducible tempered representation of `A × C`** with admissible smooth
part, for groups with small compact open subgroups. -/
theorem exists_isOuterTensor_isTempered
    (hA : ∀ U ∈ 𝓝 (1 : A), ∃ K : Subgroup A,
      IsOpen (K : Set A) ∧ IsCompact (K : Set A) ∧ (K : Set A) ⊆ U)
    (hC : ∀ U ∈ 𝓝 (1 : C), ∃ K : Subgroup C,
      IsOpen (K : Set C) ∧ IsCompact (K : Set C) ∧ (K : Set C) ⊆ U)
    {σ : UnitaryRep (A × C)} (hσ : IsTempered σ) (hadm : (smoothRep σ).IsAdmissible) :
    ∃ (μ : UnitaryRep A) (π : UnitaryRep C) (B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H),
      IsTempered μ ∧ IsTempered π ∧ (smoothRep π).IsAdmissible ∧
        IsOuterTensor (MonoidHom.id (A × C)) μ π σ B := by
  have hAC : ∀ U ∈ 𝓝 (1 : A × C), ∃ K : Subgroup (A × C),
      IsOpen (K : Set (A × C)) ∧ IsCompact (K : Set (A × C)) ∧ (K : Set (A × C)) ⊆ U := by
    intro U hU
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hU
    obtain ⟨K, hKo, hKc, hK⟩ := hA V hV
    obtain ⟨L, hLo, hLc, hL⟩ := hC W hW
    refine ⟨K.prod L, ?_, ?_, ?_⟩ <;> rw [Subgroup.coe_prod]
    exacts [hKo.prod hLo, hKc.prod hLc, (Set.prod_mono hK hL).trans hVW]
  have hinl : IsProperMap (MonoidHom.inl A C) :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (by fun_prop)
      (fun _ _ h => congrArg Prod.fst h)
      (isClosedMap_prodMk_right 1)).isProperMap
  have hinr : IsProperMap (MonoidHom.inr A C) :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (by fun_prop)
      (fun _ _ h => congrArg Prod.snd h)
      (isClosedMap_prodMk_left 1)).isProperMap
  obtain ⟨π, hπ, hπa, T, hT⟩ := exists_tempered_subfactor_of_commute_mul hC hAC hinr
    (fun m => ⟨(m.1, 1), m.2, Prod.ext (mul_one _).symm (one_mul _).symm,
      fun _ => Prod.ext ((mul_one _).trans (one_mul _).symm) ((one_mul _).trans (mul_one _).symm)⟩)
    hσ hadm
  obtain ⟨μ, B, hμ, hB⟩ := exists_isOuterTensor_of_isIrreducible hσ.1 hπ.1 T hT
  have := hπ.1.1
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq π.H zero_le_one
  let T' : μ.H →ₗᵢ[ℂ] (σ.comap (MonoidHom.inl A C) hinl.continuous).H :=
    ⟨(hB.right v₀).toLinearMap, fun w => (hB.norm_map w v₀).trans (by rw [hv₀, mul_one])⟩
  exact ⟨μ, π, B, ⟨hμ, (hσ.2.comap_leftRegular _ hinl).of_isometry T' fun a w =>
      (hB.map_rho_one_right a w v₀).symm⟩, hπ,
    (isAdmissible_iff_isAdmissible_smoothRep π).1 hπa, hB⟩

end Factor

end GSpinGGP
