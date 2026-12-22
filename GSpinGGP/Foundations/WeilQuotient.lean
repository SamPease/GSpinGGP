/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.WeilBind
import GSpinGGP.Foundations.HaarNormalQuotient

/-!
# Weil quotient measures under products and central extensions

General operations on Weil quotient measures (`IsWeilMeasure`) for locally compact, Hausdorff,
second countable topological groups:

* **Restriction of a short exact sequence to a preimage subgroup**: for a short exact sequence
  `1 → K → D → G → 1` (`TopologicalGroup.IsSES`) and a closed subgroup `HG ≤ G`, the restriction
  `1 → K → HG.comap π → HG → 1` is again a short exact sequence (`TopologicalGroup.IsSES.comap`),
  and `π` induces a homeomorphism `(HG.comap π)\D ≃ₜ HG\G` (`CosetSpace.quotHomeomorphOfSES`).
* **Bruhat lift**: for a short exact sequence `1 → A → B → C → 1` with Haar measure `μA` on `A`,
  every `f ∈ C_c(C)` is the fibre integral `b ↦ ∫_A Φ(b · φ a) dμA(a)` of some `Φ ∈ C_c(B)`
  (`exists_pushforward_eq_of_isSES`, using `TopologicalGroup.IsSES.pushforward`).
* **Central-extension Weil descent**: for a central short exact sequence `1 → K → D → G → 1`, a
  closed subgroup `HG ≤ G` with preimage `S = HG.comap π`, compatible quotient formulas for
  `(μD, μG, μK)` and `(μS, μH, μK)`, and a Weil measure `mD` on `S\D` for `(μD, μS)`, the
  pushforward of `mD` along `S\D ≃ₜ HG\G` is a Weil measure on `HG\G` for `(μG, μH)`
  (`isWeilMeasure_map_of_isSES_central`).
* **Product of Weil measures**: the product of two Weil measures pushed forward along
  `CosetSpace.prodHomeomorph : ι₁(S₁)\Γ₁ × ι₂(S₂)\Γ₂ ≃ₜ (ι₁ × ι₂)(S₁ × S₂)\(Γ₁ × Γ₂)` is a Weil
  measure for the product Haar measures (`isWeilMeasure_prod`).
* **Descent from a central quotient when the fibre has mass `1`**: for closed subgroups
  `N ≤ T ≤ G` with `N` central in `G`, a Haar measure `mG` on `G/N` satisfying the quotient formula
  for `(μG, μN)`, and a Weil measure `mT` on `N\T` for `(μT, μN)` of total mass `1`, the
  pushforward of `mG` along `G/N → T\G` is a Weil measure on `T\G` for `(μG, μT)`
  (`isWeilMeasure_map_quotient_of_compact_prob`).
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped ENNReal

namespace GSpinGGP

/-! ## 1. Restriction of short exact sequences and induced coset homeomorphisms -/

section SESComap

variable {K D G : Type*} [Group K] [Group D] [Group G]
  [TopologicalSpace K] [TopologicalSpace D] [TopologicalSpace G]

/-- The restriction of `ψ : D →* G` to `HG.comap ψ →* HG`. -/
def _root_.TopologicalGroup.IsSES.comapProj {φ : K →* D} {ψ : D →* G}
    (_H : TopologicalGroup.IsSES φ ψ) (HG : Subgroup G) : ↥(HG.comap ψ) →* ↥HG :=
  (ψ.comp (HG.comap ψ).subtype).codRestrict HG fun s => s.property

/-- The inclusion `K →* HG.comap ψ` for a short exact sequence `1 → K → D → G → 1`. -/
def _root_.TopologicalGroup.IsSES.comapIncl {φ : K →* D} {ψ : D →* G}
    (H : TopologicalGroup.IsSES φ ψ) (HG : Subgroup G) : K →* ↥(HG.comap ψ) :=
  φ.codRestrict (HG.comap ψ) fun k => by
    rw [Subgroup.mem_comap, H.mulExact.apply_apply_eq_one]
    exact HG.one_mem

/-- The restricted projection `HG.comap ψ →* HG` of a short exact sequence is an open quotient
map. -/
theorem _root_.TopologicalGroup.IsSES.isOpenQuotientMap_comap {φ : K →* D} {ψ : D →* G}
    (H : TopologicalGroup.IsSES φ ψ) (HG : Subgroup G) :
    IsOpenQuotientMap (H.comapProj HG) := by
  refine ⟨fun h => ?_, ?_, fun U hU => ?_⟩
  · obtain ⟨d, hd⟩ := H.isOpenQuotientMap.surjective h.val
    exact ⟨⟨d, by rw [Subgroup.mem_comap, hd]; exact h.property⟩, Subtype.ext hd⟩
  · exact (H.isOpenQuotientMap.continuous.comp continuous_subtypeVal).subtype_mk _
  · obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    have heq : H.comapProj HG '' (Subtype.val ⁻¹' V) = Subtype.val ⁻¹' (ψ '' V) := by
      ext h
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s.val, hs, rfl⟩
      · rintro ⟨d, hdV, hd⟩
        refine ⟨⟨d, by rw [Subgroup.mem_comap, hd]; exact h.property⟩, hdV, Subtype.ext hd⟩
    rw [heq]
    exact (H.isOpenQuotientMap.isOpenMap V hV).preimage continuous_subtypeVal

/-- **Restricting a short exact sequence to a preimage subgroup**: for closed `HG ≤ G`,
`1 → K → HG.comap ψ → HG → 1` is a short exact sequence of topological groups. -/
theorem _root_.TopologicalGroup.IsSES.comap {φ : K →* D} {ψ : D →* G}
    (H : TopologicalGroup.IsSES φ ψ) {HG : Subgroup G} (hHG : IsClosed (HG : Set G)) :
    TopologicalGroup.IsSES (H.comapIncl HG) (H.comapProj HG) where
  isClosedEmbedding := by
    have hcl : IsClosed (HG.comap ψ : Set D) := hHG.preimage H.isOpenQuotientMap.continuous
    exact (IsClosedEmbedding.of_comp_iff hcl.isClosedEmbedding_subtypeVal).1 H.isClosedEmbedding
  isOpenQuotientMap := H.isOpenQuotientMap_comap HG
  mulExact s := by
    constructor
    · intro hs
      have hs1 : ψ s.val = 1 := congrArg Subtype.val hs
      obtain ⟨k, hk⟩ := (H.mulExact s.val).1 hs1
      exact ⟨k, Subtype.ext hk⟩
    · rintro ⟨k, rfl⟩
      exact Subtype.ext (H.mulExact.apply_apply_eq_one k)

/-- **Induced homeomorphism of coset spaces** `(HG.comap ψ)\D ≃ₜ HG\G` for a short exact sequence
`1 → K → D → G → 1`. -/
def CosetSpace.quotHomeomorphOfSES [IsTopologicalGroup D] [IsTopologicalGroup G]
    {φ : K →* D} {ψ : D →* G} (H : TopologicalGroup.IsSES φ ψ) (HG : Subgroup G) :
    CosetSpace (HG.comap ψ).subtype ≃ₜ CosetSpace HG.subtype := by
  have hrel : ∀ d₁ d₂ : D,
      QuotientGroup.rightRel (HG.comap ψ).subtype.range d₁ d₂ ↔
        QuotientGroup.rightRel HG.subtype.range (ψ d₁) (ψ d₂) := fun d₁ d₂ => by
    rw [CosetSpace.rel_iff, CosetSpace.rel_iff]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨⟨ψ s.val, s.property⟩, by rw [hs, map_mul]; rfl⟩
    · rintro ⟨h, hh⟩
      have hmem : d₂ * d₁⁻¹ ∈ HG.comap ψ := by
        rw [Subgroup.mem_comap, map_mul, map_inv, hh, mul_inv_cancel_right]
        exact h.property
      exact ⟨⟨d₂ * d₁⁻¹, hmem⟩, by simp⟩
  let f : CosetSpace (HG.comap ψ).subtype → CosetSpace HG.subtype :=
    Quotient.lift (fun d => CosetSpace.mk HG.subtype (ψ d)) fun d₁ d₂ h =>
      (CosetSpace.mk_eq_mk_iff _ _ _).2 ((hrel d₁ d₂).1 h)
  let g : CosetSpace HG.subtype → CosetSpace (HG.comap ψ).subtype :=
    Quotient.lift (fun x => CosetSpace.mk (HG.comap ψ).subtype
        (Function.surjInv H.isOpenQuotientMap.surjective x)) fun x₁ x₂ h => by
      refine (CosetSpace.mk_eq_mk_iff _ _ _).2 ((hrel _ _).2 ?_)
      rwa [Function.surjInv_eq H.isOpenQuotientMap.surjective,
        Function.surjInv_eq H.isOpenQuotientMap.surjective]
  let e : CosetSpace (HG.comap ψ).subtype ≃ CosetSpace HG.subtype :=
    { toFun := f
      invFun := g
      left_inv := fun q => by
        induction q using CosetSpace.ind with
        | h d =>
          refine (CosetSpace.mk_eq_mk_iff _ _ _).2 ((hrel _ _).2 ?_)
          rw [Function.surjInv_eq H.isOpenQuotientMap.surjective]
      right_inv := fun q => by
        induction q using CosetSpace.ind with
        | h x =>
          change CosetSpace.mk HG.subtype (ψ (Function.surjInv H.isOpenQuotientMap.surjective x)) =
            CosetSpace.mk HG.subtype x
          rw [Function.surjInv_eq H.isOpenQuotientMap.surjective] }
  have hcont : Continuous e :=
    CosetSpace.continuous_of_comp_mk (HG.comap ψ).subtype
      ((CosetSpace.continuous_mk HG.subtype).comp H.isOpenQuotientMap.continuous)
  have hopen : IsOpenMap e := fun U hU => by
    rw [← (CosetSpace.isOpenQuotientMap_mk HG.subtype).isQuotientMap.isOpen_preimage]
    have hpre : CosetSpace.mk HG.subtype ⁻¹' (e '' U) =
        ψ '' (CosetSpace.mk (HG.comap ψ).subtype ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨q, hq, hqx⟩
        induction q using CosetSpace.ind with
        | h d =>
          obtain ⟨h, hh⟩ := (CosetSpace.rel_iff HG.subtype _ _).1
            ((CosetSpace.mk_eq_mk_iff HG.subtype _ _).1 hqx)
          obtain ⟨s, hs⟩ := H.isOpenQuotientMap.surjective h.val
          have hsS : s ∈ HG.comap ψ := by rw [Subgroup.mem_comap, hs]; exact h.property
          refine ⟨s * d, ?_, by rw [map_mul, hs]; exact hh.symm⟩
          change CosetSpace.mk (HG.comap ψ).subtype (s * d) ∈ U
          have heq : CosetSpace.mk (HG.comap ψ).subtype (s * d) =
              CosetSpace.mk (HG.comap ψ).subtype d :=
            ((CosetSpace.mk_eq_mk_iff _ _ _).2
              ((CosetSpace.rel_iff _ _ _).2 ⟨(⟨s, hsS⟩ : ↥(HG.comap ψ)), rfl⟩)).symm
          rwa [heq]
      · rintro ⟨d, hd, rfl⟩
        exact ⟨CosetSpace.mk (HG.comap ψ).subtype d, hd, rfl⟩
    rw [hpre]
    exact H.isOpenQuotientMap.isOpenMap _ (hU.preimage (CosetSpace.continuous_mk _))
  exact
    { toEquiv := e
      continuous_toFun := hcont
      continuous_invFun := continuous_def.2 fun U hU => by
        change IsOpen (e.symm ⁻¹' U)
        rw [← Equiv.image_eq_preimage_symm]
        exact hopen U hU }

@[simp] theorem CosetSpace.quotHomeomorphOfSES_mk [IsTopologicalGroup D] [IsTopologicalGroup G]
    {φ : K →* D} {ψ : D →* G} (H : TopologicalGroup.IsSES φ ψ) (HG : Subgroup G) (d : D) :
    CosetSpace.quotHomeomorphOfSES H HG (CosetSpace.mk (HG.comap ψ).subtype d) =
      CosetSpace.mk HG.subtype (ψ d) := rfl

end SESComap

/-! ## 2. Bruhat lift and central-extension Weil descent -/

section BruhatLift

variable {A B C : Type*} [Group A] [Group B] [Group C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
  [LocallyCompactSpace B] [T2Space B]
  [MeasurableSpace A] [BorelSpace A]

/-- **Bruhat lift for a short exact sequence**: for `1 → A → B → C → 1` with a Haar measure `μA`
on `A`, every continuous compactly supported `f : C → ℝ` is the fibre integral of a continuous
compactly supported `Φ : B → ℝ`. -/
theorem exists_pushforward_eq_of_isSES {φ : A →* B} {ψ : B →* C}
    (H : TopologicalGroup.IsSES φ ψ) (μA : Measure A) [μA.IsHaarMeasure]
    {f : C → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ Φ : B → ℝ, Continuous Φ ∧ HasCompactSupport Φ ∧
      ∀ b : B, ∫ a, Φ (b * φ a) ∂μA = f (ψ b) := by
  have : LocallyCompactSpace A := H.isClosedEmbedding.locallyCompactSpace
  have : T2Space A := H.isClosedEmbedding.t2Space
  -- Cover `tsupport f` by `ψ '' L` for a compact `L ⊆ B`.
  choose N hNc hN using fun c : C =>
    exists_compact_mem_nhds (Function.surjInv H.isOpenQuotientMap.surjective c)
  obtain ⟨t, ht⟩ := hfc.isCompact.elim_finite_subcover (fun c => ψ '' interior (N c))
    (fun c => H.isOpenQuotientMap.isOpenMap _ isOpen_interior) fun c _ =>
      Set.mem_iUnion.2 ⟨c, Function.surjInv H.isOpenQuotientMap.surjective c,
        mem_interior_iff_mem_nhds.2 (hN c), Function.surjInv_eq H.isOpenQuotientMap.surjective c⟩
  let L : Set B := ⋃ c ∈ t, N c
  have hLc : IsCompact L := t.isCompact_biUnion fun c _ => hNc c
  have hLcov : tsupport f ⊆ ψ '' L := fun c hc => by
    obtain ⟨c', hc', b, hb, rfl⟩ : ∃ c' ∈ t, c ∈ ψ '' interior (N c') := by simpa using ht hc
    exact ⟨b, Set.mem_biUnion hc' (interior_subset hb), rfl⟩
  -- Cutoff `χ ∈ C_c(B, [0, 1])` equal to `1` on `L`, and its fibre integral `P`.
  obtain ⟨χ, hχ1, -, hχc, hχ01⟩ :=
    exists_continuous_one_zero_of_isCompact hLc isClosed_empty (Set.disjoint_empty _)
  let χc : CompactlySupportedContinuousMap B ℝ := ⟨χ, hχc⟩
  let P : CompactlySupportedContinuousMap C ℝ := H.pushforward μA χc
  have hPpos : ∀ c ∈ tsupport f, 0 < P c := by
    intro c hc
    obtain ⟨b₀, hb₀, rfl⟩ := hLcov hc
    rw [TopologicalGroup.IsSES.pushforward_apply_apply]
    have hemb : IsClosedEmbedding fun a : A => b₀ * φ a :=
      (Homeomorph.mulLeft b₀).isClosedEmbedding.comp H.isClosedEmbedding
    have hc_a : Continuous fun a : A => χ (b₀ * φ a) := χ.continuous.comp hemb.continuous
    have hcs_a : HasCompactSupport fun a : A => χ (b₀ * φ a) := hχc.comp_isClosedEmbedding hemb
    exact hc_a.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs_a (fun a => (hχ01 _).1)
      (x := 1) (by change χ (b₀ * φ 1) ≠ 0; rw [map_one, mul_one, hχ1 hb₀]; exact one_ne_zero)
  -- Normalize `f ∘ ψ` against `P ∘ ψ`.
  let Φ : B → ℝ := fun b => if P (ψ b) = 0 then 0 else (f (ψ b) / P (ψ b)) * χ b
  have hΦcont : Continuous Φ := continuous_iff_continuousAt.2 fun b₀ => by
    by_cases hP0 : P (ψ b₀) = 0
    · have hnot : ψ b₀ ∉ tsupport f := fun hm => (hPpos _ hm).ne' hP0
      have hU : IsOpen (ψ ⁻¹' (tsupport f)ᶜ) :=
        (isClosed_tsupport f).isOpen_compl.preimage H.isOpenQuotientMap.continuous
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hU.mem_nhds hnot] with b hb
      have hfb : f (ψ b) = 0 := image_eq_zero_of_notMem_tsupport hb
      simp [Φ, hfb]
    · have hPψ : Continuous fun b : B => P (ψ b) := P.continuous.comp H.isOpenQuotientMap.continuous
      have hU : IsOpen {b : B | P (ψ b) ≠ 0} := isOpen_ne.preimage hPψ
      have hg : ContinuousAt (fun b : B => (f (ψ b) / P (ψ b)) * χ b) b₀ :=
        (((hf.comp H.isOpenQuotientMap.continuous).continuousAt.div hPψ.continuousAt hP0).mul
          χ.continuous.continuousAt)
      refine hg.congr ?_
      filter_upwards [hU.mem_nhds hP0] with b hb
      simp [Φ, hb]
  have hΦcs : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact hχc.isCompact fun b hb =>
      subset_tsupport χ fun h0 => hb (by simp [Φ, h0])
  refine ⟨Φ, hΦcont, hΦcs, fun b => ?_⟩
  have hψa : ∀ a : A, ψ (b * φ a) = ψ b := fun a => by
    rw [map_mul, H.mulExact.apply_apply_eq_one, mul_one]
  by_cases hP0 : P (ψ b) = 0
  · have hnot : ψ b ∉ tsupport f := fun hm => (hPpos _ hm).ne' hP0
    have hfb : f (ψ b) = 0 := image_eq_zero_of_notMem_tsupport hnot
    have h0 : ∀ a : A, Φ (b * φ a) = 0 := fun a => by simp [Φ, hψa a, hP0]
    simp [h0, hfb]
  · have hval : ∀ a : A, Φ (b * φ a) = (f (ψ b) / P (ψ b)) * χ (b * φ a) := fun a => by
      simp [Φ, hψa a, hP0]
    simp_rw [hval]
    rw [integral_const_mul]
    have hPeq : ∫ a, χ (b * φ a) ∂μA = P (ψ b) := (H.pushforward_apply_apply μA χc b).symm
    rw [hPeq, div_mul_cancel₀ _ hP0]

end BruhatLift

section CentralDescent

variable {K D G : Type*} [Group K] [Group D] [Group G]
  [TopologicalSpace K] [TopologicalSpace D] [TopologicalSpace G]
  [IsTopologicalGroup K] [IsTopologicalGroup D] [IsTopologicalGroup G]
  [LocallyCompactSpace D] [T2Space D]
  [MeasurableSpace K] [BorelSpace K] [MeasurableSpace D]
  [MeasurableSpace G] [BorelSpace G]

/-- **Central-extension Weil descent**: for a central short exact sequence `1 → K → D → G → 1`,
a closed subgroup `HG ≤ G` with preimage `S = HG.comap π`, compatible quotient formulas for
`(μD, μG, μK)` and `(μS, μH, μK)`, and a Weil measure `mD` on `S\D` for `(μD, μS)`, the
pushforward of `mD` along any homeomorphism `ē : S\D ≃ₜ HG\G` induced by `π` is a Weil measure on
`HG\G` for `(μG, μH)`. -/
theorem isWeilMeasure_map_of_isSES_central {ιK : K →* D} {π : D →* G}
    (H : TopologicalGroup.IsSES ιK π) (hcent : ∀ k d, ιK k * d = d * ιK k)
    {HG : Subgroup G} (hHG : IsClosed (HG : Set G))
    {μK : Measure K} [μK.IsHaarMeasure]
    {μD : Measure D} {μG : Measure G}
    (hDG : ∀ s : G → D, (∀ g, π (s g) = g) →
      ∀ Φ : D → ℝ, Continuous Φ → HasCompactSupport Φ →
        ∫ d, Φ d ∂μD = ∫ g, ∫ k, Φ (s g * ιK k) ∂μK ∂μG)
    {μS : Measure ↥(HG.comap π)} {μH : Measure ↥HG} [μH.IsMulRightInvariant]
    (hSH : ∀ s : ↥HG → ↥(HG.comap π), (∀ h, H.comapProj HG (s h) = h) →
      ∀ ψ : ↥(HG.comap π) → ℝ, Continuous ψ → HasCompactSupport ψ →
        ∫ u, ψ u ∂μS = ∫ h, ∫ k, ψ (s h * H.comapIncl HG k) ∂μK ∂μH)
    {mD : Measure (CosetSpace (HG.comap π).subtype)}
    (hmD : IsWeilMeasure (HG.comap π).subtype μD μS mD)
    (ē : CosetSpace (HG.comap π).subtype ≃ₜ CosetSpace HG.subtype)
    (hē : ∀ d, ē (CosetSpace.mk (HG.comap π).subtype d) = CosetSpace.mk HG.subtype (π d)) :
    IsWeilMeasure HG.subtype μG μH (mD.map ē) := by
  intro f hf hfc
  obtain ⟨Φ, hΦ, hΦc, hΦeq⟩ := exists_pushforward_eq_of_isSES H μK hf hfc
  let sG : G → D := Function.surjInv H.isOpenQuotientMap.surjective
  have hsG : ∀ g, π (sG g) = g := Function.surjInv_eq H.isOpenQuotientMap.surjective
  let sH : ↥HG → ↥(HG.comap π) := Function.surjInv (H.isOpenQuotientMap_comap HG).surjective
  have hsH : ∀ h, H.comapProj HG (sH h) = h :=
    Function.surjInv_eq (H.isOpenQuotientMap_comap HG).surjective
  have hScl : IsClosed (HG.comap π : Set D) := hHG.preimage H.isOpenQuotientMap.continuous
  calc ∫ g, f g ∂μG
      = ∫ g, ∫ k, Φ (sG g * ιK k) ∂μK ∂μG := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        dsimp only
        rw [hΦeq (sG g), hsG g]
    _ = ∫ d, Φ d ∂μD := (hDG sG hsG Φ hΦ hΦc).symm
    _ = ∫ q, ∫ u, Φ ((u : D) * CosetSpace.out (HG.comap π).subtype q) ∂μS ∂mD :=
        hmD Φ hΦ hΦc
    _ = ∫ q, ∫ h, f ((h : G) * CosetSpace.out HG.subtype (ē q)) ∂μH ∂mD := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
        dsimp only
        let d₀ := CosetSpace.out (HG.comap π).subtype q
        have hemb : IsClosedEmbedding fun u : ↥(HG.comap π) => (u : D) * d₀ :=
          (Homeomorph.mulRight d₀).isClosedEmbedding.comp hScl.isClosedEmbedding_subtypeVal
        have hψ : Continuous fun u : ↥(HG.comap π) => Φ ((u : D) * d₀) :=
          hΦ.comp hemb.continuous
        have hψc : HasCompactSupport fun u : ↥(HG.comap π) => Φ ((u : D) * d₀) :=
          hΦc.comp_isClosedEmbedding hemb
        change ∫ u : ↥(HG.comap π), Φ ((u : D) * d₀) ∂μS = _
        rw [hSH sH hsH _ hψ hψc]
        have hinner : ∀ h : ↥HG,
            ∫ k, Φ (((sH h * H.comapIncl HG k : ↥(HG.comap π)) : D) * d₀) ∂μK =
              f ((h : G) * π d₀) := fun h => by
          have he : ∀ k : K,
              ((sH h * H.comapIncl HG k : ↥(HG.comap π)) : D) * d₀ =
                ((sH h : D) * d₀) * ιK k := fun k => by
            change ((sH h : D) * ιK k) * d₀ = _
            rw [mul_assoc, hcent k d₀, ← mul_assoc]
          simp_rw [he]
          rw [hΦeq ((sH h : D) * d₀), map_mul]
          have hsh : π (sH h : D) = (h : G) := congrArg Subtype.val (hsH h)
          rw [hsh]
        simp_rw [hinner]
        have heq : ē q = CosetSpace.mk HG.subtype (π d₀) := by
          conv_lhs => rw [← CosetSpace.mk_out (HG.comap π).subtype q]
          exact hē d₀
        rw [heq]
        exact (integral_fibre_out_mk HG.subtype μH f (π d₀)).symm
    _ = ∫ q', ∫ h, f ((h : G) * CosetSpace.out HG.subtype q') ∂μH ∂(mD.map ē) :=
        (ē.measurableEmbedding.integral_map
          (g := fun q' => ∫ h, f ((h : G) * CosetSpace.out HG.subtype q') ∂μH)).symm

end CentralDescent

/-! ## 3. Product of Weil measures -/

section ProductWeil

variable {S₁ Γ₁ S₂ Γ₂ : Type*} [Group S₁] [Group Γ₁] [Group S₂] [Group Γ₂]
  [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁] [TopologicalSpace Γ₂] [IsTopologicalGroup Γ₂]

/-- **Homeomorphism `(ι₁(S₁)\Γ₁) × (ι₂(S₂)\Γ₂) ≃ₜ (ι₁ × ι₂)(S₁ × S₂)\(Γ₁ × Γ₂)`**. -/
def CosetSpace.prodHomeomorph (ι₁ : S₁ →* Γ₁) (ι₂ : S₂ →* Γ₂) :
    (CosetSpace ι₁ × CosetSpace ι₂) ≃ₜ CosetSpace (ι₁.prodMap ι₂) := by
  have hrel : ∀ (x₁ y₁ : Γ₁) (x₂ y₂ : Γ₂),
      (QuotientGroup.rightRel ι₁.range x₁ y₁ ∧ QuotientGroup.rightRel ι₂.range x₂ y₂) ↔
        QuotientGroup.rightRel (ι₁.prodMap ι₂).range (x₁, x₂) (y₁, y₂) := fun x₁ y₁ x₂ y₂ => by
    rw [CosetSpace.rel_iff, CosetSpace.rel_iff, CosetSpace.rel_iff]
    constructor
    · rintro ⟨⟨s₁, h₁⟩, ⟨s₂, h₂⟩⟩
      exact ⟨(s₁, s₂), Prod.ext h₁ h₂⟩
    · rintro ⟨⟨s₁, s₂⟩, h⟩
      exact ⟨⟨s₁, (Prod.ext_iff.1 h).1⟩, ⟨s₂, (Prod.ext_iff.1 h).2⟩⟩
  let toF : CosetSpace ι₁ × CosetSpace ι₂ → CosetSpace (ι₁.prodMap ι₂) :=
    fun p => Quotient.liftOn₂ p.1 p.2 (fun g₁ g₂ => CosetSpace.mk (ι₁.prodMap ι₂) (g₁, g₂))
      fun a₁ a₂ b₁ b₂ h₁ h₂ =>
        (CosetSpace.mk_eq_mk_iff _ _ _).2 ((hrel a₁ b₁ a₂ b₂).1 ⟨h₁, h₂⟩)
  let invF : CosetSpace (ι₁.prodMap ι₂) → CosetSpace ι₁ × CosetSpace ι₂ :=
    Quotient.lift (fun g => (CosetSpace.mk ι₁ g.1, CosetSpace.mk ι₂ g.2)) fun a b h => by
      have ⟨h₁, h₂⟩ := (hrel a.1 b.1 a.2 b.2).2 h
      exact Prod.ext ((CosetSpace.mk_eq_mk_iff _ _ _).2 h₁)
        ((CosetSpace.mk_eq_mk_iff _ _ _).2 h₂)
  let e : (CosetSpace ι₁ × CosetSpace ι₂) ≃ CosetSpace (ι₁.prodMap ι₂) :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨q₁, q₂⟩ => by
        induction q₁ using CosetSpace.ind with
        | h g₁ =>
          induction q₂ using CosetSpace.ind with
          | h g₂ => rfl
      right_inv := fun q => by
        induction q using CosetSpace.ind with
        | h g => rfl }
  have hprod : IsOpenQuotientMap (Prod.map (CosetSpace.mk ι₁) (CosetSpace.mk ι₂)) :=
    (CosetSpace.isOpenQuotientMap_mk ι₁).prodMap (CosetSpace.isOpenQuotientMap_mk ι₂)
  have hcont : Continuous e :=
    hprod.continuous_comp_iff.1 (CosetSpace.continuous_mk (ι₁.prodMap ι₂))
  have hcont_inv : Continuous e.symm :=
    CosetSpace.continuous_of_comp_mk (ι₁.prodMap ι₂)
      (((CosetSpace.continuous_mk ι₁).comp continuous_fst).prodMk
        ((CosetSpace.continuous_mk ι₂).comp continuous_snd))
  exact
    { toEquiv := e
      continuous_toFun := hcont
      continuous_invFun := hcont_inv }

@[simp] theorem CosetSpace.prodHomeomorph_mk (ι₁ : S₁ →* Γ₁) (ι₂ : S₂ →* Γ₂) (g₁ : Γ₁) (g₂ : Γ₂) :
    CosetSpace.prodHomeomorph ι₁ ι₂ (CosetSpace.mk ι₁ g₁, CosetSpace.mk ι₂ g₂) =
      CosetSpace.mk (ι₁.prodMap ι₂) (g₁, g₂) := rfl

variable [LocallyCompactSpace Γ₁] [T2Space Γ₁] [SecondCountableTopology Γ₁]
  [MeasurableSpace Γ₁] [BorelSpace Γ₁]
  [LocallyCompactSpace Γ₂] [T2Space Γ₂] [SecondCountableTopology Γ₂]
  [MeasurableSpace Γ₂] [BorelSpace Γ₂]
  [TopologicalSpace S₁] [IsTopologicalGroup S₁] [SecondCountableTopology S₁]
  [MeasurableSpace S₁] [BorelSpace S₁]
  [TopologicalSpace S₂] [IsTopologicalGroup S₂] [SecondCountableTopology S₂]
  [MeasurableSpace S₂] [BorelSpace S₂]

/-- **Product of Weil measures**: for Weil measures `m₁`, `m₂` on `ι₁(S₁)\Γ₁`, `ι₂(S₂)\Γ₂`, the
pushforward of `m₁ × m₂` along `e : (ι₁(S₁)\Γ₁) × (ι₂(S₂)\Γ₂) ≃ₜ (ι₁ × ι₂)(S₁ × S₂)\(Γ₁ × Γ₂)` is
a Weil measure for `ν₁ × ν₂` and `μ₁ × μ₂`. -/
theorem isWeilMeasure_prod {ι₁ : S₁ →* Γ₁} {ι₂ : S₂ →* Γ₂}
    (hι₁ : Continuous ι₁) (hemb₁ : IsClosedEmbedding ι₁)
    (hι₂ : Continuous ι₂) (hemb₂ : IsClosedEmbedding ι₂)
    {ν₁ : Measure Γ₁} [ν₁.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν₁]
    {μ₁ : Measure S₁} [μ₁.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ₁] [μ₁.IsMulRightInvariant]
    {m₁ : Measure (CosetSpace ι₁)} (hm₁ : IsWeilMeasure ι₁ ν₁ μ₁ m₁)
    {ν₂ : Measure Γ₂} [ν₂.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν₂]
    {μ₂ : Measure S₂} [μ₂.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ₂] [μ₂.IsMulRightInvariant]
    {m₂ : Measure (CosetSpace ι₂)} (hm₂ : IsWeilMeasure ι₂ ν₂ μ₂ m₂)
    (e : (CosetSpace ι₁ × CosetSpace ι₂) ≃ₜ CosetSpace (ι₁.prodMap ι₂))
    (he : ∀ g₁ g₂, e (CosetSpace.mk ι₁ g₁, CosetSpace.mk ι₂ g₂) =
      CosetSpace.mk (ι₁.prodMap ι₂) (g₁, g₂)) :
    IsWeilMeasure (ι₁.prodMap ι₂) (ν₁.prod ν₂) (μ₁.prod μ₂) ((m₁.prod m₂).map e) := by
  have : LocallyCompactSpace S₁ := hemb₁.locallyCompactSpace
  have : LocallyCompactSpace S₂ := hemb₂.locallyCompactSpace
  have : IsClosed (ι₁.range : Set Γ₁) := by rw [MonoidHom.coe_range]; exact hemb₁.isClosed_range
  have : IsClosed (ι₂.range : Set Γ₂) := by rw [MonoidHom.coe_range]; exact hemb₂.isClosed_range
  have hemb : IsClosedEmbedding (ι₁.prodMap ι₂) := hemb₁.prodMap hemb₂
  have : IsFiniteMeasureOnCompacts m₁ := hm₁.isFiniteMeasureOnCompacts hι₁ hemb₁
  have : IsFiniteMeasureOnCompacts m₂ := hm₂.isFiniteMeasureOnCompacts hι₂ hemb₂
  have : SigmaFinite m₁ := inferInstance
  have : SigmaFinite m₂ := inferInstance
  have : SigmaFinite μ₁ := inferInstance
  have : SigmaFinite μ₂ := inferInstance
  have : SigmaFinite ν₁ := inferInstance
  have : SigmaFinite ν₂ := inferInstance
  refine isWeilMeasure_of_lintegral_eq hemb fun φ hφ hφc hφ0 => ?_
  set f : Γ₁ × Γ₂ → ℝ≥0∞ := fun p => ENNReal.ofReal (φ p)
  have hfc : Continuous f := ENNReal.continuous_ofReal.comp hφ
  -- Partial integral over `Γ₂` lies in `C_c(Γ₁)`.
  set ψ : Γ₁ → ℝ := fun g₁ => ∫ g₂, φ (g₁, g₂) ∂ν₂
  have hfib : ∀ g₁ : Γ₁, Integrable (fun g₂ => φ (g₁, g₂)) ν₂ := fun g₁ => by
    have he2 : IsClosedEmbedding fun g₂ : Γ₂ => (g₁, g₂) :=
      ⟨isEmbedding_prodMkRight g₁, by
        convert (isClosed_singleton (x := g₁)).prod isClosed_univ using 1
        ext ⟨a, b⟩; simp [eq_comm]⟩
    exact (hφ.comp he2.continuous).integrable_of_hasCompactSupport (hφc.comp_isClosedEmbedding he2)
  have hzero : ∀ g₁ g₂, φ (g₁, g₂) ≠ 0 → (g₁, g₂) ∈ tsupport φ := fun g₁ g₂ h =>
    subset_tsupport φ (Function.mem_support.2 h)
  have hψ : Continuous ψ := by
    rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support (f := fun g₁ g₂ => φ (g₁, g₂))
      (hφc.image continuous_snd) hφ.continuousOn fun g₁ g₂ _ hg₂ => ?_
    by_contra h
    exact hg₂ ⟨_, hzero g₁ g₂ h, rfl⟩
  have hψc : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (hφc.image continuous_fst) fun g₁ hg₁ => ?_
    have : (fun g₂ => φ (g₁, g₂)) = 0 := funext fun g₂ => by
      by_contra h
      exact hg₁ ⟨_, hzero g₁ g₂ h, rfl⟩
    simp only [ψ, this]
    exact integral_zero Γ₂ ℝ
  have hψ0 : 0 ≤ ψ := fun g₁ => integral_nonneg fun g₂ => hφ0 _
  have hΨ : ∀ g₁, ∫⁻ g₂, f (g₁, g₂) ∂ν₂ = ENNReal.ofReal (ψ g₁) := fun g₁ =>
    (ofReal_integral_eq_lintegral_ofReal (hfib g₁)
      (Filter.Eventually.of_forall fun g₂ => hφ0 _)).symm
  -- Rewrite the inner `Γ₂`-integral via `hm₂.lintegral_eq` for every fixed `g₁`.
  have hinner2 : ∀ g₁ : Γ₁,
      ∫⁻ g₂, f (g₁, g₂) ∂ν₂ =
        ∫⁻ q₂, ∫⁻ s₂, f (g₁, ι₂ s₂ * CosetSpace.out ι₂ q₂) ∂μ₂ ∂m₂ := fun g₁ => by
    have he2 : IsClosedEmbedding fun g₂ : Γ₂ => (g₁, g₂) :=
      ⟨isEmbedding_prodMkRight g₁, by
        convert (isClosed_singleton (x := g₁)).prod isClosed_univ using 1
        ext ⟨a, b⟩; simp [eq_comm]⟩
    exact hm₂.lintegral_eq hemb₂ (fun g₂ => φ (g₁, g₂)) (hφ.comp he2.continuous)
      (hφc.comp_isClosedEmbedding he2) (fun g₂ => hφ0 (g₁, g₂))
  -- Joint measurability of `(s₁, q₂) ↦ ∫⁻ s₂, f (ι₁ s₁ * out q₁, ι₂ s₂ * out q₂) dμ₂`.
  have hmeas_sq : ∀ q₁ : CosetSpace ι₁,
      Measurable fun p : S₁ × CosetSpace ι₂ =>
        ∫⁻ s₂, f (ι₁ p.1 * CosetSpace.out ι₁ q₁, ι₂ s₂ * CosetSpace.out ι₂ p.2) ∂μ₂ := by
    intro q₁
    have : T2Space S₁ := hemb₁.t2Space
    have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace (S₁ × Γ₂)
    have hsurj : Function.Surjective (Prod.map (id : S₁ → S₁) (CosetSpace.mk ι₂)) :=
      Function.surjective_id.prodMap fun q => ⟨CosetSpace.out ι₂ q, CosetSpace.mk_out ι₂ q⟩
    have hmmap : Measurable (Prod.map (id : S₁ → S₁) (CosetSpace.mk ι₂)) :=
      measurable_id.prodMap (CosetSpace.measurable_mk ι₂)
    refine (Measurable.measurable_comp_iff_of_surjective hmmap hsurj).1 ?_
    have hcomp :
        (fun p : S₁ × CosetSpace ι₂ =>
          ∫⁻ s₂, f (ι₁ p.1 * CosetSpace.out ι₁ q₁, ι₂ s₂ * CosetSpace.out ι₂ p.2) ∂μ₂) ∘
          Prod.map id (CosetSpace.mk ι₂) =
        fun p : S₁ × Γ₂ => ∫⁻ s₂, f (ι₁ p.1 * CosetSpace.out ι₁ q₁, ι₂ s₂ * p.2) ∂μ₂ := by
      funext ⟨s₁, g₂⟩
      exact lintegral_fibre_out_mk ι₂ μ₂ (fun y => f (ι₁ s₁ * CosetSpace.out ι₁ q₁, y)) g₂
    rw [hcomp]
    have hc : Continuous fun p : (S₁ × Γ₂) × S₂ =>
        (ι₁ p.1.1 * CosetSpace.out ι₁ q₁, ι₂ p.2 * p.1.2) :=
      (((hι₁.comp continuous_fst).comp continuous_fst).mul continuous_const).prodMk
        ((hι₂.comp continuous_snd).mul (continuous_snd.comp continuous_fst))
    exact (hfc.measurable.comp hc.measurable).lintegral_prod_right'
  have hmeas_out :
      Measurable fun q : CosetSpace (ι₁.prodMap ι₂) =>
        ∫⁻ s, f ((ι₁.prodMap ι₂) s * CosetSpace.out (ι₁.prodMap ι₂) q) ∂(μ₁.prod μ₂) :=
    measurable_lintegral_fibre hemb hfc.measurable
  -- Assemble the chain via `lintegral_prod` and `lintegral_lintegral_swap`.
  calc ∫⁻ p, f p ∂(ν₁.prod ν₂)
      = ∫⁻ g₁, ∫⁻ g₂, f (g₁, g₂) ∂ν₂ ∂ν₁ := lintegral_prod f hfc.measurable.aemeasurable
    _ = ∫⁻ g₁, ENNReal.ofReal (ψ g₁) ∂ν₁ := lintegral_congr hΨ
    _ = ∫⁻ q₁, ∫⁻ s₁, ENNReal.ofReal (ψ (ι₁ s₁ * CosetSpace.out ι₁ q₁)) ∂μ₁ ∂m₁ :=
        hm₁.lintegral_eq hemb₁ ψ hψ hψc hψ0
    _ = ∫⁻ q₁, ∫⁻ s₁, ∫⁻ q₂, ∫⁻ s₂,
          f (ι₁ s₁ * CosetSpace.out ι₁ q₁, ι₂ s₂ * CosetSpace.out ι₂ q₂) ∂μ₂ ∂m₂ ∂μ₁ ∂m₁ := by
        refine lintegral_congr fun q₁ => lintegral_congr fun s₁ => ?_
        rw [← hΨ, hinner2]
    _ = ∫⁻ q₁, ∫⁻ q₂, ∫⁻ s₁, ∫⁻ s₂,
          f (ι₁ s₁ * CosetSpace.out ι₁ q₁, ι₂ s₂ * CosetSpace.out ι₂ q₂) ∂μ₂ ∂μ₁ ∂m₂ ∂m₁ := by
        refine lintegral_congr fun q₁ => ?_
        exact lintegral_lintegral_swap (hmeas_sq q₁).aemeasurable
    _ = ∫⁻ p : CosetSpace ι₁ × CosetSpace ι₂,
          ∫⁻ s : S₁ × S₂, f ((ι₁.prodMap ι₂) s * (CosetSpace.out ι₁ p.1, CosetSpace.out ι₂ p.2))
            ∂(μ₁.prod μ₂) ∂(m₁.prod m₂) := by
        have hinner_prod : ∀ p : CosetSpace ι₁ × CosetSpace ι₂,
            ∫⁻ s₁, ∫⁻ s₂,
              f (ι₁ s₁ * CosetSpace.out ι₁ p.1, ι₂ s₂ * CosetSpace.out ι₂ p.2) ∂μ₂ ∂μ₁ =
            ∫⁻ s : S₁ × S₂,
              f ((ι₁.prodMap ι₂) s * (CosetSpace.out ι₁ p.1, CosetSpace.out ι₂ p.2))
                ∂(μ₁.prod μ₂) := fun p => by
          have hc : Continuous fun s : S₁ × S₂ =>
              (ι₁.prodMap ι₂) s * (CosetSpace.out ι₁ p.1, CosetSpace.out ι₂ p.2) :=
            ((hι₁.prodMap hι₂).mul continuous_const)
          exact (lintegral_prod _ (hfc.measurable.comp hc.measurable).aemeasurable).symm
        have hmeas_p : Measurable fun p : CosetSpace ι₁ × CosetSpace ι₂ =>
            ∫⁻ s : S₁ × S₂, f ((ι₁.prodMap ι₂) s * (CosetSpace.out ι₁ p.1, CosetSpace.out ι₂ p.2))
              ∂(μ₁.prod μ₂) := by
          have heq : (fun p : CosetSpace ι₁ × CosetSpace ι₂ =>
              ∫⁻ s : S₁ × S₂,
                f ((ι₁.prodMap ι₂) s * (CosetSpace.out ι₁ p.1, CosetSpace.out ι₂ p.2))
                  ∂(μ₁.prod μ₂)) =
              (fun q => ∫⁻ s, f ((ι₁.prodMap ι₂) s * CosetSpace.out (ι₁.prodMap ι₂) q)
                ∂(μ₁.prod μ₂)) ∘ e := by
            funext ⟨q₁, q₂⟩
            simp only [Function.comp_apply]
            have heq' : e (q₁, q₂) =
                CosetSpace.mk (ι₁.prodMap ι₂) (CosetSpace.out ι₁ q₁, CosetSpace.out ι₂ q₂) := by
              conv_lhs => rw [← CosetSpace.mk_out ι₁ q₁, ← CosetSpace.mk_out ι₂ q₂]
              exact he _ _
            rw [heq', lintegral_fibre_out_mk]
          rw [heq]
          exact hmeas_out.comp e.continuous.measurable
        rw [lintegral_prod _ hmeas_p.aemeasurable]
        exact lintegral_congr fun q₁ => lintegral_congr fun q₂ => hinner_prod (q₁, q₂)
    _ = ∫⁻ q, ∫⁻ s, f ((ι₁.prodMap ι₂) s * CosetSpace.out (ι₁.prodMap ι₂) q)
          ∂(μ₁.prod μ₂) ∂((m₁.prod m₂).map e) := by
        rw [lintegral_map hmeas_out e.continuous.measurable]
        refine lintegral_congr fun ⟨q₁, q₂⟩ => ?_
        have heq' : e (q₁, q₂) =
            CosetSpace.mk (ι₁.prodMap ι₂) (CosetSpace.out ι₁ q₁, CosetSpace.out ι₂ q₂) := by
          conv_lhs => rw [← CosetSpace.mk_out ι₁ q₁, ← CosetSpace.mk_out ι₂ q₂]
          exact he _ _
        rw [heq', lintegral_fibre_out_mk]

end ProductWeil

/-! ## 4. Pushing a central-quotient Haar measure onto `T\G` when `N\T` has mass `1` -/

section CentralQuotientProb

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- For a central subgroup `N ≤ G`, left and right cosets coincide, giving a homeomorphism
`(G ⧸ N) ≃ₜ CosetSpace N.subtype`. -/
private def centralQuotHomeomorph {N : Subgroup G} (hN_cent : N ≤ Subgroup.center G) :
    (G ⧸ N) ≃ₜ CosetSpace N.subtype := by
  have hrelN : ∀ a b : G,
      QuotientGroup.leftRel N a b ↔ QuotientGroup.rightRel N.subtype.range a b := fun a b => by
    rw [QuotientGroup.leftRel_apply, CosetSpace.rel_iff]
    constructor
    · intro h
      refine ⟨⟨a⁻¹ * b, h⟩, ?_⟩
      change b = (a⁻¹ * b) * a
      rw [(Subgroup.mem_center_iff.1 (hN_cent h) a).symm, mul_inv_cancel_left]
    · rintro ⟨n, rfl⟩
      change a⁻¹ * ((n : G) * a) ∈ N
      rw [(Subgroup.mem_center_iff.1 (hN_cent n.property) a).symm, inv_mul_cancel_left]
      exact n.property
  exact
    { toFun := Quotient.lift (CosetSpace.mk N.subtype) fun a b h =>
        (CosetSpace.mk_eq_mk_iff _ _ _).2 ((hrelN a b).1 h)
      invFun := Quotient.lift (QuotientGroup.mk (s := N)) fun a b h =>
        Quotient.sound ((hrelN a b).2 h)
      left_inv := fun x => by induction x using QuotientGroup.induction_on with | H g => rfl
      right_inv := fun x => by induction x using CosetSpace.ind with | h g => rfl
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 (CosetSpace.continuous_mk _)
      continuous_invFun :=
        CosetSpace.continuous_of_comp_mk N.subtype QuotientGroup.continuous_mk }

/-- `lintegral` form of the quotient integration formula for a closed central subgroup `N ≤ G`. -/
private theorem lintegral_central_quotient_eq {N : Subgroup G} (hN : IsClosed (N : Set G))
    (hN_cent : N ≤ Subgroup.center G) [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]
    {μG : Measure G} [μG.IsHaarMeasure]
    {μN : Measure ↥N} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
    {mG : Measure (G ⧸ N)}
    (hG : ∀ φ : G → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ g, φ g ∂μG = ∫ x, ∫ n, φ (Quotient.out x * (n : G)) ∂μN ∂mG)
    {φ : G → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφ0 : 0 ≤ φ) :
    ∫⁻ g, ENNReal.ofReal (φ g) ∂μG =
      ∫⁻ x : G ⧸ N, ∫⁻ n : ↥N, ENNReal.ofReal (φ (Quotient.out x * (n : G))) ∂μN ∂mG := by
  have : LocallyCompactSpace ↥N := hN.locallyCompactSpace
  have : SecondCountableTopology ↥N := TopologicalSpace.Subtype.secondCountableTopology _
  have : IsClosed (N.subtype.range : Set G) := by rw [Subgroup.range_subtype]; exact hN
  let eN := centralQuotHomeomorph hN_cent
  have hmG_weil : IsWeilMeasure N.subtype μG μN (mG.map eN) := by
    intro ψ hψ hψc
    rw [hG ψ hψ hψc, eN.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have heq : eN x = CosetSpace.mk N.subtype (Quotient.out x) := by
      conv_lhs => rw [← Quotient.out_eq x]
      rfl
    rw [heq, integral_fibre_out_mk]
    refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
    dsimp only
    rw [Subgroup.mem_center_iff.1 (hN_cent n.property) (Quotient.out x)]
    rfl
  rw [hmG_weil.lintegral_eq hN.isClosedEmbedding_subtypeVal φ hφ hφc hφ0]
  have hmeas : Measurable fun p : CosetSpace N.subtype =>
      ∫⁻ s : ↥N, ENNReal.ofReal (φ (N.subtype s * CosetSpace.out N.subtype p)) ∂μN :=
    measurable_lintegral_fibre hN.isClosedEmbedding_subtypeVal
      (ENNReal.measurable_ofReal.comp hφ.measurable)
  rw [lintegral_map hmeas eN.continuous.measurable]
  refine lintegral_congr fun x => ?_
  have heq : eN x = CosetSpace.mk N.subtype (Quotient.out x) := by
    conv_lhs => rw [← Quotient.out_eq x]
    rfl
  rw [heq, lintegral_fibre_out_mk N.subtype μN (fun g => ENNReal.ofReal (φ g)) (Quotient.out x)]
  refine lintegral_congr fun n => ?_
  rw [Subgroup.coe_subtype, Subgroup.mem_center_iff.1 (hN_cent n.property) (Quotient.out x)]

/-- **Descent from `G/N` to `T\G` when `N\T` has measure `1`**: for closed subgroups `N ≤ T ≤ G`
with `N` central in `G`, a Haar measure `mG` on `G/N` satisfying the quotient formula for
`(μG, μN)`, and a Weil measure `mT` on `N\T` for `(μT, μN)` of total mass `1`, the pushforward of
`mG` along `q : G/N → T\G` (`[g] ↦ T g`) is a Weil measure on `T\G` for `(μG, μT)`. -/
theorem isWeilMeasure_map_quotient_of_compact_prob {N T : Subgroup G} (hNT : N ≤ T)
    (hN : IsClosed (N : Set G)) (hT : IsClosed (T : Set G))
    (hN_cent : N ≤ Subgroup.center G) [N.Normal]
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]
    {μG : Measure G} [μG.IsHaarMeasure]
    {μT : Measure ↥T} [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    {μN : Measure ↥N} [μN.IsHaarMeasure]
    {mG : Measure (G ⧸ N)} [mG.IsHaarMeasure]
    (hG : ∀ φ : G → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ g, φ g ∂μG = ∫ x, ∫ n, φ (Quotient.out x * (n : G)) ∂μN ∂mG)
    {mT : Measure (CosetSpace (Subgroup.inclusion hNT))}
    (hmT : IsWeilMeasure (Subgroup.inclusion hNT) μT μN mT)
    (hmT1 : mT Set.univ = 1)
    (q : G ⧸ N → CosetSpace T.subtype)
    (hq : ∀ g : G, q (QuotientGroup.mk g) = CosetSpace.mk T.subtype g) :
    IsWeilMeasure T.subtype μG μT (mG.map q) := by
  have hN_comm : ∀ a b : ↥N, Commute a b := fun a b =>
    Subtype.ext (Subgroup.mem_center_iff.1 (hN_cent a.property) b.val).symm
  have : μN.IsMulRightInvariant := ⟨fun c => by
    have e : (fun a : ↥N => a * c) = (fun a => c * a) := funext fun a => (hN_comm a c).eq
    rw [e]; exact map_mul_left_eq_self μN c⟩
  have : LocallyCompactSpace ↥N := hN.locallyCompactSpace
  have : SecondCountableTopology ↥N := TopologicalSpace.Subtype.secondCountableTopology _
  have : LocallyCompactSpace ↥T := hT.locallyCompactSpace
  have : SecondCountableTopology ↥T := TopologicalSpace.Subtype.secondCountableTopology _
  have : IsClosed (N.subtype.range : Set G) := by rw [Subgroup.range_subtype]; exact hN
  have : IsClosed (T.subtype.range : Set G) := by rw [Subgroup.range_subtype]; exact hT
  have hembNT : IsClosedEmbedding (Subgroup.inclusion hNT) :=
    (IsClosedEmbedding.of_comp_iff hT.isClosedEmbedding_subtypeVal).1
      hN.isClosedEmbedding_subtypeVal
  have : IsClosed ((Subgroup.inclusion hNT).range : Set ↥T) := by
    rw [MonoidHom.coe_range]; exact hembNT.isClosed_range
  have hcont_q : Continuous q :=
    (QuotientGroup.isQuotientMap_mk N).continuous_iff.2
      (by
        have : q ∘ (QuotientGroup.mk : G → G ⧸ N) = CosetSpace.mk T.subtype := funext hq
        rw [this]; exact CosetSpace.continuous_mk T.subtype)
  let eN := centralQuotHomeomorph hN_cent
  have hG_lintegral : ∀ φ : G → ℝ, Continuous φ → HasCompactSupport φ → 0 ≤ φ →
      ∫⁻ g, ENNReal.ofReal (φ g) ∂μG =
        ∫⁻ x : G ⧸ N, ∫⁻ n : ↥N, ENNReal.ofReal (φ (Quotient.out x * (n : G))) ∂μN ∂mG :=
    fun _ hφ hφc hφ0 => lintegral_central_quotient_eq hN hN_cent hG hφ hφc hφ0
  have : IsFiniteMeasureOnCompacts mT :=
    hmT.isFiniteMeasureOnCompacts (continuous_inclusion hNT) hembNT
  have : SigmaFinite mT := inferInstance
  have : T2Space (G ⧸ N) := eN.symm.t2Space
  have : SecondCountableTopology (G ⧸ N) := eN.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace (G ⧸ N) := eN.isClosedEmbedding.locallyCompactSpace
  have : SigmaFinite mG := inferInstance
  -- Apply `isWeilMeasure_of_lintegral_eq` to `mG.map q`.
  refine isWeilMeasure_of_lintegral_eq hT.isClosedEmbedding_subtypeVal fun φ hφ hφc hφ0 => ?_
  set f : G → ℝ≥0∞ := fun g => ENNReal.ofReal (φ g)
  have hfc : Continuous f := ENNReal.continuous_ofReal.comp hφ
  have hmeas_T : Measurable fun p : CosetSpace T.subtype =>
      ∫⁻ t : ↥T, f ((t : G) * CosetSpace.out T.subtype p) ∂μT :=
    measurable_lintegral_fibre hT.isClosedEmbedding_subtypeVal hfc.measurable
  -- Joint measurability on `(G ⧸ N) × CosetSpace (Subgroup.inclusion hNT)`.
  have hmeas_xr :
      Measurable fun p : (G ⧸ N) × CosetSpace (Subgroup.inclusion hNT) =>
        ∫⁻ n : ↥N,
          f ((n : G) * ((CosetSpace.out (Subgroup.inclusion hNT) p.2 : ↥T) : G) * Quotient.out p.1)
            ∂μN := by
    have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace (G × ↥T)
    have hsurj : Function.Surjective (Prod.map (QuotientGroup.mk (s := N))
        (CosetSpace.mk (Subgroup.inclusion hNT))) :=
      QuotientGroup.mk_surjective.prodMap fun r => ⟨CosetSpace.out _ r, CosetSpace.mk_out _ r⟩
    have hmmap : Measurable (Prod.map (QuotientGroup.mk (s := N))
        (CosetSpace.mk (Subgroup.inclusion hNT))) :=
      QuotientGroup.continuous_mk.measurable.prodMap (CosetSpace.measurable_mk _)
    refine (Measurable.measurable_comp_iff_of_surjective hmmap hsurj).1 ?_
    have hcomp :
        (fun p : (G ⧸ N) × CosetSpace (Subgroup.inclusion hNT) =>
          ∫⁻ n : ↥N,
            f ((n : G) * ((CosetSpace.out (Subgroup.inclusion hNT) p.2 : ↥T) : G) *
                Quotient.out p.1)
              ∂μN) ∘
          Prod.map (QuotientGroup.mk (s := N)) (CosetSpace.mk (Subgroup.inclusion hNT)) =
        fun p : G × ↥T => ∫⁻ n : ↥N, f ((n : G) * (p.2 : G) * p.1) ∂μN := by
      funext ⟨g, t⟩
      simp only [Function.comp_apply, Prod.map_apply]
      obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ↥N, Quotient.out (QuotientGroup.mk (s := N) g) = g * (n₁ : G) := by
        have hrel := Quotient.mk_out (s := QuotientGroup.leftRel N) g
        rw [QuotientGroup.leftRel_apply] at hrel
        have hrel' : g⁻¹ * Quotient.out (QuotientGroup.mk (s := N) g) ∈ N := by
          have := N.inv_mem hrel
          simpa [mul_inv_rev] using this
        exact ⟨⟨g⁻¹ * Quotient.out (QuotientGroup.mk (s := N) g), hrel'⟩, by simp⟩
      obtain ⟨n₂, hn₂⟩ := CosetSpace.exists_out_mk (Subgroup.inclusion hNT) t
      have hsub : ((CosetSpace.out (Subgroup.inclusion hNT)
          (CosetSpace.mk (Subgroup.inclusion hNT) t) : ↥T) : G) = (n₂ : G)⁻¹ * (t : G) := by
        have := congrArg (Subtype.val : ↥T → G) hn₂
        simp only [Subgroup.coe_mul, Subgroup.coe_inclusion] at this
        rw [this, inv_mul_cancel_left]
      rw [hn₁, hsub]
      have heq : (fun n : ↥N => f ((n : G) * ((n₂ : G)⁻¹ * (t : G)) * (g * (n₁ : G)))) =
          fun n : ↥N => (fun m : ↥N => f ((m : G) * (t : G) * g)) (n * (n₂⁻¹ * n₁)) := by
        funext n
        congr 1
        have hc1 := Subgroup.mem_center_iff.1 (hN_cent n₁.property) ((t : G) * g)
        calc (n : G) * ((n₂ : G)⁻¹ * (t : G)) * (g * (n₁ : G))
            = (n : G) * (n₂ : G)⁻¹ * ((t : G) * g * (n₁ : G)) := by group
          _ = (n : G) * (n₂ : G)⁻¹ * ((n₁ : G) * ((t : G) * g)) := by rw [hc1]
          _ = ((n * (n₂⁻¹ * n₁) : ↥N) : G) * (t : G) * g := by simp [mul_assoc]
      rw [heq]
      exact lintegral_mul_right_eq_self (fun m : ↥N => f ((m : G) * (t : G) * g)) (n₂⁻¹ * n₁)
    rw [hcomp]
    have hc : Continuous fun p : (G × ↥T) × ↥N => (p.2 : G) * (p.1.2 : G) * p.1.1 :=
      ((continuous_subtypeVal.comp continuous_snd).mul
        (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst))).mul
        (continuous_fst.comp continuous_fst)
    exact (hfc.measurable.comp hc.measurable).lintegral_prod_right'
  -- Step-by-step `lintegral` evaluation.
  symm
  calc ∫⁻ p, (∫⁻ t : ↥T, f ((t : G) * CosetSpace.out T.subtype p) ∂μT) ∂(mG.map q)
      = ∫⁻ x : G ⧸ N, ∫⁻ t : ↥T, f ((t : G) * CosetSpace.out T.subtype (q x)) ∂μT ∂mG :=
        lintegral_map hmeas_T hcont_q.measurable
    _ = ∫⁻ x : G ⧸ N, ∫⁻ t : ↥T, f ((t : G) * Quotient.out x) ∂μT ∂mG := by
        refine lintegral_congr fun x => ?_
        have hqx : q x = CosetSpace.mk T.subtype (Quotient.out x) := by
          conv_lhs => rw [← Quotient.out_eq x]
          exact hq (Quotient.out x)
        rw [hqx]
        exact lintegral_fibre_out_mk T.subtype μT f (Quotient.out x)
    _ = ∫⁻ x : G ⧸ N, ∫⁻ r : CosetSpace (Subgroup.inclusion hNT),
          ∫⁻ n : ↥N,
            f ((n : G) * ((CosetSpace.out (Subgroup.inclusion hNT) r : ↥T) : G) * Quotient.out x)
              ∂μN ∂mT ∂mG := by
        refine lintegral_congr fun x => ?_
        have hembT : IsClosedEmbedding fun t : ↥T => (t : G) * Quotient.out x :=
          (Homeomorph.mulRight (Quotient.out x)).isClosedEmbedding.comp
            hT.isClosedEmbedding_subtypeVal
        exact hmT.lintegral_eq hembNT (fun t : ↥T => φ ((t : G) * Quotient.out x))
          (hφ.comp hembT.continuous) (hφc.comp_isClosedEmbedding hembT) (fun t => hφ0 _)
    _ = ∫⁻ r : CosetSpace (Subgroup.inclusion hNT), ∫⁻ x : G ⧸ N,
          ∫⁻ n : ↥N,
            f ((n : G) * ((CosetSpace.out (Subgroup.inclusion hNT) r : ↥T) : G) * Quotient.out x)
              ∂μN ∂mG ∂mT :=
        lintegral_lintegral_swap hmeas_xr.aemeasurable
    _ = ∫⁻ _r : CosetSpace (Subgroup.inclusion hNT), ∫⁻ g, f g ∂μG ∂mT := by
        refine lintegral_congr fun r => ?_
        set t₀ : G := ((CosetSpace.out (Subgroup.inclusion hNT) r : ↥T) : G)
        have hshift : ∀ x : G ⧸ N,
            ∫⁻ n : ↥N, f ((n : G) * t₀ * Quotient.out x) ∂μN =
              ∫⁻ n : ↥N, f (Quotient.out (QuotientGroup.mk (s := N) t₀ * x) * (n : G)) ∂μN := by
          intro x
          have hrel : QuotientGroup.leftRel N
              (Quotient.out (QuotientGroup.mk (s := N) t₀ * x)) (t₀ * Quotient.out x) := by
            have hmk : QuotientGroup.mk (s := N) (t₀ * Quotient.out x) =
                QuotientGroup.mk (s := N) t₀ * x := by
              rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
            rw [← hmk]
            exact Quotient.mk_out (s := QuotientGroup.leftRel N) (t₀ * Quotient.out x)
          rw [QuotientGroup.leftRel_apply] at hrel
          have hrel' : (t₀ * Quotient.out x)⁻¹ *
              Quotient.out (QuotientGroup.mk (s := N) t₀ * x) ∈ N := by
            have := N.inv_mem hrel
            simpa [mul_inv_rev] using this
          set n₀ : ↥N := ⟨(t₀ * Quotient.out x)⁻¹ *
            Quotient.out (QuotientGroup.mk (s := N) t₀ * x), hrel'⟩
          have hout : Quotient.out (QuotientGroup.mk (s := N) t₀ * x) =
              t₀ * Quotient.out x * (n₀ : G) := by
            change Quotient.out (QuotientGroup.mk (s := N) t₀ * x) =
              t₀ * Quotient.out x * ((t₀ * Quotient.out x)⁻¹ *
                Quotient.out (QuotientGroup.mk (s := N) t₀ * x))
            group
          have heq : (fun n : ↥N => f ((n : G) * t₀ * Quotient.out x)) =
              fun n : ↥N =>
                (fun m : ↥N =>
                  f (Quotient.out (QuotientGroup.mk (s := N) t₀ * x) * (m : G))) (n₀⁻¹ * n) := by
            funext n
            congr 1
            rw [hout, Subgroup.coe_mul, Subgroup.coe_inv]
            have hc := Subgroup.mem_center_iff.1 (hN_cent n.property) (t₀ * Quotient.out x)
            calc (n : G) * t₀ * Quotient.out x
                = (n : G) * (t₀ * Quotient.out x) := by rw [mul_assoc]
              _ = (t₀ * Quotient.out x) * (n : G) := hc.symm
              _ = t₀ * Quotient.out x * (n₀ : G) * ((n₀ : G)⁻¹ * (n : G)) := by group
          rw [heq]
          exact lintegral_mul_left_eq_self
            (fun m : ↥N => f (Quotient.out (QuotientGroup.mk (s := N) t₀ * x) * (m : G))) n₀⁻¹
        simp_rw [hshift]
        rw [lintegral_mul_left_eq_self
          (fun x : G ⧸ N => ∫⁻ n : ↥N, f (Quotient.out x * (n : G)) ∂μN)
          (QuotientGroup.mk (s := N) t₀)]
        exact (hG_lintegral φ hφ hφc hφ0).symm
    _ = ∫⁻ g, f g ∂μG := by
        rw [lintegral_const, hmT1, mul_one]

end CentralQuotientProb

end GSpinGGP
