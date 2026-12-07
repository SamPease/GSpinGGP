/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.SemisimpleNbhd
import GSpinGGP.GGP.TorusEmbed

/-!
# The tori `T_y`, `y = μ(y') u`, near a semisimple `x`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `μ : GSpin(W'_x) → GSpin(W)` the
map induced by `W'_x ⊆ W`, and `T_x = torusOf x`.  For a subgroup `T'` of `GSpin(W'_x)(F)` and a
subgroup `S ≤ T_x(F)`, the subgroups `μ(T')` and `S` commute elementwise and meet in the scalars
only (`exists_eq_scalarGSpin_of_fixMap_mem_torusOf`), so multiplication induces an isomorphism of
groups
`T'(F)/A'(F) × S(F)/A(F) → (μ(T') · S)(F)/A(F)`.
This is the decomposition `T_y = μ(T'_{y'}) × T_u` modulo the centre of Thesis §6.5 (proof of
Lemma 6.5.4) and BP Astérisque 418, Lemma 11.1.1 (p. 236), for the points `y = μ(y') u` near `x`
of `torusOf_fixMap_mul_gen`.

* `exists_fixMap_mul_eq_of_mem_sup`, `mem_of_fixMap_mul_mem_sup`: every element of `μ(T') ⊔ S`
  is `μ(a) b`, `a ∈ T'`, `b ∈ S`, and conversely if `μ(a) b ∈ μ(T') ⊔ S` with `b ∈ T_x` (and both
  contain the scalars) then `a ∈ T'` and `b ∈ S`.
* `compactSpace_torusQuot_of_le`, `compactSpace_torusQuot_fixMap_sup_iff`: compactness passes to
  closed subgroups containing the scalars; for `S(F)/A(F)` compact and `T'`, `S` σ-compact,
  `(μ(T') ⊔ S)(F)/A(F)` is compact iff `T'(F)/A'(F)` is (open mapping theorem).
* `torusOf_le_torusOf_fixMap_mul`, `torusOf_eq_of_torusOf_fixMap_mul_eq`: for `b ∈ S ≤ T_x` with
  `W'_b = W'_x`, `T_b ≤ T_{μ(a) b}`, and `T_{μ(a) b} = μ(T') ⊔ S` commutative forces `T_b = S`.
* `exists_continuousMulEquiv_torusQuot_fixMap_sup`: if both factors are compact, the map is an
  isomorphism of topological groups carrying the product of the probability Haar measures to the
  probability Haar measure; `integral_torusQuot_fixMap_sup` and
  `integrable_torusQuot_fixMap_sup_iff` are the integral and integrability forms.
* `isGammaElt_fixMap_mul_iff`: `μ(y') u ∈ Γ(G,H)` iff `y' ∈ Γ(G'_x,H'_x)`, for `u ∈ Γ(G,H) ∩ T_x`
  with `W'_u = W'_x` and `G_{μ(y')u} ⊆ G_x`.

These are ingredients for the descent of `m_{geom,s}` near `x` (Thesis Prop 12.1.1(i); BP §11.2).
-/

noncomputable section

open MeasureTheory Topology

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- `scalarsIn_normal` specialized to `restrictFix`. -/
instance scalarsIn_restrictFix_normal (T' : Subgroup ↥(GSpin (d.restrictFix x hx).QW)) :
    ((d.restrictFix x hx).scalarsIn T').Normal :=
  scalarsIn_normal _ T'

/-- **Elements of `μ(T') ⊔ S`** for `S ≤ T_x`: `μ(T')` centralizes `S`
(`commute_fixMap_of_mem_torusOf`), so `μ(T') ⊔ S = μ(T') · S`. -/
theorem exists_fixMap_mul_eq_of_mem_sup (T' : Subgroup ↥(GSpin (d.restrictFix x hx).QW))
    {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x) {g : ↥(GSpin d.QW)}
    (hg : g ∈ T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S) :
    ∃ a ∈ T', ∃ b ∈ S, GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b = g := by
  have hLE : T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ≤
      Subgroup.normalizer (S : Set ↥(GSpin d.QW)) := by
    refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
    rintro _ ⟨a, -, rfl⟩
    exact Subgroup.mem_centralizer_iff.mpr fun s hs =>
      (d.commute_fixMap_of_mem_torusOf hx (hS hs) a).eq
  have hg' : g ∈ ((T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S :
      Subgroup ↥(GSpin d.QW)) : Set ↥(GSpin d.QW)) := hg
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hLE] at hg'
  obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := hg'
  exact ⟨a, ha, b, hb, rfl⟩

/-- **Membership of the factors in `μ(T') ⊔ S`**: if `T'` and `S ≤ T_x` contain the scalars,
`b ∈ T_x`, and `μ(a) b ∈ μ(T') ⊔ S`, then `a ∈ T'` and `b ∈ S`.  Comparing with a decomposition
`μ(a₁) b₁` (`a₁ ∈ T'`, `b₁ ∈ S`) puts `μ(a₁⁻¹ a) = b₁ b⁻¹ ∈ T_x`, so `a₁⁻¹ a` is a scalar
(`exists_eq_scalarGSpin_of_fixMap_mem_torusOf`). -/
theorem mem_of_fixMap_mul_mem_sup {T' : Subgroup ↥(GSpin (d.restrictFix x hx).QW)}
    (hT' : ∀ c : Fˣ, scalarGSpin (d.restrictFix x hx).QW c ∈ T')
    {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x)
    (hSsc : ∀ c : Fˣ, scalarGSpin d.QW c ∈ S) {a : ↥(GSpin (d.restrictFix x hx).QW)}
    {b : ↥(GSpin d.QW)} (hb : b ∈ d.torusOf x)
    (h : GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b ∈
      T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S) :
    a ∈ T' ∧ b ∈ S := by
  set μ := GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg with hμ
  obtain ⟨a₁, ha₁, b₁, hb₁, he⟩ := d.exists_fixMap_mul_eq_of_mem_sup hx T' hS h
  have hmem : μ (a₁⁻¹ * a) ∈ d.torusOf x := by
    have : μ (a₁⁻¹ * a) = b₁ * b⁻¹ := by
      rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, he, mul_inv_cancel_right]
    rw [this]
    exact (d.torusOf x).mul_mem (hS hb₁) ((d.torusOf x).inv_mem hb)
  obtain ⟨c, hc⟩ := d.exists_eq_scalarGSpin_of_fixMap_mem_torusOf hx _ hmem
  have ha : a = a₁ * scalarGSpin (d.restrictFix x hx).QW c := by rw [← hc, mul_inv_cancel_left]
  have hbb : b = scalarGSpin d.QW c⁻¹ * b₁ := by
    have h2 : μ a = μ a₁ * scalarGSpin d.QW c := by rw [ha, map_mul, hμ, map_scalarGSpin]
    rw [h2, mul_assoc] at he
    have h3 := mul_left_cancel he
    rw [h3, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  exact ⟨ha ▸ T'.mul_mem ha₁ (hT' c), hbb ▸ S.mul_mem (hSsc c⁻¹) hb₁⟩

/-- **The multiplication map on quotients** `T'(F)/A'(F) × S(F)/A(F) → (μ(T') ⊔ S)(F)/A(F)`,
`(a, b) ↦ μ(a) b`, for `S ≤ T_x`: a continuous bijective homomorphism.  Injectivity:
`μ(a) b ∈ F^×` puts `μ(a)` in `T_x`, so `a` is a scalar
(`exists_eq_scalarGSpin_of_fixMap_mem_torusOf`), and then so is `b`. -/
theorem exists_torusQuotHom_fixMap_sup (T' : Subgroup ↥(GSpin (d.restrictFix x hx).QW))
    {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x) :
    ∃ Φ : (d.restrictFix x hx).TorusQuot T' × d.TorusQuot S →*
        d.TorusQuot (T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S),
      Continuous Φ ∧ Function.Bijective Φ ∧
      ∀ (a : ↥T') (b : ↥S), Φ ((a : (d.restrictFix x hx).TorusQuot T'), (b : d.TorusQuot S)) =
        ((⟨GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b,
          Subgroup.mul_mem_sup ⟨a, a.2, rfl⟩ b.2⟩ :
            ↥(T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S)) :
          d.TorusQuot (T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S)) := by
  set μ := GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg with hμ
  set K := T'.map μ ⊔ S with hK
  have hμc : Continuous μ := (GSpin.isClosedEmbedding_map _ _).continuous
  let ι₁ : ↥T' →* ↥K := (μ.comp T'.subtype).codRestrict K fun a =>
    Subgroup.mem_sup_left ⟨a, a.2, rfl⟩
  let ι₂ : ↥S →* ↥K := Subgroup.inclusion le_sup_right
  have hι₁c : Continuous ι₁ := (hμc.comp continuous_subtypeVal).subtype_mk _
  have hι₂c : Continuous ι₂ := continuous_subtypeVal.subtype_mk _
  have h₁ : (d.restrictFix x hx).scalarsIn T' ≤ (d.scalarsIn K).comap ι₁ := by
    intro a ha
    obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp ha
    refine Subgroup.mem_comap.mpr (Subgroup.mem_subgroupOf.mpr ⟨c, ?_⟩)
    change scalarGSpin d.QW c = μ a
    rw [← hc, hμ, map_scalarGSpin]
  have h₂ : d.scalarsIn S ≤ (d.scalarsIn K).comap ι₂ := by
    intro b hb
    obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp hb
    exact Subgroup.mem_comap.mpr (Subgroup.mem_subgroupOf.mpr ⟨c, hc⟩)
  let ψ₁ := QuotientGroup.map _ _ ι₁ h₁
  let ψ₂ := QuotientGroup.map _ _ ι₂ h₂
  have hψ₁c : Continuous ψ₁ :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (QuotientGroup.continuous_mk.comp hι₁c)
  have hψ₂c : Continuous ψ₂ :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (QuotientGroup.continuous_mk.comp hι₂c)
  have hcomm : ∀ p q, Commute (ψ₁ p) (ψ₂ q) := by
    intro p q
    induction p using QuotientGroup.induction_on with | H a => ?_
    induction q using QuotientGroup.induction_on with | H b => ?_
    simp only [ψ₁, ψ₂, QuotientGroup.map_mk]
    have h : Commute (ι₁ a) (ι₂ b) :=
      Subtype.ext (d.commute_fixMap_of_mem_torusOf hx (hS b.2) a).eq.symm
    exact h.map (QuotientGroup.mk' _)
  have hform : ∀ (a : ↥T') (b : ↥S), ψ₁.noncommCoprod ψ₂ hcomm
      ((a : (d.restrictFix x hx).TorusQuot T'), (b : d.TorusQuot S)) =
      ((⟨μ a * b, Subgroup.mul_mem_sup ⟨a, a.2, rfl⟩ b.2⟩ : ↥K) : d.TorusQuot K) := by
    intro a b
    rw [MonoidHom.noncommCoprod_apply]
    simp only [ψ₁, ψ₂, QuotientGroup.map_mk, ← QuotientGroup.mk_mul]
    rfl
  refine ⟨ψ₁.noncommCoprod ψ₂ hcomm, ?_, ⟨?_, ?_⟩, hform⟩
  · have : ⇑(ψ₁.noncommCoprod ψ₂ hcomm) = fun pq => ψ₁ pq.1 * ψ₂ pq.2 :=
      funext fun pq => MonoidHom.noncommCoprod_apply _ _ _ pq
    rw [this]
    exact (hψ₁c.comp _root_.continuous_fst).mul (hψ₂c.comp _root_.continuous_snd)
  · refine (injective_iff_map_eq_one _).mpr ?_
    rintro ⟨p, q⟩ h
    induction p using QuotientGroup.induction_on with | H a => ?_
    induction q using QuotientGroup.induction_on with | H b => ?_
    rw [hform, QuotientGroup.eq_one_iff] at h
    obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp h
    change scalarGSpin d.QW c = μ a * b at hc
    have hμa : μ a = scalarGSpin d.QW c * (b : ↥(GSpin d.QW))⁻¹ := by
      rw [hc, mul_inv_cancel_right]
    have hmem : μ a ∈ d.torusOf x := by
      rw [hμa]
      exact Subgroup.mul_mem _ (d.scalar_mem_torusOf x c) (Subgroup.inv_mem _ (hS b.2))
    obtain ⟨c', hc'⟩ := d.exists_eq_scalarGSpin_of_fixMap_mem_torusOf hx a hmem
    have hb : (b : ↥(GSpin d.QW)) = scalarGSpin d.QW (c'⁻¹ * c) := by
      have : (b : ↥(GSpin d.QW)) = (μ a)⁻¹ * scalarGSpin d.QW c := by
        rw [hc, inv_mul_cancel_left]
      rw [this, hc', hμ, map_scalarGSpin, map_mul, map_inv]
    refine Prod.ext ?_ ?_
    · exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr ⟨c', hc'.symm⟩)
    · exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr ⟨_, hb.symm⟩)
  · intro z
    induction z using QuotientGroup.induction_on with | H k => ?_
    obtain ⟨a, ha, b, hb, hab⟩ := d.exists_fixMap_mul_eq_of_mem_sup hx T' hS k.2
    refine ⟨(((⟨a, ha⟩ : ↥T') : (d.restrictFix x hx).TorusQuot T'),
      ((⟨b, hb⟩ : ↥S) : d.TorusQuot S)), ?_⟩
    rw [hform]
    exact congrArg _ (Subtype.ext hab)

/-- `T(F)/A(F)` is Hausdorff for every subgroup `T` of `GSpin(W)(F)`: the scalars are closed
(`isClosed_range_scalarGSpin`). -/
theorem t2Space_torusQuot (T : Subgroup ↥(GSpin d.QW)) : T2Space (d.TorusQuot T) := by
  have : T2Space ↥(GSpin d.QW) := subgroup_t2Space F (CliffordAlgebra d.QW) (GSpin d.QW)
  have : IsClosed (d.scalarsIn T : Set ↥T) :=
    (isClosed_range_scalarGSpin d.QW).preimage continuous_subtypeVal
  infer_instance

/-- **Compactness of `B(F)/A(F)` for a closed subgroup `B ≤ K` containing the scalars**, when
`K(F)/A(F)` is compact: the induced homomorphism `B/A → K/A` is a continuous injective closed map,
hence a closed embedding (`Topology.IsClosedEmbedding.compactSpace`). -/
theorem compactSpace_torusQuot_of_le {B K : Subgroup ↥(GSpin d.QW)} (hBK : B ≤ K)
    (hBcl : IsClosed (B : Set ↥(GSpin d.QW))) (hBsc : ∀ c : Fˣ, scalarGSpin d.QW c ∈ B)
    [CompactSpace (d.TorusQuot K)] : CompactSpace (d.TorusQuot B) := by
  let ι : ↥B →* ↥K := Subgroup.inclusion hBK
  have hle : d.scalarsIn B ≤ (d.scalarsIn K).comap ι := fun _ h => h
  let f : d.TorusQuot B →* d.TorusQuot K := QuotientGroup.map (d.scalarsIn B) (d.scalarsIn K) ι hle
  have hfc : Continuous f :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp (continuous_subtypeVal.subtype_mk _))
  have hfi : Function.Injective f := (injective_iff_map_eq_one f).mpr fun q h => by
    induction q using QuotientGroup.induction_on with | H b =>
    rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at h
    exact (QuotientGroup.eq_one_iff _).mpr h
  have hfcl : IsClosedMap f := by
    intro C hC
    rw [← (QuotientGroup.isQuotientMap_mk (d.scalarsIn K)).isClosed_preimage]
    set C₀ : Set ↥B := (QuotientGroup.mk : ↥B → d.TorusQuot B) ⁻¹' C
    have hC₀ : IsClosed C₀ := hC.preimage QuotientGroup.continuous_mk
    have hpre : (QuotientGroup.mk : ↥K → d.TorusQuot K) ⁻¹' (f '' C) =
        (Subtype.val : ↥K → ↥(GSpin d.QW)) ⁻¹' ((Subtype.val : ↥B → ↥(GSpin d.QW)) '' C₀) := by
      ext k
      constructor
      · rintro ⟨q, hq, hfq⟩
        induction q using QuotientGroup.induction_on with | H b =>
        rw [QuotientGroup.map_mk] at hfq
        have hrel := QuotientGroup.leftRel_apply.mp (Quotient.exact hfq)
        obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp hrel
        have hkc : (k : ↥(GSpin d.QW)) = (b : ↥(GSpin d.QW)) * scalarGSpin d.QW c := by
          change scalarGSpin d.QW c = (b : ↥(GSpin d.QW))⁻¹ * (k : ↥(GSpin d.QW)) at hc
          rw [hc, mul_inv_cancel_left]
        refine ⟨b * ⟨scalarGSpin d.QW c, hBsc c⟩, ?_, hkc.symm⟩
        change QuotientGroup.mk (b * ⟨scalarGSpin d.QW c, hBsc c⟩ : ↥B) ∈ C
        have heq : (QuotientGroup.mk (b * ⟨scalarGSpin d.QW c, hBsc c⟩ : ↥B) : d.TorusQuot B) =
            QuotientGroup.mk b := by
          rw [QuotientGroup.eq]
          refine Subgroup.mem_subgroupOf.mpr ⟨c⁻¹, ?_⟩
          change scalarGSpin d.QW c⁻¹ = (b * scalarGSpin d.QW c)⁻¹ * b
          simp [map_inv]
        rwa [heq]
      · rintro ⟨b, hb, hbk⟩
        refine ⟨QuotientGroup.mk b, hb, ?_⟩
        rw [QuotientGroup.map_mk]
        exact congrArg QuotientGroup.mk (Subtype.ext hbk)
    rw [hpre]
    exact (hBcl.isClosedMap_subtypeVal _ hC₀).preimage continuous_subtypeVal
  exact (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hfc hfi hfcl).compactSpace

/-- **Compactness of `(μ(T') ⊔ S)(F)/A(F)`** for `S ≤ T_x` with `S(F)/A(F)` compact and `T'`, `S`
σ-compact (e.g. closed): it is compact iff `T'(F)/A'(F)` is.  `⇐`: continuous image of the
compact `T'/A' × S/A`.  `⇒`: the bijective homomorphism `T'/A' × S/A → (μ(T') ⊔ S)/A` is open
(open mapping theorem, the source being σ-compact), hence a homeomorphism. -/
theorem compactSpace_torusQuot_fixMap_sup_iff (T' : Subgroup ↥(GSpin (d.restrictFix x hx).QW))
    {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x) [SigmaCompactSpace ↥T']
    [SigmaCompactSpace ↥S] [CompactSpace (d.TorusQuot S)] :
    CompactSpace
        (d.TorusQuot (T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S)) ↔
      CompactSpace ((d.restrictFix x hx).TorusQuot T') := by
  obtain ⟨Φ, hc, hbij, -⟩ := d.exists_torusQuotHom_fixMap_sup hx T' hS
  constructor
  · intro _
    have := d.t2Space_torusQuot
      (T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S)
    have : SigmaCompactSpace ((d.restrictFix x hx).TorusQuot T') :=
      isSigmaCompact_univ_iff.mp (by
        rw [← Set.range_eq_univ.mpr (QuotientGroup.mk_surjective
          (s := (d.restrictFix x hx).scalarsIn T'))]
        exact isSigmaCompact_range QuotientGroup.continuous_mk)
    have : SigmaCompactSpace (d.TorusQuot S) :=
      isSigmaCompact_univ_iff.mp (by
        rw [← Set.range_eq_univ.mpr (QuotientGroup.mk_surjective (s := d.scalarsIn S))]
        exact isSigmaCompact_range QuotientGroup.continuous_mk)
    have hopen : IsOpenMap Φ := Φ.isOpenMap_of_sigmaCompact hbij.2 hc
    let h := (Equiv.ofBijective Φ hbij).toHomeomorphOfContinuousOpen hc hopen
    have := h.symm.compactSpace
    exact Function.Surjective.compactSpace _root_.continuous_fst
      (Prod.fst_surjective (β := d.TorusQuot S))
  · intro _
    exact Function.Surjective.compactSpace hc hbij.2

/-- **Product decomposition of `(μ(T') ⊔ S)(F)/A(F)` with its probability Haar measure**, for
`S ≤ T_x` and `T'(F)/A'(F)`, `S(F)/A(F)` compact: `(a, b) ↦ μ(a) b` induces an isomorphism of
topological groups `T'(F)/A'(F) × S(F)/A(F) ≃ (μ(T') ⊔ S)(F)/A(F)` (a continuous bijection from a
compact space to a Hausdorff one), and it carries the product of the probability Haar measures to
the probability Haar measure (both are Haar probability measures; the quotients are second
countable, so the product σ-algebra is the Borel one).  An ingredient for the Weyl integration on
`T_y = μ(T'_{y'}) T_u` in Thesis §6.5 (proof of Lemma 6.5.4) and BP p. 237. -/
theorem exists_continuousMulEquiv_torusQuot_fixMap_sup
    (T' : Subgroup ↥(GSpin (d.restrictFix x hx).QW)) {S : Subgroup ↥(GSpin d.QW)}
    (hS : S ≤ d.torusOf x) [CompactSpace ((d.restrictFix x hx).TorusQuot T')]
    [CompactSpace (d.TorusQuot S)] :
    letI : MeasurableSpace ((d.restrictFix x hx).TorusQuot T') := borel _
    letI : MeasurableSpace (d.TorusQuot S) := borel _
    letI : MeasurableSpace
        (d.TorusQuot (T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S)) :=
      borel _
    haveI : BorelSpace ((d.restrictFix x hx).TorusQuot T') := ⟨rfl⟩
    haveI : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
    haveI : BorelSpace
        (d.TorusQuot (T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S)) := ⟨rfl⟩
    ∃ e : (d.restrictFix x hx).TorusQuot T' × d.TorusQuot S ≃ₜ*
        d.TorusQuot (T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S),
      (∀ (a : ↥T') (b : ↥S), e ((a : (d.restrictFix x hx).TorusQuot T'), (b : d.TorusQuot S)) =
        ((⟨GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b,
          Subgroup.mul_mem_sup ⟨a, a.2, rfl⟩ b.2⟩ :
            ↥(T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S)) :
          d.TorusQuot (T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S))) ∧
      ((probHaar ((d.restrictFix x hx).TorusQuot T')).prod (probHaar (d.TorusQuot S))).map e =
        probHaar
          (d.TorusQuot (T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S)) := by
  set K := T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S
  let _ : MeasurableSpace ((d.restrictFix x hx).TorusQuot T') := borel _
  have _ : BorelSpace ((d.restrictFix x hx).TorusQuot T') := ⟨rfl⟩
  let _ : MeasurableSpace (d.TorusQuot S) := borel _
  have _ : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
  let _ : MeasurableSpace (d.TorusQuot K) := borel _
  have _ : BorelSpace (d.TorusQuot K) := ⟨rfl⟩
  have := subgroup_secondCountableTopology F (CliffordAlgebra d.QW) (GSpin d.QW)
  have := subgroup_secondCountableTopology F (CliffordAlgebra (d.restrictFix x hx).QW)
    (GSpin (d.restrictFix x hx).QW)
  have : SecondCountableTopology ↥T' := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ↥S := IsEmbedding.subtypeVal.secondCountableTopology
  have := d.t2Space_torusQuot K
  obtain ⟨Φ, hc, hbij, hform⟩ := d.exists_torusQuotHom_fixMap_sup hx T' hS
  have : CompactSpace (d.TorusQuot K) := Function.Surjective.compactSpace hc hbij.2
  let h := hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hbij)
  let e : (d.restrictFix x hx).TorusQuot T' × d.TorusQuot S ≃ₜ* d.TorusQuot K :=
    { MulEquiv.ofBijective Φ hbij with
      continuous_toFun := hc
      continuous_invFun := h.symm.continuous }
  refine ⟨e, hform, ?_⟩
  have hem : Measurable e := e.continuous.measurable
  have : IsProbabilityMeasure
      (((probHaar ((d.restrictFix x hx).TorusQuot T')).prod (probHaar (d.TorusQuot S))).map e) :=
    (Measure.isProbabilityMeasure_map_iff hem.aemeasurable).mpr inferInstance
  have : (((probHaar ((d.restrictFix x hx).TorusQuot T')).prod
      (probHaar (d.TorusQuot S))).map e).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure _ e.toMulEquiv.toMonoidHom e.continuous
      e.surjective
  have : R1Space (d.TorusQuot K) := T2Space.r1Space
  have : WeaklyLocallyCompactSpace (d.TorusQuot K) := instWeaklyLocallyCompactSpaceOfCompactSpace
  have : LocallyCompactSpace (d.TorusQuot K) := WeaklyLocallyCompactSpace.locallyCompactSpace
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- **Integration over `(μ(T') ⊔ S)(F)/A(F)` as integration over `T'(F)/A'(F) × S(F)/A(F)`** (both
compact, `S ≤ T_x`), for `f` invariant under the scalars (so that the choice of representatives
does not matter): `exists_continuousMulEquiv_torusQuot_fixMap_sup`.  The iterated form follows
by Fubini (`MeasureTheory.integral_prod`) when `f` is integrable. -/
theorem integral_torusQuot_fixMap_sup (T' : Subgroup ↥(GSpin (d.restrictFix x hx).QW))
    {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x)
    [CompactSpace ((d.restrictFix x hx).TorusQuot T')] [CompactSpace (d.TorusQuot S)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ↥(GSpin d.QW) → E)
    (hf : ∀ g (c : Fˣ), f (g * scalarGSpin d.QW c) = f g) :
    letI : MeasurableSpace ((d.restrictFix x hx).TorusQuot T') := borel _
    letI : MeasurableSpace (d.TorusQuot S) := borel _
    letI : MeasurableSpace
        (d.TorusQuot (T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S)) :=
      borel _
    haveI : BorelSpace ((d.restrictFix x hx).TorusQuot T') := ⟨rfl⟩
    haveI : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
    haveI : BorelSpace
        (d.TorusQuot (T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S)) := ⟨rfl⟩
    ∫ q, f (Quotient.out q :
        ↥(T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S))
      ∂(probHaar
        (d.TorusQuot (T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S))) =
      ∫ pq, f (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg (Quotient.out pq.1 : ↥T') *
          (Quotient.out pq.2 : ↥S))
        ∂((probHaar ((d.restrictFix x hx).TorusQuot T')).prod (probHaar (d.TorusQuot S))) := by
  set K := T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S
  let _ : MeasurableSpace ((d.restrictFix x hx).TorusQuot T') := borel _
  have _ : BorelSpace ((d.restrictFix x hx).TorusQuot T') := ⟨rfl⟩
  let _ : MeasurableSpace (d.TorusQuot S) := borel _
  have _ : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
  let _ : MeasurableSpace (d.TorusQuot K) := borel _
  have _ : BorelSpace (d.TorusQuot K) := ⟨rfl⟩
  have := subgroup_secondCountableTopology F (CliffordAlgebra d.QW) (GSpin d.QW)
  have := subgroup_secondCountableTopology F (CliffordAlgebra (d.restrictFix x hx).QW)
    (GSpin (d.restrictFix x hx).QW)
  have : SecondCountableTopology ↥T' := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ↥S := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨e, he, hmap⟩ := d.exists_continuousMulEquiv_torusQuot_fixMap_sup hx T' hS
  have hme : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [← hmap, hme.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
  obtain ⟨p, q⟩ := pq
  set k : ↥K := ⟨GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg (Quotient.out p : ↥T') *
    (Quotient.out q : ↥S), Subgroup.mul_mem_sup ⟨_, (Quotient.out p).2, rfl⟩ (Quotient.out q).2⟩
  have hk : e (p, q) = (k : d.TorusQuot K) := by
    conv_lhs => rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' q]
    exact he _ _
  have h := QuotientGroup.leftRel_apply.mp
    (Quotient.exact (hk.symm.trans (QuotientGroup.out_eq' (e (p, q))).symm))
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp h
  have hout : ((Quotient.out (e (p, q)) : ↥K) : ↥(GSpin d.QW)) =
      (k : ↥(GSpin d.QW)) * scalarGSpin d.QW c := by
    rw [hc]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  change f ((Quotient.out (e (p, q)) : ↥K) : ↥(GSpin d.QW)) = f (k : ↥(GSpin d.QW))
  rw [hout, hf]

/-- **Integrability on `(μ(T') ⊔ S)(F)/A(F)` iff on `T'(F)/A'(F) × S(F)/A(F)`** (both compact,
`S ≤ T_x`), for a scalar-invariant function `f`: transport along the homeomorphism and measure
equivalence `exists_continuousMulEquiv_torusQuot_fixMap_sup`
(`MeasurableEmbedding.integrable_map_iff`). -/
theorem integrable_torusQuot_fixMap_sup_iff (T' : Subgroup ↥(GSpin (d.restrictFix x hx).QW))
    {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x)
    [CompactSpace ((d.restrictFix x hx).TorusQuot T')] [CompactSpace (d.TorusQuot S)]
    {E : Type*} [NormedAddCommGroup E] (f : ↥(GSpin d.QW) → E)
    (hf : ∀ g (c : Fˣ), f (g * scalarGSpin d.QW c) = f g) :
    letI : MeasurableSpace ((d.restrictFix x hx).TorusQuot T') := borel _
    letI : MeasurableSpace (d.TorusQuot S) := borel _
    letI : MeasurableSpace
        (d.TorusQuot (T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S)) :=
      borel _
    haveI : BorelSpace ((d.restrictFix x hx).TorusQuot T') := ⟨rfl⟩
    haveI : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
    haveI : BorelSpace
        (d.TorusQuot (T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S)) := ⟨rfl⟩
    Integrable (fun q => f (Quotient.out q :
        ↥(T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S)))
      (probHaar
        (d.TorusQuot (T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S))) ↔
      Integrable (fun pq => f (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg
          (Quotient.out pq.1 : ↥T') * (Quotient.out pq.2 : ↥S)))
        ((probHaar ((d.restrictFix x hx).TorusQuot T')).prod (probHaar (d.TorusQuot S))) := by
  set K := T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S
  let _ : MeasurableSpace ((d.restrictFix x hx).TorusQuot T') := borel _
  have _ : BorelSpace ((d.restrictFix x hx).TorusQuot T') := ⟨rfl⟩
  let _ : MeasurableSpace (d.TorusQuot S) := borel _
  have _ : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
  let _ : MeasurableSpace (d.TorusQuot K) := borel _
  have _ : BorelSpace (d.TorusQuot K) := ⟨rfl⟩
  have := subgroup_secondCountableTopology F (CliffordAlgebra d.QW) (GSpin d.QW)
  have := subgroup_secondCountableTopology F (CliffordAlgebra (d.restrictFix x hx).QW)
    (GSpin (d.restrictFix x hx).QW)
  have : SecondCountableTopology ↥T' := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ↥S := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨e, he, hmap⟩ := d.exists_continuousMulEquiv_torusQuot_fixMap_sup hx T' hS
  have hme : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [← hmap, hme.integrable_map_iff]
  refine integrable_congr (Filter.Eventually.of_forall fun pq => ?_)
  obtain ⟨p, q⟩ := pq
  set k : ↥K := ⟨GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg (Quotient.out p : ↥T') *
    (Quotient.out q : ↥S),
    Subgroup.mul_mem_sup ⟨_, (Quotient.out p).property, rfl⟩ (Quotient.out q).property⟩
  have hk : e (p, q) = (k : d.TorusQuot K) := by
    conv_lhs => rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' q]
    exact he _ _
  have h := QuotientGroup.leftRel_apply.mp
    (Quotient.exact (hk.symm.trans (QuotientGroup.out_eq' (e (p, q))).symm))
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp h
  have hout : ((Quotient.out (e (p, q)) : ↥K) : ↥(GSpin d.QW)) =
      (k : ↥(GSpin d.QW)) * scalarGSpin d.QW c := by
    rw [hc]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  change f ((Quotient.out (e (p, q)) : ↥K) : ↥(GSpin d.QW)) = f (k : ↥(GSpin d.QW))
  rw [hout, hf]

/-- **`Γ(G,H)` at the points `y = μ(y') u` near `x`** (Thesis §6.5, proof of Lemma 6.5.4; BP
Lemma 11.1.1, pp. 236–237): for `u ∈ Γ(G,H) ∩ T_x` with `W'_u = W'_x`, if every element commuting
with `y = μ(y') u` commutes with `x` (`G_y ⊆ G_x`), then `y ∈ Γ(G,H)` iff `y' ∈ Γ(G'_x,H'_x)`.
`T_y = μ(T'_{y'}) · T_u` (`torusOf_fixMap_mul_gen`) with `μ(T'_{y'})` and `T_u ≤ T_x` commuting, so
`T_y` is commutative iff `T'_{y'}` is; `T_y(F)/A(F)` is compact iff `T'_{y'}(F)/A'(F)` is
(`compactSpace_torusQuot_fixMap_sup_iff`, `T_u(F)/A(F)` being compact); and `μ(y') u` is
semisimple iff `μ(y')` is (`u` semisimple, commuting with `μ(y')`), iff `y'` is
(`isSS_map_iff`).  The condition `u ∈ Γ(G,H)` is a hypothesis; the converse direction for `u` is
not covered here. -/
theorem isGammaElt_fixMap_mul_iff
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (y' : ↥(GSpin (d.restrictFix x hx).QW)) {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥(GSpin d.QW),
      g * (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
        (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) * g → g * x = x * g) :
    d.IsGammaElt (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) ↔
      (d.restrictFix x hx).IsGammaElt y' := by
  set μ := GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg with hμ
  have hinj : Function.Injective μ := GSpin.map_injective _ _
  have hT := d.torusOf_fixMap_mul_gen hx hss y' hu hfu huΓ.1 huΓ.2.1 hcent
  have hTu : d.torusOf u ≤ d.torusOf x := by
    intro t ht
    have hxu : x ∈ d.torusOf u := ⟨Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_centralizer_singleton_iff.mp hu.1).symm, fun v hv => by
        rw [hfu] at hv; exact (_root_.GSpinGGP.mem_fixedSub_iff x v).mp hv⟩
    refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr (huΓ.2.1 t ht x hxu).symm.eq.symm, ?_⟩
    rw [← hfu]
    exact ht.2
  have hc : Commute ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
      (((μ y' : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) := by
    have := congrArg (fun g : ↥(GSpin d.QW) => ((g : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW)) (d.commute_fixMap_of_mem_torusOf hx hu y').eq
    simp only [Subgroup.coe_mul, Units.val_mul] at this
    exact this
  have hss_iff : IsSS F (((μ y' * u : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW) ↔
      IsSS F (((y' : (CliffordAlgebra (d.restrictFix x hx).QW)ˣ)) :
        CliffordAlgebra (d.restrictFix x hx).QW) := by
    rw [← isSS_map_iff (d.fixIsoW x) (d.restrictFix x hx).nondeg,
      ← GSpin.coe_map (d.fixIsoW x) (d.restrictFix x hx).nondeg, ← hμ,
      Subgroup.coe_mul, Units.val_mul]
    constructor
    · intro h
      have e : (((μ y' : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) =
          (((μ y' : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) *
            ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
            (((u : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
              CliffordAlgebra d.QW) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      rw [e]
      exact isSS_mul_of_commute ((hc.symm.mul_left (Commute.refl _)).units_inv_right) h
        (isSS_coe_inv huΓ.1)
    · intro h
      exact isSS_mul_of_commute hc.symm h huΓ.1
  have hcomm_iff : (∀ a ∈ ((d.restrictFix x hx).torusOf y').map μ ⊔ d.torusOf u,
      ∀ b ∈ ((d.restrictFix x hx).torusOf y').map μ ⊔ d.torusOf u, Commute a b) ↔
      ∀ a ∈ (d.restrictFix x hx).torusOf y', ∀ b ∈ (d.restrictFix x hx).torusOf y',
        Commute a b := by
    constructor
    · intro h a ha b hb
      have := (h (μ a) (Subgroup.mem_sup_left ⟨a, ha, rfl⟩) (μ b)
        (Subgroup.mem_sup_left ⟨b, hb, rfl⟩)).eq
      rw [← map_mul, ← map_mul] at this
      exact hinj this
    · intro h g hg k hk
      obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := d.exists_fixMap_mul_eq_of_mem_sup hx _ hTu hg
      obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := d.exists_fixMap_mul_eq_of_mem_sup hx _ hTu hk
      refine Commute.mul_left (Commute.mul_right ((h a₁ ha₁ a₂ ha₂).map μ)
        (d.commute_fixMap_of_mem_torusOf hx (hTu hb₂) a₁).symm)
        (Commute.mul_right (d.commute_fixMap_of_mem_torusOf hx (hTu hb₁) a₂)
          (huΓ.2.1 b₁ hb₁ b₂ hb₂))
  have : CompactSpace (d.TorusQuot (d.torusOf u)) := huΓ.2.2
  have : SigmaCompactSpace ↥((d.restrictFix x hx).torusOf y') :=
    sigmaCompactSpace_torusOf (d := d.restrictFix x hx) y'
  have : SigmaCompactSpace ↥(d.torusOf u) := sigmaCompactSpace_torusOf u
  unfold IsGammaElt
  rw [hT, hss_iff, hcomm_iff, d.compactSpace_torusQuot_fixMap_sup_iff hx _ hTu]

/-- **`T_b ⊆ T_{μ(a) b}`** for `b ∈ T_x` with `W'_b = W'_x`: every element of `T_b` fixes
`W'_b = W'_x`, so it commutes with `μ(a)` (`GSpin.commute_map_of_specP_eq`), commutes with `b`,
and fixes `W'_{μ(a) b} ⊆ W'_x` (`exists_eq_fixIsoW_of_mem_fixedSub_fixMap_mul`). -/
theorem torusOf_le_torusOf_fixMap_mul (a : ↥(GSpin (d.restrictFix x hx).QW))
    {b : ↥(GSpin d.QW)} (hb : b ∈ d.torusOf x) (hfb : fixedSub b = fixedSub x) :
    d.torusOf b ≤ d.torusOf (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b) := by
  intro s hs
  have hsfix : ∀ v ∈ fixedSub x, specP d.QW s v = v := fun v hv => hs.2 v (hfb ▸ hv)
  have hsμ : Commute s (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a) :=
    GSpin.commute_map_of_specP_eq _ _ (fun w => hsfix _ (d.fixIsoW_mem x w)) a
  have hsb : Commute s b := Subgroup.mem_centralizer_singleton_iff.mp hs.1
  refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr (hsμ.mul_right hsb), fun v hv => ?_⟩
  obtain ⟨w, -, rfl⟩ := d.exists_eq_fixIsoW_of_mem_fixedSub_fixMap_mul hx a hb hfb hv
  exact hsfix _ (d.fixIsoW_mem x w)

/-- **`T_b = S` whenever `T_{μ(a) b} = μ(T') ⊔ S` is commutative**, for `S ≤ T_x` containing the
scalars and `b ∈ S` with `W'_b = W'_x`: `S ≤ T_b` by commutativity of `T_{μ(a) b}` and
`W'_b = W'_x`; conversely, `t ∈ T_b ≤ T_{μ(a) b} = μ(T') · S` writes `t = μ(a') s`, where
`P(μ(a')) = P(t) P(s)⁻¹` fixes `W'_x`, so `a'` is a scalar (`ker_specP`) and `t ∈ S`. -/
theorem torusOf_eq_of_torusOf_fixMap_mul_eq (T' : Subgroup ↥(GSpin (d.restrictFix x hx).QW))
    {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x)
    (hSsc : ∀ c : Fˣ, scalarGSpin d.QW c ∈ S) (a : ↥(GSpin (d.restrictFix x hx).QW))
    {b : ↥(GSpin d.QW)} (hb : b ∈ S) (hfb : fixedSub b = fixedSub x)
    (hcomm : ∀ g ∈ d.torusOf (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b),
      ∀ h ∈ d.torusOf (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b), Commute g h)
    (hTy : d.torusOf (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b) =
      T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S) :
    d.torusOf b = S := by
  set μ := GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg with hμ
  apply le_antisymm
  · intro t ht
    have htT : t ∈ T'.map μ ⊔ S := hTy ▸ d.torusOf_le_torusOf_fixMap_mul hx a (hS hb) hfb ht
    obtain ⟨a', -, s, hs, rfl⟩ := d.exists_fixMap_mul_eq_of_mem_sup hx T' hS htT
    have hspec : specP (d.restrictFix x hx).QW a' = 1 := by
      refine LinearEquiv.ext fun w => d.fixIsoW_injective x ?_
      have hvx : d.fixIsoW x w ∈ fixedSub x := d.fixIsoW_mem x w
      have h1 : specP d.QW (μ a' * s) (d.fixIsoW x w) = d.fixIsoW x w := ht.2 _ (hfb ▸ hvx)
      rw [specP_mul_apply, (hS hs).2 _ hvx, hμ, specP_map_apply] at h1
      exact h1
    have hker : a' ∈ (specP (d.restrictFix x hx).QW).ker := hspec
    rw [ker_specP (d.restrictFix x hx).nondeg] at hker
    obtain ⟨c, rfl⟩ := hker
    rw [map_scalarGSpin]
    exact S.mul_mem (hSsc c) hs
  · intro s hs
    refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr
      (hcomm s (hTy ▸ Subgroup.mem_sup_right hs) b (hTy ▸ Subgroup.mem_sup_right hb)).eq,
      fun v hv => (hS hs).2 v (hfb ▸ hv)⟩

end GGPData

end GSpinGGP
