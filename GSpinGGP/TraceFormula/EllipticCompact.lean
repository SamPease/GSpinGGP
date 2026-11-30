/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.RegularSetAG
import GSpinGGP.TraceFormula.RegularCentralizer
import GSpinGGP.GGP.TorusCount

/-!
# Elliptic regular elements are conjugate into a compact set modulo `A_G(F)`

Ingredients of `LitTF.exists_isCompact_ellRegSet_modConjAG` (`TraceFormula/StronglyCuspidal.lean`):
the elliptic regular set of `G(F) = GSpin(W)(F) × GSpin(V)(F)` is compact modulo conjugation and
`A_G(F)`.

* `exists_isCompact_subset_mul_of_isCompact_image_mk`: a set with compact image in `H ⧸ N`
  (`H` locally compact) lies in `K · N` with `K` compact.
* `GGPData.exists_isCompact_conj_mem_mul_scalars`: every `x ∈ Γ(G,H)` has a conjugate in `K · F^×`
  for one compact `K`; from the finiteness of the conjugacy classes of the tori `T_x`
  (`finite_gammaClass`: Borel–Serre's Thm 6.1 and the twisting argument) and the compactness of
  `T_x(F)/F^×` for each representative.
* `GGPData.exists_isCompact_conj_mem_mul_scalars_of_regular`: a regular semisimple `x` whose
  centralizer is commutative and compact modulo scalars lies in `Γ(G,H)` (its torus `T_x` is a
  closed subgroup of the centralizer containing the scalars), so the same holds for it.
* `GGPData.exists_isCompact_commute_fst`, `GGPData.exists_isCompact_commute_snd`: for
  `g ∈ G_ell,reg(F)` and a factor `U ∈ {W, V}` that is not a hyperbolic plane, the centralizer of
  `g_U` is compact modulo the scalars `A_{GSpin(U)}(F)` (ellipticity is *defined* by compactness
  of `Z_G(g)` modulo `A_G(F)`, `ellipticRegularSet`).
* `GGPData.exists_isCompact_fst_ellRegSet`, `GGPData.exists_isCompact_snd_ellRegSet`: the
  components `g_W`, `g_V` are conjugate into a fixed compact set modulo `A_{GSpin(U)}(F)`.  For a
  hyperbolic plane `U`, `A_{GSpin(U)} = GSpin(U)` and there is nothing to prove.  The `V` factor is
  transported (`GSpin.map` of an isometry `F^n ≅ V`) to the `W` factor of an auxiliary GGP datum
  `d'` with `W' ≅ V`, to which `finite_gammaClass d'` applies; Borel–Serre's theorem behind it
  holds for every linear algebraic group, so no statement beyond `finite_H1_normalizerBar` (for
  `d'`) is used.
-/

noncomputable section

open Topology

namespace GSpinGGP

/-! ## Compact lifts through quotient maps -/

/-- **Compact lift**: in a locally compact group `H`, a set `s` whose image in `H ⧸ N` is compact
lies in `K * N` for a compact `K`. -/
theorem exists_isCompact_subset_mul_of_isCompact_image_mk {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] (N : Subgroup H)
    {s : Set H} (hs : IsCompact (QuotientGroup.mk '' s : Set (H ⧸ N))) :
    ∃ K : Set H, IsCompact K ∧ ∀ y ∈ s, ∃ k ∈ K, ∃ n ∈ N, y = k * n := by
  choose C hC hCn using fun h : H => exists_compact_mem_nhds h
  obtain ⟨t, -, htf, hcov⟩ := hs.elim_finite_subcover_image
    (b := s) (c := fun h => (QuotientGroup.mk '' interior (C h) : Set (H ⧸ N)))
    (fun h _ => QuotientGroup.isOpenMap_coe _ isOpen_interior) (by
      rintro _ ⟨y, hy, rfl⟩
      exact Set.mem_iUnion₂.2 ⟨y, hy, y, mem_interior_iff_mem_nhds.2 (hCn y), rfl⟩)
  refine ⟨⋃ h ∈ t, C h, htf.isCompact_biUnion fun h _ => hC h, fun y hy => ?_⟩
  obtain ⟨h, hh, z, hz, hzy⟩ := Set.mem_iUnion₂.1 (hcov ⟨y, hy, rfl⟩)
  exact ⟨z, Set.mem_iUnion₂.2 ⟨h, hh, interior_subset hz⟩, z⁻¹ * y,
    QuotientGroup.eq.1 hzy, by group⟩

/-! ## Transport of `GSpin` along an isometry -/

section Transport

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
  [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
  {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}

/-- `GSpin.map` along `e⁻¹` inverts `GSpin.map` along an isometry equivalence `e`. -/
theorem GSpin.map_symm_map (e : Q₁.IsometryEquiv Q₂) (h₁ : IsNondeg Q₁) (h₂ : IsNondeg Q₂)
    (g : GSpin Q₁) : GSpin.map e.symm.toIsometry h₂ (GSpin.map e.toIsometry h₁ g) = g :=
  Subtype.ext (Units.ext ((CliffordAlgebra.equivOfIsometry e).symm_apply_apply _))

/-- `GSpin.map f` is continuous (it is induced by the linear map `C(f)`). -/
theorem GSpin.continuous_map [TopologicalSpace K] [IsTopologicalRing K] (f : Q₁ →qᵢ Q₂)
    (h₁ : IsNondeg Q₁) : Continuous (GSpin.map f h₁) := by
  have hmap : Continuous (CliffordAlgebra.map f) :=
    IsModuleTopology.continuous_of_linearMap (CliffordAlgebra.map f).toLinearMap
  apply continuous_induced_rng.2
  rw [Units.continuous_iff]
  exact ⟨hmap.comp (Units.continuous_val.comp continuous_subtypeVal),
    hmap.comp (Units.continuous_coe_inv.comp continuous_subtypeVal)⟩

end Transport

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

/-! ## Elements of `Γ(G,H)` are conjugate into a fixed compact set modulo scalars -/

/-- **Finitely many tori, one compact set**: there is a compact `K ⊆ GSpin(W)(F)` such that every
`x ∈ Γ(G,H)` has a `GSpin(W)(F)`-conjugate in `K · F^×`. -/
theorem exists_isCompact_conj_mem_mul_scalars (d : GGPData F) :
    ∃ K : Set ↥(GSpin d.QW), IsCompact K ∧ ∀ x : ↥(GSpin d.QW), d.IsGammaElt x →
      ∃ u : ↥(GSpin d.QW), ∃ k ∈ K, ∃ c : Fˣ, u * x * u⁻¹ = k * scalarGSpin d.QW c := by
  have := finite_gammaClass d
  have hlift : ∀ c : GammaClass d, ∃ Kc : Set ↥(GSpin d.QW), IsCompact Kc ∧
      ∀ t ∈ (Quot.out c).val, ∃ k ∈ Kc, ∃ a : Fˣ, t = k * scalarGSpin d.QW a := by
    intro c
    obtain ⟨z, hz, hzT⟩ := (Quot.out c).property
    have := hz.2.2
    have : LocallyCompactSpace ↥(GSpin d.QW) :=
      subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin d.QW)
    have : LocallyCompactSpace ↥(d.torusOf z) :=
      (isClosed_torusOf z).isClosedEmbedding_subtypeVal.locallyCompactSpace
    obtain ⟨K₀, hK₀, hK₀s⟩ := exists_isCompact_subset_mul_of_isCompact_image_mk
      (d.scalarsIn (d.torusOf z)) (s := Set.univ)
      (by rw [Set.image_univ_of_surjective QuotientGroup.mk_surjective]; exact isCompact_univ)
    refine ⟨Subtype.val '' K₀, hK₀.image continuous_subtypeVal, fun t ht => ?_⟩
    rw [← hzT] at ht
    obtain ⟨k, hk, n, hn, he⟩ := hK₀s ⟨t, ht⟩ trivial
    obtain ⟨a, ha⟩ := Subgroup.mem_subgroupOf.1 hn
    exact ⟨k, ⟨k, hk, rfl⟩, a, by rw [ha]; exact congrArg Subtype.val he⟩
  choose Kc hKc hKcs using hlift
  refine ⟨⋃ c, Kc c, isCompact_iUnion hKc, fun x hx => ?_⟩
  obtain ⟨g, -, hgT⟩ := exists_conj_torusOf_eq_out hx rfl
  have hmem := self_mem_torusOf (d := d) (g * x * g⁻¹)
  rw [hgT] at hmem
  obtain ⟨k, hk, a, he⟩ := hKcs _ _ hmem
  exact ⟨g, k, Set.mem_iUnion.2 ⟨_, hk⟩, a, he⟩

/-- **Regular elements with centralizer compact modulo scalars** are conjugate into a fixed compact
set modulo scalars. -/
theorem exists_isCompact_conj_mem_mul_scalars_of_regular (d : GGPData F) :
    ∃ K : Set ↥(GSpin d.QW), IsCompact K ∧ ∀ x : ↥(GSpin d.QW),
      IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) →
      (∀ s t : ↥(GSpin d.QW), Commute s x → Commute t x → Commute s t) →
      (∃ C : Set ↥(GSpin d.QW), IsCompact C ∧
        ∀ s : ↥(GSpin d.QW), Commute s x → ∃ k ∈ C, ∃ c : Fˣ, s = k * scalarGSpin d.QW c) →
      ∃ u : ↥(GSpin d.QW), ∃ k ∈ K, ∃ c : Fˣ, u * x * u⁻¹ = k * scalarGSpin d.QW c := by
  obtain ⟨K, hK, hKs⟩ := exists_isCompact_conj_mem_mul_scalars d
  refine ⟨K, hK, fun x hss hcomm ⟨C, hC, hCs⟩ => hKs x ⟨hss, fun a ha b hb => ?_, ?_⟩⟩
  · exact hcomm a b (Subgroup.mem_centralizer_singleton_iff.1 ha.1)
      (Subgroup.mem_centralizer_singleton_iff.1 hb.1)
  · have hsc : ∀ c : Fˣ, scalarGSpin d.QW c ∈ d.torusOf x := fun c =>
      ⟨Subgroup.mem_centralizer_singleton_iff.2 (scalarGSpin_commute d.QW c x),
        fun w _ => by rw [specP_scalarGSpin]; rfl⟩
    have hK' : IsCompact (Subtype.val ⁻¹' C : Set ↥(d.torusOf x)) :=
      (isClosed_torusOf x).isClosedEmbedding_subtypeVal.isCompact_preimage hC
    refine ⟨?_⟩
    convert hK'.image (QuotientGroup.continuous_mk (N := d.scalarsIn (d.torusOf x)))
    refine (Set.eq_univ_of_forall fun q => ?_).symm
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk, c, he⟩ := hCs t (Subgroup.mem_centralizer_singleton_iff.1 t.property.1)
    have hkT : k ∈ d.torusOf x := by
      have : k = t * scalarGSpin d.QW c⁻¹ := by rw [he, map_inv]; group
      rw [this]; exact mul_mem t.property (hsc _)
    refine ⟨⟨k, hkT⟩, hk, ?_⟩
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ⟨c, ?_⟩)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, he]
    group

/-- **The centralizer of the `W`-component is compact modulo scalars** for `g ∈ G_ell,reg(F)`,
when `W` is not a hyperbolic plane (so that `A_{GSpin(W)}` is the scalars): `s ↦ (s, 1)` maps
`Z(g_W)` into `Z_G(g)`, which is compact modulo `A_G(F)` by definition of ellipticity. -/
theorem exists_isCompact_commute_fst (d : GGPData F) (hW : ¬ IsHypPlane d.QW) {g : ↥d.G}
    (hg : g ∈ d.ellRegSet) :
    ∃ C : Set ↥(GSpin d.QW), IsCompact C ∧ ∀ s : ↥(GSpin d.QW), Commute s (d.fst g) →
      ∃ k ∈ C, ∃ c : Fˣ, s = k * scalarGSpin d.QW c := by
  obtain ⟨KG, hKG, hKGs⟩ := exists_isCompact_subset_mul_of_isCompact_image_mk d.AG hg.2
  refine ⟨d.fst '' KG, hKG.image d.continuous_fst, fun s hs => ?_⟩
  have hmem : d.pair (s, 1) ∈ Subgroup.centralizer ({g} : Set ↥d.G) := by
    rw [Subgroup.mem_centralizer_singleton_iff, ← d.pair_fst_snd g]
    have : Commute ((s, 1) : GSpin d.QW × GSpin d.QV) (d.fst g, d.snd g) :=
      Prod.ext hs.eq (by simp)
    exact this.map d.pair
  obtain ⟨k, hk, n, ⟨p, hp, rfl⟩, he⟩ := hKGs _ hmem
  have hp1 := hp.1
  rw [splitCentralGSpin, ite_eq_right_of_eq_false _ _ (eq_false hW)] at hp1
  obtain ⟨c, hc⟩ := hp1
  refine ⟨d.fst k, ⟨k, hk, rfl⟩, c, ?_⟩
  have := congrArg d.fst he
  rw [map_mul, fst_pair] at this
  rw [hc]
  exact this

/-- `V`-analogue of `exists_isCompact_commute_fst`. -/
theorem exists_isCompact_commute_snd (d : GGPData F) (hV : ¬ IsHypPlane d.QV) {g : ↥d.G}
    (hg : g ∈ d.ellRegSet) :
    ∃ C : Set ↥(GSpin d.QV), IsCompact C ∧ ∀ s : ↥(GSpin d.QV), Commute s (d.snd g) →
      ∃ k ∈ C, ∃ c : Fˣ, s = k * scalarGSpin d.QV c := by
  obtain ⟨KG, hKG, hKGs⟩ := exists_isCompact_subset_mul_of_isCompact_image_mk d.AG hg.2
  refine ⟨d.snd '' KG, hKG.image d.continuous_snd, fun s hs => ?_⟩
  have hmem : d.pair (1, s) ∈ Subgroup.centralizer ({g} : Set ↥d.G) := by
    rw [Subgroup.mem_centralizer_singleton_iff, ← d.pair_fst_snd g]
    have : Commute ((1, s) : GSpin d.QW × GSpin d.QV) (d.fst g, d.snd g) :=
      Prod.ext (by simp) hs.eq
    exact this.map d.pair
  obtain ⟨k, hk, n, ⟨p, hp, rfl⟩, he⟩ := hKGs _ hmem
  have hp2 := hp.2
  rw [splitCentralGSpin, ite_eq_right_of_eq_false _ _ (eq_false hV)] at hp2
  obtain ⟨c, hc⟩ := hp2
  refine ⟨d.snd k, ⟨k, hk, rfl⟩, c, ?_⟩
  have := congrArg d.snd he
  rw [map_mul, snd_pair] at this
  rw [hc]
  exact this

/-- The `W`-components of `G_ell,reg(F)` are conjugate into a fixed compact set modulo
`A_{GSpin(W)}(F)`. -/
theorem exists_isCompact_fst_ellRegSet (d : GGPData F) :
    ∃ K : Set ↥(GSpin d.QW), IsCompact K ∧ ∀ g ∈ d.ellRegSet,
      ∃ u : ↥(GSpin d.QW), ∃ k ∈ K, ∃ a ∈ splitCentralGSpin d.QW, u * d.fst g * u⁻¹ = k * a := by
  by_cases hW : IsHypPlane d.QW
  · refine ⟨{1}, isCompact_singleton, fun g _ => ⟨1, 1, rfl, d.fst g, ?_, by group⟩⟩
    rw [splitCentralGSpin, ite_eq_left_of_eq_true _ _ (eq_true hW)]; trivial
  obtain ⟨K, hK, hKs⟩ := exists_isCompact_conj_mem_mul_scalars_of_regular d
  refine ⟨K, hK, fun g hg => ?_⟩
  obtain ⟨hss, hab⟩ := hg.1
  have hssW := isSS_algHom (AlgHom.fst F _ _) hss
  obtain ⟨habW, -⟩ := isLieAbelian_lieCentralizer_fst_snd d hab
  obtain ⟨u, k, hk, c, he⟩ := hKs (d.fst g) hssW
    (fun s t hs ht => commute_of_isRegular d.nondeg (d.fst g) hssW habW hs ht)
    (exists_isCompact_commute_fst d hW hg)
  exact ⟨u, k, hk, _, scalarGSpin_mem_splitCentralGSpin _ c, he⟩

/-- The `V`-components of `G_ell,reg(F)` are conjugate into a fixed compact set modulo
`A_{GSpin(V)}(F)`. -/
theorem exists_isCompact_snd_ellRegSet (d : GGPData F) :
    ∃ K : Set ↥(GSpin d.QV), IsCompact K ∧ ∀ g ∈ d.ellRegSet,
      ∃ v : ↥(GSpin d.QV), ∃ k ∈ K, ∃ a ∈ splitCentralGSpin d.QV, v * d.snd g * v⁻¹ = k * a := by
  by_cases hV : IsHypPlane d.QV
  · refine ⟨{1}, isCompact_singleton, fun g _ => ⟨1, 1, rfl, d.snd g, ?_, by group⟩⟩
    rw [splitCentralGSpin, ite_eq_left_of_eq_true _ _ (eq_true hV)]; trivial
  -- the auxiliary datum `d'` with `W' ≅ V`
  let L : (Fin (Module.finrank F d.V) → F) ≃ₗ[F] d.V := (Module.finBasis F d.V).equivFun.symm
  let Q' : QuadraticForm F (Fin (Module.finrank F d.V) → F) := d.QV.comp L.toLinearMap
  let e : Q'.IsometryEquiv d.QV := { toLinearEquiv := L, map_app' := fun _ => rfl }
  have hQ' : IsNondeg Q' := LeviAux.isNondeg_of_isometryEquiv e.symm d.nondeg_QV
  let d' : GGPData F := ⟨_, Q', hQ', 0, 1⟩
  let Φ : GSpin d.QV →* GSpin d'.QW := GSpin.map e.symm.toIsometry d.nondeg_QV
  let Ψ : GSpin d'.QW →* GSpin d.QV := GSpin.map e.toIsometry hQ'
  have hΨΦ : ∀ g, Ψ (Φ g) = g := GSpin.map_symm_map e.symm d.nondeg_QV hQ'
  have hΦΨ : ∀ g, Φ (Ψ g) = g := GSpin.map_symm_map e hQ' d.nondeg_QV
  obtain ⟨K, hK, hKs⟩ := exists_isCompact_conj_mem_mul_scalars_of_regular d'
  refine ⟨Ψ '' K, hK.image (GSpin.continuous_map _ _), fun g hg => ?_⟩
  obtain ⟨hss, hab⟩ := hg.1
  have hssV := isSS_algHom (AlgHom.snd F _ _) hss
  obtain ⟨-, habV⟩ := isLieAbelian_lieCentralizer_fst_snd d hab
  have hcx : ∀ s, Commute s (Φ (d.snd g)) → Commute (Ψ s) (d.snd g) := fun s hs => by
    simpa [hΨΦ] using hs.map Ψ
  obtain ⟨C, hC, hCs⟩ := exists_isCompact_commute_snd d hV hg
  obtain ⟨u, k, hk, c, he⟩ := hKs (Φ (d.snd g))
    (isSS_algHom (CliffordAlgebra.map e.symm.toIsometry) hssV)
    (fun s t hs ht => by
      have := commute_of_isRegular d.nondeg_QV (d.snd g) hssV habV (hcx s hs) (hcx t ht)
      simpa [hΦΨ] using this.map Φ)
    ⟨Φ '' C, hC.image (GSpin.continuous_map _ _), fun s hs => by
      obtain ⟨k, hk, c, he⟩ := hCs _ (hcx s hs)
      refine ⟨Φ k, ⟨k, hk, rfl⟩, c, ?_⟩
      rw [← hΦΨ s, he, map_mul, GSpin.map_scalarGSpin]⟩
  refine ⟨Ψ u, Ψ k, ⟨k, hk, rfl⟩, scalarGSpin d.QV c, scalarGSpin_mem_splitCentralGSpin _ c, ?_⟩
  have := congrArg Ψ he
  rwa [map_mul, map_mul, map_inv, hΨΦ, map_mul, GSpin.map_scalarGSpin] at this

end GGPData

end GSpinGGP
