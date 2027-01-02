/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.SpecPOpen
import GSpinGGP.Sanity.InducedLpi
import GSpinGGP.Sanity.XiIntegral
import GSpinGGP.TraceFormula.ZeroOrbitAux
import TauCeti.NumberTheory.LocalField.QuadraticForm.Isotropy

/-!
# Characters of an anisotropic pair, and `𝓛 = 0`

For an anisotropic `V` of dimension 3 and a plane `W ⊂ V` the group `G(F)/A_G(F)` is compact, so
every unitary character of `G(F)` is tempered.

* `exists_anisotropic_datum`: such a datum exists over every `p`-adic field.
* `isTempered_charRep_of_compactSpace`: the characters of `G(F)` are tempered if `G(F)/A_G(F)` is
  compact.
* `Lpi_self_ne_zero_of_fixed`: for `r = 0` and `H(F)/A_{G,H}(F)` compact, `𝓛_π(e, e) ≠ 0` for every
  smooth `e ≠ 0` fixed by `H(F)`.  It is computed from the integral.
* `exists_isTempered_Lpi_eq_zero`: the anisotropic datum has a tempered `σ'` with `𝓛_{σ'} = 0`, a
  character that is not trivial on `H(F)`; for the trivial representation `𝓛 ≠ 0`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology Module GSpinGGP.AxiomRedTeam

namespace GSpinGGP.Sanity

open GGPData

variable {F : Type} [NontriviallyNormedField F]

attribute [local instance] GSpin.locallyCompactSpace GSpin.isTopologicalGroup
  GSpin.secondCountableTopology GSpin.t2Space

/-! ## 1. Compactness modulo the centre -/

section Compact

variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V}

/-- The special orthogonal group of an anisotropic space is compact. -/
theorem isCompact_SOGrp_of_anisotropic [LocalField F] (hQ : IsNondeg Q) (ha : Q.Anisotropic) :
    IsCompact (SOGrp Q : Set (V ≃ₗ[F] V)) := by
  let _ : TopologicalSpace V := moduleTopology F V
  have : IsModuleTopology F V := ⟨rfl⟩
  have : IsTopologicalAddGroup V := IsModuleTopology.topologicalAddGroup F V
  obtain ⟨b, hb⟩ := exists_isOrthoBasis Q ((isNondeg_iff_nondegenerate Q).1 hQ)
  have hc : Continuous fun x => basisNorm b x :=
    (IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap).norm
  obtain ⟨M, hM⟩ := ((ha.isCompact_setOf_norm_apply_le (∑ i, ‖Q (b i)‖)).image hc).bddAbove
  refine (isCompact_specialOrthogonal_setOf_basisOpNorm_le hb (max M 0)).of_isClosed_subset ?_
    fun g hg => ⟨(SOGrp_eq_specialOrthogonalGroup Q).le hg,
      (basisOpNorm_le_iff (le_max_right _ _)).2 fun i => (hM ⟨g (b i), ?_, rfl⟩).trans
        (le_max_left _ _)⟩
  · rw [SOGrp_eq_specialOrthogonalGroup]
    exact TauCeti.QuadraticMap.isClosed_specialOrthogonalGroup Q
  · change ‖Q (g (b i))‖ ≤ _
    rw [hg.1]
    exact Finset.single_le_sum (f := fun i => ‖Q (b i)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)

/-- `GSpin(V)` is compact modulo scalars for an anisotropic `V`. -/
theorem exists_isCompact_mul_scalarGSpin [LocalField F] (hQ : IsNondeg Q) (ha : Q.Anisotropic) :
    ∃ C : Set ↥(GSpin Q), IsCompact C ∧ ∀ g, ∃ k ∈ C, ∃ t : Fˣ, g = k * scalarGSpin Q t := by
  let f := (specP Q).codRestrict (SOGrp Q) fun g => (range_specP_eq_SOGrp hQ).le ⟨g, rfl⟩
  have hf : IsOpenMap f := isOpenMap_specP hQ
  choose K hKc hKn using fun g : ↥(GSpin Q) => exists_compact_mem_nhds g
  have : CompactSpace ↥(SOGrp Q) := isCompact_iff_compactSpace.1
    (isCompact_SOGrp_of_anisotropic hQ ha)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun g => f '' interior (K g))
    (fun g => hf _ isOpen_interior) fun x _ => by
      obtain ⟨g, hg⟩ := (range_specP_eq_SOGrp hQ).ge x.2
      exact Set.mem_iUnion.2 ⟨g, g, mem_interior_iff_mem_nhds.2 (hKn g), Subtype.ext hg⟩
  refine ⟨⋃ g ∈ t, K g, t.isCompact_biUnion fun g _ => hKc g, fun g => ?_⟩
  obtain ⟨g₀, hg₀, k, hk, hkg⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (f g)))
  obtain ⟨c, hc⟩ := exists_eq_mul_scalarGSpin_of_specP_eq hQ (congrArg Subtype.val hkg).symm
  exact ⟨k, Set.mem_iUnion₂.2 ⟨g₀, hg₀, interior_subset hk⟩, c, hc⟩

end Compact

section Datum

variable [PAdicField F] {d : GGPData F}

/-- `G(F)/A_G(F)` is compact for an anisotropic datum. -/
theorem compactSpace_GmodAG (hW : d.QW.Anisotropic) (hV : d.QV.Anisotropic) :
    CompactSpace d.GmodAG := by
  obtain ⟨C₁, h₁, k₁⟩ := exists_isCompact_mul_scalarGSpin d.nondeg hW
  obtain ⟨C₂, h₂, k₂⟩ := exists_isCompact_mul_scalarGSpin d.nondeg_QV hV
  refine ⟨((h₁.prod h₂).image (QuotientGroup.continuous_mk.comp
    d.pairEquiv.continuous)).of_isClosed_subset isClosed_univ fun x _ => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨⟨a, b⟩, rfl⟩ := d.pairEquiv.surjective g
  obtain ⟨a', ha, s, rfl⟩ := k₁ a
  obtain ⟨b', hb, t, rfl⟩ := k₂ b
  refine ⟨(a', b'), ⟨ha, hb⟩, QuotientGroup.eq.2 ?_⟩
  change (d.pair (a', b'))⁻¹ * d.pair (a' * _, b' * _) ∈ d.AG
  rw [← map_inv, ← map_mul]
  exact ⟨(scalarGSpin d.QW s, scalarGSpin d.QV t), ⟨scalarGSpin_mem_splitCentralGSpin _ _,
    scalarGSpin_mem_splitCentralGSpin _ _⟩, congrArg d.pair (Prod.ext
      (inv_mul_cancel_left _ _).symm (inv_mul_cancel_left _ _).symm)⟩

/-- `H(F)/A_{G,H}(F)` is compact for `r = 0` and an anisotropic `W`. -/
theorem compactSpace_HmodAGH (hr : d.r = 0) (hW : d.QW.Anisotropic) :
    CompactSpace d.HmodAGH := by
  obtain ⟨C, hC, k⟩ := exists_isCompact_mul_scalarGSpin d.nondeg hW
  have hc : Continuous fun a : ↥(GSpin d.QW) =>
      (QuotientGroup.mk ⟨d.diag a, d.diag_mem_H a⟩ : d.HmodAGH) :=
    QuotientGroup.continuous_mk.comp ((continuous_diag d).subtype_mk _)
  refine ⟨(hC.image hc).of_isClosed_subset isClosed_univ fun x _ => ?_⟩
  obtain ⟨⟨h, hh⟩, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a, ha, t, hat⟩ := k (d.fst h)
  refine ⟨a, ha, QuotientGroup.eq.2 ⟨t, ?_⟩⟩
  change d.diag (scalarGSpin d.QW t) = (d.diag a)⁻¹ * h
  rw [d.eq_diag_fst_of_r_eq_zero hr hh, hat, map_mul, inv_mul_cancel_left]

/-- **The characters of `G(F)` are tempered if `G(F)/A_G(F)` is compact.** -/
theorem isTempered_charRep_of_compactSpace [CompactSpace d.GmodAG] (χ : ↥d.G →ₜ* Circle) :
    IsTempered (charRep χ) := by
  have : LocallyCompactSpace ↥d.AG := d.isClosed_AG.locallyCompactSpace
  have h : WeaklyContainedIn (trivialRep d.GmodAG) (leftRegular d.GmodAG) :=
    weaklyContainedIn_leftRegular_of_foelner _ (trivialRep_ρ_apply _) fun K _ ε hε =>
      ⟨Set.univ, .univ, isOpen_univ.measure_ne_zero _ Set.univ_nonempty,
        isCompact_univ.measure_lt_top.ne, fun g _ => by
          rw [Set.preimage_univ, Set.univ_inter]
          nlinarith [measureReal_nonneg (μ := (haar : Measure d.GmodAG)) (s := Set.univ)]⟩
  exact ⟨charRep_isIrreducible χ,
    WeaklyContainedIn.twist_leftRegular (h.comap_mk (isCoeffLimit_one_AG d)) χ⟩

/-! ## 2. The value of `𝓛` -/

/-- **`𝓛_π(e, e) ≠ 0` for a vector fixed by `H(F)`**, if `r = 0` and `H(F)/A_{G,H}(F)` is compact:
`𝓛_π(e, e) = vol(H(F)/A_{G,H}(F)) ‖e‖²`. -/
theorem Lpi_self_ne_zero_of_fixed (hr : d.r = 0) [CompactSpace d.HmodAGH] {χ : CentralCharOn d}
    {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {e : π.H} (he : e ∈ localSmoothVectors F π) (he0 : e ≠ 0)
    (hfix : ∀ h ∈ d.H, π.ρ h e = e) : d.Lpi χ ψ IW π e e ≠ 0 := by
  have h1 : (fun q : d.HmodAGH => d.matCoeff π e e (Quotient.out q : ↥d.H)) =
      fun _ => inner ℂ e e := funext fun q => congrArg (inner ℂ · e) (hfix _ (Quotient.out q).2)
  rw [Lpi, xiIntegral_eq_integral_of_r_eq_zero ψ χ IW hr
    (d.matCoeff_mem_weakSchwartzChi IW hπ he he), h1, integral_const]
  refine smul_ne_zero (ENNReal.toReal_pos ?_ isCompact_univ.measure_lt_top.ne).ne'
    (inner_self_ne_zero.2 he0)
  exact isOpen_univ.measure_ne_zero _ Set.univ_nonempty

/-- For `dim W ≤ 1` the elements of `GSpin(W)` are scalars. -/
theorem exists_eq_scalarGSpin_of_m_le_one (hm : d.m ≤ 1) (g : ↥(GSpin d.QW)) :
    ∃ t, scalarGSpin d.QW t = g := by
  have h : finrank F (Fin d.m → F) = d.m := finrank_fin_fun F
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with h0 | h1
  · have : Subsingleton (Fin d.m → F) := finrank_zero_iff.1 (h.trans h0)
    obtain ⟨t, ht⟩ := exists_eq_mul_scalarGSpin_of_specP_eq d.nondeg (u := g) (v := 1)
      (LinearEquiv.ext fun _ => Subsingleton.elim _ _)
    exact ⟨t, by rw [ht, one_mul]⟩
  · exact HypVAux.mem_range_scalarGSpin_of_scalar g (HypVAux.even_scalar_of_finrank_one
      (h.trans h1) (mem_evenOdd_zero_of_mem_GSpin g))

/-- **`𝓛_π ≠ 0` for every irreducible `π` if `dim W ≤ 1` and `r = 0`**: `H(F) = A_{G,H}(F)`. -/
theorem LpiNeZero_of_m_le_one (hm : d.m ≤ 1) (hr : d.r = 0) {χ : CentralCharOn d}
    {π : UnitaryRep ↥d.G} (hπi : π.IsIrreducible) (hπ : d.IsTemperedChi χ π)
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) : d.LpiNeZero χ ψ IW π := by
  have hH : ∀ h ∈ d.H, h ∈ d.AGH := fun h hh => by
    obtain ⟨t, ht⟩ := exists_eq_scalarGSpin_of_m_le_one hm (d.fst h)
    exact ⟨t, (congrArg d.diag ht).trans (d.eq_diag_fst_of_r_eq_zero hr hh).symm⟩
  have : Subsingleton d.HmodAGH := ⟨fun x y => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.2 (hH _ (a⁻¹ * b).2)⟩
  have := hπi.1
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨e, he, he0⟩ := (dense_smoothVectors_of_compactOpen exists_compactOpenSubgroup_subset
    π).exists_mem_open isOpen_compl_singleton (exists_ne (0 : π.H))
  rw [SetLike.mem_coe, ← localSmoothVectors_of_isUltrametricDist (F := F)] at he
  exact ⟨e, he, e, he, Lpi_self_ne_zero_of_fixed hr hπ ψ IW he he0 fun h hh => by
    rw [hπ.rho_eq_one (hH h hh)]; rfl⟩

/-- **`𝓛 = 0` for a character of `G(F)` that is not trivial on `H(F)`**, if `r = 0`. -/
theorem not_LpiNeZero_charRep (hr : d.r = 0) {χ : CentralCharOn d} {η : ↥d.G →ₜ* Circle}
    (hη : d.IsTemperedChi χ (charRep η)) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    {h : ↥d.G} (hh : h ∈ d.H) (hne : η h ≠ 1) : ¬ d.LpiNeZero χ ψ IW (charRep η) := by
  rintro ⟨e, he, e', he', h0⟩
  have : IsEmpty (Fin d.r) := by rw [hr]; infer_instance
  have hξ : d.xi ψ.toAddChar ⟨h, hh⟩ = 1 := by
    rw [xi, show d.lam ⟨h, hh⟩ = 0 from Finset.sum_of_isEmpty _, AddChar.map_zero_eq_one,
      Circle.coe_one]
  have h1 := d.Lpi_rho_rho ψ IW hη he he' ⟨h, hh⟩ 1
  rw [hξ, xi_one, map_one, one_mul, one_mul, OneMemClass.coe_one, map_one] at h1
  have h2 : d.Lpi χ ψ IW (charRep η) ((η h : ℂ) • e) e' =
      (η h : ℂ) * d.Lpi χ ψ IW (charRep η) e e' := d.Lpi_smul_left ψ IW _ e e'
  exact hne (Circle.ext ((mul_eq_right₀ h0).1 (h2.symm.trans h1)))

end Datum

/-! ## 3. The example -/

/-- A commutative group has a continuous character that is trivial on a given open subgroup `U` of
finite index and nontrivial at a given point outside `U`. -/
theorem exists_character_of_notMem {G : Type} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Subgroup G} (hU : IsOpen (U : Set G)) [Finite (G ⧸ U)] {x : G}
    (hx : x ∉ U) : ∃ η : G →ₜ* Circle, (∀ u ∈ U, η u = 1) ∧ η x ≠ 1 := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.2
    (show Additive.ofMul (x : G ⧸ U) ≠ 0 from fun h => hx ((QuotientGroup.eq_one_iff _).1 h))
  have := QuotientGroup.discreteTopology hU
  let η : G →ₜ* Circle :=
    { toFun := fun g => AddChar.circleEquivComplex.symm ψ (Additive.ofMul (g : G ⧸ U))
      map_one' := AddChar.map_zero_eq_one _
      map_mul' := fun a b => AddChar.map_add_eq_mul (AddChar.circleEquivComplex.symm ψ)
        (Additive.ofMul (a : G ⧸ U)) (Additive.ofMul (b : G ⧸ U))
      continuous_toFun := (continuous_of_discreteTopology (f := fun q : G ⧸ U =>
        AddChar.circleEquivComplex.symm ψ (Additive.ofMul q))).comp QuotientGroup.continuous_mk }
  refine ⟨η, fun u hu => ?_, fun h => hψ (congrArg Circle.coeHom h)⟩
  change AddChar.circleEquivComplex.symm ψ (Additive.ofMul (u : G ⧸ U)) = 1
  rw [(QuotientGroup.eq_one_iff u).2 hu]
  exact AddChar.map_zero_eq_one _

section Plane

variable [PAdicField F] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {Q : QuadraticForm F V}

/-- An element of `GSpin(W)` over `-1 ∈ SO(W)`, for a plane `W`; it is not a scalar. -/
theorem exists_forall_ne_scalarGSpin (hQ : IsNondeg Q) (h2 : finrank F V = 2) :
    ∃ x : ↥(GSpin Q), ∀ t, x ≠ scalarGSpin Q t := by
  obtain ⟨x, hx⟩ := gspin_specP_surjective_SO Q hQ (LinearEquiv.neg F) (fun v => Q.map_neg v)
    (by
      have h : ((LinearEquiv.neg F : V ≃ₗ[F] V) : V →ₗ[F] V) = (-1 : F) • LinearMap.id := by
        ext v; simp
      rw [h, LinearMap.det_smul, h2, LinearMap.det_id]; norm_num)
  refine ⟨x, ?_⟩
  rintro t rfl
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  rw [specP_scalarGSpin_eq_one] at hx
  have h3 : v = -v := LinearEquiv.congr_fun hx v
  have h4 : (2 : F) • v = 0 := by rw [two_smul]; nth_rw 2 [h3]; exact add_neg_cancel v
  exact hv ((smul_eq_zero.1 h4).resolve_left two_ne_zero)

/-- A non-scalar element of `GSpin(W)` is separated from the scalars by an open subgroup, which is
of finite index if `W` is anisotropic. -/
theorem exists_isOpen_scalarGSpin_le (hQ : IsNondeg Q) (ha : Q.Anisotropic) {x : ↥(GSpin Q)}
    (hx : ∀ t, x ≠ scalarGSpin Q t) : ∃ U : Subgroup ↥(GSpin Q), IsOpen (U : Set ↥(GSpin Q)) ∧
      (∀ t, scalarGSpin Q t ∈ U) ∧ x ∉ U ∧ Finite (↥(GSpin Q) ⧸ U) := by
  have := totallyDisconnectedSpace_subgroup F (CliffordAlgebra Q) (GSpin Q)
  have hcl : IsClosed ((fun g => x * g⁻¹) ⁻¹' ((scalarGSpin Q).range : Set ↥(GSpin Q))) :=
    (isClosed_range_scalarGSpin Q).preimage (continuous_const.mul continuous_inv)
  obtain ⟨N, hNo, -, hN⟩ := exists_compactOpenSubgroup_subset _ (hcl.isOpen_compl.mem_nhds
    (show (1 : ↥(GSpin Q)) ∉ _ from fun ⟨t, ht⟩ => hx t (by simpa using ht.symm)))
  let U : Subgroup ↥(GSpin Q) := (scalarGSpin Q).range ⊔ N
  have hsU : ∀ t, scalarGSpin Q t ∈ U := fun t => Subgroup.mem_sup_left ⟨t, rfl⟩
  have hUo : IsOpen (U : Set ↥(GSpin Q)) := Subgroup.isOpen_mono le_sup_right hNo
  have : (scalarGSpin Q).range.Normal := ⟨fun _ ⟨t, h⟩ g => ⟨t, by
    rw [← h, (scalarGSpin_commute Q t g).symm.eq, mul_inv_cancel_right]⟩⟩
  refine ⟨U, hUo, hsU, fun h => ?_, ?_⟩
  · obtain ⟨_, ⟨t, rfl⟩, n, hn, h⟩ := Subgroup.mem_sup_of_normal_left.1 h
    exact hN hn ⟨t, by rw [← h]; exact (mul_inv_cancel_right _ _).symm⟩
  · have := QuotientGroup.discreteTopology hUo
    obtain ⟨C, hC, k⟩ := exists_isCompact_mul_scalarGSpin hQ ha
    have : CompactSpace (↥(GSpin Q) ⧸ U) :=
      ⟨(hC.image QuotientGroup.continuous_mk).of_isClosed_subset isClosed_univ fun y _ => by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
        obtain ⟨a, ha, t, rfl⟩ := k g
        exact ⟨a, ha, QuotientGroup.eq.2 (by rw [inv_mul_cancel_left]; exact hsU t)⟩⟩
    exact finite_of_compact_of_discrete

/-- A nontrivial character of `GSpin(W)` that is trivial on the scalars, for an anisotropic plane
`W`. -/
theorem exists_character_ne_one (hQ : IsNondeg Q) (ha : Q.Anisotropic) (h2 : finrank F V = 2) :
    ∃ η : ↥(GSpin Q) →ₜ* Circle, (∀ t, η (scalarGSpin Q t) = 1) ∧ ∃ g, η g ≠ 1 := by
  obtain ⟨x, hx⟩ := exists_forall_ne_scalarGSpin hQ h2
  obtain ⟨U, hUo, hsU, hxU, hfin⟩ := exists_isOpen_scalarGSpin_le hQ ha hx
  let i : CommGroup ↥(GSpin Q) := { (inferInstance : Group ↥(GSpin Q)) with
    mul_comm := fun a b => Subtype.ext (Units.ext (HypVAux.even_comm_of_finrank_two h2
      (mem_evenOdd_zero_of_mem_GSpin a) (mem_evenOdd_zero_of_mem_GSpin b))) }
  obtain ⟨η, h1, h3⟩ := @exists_character_of_notMem _ i _ _ U hUo hfin x hxU
  exact ⟨η, fun t => h1 _ (hsU t), x, h3⟩

end Plane

/-- **An anisotropic datum with `dim W = 2`, `dim V = 3`** exists over every `p`-adic field. -/
theorem exists_anisotropic_datum [PAdicField F] :
    ∃ d : GGPData F, d.m = 2 ∧ d.r = 0 ∧ d.QW.Anisotropic ∧ d.QV.Anisotropic := by
  let := normValuativeRel F
  have := NormValuativeRel.isNonarchimedeanLocalField F
  obtain ⟨Q, hQ, ha⟩ := QuadraticForm.exists_nondegenerate_and_anisotropic_fin_four (K := F)
  obtain ⟨b, hb⟩ := exists_isOrthoBasis Q hQ
  have h4 : finrank F (Fin 4 → F) = 4 := finrank_fin_fun F
  let i : Fin 3 → Fin (finrank F (Fin 4 → F)) := fun k => ⟨k, by omega⟩
  have hi : Function.Injective i := fun a b h => Fin.ext (Fin.mk.inj h)
  let L : (Fin 2 → F) →ₗ[F] (Fin 4 → F) := Fintype.linearCombination F fun k => b (i k.castSucc)
  have hL : ∀ w, L w = w 0 • b (i 0) + w 1 • b (i 1) := fun w => by
    rw [Fintype.linearCombination_apply, Fin.sum_univ_two]; rfl
  have ho : ∀ k, k ≠ 2 → Q.polarBilin (b (i k)) (b (i 2)) = 0 := fun k hk =>
    QuadraticMap.isOrtho_polarBilin.2 (hb.isOrtho _ _ (hi.ne hk))
  have hQV : ∀ w : Fin 2 → F, ∀ c : F, Q (L w + c • b (i 2)) = Q (L w) + c * c * Q (b (i 2)) :=
    fun w c => by
      have h : Q.IsOrtho (L w) (c • b (i 2)) := by
        rw [← QuadraticMap.isOrtho_polarBilin]
        change Q.polarBilin (L w) (c • b (i 2)) = 0
        rw [hL, map_smul, map_add,
          map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          ho 0 (by decide), ho 1 (by decide)]
        simp
      rw [h, Q.map_smul]; rfl
  have h0 : ∀ w : Fin 2 → F, ∀ c : F, Q (L w + c • b (i 2)) = 0 → w = 0 ∧ c = 0 := fun w c h => by
    have h1 := ha _ h
    have h2 := Fintype.linearIndependent_iff.1 (b.linearIndependent.comp i hi) ![w 0, w 1, c]
      (by rw [Fin.sum_univ_three, ← h1, hL]; rfl)
    exact ⟨funext fun k => by fin_cases k; exacts [h2 0, h2 1], h2 2⟩
  have hW : (Q.comp L).Anisotropic := fun w hw => (h0 w 0 (by simpa using hw)).1
  let d : GGPData F := ⟨2, Q.comp L, (isNondeg_iff _).2 fun x hx => hW x
    ((QuadraticMap.associated_eq_self_apply F (Q.comp L) x).symm.trans (hx x)), 0,
      Units.mk0 _ (hb.apply_ne_zero (i 2))⟩
  refine ⟨d, rfl, rfl, hW, fun v hv => ?_⟩
  have h1 : Q (L v.1) + Q (b (i 2)) * ∑ k : Fin (2 * 0 + 1), v.2 k * v.2 k.rev = 0 :=
    (congrArg (Q (L v.1) + ·) (LeviAux.splitOddForm_apply 0 (Q (b (i 2))) v.2).symm).trans hv
  have h2 := h0 v.1 (v.2 0) (by rw [hQV, ← h1]; simp; ring)
  exact Prod.ext h2.1 (funext fun k => (congrArg v.2 (Fin.ext (Nat.lt_one_iff.1 k.2))).trans h2.2)

/-- **Tempered `σ'` with `𝓛_{σ'} ≠ 0` and with `𝓛_{σ'} = 0`** on one datum: on the anisotropic datum
with `dim W = 2` and `dim V = 3` the trivial representation has `𝓛 ≠ 0`, and a character that is not
trivial on `H(F)` has `𝓛 = 0`.  Both are tempered and trivial on `A_{G,H}(F)`. -/
theorem exists_isTempered_Lpi_eq_zero [PAdicField F] (ψ : NontrivialAddChar F) :
    ∃ (d : GGPData F) (σ₀ σ₁ : UnitaryRep ↥d.G), d.m = 2 ∧ IsTempered σ₀ ∧ IsTempered σ₁ ∧
      IsTrivialOn σ₀ (d.AGH : Set ↥d.G) ∧ IsTrivialOn σ₁ (d.AGH : Set ↥d.G) ∧
      (∀ χ IW, d.IsTemperedChi χ σ₀ → d.LpiNeZero χ ψ IW σ₀) ∧
      ∀ χ IW, d.IsTemperedChi χ σ₁ → ¬ d.LpiNeZero χ ψ IW σ₁ := by
  obtain ⟨d, hm, hr, hW, hV⟩ := exists_anisotropic_datum (F := F)
  have := compactSpace_GmodAG hW hV
  have := compactSpace_HmodAGH hr hW
  obtain ⟨η, h1, g, hg⟩ := exists_character_ne_one d.nondeg hW ((finrank_fin_fun F).trans hm)
  let η' : ↥d.G →ₜ* Circle := ⟨η.toMonoidHom.comp d.fst, η.continuous.comp d.continuous_fst⟩
  refine ⟨d, charRep 1, charRep η', hm, isTempered_charRep_of_compactSpace 1,
    isTempered_charRep_of_compactSpace η', fun a _ => ?_, ?_, fun χ IW h => ?_, fun χ IW h =>
      not_LpiNeZero_charRep hr h ψ IW (d.diag_mem_H g) hg⟩
  · exact ContinuousLinearMap.ext fun v => one_smul ℂ v
  · rintro _ ⟨t, rfl⟩
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 : η' (d.diag (scalarGSpin d.QW t)) = 1 := h1 t
    exact (congrArg (fun z : Circle => (z : ℂ) • v) h2).trans (one_smul ℂ v)
  · have he : (1 : ℂ) ∈ localSmoothVectors F (charRep (1 : ↥d.G →ₜ* Circle)) := by
      rw [localSmoothVectors_of_isUltrametricDist]
      exact (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun u _ => one_smul ℂ _⟩
    exact ⟨_, he, _, he, Lpi_self_ne_zero_of_fixed hr h ψ IW he
      (one_ne_zero (α := ℂ)) fun _ _ => one_smul ℂ _⟩

end GSpinGGP.Sanity
