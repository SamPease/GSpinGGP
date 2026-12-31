/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.InducedIntertwining
import GSpinGGP.GGP.UnitaryCharacters
import GSpinGGP.Sanity.AxiomRedTeam.InducedCharacter
import GSpinGGP.Sanity.AxiomRedTeam.ParabolicInductionFiniteLength
import GSpinGGP.Sanity.ParIndStagesAudit
import GSpinGGP.Sanity.ThetaFBPAudit
import Mathlib.Analysis.Complex.Cardinality
import TauCeti.RepresentationTheory.Smooth.Dual.SesquilinearForm
import TauCeti.RepresentationTheory.Smooth.Schur

/-!
# Checks of `waldspurger2003_prop_III_4_1_i`, `waldspurger2003_prop_IV_2_2_i` and
`waldspurger2003_prop_III_4_1_ii`

What was tried, and the outcome, for the first two (called the first and the second axiom):

* **The definitions are neither always true nor always false.**  For a closed normal subgroup `A`
  of `M`, the trivial representation is square-integrable modulo `A` exactly when `M / A` is compact
  (`isSquareIntegrableMod_trivialRep_iff`).  The trivial representation of a subgroup `M` is
  `G`-regular exactly when `N_G(M) ≤ M` (`isGRegular_trivialRep_iff`).  So the hypothesis of
  `G`-regularity of the second axiom excludes the unramified principal series at the trivial
  character, say, and square-integrability excludes the trivial representation of a noncompact
  `M(F)/A_M(F)`.
* **Degenerate instances: `P = G`.**  At `toyD` there is a reduced Levi datum with `M = G`
  (`exists_toyD_topLevi`), and the trivial representation satisfies the hypotheses of both axioms
  (`toyD_hypotheses`).  There the conclusions are proved without the axioms: `i_G^G(1)` is
  irreducible (`toyD_isIrreducible_smoothInd`), and `1` embeds in `i_G^G(1)`
  (`toyD_exists_embedding`), so that the conclusion of the first axiom holds for the tempered
  representation `π = 1` (`toyD_conclusion_III_4_1_i`).
* **Junk values.**  In `IsSquareIntegrableMod` the coefficients are functions on
  `M / A` by the central character, with no choice of representatives.  `A_M(F)` is closed
  (`ReducedLeviDatum.isClosed_AMF`), so `M(F)/A_M(F)` is Hausdorff and its Haar measure is not a
  junk value.
* **Conflicts.**  The two axioms agree with `casselman_isFiniteLength_smoothInd`: irreducible
  representations have finite length.  The first produces objects (`L`, `D`) by an existential
  statement and says nothing on data defined elsewhere.
* **Hidden existence.**  The first axiom gives, for every group `G(F)` with an irreducible tempered
  representation, a Levi datum with a square-integrable representation; this is its content.
* **Automation.**  `simp_all` on `False`, with both axioms' instances at `toyD` in context, finds
  nothing (`toyD_probe`).

* **A proper parabolic subgroup.**  On `gl2Data`, with `M` the split torus `gl2Levi`, the trivial
  representation is square-integrable modulo `A_M(F) = M(F)`
  (`gl2Levi_isSquareIntegrable_trivialRep`) and not `G`-regular, because of the Weyl element
  (`gl2Levi_not_isGRegular_trivialRep`, `gl2_hypotheses`).

Not covered: a proper parabolic subgroup with a `G`-regular `σ`, and an infinite-dimensional `σ`.

For `waldspurger2003_prop_III_4_1_ii`:

* **`P = P' = G`.**  The axiom is a theorem there, for irreducible `σ`, `σ'` of any dimension
  (`isEquivalent_of_common_constituent_top`; the new axiom is not used).  The proof is a form of
  Schur's lemma: an injective `G`-map `π^∞ → π'^∞` between irreducible unitary representations gives
  `π ≃ π'` (`isEquivalent_of_injective_smoothRep`).  No infinite-dimensional `σ` is constructed.
  For two characters `χ`, `χ'` of `G(F)` a common constituent forces `χ = χ'`
  (`eq_of_common_constituent_top`), so for two unramified twists of one `χ` that differ on `G(F)`
  the axiom says nothing.
* **Two different inducing data.**  On `gl2Data`, with `w` the Weyl element, the data `(B, χ_ν)` and
  `(w B w⁻¹, χ_ν ∘ Ad(w)⁻¹)` come from different flags and satisfy all the hypotheses, for every
  `ν`; the conclusion holds by `parInd_conj`, without the axiom (`gl2_two_borels`).
* **`toyD`.**  The hypotheses hold for `P = P' = G`, `σ = σ' = 1` (`toyD_conclusion_III_4_1_ii`).
  The two data are equal, so the conclusion there is reflexivity.
* **Junk values.**  If `π^∞` were zero, `f` and `f'` would exist for free and the axiom would be
  false.  The smooth vectors of an irreducible `π` are not zero
  (`smoothVectors_ne_bot_of_isIrreducible`).
* **A consequence on the principal series.**  On `gl2Data` let `χ`, `χ'` be unitary characters of
  the torus, and suppose that `i_B^G(χ)` and `i_B^G(χ')` have a common constituent.  The axiom and
  `bp_eq_3_4_3_parInd` give `χ(t) + χ(w t w⁻¹) = χ'(t) + χ'(w t w⁻¹)` for the regular `t` of the
  derived torus (`gl2_common_constituent`).  This is deduced from the axiom, so it is not an
  independent check; it agrees with the expected `χ' ∈ {χ, χ ∘ Ad(w)}`.
* **Automation.**  `simp_all` on `False` with the instances at `toyD` finds nothing
  (`toyD_probe_III_4_1_ii`).  The instance of this axiom has the form `X ≃ X`, so the probe can
  detect very little.

Not covered for it: a reducible `i_P^G(σ)` on a proper parabolic subgroup, two data on proper
parabolic subgroups that are not given as conjugate, and `P = G` against a proper `P'`.
-/

open MeasureTheory Topology GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData

noncomputable section

namespace GSpinGGP.AxiomRedTeam

section Definitions

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The trivial representation is square-integrable modulo `A` iff `G / A` is compact.** -/
theorem isSquareIntegrableMod_trivialRep_iff [LocallyCompactSpace G] {A : Subgroup G} [A.Normal] :
    IsSquareIntegrableMod A (trivialRep G) ↔ CompactSpace (G ⧸ A) := by
  have : FiniteDimensional ℂ (trivialRep G).H := inferInstanceAs (FiniteDimensional ℂ ℂ)
  exact isSquareIntegrableMod_iff_compactSpace_of_finiteDimensional (trivialRep_isIrreducible G)
    ⟨1, fun a v => by
      change (trivialRep G).ρ a v = _
      rw [trivialRep_ρ_apply]
      simp⟩

/-- **The trivial representation of `M` is `G`-regular iff `N_G(M) ≤ M`.** -/
theorem isGRegular_trivialRep_iff {M : Subgroup G} :
    IsGRegular M (trivialRep ↥M) ↔ Subgroup.normalizer (M : Set G) ≤ M := by
  refine ⟨fun h n hn => ?_, fun h => isGRegular_of_normalizer_le h _⟩
  by_contra hnM
  exact h ⟨n, hn⟩ hnM ⟨LinearIsometryEquiv.refl ℂ ℂ, fun _ _ => rfl⟩

end Definitions

section SmoothSchur

open scoped InnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The scalar product of a unitary representation `π`, as an invariant form on `π^∞`. -/
private theorem isInvariantSesqForm_smoothRep (π : UnitaryRep G) :
    Representation.IsInvariantSesqForm (smoothRep π)
      ((innerₛₗ ℂ : π.H →ₗ⋆[ℂ] π.H →ₗ[ℂ] ℂ).domRestrict₁₂ (smoothVectors π) (smoothVectors π)) :=
  Representation.isInvariantSesqForm_iff.2 fun g v w => π.isUnitary.inner_map_map g v.1 w.1

/-- **Invariant scalar products on `π^∞` are proportional**: for `π^∞` irreducible and admissible,
a linear `G`-map `φ : π^∞ → π'` multiplies the norm by a constant. -/
theorem exists_norm_sq_eq [TopologicalSpace.SeparableSpace G] {π π' : UnitaryRep G}
    (hirr : (smoothRep π).IsIrreducible) (hadm : (smoothRep π).IsAdmissible)
    (hG : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U)
    (φ : ↥(smoothVectors π) →ₗ[ℂ] π'.H) (hφ : ∀ g v, φ (smoothRep π g v) = π'.ρ g (φ v)) :
    ∃ c : ℂ, ∀ v, ((‖φ v‖ ^ 2 : ℝ) : ℂ) = c * ((‖(v : π.H)‖ ^ 2 : ℝ) : ℂ) := by
  have := hadm.toIsSmooth
  have hinv (g : G) (v w : ↥(smoothVectors π)) :
      ⟪φ (smoothRep π g v), φ w⟫_ℂ = ⟪φ v, φ (smoothRep π g⁻¹ w)⟫_ℂ := by
    have h : φ w = π'.ρ g (φ (smoothRep π g⁻¹ w)) := by
      rw [← hφ, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [hφ, h]
    exact π'.isUnitary.inner_map_map g _ _
  have hinv' (g : G) (v w : ↥(smoothVectors π)) :
      ⟪φ (smoothRep π g⁻¹ v), φ w⟫_ℂ = ⟪φ v, φ (smoothRep π g w)⟫_ℂ := by
    rw [hinv, inv_inv]
  -- `⟪φ x, φ v⟫ = ⟪S x, v⟫`
  have key (x : ↥(smoothVectors π)) :
      ∃ y : ↥(smoothVectors π), ∀ w : ↥(smoothVectors π),
        ⟪(y : π.H), (w : π.H)⟫_ℂ = ⟪φ x, φ w⟫_ℂ := by
    obtain ⟨U, hUo, hU⟩ := (mem_smoothVectors_iff _).1 x.2
    obtain ⟨K, hKo, hKc, hKU⟩ := hG _ (hUo.mem_nhds U.one_mem)
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    have := hadm.finite_invariants ⟨K, hKo⟩ hKc
    obtain ⟨y, -, hy⟩ := (isInvariantSesqForm_smoothRep π).exists_forall_apply_eq
      (fun v hv h => hv (Subtype.ext (inner_self_eq_zero.1 h))) K
      (l := (innerₛₗ ℂ (φ x)) ∘ₗ φ) fun k hk => Representation.mem_stabilizer_dual_iff.2 fun w => by
        change ⟪φ x, φ (smoothRep π k w)⟫_ℂ = ⟪φ x, φ w⟫_ℂ
        have hk' : smoothRep π k⁻¹ x = x := Subtype.ext (hU _ (hKU (K.inv_mem hk)))
        rw [← hinv' k, hk']
    exact ⟨y, hy⟩
  choose S hS using key
  have huniq {y y' : ↥(smoothVectors π)}
      (h : ∀ w : ↥(smoothVectors π), ⟪(y : π.H), (w : π.H)⟫_ℂ = ⟪(y' : π.H), (w : π.H)⟫_ℂ) :
      y = y' := by
    refine Subtype.ext (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℂ).1 ?_))
    have := h (y - y')
    rwa [← sub_eq_zero, ← inner_sub_left] at this
  let T : ↥(smoothVectors π) →ₗ[ℂ] ↥(smoothVectors π) :=
    { toFun := S
      map_add' := fun a b => huniq fun w => by
        rw [Submodule.coe_add, inner_add_left, hS, hS, hS, map_add, inner_add_left]
      map_smul' := fun a b => huniq fun w => by
        rw [RingHom.id_apply, Submodule.coe_smul, inner_smul_left, hS, hS, map_smul,
          inner_smul_left] }
  have : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.1 (by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  obtain ⟨c, hc⟩ := hirr.exists_forall_apply_eq_smul_of_isSmooth
    (fun _ => QuotientGroup.countable_of_isOpen) T fun g v => huniq fun w => by
      change ⟪(S (smoothRep π g v) : π.H), (w : π.H)⟫_ℂ = ⟪π.ρ g (S v), (w : π.H)⟫_ℂ
      rw [hS, hinv, ← hS]
      have := (isInvariantSesqForm_smoothRep π).apply_left g (S v) w
      exact this.symm
  refine ⟨starRingEnd ℂ c, fun v => ?_⟩
  have h := hS v v
  rw [show S v = c • v from hc v, Submodule.coe_smul, inner_smul_left, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  push_cast
  exact h.symm

/-- **Smooth and unitary equivalence**: for irreducible unitary representations `π`, `π'`, `π`
admissible, an injective `G`-map `π^∞ → π'^∞` gives a unitary equivalence `π ≃ π'`. -/
theorem isEquivalent_of_injective_smoothRep [LocallyCompactSpace G] [T2Space G]
    [TopologicalSpace.SeparableSpace G]
    (hG : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U)
    {π π' : UnitaryRep G} (hπ : π.IsIrreducible) (hadm : IsAdmissible π) (hπ' : π'.IsIrreducible)
    (f : (smoothRep π).IntertwiningMap (smoothRep π')) (hf : Function.Injective f) :
    π.IsEquivalent π' := by
  have hd := dense_smoothVectors_of_compactOpen hG π
  have := hπ.1
  have hne : smoothVectors π ≠ ⊥ := smoothVectors_ne_bot_of_dense hd
  let φ : ↥(smoothVectors π) →ₗ[ℂ] π'.H := (smoothVectors π').subtype ∘ₗ f.toLinearMap
  have hφ (g : G) (v : ↥(smoothVectors π)) : φ (smoothRep π g v) = π'.ρ g (φ v) :=
    congrArg Subtype.val (DFunLike.congr_fun (f.isIntertwining' g) v)
  obtain ⟨c, hc⟩ := exists_norm_sq_eq (isIrreducible_smoothRep hG hπ hne hadm)
    ((isAdmissible_iff_isAdmissible_smoothRep π).1 hadm) hG φ hφ
  -- the constant is positive
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have hpos' : 0 < ‖φ ⟨x, hx⟩‖ ^ 2 := by
    have : φ ⟨x, hx⟩ ≠ 0 := fun h => hx0 <| congrArg Subtype.val <|
      (Subtype.val_injective.comp hf : Function.Injective φ) (h.trans (map_zero φ).symm)
    positivity
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ (r : ℂ) = c := by
    refine ⟨‖φ ⟨x, hx⟩‖ ^ 2 / ‖x‖ ^ 2, div_pos hpos' hpos, ?_⟩
    rw [Complex.ofReal_div, hc, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hpos.ne')]
  have hs := Real.sqrt_pos.2 hr
  have hn (v : ↥(smoothVectors π)) : ‖(((Real.sqrt r)⁻¹ : ℝ) : ℂ) • φ v‖ = ‖(v : π.H)‖ := by
    have h1 : ‖φ v‖ ^ 2 = r * ‖(v : π.H)‖ ^ 2 := by exact_mod_cast hc v
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hs).le,
      ← Real.sqrt_sq (norm_nonneg (φ v)), h1, Real.sqrt_mul hr.le, Real.sqrt_sq (norm_nonneg _),
      inv_mul_cancel_left₀ hs.ne']
  -- extend the isometry `r^{-1/2} φ` to `π`
  let J : ↥(smoothVectors π) →ₗᵢ[ℂ] π'.H := ⟨(((Real.sqrt r)⁻¹ : ℝ) : ℂ) • φ, hn⟩
  let e : ↥(smoothVectors π) →L[ℂ] π.H := (smoothVectors π).subtypeL
  have hde : DenseRange e := by simpa [DenseRange, e] using hd
  let T : π.H →L[ℂ] π'.H := J.toContinuousLinearMap.extend e
  have hT (v : ↥(smoothVectors π)) : T (v : π.H) = J v :=
    ContinuousLinearMap.extend_eq _ hde isUniformEmbedding_subtypeVal.isUniformInducing v
  have hTn (v : π.H) : ‖T v‖ = ‖v‖ :=
    congrFun (hde.equalizer T.continuous.norm continuous_norm
      (funext fun w => (congrArg norm (hT w)).trans (hn w))) v
  have hTg (g : G) (v : π.H) : T (π.ρ g v) = π'.ρ g (T v) :=
    congrFun (hde.equalizer (T.continuous.comp (π.ρ g).continuous)
      ((π'.ρ g).continuous.comp T.continuous) (funext fun w => by
        change T ((smoothRep π g w : ↥(smoothVectors π)) : π.H) = π'.ρ g (T (w : π.H))
        rw [hT, hT]
        change (((Real.sqrt r)⁻¹ : ℝ) : ℂ) • φ (smoothRep π g w) =
          π'.ρ g ((((Real.sqrt r)⁻¹ : ℝ) : ℂ) • φ w)
        rw [hφ, map_smul])) v
  let TI : π.H →ₗᵢ[ℂ] π'.H := ⟨T.toLinearMap, hTn⟩
  have hrange : TI.toLinearMap.range = ⊤ := by
    refine (hπ'.2 _ TI.isometry.isClosedEmbedding.isClosed_range ?_).resolve_left fun h => ?_
    · rintro g _ ⟨v, rfl⟩; exact ⟨π.ρ g v, hTg g v⟩
    · have : TI x ∈ TI.toLinearMap.range := ⟨x, rfl⟩
      rw [h] at this
      exact hx0 (TI.injective ((this : TI x = 0).trans (map_zero TI).symm))
  exact ⟨LinearIsometryEquiv.ofSurjective TI (LinearMap.range_eq_top.1 hrange), hTg⟩

end SmoothSchur

section Toy

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝕋" => (toyD (F := F))

/-- At `toyD` there is a reduced Levi datum for the empty flags, with `M = G`. -/
theorem exists_toyD_topLevi : ∃ L : (𝕋).ReducedLeviDatum,
    L.FW = emptyFlag _ ∧ L.FV = emptyFlag _ ∧ L.M = ⊤ := by
  classical
  obtain ⟨ιW, _, _, bW, wtW, hsW⟩ := exists_flagSplitting (𝕋).nondeg (emptyFlag (𝕋).QW)
  obtain ⟨ιV, _, _, bV, wtV, hsV⟩ := exists_flagSplitting (𝕋).nondeg_QV (emptyFlag (𝕋).QV)
  have hW1 : Module.finrank F (Fin (𝕋).m → F) ≤ 1 := by
    rw [Module.finrank_fin_fun]; simp [toyD]
  have hV1 : Module.finrank F (𝕋).V ≤ 1 := by
    simp only [GGPData.V]
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]; simp [toyD]
  let L : (𝕋).ReducedLeviDatum :=
    { FW := emptyFlag _, FV := emptyFlag _, ιW := ιW, ιV := ιV, bW := bW, wtW := wtW, bV := bV,
      wtV := wtV, hsW := hsW, hsV := hsV
      reducedW := not_isHypPlane_comp_of_finrank_le _ _ hW1
      reducedV := not_isHypPlane_comp_of_finrank_le _ _ hV1 }
  exact ⟨L, rfl, rfl, L.M_eq_top_of_len_eq_zero rfl rfl⟩

/-- The datum `P = G`, `σ = 1` at `toyD`. -/
abbrev toyTrivData : (𝕋).ParIndData := emptyFlagData (toyD (F := F))
  (trivialRep ((toyD (F := F)).LeviQuot (emptyFlag _) (emptyFlag _)))

/-- At `toyD` every irreducible one-dimensional representation, in particular `1`, is
square-integrable modulo `A_M(F) = M(F)`. -/
theorem toyD_isSquareIntegrable (L : (𝕋).ReducedLeviDatum) :
    L.IsSquareIntegrable (trivialRep ↥L.M) := by
  have h : L.AMF.subgroupOf L.M = ⊤ := by rw [toyD_AMF_eq_top L]; exact Subgroup.top_subgroupOf _
  have : Subsingleton (↥L.M ⧸ L.AMF.subgroupOf L.M) :=
    QuotientGroup.subsingleton_iff.2 h
  exact isSquareIntegrableMod_trivialRep_iff.2 inferInstance

/-- **(V) The hypotheses of both axioms hold at `toyD`, `P = G`, `σ = 1`**, without any
axiom. -/
theorem toyD_hypotheses : ∃ (L : (𝕋).ReducedLeviDatum)
    (hL : (𝕋).IsLevi (toyTrivData (F := F)).FW (toyTrivData (F := F)).FV L.M),
    L.IsSquareIntegrable ((toyTrivData (F := F)).leviRep hL) ∧
      IsGRegular L.M ((toyTrivData (F := F)).leviRep hL) := by
  obtain ⟨L, hW, hV, hM⟩ := exists_toyD_topLevi (F := F)
  have hL : (𝕋).IsLevi (emptyFlag _) (emptyFlag _) L.M := by
    have := L.isLevi
    rwa [hW, hV] at this
  exact ⟨L, hL, toyD_isSquareIntegrable L,
    isGRegular_of_normalizer_le (hM ▸ le_top) _⟩

/-- `δ_P = 1` at `toyD` (`G` is commutative). -/
theorem toyD_delta (D : (𝕋).ParIndData) (p : ↥D.P) : D.toIwasawaDecomp.delta p = 1 := by
  have : LocallyCompactSpace ↥D.P := ((𝕋).isClosed_whittB D.FW D.FV).locallyCompactSpace
  have h := TauCeti.modularCharacter_eq_one_of_mem_center (z := p)
    (Subgroup.mem_center_iff.2 fun q => Subtype.ext (toyD_G_comm (q : ↥(𝕋).G) p))
  exact congrArg NNReal.toReal h

/-- **(V) `1` embeds in `i_G^G(1)` at `toyD`**: `c` goes to the constant function `c`. -/
theorem toyD_exists_embedding :
    ∃ f : (smoothRep (trivialRep ↥(𝕋).G)).IntertwiningMap (toyTrivData (F := F)).smoothInd,
      Function.Injective f := by
  set D := toyTrivData (F := F)
  have hs : ∀ c : ℂ, c ∈ smoothVectors D.σ := fun c =>
    (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun k _ => trivialRep_ρ_apply _ k c⟩
  let φ (c : ℂ) : ↥(Representation.coindV D.P.subtype (D.normTwist (smoothRep D.σ))) :=
    ⟨fun _ => ⟨c, hs c⟩, fun p g => Subtype.ext (by
      change c = ((Real.sqrt (D.toIwasawaDecomp.delta p) : ℝ) : ℂ) • c
      rw [toyD_delta, Real.sqrt_one, Complex.ofReal_one, one_smul])⟩
  let ψ (c : ℂ) : D.SmoothIndV := ⟨φ c, by
    change IsOpen (((Representation.coind D.P.subtype
      (D.normTwist (smoothRep D.σ))).stabilizer (φ c) : Subgroup ↥(𝕋).G) : Set ↥(𝕋).G)
    exact Subgroup.isOpen_mono (H₁ := ⊤)
      (fun k _ => Representation.mem_stabilizer.2 (Subtype.ext rfl)) isOpen_univ⟩
  let T : ↥(smoothVectors (trivialRep ↥(𝕋).G)) →ₗ[ℂ] D.SmoothIndV :=
    { toFun := fun v => ψ v.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨⟨T, fun g => ?_⟩, fun v w h => ?_⟩
  · ext v
    exact congrArg ψ (trivialRep_ρ_apply _ g v.val)
  · have h1 : φ v.val = φ w.val := congrArg Subtype.val h
    have h2 := congrArg (fun x : ↥(smoothVectors D.σ) => x.val)
      (congrFun (congrArg Subtype.val h1) 1)
    exact Subtype.ext h2

/-- **(V) `i_G^G(1)` is irreducible at `toyD`**, without the axiom: a function in it is
determined by its value at `1`. -/
theorem toyD_isIrreducible_smoothInd : (toyTrivData (F := F)).smoothInd.IsIrreducible := by
  set D := toyTrivData (F := F)
  let ev (f : D.SmoothIndV) : ℂ := (f.val.val 1).val
  have hev (f f' : D.SmoothIndV) (h : ev f = ev f') : f = f' := by
    refine Subtype.ext (Subtype.ext (funext fun g => ?_))
    have hg : g ∈ D.P := by
      change g ∈ (𝕋).whittB (emptyFlag _) (emptyFlag _)
      rw [whittB_emptyFlag]; trivial
    have key (φ : D.SmoothIndV) :
        φ.val.val g = D.normTwist (smoothRep D.σ) ⟨g, hg⟩ (φ.val.val 1) := by
      have := Representation.mem_coindV.1 φ.val.property ⟨g, hg⟩ 1
      simpa only [Subgroup.coe_subtype, mul_one] using this
    rw [key f, key f']
    exact congrArg _ (Subtype.ext h)
  obtain ⟨φ, hφ⟩ := toyD_exists_embedding (F := F)
  have hne : Nontrivial ↥(smoothVectors (trivialRep ↥(𝕋).G)) :=
    ⟨⟨show (trivialRep ↥(𝕋).G).H from (1 : ℂ),
      (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ,
      fun k _ => trivialRep_ρ_apply _ k _⟩⟩,
      0, fun h => one_ne_zero (α := ℂ) (congrArg Subtype.val h)⟩
  have : Nontrivial D.SmoothIndV := hφ.nontrivial
  have : Nontrivial (Subrepresentation D.smoothInd) := by
    refine ⟨⊥, ⊤, fun h => ?_⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : D.SmoothIndV)
    have hx' : x ∈ (⊥ : Subrepresentation D.smoothInd) := h ▸ trivial
    exact hx hx'
  refine ⟨fun W => or_iff_not_imp_left.2 fun hW => ?_⟩
  -- a nonzero `f ∈ W` spans the whole space
  obtain ⟨f, hfW, hf⟩ : ∃ f ∈ W, f ≠ 0 := by
    by_contra! h
    refine hW (Subrepresentation.ext (Submodule.eq_bot_iff _ |>.2 fun f hf => h f hf))
  have hf1 : ev f ≠ 0 := fun h => hf (hev f 0 h)
  refine Subrepresentation.ext (Submodule.eq_top_iff'.2 fun f' => ?_)
  have h : f' = (ev f' / ev f) • f := hev _ _ (show ev f' = ev f' / ev f * ev f from
    (div_mul_cancel₀ (ev f') hf1).symm)
  rw [h]
  exact W.toSubmodule.smul_mem _ hfW

/-- **(V) The conclusion of `waldspurger2003_prop_III_4_1_i` at `toyD`, `π = 1`**, without the
axiom; `1` is tempered there (`toyD_trivialRep_isTempered`). -/
theorem toyD_conclusion_III_4_1_i : IsTempered (trivialRep ↥(𝕋).G) ∧
    ∃ (L : (𝕋).ReducedLeviDatum) (D : (𝕋).ParIndData) (hL : (𝕋).IsLevi D.FW D.FV L.M),
      L.IsSquareIntegrable (D.leviRep hL) ∧
        ∃ f : (smoothRep (trivialRep ↥(𝕋).G)).IntertwiningMap D.smoothInd,
          Function.Injective f := by
  obtain ⟨L, hL, hsq, -⟩ := toyD_hypotheses (F := F)
  exact ⟨toyD_trivialRep_isTempered, L, _, hL, hsq, toyD_exists_embedding⟩

/-- The second axiom at `toyD`, `P = G`, `σ = 1`: it agrees with `toyD_isIrreducible_smoothInd`. -/
theorem toyD_conclusion_IV_2_2_i : (toyTrivData (F := F)).smoothInd.IsIrreducible := by
  obtain ⟨L, hL, hsq, hreg⟩ := toyD_hypotheses (F := F)
  exact waldspurger2003_prop_IV_2_2_i L _ hL hsq hreg

/-- Automation probe on `False`. -/
theorem toyD_probe (F : Type) [NontriviallyNormedField F] [PAdicField F] : True := by
  have _h1 := waldspurger2003_prop_III_4_1_i (toyD (F := F)) _ toyD_trivialRep_isTempered
  have _h2 := toyD_conclusion_IV_2_2_i (F := F)
  have _h3 := toyD_isIrreducible_smoothInd (F := F)
  fail_if_success (exfalso; simp_all; done)
  trivial

/-- The smooth vectors of an irreducible unitary representation of `G(F)` are not zero. -/
theorem smoothVectors_ne_bot_of_isIrreducible {d : GGPData F} {π : UnitaryRep ↥d.G}
    (hπ : π.IsIrreducible) : smoothVectors π ≠ ⊥ := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have := hπ.1
  exact smoothVectors_ne_bot_of_dense
    (dense_smoothVectors_of_compactOpen (exists_compactOpenSubgroup_subset (G₀ := ↥d.G)) π)

/-- `p ∈ P(F)` acts on `σ δ_P^{1/2}` by the scalar `z`. -/
def ActsByScalar {d : GGPData F} (D : d.ParIndData) (p : ↥D.P) (z : ℂ) : Prop :=
  ∀ v : D.σ.H, ((Real.sqrt (D.toIwasawaDecomp.delta p) : ℝ) : ℂ) •
    D.σ.ρ (QuotientGroup.mk p) v = z • v

/-- If `P = G` and `p` acts on `σ δ_P^{1/2}` by a scalar `z`, it acts on `i_G^G(σ^∞)` by `z`. -/
private theorem smoothInd_eq_smul {d : GGPData F} (D : d.ParIndData) (hP : ∀ g, g ∈ D.P)
    (p : ↥D.P) (z : ℂ) (hz : ActsByScalar D p z) (φ : D.SmoothIndV) :
    D.smoothInd (p : ↥d.G) φ = z • φ := by
  have key (q : ↥D.P) (g : ↥d.G) :
      φ.val.val ((q : ↥d.G) * g) = D.normTwist (smoothRep D.σ) q (φ.val.val g) :=
    Representation.mem_coindV.1 φ.val.property q g
  refine Subtype.ext (Subtype.ext (funext fun x => ?_))
  change φ.val.val (x * p) = z • φ.val.val x
  have h1 := key ⟨x, hP x⟩ p
  have h2 := key ⟨x, hP x⟩ 1
  have h3 := key p 1
  have h4 : D.normTwist (smoothRep D.σ) p (φ.val.val 1) = z • φ.val.val 1 :=
    Subtype.ext (hz (φ.val.val 1).val)
  rw [mul_one] at h2 h3
  rw [h3, h4, map_smul] at h1
  exact h1.trans (congrArg (z • ·) h2.symm)

/-- If `P = G` and `p` acts on `σ δ_P^{1/2}` by a scalar `z`, it acts by the same scalar on every
smooth representation embedded in `i_G^G(σ^∞)`. -/
private theorem apply_eq_smul_of_injective {d : GGPData F} (D : d.ParIndData)
    (hP : ∀ g, g ∈ D.P) (p : ↥D.P) (z : ℂ)
    (hz : ActsByScalar D p z) {π : UnitaryRep ↥d.G}
    (f : (smoothRep π).IntertwiningMap D.smoothInd) (hf : Function.Injective f)
    (w : ↥(smoothVectors π)) : smoothRep π (p : ↥d.G) w = z • w :=
  hf <| ((DFunLike.congr_fun (f.isIntertwining' (p : ↥d.G)) w).trans
    (smoothInd_eq_smul D hP p z hz (f w))).trans (map_smul f z w).symm

/-- **(V) `P = P' = G`, with `G(F)` acting by scalars**: let `z(g)` and `z'(g)` be the scalars by
which `g` acts on `σ δ_P^{1/2}` and `σ' δ_{P'}^{1/2}`.  If `i_G^G(σ)` and `i_G^G(σ')` have a common
irreducible constituent, `z = z'`, without the axiom.  So two characters of `G(F)`, for instance two
unramified twists of one character, that are different have no common constituent. -/
theorem eq_of_common_constituent_top {d : GGPData F} {D D' : d.ParIndData}
    (hP : ∀ g, g ∈ D.P) (hP' : ∀ g, g ∈ D'.P) {z z' : ↥d.G → ℂ}
    (hz : ∀ p : ↥D.P, ActsByScalar D p (z p)) (hz' : ∀ p : ↥D'.P, ActsByScalar D' p (z' p))
    {π : UnitaryRep ↥d.G} (hπ : π.IsIrreducible)
    (f : (smoothRep π).IntertwiningMap D.smoothInd) (hf : Function.Injective f)
    (f' : (smoothRep π).IntertwiningMap D'.smoothInd) (hf' : Function.Injective f') : z = z' := by
  have h1 := fun g => apply_eq_smul_of_injective D hP ⟨g, hP g⟩ (z g) (hz ⟨g, hP g⟩) f hf
  have h2 := fun g => apply_eq_smul_of_injective D' hP' ⟨g, hP' g⟩ (z' g) (hz' ⟨g, hP' g⟩) f' hf'
  obtain ⟨v, hv, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (smoothVectors_ne_bot_of_isIrreducible hπ)
  funext g
  have hw : (⟨v, hv⟩ : ↥(smoothVectors π)) ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
  exact smul_left_injective ℂ hw ((h1 g _).symm.trans (h2 g _))

/-- **`P = P' = G`: the axiom is a theorem**, for irreducible `σ`, `σ'` of any dimension.  Here
`i_G^G(σ) ≃ σ` is irreducible, and an irreducible `π` with an embedding `π^∞ → σ^∞` is equivalent to
`σ`. -/
theorem isEquivalent_of_common_constituent_top {d : GGPData F} {π : UnitaryRep ↥d.G}
    (hπ : π.IsIrreducible) {D D' : d.ParIndData}
    (hW : D.FW.len = 0) (hV : D.FV.len = 0) (hW' : D'.FW.len = 0) (hV' : D'.FV.len = 0)
    (hσ : D.σ.IsIrreducible) (hσ' : D'.σ.IsIrreducible)
    (f : (smoothRep π).IntertwiningMap D.smoothInd) (hf : Function.Injective f)
    (f' : (smoothRep π).IntertwiningMap D'.smoothInd) (hf' : Function.Injective f') :
    (d.parInd D).IsEquivalent (d.parInd D') := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have hG := exists_compactOpenSubgroup_subset (G₀ := ↥d.G)
  have hadm : IsAdmissible π := (isAdmissible_iff_isAdmissible_smoothRep π).2
    (smoothRep_isIrreducible_isAdmissible d hπ).2
  have key {D : d.ParIndData} (hW : D.FW.len = 0) (hV : D.FV.len = 0) (hσ : D.σ.IsIrreducible)
      (f : (smoothRep π).IntertwiningMap D.smoothInd) (hf : Function.Injective f) :
      π.IsEquivalent (d.parInd D) := by
    have e := D.smoothIndEquivParInd <| (isAdmissible_iff_isAdmissible_smoothRep D.σ).2 <|
      cartier_admissible_leviQuot d D.FW D.FV D.σ hσ
    exact isEquivalent_of_injective_smoothRep hG hπ hadm
      ((UnitaryRep.isIrreducible_congr (InducedCharacterCheck.check_parInd_empty d D hW hV)).2
        ((UnitaryRep.isIrreducible_comapCME _ D.σ).2 hσ))
      (e.toIntertwiningMap.comp f) (e.injective.comp hf)
  exact (key hW hV hσ f hf).symm.trans (key hW' hV' hσ' f' hf')

/-- The scalars at `toyD`, `σ = 1`, are `1`. -/
theorem toyD_actsByScalar (p : ↥(toyTrivData (F := F)).P) :
    ActsByScalar (toyTrivData (F := F)) p 1 := fun v => by
  rw [toyD_delta, Real.sqrt_one, Complex.ofReal_one, one_smul, one_smul]
  exact trivialRep_ρ_apply _ _ v

/-- The third axiom at `toyD`, `P = P' = G`, `σ = σ' = 1`, `π = 1`: the hypotheses hold.  The two
data are equal, so the conclusion is reflexivity. -/
theorem toyD_conclusion_III_4_1_ii :
    ((𝕋).parInd (toyTrivData (F := F))).IsEquivalent ((𝕋).parInd (toyTrivData (F := F))) := by
  obtain ⟨L, hL, hsq, -⟩ := toyD_hypotheses (F := F)
  obtain ⟨f, hf⟩ := toyD_exists_embedding (F := F)
  exact waldspurger2003_prop_III_4_1_ii (trivialRep_isIrreducible _) hsq hsq f hf f hf

/-- Automation probe on `False`.  The instance of the third axiom in it has the form `X ≃ X`. -/
theorem toyD_probe_III_4_1_ii (F : Type) [NontriviallyNormedField F] [PAdicField F] : True := by
  have _h1 := toyD_conclusion_III_4_1_ii (F := F)
  have _h2 := toyD_conclusion_IV_2_2_i (F := F)
  have _h3 := toyD_hypotheses (F := F)
  fail_if_success (exfalso; simp_all; done)
  trivial

end Toy

section ProperParabolicGL2

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝔾" => (GGPData.gl2Data (F := F))
local notation "𝕃" => (GGPData.gl2Levi (F := F))

private theorem gl2WeylV_specP_0 :
    specP (𝔾).QV (gl2WeylV (F := F)) (GGPData.gl2Basis 0) = -(GGPData.gl2Basis 2) := by
  change (specP (𝔾).QV (gl2WeylV (F := F)) : (𝔾).V →ₗ[F] (𝔾).V) _ = _
  rw [gl2WeylV, specP_gspinPair, mul_apply_eq_comp, quadReflection_apply,
    quadReflection_apply, GGPData.gl2_QV_eq, GGPData.gl2_QV_eq,
    GGPData.gl2_polar, GGPData.gl2_polar]; simp

private theorem gl2WeylV_specP_1 :
    specP (𝔾).QV (gl2WeylV (F := F)) (GGPData.gl2Basis 1) = -(GGPData.gl2Basis 1) := by
  change (specP (𝔾).QV (gl2WeylV (F := F)) : (𝔾).V →ₗ[F] (𝔾).V) _ = _
  rw [gl2WeylV, specP_gspinPair, mul_apply_eq_comp, quadReflection_apply,
    quadReflection_apply, GGPData.gl2_QV_eq, GGPData.gl2_QV_eq,
    GGPData.gl2_polar, GGPData.gl2_polar]; simp; module

private theorem gl2WeylV_specP_2 :
    specP (𝔾).QV (gl2WeylV (F := F)) (GGPData.gl2Basis 2) = -(GGPData.gl2Basis 0) := by
  change (specP (𝔾).QV (gl2WeylV (F := F)) : (𝔾).V →ₗ[F] (𝔾).V) _ = _
  rw [gl2WeylV, specP_gspinPair, mul_apply_eq_comp, quadReflection_apply,
    quadReflection_apply, GGPData.gl2_QV_eq, GGPData.gl2_QV_eq,
    GGPData.gl2_polar, GGPData.gl2_polar]; simp

private theorem mem_flagLevi_W_gl2 (x : GSpin (𝔾).QW) :
    x ∈ flagLevi (Q := (𝔾).QW) (𝕃).bW (𝕃).wtW := by
  rw [mem_flagLevi_iff]; intro i; exact i.elim0

/-- The Weyl element normalizes the torus `gl2Levi.M`. -/
theorem gl2Weyl_mem_normalizer : gl2Weyl (F := F) ∈ Subgroup.normalizer ((𝕃).M : Set ↥(𝔾).G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro m
  have conj_mem : ∀ x ∈ (𝕃).M, gl2Weyl * x * gl2Weyl⁻¹ ∈ (𝕃).M := by
    intro x hx
    obtain ⟨s, e, hV⟩ := gl2_flagLevi_eq_scalar_mul_torus hx.2
    refine ⟨mem_flagLevi_W_gl2 _, ?_⟩
    show (𝔾).snd (gl2Weyl * x * gl2Weyl⁻¹) ∈ flagLevi (Q := (𝔾).QV) (𝔾).stdBasis (𝔾).stdWt
    have h1 : (𝔾).snd (gl2Weyl * x * gl2Weyl⁻¹) =
        gl2WeylV * ((𝔾).snd x) * gl2WeylV⁻¹ := by
      rw [map_mul, map_mul, map_inv, gl2Weyl, GGPData.snd_inr]
    rw [h1, hV]
    have hcomm : gl2WeylV * scalarGSpin (𝔾).QV s = scalarGSpin (𝔾).QV s * gl2WeylV :=
      Subgroup.mem_center_iff.1 (scalarGSpin_mem_center _ s) gl2WeylV
    have h2 : gl2WeylV * (scalarGSpin (𝔾).QV s * GGPData.gl2Torus e) * gl2WeylV⁻¹ =
        scalarGSpin (𝔾).QV s * (gl2WeylV * GGPData.gl2Torus e * gl2WeylV⁻¹) := by
      rw [← mul_assoc, hcomm, mul_assoc, mul_assoc, mul_assoc]
    rw [h2, gl2WeylV_conj_torus]
    exact (flagLevi (Q := (𝔾).QV) (𝔾).stdBasis (𝔾).stdWt).mul_mem
      (scalarGSpin_mem_flagLevi _ _ s)
      ((flagLevi (Q := (𝔾).QV) (𝔾).stdBasis (𝔾).stdWt).mul_mem
        (scalarGSpin_mem_flagLevi _ _ e) (GGPData.gl2_torus_mem_M e⁻¹).2)
  constructor
  · exact conj_mem m
  · intro h
    have h2 : gl2Weyl * (gl2Weyl * m * gl2Weyl⁻¹) * gl2Weyl⁻¹ ∈ (𝕃).M := conj_mem _ h
    have hw2 : gl2Weyl * gl2Weyl ∈ (𝕃).M := by
      refine ⟨mem_flagLevi_W_gl2 _, ?_⟩
      show (𝔾).snd (gl2Weyl * gl2Weyl) ∈ flagLevi (Q := (𝔾).QV) (𝔾).stdBasis (𝔾).stdWt
      rw [map_mul, gl2Weyl, GGPData.snd_inr]
      have hspec : specP (𝔾).QV (gl2WeylV * gl2WeylV) = 1 := by
        let S : (𝔾).V →ₗ[F] (𝔾).V := (specP (𝔾).QV (gl2WeylV (F := F))).toLinearMap
        have hS0 : S (GGPData.gl2Basis 0) = -(GGPData.gl2Basis 2) := gl2WeylV_specP_0
        have hS1 : S (GGPData.gl2Basis 1) = -(GGPData.gl2Basis 1) := gl2WeylV_specP_1
        have hS2 : S (GGPData.gl2Basis 2) = -(GGPData.gl2Basis 0) := gl2WeylV_specP_2
        have hSS : S.comp S = LinearMap.id := GGPData.gl2Basis.ext fun i => by
          change S (S (GGPData.gl2Basis i)) = GGPData.gl2Basis i
          match i with
          | ⟨0, _⟩ => rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, hS0, map_neg, hS2, neg_neg]
          | ⟨1, _⟩ => rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, hS1, map_neg, hS1, neg_neg]
          | ⟨2, _⟩ => rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, hS2, map_neg, hS0, neg_neg]
        exact LinearEquiv.toLinearMap_injective (by rw [map_mul]; exact hSS)
      have hker : gl2WeylV * gl2WeylV ∈ (specP (𝔾).QV).ker := by
        rw [MonoidHom.mem_ker]; exact hspec
      rw [ker_specP (𝔾).nondeg_QV] at hker
      obtain ⟨c, hc⟩ := hker
      rw [← hc]
      exact scalarGSpin_mem_flagLevi _ _ c
    have hm : m = (gl2Weyl * gl2Weyl)⁻¹ * (gl2Weyl * (gl2Weyl * m * gl2Weyl⁻¹) * gl2Weyl⁻¹) *
        (gl2Weyl * gl2Weyl) := by group
    rw [hm]
    exact (𝕃).M.mul_mem ((𝕃).M.mul_mem ((𝕃).M.inv_mem hw2) h2) hw2

/-- The Weyl element does not lie in the torus. -/
theorem gl2Weyl_not_mem_M : gl2Weyl (F := F) ∉ (𝕃).M := by
  intro hm
  have hV : (𝔾).snd (gl2Weyl (F := F)) ∈ flagLevi (Q := (𝔾).QV) (𝔾).stdBasis (𝔾).stdWt := hm.2
  rw [gl2Weyl, GGPData.snd_inr] at hV
  have h0 := GGPData.gl2_levi_apply hV 0
  rw [gl2WeylV_specP_0] at h0
  have h2 := congrArg (fun v => GGPData.gl2Basis.repr v 2) h0
  simp only [map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), mul_zero] at h2
  exact neg_ne_zero.2 one_ne_zero h2

/-- On the proper parabolic `gl2Levi`, the trivial representation is not `G`-regular. -/
theorem gl2Levi_not_isGRegular_trivialRep : ¬ IsGRegular (𝕃).M (trivialRep ↥(𝕃).M) := by
  rw [isGRegular_trivialRep_iff]
  intro hle
  exact gl2Weyl_not_mem_M (hle gl2Weyl_mem_normalizer)

/-- `A_M(F) = M(F)` at `gl2Levi`, a split torus. -/
theorem gl2Levi_AMF_eq_M : (𝕃).AMF = (𝕃).M :=
  le_antisymm (𝕃).AMF_le_M GGPData.gl2_M_le_AMF

/-- `1` is square-integrable modulo `A_M(F)` on the split torus `gl2Levi`. -/
theorem gl2Levi_isSquareIntegrable_trivialRep :
    (𝕃).IsSquareIntegrable (trivialRep ↥(𝕃).M) := by
  have : LocallyCompactSpace ↥(𝕃).M := (𝕃).toFlagLeviDatum.locallyCompactSpace_M
  have : ((𝕃).AMF.subgroupOf (𝕃).M).Normal := (𝕃).normal_AMF_subgroupOf
  have h : (𝕃).AMF.subgroupOf (𝕃).M = ⊤ := by
    rw [gl2Levi_AMF_eq_M]; exact Subgroup.subgroupOf_self _
  have : Subsingleton (↥(𝕃).M ⧸ (𝕃).AMF.subgroupOf (𝕃).M) := QuotientGroup.subsingleton_iff.2 h
  exact isSquareIntegrableMod_trivialRep_iff.2 inferInstance

/-- **(V) The datum `i_B^G(1)` on `gl2Data`**, `B` a proper parabolic subgroup: `σ = 1` is
square-integrable and not `G`-regular.  So the second axiom does not apply to it, as it should not
in general, while the hypotheses of the wave-packet axiom do hold. -/
theorem gl2_hypotheses :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    (𝕃).IsSquareIntegrable (D.leviRep (𝕃).isLevi) ∧
      ¬ IsGRegular (𝕃).M (D.leviRep (𝕃).isLevi) := by
  intro D
  have heq : (D.leviRep (𝕃).isLevi).IsEquivalent (trivialRep ↥(𝕃).M) :=
    ⟨LinearIsometryEquiv.refl ℂ ℂ, fun m v => by
      change ((1 : Circle) : ℂ) • v = v
      simp⟩
  exact ⟨((𝕃).isSquareIntegrable_congr heq).2 gl2Levi_isSquareIntegrable_trivialRep,
    fun h => gl2Levi_not_isGRegular_trivialRep ((isGRegular_congr heq).1 h)⟩

/-- If `1` is square-integrable modulo `A_M(F)`, so is every unitary character `χ` of `M(F)`. -/
private theorem isSquareIntegrable_leviRep_char {d : GGPData F} (L : d.ReducedLeviDatum)
    (h1 : L.IsSquareIntegrable (trivialRep ↥L.M)) (K : Subgroup ↥d.G)
    (hK : IsCompact (K : Set ↥d.G))
    (hm : ∀ g : ↥d.G, ∃ p ∈ d.whittB L.FW L.FV, ∃ k ∈ K, g = p * k) (χ : ↥L.Mamb →ₜ* Circle) :
    L.IsSquareIntegrable (ParIndData.leviRep
      (⟨L.FW, L.FV, K, hK, hm, (charRep χ).comapCME L.equivLeviQuot.symm⟩ : d.ParIndData)
        L.isLevi) := by
  let χM : ↥L.M →ₜ* Circle :=
    ⟨χ.toMonoidHom.comp (L.equivLeviQuot.symm.toMulEquiv.toMonoidHom.comp
      L.isLevi.leviQuotEquiv.toMonoidHom),
      χ.continuous.comp (L.equivLeviQuot.symm.continuous.comp L.isLevi.continuous_leviQuotEquiv)⟩
  have he : ((trivialRep ↥L.M).twist χM).IsEquivalent (ParIndData.leviRep
      (⟨L.FW, L.FV, K, hK, hm, (charRep χ).comapCME L.equivLeviQuot.symm⟩ : d.ParIndData)
        L.isLevi) := ⟨LinearIsometryEquiv.refl ℂ ℂ, fun _ _ => rfl⟩
  exact (L.isSquareIntegrable_congr he).1 (IsSquareIntegrableMod.twist h1 χM)

/-- Equivalent representations have the same character. -/
private theorem charG_congr {d : GGPData F} {π π' : UnitaryRep ↥d.G} (h : π.IsEquivalent π') :
    charG d π = charG d π' := by
  rw [charG_eq_characterOn, charG_eq_characterOn, characterOn_congr h]

/-- For every continuous unitary character `χ` of the torus, the inducing representation of
`i_B^G(χ)` is square-integrable modulo `A_M(F) = M(F)`. -/
theorem gl2_isSquareIntegrable_char (χ : ↥(𝕃).Mamb →* Circle) (hχ : Continuous χ) :
    (𝕃).IsSquareIntegrable ((InducedCharacterCheck.gl2ParIndData χ hχ).leviRep (𝕃).isLevi) :=
  isSquareIntegrable_leviRep_char 𝕃 gl2Levi_isSquareIntegrable_trivialRep _ _ _ ⟨χ, hχ⟩

/-- **(C) Principal series of `gl2Data` with a common constituent**: the axiom and the formula
`bp_eq_3_4_3_parInd` for the induced character give `χ(t) + χ(w t w⁻¹) = χ'(t) + χ'(w t w⁻¹)`.
This is a consequence of the axiom, to be compared with the expected `χ' ∈ {χ, χ ∘ Ad(w)}`. -/
theorem gl2_common_constituent {χ χ' : ↥(𝕃).Mamb →* Circle} (hχ : Continuous χ)
    (hχ' : Continuous χ') {π : UnitaryRep ↥(𝔾).G} (hπ : π.IsIrreducible)
    (f : (smoothRep π).IntertwiningMap (InducedCharacterCheck.gl2ParIndData χ hχ).smoothInd)
    (hf : Function.Injective f)
    (f' : (smoothRep π).IntertwiningMap (InducedCharacterCheck.gl2ParIndData χ' hχ').smoothInd)
    (hf' : Function.Injective f') {c : Fˣ} (hc : (c : F) ≠ 1) :
    (χ (gl2TorusM c) : ℂ) + (χ (gl2TorusConjM c) : ℂ) =
      (χ' (gl2TorusM c) : ℂ) + (χ' (gl2TorusConjM c) : ℂ) := by
  have he := waldspurger2003_prop_III_4_1_ii hπ (gl2_isSquareIntegrable_char χ hχ)
    (gl2_isSquareIntegrable_char χ' hχ') f hf f' hf'
  have h1 := InducedCharacterCheck.check_bp_gl2_torus χ hχ hc
  have h2 := InducedCharacterCheck.check_bp_gl2_torus χ' hχ' hc
  have hch := charG_congr he
  have hc' : (c : F)⁻¹ ≠ 1 := fun h => hc (inv_eq_one.1 h)
  have hpos : 0 < absF ((1 - (c : F)⁻¹) * (1 - (c : F))) :=
    absF_pos (mul_ne_zero (sub_ne_zero.2 hc'.symm) (sub_ne_zero.2 (Ne.symm hc)))
  refine mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'))
    (h1.symm.trans ((congrFun hch _).trans h2))

end ProperParabolicGL2

section TwoData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- `i_P^G(σ) ≠ 0` if `P/U` fixes a nonzero vector of `σ`: `g ↦ δ_P(p)^{1/2} v`, `g = p k`, is a
nonzero element. -/
private theorem nontrivial_parInd (D : d.ParIndData) (v : D.σ.H) (hv : v ≠ 0)
    (h1 : ∀ m, D.σ.ρ m v = v) : Nontrivial (d.parInd D).H := by
  let I := D.toIwasawaDecomp
  let f : D.Pre := ⟨fun g => ((Real.sqrt (I.rho g) : ℝ) : ℂ) • v, by
    refine ⟨fun p g => ?_, ?_⟩
    · change ((Real.sqrt (I.rho (p * g)) : ℝ) : ℂ) • v = ((Real.sqrt (I.delta p) : ℝ) : ℂ) •
        D.σ.ρ (QuotientGroup.mk p) (((Real.sqrt (I.rho g) : ℝ) : ℂ) • v)
      rw [map_smul, h1, I.rho_mul_left, Real.sqrt_mul (I.delta_pos p).le, Complex.ofReal_mul,
        mul_smul]
    · exact (Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp I.continuous_rho)).smul continuous_const⟩
  have hf : f ≠ 0 := fun h => by
    have h2 : D.toFun f 1 = 0 := by rw [h]; rfl
    have h3 : ((Real.sqrt (I.rho 1) : ℝ) : ℂ) • v = 0 := h2
    exact smul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (I.rho_pos 1)).ne') hv h3
  refine ⟨⟨D.preToParInd f, 0, fun h => hf (D.eq_zero_of_norm_eq_zero ?_)⟩⟩
  have h4 : ‖D.preToParInd f‖ = ‖f‖ := UniformSpace.Completion.norm_coe f
  rw [← h4, h, norm_zero]

/-- If `M` is a Levi subgroup of `P` and `g` normalizes `M`, then `M` is one of `g P g⁻¹`. -/
private theorem isLevi_conj {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV} {M : Subgroup ↥d.G}
    (hL : d.IsLevi FW FV M) {g : ↥d.G} (hg : M.map (MulAut.conj g).toMonoidHom = M) :
    d.IsLevi (FW.conj (d.fst g)) (FV.conj (d.snd g)) M where
  isClosed := hL.isClosed
  le := by rw [d.whittB_conj FW FV g, ← hg]; exact Subgroup.map_mono hL.le
  isComplement' := by
    have hd := hL.isComplement'
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [Subgroup.disjoint_def]
      intro x hm hu
      have hm' : (x : ↥d.G) ∈ M.map (MulAut.conj g).toMonoidHom := hg.symm ▸ hm
      have hu' : (x : ↥d.G) ∈ (d.whittU FW FV).map (MulAut.conj g).toMonoidHom :=
        d.whittU_conj FW FV g ▸ hu
      obtain ⟨m, hm, e1⟩ := hm'
      obtain ⟨u, hu, e2⟩ := hu'
      have e : m = u := (MulAut.conj g).injective (e1.trans e2.symm)
      have hm1 : m = 1 := congrArg Subtype.val (Subgroup.disjoint_def.1 hd.disjoint
        (x := ⟨m, hL.le hm⟩) hm (show m ∈ d.whittU FW FV from e ▸ hu))
      refine Subtype.ext (e1.symm.trans ?_)
      rw [hm1, map_one]; rfl
    · refine Set.eq_univ_iff_forall.2 fun x => ?_
      have hx : (x : ↥d.G) ∈ (d.whittB FW FV).map (MulAut.conj g).toMonoidHom :=
        d.whittB_conj FW FV g ▸ x.2
      obtain ⟨p, hp, e⟩ := hx
      obtain ⟨⟨m, u⟩, hmu⟩ := hd.2 ⟨p, hp⟩
      have hmu' : ((m : ↥(d.whittB FW FV)) : ↥d.G) * (u : ↥(d.whittB FW FV)) = p :=
        congrArg Subtype.val hmu
      have hm1 : MulAut.conj g (m : ↥(d.whittB FW FV)) ∈ M := by
        have : MulAut.conj g (m : ↥(d.whittB FW FV)) ∈ M.map (MulAut.conj g).toMonoidHom :=
          ⟨_, m.2, rfl⟩
        rwa [hg] at this
      have hu1 : MulAut.conj g (u : ↥(d.whittB FW FV)) ∈
          d.whittU (FW.conj (d.fst g)) (FV.conj (d.snd g)) := by
        rw [d.whittU_conj FW FV g]; exact ⟨_, u.2, rfl⟩
      have hm2 : MulAut.conj g (m : ↥(d.whittB FW FV)) ∈
          d.whittB (FW.conj (d.fst g)) (FV.conj (d.snd g)) := by
        rw [d.whittB_conj FW FV g]; exact ⟨_, (m : ↥(d.whittB FW FV)).2, rfl⟩
      exact Set.mem_mul.2 ⟨⟨_, hm2⟩, hm1, ⟨_, d.whittU_le_whittB _ _ hu1⟩, hu1,
        Subtype.ext ((map_mul (MulAut.conj g) _ _).symm.trans ((congrArg _ hmu').trans e))⟩

/-- The hypotheses of `waldspurger2003_prop_III_4_1_ii` on `f`, `f'`: some irreducible `π` has
embeddings `π^∞ → i_P^G(σ^∞)` and `π^∞ → i_{P'}^G(σ'^∞)`. -/
def HasCommonConstituent (D D' : d.ParIndData) : Prop :=
  ∃ π : UnitaryRep ↥d.G, π.IsIrreducible ∧
    (∃ f : (smoothRep π).IntertwiningMap D.smoothInd, Function.Injective f) ∧
    ∃ f' : (smoothRep π).IntertwiningMap D'.smoothInd, Function.Injective f'

/-- If `i_P^G(σ) ≃ i_{P'}^G(σ')` is not zero, the two have a common constituent. -/
theorem hasCommonConstituent_of_isEquivalent {L L' : d.ReducedLeviDatum} {D D' : d.ParIndData}
    {hL : d.IsLevi D.FW D.FV L.M} {hL' : d.IsLevi D'.FW D'.FV L'.M}
    (hsq : L.IsSquareIntegrable (D.leviRep hL)) (hsq' : L'.IsSquareIntegrable (D'.leviRep hL'))
    (hne : Nontrivial (d.parInd D).H) (h : (d.parInd D).IsEquivalent (d.parInd D')) :
    HasCommonConstituent D D' := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨U, hU⟩ := h
  let A : (d.parInd D).H →L[ℂ] (d.parInd D').H := U.toContinuousLinearEquiv.toContinuousLinearMap
  have hA0 : A ≠ 0 := fun h => by
    obtain ⟨v, hv⟩ := exists_ne (0 : (d.parInd D).H)
    exact hv (U.map_eq_zero_iff.1 (DFunLike.congr_fun h v))
  obtain ⟨τ, hτ, T, hT, hinj⟩ := UnitaryRep.exists_isIrreducible_injective_comp
    (exists_compactOpenSubgroup_subset (G₀ := ↥d.G))
    (ParIndData.isAdmissible_parInd_of_isSquareIntegrable hsq) hA0 hU
  exact ⟨τ, hτ, D.exists_injective_smoothInd (ParIndData.isAdmissible_σ_of_isSquareIntegrable hsq)
      (A := T.toContinuousLinearMap) T.injective hT,
    D'.exists_injective_smoothInd (ParIndData.isAdmissible_σ_of_isSquareIntegrable hsq')
      (A := A ∘L T.toContinuousLinearMap) hinj
      fun g v => (congrArg A (hT g v)).trans (hU g (T v))⟩

/-- The datum `(P, 1)`, for `P` with Levi subgroup `L.M`. -/
private abbrev trivData (L : d.ReducedLeviDatum) (K : Subgroup ↥d.G)
    (hK : IsCompact (K : Set ↥d.G))
    (hm : ∀ g : ↥d.G, ∃ p ∈ d.whittB L.FW L.FV, ∃ k ∈ K, g = p * k) : d.ParIndData :=
  ⟨L.FW, L.FV, K, hK, hm, trivialRep _⟩

variable {L : d.ReducedLeviDatum} {K : Subgroup ↥d.G} {hK : IsCompact (K : Set ↥d.G)}
  {hm : ∀ g : ↥d.G, ∃ p ∈ d.whittB L.FW L.FV, ∃ k ∈ K, g = p * k}

private theorem isSquareIntegrable_trivData_twist
    (h1 : L.IsSquareIntegrable (trivialRep ↥L.M)) (ν : L.aMDual) :
    L.IsSquareIntegrable (((trivData L K hK hm).unramTwist L L.isLevi ν).leviRep L.isLevi) := by
  refine ParIndData.isSquareIntegrable_leviRep_unramTwist ?_ ν
  exact (L.isSquareIntegrable_congr ⟨LinearIsometryEquiv.refl ℂ ℂ, fun m v =>
    ((trivialRep_ρ_apply _ (L.isLevi.leviQuotContinuousMulEquiv m) v).trans
      (trivialRep_ρ_apply _ m v).symm :)⟩).2 h1

private theorem isSquareIntegrable_trivData_twist_conj
    (h1 : L.IsSquareIntegrable (trivialRep ↥L.M)) (ν : L.aMDual) {g : ↥d.G}
    (hL' : d.IsLevi (L.FW.conj (d.fst g)) (L.FV.conj (d.snd g)) L.M) :
    L.IsSquareIntegrable
      ((((trivData L K hK hm).unramTwist L L.isLevi ν).conj g).leviRep hL') := by
  let e : ↥L.M ≃ₜ* d.LeviQuot L.FW L.FV :=
    hL'.leviQuotContinuousMulEquiv.trans (d.leviQuotConjEquiv L.FW L.FV g).symm
  let χ : ↥L.M →ₜ* Circle :=
    ⟨(L.charQuot L.isLevi ν).toMonoidHom.comp e.toMulEquiv.toMonoidHom,
      (L.charQuot L.isLevi ν).continuous.comp e.continuous⟩
  exact (L.isSquareIntegrable_congr (ω' := (trivialRep ↥L.M).twist χ)
    ⟨LinearIsometryEquiv.refl ℂ ℂ, fun _ _ => rfl⟩).2 (IsSquareIntegrableMod.twist h1 χ)

private theorem nontrivial_parInd_trivData_twist (ν : L.aMDual) :
    Nontrivial (d.parInd ((trivData L K hK hm).unramTwist L L.isLevi ν)).H := by
  have : Nontrivial (d.parInd (trivData L K hK hm)).H :=
    nontrivial_parInd (trivData L K hK hm)
      (show (trivialRep (d.LeviQuot L.FW L.FV)).H from (1 : ℂ))
      (one_ne_zero (α := ℂ)) fun m => trivialRep_ρ_apply _ m _
  exact ((trivData L K hK hm).twistEquiv L L.isLevi ν).injective.nontrivial

local notation "𝔾" => (GGPData.gl2Data (F := F))
local notation "𝕃" => (GGPData.gl2Levi (F := F))

/-- The Weyl element normalizes the torus. -/
private theorem gl2Weyl_map : (𝕃).M.map (MulAut.conj (gl2Weyl (F := F))).toMonoidHom = (𝕃).M := by
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩; exact (Subgroup.mem_normalizer_iff.1 gl2Weyl_mem_normalizer m).1 hm
  · intro hx
    refine ⟨gl2Weyl⁻¹ * x * gl2Weyl, ?_, by simp [mul_assoc]⟩
    refine (Subgroup.mem_normalizer_iff.1 gl2Weyl_mem_normalizer _).2 ?_
    simpa [mul_assoc] using hx

/-- The datum `(B, χ_ν)` on `gl2Data`, `χ_ν` the unramified character with parameter `ν`. -/
abbrev gl2UnramData (ν : (𝕃).aMDual) : (𝔾).ParIndData :=
  (trivData 𝕃 GGPData.gl2K ((𝔾).isCompact_latticeK _ _)
    (GGPData.gl2_iwasawa (𝕃).FW (𝕃).FV)).unramTwist 𝕃 (𝕃).isLevi ν

/-- **(V) Two different inducing data with a common constituent**, on `gl2Data`: for every `ν` let
`D = (B, χ_ν)` and `D' = (w B w⁻¹, χ_ν ∘ Ad(w)⁻¹)`.  The two Borel subgroups come from different
flags, all hypotheses of the axiom hold, and so does its conclusion, by `parInd_conj`.  The axiom is
not used. -/
theorem gl2_two_borels (ν : (𝕃).aMDual) :
    ((gl2UnramData ν).conj gl2Weyl).FV ≠ (gl2UnramData ν).FV ∧
    (𝕃).IsSquareIntegrable ((gl2UnramData ν).leviRep (𝕃).isLevi) ∧
    (∃ hL' : (𝔾).IsLevi ((gl2UnramData ν).conj gl2Weyl).FW ((gl2UnramData ν).conj gl2Weyl).FV (𝕃).M,
      (𝕃).IsSquareIntegrable (((gl2UnramData ν).conj gl2Weyl).leviRep hL')) ∧
    HasCommonConstituent (gl2UnramData ν) ((gl2UnramData ν).conj gl2Weyl) ∧
    ((𝔾).parInd (gl2UnramData ν)).IsEquivalent
      ((𝔾).parInd ((gl2UnramData ν).conj gl2Weyl)) := by
  have hL' := isLevi_conj (𝕃).isLevi gl2Weyl_map
  have h1 := isSquareIntegrable_trivData_twist (K := GGPData.gl2K)
    (hK := (𝔾).isCompact_latticeK _ _) (hm := GGPData.gl2_iwasawa (𝕃).FW (𝕃).FV)
    gl2Levi_isSquareIntegrable_trivialRep ν
  have h2 := isSquareIntegrable_trivData_twist_conj (K := GGPData.gl2K)
    (hK := (𝔾).isCompact_latticeK _ _) (hm := GGPData.gl2_iwasawa (𝕃).FW (𝕃).FV)
    gl2Levi_isSquareIntegrable_trivialRep ν hL'
  have he := (𝔾).parInd_conj (gl2UnramData ν) gl2Weyl
  refine ⟨?_, h1, ⟨hL', h2⟩, hasCommonConstituent_of_isEquivalent h1 h2
    (nontrivial_parInd_trivData_twist ν) he, he⟩
  change (𝕃).FV.conj ((𝔾).snd (gl2Weyl (F := F))) ≠ (𝕃).FV
  rw [show (𝔾).snd (gl2Weyl (F := F)) = gl2WeylV by rw [gl2Weyl, GGPData.snd_inr]]
  exact gl2Flag_FV_conj_weyl_ne

end TwoData

end GSpinGGP.AxiomRedTeam
