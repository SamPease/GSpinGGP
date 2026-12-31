/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.TemperedSubfactor
import GSpinGGP.Foundations.ExternalTensorCharacter
import GSpinGGP.TraceFormula.LeviCharacterProduct
import GSpinGGP.TraceFormula.ZeroOrbitAux
import GSpinGGP.Literature.RodierGLPart

/-!
# The `GL`-part factor of a tempered representation of a Levi subgroup

Let `M = L.Mamb` be the Levi subgroup attached to a flag Levi datum `L`, `Φ : d'.ambient →ₐ[F]
d.ambient` a Levi map (`IsLeviMap`), `C = L.glPart` the general linear part of `M`, and
`p = hΦ.mulHom : C × G̃(F) → M(F)`, `(c, g) ↦ c · ι g`.

For an irreducible tempered unitary representation `σ` of `M(F)` containing an irreducible
tempered `σ'` of `G̃(F)` along `ι`, Flath's theorem (`characterOn_levi_eq_mul`) gives an algebraic
decomposition `σ^∞ ∘ p ≃ ρ_C ⊠ (σ')^∞`.  Here we prove the three properties of `ρ_C` needed to
apply `germ_levi_prod` and `rodier_germ_one_glPart`:

* `ρ_C` is the smooth representation of an irreducible tempered unitary representation `ρ` of `C`
  (`exists_tempered_subfactor_of_commute_mul`);
* `ρ_C` admits a character function `θ_C` continuous on `C_reg(F)`
  (`isCharacterOf_of_equiv_externalTensor` + `continuousOn_characterFactor`);
* `θ_C` has a local germ expansion at `1` (obtained by restricting the expansion of `θ_σ` at
  `ι(g₀)` for `g₀ ∈ G̃_reg(F)` with `θ_{σ'}(g₀) ≠ 0` along `X = Z + Φ s'`, `Z ∈ glLieZero`,
  `s' ∈ scalarSub`);
* `IsLeviMap.germ_levi_prod_of_isTempered`: combining the three with `germ_levi_prod` and
  `rodier_germ_one_glPart` yields
  `germ_M θ_σ (ι t) (O₁ + ι O₂) = germ_{G̃} (charG d' σ') t O₂` for every regular `O₁` of `𝔠`.

Sources: Thesis Lemma 7.3.1, Prop. 7.4.1(i), §9.3 (9.3.1)–(9.3.6); Beuzart-Plessis, Astérisque
418 (2020), Prop. 4.8.1(i), p. 103, and proof of Prop. 11.5.1(i), p. 249; Waldspurger,
arXiv:0904.0314, §7.2 (4).
-/

noncomputable section

open Module CliffordAlgebra MeasureTheory Topology Filter Representation

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **Non-vanishing of `charG` on `G_reg(F)`**: for an irreducible unitary representation `π` of
`G(F)`, its character function `charG d π` does not vanish identically on `G_reg(F)`. -/
private theorem exists_mem_regularSet_charG_ne_zero (d : GGPData F) {π : UnitaryRep ↥d.G}
    (hπ : π.IsIrreducible) : ∃ g₀ ∈ regularSet d.G d.lie, charG d π g₀ ≠ 0 := by
  by_contra h
  push Not at h
  have hconull : (Measure.haar : Measure ↥d.G) (regularSet d.G d.lie)ᶜ = 0 :=
    (hc_regularSet_open_conull d).2
  have hae : charG d π =ᵐ[(Measure.haar : Measure ↥d.G)] 0 := by
    have h1 : ∀ᵐ g ∂(Measure.haar : Measure ↥d.G), g ∈ regularSet d.G d.lie :=
      ae_iff.2 hconull
    filter_upwards [h1] with g hg
    exact h g hg
  obtain ⟨hch, -⟩ := hc_character_of_isIrreducible d π hπ
  have hch_sm : (smoothRep π).IsCharacterOf (charG d π) := by
    rw [charG_eq_characterOn]
    rwa [isCharacterOf_smoothRep]
  obtain ⟨-, hadm⟩ := smoothRep_isIrreducible_isAdmissible d hπ
  have : Nontrivial π.H := hπ.1
  have hdense : Dense (smoothVectors π : Set π.H) :=
    dense_smoothVectors_of_compactOpen exists_compactOpenSubgroup_subset π
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (smoothVectors_ne_bot_of_dense hdense)
  obtain ⟨U, hUo, hUv⟩ := (mem_smoothVectors_iff π).1 hv
  obtain ⟨K, hKo, hKc, hKU⟩ := exists_compactOpenSubgroup_subset (U : Set ↥d.G)
    (hUo.mem_nhds U.one_mem)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have := hadm.finite_invariants ⟨K, hKo⟩ hKc
  have htr0 : Representation.traceOf (smoothRep π) (doubleCosetFun K 1) = 0 := by
    rw [← hch_sm.2 _ (doubleCosetFun_mem hKo hKc 1).1]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with g hg
    simp [hg]
  rw [traceOf_doubleCosetFun hadm hKo 1, fixedTrace_one, Nat.cast_eq_zero] at htr0
  have hvK : (⟨v, hv⟩ : ↥(smoothVectors π)) ∈ invariants ((smoothRep π).comp K.subtype) := by
    rw [mem_invariants]; intro k; exact Subtype.ext (hUv k (hKU k.property))
  have hpos : 0 < Module.finrank ℂ ↥(invariants ((smoothRep π).comp K.subtype)) :=
    Module.finrank_pos_iff.2 ⟨⟨⟨⟨v, hv⟩, hvK⟩, 0, fun heq => hv0
      (congrArg (fun x : ↥(invariants ((smoothRep π).comp K.subtype)) => (x.val : π.H)) heq)⟩⟩
  omega

namespace GGPData.FlagLeviDatum.IsLeviMap

variable {d d' : GGPData F} {L : d.FlagLeviDatum} {Φ : d'.ambient →ₐ[F] d.ambient}

/-- **Tempered unitary model for the `GL`-part factor `ρ_C`** (Thesis §9.3; Beuzart-Plessis,
Astérisque 418, proof of Prop. 11.5.1(i), p. 249): if `σ` is an irreducible tempered unitary
representation of `M(F)` whose smooth pullback along `hΦ.mulHom` is `ρ_C ⊠ (σ')^∞`, then `ρ_C` is
equivalent to `ρ^∞` for an irreducible tempered unitary representation `ρ` of `C = L.glPart`. -/
private theorem exists_isTempered_glPart (hΦ : L.IsLeviMap Φ) {σ : UnitaryRep ↥L.Mamb}
    (hσ : IsTempered σ) {σ' : UnitaryRep ↥d'.G}
    {VC : Type} [AddCommGroup VC] [Module ℂ VC]
    {ρC : Representation ℂ ↥L.glPart VC} (hirrC : ρC.IsIrreducible)
    (e : Representation.Equiv ((smoothRep σ).comp hΦ.mulHom) (ρC.externalTensor (smoothRep σ'))) :
    ∃ ρ : UnitaryRep ↥L.glPart, IsTempered ρ ∧ Nonempty (ρC.Equiv (smoothRep ρ)) := by
  have := subgroup_t2Space F d.ambient L.Mamb
  have := subgroup_t2Space F d.ambient L.glPart
  have := subgroup_secondCountableTopology F d.ambient L.Mamb
  have := subgroup_secondCountableTopology F d.ambient L.glPart
  have := totallyDisconnectedSpace_subgroup F d.ambient L.Mamb
  have := totallyDisconnectedSpace_subgroup F d.ambient L.glPart
  have hcl : IsClosed (L.glPart.subgroupOf L.Mamb : Set ↥L.Mamb) :=
    L.isClosed_glPart.preimage continuous_subtypeVal
  have hincl_emb : IsClosedEmbedding (Subgroup.inclusion L.glPart_le) := by
    refine ⟨⟨?_, Subgroup.inclusion_injective L.glPart_le⟩, ?_⟩
    · exact Topology.IsInducing.of_comp (continuous_inclusion L.glPart_le) continuous_subtypeVal
        Topology.IsInducing.subtypeVal
    · have hr : Set.range (Subgroup.inclusion L.glPart_le) =
          (L.glPart.subgroupOf L.Mamb : Set ↥L.Mamb) := by
        ext m; exact ⟨fun ⟨c, hc⟩ => hc ▸ c.property, fun hm => ⟨⟨m.val, hm⟩, rfl⟩⟩
      rw [hr]; exact hcl
  have hstr : ∀ m : ↥L.Mamb, ∃ c : ↥L.Mamb, ∃ h : ↥L.glPart,
      m = c * Subgroup.inclusion L.glPart_le h ∧
        ∀ h' : ↥L.glPart, Commute c (Subgroup.inclusion L.glPart_le h') := fun m => by
    obtain ⟨c, hc, g, hmg⟩ := hΦ.exists_mul_eq m.property
    refine ⟨hΦ.grpHom g, ⟨c, hc⟩, ?_, fun h' => ?_⟩
    · apply Subtype.ext; apply Units.ext
      change (m : d.ambient) = ((hΦ.grpHom g : d.ambientˣ) : d.ambient) * (c : d.ambient)
      rw [hmg, Units.val_mul]
      exact (hΦ.commute_of_mem_glPart hc _).eq
    · apply Subtype.ext; apply Units.ext
      exact (hΦ.commute_of_mem_glPart h'.property _).eq.symm
  obtain ⟨-, hadmM⟩ := L.smoothRep_isIrreducible_isAdmissible_Mamb hσ.1
  obtain ⟨ρ, hρ, hρadm, T, hT⟩ := exists_tempered_subfactor_of_commute_mul
    exists_compactOpenSubgroup_subset exists_compactOpenSubgroup_subset
    hincl_emb.isProperMap hstr hσ hadmM
  have hdenseM : Dense (smoothVectors σ : Set σ.H) :=
    dense_smoothVectors_of_compactOpen exists_compactOpenSubgroup_subset σ
  have hdenseC : Dense (smoothVectors ρ : Set ρ.H) :=
    dense_smoothVectors_of_compactOpen exists_compactOpenSubgroup_subset ρ
  have : Nontrivial ρ.H := hρ.1.1
  have hirr_sm : (smoothRep ρ).IsIrreducible :=
    isIrreducible_smoothRep exists_compactOpenSubgroup_subset hρ.1
      (smoothVectors_ne_bot_of_dense hdenseC) hρadm
  obtain ⟨P, hP0, hP⟩ := exists_smoothRep_projection_of_isometry
    (ι := Subgroup.inclusion L.glPart_le) (continuous_inclusion L.glPart_le) hdenseM T hT
  refine ⟨ρ, hρ, nonempty_equiv_of_externalTensor_ne_zero_left (ρ₂ := smoothRep σ') hirrC hirr_sm
    (B := P ∘ₗ e.symm.toLinearEquiv.toLinearMap) (fun h => hP0 ?_) fun c x => ?_⟩
  · refine LinearMap.ext fun v => ?_
    have := LinearMap.congr_fun h (e v)
    rwa [LinearMap.comp_apply, show e.symm.toLinearEquiv.toLinearMap (e v) = v from
      e.toLinearEquiv.symm_apply_apply v] at this
  · have h1 : e.symm (ρC.externalTensor (smoothRep σ') (c, 1) x) =
        smoothRep σ (hΦ.mulHom (c, 1)) (e.symm x) :=
      e.symm.toIntertwiningMap.isIntertwining _ _ (c, 1) x
    have h2 : hΦ.mulHom (c, 1) = Subgroup.inclusion L.glPart_le c := by
      rw [mulHom_apply, map_one, mul_one]
    rw [h2] at h1
    exact (congrArg P h1).trans (hP c _)

/-- Auxiliary helper: pick a test function `f₂` on `d'.G` supported in `regularSet d'.G d'.lie`
with `tr (σ'^∞)(f₂) ≠ 0`. -/
private theorem exists_testFun_traceOf_ne_zero (d' : GGPData F) {σ' : UnitaryRep ↥d'.G}
    (hσ' : σ'.IsIrreducible) :
    ∃ f₂ : ↥d'.G → ℂ, f₂ ∈ testFunctions ↥d'.G ∧
      Representation.traceOf (smoothRep σ') f₂ ≠ 0 ∧
      tsupport f₂ ⊆ regularSet d'.G d'.lie := by
  have := subgroup_t2Space F d'.ambient d'.G
  obtain ⟨-, hadm'⟩ := smoothRep_isIrreducible_isAdmissible d' hσ'
  obtain ⟨hθ'_ch, hθ'_cont⟩ := hc_character_of_isIrreducible d' σ' hσ'
  rw [← charG_eq_characterOn] at hθ'_ch hθ'_cont
  have hθ'_sm : (smoothRep σ').IsCharacterOf (charG d' σ') := by
    rwa [isCharacterOf_smoothRep]
  obtain ⟨g₀, hg₀, hne0⟩ := exists_mem_regularSet_charG_ne_zero d' hσ'
  have hreg'_open : IsOpen (regularSet d'.G d'.lie) := (hc_regularSet_open_conull d').1
  exact exists_testFun_traceOf_ne_zero_general exists_compactOpenSubgroup_subset hadm' hθ'_sm
    hreg'_open hg₀ (hθ'_cont.continuousAt (hreg'_open.mem_nhds hg₀)) hne0

/-- **Existence of a continuous character function on `L.glPart`**: for `σ` irreducible unitary on
`M(F)` and `σ'` irreducible unitary on `G̃(F)` with `σ^∞ ∘ mulHom ≃ ρ_C ⊠ (σ')^∞`, `ρ_C` admits a
character function `θ_C` continuous on `regularSet L.glPart L.glLie`. -/
private theorem exists_isCharacterOf_glPart (hΦ : L.IsLeviMap Φ) {σ : UnitaryRep ↥L.Mamb}
    {σ' : UnitaryRep ↥d'.G} (hσ : σ.IsIrreducible) (hσ' : σ'.IsIrreducible)
    {VC : Type} [AddCommGroup VC] [Module ℂ VC]
    {ρC : Representation ℂ ↥L.glPart VC} (hadmC : ρC.IsAdmissible)
    (e : Representation.Equiv ((smoothRep σ).comp hΦ.mulHom) (ρC.externalTensor (smoothRep σ'))) :
    ∃ θC, ρC.IsCharacterOf θC ∧ ContinuousOn θC (regularSet L.glPart L.glLie) := by
  have := subgroup_t2Space F d.ambient L.Mamb
  have := subgroup_t2Space F d.ambient L.glPart
  have := subgroup_t2Space F d'.ambient d'.G
  have := subgroup_secondCountableTopology F d.ambient L.Mamb
  have := subgroup_secondCountableTopology F d.ambient L.glPart
  have := subgroup_secondCountableTopology F d'.ambient d'.G
  have := totallyDisconnectedSpace_subgroup F d.ambient L.glPart
  obtain ⟨hirrM, hadmM⟩ := L.smoothRep_isIrreducible_isAdmissible_Mamb hσ
  obtain ⟨-, hadm'⟩ := smoothRep_isIrreducible_isAdmissible d' hσ'
  obtain ⟨θM, hθM, hθM_cont⟩ := hc_character_exists_admissible_levi d L (smoothRep σ) hirrM hadmM
  obtain ⟨f₂, hf₂, ht₂, htsupp_sub⟩ := exists_testFun_traceOf_ne_zero d' hσ'
  refine ⟨fun c => (Representation.traceOf (smoothRep σ') f₂)⁻¹ *
      ∫ g, f₂ g * θM (hΦ.mulHom (c, g)) ∂(Measure.haar : Measure ↥d'.G),
    isCharacterOf_of_equiv_externalTensor exists_compactOpenSubgroup_subset
      exists_compactOpenSubgroup_subset hΦ.continuous_mulHom hΦ.isOpenMap_mulHom hadmM hadmC hadm'
      e hθM hf₂ ht₂,
    continuousOn_characterFactor hΦ.continuous_mulHom hθM_cont hf₂
      (fun c hc g hg => hΦ.mul_grpHom_mem_regularSet hc (htsupp_sub hg)) _⟩

/-- **Invariance of `ĵ` on `L.glLie` under adding a central scalar** `s ∈ d.scalarSub`:
`ĵ_𝔠(O₁, s + Z) = ĵ_𝔠(O₁, Z)` for `Z ∈ L.glLieZero` with `s + Z` regular semisimple in `L.glLie`. -/
private theorem jHat_glLie_add_scalar (hΦ : L.IsLeviMap Φ) (ψ : NontrivialAddChar F)
    (t : ↥d'.G) (ht : IsSS F ((t : d'.ambientˣ) : d'.ambient))
    (O₁ : NilOrbit (grpCentralizer L.glPart (1 : d.ambientˣ))
      (lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient)))
    {s Z : d.ambient} (hs : s ∈ d.scalarSub) (hZ : Z ∈ L.glLieZero)
    {Y : d'.ambient} (hY : Y ∈ lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient))
    (hYr : IsRegularSS (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient)) Y)
    (hreg : IsRegularSS L.glLie (s + Z)) :
    jHat (grpCentralizer L.glPart (1 : d.ambientˣ))
        (lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient)) d.bilin ψ O₁ (s + Z) =
      jHat (grpCentralizer L.glPart (1 : d.ambientˣ))
        (lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient)) d.bilin ψ O₁ Z := by
  have hΦY : Φ Y ∈ hΦ.lieMap t := (hΦ.mem_lieMap t).mpr ⟨Y, hY, rfl⟩
  have hΦYr := (isRegularSS_map_iff Φ hΦ.injective _ Y).mpr hYr
  have hreg0 : IsRegularSS L.glLie (0 + Z) :=
    (hΦ.isRegularSS_glLie_add_iff t (zero_mem _) hZ hΦY hΦYr).mpr
      ((hΦ.isRegularSS_glLie_add_iff t hs hZ hΦY hΦYr).mp hreg)
  have h0 := hΦ.jHat_glLie_eq_glLieZero t ψ ht O₁ (zero_mem _) hZ hY hYr hreg0
  rw [zero_add] at h0
  exact (hΦ.jHat_glLie_eq_glLieZero t ψ ht O₁ hs hZ hY hYr hreg).trans h0.symm

/-- Every scalar `(r, s) ∈ d.scalarSub` lifts along `Φ` to a scalar in `d'.scalarSub`. -/
theorem exists_scalarSub_map_eq (hΦ : L.IsLeviMap Φ) {s : d.ambient} (hs : s ∈ d.scalarSub) :
    ∃ s' ∈ d'.scalarSub, Φ s' = s := by
  obtain ⟨a, b, rfl⟩ := d.mem_scalarSub.mp hs
  obtain ⟨r', s', hrs⟩ := hΦ.exists_map_eq_scalar a b
  exact ⟨(algebraMap F _ r', algebraMap F _ s'), d'.mem_scalarSub.mpr ⟨r', s', rfl⟩, hrs⟩

/-- Auxiliary sum collapse for `exists_hasGermExpansion_glPart`: since `g₀ ∈ G̃_reg`, `𝔤̃_{g₀}` has
only the zero nilpotent orbit `O₀`, so the Levi germ sum at `ι(g₀)` reduces to a sum over
`NilOrbit` of `L.glLie`. -/
private theorem finsum_levi_jHat_eq_glPart (hΦ : L.IsLeviMap Φ) (ψ : NontrivialAddChar F)
    {g₀ : ↥d'.G} (hg₀ : g₀ ∈ regularSet d'.G d'.lie)
    (cM : NilOrbit (grpCentralizer L.Mamb (hΦ.grpHom g₀ : d.ambientˣ))
      (lieCentralizer L.lie ((hΦ.grpHom g₀ : d.ambientˣ) : d.ambient)) → ℂ)
    {X s Z : d.ambient} {s' : d'.ambient}
    (hs : s ∈ d.scalarSub) (hZ : Z ∈ L.glLieZero)
    (hs'_lie : s' ∈ lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient))
    (hXsZ : X = s + Z) (hXZΦ : X = Z + Φ s')
    (hXr' : IsRegularSS L.glLie X)
    (hX_Mr : IsRegularSS (lieCentralizer L.lie ((hΦ.grpHom g₀ : d.ambientˣ) : d.ambient)) X) :
    (∑ᶠ O, cM O * jHat (grpCentralizer L.Mamb (hΦ.grpHom g₀ : d.ambientˣ))
        (lieCentralizer L.lie ((hΦ.grpHom g₀ : d.ambientˣ) : d.ambient)) d.bilin ψ O X) =
      ∑ᶠ O₁, cM (hΦ.nilOrbitProd g₀ (O₁, HypVAux.zeroOrbit (F := F) (grpCentralizer d'.G g₀)
          (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)))) *
        jHat (grpCentralizer L.glPart (1 : d.ambientˣ))
          (lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient)) d.bilin ψ O₁ X := by
  have hreg_g₀ : ∀ Y : ↥(lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)),
      IsRegularSS (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)) (Y : d'.ambient) :=
    fun Y => d'.isRegularSS_lieCentralizer_of_mem_regularSet hg₀ Y.property
  have hsub_g₀ : ∀ O₂ : NilOrbit (grpCentralizer d'.G g₀)
      (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)),
      O₂ = HypVAux.zeroOrbit (F := F) (grpCentralizer d'.G g₀)
        (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)) := by
    intro O₂
    induction O₂ using Quotient.inductionOn with | h Y => ?_
    obtain ⟨Y, hY, hn⟩ := Y
    obtain rfl : Y = 0 := eq_zero_of_isSS_of_isNilpotent (hreg_g₀ ⟨Y, hY⟩).1 hn
    rfl
  have hsd_g₀ : ∃ μ, IsSelfDual μ
      (restrictForm (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)) d'.bilin) ψ :=
    ⟨_, isSelfDual_selfDualHaar_of_nondegenerate _
      (GSpinGGP.restrictForm_lieCentralizer_nondegenerate d' g₀ hg₀.1) ψ⟩
  rw [← finsum_comp_equiv (hΦ.nilOrbitProd g₀)]
  let e₁ : NilOrbit (grpCentralizer L.glPart (1 : d.ambientˣ))
      (lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient)) ≃
      NilOrbit (grpCentralizer L.glPart (1 : d.ambientˣ))
        (lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient)) ×
      NilOrbit (grpCentralizer d'.G g₀)
        (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)) :=
    { toFun := fun O₁ => (O₁, HypVAux.zeroOrbit (F := F) (grpCentralizer d'.G g₀)
        (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)))
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, O₂⟩ => Prod.ext rfl (hsub_g₀ O₂).symm }
  rw [← finsum_comp_equiv e₁]
  refine finsum_congr fun O₁ => ?_
  change cM _ * jHat _ _ _ _ (hΦ.nilOrbitProd g₀ (O₁, _)) X = _
  congr 1
  rw [hXZΦ, hΦ.jHat_nilOrbitProd g₀ ψ hg₀.1 O₁ _ hZ hs'_lie (hXZΦ ▸ hX_Mr),
    HypVAux.jHat_zeroOrbit_eq_one _ _ _ ψ hsd_g₀ hreg_g₀ hs'_lie, mul_one, ← hXZΦ, hXsZ]
  exact (hΦ.jHat_glLie_add_scalar ψ g₀ hg₀.1 O₁ hs hZ hs'_lie (hreg_g₀ ⟨s', hs'_lie⟩)
    (hXsZ ▸ hXr')).symm

/-- **Existence of a local germ expansion at `1` on `L.glPart`**: if `θ` is a quasi-character on
`M(F)` satisfying `θ(c · ι g) = θ_C(c) θ'(g)` on regular elements, and `θ'(g₀) ≠ 0` at some
`g₀ ∈ G̃_reg(F)`, then `θ_C` has a local germ expansion at `1` in `L.glPart`. -/
private theorem exists_hasGermExpansion_glPart (hΦ : L.IsLeviMap Φ) (ψ : NontrivialAddChar F)
    {θ : ↥L.Mamb → ℂ} {θC : ↥L.glPart → ℂ} {θ' : ↥d'.G → ℂ}
    (hθ : IsQuasiCharacter L.Mamb L.lie d.bilin ψ θ)
    (hprod : ∀ c ∈ regularSet L.glPart L.glLie, ∀ g ∈ regularSet d'.G d'.lie,
      θ (Subgroup.inclusion L.glPart_le c * hΦ.grpHom g) = θC c * θ' g)
    {g₀ : ↥d'.G} (hg₀ : g₀ ∈ regularSet d'.G d'.lie) (h0 : θ' g₀ ≠ 0) :
    ∃ c, HasGermExpansion L.glPart L.glLie d.bilin ψ θC 1 c := by
  have hyss : IsSS F (((hΦ.grpHom g₀ : ↥L.Mamb) : d.ambientˣ) : d.ambient) :=
    isSS_algHom Φ hg₀.1
  obtain ⟨cM, hcMfin, ωM, hωM, hMexp⟩ := hθ.2 (hΦ.grpHom g₀) hyss
  let cC : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) → ℂ :=
    fun O₁ => (θ' g₀)⁻¹ * cM (hΦ.nilOrbitProd g₀ (O₁, HypVAux.zeroOrbit (F := F)
      (grpCentralizer d'.G g₀) (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient))))
  have hcCfin : cC.support.Finite := by
    have hinj : Function.Injective (fun O₁ => hΦ.nilOrbitProd g₀ (O₁, HypVAux.zeroOrbit (F := F)
        (grpCentralizer d'.G g₀) (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)))) :=
      fun _ _ h => congrArg Prod.fst ((hΦ.nilOrbitProd g₀).injective h)
    exact (hcMfin.preimage hinj.injOn).subset fun O₁ hO₁ h => hO₁ (by simp [cC, h])
  obtain ⟨Ur, hUr, hregC⟩ := exists_nhds_isRegularSS_expA F L.glLie
  refine ⟨cC, hcCfin, ωM ∩ Ur, Filter.inter_mem hωM hUr, fun X hX hXc hXr c hc => ?_⟩
  have hXgl : X ∈ L.glLie := (mem_lieCentralizer.1 hXc).1
  have hXr' : IsRegularSS L.glLie X := by
    simpa only [OneMemClass.coe_one, Units.val_one, lieCentralizer_one] using hXr
  let s : d.ambient := (algebraMap F _ (scalarTrace d.QW X.1),
    algebraMap F _ (scalarTrace d.QV X.2))
  have hs : s ∈ d.scalarSub := d.mem_scalarSub.mpr ⟨_, _, rfl⟩
  let Z : d.ambient := X - s
  have hZ : Z ∈ L.glLieZero := L.sub_scalar_mem_glLieZero hXgl
  have hXsZ : X = s + Z := by simp [Z]
  obtain ⟨s', hs'_scal, hs'_map⟩ := hΦ.exists_scalarSub_map_eq hs
  have hs'_lie : s' ∈ lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient) := by
    obtain ⟨a, b, rfl⟩ := d'.mem_scalarSub.mp hs'_scal
    exact mem_lieCentralizer.mpr ⟨d'.scalar_mem_lie a b, (d'.commute_scalar a b _).eq.symm⟩
  have hXZΦ : X = Z + Φ s' := by rw [hs'_map, add_comm, ← hXsZ]
  have hX_M : X ∈ lieCentralizer L.lie ((hΦ.grpHom g₀ : d.ambientˣ) : d.ambient) :=
    mem_lieCentralizer.mpr ⟨L.glLie_le hXgl, (hΦ.commute_of_mem_glLie hXgl _).eq.symm⟩
  have hΦs' : Φ s' ∈ hΦ.lieMap g₀ := (hΦ.mem_lieMap g₀).mpr ⟨s', hs'_lie, rfl⟩
  have hΦs'r : IsRegularSS (hΦ.lieMap g₀) (Φ s') :=
    (isRegularSS_map_iff Φ hΦ.injective _ s').mpr
      (d'.isRegularSS_lieCentralizer_of_mem_regularSet hg₀ hs'_lie)
  have hX_Mr : IsRegularSS (lieCentralizer L.lie ((hΦ.grpHom g₀ : d.ambientˣ) : d.ambient)) X := by
    rw [hXZΦ]
    exact (hΦ.isRegularSS_glLie_add_iff g₀ hs hZ hΦs' hΦs'r).mp (hXsZ ▸ hXr')
  have hc_val : ((c : d.ambientˣ) : d.ambient) = expA F X := by simpa using hc
  have hcr : c ∈ regularSet L.glPart L.glLie := by
    change IsRegularSS L.glLie ((c : d.ambientˣ) : d.ambient)
    rw [hc_val]; exact hregC X hX.2 hXr'
  have hy_val : (((Subgroup.inclusion L.glPart_le c * hΦ.grpHom g₀ : ↥L.Mamb) : d.ambientˣ) :
      d.ambient) = ((hΦ.grpHom g₀ : d.ambientˣ) : d.ambient) * expA F X := by
    change ((c : d.ambientˣ) : d.ambient) * Φ ((g₀ : d'.ambientˣ) : d'.ambient) =
      Φ ((g₀ : d'.ambientˣ) : d'.ambient) * expA F X
    rw [(hΦ.commute_of_mem_glPart c.property _).eq, hc_val]
  have hval := hMexp X hX.1 hX_M hX_Mr (Subgroup.inclusion L.glPart_le c * hΦ.grpHom g₀) hy_val
  rw [hprod c hcr g₀ hg₀,
    hΦ.finsum_levi_jHat_eq_glPart ψ hg₀ cM hs hZ hs'_lie hXsZ hXZΦ hXr' hX_Mr] at hval
  have hdiv : θC c = (θ' g₀)⁻¹ *
      ∑ᶠ O₁, cM (hΦ.nilOrbitProd g₀ (O₁, HypVAux.zeroOrbit (F := F) (grpCentralizer d'.G g₀)
          (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)))) *
        jHat (grpCentralizer L.glPart (1 : d.ambientˣ))
          (lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient)) d.bilin ψ O₁ X := by
    rw [← hval, mul_comm (θC c), ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  rw [hdiv, mul_finsum]
  refine finsum_congr fun O₁ => ?_
  simp only [cC, mul_assoc, OneMemClass.coe_one, Units.val_one]

/-- **Product germ on the Levi with Rodier's theorem on the `GL`-part** (Thesis Lemma 7.3.1,
Prop. 7.4.1(i); Beuzart-Plessis, Astérisque 418, Prop. 4.8.1(i), p. 103, and proof of
Prop. 11.5.1(i), p. 249): for tempered `σ` on `M(F)` containing tempered `σ'` of `G̃(F)` along
`hΦ.grpHom`, any semisimple `t ∈ G̃(F)`, any regular nilpotent orbit `O₁` of `𝔠`, and any
nilpotent orbit `O₂` of `𝔤̃_t`,
`c_{θ_σ, O₁ + ι O₂}(ι t) = c_{θ_{σ'}, O₂}(t)`. -/
theorem germ_levi_prod_of_isTempered (hΦ : L.IsLeviMap Φ) (ψ : NontrivialAddChar F)
    {σ : UnitaryRep ↥L.Mamb} (hσ : IsTempered σ)
    {σ' : UnitaryRep ↥d'.G} (hσ' : IsTempered σ')
    (T : σ'.H →ₗᵢ[ℂ] σ.H) (hT : ∀ g v, T (σ'.ρ g v) = σ.ρ (hΦ.grpHom g) (T v))
    (t : ↥d'.G) (ht : IsSS F ((t : d'.ambientˣ) : d'.ambient))
    {O₁ : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient))}
    (hO₁ : O₁ ∈ NilReg _ _)
    (O₂ : NilOrbit (grpCentralizer d'.G t)
      (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient))) :
    germ L.Mamb L.lie d.bilin ψ (characterOn σ (regularSet L.Mamb L.lie))
        (hΦ.grpHom t) (hΦ.nilOrbitProd t (O₁, O₂)) =
      germ d'.G d'.lie d'.bilin ψ (charG d' σ') t O₂ := by
  obtain ⟨VC, _, _, ρC, hirrC, hadmC, ⟨e⟩, hmul⟩ :=
    hΦ.characterOn_levi_eq_mul σ σ' hσ.1 hσ'.1 T hT
  obtain ⟨ρ, hρ, ⟨eρ⟩⟩ := hΦ.exists_isTempered_glPart hσ hirrC e
  have hθC_ex := hΦ.exists_isCharacterOf_glPart hσ.1 hσ'.1 hadmC e
  have hprod := hmul hθC_ex
  set θC := ρC.characterOn (regularSet L.glPart L.glLie)
  obtain ⟨hθC_ch, hθC_cont⟩ := Representation.characterOn_spec hθC_ex
  have hθC_ρ : IsCharacterOf ρ θC :=
    (congrFun (isCharacterOf_smoothRep ρ) θC).mp (eρ.symm.isCharacterOf hθC_ch)
  obtain ⟨hirrM, hadmM⟩ := L.smoothRep_isIrreducible_isAdmissible_Mamb hσ.1
  have hθM_qc : IsQuasiCharacter L.Mamb L.lie d.bilin ψ
      (characterOn σ (regularSet L.Mamb L.lie)) := by
    rw [← characterOn_smoothRep]
    exact hc_character_isQuasiCharacter_admissible_levi d L ψ (smoothRep σ) hirrM hadmM
      L.restrictForm_lieCentralizer_nondegenerate
  obtain ⟨g₀, hg₀, hne0⟩ := exists_mem_regularSet_charG_ne_zero d' hσ'.1
  have hC_exp : ∃ c, HasGermExpansion L.glPart L.glLie d.bilin ψ θC 1 c :=
    hΦ.exists_hasGermExpansion_glPart ψ hθM_qc hprod hg₀ hne0
  have h'_exp : ∃ c, HasGermExpansion d'.G d'.lie d'.bilin ψ (charG d' σ') t c := by
    rw [charG_eq_characterOn]
    exact (hc_character_isQuasiCharacter d' ψ σ' hσ').2 t ht
  rw [hΦ.germ_levi_prod ψ t ht hprod hC_exp h'_exp O₁ O₂]
  have hgermC : germ L.glPart L.glLie d.bilin ψ θC 1 O₁ = 1 := by
    simp only [germ, hO₁, hC_exp, ↓reduceIte, ↓reduceDIte]
    exact rodier_germ_one_glPart d ψ L hΦ.nondegenerate_restrictForm_glLie ρ hρ θC hθC_ρ
      hθC_cont hC_exp.choose hC_exp.choose_spec O₁ hO₁
  rw [hgermC, one_mul]

end GGPData.FlagLeviDatum.IsLeviMap

end GSpinGGP
