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

* `IsLeviMap.exists_isTempered_glPart`: `ρ_C` is the smooth representation of an irreducible
  tempered unitary representation `ρ` of `C` (`exists_tempered_subfactor_of_commute_mul`).
* `IsLeviMap.exists_isCharacterOf_glPart`: `ρ_C` admits a character function `θ_C` continuous on
  `C_reg(F)` (`isCharacterOf_of_equiv_externalTensor` + `continuousOn_characterFactor`).
* `IsLeviMap.exists_hasGermExpansion_glPart`: `θ_C` has a local germ expansion at `1`
  (obtained by restricting the expansion of `θ_σ` at `ι(g₀)` for `g₀ ∈ G̃_reg(F)` with
  `θ_{σ'}(g₀) ≠ 0` along `X = Z + Φ s'`, `Z ∈ glLieZero`, `s' ∈ scalarSub`).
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
theorem exists_mem_regularSet_charG_ne_zero (d : GGPData F) {π : UnitaryRep ↥d.G}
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
  have := hadm.1
  have : Nontrivial π.H := hπ.1
  have hdense : Dense (smoothVectors π : Set π.H) := π.dense_smoothVectors fun N hN => by
    obtain ⟨K, hKo, -, hKN⟩ := exists_compactOpenSubgroup_subset N hN
    exact ⟨K, hKo, hKN⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (smoothVectors_ne_bot_of_dense hdense)
  obtain ⟨U, hUo, hUv⟩ := (mem_smoothVectors_iff π).1 hv
  obtain ⟨K, hKo, hKc, hKU⟩ := exists_compactOpenSubgroup_subset (U : Set ↥d.G)
    (hUo.mem_nhds U.one_mem)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have := hadm.2 K hKo hKc
  have htr0 : Representation.traceOf (smoothRep π) (doubleCosetFun K 1) = 0 := by
    rw [← hch_sm.2 _ (doubleCosetFun_mem hKo hKc 1).1]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with g hg
    simp [hg]
  rw [traceOf_doubleCosetFun hadm hKo 1] at htr0
  have hfix_id : (smoothRep π).fixedProj K ∘ₗ smoothRep π 1 ∘ₗ
      (invariants ((smoothRep π).comp K.subtype)).subtype = LinearMap.id := by
    ext ⟨w, hw⟩
    simp only [LinearMap.comp_apply, map_one, one_apply_eq_self, Submodule.coe_subtype,
      LinearMap.id_apply]
    exact congrArg (fun x : ↥(invariants ((smoothRep π).comp K.subtype)) => (x.val : π.H))
      ((smoothRep π).fixedProj_apply_coe K ⟨w, hw⟩)
  have htr_dim : (smoothRep π).fixedTrace K 1 =
      (Module.finrank ℂ ↥(invariants ((smoothRep π).comp K.subtype)) : ℂ) := by
    rw [Representation.fixedTrace, hfix_id, LinearMap.trace_id]
  rw [htr_dim, Nat.cast_eq_zero] at htr0
  have hvK : (⟨v, hv⟩ : ↥(smoothVectors π)) ∈ invariants ((smoothRep π).comp K.subtype) := by
    rw [mem_invariants]; intro k; exact Subtype.ext (hUv k (hKU k.property))
  have hpos : 0 < Module.finrank ℂ ↥(invariants ((smoothRep π).comp K.subtype)) :=
    Module.finrank_pos_iff.2 ⟨⟨⟨⟨v, hv⟩, hvK⟩, 0, fun heq => hv0 (by
      exact congrArg (fun x : ↥(invariants ((smoothRep π).comp K.subtype)) => (x.val : π.H)) heq)⟩⟩
  omega

namespace GGPData.FlagLeviDatum.IsLeviMap

variable {d d' : GGPData F} {L : d.FlagLeviDatum} {Φ : d'.ambient →ₐ[F] d.ambient}

/-- The kernel of `hΦ.mulHom : C × G̃(F) → M(F)` is central in `C × G̃(F)`. -/
theorem ker_mulHom_le_center (hΦ : L.IsLeviMap Φ) :
    ∀ z ∈ hΦ.mulHom.ker, ∀ x : ↥L.glPart × ↥d'.G, z * x = x * z := by
  rintro ⟨c, g⟩ hcg ⟨c', g'⟩
  have h1 : Subgroup.inclusion L.glPart_le c * hΦ.grpHom g = 1 := hcg
  have hcg_val : (c : d.ambientˣ) * (hΦ.grpHom g : d.ambientˣ) = 1 := congrArg Subtype.val h1
  have hc_inv : ((c : d.ambientˣ) : d.ambient) =
      Φ (((g⁻¹ : ↥d'.G) : d'.ambientˣ) : d'.ambient) := by
    have h2 : (c : d.ambientˣ) = (hΦ.grpHom g)⁻¹ := eq_inv_of_mul_eq_one_left hcg_val
    rw [h2]; rfl
  have hg_inv : Φ ((g : d'.ambientˣ) : d'.ambient) =
      (((c⁻¹ : ↥L.glPart) : d.ambientˣ) : d.ambient) := by
    have h2 : (hΦ.grpHom g : d.ambientˣ) = (c : d.ambientˣ)⁻¹ := eq_inv_of_mul_eq_one_right hcg_val
    change ((hΦ.grpHom g : d.ambientˣ) : d.ambient) = _
    rw [h2]; rfl
  refine Prod.ext ?_ ?_
  · apply Subtype.ext; apply Units.ext
    change ((c : d.ambientˣ) : d.ambient) * ((c' : d.ambientˣ) : d.ambient) =
      ((c' : d.ambientˣ) : d.ambient) * ((c : d.ambientˣ) : d.ambient)
    rw [hc_inv]
    exact (hΦ.commute_of_mem_glPart c'.property _).eq.symm
  · apply Subtype.ext; apply Units.ext
    apply hΦ.injective
    change Φ (((g : d'.ambientˣ) : d'.ambient) * ((g' : d'.ambientˣ) : d'.ambient)) =
      Φ (((g' : d'.ambientˣ) : d'.ambient) * ((g : d'.ambientˣ) : d'.ambient))
    rw [map_mul, map_mul, hg_inv]
    exact (hΦ.commute_of_mem_glPart (L.glPart.inv_mem c.property) _).eq

/-- **Tempered unitary model for the `GL`-part factor `ρ_C`** (Thesis §9.3; Beuzart-Plessis,
Astérisque 418, proof of Prop. 11.5.1(i), p. 249): if `σ` is an irreducible tempered unitary
representation of `M(F)` whose smooth pullback along `hΦ.mulHom` is `ρ_C ⊠ (σ')^∞`, then `ρ_C` is
equivalent to `ρ^∞` for an irreducible tempered unitary representation `ρ` of `C = L.glPart`. -/
theorem exists_isTempered_glPart (hΦ : L.IsLeviMap Φ) {σ : UnitaryRep ↥L.Mamb}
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
  have hdenseM : Dense (smoothVectors σ : Set σ.H) := σ.dense_smoothVectors fun N hN => by
    obtain ⟨K, hKo, -, hKN⟩ := exists_compactOpenSubgroup_subset N hN
    exact ⟨K, hKo, hKN⟩
  have hdenseC : Dense (smoothVectors ρ : Set ρ.H) := ρ.dense_smoothVectors fun N hN => by
    obtain ⟨K, hKo, -, hKN⟩ := exists_compactOpenSubgroup_subset N hN
    exact ⟨K, hKo, hKN⟩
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

/-- Topological support of `doubleCosetFun K g₀` is contained in `K · g₀ · K`. -/
private theorem tsupport_doubleCosetFun_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace G] (K : Subgroup G) (hKc : IsCompact (K : Set G)) (g₀ : G)
    {S : Set G} (hS : ∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ * g₀ * k₂ ∈ S) :
    tsupport (doubleCosetFun K g₀) ⊆ S := by
  have hcpt : IsCompact (DoubleCoset.doubleCoset g₀ (K : Set G) K) := by
    have heq : DoubleCoset.doubleCoset g₀ (K : Set G) K =
        ((fun p : G × G => p.1 * g₀ * p.2) '' ((K : Set G) ×ˢ K)) := by
      ext x
      simp only [DoubleCoset.mem_doubleCoset, Set.mem_image, Set.mem_prod, Prod.exists]
      exact ⟨fun ⟨k₁, hk₁, k₂, hk₂, hx⟩ => ⟨k₁, k₂, ⟨hk₁, hk₂⟩, hx.symm⟩,
        fun ⟨k₁, k₂, ⟨hk₁, hk₂⟩, hx⟩ => ⟨k₁, hk₁, k₂, hk₂, hx.symm⟩⟩
    rw [heq]
    exact (hKc.prod hKc).image
      ((_root_.continuous_fst.mul continuous_const).mul _root_.continuous_snd)
  have hsub_dc : Function.support (doubleCosetFun K g₀) ⊆
      DoubleCoset.doubleCoset g₀ (K : Set G) K := by
    intro x hx
    by_contra hnot
    exact hx (by unfold doubleCosetFun; simp only [Pi.smul_apply, Set.indicator_of_notMem hnot,
      smul_zero])
  refine (closure_minimal hsub_dc hcpt.isClosed).trans fun x hx => ?_
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
  exact hS k₁ hk₁ k₂ hk₂

/-- Given a character function `θ` of an admissible smooth representation `π` that is continuous
at `g₀ ∈ U` (`U` open) with `θ g₀ ≠ 0`, there is a test function `f₂` supported in `U` with
`tr π(f₂) ≠ 0`. -/
private theorem exists_testFun_traceOf_ne_zero_general {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (hG : ∀ N ∈ 𝓝 (1 : G), ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧
      (K : Set G) ⊆ N)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
    (hadm : π.IsAdmissible) {θ : G → ℂ} (hθ : π.IsCharacterOf θ)
    {U : Set G} (hUo : IsOpen U) {g₀ : G} (hg₀ : g₀ ∈ U)
    (hθ_cont : ContinuousAt θ g₀) (hne0 : θ g₀ ≠ 0) :
    ∃ f₂ : G → ℂ, f₂ ∈ testFunctions G ∧ Representation.traceOf π f₂ ≠ 0 ∧
      tsupport f₂ ⊆ U := by
  have := hadm.1
  obtain ⟨N₁, hN₁, htr_near⟩ := exists_nhds_norm_fixedTrace_sub_le hadm hθ hθ_cont
    (half_pos (norm_pos_iff.2 hne0))
  have hm_cont : ContinuousAt (fun p : G × G => p.1 * g₀ * p.2) (1, 1) :=
    ((_root_.continuous_fst.mul continuous_const).mul _root_.continuous_snd).continuousAt
  have hN₂_prod : (fun p : G × G => p.1 * g₀ * p.2) ⁻¹' U ∈ 𝓝 ((1 : G), (1 : G)) :=
    hm_cont.preimage_mem_nhds (by simpa using hUo.mem_nhds hg₀)
  rw [nhds_prod_eq] at hN₂_prod
  obtain ⟨N₂, hN₂, N₃, hN₃, hN₂₃⟩ := Filter.mem_prod_iff.1 hN₂_prod
  obtain ⟨K₂, hK₂o, hK₂c, hK₂sub⟩ :=
    hG (N₁ ∩ (N₂ ∩ N₃)) (Filter.inter_mem hN₁ (Filter.inter_mem hN₂ hN₃))
  have : CompactSpace K₂ := isCompact_iff_compactSpace.1 hK₂c
  refine ⟨doubleCosetFun K₂ g₀, (doubleCosetFun_mem hK₂o hK₂c g₀).1, ?_,
    tsupport_doubleCosetFun_subset K₂ hK₂c g₀ fun k₁ hk₁ k₂ hk₂ =>
      hN₂₃ (show (k₁, k₂) ∈ N₂ ×ˢ N₃ from ⟨(hK₂sub hk₁).2.1, (hK₂sub hk₂).2.2⟩)⟩
  rw [traceOf_doubleCosetFun hadm hK₂o g₀]
  intro h0
  have hle := htr_near K₂ hK₂o fun k hk => (hK₂sub hk).1
  rw [h0, zero_sub, norm_neg] at hle
  linarith [norm_pos_iff.2 hne0]

/-- Auxiliary helper: pick a test function `f₂` on `d'.G` supported in `regularSet d'.G d'.lie`
with `tr (σ'^∞)(f₂) ≠ 0`. -/
private theorem exists_testFun_traceOf_ne_zero (d' : GGPData F) {σ' : UnitaryRep ↥d'.G}
    (hσ' : σ'.IsIrreducible) :
    ∃ f₂ : ↥d'.G → ℂ, f₂ ∈ testFunctions ↥d'.G ∧
      Representation.traceOf (smoothRep σ') f₂ ≠ 0 ∧
      tsupport f₂ ⊆ regularSet d'.G d'.lie := by
  have := subgroup_t2Space F d'.ambient d'.G
  have := totallyDisconnectedSpace_subgroup F d'.ambient d'.G
  obtain ⟨-, hadm'⟩ := smoothRep_isIrreducible_isAdmissible d' hσ'
  obtain ⟨hθ'_ch, hθ'_cont⟩ := hc_character_of_isIrreducible d' σ' hσ'
  rw [← charG_eq_characterOn] at hθ'_ch hθ'_cont
  have hθ'_sm : (smoothRep σ').IsCharacterOf (charG d' σ') := by
    rwa [isCharacterOf_smoothRep]
  obtain ⟨g₀, hg₀, hne0⟩ := exists_mem_regularSet_charG_ne_zero d' hσ'
  have hreg'_open : IsOpen (regularSet d'.G d'.lie) := (hc_regularSet_open_conull d').1
  exact exists_testFun_traceOf_ne_zero_general exists_compactOpenSubgroup_subset hadm' hθ'_sm
    hreg'_open hg₀ (hθ'_cont.continuousAt (hreg'_open.mem_nhds hg₀)) hne0

/-- `regularSet L.glPart L.glLie` is open whenever `regularSet d'.G d'.lie` is nonempty. -/
private theorem isOpen_regularSet_glPart (hΦ : L.IsLeviMap Φ)
    {g₀ : ↥d'.G} (hg₀ : g₀ ∈ regularSet d'.G d'.lie) :
    IsOpen (regularSet L.glPart L.glLie) := by
  rw [isOpen_iff_mem_nhds]
  intro c hc
  have hnhds := L.regularSet_Mamb_mem_nhds (hΦ.mul_grpHom_mem_regularSet hc hg₀)
  have hcont : Continuous fun c' : ↥L.glPart =>
      Subgroup.inclusion L.glPart_le c' * hΦ.grpHom g₀ :=
    (continuous_inclusion L.glPart_le).mul continuous_const
  filter_upwards [hcont.continuousAt.preimage_mem_nhds hnhds] with c' h
  exact hΦ.mem_regularSet_glPart_of_mul hg₀.1 h

/-- **Existence of a continuous character function on `L.glPart`**: for `σ` irreducible unitary on
`M(F)` and `σ'` irreducible unitary on `G̃(F)` with `σ^∞ ∘ mulHom ≃ ρ_C ⊠ (σ')^∞`, `ρ_C` admits a
character function `θ_C` continuous on `regularSet L.glPart L.glLie`. -/
theorem exists_isCharacterOf_glPart (hΦ : L.IsLeviMap Φ) {σ : UnitaryRep ↥L.Mamb}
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
  have := totallyDisconnectedSpace_subgroup F d'.ambient d'.G
  obtain ⟨hirrM, hadmM⟩ := L.smoothRep_isIrreducible_isAdmissible_Mamb hσ
  obtain ⟨-, hadm'⟩ := smoothRep_isIrreducible_isAdmissible d' hσ'
  obtain ⟨θM, hθM, hθM_cont⟩ := hc_character_exists_admissible_levi d L (smoothRep σ) hirrM hadmM
  obtain ⟨g₀, hg₀, -⟩ := exists_mem_regularSet_charG_ne_zero d' hσ'
  obtain ⟨f₂, hf₂, ht₂, htsupp_sub⟩ := exists_testFun_traceOf_ne_zero d' hσ'
  have hCreg_open : IsOpen (regularSet L.glPart L.glLie) := hΦ.isOpen_regularSet_glPart hg₀
  refine ⟨fun c => (Representation.traceOf (smoothRep σ') f₂)⁻¹ *
      ∫ g, f₂ g * θM (hΦ.mulHom (c, g)) ∂(Measure.haar : Measure ↥d'.G),
    isCharacterOf_of_equiv_externalTensor exists_compactOpenSubgroup_subset
      exists_compactOpenSubgroup_subset ⟨hΦ.surjective_mulHom, hΦ.continuous_mulHom,
        hΦ.isOpenMap_mulHom⟩ hΦ.ker_mulHom_le_center hadmM hadmC hadm' e hθM hf₂ ht₂,
    continuousOn_characterFactor hΦ.continuous_mulHom hθM_cont hCreg_open hf₂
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
  have hS := hΦ.isIdealSum_levi t
  have hyss : IsSS F ((hΦ.grpHom t : d.ambientˣ) : d.ambient) := isSS_algHom Φ ht
  have hΦY : Φ Y ∈ hΦ.lieMap t := (hΦ.mem_lieMap t).mpr ⟨Y, hY, rfl⟩
  have hΦYr : IsRegularSS (hΦ.lieMap t) (Φ Y) :=
    (isRegularSS_map_iff Φ hΦ.injective _ Y).mpr hYr
  have hss := hΦ.isSS_comp_levi t
  have horth := hΦ.forall_bilin_glLieZero_lieMap t
  have hnd := L.restrictForm_lieCentralizer_nondegenerate (hΦ.grpHom t) hyss
  have hnd₀ := hS.restrictForm_nondegenerate_left horth hnd
  have hopen := L.isOpen_setOf_isRegularSS_lieCentralizer (hΦ.grpHom t) hyss
  have hsurj := L.eventually_conj_eq_orbitMap_lieCentralizer (hΦ.grpHom t) hyss
  have hJ := L.exists_isOrbitMeasure_isJHat (hΦ.grpHom t) hyss ψ
  have hr : IsRegularSS (lieCentralizer L.lie ((hΦ.grpHom t : d.ambientˣ) : d.ambient)) (Z + Φ Y) :=
    (hΦ.isRegularSS_glLie_add_iff t hs hZ hΦY hΦYr).mp hreg
  have hr' : IsRegularSS (lieCentralizer L.lie ((hΦ.grpHom t : d.ambientˣ) : d.ambient))
      (hS.sumEquiv (⟨Z, hZ⟩, ⟨Φ Y, hΦY⟩) : d.ambient) := by rw [hS.coe_sumEquiv_apply]; exact hr
  set O' := L.nilOrbitGLZero.symm (nilOrbitCongr (grpCentralizer_one _) (lieCentralizer_one _) O₁)
    with hO'
  have hμ : ∃ μ, IsOrbitMeasure L.glPart L.glLieZero d.bilin ψ O' μ := by
    have := hS.exists_isOrbitMeasure_left (O₁ := hΦ.nilOrbitGLLevi t O') (hJ _).1
    rwa [nilOrbitGLLevi, isOrbitMeasure_nilOrbitCongrOfConj] at this
  have hj : ∃ j, IsJHat L.glPart L.glLieZero d.bilin ψ O' j := by
    have := hS.exists_isJHat_left horth d.bilin_lie_invariant hnd hsurj hopen
      (V₂ := {W | IsRegularSS _ (hS.sumEquiv (⟨Z, hZ⟩, W) : d.ambient)})
      (hopen.preimage (hS.sumHomeomorph.continuous.comp (Continuous.prodMk_right _)))
      ⟨⟨Φ Y, hΦY⟩, hr'⟩ (fun W hW => ((hS.isRegularSS_sumEquiv_iff hss _).mp hW).2)
      (O₁ := hΦ.nilOrbitGLLevi t O') (hJ _).1 (hJ _).2
    rwa [nilOrbitGLLevi, isJHat_nilOrbitCongrOfConj] at this
  have hOO : (Subtype.val '' nilOrbitSet (nilOrbitCongr (grpCentralizer_one L.glPart)
      (lieCentralizer_one L.glLie) O₁) : Set d.ambient) = Subtype.val '' nilOrbitSet O' := by
    rw [← L.image_nilOrbitSet_nilOrbitGLZero, hO', Equiv.apply_symm_apply]
  have hopenC := hΦ.isOpen_setOf_isRegularSS_glLie t ht hΦY hΦYr
  have hreg0 : IsRegularSS L.glLie (0 + Z) :=
    (hΦ.isRegularSS_glLie_add_iff t (zero_mem _) hZ hΦY hΦYr).mpr hr
  have e1 := jHat_eq_of_central_in ψ L.toSubmodule_glLie_eq L.disjoint_scalarSub_glLieZero
    (fun W hW a _ => d.commute_of_mem_scalarSub hW a) (fun W hW => d.isSS_of_mem_scalarSub hW)
    (fun W hW V hV => L.bilin_scalarSub_glLieZero hW hV) (restrictForm_glLie_nondegenerate hnd₀)
    hnd₀ (fun g hg W hW => L.conj_mem_glLieZero hg hW) (L.isOrbitMeasure_unique_glLie ψ)
    hopenC hOO hμ hj hs hZ hreg
  have e2 := jHat_eq_of_central_in ψ L.toSubmodule_glLie_eq L.disjoint_scalarSub_glLieZero
    (fun W hW a _ => d.commute_of_mem_scalarSub hW a) (fun W hW => d.isSS_of_mem_scalarSub hW)
    (fun W hW V hV => L.bilin_scalarSub_glLieZero hW hV) (restrictForm_glLie_nondegenerate hnd₀)
    hnd₀ (fun g hg W hW => L.conj_mem_glLieZero hg hW) (L.isOrbitMeasure_unique_glLie ψ)
    hopenC hOO hμ hj (zero_mem _) hZ hreg0
  rw [zero_add] at e2
  have h1 := jHat_nilOrbitCongr (grpCentralizer_one L.glPart) (lieCentralizer_one L.glLie)
    d.bilin ψ O₁ (s + Z)
  have h2 := jHat_nilOrbitCongr (grpCentralizer_one L.glPart) (lieCentralizer_one L.glLie)
    d.bilin ψ O₁ Z
  exact h1.symm.trans (e1.trans (e2.symm.trans h2))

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
theorem exists_hasGermExpansion_glPart (hΦ : L.IsLeviMap Φ) (ψ : NontrivialAddChar F)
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
