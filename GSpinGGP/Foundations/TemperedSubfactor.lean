/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.IrreducibleSubrep
import GSpinGGP.Foundations.RegularRestriction
import GSpinGGP.Foundations.DenseSmoothVectors
import GSpinGGP.Foundations.SmoothRepresentations

/-!
# Tempered subfactors from a commuting product decomposition

Generic topological-group and unitary-representation lemmas used to extract an irreducible
tempered admissible factor of a representation of `M = C · ι(H)` (`C` commuting with `ι(H)`),
applied both to the `G̃`-factor of a Levi subgroup (`TraceFormula/Spectral.lean`) and to its
general linear factor (`TraceFormula/LeviGLPartRep.lean`).  Nothing here mentions fields or `GSpin`.

## Main results

* `exists_basis_of_commute_mul_general`: for `M = C · ι(H)` with `C` commuting with `ι(H)`, every
  open subgroup `O ≤ M` contains a compact open `L ⊔ K'.map ι` with `L` compact open in
  `centralizer (range ι)` and `K'` compact open in `H`, and for every compact open `K ≤ H`,
  `L ⊔ K.map ι` is compact open in `M`.
* `exists_tempered_subfactor_of_commute_mul`: if `ι : H →* M` is proper and continuous,
  `M = C · ι(H)`, and `σ` is an irreducible tempered unitary representation of `M` whose smooth
  representation is admissible, then `σ ∘ ι` contains an irreducible tempered admissible unitary
  subrepresentation `ρ` of `H`.
* `exists_smoothRep_projection_of_isometry`: the adjoint of an isometric `H`-intertwiner
  `T : ρ → σ ∘ ι` restricts to a nonzero `H`-intertwining linear map `σ^∞ → ρ^∞`.
* `nonempty_equiv_of_externalTensor_ne_zero_left`: the first-factor twin of
  `nonempty_equiv_of_externalTensor_ne_zero`.
-/

noncomputable section

open Topology
open scoped TensorProduct

namespace GSpinGGP

section CommuteMul

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [SecondCountableTopology H]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M]

/-- **Compact open subgroups `L ⊔ ι(K')` in a commuting product `M = C · ι(H)`.**
Suppose `ι : H →* M` is continuous and every `m ∈ M` factors as `c * ι h` with `c` commuting
with `ι(H)`.  Then for every open subgroup `O ≤ M`, there exist `L ≤ M` commuting with `ι(H)` and
compact open `K' ≤ H` such that `L ⊔ K'.map ι ≤ O`, and for every compact open subgroup `K ≤ H`,
`L ⊔ K.map ι` is compact open in `M`. -/
theorem exists_basis_of_commute_mul_general
    (hH : ∀ U ∈ 𝓝 (1 : H), ∃ K : Subgroup H,
      IsOpen (K : Set H) ∧ IsCompact (K : Set H) ∧ (K : Set H) ⊆ U)
    (hM : ∀ U ∈ 𝓝 (1 : M), ∃ K : Subgroup M,
      IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ (K : Set M) ⊆ U)
    {ι : H →* M} (hιc : Continuous ι)
    (hstr : ∀ m : M, ∃ c : M, ∃ h : H, m = c * ι h ∧ ∀ h', Commute c (ι h'))
    (O : Subgroup M) (hO : IsOpen (O : Set M)) :
    ∃ (L : Subgroup M) (K' : Subgroup H),
      (∀ c ∈ L, ∀ h, Commute c (ι h)) ∧
      IsOpen (K' : Set H) ∧ IsCompact (K' : Set H) ∧
      L ⊔ K'.map ι ≤ O ∧
      ∀ (K : Subgroup H), IsOpen (K : Set H) → IsCompact (K : Set H) →
        IsOpen ((L ⊔ K.map ι : Subgroup M) : Set M) ∧
        IsCompact ((L ⊔ K.map ι : Subgroup M) : Set M) := by
  set C : Subgroup M := Subgroup.centralizer (Set.range ι)
  have hmemC : ∀ c : M, c ∈ C ↔ ∀ h, Commute c (ι h) := fun c => by
    rw [Subgroup.mem_centralizer_iff]
    exact ⟨fun hc h => (hc _ ⟨h, rfl⟩).symm, fun hc _ ⟨h, hh⟩ => hh ▸ (hc h).symm⟩
  have hCc : IsClosed (C : Set M) := Set.isClosed_centralizer (Set.range ι)
  let φ : ↥C × H →* M := MonoidHom.noncommCoprod C.subtype ι fun c h => (hmemC c).1 c.property h
  have hφ : ∀ c h, φ (c, h) = (c : M) * ι h := fun _ _ => rfl
  have hφc : Continuous φ :=
    (continuous_subtypeVal.comp continuous_fst).mul (hιc.comp continuous_snd)
  have hφs : Function.Surjective φ := fun m => by
    obtain ⟨c, h, rfl, hc⟩ := hstr m
    exact ⟨(⟨c, (hmemC c).2 hc⟩, h), rfl⟩
  have : BaireSpace M := BaireSpace.of_t2Space_locallyCompactSpace
  have : LocallyCompactSpace ↥C := hCc.locallyCompactSpace
  have : SecondCountableTopology ↥C := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SigmaCompactSpace ↥C := inferInstance
  have : SigmaCompactSpace H := inferInstance
  have : SigmaCompactSpace (↥C × H) := inferInstance
  have hφo : IsOpenMap φ := φ.isOpenMap_of_sigmaCompact hφs hφc
  obtain ⟨KM, hKMo, hKMc, hKMO⟩ := hM (O : Set M) (hO.mem_nhds O.one_mem)
  obtain ⟨K', hK'o, hK'c, hK'sub⟩ := hH (ι ⁻¹' (KM : Set M))
    ((hKMo.preimage hιc).mem_nhds (by rw [Set.mem_preimage, map_one]; exact KM.one_mem))
  have hmap : ∀ K : Subgroup H, ((KM.comap C.subtype).prod K).map φ = (C ⊓ KM) ⊔ K.map ι := by
    intro K
    apply le_antisymm
    · rintro _ ⟨⟨c, h⟩, ⟨hc, hh⟩, rfl⟩
      rw [hφ]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨c.property, hc⟩)
        (Subgroup.mem_sup_right ⟨h, hh, rfl⟩)
    · refine sup_le (fun m hm => ⟨(⟨m, hm.1⟩, 1), ⟨hm.2, K.one_mem⟩, ?_⟩) ?_
      · rw [hφ, map_one, mul_one]
      · rintro _ ⟨k, hk, rfl⟩
        exact ⟨(1, k), ⟨KM.one_mem, hk⟩, by rw [hφ]; simp⟩
  refine ⟨C ⊓ KM, K', fun c hc => (hmemC c).1 hc.1, hK'o, hK'c,
    sup_le (inf_le_right.trans hKMO) (fun _ ⟨k, hk, hkm⟩ => hKMO (hkm ▸ hK'sub hk)),
    fun K hKo hKc => ?_⟩
  set S : Subgroup (↥C × H) := (KM.comap C.subtype).prod K
  have hSo : IsOpen (S : Set (↥C × H)) := by
    rw [Subgroup.coe_prod]
    exact (hKMo.preimage continuous_subtypeVal).prod hKo
  have hSc : IsCompact (S : Set (↥C × H)) := by
    rw [Subgroup.coe_prod]
    exact (hCc.isClosedEmbedding_subtypeVal.isCompact_preimage hKMc).prod hKc
  rw [← hmap K, Subgroup.coe_map]
  exact ⟨hφo _ hSo, hSc.image hφc⟩

/-- **Irreducible tempered admissible subfactor of a commuting product `M = C · ι(H)`.**
Given a proper continuous homomorphism `ι : H →* M` with `M = C · ι(H)` (`C` commuting with
`ι(H)`), and an irreducible tempered unitary representation `σ` of `M` whose smooth representation
is admissible, there is an irreducible tempered admissible unitary representation `ρ` of `H`
embedding isometrically and `H`-equivariantly into `σ ∘ ι`. -/
theorem exists_tempered_subfactor_of_commute_mul
    {H M : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace M] [BorelSpace M]
    (hH : ∀ U ∈ 𝓝 (1 : H), ∃ K : Subgroup H,
      IsOpen (K : Set H) ∧ IsCompact (K : Set H) ∧ (K : Set H) ⊆ U)
    (hM : ∀ U ∈ 𝓝 (1 : M), ∃ K : Subgroup M,
      IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ (K : Set M) ⊆ U)
    {ι : H →* M} (hιp : IsProperMap ι)
    (hstr : ∀ m : M, ∃ c : M, ∃ h : H, m = c * ι h ∧ ∀ h', Commute c (ι h'))
    {σ : UnitaryRep M} (hσ : IsTempered σ) (hadm : (smoothRep σ).IsAdmissible) :
    ∃ ρ : UnitaryRep H, IsTempered ρ ∧ IsAdmissible ρ ∧
      ∃ T : ρ.H →ₗᵢ[ℂ] σ.H, ∀ h v, T (ρ.ρ h v) = σ.ρ (ι h) (T v) := by
  have hιc : Continuous ι := hιp.continuous
  set π := σ.comap ι hιc
  have hadmU : IsAdmissible σ := fun K hKo hKc => by
    have := hadm.2 K hKo hKc
    exact (invariantsSmoothEquiv σ hKo).finiteDimensional
  have hdense : Dense (smoothVectors σ : Set σ.H) := σ.dense_smoothVectors fun N hN => by
    obtain ⟨K, hKo, -, hKN⟩ := hM N hN
    exact ⟨K, hKo, hKN⟩
  have : Nontrivial σ.H := hσ.1.1
  have hne_sm : smoothVectors σ ≠ ⊥ := fun h => by
    obtain ⟨w, hw⟩ := exists_ne (0 : σ.H)
    have hc := hdense.closure_eq
    rw [h, Submodule.bot_coe, closure_singleton] at hc
    exact hw (Set.eq_univ_iff_forall.1 hc w)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_sm
  obtain ⟨O, hO, hvO⟩ := (mem_smoothVectors_iff σ).1 hv
  obtain ⟨L, K', hLc, hK'o, hK'c, hle, hLK⟩ :=
    exists_basis_of_commute_mul_general hH hM hιc hstr O hO
  -- `σ^L` is closed and `H`-invariant; its `K`-fixed vectors lie in `σ^{L ⊔ ι(K)}` for every `K`.
  have hW₀i : ∀ h, ∀ w ∈ fixedSpace σ L, π.ρ h w ∈ fixedSpace σ L := by
    intro h w hw c hc
    change σ.ρ c (σ.ρ (ι h) w) = σ.ρ (ι h) w
    have heq := congrArg (fun m => σ.ρ m w) (hLc c hc h).eq
    simp only [map_mul] at heq
    change σ.ρ c (σ.ρ (ι h) w) = σ.ρ (ι h) (σ.ρ c w) at heq
    rw [heq, hw c hc]
  have hsub : ∀ K : Subgroup H,
      fixedSpace σ L ⊓ fixedSpace π K ≤ fixedSpace σ (L ⊔ K.map ι) := fun K w hw => by
    refine UnitaryRep.fixedSpace_inf_le_sup σ L (K.map ι) ⟨hw.1, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact hw.2 k hk
  have hfin : ∀ K : Subgroup H, IsOpen (K : Set H) → IsCompact (K : Set H) →
      FiniteDimensional ℂ ↥(fixedSpace σ L ⊓ fixedSpace π K) := fun K hKo hKc => by
    obtain ⟨hopen, hcpt⟩ := hLK K hKo hKc
    have := hadmU _ hopen hcpt
    exact Submodule.finiteDimensional_of_le (hsub K)
  have hne : fixedSpace σ L ⊓ fixedSpace π K' ≠ ⊥ := by
    intro h
    have hvmem : v ∈ fixedSpace σ L ⊓ fixedSpace π K' :=
      ⟨fun c hc => hvO c (hle (Subgroup.mem_sup_left hc)),
        fun k hk => hvO (ι k) (hle (Subgroup.mem_sup_right ⟨k, hk, rfl⟩))⟩
    rw [h, Submodule.mem_bot] at hvmem
    exact hv0 hvmem
  obtain ⟨W, hWc, hWi, hWle, hirr, -⟩ := UnitaryRep.exists_le_isIrreducible_subrep π K'
    (fixedSpace σ L) (UnitaryRep.isClosed_fixedSpace σ L) hW₀i (hfin K' hK'o hK'c) hne
  let ρ := π.subrep W hWc hWi
  obtain ⟨T, hT⟩ := π.exists_isometry_subrep W hWc hWi
  have hreg : WeaklyContainedIn ((leftRegular M).comap ι hιc) (leftRegular H) :=
    weaklyContainedIn_comap_leftRegular ι hιp
  have htemp : IsTempered ρ :=
    ⟨hirr, ((hσ.2.comap ι hιc).trans hreg).of_isometry T hT⟩
  have hρadm : IsAdmissible ρ := fun K hKo hKc => by
    have := hfin K hKo hKc
    let f : ↥(fixedSpace ρ K) →ₗ[ℂ] ↥(fixedSpace σ L ⊓ fixedSpace π K) :=
      { toFun := fun x =>
          ⟨x.val.val, hWle x.val.property, fun k hk => congrArg Subtype.val (x.property k hk)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective f fun x y hxy =>
      Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : ↥(fixedSpace σ L ⊓ fixedSpace π K) → σ.H) hxy))
  exact ⟨ρ, htemp, hρadm, T, hT⟩

end CommuteMul

section SmoothProjection

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M]

/-- **The smooth projection `σ^∞ → ρ^∞`**: the adjoint of an isometric `H`-intertwiner
`T : ρ → σ ∘ ι` restricts to a nonzero `H`-intertwining linear map `σ^∞ → ρ^∞` whenever `σ^∞`
is dense in `σ.H` and `ρ.H` is nontrivial. -/
theorem exists_smoothRep_projection_of_isometry
    {ι : H →* M} (hιc : Continuous ι)
    {σ : UnitaryRep M} (hdense : Dense (smoothVectors σ : Set σ.H))
    {ρ : UnitaryRep H} [Nontrivial ρ.H]
    (T : ρ.H →ₗᵢ[ℂ] σ.H) (hT : ∀ h v, T (ρ.ρ h v) = σ.ρ (ι h) (T v)) :
    ∃ P : ↥(smoothVectors σ) →ₗ[ℂ] ↥(smoothVectors ρ), P ≠ 0 ∧
      ∀ h v, P (smoothRep σ (ι h) v) = smoothRep ρ h (P v) := by
  set A : σ.H →L[ℂ] ρ.H := ContinuousLinearMap.adjoint T.toContinuousLinearMap
  have hA : ∀ x v, inner ℂ (A x) v = inner ℂ x (T v) := fun x v =>
    ContinuousLinearMap.adjoint_inner_left _ v x
  have hAρ : ∀ h x, A (σ.ρ (ι h) x) = ρ.ρ h (A x) := fun h x => by
    refine ext_inner_right ℂ fun v => ?_
    obtain ⟨w, rfl⟩ : ∃ w, ρ.ρ h w = v := ⟨ρ.ρ h⁻¹ v, by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl⟩
    rw [hA, hT]
    exact (σ.isUnitary.inner_map_map _ _ _).trans
      ((hA x w).symm.trans (ρ.isUnitary.inner_map_map _ _ _).symm)
  have hAs : ∀ x ∈ smoothVectors σ, A x ∈ smoothVectors ρ := fun x hx => by
    obtain ⟨U, hU, hUx⟩ := (mem_smoothVectors_iff σ).1 hx
    refine (mem_smoothVectors_iff ρ).2 ⟨U.comap ι, hU.preimage hιc, fun u hu => ?_⟩
    rw [← hAρ, hUx _ hu]
  refine ⟨(A.toLinearMap ∘ₗ (smoothVectors σ).subtype).codRestrict _ fun x => hAs x x.property,
    fun h0 => ?_, fun h v => Subtype.ext (hAρ h v)⟩
  have hA0 : (A : σ.H → ρ.H) = fun _ => 0 := A.continuous.ext_on hdense continuous_const
    fun x hx => congrArg Subtype.val (LinearMap.congr_fun h0 ⟨x, hx⟩)
  obtain ⟨v, hv⟩ := exists_ne (0 : ρ.H)
  refine hv (T.injective ?_)
  rw [map_zero, ← inner_self_eq_zero (𝕜 := ℂ), ← hA, hA0, inner_zero_left]

/-- **First-factor twin of `nonempty_equiv_of_externalTensor_ne_zero`**: an irreducible
representation `σ` of `G₁` receiving a nonzero `G₁`-map from `ρ₁ ⊠ ρ₂` (`ρ₁` irreducible) is
equivalent to `ρ₁`. -/
theorem nonempty_equiv_of_externalTensor_ne_zero_left
    {k G₁ G₂ V V₁ V₂ : Type*} [Field k] [Group G₁] [Group G₂]
    [AddCommGroup V] [Module k V] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k G₁ V₁} {ρ₂ : Representation k G₂ V₂} (hρ₁ : ρ₁.IsIrreducible)
    {σ : Representation k G₁ V} (hσ : σ.IsIrreducible)
    {B : V₁ ⊗[k] V₂ →ₗ[k] V} (hB0 : B ≠ 0)
    (hB : ∀ g x, B (ρ₁.externalTensor ρ₂ (g, 1) x) = σ g (B x)) : Nonempty (ρ₁.Equiv σ) := by
  let C : V₂ ⊗[k] V₁ →ₗ[k] V := B ∘ₗ (TensorProduct.comm k V₂ V₁).toLinearMap
  have hC0 : C ≠ 0 := fun h => hB0 (LinearMap.ext fun x => by
    have := LinearMap.congr_fun h ((TensorProduct.comm k V₁ V₂) x)
    simpa [C] using this)
  refine nonempty_equiv_of_externalTensor_ne_zero (ρ₁ := ρ₂) hρ₁ hσ (B := C) hC0 fun g x => ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v₂ v₁ =>
    have h1 : C (ρ₂.externalTensor ρ₁ (1, g) (v₂ ⊗ₜ v₁)) =
        B (ρ₁.externalTensor ρ₂ (g, 1) (v₁ ⊗ₜ v₂)) := by
      simp [C]
    exact h1.trans (hB g (v₁ ⊗ₜ v₂))

end SmoothProjection

end GSpinGGP
