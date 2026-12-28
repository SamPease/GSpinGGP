/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.DescentJacobianLocal
import GSpinGGP.Foundations.GermRegularCongr
import GSpinGGP.TraceFormula.TxProductCentralizer
import GSpinGGP.TraceFormula.DiagNbhdProduct
import GSpinGGP.TraceFormula.DiagNbhdScalar
import GSpinGGP.TraceFormula.DescentQC
import GSpinGGP.TraceFormula.ScuspBasic

/-!
# Slices of quasi-characters along `centProd (g', t₁, t₂)`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `d' = d.restrictFix x hx`, and
`θ ∈ QC d χ`.  Using the product centralizer decomposition and `ĵ` product formula of
`TraceFormula/TxProductCentralizer.lean`, this file proves that the coordinate slices of `θ` (and
of `(η_x^G)^{1/2} θ`) along `centProd : G'_x × T_x × T_x → G_x` are quasi-characters on each
factor (Beuzart-Plessis, Astérisque 418, §3.2, p. 63, Prop. 4.1.1(iv), (vi), p. 75, and (11.1.1),
p. 234; used on pp. 242 and 250; Waldspurger 2010, Compositio Math. 146, §4.3, p. 1195):

* **Factor central characters**: `GGPData.scalarPairHom`, `CentralCharOn.chiW`,
  `CentralCharOn.chiV`, `CentralCharOn.continuous_chiW`, `CentralCharOn.continuous_chiV`,
  `CentralCharOn.chiW_mul_chiV`, `CentralCharOn.restrictFix_scalarPair`.
* **Domain helpers**: `isInvariantClopen_AG_mul_left`,
  `exists_nhds_isDiagProductDomain_hcent_ambient`,
  `exists_nhds_isDiagProductDomain_hcent_fixedSub`, `eventually_sqrt_descentJac_centProd_eq`.
* **`g'`-slices**: `exists_hasGermExpansion_centProd_fst`, `sliceFst_mem_QC`,
  `sliceFst_mul_sqrt_descentJac_mem_QC` — fixing regular `t₁, t₂ ∈ T_x(F)` with `W'_{tᵢ} = W'_x`,
  the slice `g' ↦ 1_{ω'}(g') · θ(centProd (g', t₁, t₂))` lies in `QC d' χ'` (generalizing
  `descended_mem_QC` from diagonal `Γ(G, H)`-elements to arbitrary regular pairs `(t₁, t₂)`).
* **Descent to `𝔱_x` and weighted `(Y₁, Y₂)`-slices**: `descendTx`,
  `exists_nhds_isLieQuasiCharacter_descendTx`, `IsCentGood`, `IsTxSlot`, `IsSliceWeight`,
  `isSliceWeight_one`, `isSliceWeight_sqrt_descentJac`, `IsTxSlot.exists_hasGermExpansion`,
  `slice_isLieQuasiCharacter` — fixing regular `g' ∈ G'_x(F)` and regular `t₂` (resp. `t₁`) in
  `T_x(F)`, the slices in `Y₁` and `Y₂` (with or without `(η_x^G)^{1/2}`) cut off to a small
  invariant clopen `ω ⊆ 𝔱_x` are Lie quasi-characters on `(txAmb x, lieTx x)` for
  `cliffTraceBilin d.QW`.
* **Central-scalar equivariance**: `exists_nhds_add_algebraMap_mem_iff`, `slice_add_algebraMap`,
  `centProd_txScalar_mul`.
-/

noncomputable section

open CliffordAlgebra Filter Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## 1. Factor central characters `χ_W`, `χ_V` of `χ : CentralCharOn d` -/

section ScalarChar

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-- The central scalar-pair homomorphism `(c₁, c₂) ↦ scalarPair c₁ c₂ ∈ A_G(F)`. -/
def GGPData.scalarPairHom (d : GGPData F) : Fˣ × Fˣ →* ↥d.AG where
  toFun c := ⟨d.scalarPair c.1 c.2, d.scalarPair_mem_AG c.1 c.2⟩
  map_one' := Subtype.ext d.scalarPair_one_one
  map_mul' a b := Subtype.ext (d.scalarPair_mul_scalarPair a.1 a.2 b.1 b.2).symm

namespace CentralCharOn

variable {d : GGPData F}

/-- The `W`-scalar factor `c ↦ χ(scalarPair c 1)` of a central character `χ : CentralCharOn d`. -/
def chiW (χ : CentralCharOn d) : Fˣ →* Circle :=
  (χ.toHom.comp d.scalarPairHom).comp (MonoidHom.inl Fˣ Fˣ)

/-- The `V`-scalar factor `c ↦ χ(scalarPair 1 c)` of a central character `χ : CentralCharOn d`. -/
def chiV (χ : CentralCharOn d) : Fˣ →* Circle :=
  (χ.toHom.comp d.scalarPairHom).comp (MonoidHom.inr Fˣ Fˣ)

theorem chiW_apply (χ : CentralCharOn d) (c : Fˣ) :
    χ.chiW c = χ.toHom ⟨d.scalarPair c 1, d.scalarPair_mem_AG c 1⟩ := rfl

theorem chiV_apply (χ : CentralCharOn d) (c : Fˣ) :
    χ.chiV c = χ.toHom ⟨d.scalarPair 1 c, d.scalarPair_mem_AG 1 c⟩ := rfl

/-- `χ_W` is continuous. -/
theorem continuous_chiW (χ : CentralCharOn d) : Continuous χ.chiW :=
  χ.continuous.comp
    ((d.continuous_scalarPair.subtype_mk _).comp (continuous_id.prodMk continuous_const))

/-- `χ_V` is continuous. -/
theorem continuous_chiV (χ : CentralCharOn d) : Continuous χ.chiV :=
  χ.continuous.comp
    ((d.continuous_scalarPair.subtype_mk _).comp (continuous_const.prodMk continuous_id))

/-- `χ_W(c) · χ_V(c) = 1`, since `(c, c) = diag(c) ∈ A_{G,H}(F)` and `χ` is trivial on
`A_{G,H}(F)`. -/
theorem chiW_mul_chiV (χ : CentralCharOn d) (c : Fˣ) : χ.chiW c * χ.chiV c = 1 := by
  change χ.toHom (d.scalarPairHom (c, 1)) * χ.toHom (d.scalarPairHom (1, c)) = 1
  rw [← map_mul, ← map_mul]
  exact χ.trivial_AGH _ ⟨c, by simp [d.diag_scalarGSpin]⟩

/-- On scalar pairs `(c₁, c₂) ∈ A_{G'_x}(F)`, the restricted central character `χ'` evaluates as
`χ'(c₁, c₂) = χ_W(c₁) · χ_V(c₂)`. -/
theorem restrictFix_scalarPair {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    (χ : CentralCharOn d) (c₁ c₂ : Fˣ) :
    (χ.restrictFix hx hW' hV').toHom
        ⟨(d.restrictFix x hx).scalarPair c₁ c₂, (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ =
      χ.chiW c₁ * χ.chiV c₂ := by
  rw [CentralCharOn.restrictFix_apply]
  change χ.toHom _ = χ.toHom (d.scalarPairHom (c₁, 1)) * χ.toHom (d.scalarPairHom (1, c₂))
  rw [← map_mul, ← map_mul]
  congr 1
  refine Subtype.ext ?_
  simpa [GGPData.scalarPairHom] using d.fixEmbed_scalarPair hx c₁ c₂

end CentralCharOn

end ScalarChar

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

set_option quotPrecheck false in
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

local notation "j" => CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)

/-! ## 2. Domain helpers: `A_{G'_x} · Ω'`, `hcent`/`fixedSub`/`η_x^G` -/

/-- For any product good domain `(Ω', Ω'')`, `A_{G'_x} · Ω'` is an invariant clopen set of `G'_x`
(`isInvariantClopen_AG_mul`). -/
theorem isInvariantClopen_AG_mul_left {M : Set ↥d.G} {M' : Set ↥(d').G}
    {M'' : Set ↥(d.torusOf x)} {Ω' : Set ↥(d').G} {Ω'' : Set ↥(d.torusOf x)}
    (hP : d.IsDiagProductDomain hx M M' M'' Ω' Ω'') :
    IsInvariantClopen (d') (((d').AG : Set ↥(d').G) * Ω') := by
  obtain ⟨K, -, hK, hKconj⟩ := hP.exists_isCompact_left
  exact (d').isInvariantClopen_AG_mul hP.isOpen_left hP.isClosed_left hP.conj_mem_left hK
    fun g hg => let ⟨s, k, hk, heq⟩ := hKconj g hg; ⟨s, k, hk, heq⟩

/-- On any product good domain inside suitable neighbourhoods `M ∋ diag x`, `M'' ∋ x`, every
`t ∈ Ω''` satisfies `W'_t = W'_x`, and for `g' ∈ A_{G'_x} · Ω'` (off hyperbolic planes) and
`t₁, t₂ ∈ Ω''`, every element of the algebra `C(W) × C(V)` commuting with
`y = centProd (g', t₁, t₂)` commutes with `diag x`, and `η_x^G(y) ≠ 0`.

Non-archimedean through `IsDiagProductDomain`.  Real counterpart: the same inclusion of
centralizers for `y` in a small `G`-good neighbourhood of `diag x` (Beuzart-Plessis,
Astérisque 418, §3.2, p. 63); the ingredient `exists_isOpen_centralizer_le` holds over any
local field. -/
theorem exists_nhds_isDiagProductDomain_hcent_ambient
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d').QW) (hV' : ¬ IsHypPlane (d').QV) :
    ∃ M ∈ 𝓝 (d.diag x), ∃ M'' ∈ 𝓝 (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)),
      ∀ (M' : Set ↥(d').G) (Ω' : Set ↥(d').G) (Ω'' : Set ↥(d.torusOf x)),
        d.IsDiagProductDomain hx M M' M'' Ω' Ω'' →
        (∀ t ∈ Ω'', fixedSub (t : ↥(GSpin d.QW)) = fixedSub x) ∧
        ∀ g' ∈ ((d').AG : Set ↥(d').G) * Ω', ∀ t₁ ∈ Ω'', ∀ t₂ ∈ Ω'',
          (∀ Z : d.ambient,
            Commute Z (((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) →
            Commute Z (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient)) ∧
          descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
            ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) ≠ 0 := by
  have hdx := isSS_diag_of_isSS d hxss
  obtain ⟨S, hSo, hxS, -, -, hS⟩ := exists_isOpen_centralizer_le (𝕜 := F) hdx
  obtain ⟨V, hV, hVfix⟩ := d.exists_nhds_fixedSub_eq hxss
  set M : Set ↥d.G := (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient)) ⁻¹' S
  set M'' : Set ↥(d.torusOf x) := Subtype.val ⁻¹' V
  have hM : M ∈ 𝓝 (d.diag x) :=
    (Units.continuous_val.comp continuous_subtypeVal).continuousAt.preimage_mem_nhds
      (hSo.mem_nhds hxS)
  have hM'' : M'' ∈ 𝓝 (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)) :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds hV
  refine ⟨M, hM, M'', hM'', fun M' Ω' Ω'' hP => ⟨fun t ht => ?_, ?_⟩⟩
  · -- Step 1: `fixedSub t = fixedSub x` on `Ω''` via conjugation into `M''`
    obtain ⟨s, hst⟩ := hP.small_right t ht
    exact d.fixedSub_eq_of_conj_torusOf (hVfix _ hst (s * t * s⁻¹).property)
  · -- Step 2: factor out `a ∈ A_{G'_x}` as a central scalar pair `(c₁, c₂)`
    rintro _ ⟨a, ha, g₀', hg₀', rfl⟩ t₁ ht₁ t₂ ht₂
    obtain ⟨c₁, c₂, hac⟩ := (d').exists_eq_scalarPair_of_mem_AG hW' hV' ha
    set y₀ : ↥d.G := d.centProd hx (g₀', (t₁, t₂))
    have hy₀ : y₀ ∈ d.centProdSet hx Ω' Ω'' := ⟨(g₀', (t₁, t₂)), ⟨hg₀', ht₁, ht₂⟩, rfl⟩
    have hy_eq : d.centProd hx (a * g₀', (t₁, t₂)) = d.scalarPair c₁ c₂ * y₀ := by
      have h1 : (a * g₀', (t₁, t₂)) = (a, (1, 1)) * (g₀', (t₁, t₂)) := by ext <;> simp
      rw [h1, map_mul]
      change d.fixEmbed hx a * d.torusPairHom 1 * y₀ = d.scalarPair c₁ c₂ * y₀
      rw [map_one, mul_one, hac, d.fixEmbed_scalarPair hx c₁ c₂]
    have hzc : ∀ w : d.ambient,
        ((d.scalarPair c₁ c₂ : ↥d.G) : d.ambientˣ) * w =
          w * ((d.scalarPair c₁ c₂ : ↥d.G) : d.ambientˣ) := fun w => d.scalarPair_commute c₁ c₂ w
    refine ⟨fun Z hZ => ?_, ?_⟩
    · -- Step 3: conjugate `y₀` into `S` by some `k ∈ G_x`
      have hZy₀ : Commute Z ((y₀ : d.ambientˣ) : d.ambient) := by
        have h : Commute Z ((((d.scalarPair c₁ c₂)⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) :=
          (show Commute Z ((d.scalarPair c₁ c₂ : d.ambientˣ) : d.ambient) from
            (hzc Z).symm).units_inv_right
        have := h.mul_right hZ
        rwa [← Units.val_mul, ← Subgroup.coe_mul, hy_eq, inv_mul_cancel_left] at this
      obtain ⟨k, hkx, hkyM⟩ := hP.small y₀ hy₀
      have hky : Commute (k * y₀ * k⁻¹) (d.diag x) :=
        ((show Commute k (d.diag x) from hkx).mul_left (hP.isGoodDomain.commute y₀ hy₀)).mul_left
          (show Commute k (d.diag x) from hkx).inv_left
      let c := conjAd F (k : d.ambientˣ)
      have hZk : Commute (c Z) (c ((y₀ : d.ambientˣ) : d.ambient)) := hZy₀.map c
      have hkdx : c (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) =
          (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) :=
        (Units.mul_inv_eq_iff_eq_mul _).2
          (congrArg (fun u : ↥d.G => ((u : d.ambientˣ) : d.ambient)) hkx)
      have h := hS _ hkyM (congrArg (fun u : ↥d.G => ((u : d.ambientˣ) : d.ambient)) hky.eq) _ hZk
      rw [← hkdx] at h
      simpa using h.map c.symm
    · rw [hy_eq, Subgroup.coe_mul, descentJac_central_mul d.lie hzc]
      exact hP.isGoodDomain.descentJac_ne_zero y₀ hy₀

/-- `G_{centProd q} ⊆ G_x`. -/
def IsCentGood (q : ↥(d').G × (↥(d.torusOf x) × ↥(d.torusOf x))) : Prop :=
  ∀ g : ↥d.G, g * d.centProd hx q = d.centProd hx q * g → g * d.diag x = d.diag x * g

omit [IsUltrametricDist F] in
/-- `G_{centProd q} ⊆ G_x` from the same inclusion for centralizers in `C(W) × C(V)`. -/
theorem isCentGood_of_commute {q : ↥(d').G × (↥(d.torusOf x) × ↥(d.torusOf x))}
    (h : ∀ Z : d.ambient, Commute Z (((d.centProd hx q : ↥d.G) : d.ambientˣ) : d.ambient) →
      Commute Z (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient)) : d.IsCentGood hx q :=
  fun _ hg => Subtype.ext (Units.ext (h _
    (congrArg (fun u : ↥d.G => ((u : d.ambientˣ) : d.ambient)) hg)).eq)

/-- `exists_nhds_isDiagProductDomain_hcent_ambient` for elements of `G(F)`:
`G_{centProd (g', t₁, t₂)} ⊆ G_x`. -/
theorem exists_nhds_isDiagProductDomain_hcent_fixedSub
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d').QW) (hV' : ¬ IsHypPlane (d').QV) :
    ∃ M ∈ 𝓝 (d.diag x), ∃ M'' ∈ 𝓝 (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)),
      ∀ (M' : Set ↥(d').G) (Ω' : Set ↥(d').G) (Ω'' : Set ↥(d.torusOf x)),
        d.IsDiagProductDomain hx M M' M'' Ω' Ω'' →
        (∀ t ∈ Ω'', fixedSub (t : ↥(GSpin d.QW)) = fixedSub x) ∧
        ∀ g' ∈ ((d').AG : Set ↥(d').G) * Ω', ∀ t₁ ∈ Ω'', ∀ t₂ ∈ Ω'',
          (∀ g : ↥d.G,
            g * d.centProd hx (g', (t₁, t₂)) = d.centProd hx (g', (t₁, t₂)) * g →
            g * d.diag x = d.diag x * g) ∧
          descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
            ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) ≠ 0 := by
  obtain ⟨M, hM, M'', hM'', h⟩ :=
    d.exists_nhds_isDiagProductDomain_hcent_ambient hx hxss hW' hV'
  refine ⟨M, hM, M'', hM'', fun M' Ω' Ω'' hP => ⟨(h M' Ω' Ω'' hP).1, fun g' hg' t₁ ht₁ t₂ ht₂ =>
    ⟨d.isCentGood_of_commute hx ((h M' Ω' Ω'' hP).2 g' hg' t₁ ht₁ t₂ ht₂).1,
      ((h M' Ω' Ω'' hP).2 g' hg' t₁ ht₁ t₂ ht₂).2⟩⟩⟩

/-- At any `p = (g', t₁, t₂)` where `η_x^G(centProd p) ≠ 0`, `q ↦ √(η_x^G(centProd q))` is locally
constant at `p`. -/
theorem eventually_sqrt_descentJac_centProd_eq
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (p : ↥(d').G × (↥(d.torusOf x) × ↥(d.torusOf x)))
    (hη : descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
      ((d.centProd hx p : ↥d.G) : d.ambientˣ) ≠ 0) :
    ∀ᶠ q in 𝓝 p,
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
        ((d.centProd hx q : ↥d.G) : d.ambientˣ)) : ℂ) =
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
        ((d.centProd hx p : ↥d.G) : d.ambientˣ)) : ℂ) := by
  have hmem : ∀ q, d.centProd hx q ∈ Subgroup.centralizer {d.diag x} := fun q => by
    rw [← d.range_centProd hx hxss]; exact ⟨q, rfl⟩
  let f : ↥(d').G × (↥(d.torusOf x) × ↥(d.torusOf x)) →
      ↥(Subgroup.centralizer ({d.diag x} : Set ↥d.G)) := fun q => ⟨d.centProd hx q, hmem q⟩
  have hf : Continuous f := (d.continuous_centProd hx).subtype_mk _
  have hev := eventually_descentJac_eq_of_ne_zero d.lie
    (fun g hg X hX => d.conj_mem_lie ⟨g, hg⟩ hX) (y := f p) hη
  filter_upwards [hf.continuousAt.eventually hev] with q hq
  exact congrArg (fun r : ℝ => (Real.sqrt r : ℂ)) hq

/-! ## 3. Shared germ-expansion pullback and slices in the `g'` variable (`QC d' χ'`) -/

omit [IsUltrametricDist F] in
/-- `cliffTraceBilin d.QW X N = 0` for commuting `X` and nilpotent `N`. -/
private theorem cliffTraceBilin_eq_zero_of_commute_of_isNilpotent {X N : CliffordAlgebra d.QW}
    (hc : Commute X N) (hn : IsNilpotent N) : cliffTraceBilin d.QW X N = 0 :=
  cliffTrace_eq_zero_of_isNilpotent d.QW (hc.isNilpotent_mul_left hn)

/-- For a regular factor `(H, 𝔥)` with nondegenerate form killing commuting nilpotents and open
regular semisimple locus: `Nil(H, 𝔥)` is a subsingleton `{0}`, `0` is regular semisimple, and
`ĵ(0, 0) = 1`. -/
private theorem regular_factor_zeroOrbit {A : Type*} [Ring A] [Algebra F A]
    [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
    {H : Subgroup Aˣ} {𝔥 : LieSubalgebra F A} {b : LinearMap.BilinForm F A}
    (ψ : NontrivialAddChar F) (hnd : (restrictForm 𝔥 b).Nondegenerate)
    (hbnil : ∀ X N : A, Commute X N → IsNilpotent N → b X N = 0)
    (hab : IsLieAbelian ↥𝔥) (hopen : IsOpen {Z : ↥𝔥 | IsRegularSS 𝔥 (Z : A)}) :
    Subsingleton (NilOrbit H 𝔥) ∧ IsRegularSS 𝔥 0 ∧
      jHat H 𝔥 b ψ (HypVAux.zeroOrbit H 𝔥) 0 = 1 := by
  have hr0 := isRegularSS_zero_of_isLieAbelian hab
  exact ⟨subsingleton_nilOrbit_of_isLieAbelian hnd hbnil hab, hr0,
    jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen H 𝔥 b ψ hnd hopen (zero_mem _) hr0⟩

/-- Pull back a local germ expansion of `θ` at semisimple `y ∈ G(F)` along a linear map
`ι : A₁ →ₗ[F] d.ambient` and nilpotent-orbit bijection `E`. -/
private theorem hasGermExpansion_pullback {A₁ : Type*} [Ring A₁] [Algebra F A₁]
    [TopologicalSpace A₁] [Module.Finite F A₁] [IsModuleTopology F A₁]
    {G₁ : Subgroup A₁ˣ} {𝔤₁ : LieSubalgebra F A₁} {b₁ : LinearMap.BilinForm F A₁}
    (ψ : NontrivialAddChar F) {θ : ↥d.G → ℂ} {y : ↥d.G}
    (hyss : IsSS F ((y : d.ambientˣ) : d.ambient))
    (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ)
    {h₁ : ↥G₁} (f : ↥G₁ → ℂ) (ι : A₁ →ₗ[F] d.ambient)
    (E : NilOrbit (grpCentralizer G₁ (h₁ : A₁ˣ)) (lieCentralizer 𝔤₁ ((h₁ : A₁ˣ) : A₁)) ≃
      NilOrbit (grpCentralizer d.G (y : d.ambientˣ))
        (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)))
    (hι_mem : ∀ {Z}, Z ∈ lieCentralizer 𝔤₁ ((h₁ : A₁ˣ) : A₁) →
      ι Z ∈ lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient))
    (hι_reg : ∀ {Z}, Z ∈ lieCentralizer 𝔤₁ ((h₁ : A₁ˣ) : A₁) →
      IsRegularSS (lieCentralizer 𝔤₁ ((h₁ : A₁ˣ) : A₁)) Z →
      IsRegularSS (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)) (ι Z))
    (hι_jHat : ∀ O {Z}, Z ∈ lieCentralizer 𝔤₁ ((h₁ : A₁ˣ) : A₁) →
      IsRegularSS (lieCentralizer 𝔤₁ ((h₁ : A₁ˣ) : A₁)) Z →
      jHat (grpCentralizer d.G (y : d.ambientˣ))
        (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)) d.bilin ψ (E O) (ι Z) =
      jHat (grpCentralizer G₁ (h₁ : A₁ˣ)) (lieCentralizer 𝔤₁ ((h₁ : A₁ˣ) : A₁)) b₁ ψ O Z)
    (hι_exp : ∀ᶠ Z in 𝓝 (0 : A₁), ∀ u : ↥G₁, ((u : A₁ˣ) : A₁) = ((h₁ : A₁ˣ) : A₁) * expA F Z →
      ∃ z : ↥d.G, f u = θ z ∧
        ((z : d.ambientˣ) : d.ambient) = ((y : d.ambientˣ) : d.ambient) * expA F (ι Z)) :
    ∃ c, HasGermExpansion G₁ 𝔤₁ b₁ ψ f h₁ c := by
  obtain ⟨c, hcfin, ω, hω, hexp⟩ := hθ.2 y hyss
  have hιc : Continuous ι := IsModuleTopology.continuous_of_linearMap ι
  have hω_pre : ι ⁻¹' ω ∈ 𝓝 (0 : A₁) :=
    hιc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hω)
  refine ⟨c ∘ E, hcfin.preimage E.injective.injOn, _, inter_mem hω_pre hι_exp,
    fun Z hZω hZc hZr u hu => ?_⟩
  obtain ⟨z, hfu, hz⟩ := hZω.2 u hu
  rw [hfu, hexp (ι Z) hZω.1 (hι_mem hZc) (hι_reg hZc hZr) z hz, ← finsum_comp_equiv E]
  exact finsum_congr fun O => congrArg (c (E O) * ·) (hι_jHat O hZc hZr)

/-- **Local expansion of a `g'`-slice**: for a quasi-character `θ` of `G(F)`, regular
`t₁, t₂ ∈ T_x(F)` with `W'_{tᵢ} = W'_x`, an open `ω' ∋ h'` in `G'_x(F)` with `h'` semisimple and
`G_{centProd (h', t₁, t₂)} ⊆ G_x`, the slice `g' ↦ 1_{ω'}(g') · θ(centProd (g', t₁, t₂))` admits a
local germ expansion at `h'`. -/
theorem exists_hasGermExpansion_centProd_fst (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {θ : ↥d.G → ℂ} (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ)
    {ω' : Set ↥(d').G} (hω' : IsOpen ω') (h' : ↥(d').G) (hh'ω : h' ∈ ω')
    (hss : IsSS F ((h' : (d').ambientˣ) : (d').ambient))
    {t₁ t₂ : ↥(d.torusOf x)}
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ : d.txAmbEquiv x t₁ ∈ regularSet (d.txAmb x) (d.lieTx x))
    (ht₂ : d.txAmbEquiv x t₂ ∈ regularSet (d.txAmb x) (d.lieTx x))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (h', (t₁, t₂)) = d.centProd hx (h', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    ∃ c, HasGermExpansion (d').G (d').lie (d').bilin ψ
      (ω'.indicator fun g' => θ (d.centProd hx (g', (t₁, t₂)))) h' c := by
  have hgood : d.IsGoodCentProd hx h' t₁ t₂ := ⟨hxss, hss, hf₁, hf₂, ht₁.1, ht₂.1, hcent⟩
  have ⟨hsub₁, hreg0₁, hj1⟩ := regular_factor_zeroOrbit (H := d.txH t₁) (𝔥 := d.txT t₁)
    (b := cliffTraceBilin d.QW) ψ
    (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t₁ ht₁.1)
    (fun _ _ hc hn => d.cliffTraceBilin_eq_zero_of_commute_of_isNilpotent hc hn) ht₁.2
    hgood.isOpen_txT.1
  have ⟨hsub₂, hreg0₂, hj2⟩ := regular_factor_zeroOrbit (H := d.txH t₂) (𝔥 := d.txT t₂)
    (b := cliffTraceBilin d.QW) ψ
    (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t₂ ht₂.1)
    (fun _ _ hc hn => d.cliffTraceBilin_eq_zero_of_commute_of_isNilpotent hc hn) ht₂.2
    hgood.isOpen_txT.2
  let E₀ := nilOrbitCentProd hgood
  let E : NilOrbit (grpCentralizer (d').G (h' : (d').ambientˣ))
      (lieCentralizer (d').lie ((h' : (d').ambientˣ) : (d').ambient)) ≃
      NilOrbit (d.cpG hx h' t₁ t₂)
        (lieCentralizer d.lie (((d.centProd hx (h', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) :=
    { toFun := fun O' => E₀ (O', (HypVAux.zeroOrbit _ _, HypVAux.zeroOrbit _ _))
      invFun := fun O => (E₀.symm O).1
      left_inv := fun _ => by simp
      right_inv := fun O => by
        have h1 : (E₀.symm O).2.1 = HypVAux.zeroOrbit _ _ := Subsingleton.elim _ _
        have h2 : (E₀.symm O).2.2 = HypVAux.zeroOrbit _ _ := Subsingleton.elim _ _
        change E₀ ((E₀.symm O).1, (HypVAux.zeroOrbit _ _, HypVAux.zeroOrbit _ _)) = O
        rw [← h1, ← h2]; exact E₀.apply_symm_apply O }
  have hY'0 : ∀ Y' : (d').ambient, Φ Y' + ((0 : CliffordAlgebra d.QW), j 0) = Φ Y' := fun Y' => by
    rw [map_zero]; exact add_zero _
  refine d.hasGermExpansion_pullback ψ (d.isSS_centProd hx h' t₁ t₂ hss ht₁.1 ht₂.1) hθ
    (ω'.indicator fun g' => θ (d.centProd hx (g', (t₁, t₂)))) (Φ).toLinearMap E
    (fun {Y'} hY' => hgood.outer.le₁ ((d.mem_lieMapFixAmb hx h').mpr ⟨Y', hY', rfl⟩))
    (fun {Y'} hY' hY'r => by
      change IsRegularSS _ (Φ Y')
      rw [← hY'0 Y', isRegularSS_centProd_add_iff hgood hY' (zero_mem _) (zero_mem _)]
      exact ⟨hY'r, hreg0₁, hreg0₂⟩)
    (fun O' {Y'} hY' hY'r => by
      have hp := jHat_centProd_product hgood ψ O' (HypVAux.zeroOrbit _ _) (HypVAux.zeroOrbit _ _)
        hY' hY'r (zero_mem _) hreg0₁ (zero_mem _) hreg0₂
      rw [hY'0 Y'] at hp
      simpa [cpG, hj1, hj2, E, E₀] using hp) ?_
  have hexpΦ : ∀ Z, Φ (expA F Z) = expA F (Φ Z) :=
    map_expA_of_algHom_injective (Φ) (d.fixAmb_injective hx)
  filter_upwards [eventually_mem_of_isOpen_mul_expA (F := F) hω' hh'ω] with Y' hY'ω g' hg'
  refine ⟨d.centProd hx (g', (t₁, t₂)), Set.indicator_of_mem (hY'ω g' hg') _, ?_⟩
  change Φ ((g' : (d').ambientˣ) : (d').ambient) *
      (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) =
    Φ ((h' : (d').ambientˣ) : (d').ambient) *
      (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) * expA F (Φ Y')
  rw [hg', map_mul, ← hexpΦ Y', mul_assoc, mul_assoc,
    (d.commute_torusPairHom_fixAmb hx t₁ t₂ (expA F Y')).eq]

/-- **`g'`-slices lie in `QC d' χ'`**: a one-variable form of semisimple descent of
quasi-characters (Beuzart-Plessis, Astérisque 418, Prop. 4.1.1(vi), p. 75), for the decomposition
`G_x = G'_x × G''_x` used on pp. 242 and 250.  As in `descended_mem_QC`, which this generalizes to
arbitrary regular pairs `(t₁, t₂)` in `T_x(F)`, the factor `(η_x^G)^{1/2}` of `θ_{x, Ω_x}` is
omitted; `sliceFst_mul_sqrt_descentJac_mem_QC` is the version with it.  Precisely, for
`θ ∈ QC d χ`, regular `t₁, t₂ ∈ T_x(F)` with `W'_{tᵢ} = W'_x`, and an invariant clopen
`ω' ⊆ G'_x(F)` on which `G_{centProd (g', t₁, t₂)} ⊆ G_x`, the slice
`g' ↦ 1_{ω'}(g') · θ(centProd (g', t₁, t₂))` lies in `QC d' (χ.restrictFix hx hW' hV')`. -/
theorem sliceFst_mem_QC
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d').QW) (hV' : ¬ IsHypPlane (d').QV)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω' : Set ↥(d').G} (hω' : IsInvariantClopen (d') ω')
    {t₁ t₂ : ↥(d.torusOf x)}
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ : d.txAmbEquiv x t₁ ∈ regularSet (d.txAmb x) (d.lieTx x))
    (ht₂ : d.txAmbEquiv x t₂ ∈ regularSet (d.txAmb x) (d.lieTx x))
    (hcent : ∀ g' ∈ ω', ∀ g : ↥d.G,
      g * d.centProd hx (g', (t₁, t₂)) = d.centProd hx (g', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    (ω'.indicator fun g' => θ (d.centProd hx (g', (t₁, t₂)))) ∈
      QC (d') (χ.restrictFix hx hW' hV') := by
  obtain ⟨hωo, hωc, hωconj, hωA⟩ := hω'
  have hreg : ∀ g' ∈ ω', g' ∈ regularSet (d').G (d').lie →
      d.centProd hx (g', (t₁, t₂)) ∈ regularSet d.G d.lie := fun g' hg' hr =>
    d.isRegularSS_centProd hx hxss hf₁ hf₂ (hcent g' hg') hr ht₁ ht₂
  refine ⟨fun ψ => ⟨fun k y hy => ?_, fun h' hss => ?_⟩, fun a g hg => ?_⟩
  · by_cases hyω : y ∈ ω'
    · rw [Set.indicator_of_mem (hωconj k y hyω), Set.indicator_of_mem hyω]
      have e : d.centProd hx (k * y * k⁻¹, (t₁, t₂)) =
          d.centProd hx (k, (1, 1)) * d.centProd hx (y, (t₁, t₂)) *
            (d.centProd hx (k, (1, 1)))⁻¹ := by
        rw [← map_inv, ← map_mul, ← map_mul]; congr 1; ext <;> simp
      rw [e]
      exact (hθ.1 ψ).1 _ _ (hreg y hyω hy)
    · have hn : k * y * k⁻¹ ∉ ω' := fun h => hyω (by
        have := hωconj k⁻¹ _ h
        rwa [inv_inv, show k⁻¹ * (k * y * k⁻¹) * k = y by group] at this)
      rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hyω]
  · by_cases hh : h' ∈ ω'
    · exact d.exists_hasGermExpansion_centProd_fst hx ψ hxss (hθ.1 ψ) hωo h' hh hss hf₁ hf₂
        ht₁ ht₂ (hcent h' hh)
    · exact ⟨0, hasGermExpansion_zero_of_notMem_isClosed hωc
        (fun _ hg => Set.indicator_of_notMem hg _) hh⟩
  · by_cases hgω : g ∈ ω'
    · rw [Set.indicator_of_mem (hωA a g hgω), Set.indicator_of_mem hgω, centProd_apply,
        centProd_apply]
      exact mul_fixEmbed_of_mem_QC d hx hW' hV' hθ (d.torusPairHom (t₁, t₂)) a g (hreg g hgω hg)
    · have hn : (a : ↥(d').G) * g ∉ ω' := fun h => hgω (by
        have := hωA a⁻¹ _ h
        rwa [Subgroup.coe_inv, inv_mul_cancel_left] at this)
      rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hgω, mul_zero]

/-- **`g'`-slices of `(η_x^G)^{1/2} θ` lie in `QC d' χ'`**: `sliceFst_mem_QC` multiplied by the
locally constant, `G'_x`-conjugation-invariant and `A_{G'_x}`-invariant factor
`g' ↦ √(η_x^G(centProd (g', t₁, t₂)))` (nonzero on `ω'`). -/
theorem sliceFst_mul_sqrt_descentJac_mem_QC
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d').QW) (hV' : ¬ IsHypPlane (d').QV)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω' : Set ↥(d').G} (hω' : IsInvariantClopen (d') ω')
    {t₁ t₂ : ↥(d.torusOf x)}
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ : d.txAmbEquiv x t₁ ∈ regularSet (d.txAmb x) (d.lieTx x))
    (ht₂ : d.txAmbEquiv x t₂ ∈ regularSet (d.txAmb x) (d.lieTx x))
    (hcent : ∀ g' ∈ ω', ∀ g : ↥d.G,
      g * d.centProd hx (g', (t₁, t₂)) = d.centProd hx (g', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    (hη : ∀ g' ∈ ω', descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
      ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) ≠ 0) :
    (ω'.indicator fun g' =>
        (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
          ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) : ℂ) *
        θ (d.centProd hx (g', (t₁, t₂)))) ∈
      QC (d') (χ.restrictFix hx hW' hV') := by
  have hbase := d.sliceFst_mem_QC hx hxss hW' hV' hθ hω' hf₁ hf₂ ht₁ ht₂ hcent
  set κ : ↥(d').G → ℂ := ω'.indicator fun g' =>
    (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
      ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) : ℂ)
  have hfun : (ω'.indicator fun g' =>
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
        ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) : ℂ) *
      θ (d.centProd hx (g', (t₁, t₂)))) =
      fun g' => κ g' * (ω'.indicator fun g' => θ (d.centProd hx (g', (t₁, t₂)))) g' := by
    funext g'; by_cases hg : g' ∈ ω' <;> simp [κ, hg]
  have hκ_lc : IsLocallyConstant κ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g'
    by_cases hg : g' ∈ ω'
    · have hcont : Continuous (fun z : ↥(d').G => (z, (t₁, t₂))) :=
        continuous_id.prodMk continuous_const
      have hev := hcont.continuousAt.eventually
        (d.eventually_sqrt_descentJac_centProd_eq hx hxss (g', (t₁, t₂)) (hη g' hg))
      filter_upwards [hω'.1.mem_nhds hg, hev] with z hz hzeq
      simp only [κ, Set.indicator_of_mem hz, Set.indicator_of_mem hg]; exact hzeq
    · filter_upwards [hω'.2.1.isOpen_compl.mem_nhds hg] with z hz
      simp only [κ, Set.indicator_of_notMem hz, Set.indicator_of_notMem hg]
  have hκ_conj : ∀ k g' : ↥(d').G, κ (k * g' * k⁻¹) = κ g' := by
    intro k g'
    by_cases hg : g' ∈ ω'
    · have hkg : k * g' * k⁻¹ ∈ ω' := hω'.2.2.1 k g' hg
      simp only [κ, Set.indicator_of_mem hg, Set.indicator_of_mem hkg]
      have e : d.centProd hx (k * g' * k⁻¹, (t₁, t₂)) =
          d.centProd hx (k, (1, 1)) * d.centProd hx (g', (t₁, t₂)) *
            (d.centProd hx (k, (1, 1)))⁻¹ := by
        rw [← map_inv, ← map_mul, ← map_mul]; congr 1; ext <;> simp
      rw [e, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        descentJac_conj d.lie (fun X hX => d.conj_mem_lie _ hX)
          (fun X hX => d.conj_mem_lie (d.centProd hx (k, (1, 1)))⁻¹ hX)
          (d.commute_centProd_diag hx hxss (k, (1, 1)))]
    · have hkg : k * g' * k⁻¹ ∉ ω' := mt (hω'.conj_mem_iff k g').1 hg
      simp only [κ, Set.indicator_of_notMem hg, Set.indicator_of_notMem hkg]
  have hκ_AG : ∀ (a : ↥(d').AG) (g' : ↥(d').G), κ ((a : ↥(d').G) * g') = κ g' := by
    intro a g'
    by_cases hg : g' ∈ ω'
    · have hag : (a : ↥(d').G) * g' ∈ ω' := hω'.2.2.2 a g' hg
      simp only [κ, Set.indicator_of_mem hg, Set.indicator_of_mem hag]
      obtain ⟨c₁, c₂, hac⟩ := (d').exists_eq_scalarPair_of_mem_AG hW' hV' a.property
      have e : d.centProd hx ((a : ↥(d').G) * g', (t₁, t₂)) =
          d.scalarPair c₁ c₂ * d.centProd hx (g', (t₁, t₂)) := by
        rw [centProd_apply, centProd_apply, map_mul, mul_assoc, hac,
          d.fixEmbed_scalarPair hx c₁ c₂]
      rw [e, Subgroup.coe_mul, descentJac_central_mul d.lie (d.scalarPair_commute c₁ c₂)]
    · have hag : (a : ↥(d').G) * g' ∉ ω' := mt (hω'.AG_mul_mem_iff a g').1 hg
      simp only [κ, Set.indicator_of_notMem hg, Set.indicator_of_notMem hag]
  rw [hfun]
  refine ⟨fun ψ => isQuasiCharacter_mul_of_isLocallyConstant (d') ψ hκ_lc hκ_conj (hbase.1 ψ),
    fun a g' hg' => ?_⟩
  dsimp only
  rw [hκ_AG a g', hbase.2 a g' hg']
  ring

/-! ## 4. Descent to `𝔱_x` -/

/-- **Descent of a function on `T_x(F)` to `𝔱_x`** near `x` (Waldspurger 2010, §4.3, p. 1195; the
`T_x`-instance of `expDescend`): `Y ↦ f (x e^Y)` for `Y ∈ ω` (when `x e^Y ∈ T_x(F)`), `0`
otherwise.  No Jacobian factor is missing: `x` is central in `T_x`, so `η_x^{T_x} = 1`.  The factor
`(η_x^G)^{1/2}` belongs to `G` and is put into `f` via `isSliceWeight_sqrt_descentJac`. -/
def descendTx (x : ↥(GSpin d.QW)) (ω : Set (CliffordAlgebra d.QW))
    (f : ↥(d.torusOf x) → ℂ) : ↥(d.lieTx x) → ℂ :=
  expDescend (d.txAmb x) (d.lieTx x) ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ω
    (f ∘ (d.txAmbEquiv x).symm)

theorem descendTx_eq {ω : Set (CliffordAlgebra d.QW)} (f : ↥(d.torusOf x) → ℂ)
    {Y : ↥(d.lieTx x)} (hY : (Y : CliffordAlgebra d.QW) ∈ ω) {t : ↥(d.torusOf x)}
    (ht : d.IsTxExp x t Y) : d.descendTx x ω f Y = f t :=
  (expDescend_eq _ hY (g := d.txAmbEquiv x t) ht).trans (by simp)

theorem descendTx_of_notMem {ω : Set (CliffordAlgebra d.QW)} (f : ↥(d.torusOf x) → ℂ)
    {Y : ↥(d.lieTx x)} (hY : (Y : CliffordAlgebra d.QW) ∉ ω) :
    d.descendTx x ω f Y = 0 :=
  expDescend_of_notMem _ hY

/-- **Descent of a function on `T_x(F)` to a Lie quasi-character on `𝔱_x`** (Waldspurger 2010,
§4.3, p. 1195; specialized from `exists_nhds_isLieQuasiCharacter_expDescend`). -/
theorem exists_nhds_isLieQuasiCharacter_descendTx
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ ω : Set (CliffordAlgebra d.QW),
      d.IsTxNbhd x ω₀ ω →
      ∀ (ψ : NontrivialAddChar F) (f : ↥(d.torusOf x) → ℂ),
        (∀ (s t : ↥(d.torusOf x)) (Y : ↥(d.lieTx x)), (Y : CliffordAlgebra d.QW) ∈ ω →
          d.IsTxExp x t Y → d.txAmbEquiv x t ∈ regularSet (d.txAmb x) (d.lieTx x) →
          f (s * t * s⁻¹) = f t) →
        (∀ (t : ↥(d.torusOf x)) (Y : ↥(d.lieTx x)), (Y : CliffordAlgebra d.QW) ∈ ω →
          d.IsTxExp x t Y → IsSS F (d.txU t : CliffordAlgebra d.QW) →
          ∃ c, HasGermExpansion (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
            (f ∘ (d.txAmbEquiv x).symm) (d.txAmbEquiv x t) c) →
        IsLieQuasiCharacter (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
          (d.descendTx x ω f) := by
  obtain ⟨ω₀, hω₀, h⟩ := exists_nhds_isLieQuasiCharacter_expDescend (𝔤 := d.lieTx x)
    (⟨x, d.self_mem_torusOf x, rfl⟩ : (x : (CliffordAlgebra d.QW)ˣ) ∈ d.txAmb x) hxss
    (by rintro _ ⟨u, hu, rfl⟩ X hX; exact conj_mem_lieTx ⟨u, hu⟩ hX)
    (d.eventually_expA_mem_torusOf.mono fun _ hY hYl =>
      (hY hYl).elim fun t ht => ⟨d.txAmbEquiv x t, ht⟩)
    d.txAmb_eq_grpCentralizer d.lieTx_eq_lieCentralizer
  refine ⟨ω₀, hω₀, fun ω hω ψ f hf hgerm => ?_⟩
  unfold descendTx
  refine h ω hω.isOpen hω.isClosed (by rintro _ ⟨u, hu, rfl⟩; exact hω.conj_mem ⟨u, hu⟩)
    (fun X hX => let ⟨s, hs⟩ := hω.small X hX; ⟨_, (d.txAmbEquiv x s).property, hs⟩)
    _ ψ _ (fun g y X hX hy hyr => ?_) (fun y X hX hy hys => ?_)
  · obtain ⟨s, rfl⟩ := (d.txAmbEquiv x).surjective g
    obtain ⟨t, rfl⟩ := (d.txAmbEquiv x).surjective y
    simpa using hf s t X hX hy hyr
  · obtain ⟨t, rfl⟩ := (d.txAmbEquiv x).surjective y
    exact hgerm t X hX hy hys

/-! ## 5. Unified weighted slices in the `(Y₁, Y₂)` variables and central-scalar equivariance -/

/-- The two `T_x`-slice embeddings `t ↦ (g', (t, t₂))` and `t ↦ (g', (t₁, t))` with regular
frozen coordinates. -/
inductive IsTxSlot :
    (↥(d.torusOf x) → ↥(d').G × (↥(d.torusOf x) × ↥(d.torusOf x))) → Prop
  | fst {g' : ↥(d').G} (hg' : g' ∈ regularSet (d').G (d').lie) {t₂ : ↥(d.torusOf x)}
      (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
      (ht₂ : d.txAmbEquiv x t₂ ∈ regularSet (d.txAmb x) (d.lieTx x)) :
      IsTxSlot fun t => (g', (t, t₂))
  | snd {g' : ↥(d').G} (hg' : g' ∈ regularSet (d').G (d').lie) {t₁ : ↥(d.torusOf x)}
      (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
      (ht₁ : d.txAmbEquiv x t₁ ∈ regularSet (d.txAmb x) (d.lieTx x)) :
      IsTxSlot fun t => (g', (t₁, t))

/-- A weight on `G(F)`: invariant under conjugation by `centProd` and under central scalar pairs,
and locally constant along `centProd` on `Ω`. -/
structure IsSliceWeight (κ : ↥d.G → ℂ)
    (Ω : Set (↥(d').G × (↥(d.torusOf x) × ↥(d.torusOf x)))) : Prop where
  conj : ∀ q y, κ (d.centProd hx q * y * (d.centProd hx q)⁻¹) = κ y
  central : ∀ c₁ c₂ y, κ (d.scalarPair c₁ c₂ * y) = κ y
  loc : ∀ q ∈ Ω, ∀ᶠ q' in 𝓝 q, κ (d.centProd hx q') = κ (d.centProd hx q)

variable {d hx}

omit [IsUltrametricDist F] in
/-- The trivial weight `1`. -/
theorem isSliceWeight_one : d.IsSliceWeight hx (fun _ => 1) Set.univ :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => .of_forall fun _ => rfl⟩

/-- The Jacobian weight `y ↦ (η_x^G(y))^{1/2}` on the nonvanishing locus. -/
theorem isSliceWeight_sqrt_descentJac
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    d.IsSliceWeight hx (fun y => (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
        (y : d.ambientˣ)) : ℂ))
      {q | descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
        ((d.centProd hx q : ↥d.G) : d.ambientˣ) ≠ 0} where
  conj q y := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [descentJac_conj d.lie (fun X hX => d.conj_mem_lie _ hX)
      (fun X hX => d.conj_mem_lie (d.centProd hx q)⁻¹ hX) (d.commute_centProd_diag hx hxss q)]
  central c₁ c₂ y := by
    simp only [Subgroup.coe_mul, descentJac_central_mul d.lie (d.scalarPair_commute c₁ c₂)]
  loc q hq := d.eventually_sqrt_descentJac_centProd_eq hx hxss q hq

namespace IsTxSlot

variable {p : ↥(d.torusOf x) → ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))}

omit [IsUltrametricDist F] in
theorem continuous (hp : d.IsTxSlot hx p) : Continuous p := by
  cases hp with
  | fst => exact continuous_const.prodMk (continuous_id.prodMk continuous_const)
  | snd => exact continuous_const.prodMk (continuous_const.prodMk continuous_id)

omit [IsUltrametricDist F] in
private theorem exists_conj (hp : d.IsTxSlot hx p) (s : ↥(d.torusOf x)) : ∃ q, ∀ t,
    d.centProd hx (p (s * t * s⁻¹)) =
      d.centProd hx q * d.centProd hx (p t) * (d.centProd hx q)⁻¹ := by
  cases hp with
  | fst =>
    exact ⟨(1, (s, 1)), fun t => by rw [← map_inv, ← map_mul, ← map_mul]; congr 1; ext <;> simp⟩
  | snd =>
    exact ⟨(1, (1, s)), fun t => by rw [← map_inv, ← map_mul, ← map_mul]; congr 1; ext <;> simp⟩

private theorem mem_regularSet (hp : d.IsTxSlot hx p)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) {t : ↥(d.torusOf x)}
    (hf : fixedSub (t : ↥(GSpin d.QW)) = fixedSub x) (hc : d.IsCentGood hx (p t))
    (ht : d.txAmbEquiv x t ∈ regularSet (d.txAmb x) (d.lieTx x)) :
    d.centProd hx (p t) ∈ regularSet d.G d.lie := by
  cases hp with
  | fst hg' hf₂ ht₂ => exact d.isRegularSS_centProd hx hxss hf hf₂ hc hg' ht ht₂
  | snd hg' hf₁ ht₁ => exact d.isRegularSS_centProd hx hxss hf₁ hf hc hg' ht₁ ht

/-- Local germ expansion on `(txAmb x, lieTx x, cliffTraceBilin d.QW)` of either `T_x`-slice
`t ↦ θ(centProd (p t))` at semisimple `t`. -/
theorem exists_hasGermExpansion (hp : d.IsTxSlot hx p)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (ψ : NontrivialAddChar F)
    {θ : ↥d.G → ℂ} (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ) {t₀ : ↥(d.torusOf x)}
    (hf : fixedSub (t₀ : ↥(GSpin d.QW)) = fixedSub x) (hc : d.IsCentGood hx (p t₀))
    (hts : IsSS F (d.txU t₀ : CliffordAlgebra d.QW)) :
    ∃ c, HasGermExpansion (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
      ((fun t => θ (d.centProd hx (p t))) ∘ (d.txAmbEquiv x).symm) (d.txAmbEquiv x t₀) c := by
  cases hp with
  | fst hg' hf₂ ht₂ =>
    rename_i g' t₂
    have hgood : d.IsGoodCentProd hx g' t₀ t₂ := ⟨hxss, hg'.1, hf, hf₂, hts, ht₂.1, hc⟩
    have ⟨hsub', hreg0', hj0'⟩ := regular_factor_zeroOrbit
      (H := grpCentralizer (d').G (g' : (d').ambientˣ))
      (𝔥 := lieCentralizer (d').lie ((g' : (d').ambientˣ) : (d').ambient)) (b := (d').bilin) ψ
      (restrictForm_lieCentralizer_nondegenerate (d') g' hg'.1)
      (fun _ _ hc hn => bilin_eq_zero_of_commute_of_isNilpotent (d') hc hn) hg'.2
      (isOpen_setOf_isRegularSS_lieCentralizer (d') g' hg'.1)
    have ⟨hsub₂, hreg0₂, hj0₂⟩ := regular_factor_zeroOrbit (H := d.txH t₂) (𝔥 := d.txT t₂)
      (b := cliffTraceBilin d.QW) ψ
      (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t₂ ht₂.1)
      (fun _ _ hc hn => d.cliffTraceBilin_eq_zero_of_commute_of_isNilpotent hc hn) ht₂.2
      hgood.isOpen_txT.2
    let E₀ := nilOrbitCentProd hgood
    let E : NilOrbit (d.txH t₀) (d.txT t₀) ≃
        NilOrbit (d.cpG hx g' t₀ t₂)
          (lieCentralizer d.lie (((d.centProd hx (g', (t₀, t₂)) : ↥d.G) : d.ambientˣ) :
            d.ambient)) :=
      { toFun := fun O₁ => E₀ (HypVAux.zeroOrbit _ _, (O₁, HypVAux.zeroOrbit _ _))
        invFun := fun O => (E₀.symm O).2.1
        left_inv := fun _ => by simp
        right_inv := fun O => by
          have h0 : (E₀.symm O).1 = HypVAux.zeroOrbit _ _ := Subsingleton.elim _ _
          have h2 : (E₀.symm O).2.2 = HypVAux.zeroOrbit _ _ := Subsingleton.elim _ _
          change E₀ (HypVAux.zeroOrbit _ _, ((E₀.symm O).2.1, HypVAux.zeroOrbit _ _)) = O
          rw [← h0, ← h2]; exact E₀.apply_symm_apply O }
    let e : CliffordAlgebra d.QW →ₙₐ[F] d.ambient := NonUnitalAlgHom.inl F _ _
    have hι_eq : ∀ Z : CliffordAlgebra d.QW, Φ (0 : (d').ambient) + (Z, j 0) = e Z := fun Z => by
      simp [e, map_zero]
    refine d.hasGermExpansion_pullback ψ (d.isSS_centProd hx g' t₀ t₂ hg'.1 hts ht₂.1) hθ _
      (e : CliffordAlgebra d.QW →ₗ[F] d.ambient) E
      (fun {Z} hZ => ?_)
      (fun {Z} hZ hZr => by
        change IsRegularSS _ (e Z)
        rw [← hι_eq Z, isRegularSS_centProd_add_iff hgood (zero_mem _) hZ (zero_mem _)]
        exact ⟨hreg0', hZr, hreg0₂⟩)
      (fun O {Z} hZ hZr => by
        have hp := jHat_centProd_product hgood ψ (HypVAux.zeroOrbit _ _) O (HypVAux.zeroOrbit _ _)
          (zero_mem _) hreg0' hZ hZr (zero_mem _) hreg0₂
        rw [hι_eq Z, hj0', hj0₂, one_mul, mul_one] at hp
        exact hp) ?_
    · refine mem_lieCentralizer.mpr ⟨⟨(mem_lieTx.mp (mem_lieCentralizer.mp hZ).1).1, zero_mem _⟩,
        ?_⟩
      rw [centProd_apply, Subgroup.coe_mul, Units.val_mul]
      have hΦ1 := congrArg Prod.fst (d.commute_lieTx_fixAmb hx (mem_lieCentralizer.mp hZ).1
        (zero_mem _) ((g' : (d').ambientˣ) : (d').ambient)).symm.eq
      simp only [Prod.fst_mul] at hΦ1
      have hZcomm : (d.txU t₀ : CliffordAlgebra d.QW) * Z =
          Z * (d.txU t₀ : CliffordAlgebra d.QW) := (mem_lieCentralizer.mp hZ).2
      refine Prod.ext ?_ (by simp [e])
      change (Φ ((g' : (d').ambientˣ) : (d').ambient)).1 * (d.txU t₀ : CliffordAlgebra d.QW) * Z =
        Z * ((Φ ((g' : (d').ambientˣ) : (d').ambient)).1 * (d.txU t₀ : CliffordAlgebra d.QW))
      rw [mul_assoc, hZcomm, ← mul_assoc, hΦ1, mul_assoc]
    · filter_upwards [eventually_expA_nonUnital e] with Z hZ u hu
      set t : ↥(d.torusOf x) := (d.txAmbEquiv x).symm u
      have ht : (d.txU t : CliffordAlgebra d.QW) = (d.txU t₀ : CliffordAlgebra d.QW) * expA F Z :=
        (congrArg (fun k : ↥(d.txAmb x) => ((k : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
          ((d.txAmbEquiv x).apply_symm_apply u)).trans hu
      refine ⟨d.centProd hx (g', (t, t₂)), rfl, ?_⟩
      have hexpZ : expA F (e Z) = (expA F Z, (1 : CliffordAlgebra d.QV)) :=
        hZ.trans (Prod.ext (by simp [unitalExt, e]) (by simp [unitalExt, e]))
      change (((d.centProd hx (g', (t, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) =
        (((d.centProd hx (g', (t₀, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) * expA F (e Z)
      rw [centProd_apply, centProd_apply, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_mul,
        Units.val_mul, hexpZ]
      refine Prod.ext ?_ (by simp only [Prod.snd_mul, mul_one]; rfl)
      change (Φ ((g' : (d').ambientˣ) : (d').ambient)).1 * (d.txU t : CliffordAlgebra d.QW) =
        (Φ ((g' : (d').ambientˣ) : (d').ambient)).1 * (d.txU t₀ : CliffordAlgebra d.QW) * expA F Z
      rw [ht, mul_assoc]
  | snd hg' hf₁ ht₁ =>
    rename_i g' t₁
    have hgood : d.IsGoodCentProd hx g' t₁ t₀ := ⟨hxss, hg'.1, hf₁, hf, ht₁.1, hts, hc⟩
    have ⟨hsub', hreg0', hj0'⟩ := regular_factor_zeroOrbit
      (H := grpCentralizer (d').G (g' : (d').ambientˣ))
      (𝔥 := lieCentralizer (d').lie ((g' : (d').ambientˣ) : (d').ambient)) (b := (d').bilin) ψ
      (restrictForm_lieCentralizer_nondegenerate (d') g' hg'.1)
      (fun _ _ hc hn => bilin_eq_zero_of_commute_of_isNilpotent (d') hc hn) hg'.2
      (isOpen_setOf_isRegularSS_lieCentralizer (d') g' hg'.1)
    have ⟨hsub₁, hreg0₁, hj0₁⟩ := regular_factor_zeroOrbit (H := d.txH t₁) (𝔥 := d.txT t₁)
      (b := cliffTraceBilin d.QW) ψ
      (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t₁ ht₁.1)
      (fun _ _ hc hn => d.cliffTraceBilin_eq_zero_of_commute_of_isNilpotent hc hn) ht₁.2
      hgood.isOpen_txT.1
    let E₀ := nilOrbitCentProd hgood
    let E : NilOrbit (d.txH t₀) (d.txT t₀) ≃
        NilOrbit (d.cpG hx g' t₁ t₀)
          (lieCentralizer d.lie (((d.centProd hx (g', (t₁, t₀)) : ↥d.G) : d.ambientˣ) :
            d.ambient)) :=
      { toFun := fun O₂ => E₀ (HypVAux.zeroOrbit _ _, (HypVAux.zeroOrbit _ _, O₂))
        invFun := fun O => (E₀.symm O).2.2
        left_inv := fun _ => by simp
        right_inv := fun O => by
          have h0 : (E₀.symm O).1 = HypVAux.zeroOrbit _ _ := Subsingleton.elim _ _
          have h1 : (E₀.symm O).2.1 = HypVAux.zeroOrbit _ _ := Subsingleton.elim _ _
          change E₀ (HypVAux.zeroOrbit _ _, (HypVAux.zeroOrbit _ _, (E₀.symm O).2.2)) = O
          rw [← h0, ← h1]; exact E₀.apply_symm_apply O }
    let e : CliffordAlgebra d.QW →ₙₐ[F] d.ambient :=
      (NonUnitalAlgHom.inr F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)).comp
        (j : CliffordAlgebra d.QW →ₙₐ[F] CliffordAlgebra d.QV)
    have hι_eq : ∀ Z : CliffordAlgebra d.QW, Φ (0 : (d').ambient) + (0, j Z) = e Z := fun Z => by
      simp [e, map_zero]
    refine d.hasGermExpansion_pullback ψ (d.isSS_centProd hx g' t₁ t₀ hg'.1 ht₁.1 hts) hθ _
      (e : CliffordAlgebra d.QW →ₗ[F] d.ambient) E
      (fun {Z} hZ => ?_)
      (fun {Z} hZ hZr => by
        change IsRegularSS _ (e Z)
        rw [← hι_eq Z, isRegularSS_centProd_add_iff hgood (zero_mem _) (zero_mem _) hZ]
        exact ⟨hreg0', hreg0₁, hZr⟩)
      (fun O {Z} hZ hZr => by
        have hp := jHat_centProd_product hgood ψ (HypVAux.zeroOrbit _ _) (HypVAux.zeroOrbit _ _) O
          (zero_mem _) hreg0' (zero_mem _) hreg0₁ hZ hZr
        rw [hι_eq Z, hj0', hj0₁, one_mul, one_mul] at hp
        exact hp) ?_
    · refine mem_lieCentralizer.mpr ⟨⟨zero_mem _, map_mem_gspin_of_isNondeg _ d.nondeg
        (mem_lieTx.mp (mem_lieCentralizer.mp hZ).1).1⟩, ?_⟩
      rw [centProd_apply, Subgroup.coe_mul, Units.val_mul]
      have hΦ2 := congrArg Prod.snd (d.commute_lieTx_fixAmb hx (zero_mem _)
        (mem_lieCentralizer.mp hZ).1 ((g' : (d').ambientˣ) : (d').ambient)).symm.eq
      simp only [Prod.snd_mul] at hΦ2
      have hZcomm : (d.txU t₀ : CliffordAlgebra d.QW) * Z =
          Z * (d.txU t₀ : CliffordAlgebra d.QW) := (mem_lieCentralizer.mp hZ).2
      refine Prod.ext (by simp [e]) ?_
      change (Φ ((g' : (d').ambientˣ) : (d').ambient)).2 * j (d.txU t₀ : CliffordAlgebra d.QW) *
          j Z =
        j Z * ((Φ ((g' : (d').ambientˣ) : (d').ambient)).2 * j (d.txU t₀ : CliffordAlgebra d.QW))
      have hjZ : j (d.txU t₀ : CliffordAlgebra d.QW) * j Z =
          j Z * j (d.txU t₀ : CliffordAlgebra d.QW) := by
        rw [← map_mul, ← map_mul, hZcomm]
      rw [mul_assoc, hjZ, ← mul_assoc, hΦ2, mul_assoc]
    · filter_upwards [eventually_expA_nonUnital e] with Z hZ u hu
      set t : ↥(d.torusOf x) := (d.txAmbEquiv x).symm u
      have ht : (d.txU t : CliffordAlgebra d.QW) = (d.txU t₀ : CliffordAlgebra d.QW) * expA F Z :=
        (congrArg (fun k : ↥(d.txAmb x) => ((k : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
          ((d.txAmbEquiv x).apply_symm_apply u)).trans hu
      refine ⟨d.centProd hx (g', (t₁, t)), rfl, ?_⟩
      have hexpZ : expA F (e Z) = ((1 : CliffordAlgebra d.QW), j (expA F Z)) :=
        hZ.trans (Prod.ext (by simp [unitalExt, e]) (by simp [unitalExt, e]))
      change (((d.centProd hx (g', (t₁, t)) : ↥d.G) : d.ambientˣ) : d.ambient) =
        (((d.centProd hx (g', (t₁, t₀)) : ↥d.G) : d.ambientˣ) : d.ambient) * expA F (e Z)
      rw [centProd_apply, centProd_apply, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_mul,
        Units.val_mul, hexpZ]
      refine Prod.ext (by simp only [Prod.fst_mul, mul_one]; rfl) ?_
      change (Φ ((g' : (d').ambientˣ) : (d').ambient)).2 * j (d.txU t : CliffordAlgebra d.QW) =
        (Φ ((g' : (d').ambientˣ) : (d').ambient)).2 * j (d.txU t₀ : CliffordAlgebra d.QW) *
          j (expA F Z)
      rw [ht, map_mul, mul_assoc]

end IsTxSlot

omit [IsUltrametricDist F] in
private theorem continuous_txAmbEquiv_symm : Continuous (d.txAmbEquiv x).symm := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff, Topology.IsInducing.subtypeVal.continuous_iff]
  refine continuous_subtypeVal.congr fun u => ?_
  exact congrArg Subtype.val ((d.txAmbEquiv x).apply_symm_apply u).symm

/-- **Weighted `T_x`-slices of a quasi-character are Lie quasi-characters** on `(txAmb x, lieTx x)`
for `cliffTraceBilin d.QW` (Beuzart-Plessis, Astérisque 418, Prop. 4.1.1(iv), (vi), p. 75;
Waldspurger 2010, §4.3, p. 1195).  Applies to both torus slots (`IsTxSlot.fst`, `IsTxSlot.snd`)
and both weights (`isSliceWeight_one`, `isSliceWeight_sqrt_descentJac`). -/
theorem slice_isLieQuasiCharacter
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ ω, d.IsTxNbhd x ω₀ ω →
      ∀ (ψ : NontrivialAddChar F) {θ : ↥d.G → ℂ}, IsQuasiCharacter d.G d.lie d.bilin ψ θ →
      ∀ {p}, d.IsTxSlot hx p → ∀ {κ Ω}, d.IsSliceWeight hx κ Ω →
      (∀ (t : ↥(d.torusOf x)) (Y : ↥(d.lieTx x)), (Y : CliffordAlgebra d.QW) ∈ ω →
        d.IsTxExp x t Y → d.IsCentGood hx (p t) ∧ p t ∈ Ω) →
      IsLieQuasiCharacter (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
        (d.descendTx x ω fun t => κ (d.centProd hx (p t)) * θ (d.centProd hx (p t))) := by
  obtain ⟨ω₁, hω₁, hdesc⟩ := d.exists_nhds_isLieQuasiCharacter_descendTx hxss
  obtain ⟨ω₂, hω₂, hfix⟩ := d.exists_nhds_fixedSub_eq_of_isTxExp hxss
  refine ⟨ω₁ ∩ ω₂, inter_mem hω₁ hω₂, fun ω hω ψ θ hθ p hp κ Ω hκ hgood => ?_⟩
  have hfix' : ∀ (t : ↥(d.torusOf x)) (Y : ↥(d.lieTx x)), (Y : CliffordAlgebra d.QW) ∈ ω →
      d.IsTxExp x t Y → fixedSub (t : ↥(GSpin d.QW)) = fixedSub x := fun t Y hY ht => by
    obtain ⟨s, Z, hZ, hYZ⟩ := hω.small _ hY
    exact hfix s t Z hZ.2 (hYZ ▸ ht)
  refine hdesc ω ⟨hω.isOpen, hω.isClosed, hω.conj_mem,
      fun Y hY => let ⟨s, Z, hZ, h⟩ := hω.small Y hY; ⟨s, Z, hZ.1, h⟩⟩ ψ _
    (fun s t Y hY ht htr => ?_) (fun t Y hY ht hts => ?_)
  · obtain ⟨q, hq⟩ := hp.exists_conj s
    simp only [hq, hκ.conj]
    rw [hθ.1 _ _ (hp.mem_regularSet hxss (hfix' t Y hY ht) (hgood t Y hY ht).1 htr)]
  · obtain ⟨c, hc⟩ := hp.exists_hasGermExpansion hxss ψ hθ (hfix' t Y hY ht)
      (hgood t Y hY ht).1 hts
    have hpc := (hp.continuous.comp continuous_txAmbEquiv_symm).continuousAt (x := d.txAmbEquiv x t)
    have hev : ∀ᶠ u in 𝓝 (d.txAmbEquiv x t), κ (d.centProd hx (p ((d.txAmbEquiv x).symm u))) =
        κ (d.centProd hx (p ((d.txAmbEquiv x).symm (d.txAmbEquiv x t)))) := by
      refine hpc.eventually (hκ.loc _ ?_)
      rw [Function.comp_apply, MulEquiv.symm_apply_apply]
      exact (hgood t Y hY ht).2
    exact ⟨_, hc.mul_of_eventually_eq hev⟩

/-- Any open `T_x`-invariant subset `ω ⊆ 𝔱_x` that is compact modulo conjugation is stable under
addition of sufficiently small central scalars `r · 1`. -/
theorem exists_nhds_add_algebraMap_mem_iff {ω : Set (CliffordAlgebra d.QW)}
    (hωo : IsOpen (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)))
    (hωinv : ∀ s : ↥(d.torusOf x), ∀ Y ∈ ω, d.torusConj x s Y ∈ ω)
    (hK : ∃ K : Set ↥(d.lieTx x), IsCompact K ∧ (∀ Y ∈ K, (Y : CliffordAlgebra d.QW) ∈ ω) ∧
      ∀ Y : ↥(d.lieTx x), (Y : CliffordAlgebra d.QW) ∈ ω →
        ∃ s : ↥(d.torusOf x), ∃ k ∈ K, (Y : CliffordAlgebra d.QW) = d.torusConj x s k) :
    ∃ U ∈ 𝓝 (0 : F), ∀ r ∈ U, ∀ Y : ↥(d.lieTx x),
      (Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r ∈ ω ↔
        (Y : CliffordAlgebra d.QW) ∈ ω := by
  have := isTopologicalRing_of_moduleTopology F (CliffordAlgebra d.QW)
  obtain ⟨K, hKc, hKω, hKconj⟩ := hK
  let φ : F × ↥(d.lieTx x) → ↥(d.lieTx x) := fun p =>
    p.2 + ⟨algebraMap F (CliffordAlgebra d.QW) p.1, d.algebraMap_mem_lieTx p.1⟩
  have hφc : Continuous φ := by
    have hval : Continuous (fun p : F × ↥(d.lieTx x) =>
        (p.2 : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) p.1) :=
      (continuous_subtypeVal.comp _root_.continuous_snd).add
        ((IsModuleTopology.continuous_of_linearMap
          (Algebra.linearMap F (CliffordAlgebra d.QW))).comp _root_.continuous_fst)
    exact hval.subtype_mk _
  have hopen : IsOpen (φ ⁻¹' (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x))) := hωo.preimage hφc
  have hbox : ∀ k : ↥(d.lieTx x), k ∈ K → ∃ U ∈ 𝓝 (0 : F), ∃ V ∈ 𝓝 k,
      U ×ˢ V ⊆ φ ⁻¹' (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) := fun k hk => by
    have hmem : ((0 : F), k) ∈ φ ⁻¹' (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) := by
      change (k : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) 0 ∈ ω
      rw [map_zero, add_zero]; exact hKω k hk
    exact mem_nhds_prod_iff.mp (hopen.mem_nhds hmem)
  -- Step 1: compact cover of `K` yields a uniform neighbourhood `U₀ ∋ 0` with `K + U₀ · 1 ⊆ ω`
  have hU_ex : ∃ U₀ ∈ 𝓝 (0 : F), ∀ r ∈ U₀, ∀ k ∈ K,
      (k : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r ∈ ω := by
    choose! U' hU' V' hV' hUV' using hbox
    obtain ⟨t, htK, htcov⟩ := hKc.elim_nhds_subcover V' hV'
    refine ⟨⋂ k ∈ t, U' k, (Filter.biInter_mem t.finite_toSet).mpr fun k hk => hU' k (htK k hk),
      fun r hr k hk => ?_⟩
    obtain ⟨k₀, hk₀t, hkV⟩ := Set.mem_iUnion₂.mp (htcov hk)
    exact hUV' k₀ (htK k₀ hk₀t) (Set.mk_mem_prod (Set.mem_iInter₂.mp hr k₀ hk₀t) hkV)
  obtain ⟨U₀, hU₀, hU₀K⟩ := hU_ex
  have hU₀_neg : Neg.neg ⁻¹' U₀ ∈ 𝓝 (0 : F) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hU₀)
  -- Step 2: propagate `U₀ ∩ (-U₀)` from `K` to all of `ω` by `T_x`-conjugation invariance
  refine ⟨U₀ ∩ Neg.neg ⁻¹' U₀, inter_mem hU₀ hU₀_neg, fun r ⟨hr, hrn⟩ Y => ?_⟩
  have hfwd : ∀ (a : F), a ∈ U₀ → ∀ Z : ↥(d.lieTx x), (Z : CliffordAlgebra d.QW) ∈ ω →
      (Z : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) a ∈ ω := by
    intro a ha Z hZ
    obtain ⟨s, k, hkK, hZk⟩ := hKconj Z hZ
    have hconj_a : d.torusConj x s (algebraMap F (CliffordAlgebra d.QW) a) =
        algebraMap F (CliffordAlgebra d.QW) a := by
      change (d.txU s : CliffordAlgebra d.QW) * algebraMap F (CliffordAlgebra d.QW) a *
          (↑(d.txU s)⁻¹ : CliffordAlgebra d.QW) = algebraMap F (CliffordAlgebra d.QW) a
      rw [mul_assoc, Algebra.commutes, ← mul_assoc, Units.mul_inv, one_mul]
    have hsum : (Z : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) a =
        d.torusConj x s ((k : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) a) := by
      unfold torusConj at hconj_a hZk ⊢
      rw [mul_add, add_mul, hconj_a, ← hZk]
    rw [hsum]
    exact hωinv s _ (hU₀K a ha k hkK)
  refine ⟨fun h => ?_, hfwd r hr Y⟩
  have h1 := hfwd (-r) hrn (Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩) h
  simpa [map_neg, add_assoc] using h1

/-- If `t = x e^Y` and `e^{Y + r·1} = e^Y e^r`, then `c t = x e^{Y + r·1}` for `c = e^r`. -/
theorem IsTxExp.txScalar_mul {t : ↥(d.torusOf x)} {Y : CliffordAlgebra d.QW}
    (ht : d.IsTxExp x t Y) {r : F} {c : Fˣ} (hc : (c : F) = expA F r)
    (hadd : expA F (Y + algebraMap F (CliffordAlgebra d.QW) r) =
      expA F Y * algebraMap F (CliffordAlgebra d.QW) (expA F r)) :
    d.IsTxExp x (d.txScalar x c * t) (Y + algebraMap F (CliffordAlgebra d.QW) r) := by
  have hsc : (d.txU (d.txScalar x c * t) : CliffordAlgebra d.QW) =
      algebraMap F (CliffordAlgebra d.QW) (c : F) * (d.txU t : CliffordAlgebra d.QW) := by
    simp [txU, coe_txScalar, scalarGSpin]
  change (d.txU (d.txScalar x c * t) : CliffordAlgebra d.QW) = _
  rw [hsc, ht, hadd, ← hc, Algebra.commutes (c : F), mul_assoc]

/-- Shared core for central-scalar equivariance of `descendTx` slices. -/
private theorem descendTx_add_algebraMap_core {ω : Set (CliffordAlgebra d.QW)} {U : Set F}
    (hωadd : ∀ r ∈ U, ∀ Y : ↥(d.lieTx x),
      (Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r ∈ ω ↔
        (Y : CliffordAlgebra d.QW) ∈ ω)
    {r : F} (hrU : r ∈ U) {c : Fˣ} (hc : (c : F) = expA F r) {Y : ↥(d.lieTx x)}
    (hadd : (Y : CliffordAlgebra d.QW) ∈ ω →
      expA F ((Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r) =
        expA F (Y : CliffordAlgebra d.QW) * algebraMap F (CliffordAlgebra d.QW) (expA F r))
    (f : ↥(d.torusOf x) → ℂ) (lam : ℂ)
    (hf : (Y : CliffordAlgebra d.QW) ∈ ω → ∃ t : ↥(d.torusOf x),
      d.IsTxExp x t Y ∧ f (d.txScalar x c * t) = lam * f t) :
    d.descendTx x ω f (Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩) =
      lam * d.descendTx x ω f Y := by
  let Y' : ↥(d.lieTx x) := Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩
  have hYadd : (Y' : CliffordAlgebra d.QW) =
      (Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r := rfl
  change d.descendTx x ω f Y' = lam * d.descendTx x ω f Y
  by_cases hYω : (Y : CliffordAlgebra d.QW) ∈ ω
  · have hYrω : (Y' : CliffordAlgebra d.QW) ∈ ω := by
      rw [hYadd]; exact (hωadd r hrU Y).mpr hYω
    obtain ⟨t, ht, hft⟩ := hf hYω
    have ht' : d.IsTxExp x (d.txScalar x c * t) (Y' : CliffordAlgebra d.QW) :=
      ht.txScalar_mul hc (hadd hYω)
    rw [d.descendTx_eq f hYrω ht', d.descendTx_eq f hYω ht, hft]
  · have hYrω : (Y' : CliffordAlgebra d.QW) ∉ ω := by
      rw [hYadd]; exact mt (hωadd r hrU Y).mp hYω
    rw [d.descendTx_of_notMem f hYrω, d.descendTx_of_notMem f hYω, mul_zero]

omit [IsUltrametricDist F] in
/-- `(𝔱_x)_Y = 𝔱_{x, t}` when an element of `C(W)` commutes with `t` iff it commutes with `x` and
`Y` (`exists_nhds_mul_expA_conj_tx`, for `t = x e^Y`). -/
theorem lieCentralizer_lieTx_eq_txT {t : ↥(d.torusOf x)} {Y : CliffordAlgebra d.QW}
    (htc : ∀ W : CliffordAlgebra d.QW,
      Commute W (d.txU t : CliffordAlgebra d.QW) ↔
        Commute W ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧ Commute W Y) :
    lieCentralizer (d.lieTx x) Y = d.txT t := by
  unfold txT
  rw [← lieCentralizer_lieCentralizer_eq (𝔤 := d.lieTx x) htc, ← d.lieTx_eq_lieCentralizer]

omit [IsUltrametricDist F] in
private theorem mem_regularSet_tx_of_commute_iff {t : ↥(d.torusOf x)} {Y : ↥(d.lieTx x)}
    (htc : ∀ W : CliffordAlgebra d.QW,
      Commute W (d.txU t : CliffordAlgebra d.QW) ↔
        Commute W ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
        Commute W (Y : CliffordAlgebra d.QW))
    (htss : IsSS F (d.txU t : CliffordAlgebra d.QW))
    (hYr : IsRegularSS (d.lieTx x) (Y : CliffordAlgebra d.QW)) :
    d.txAmbEquiv x t ∈ regularSet (d.txAmb x) (d.lieTx x) :=
  ⟨htss, by
    change IsLieAbelian ↥(d.txT t)
    exact d.lieCentralizer_lieTx_eq_txT htc ▸ hYr.2⟩

/-- **Central-scalar equivariance of weighted `T_x`-slices**: adding `r · 1` (with `c = e^r ∈ Fˣ`)
to a regular `Y ∈ 𝔱_x` multiplies the weighted slice by `χ(scalarPair c₁ c₂)⁻¹` (namely
`χ_W(e^r)⁻¹` for the first slot and `χ_V(e^r)⁻¹` for the second via `centProd_txScalar_mul`). -/
theorem slice_add_algebraMap
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω : Set (CliffordAlgebra d.QW)} {U : Set F}
    (hωadd : ∀ r ∈ U, ∀ Y : ↥(d.lieTx x),
      (Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r ∈ ω ↔
        (Y : CliffordAlgebra d.QW) ∈ ω)
    {p} (hp : d.IsTxSlot hx p) {κ Ω} (hκ : d.IsSliceWeight hx κ Ω) {c c₁ c₂ : Fˣ}
    (hpc : ∀ t, d.centProd hx (p (d.txScalar x c * t)) =
      d.scalarPair c₁ c₂ * d.centProd hx (p t))
    (hωexp : ∀ Y : ↥(d.lieTx x), (Y : CliffordAlgebra d.QW) ∈ ω → ∃ t : ↥(d.torusOf x),
      d.IsTxExp x t Y ∧ fixedSub (t : ↥(GSpin d.QW)) = fixedSub x ∧
        (∀ W : CliffordAlgebra d.QW,
          Commute W (d.txU t : CliffordAlgebra d.QW) ↔
            Commute W ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
            Commute W (Y : CliffordAlgebra d.QW)) ∧
        (IsSS F (Y : CliffordAlgebra d.QW) → IsSS F (d.txU t : CliffordAlgebra d.QW)) ∧
        d.IsCentGood hx (p t))
    {r : F} (hrU : r ∈ U) (hc : (c : F) = expA F r)
    {Y : ↥(d.lieTx x)} (hYr : IsRegularSS (d.lieTx x) (Y : CliffordAlgebra d.QW))
    (hadd : (Y : CliffordAlgebra d.QW) ∈ ω →
      expA F ((Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r) =
        expA F (Y : CliffordAlgebra d.QW) * algebraMap F (CliffordAlgebra d.QW) (expA F r)) :
    d.descendTx x ω (fun t => κ (d.centProd hx (p t)) * θ (d.centProd hx (p t)))
        (Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩) =
      (((χ.toHom ⟨d.scalarPair c₁ c₂, d.scalarPair_mem_AG c₁ c₂⟩)⁻¹ : Circle) : ℂ) *
        d.descendTx x ω (fun t => κ (d.centProd hx (p t)) * θ (d.centProd hx (p t))) Y := by
  refine descendTx_add_algebraMap_core hωadd hrU hc hadd _ _ fun hYω => ?_
  obtain ⟨t, ht, hf, htc, htss, hcent⟩ := hωexp Y hYω
  refine ⟨t, ht, ?_⟩
  have h := hθ.2 ⟨d.scalarPair c₁ c₂, d.scalarPair_mem_AG c₁ c₂⟩ _
    (hp.mem_regularSet hxss hf hcent (mem_regularSet_tx_of_commute_iff htc (htss hYr.1) hYr))
  dsimp only at h ⊢
  rw [hpc, hκ.central, h, mul_left_comm]

omit [IsUltrametricDist F] in
/-- Action of central scalars `txScalar x c` on the two `T_x`-slots of `centProd`, supplying the
`hpc` hypothesis of `slice_add_algebraMap` (`χ(scalarPair c 1) = χ_W c`,
`χ(scalarPair 1 c) = χ_V c`). -/
theorem centProd_txScalar_mul (c : Fˣ) (g' : ↥(d.restrictFix x hx).G) (t₁ t₂ : ↥(d.torusOf x)) :
    d.centProd hx (g', (d.txScalar x c * t₁, t₂)) =
        d.scalarPair c 1 * d.centProd hx (g', (t₁, t₂)) ∧
      d.centProd hx (g', (t₁, d.txScalar x c * t₂)) =
        d.scalarPair 1 c * d.centProd hx (g', (t₁, t₂)) := by
  have h1 : d.txScalar x 1 = 1 := Subtype.ext (by simp [txScalar])
  constructor <;> rw [d.scalarPair_mul_centProd hx, h1, one_mul]

end GGPData

end GSpinGGP
