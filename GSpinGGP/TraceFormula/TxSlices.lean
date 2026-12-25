/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.DescentJacobianLocal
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
factor (Beuzart-Plessis, Astérisque 418, §4.1, §5.7, and §11.1–11.6, pp. 75, 121, 234–252;
Waldspurger 2010, Compositio Math. 146, §4.3, p. 1195):

* **Locally constant multipliers on Lie quasi-characters**:
  `HasGermExpansionLie.mul_of_eventually_eq`, `IsLieQuasiCharacter.mul_of_isLocallyConstant`.
* **Factor central characters**: `CentralCharOn.chiW`, `CentralCharOn.chiV`,
  `CentralCharOn.chiW_mul_chiV`, `CentralCharOn.restrictFix_scalarPair`.
* **Domain helpers**: `exists_nhds_hcent_centProd`, `isInvariantClopen_AG_mul_left`,
  `exists_nhds_isDiagProductDomain_hcent_fixedSub`, `eventually_sqrt_descentJac_centProd_eq`.
* **`g'`-slices**: `exists_hasGermExpansion_centProd_fst`, `sliceFst_mem_QC`,
  `sliceFst_mul_sqrt_descentJac_mem_QC` — fixing regular `t₁, t₂ ∈ T_x(F)` with `W'_{tᵢ} = W'_x`,
  the slice `g' ↦ 1_{ω'}(g') · θ(centProd (g', t₁, t₂))` lies in `QC d' χ'` (generalizing
  `descended_mem_QC` from diagonal `Γ(G,H)`-elements to arbitrary regular pairs `(t₁, t₂)`).
* **`(Y₁, Y₂)`-slices**: `descendTx`, `exists_nhds_isLieQuasiCharacter_descendTx`,
  `exists_hasGermExpansion_centProd_txFst`, `exists_hasGermExpansion_centProd_txSnd`,
  `sliceTxFst_isLieQuasiCharacter`, `sliceTxSnd_isLieQuasiCharacter`, and their
  `(η_x^G)^{1/2} θ` variants — fixing regular `g' ∈ G'_x(F)` and regular `t₂` (resp. `t₁`) in
  `T_x(F)`, the slices `Y₁ ↦ θ(centProd (g', x e^{Y₁}, t₂))` and
  `Y₂ ↦ θ(centProd (g', t₁, x e^{Y₂}))` cut off to a small invariant clopen `ω ⊆ 𝔱_x` are Lie
  quasi-characters on `(txAmb x, lieTx x)` for `cliffTraceBilin d.QW`.
* **Central-scalar equivariance**: `exists_nhds_add_algebraMap_mem_iff`,
  `sliceTxFst_add_algebraMap`, `sliceTxSnd_add_algebraMap`, and their `(η_x^G)^{1/2} θ` variants.
-/

noncomputable section

open CliffordAlgebra Filter Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## 0. Locally constant multipliers on Lie quasi-characters -/

section LieLocallyConstantMul

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]

/-- Multiplying a function with a local Lie germ expansion at `X` by a function locally constant
at `X` scales the germ coefficients by `κ X`. -/
theorem HasGermExpansionLie.mul_of_eventually_eq {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {κ θ : ↥𝔤 → ℂ} {X : ↥𝔤}
    (hκ : ∀ᶠ Z in 𝓝 X, κ Z = κ X)
    {c : NilOrbit (lieGrpCentralizer G (X : A)) (lieCentralizer 𝔤 (X : A)) → ℂ}
    (hc : HasGermExpansionLie G 𝔤 b ψ θ (X : A) c) :
    HasGermExpansionLie G 𝔤 b ψ (fun Z => κ Z * θ Z) (X : A) (fun O => κ X * c O) := by
  have := isTopologicalRing_of_moduleTopology F A
  obtain ⟨hfin, ω, hω, hexp⟩ := hc
  obtain ⟨U, hU, hUκ⟩ := hκ.exists_mem
  obtain ⟨V, hV, hVU⟩ := mem_nhds_subtype _ _ _ |>.mp hU
  have hadd : {Y : A | (X : A) + Y ∈ V} ∈ 𝓝 (0 : A) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hV)
  refine ⟨hfin.subset fun O hO => fun h => hO (by simp [h]),
    ω ∩ {Y : A | (X : A) + Y ∈ V}, inter_mem hω hadd, fun Y hY hYc hYr Z hZ => ?_⟩
  have hZU : Z ∈ U := hVU (by change (Z : A) ∈ V; rw [hZ]; exact hY.2)
  dsimp only
  rw [hUκ Z hZU, hexp Y hY.1 hYc hYr Z hZ, mul_finsum]
  simp only [mul_assoc]

/-- **A Lie quasi-character times a locally constant `G`-invariant function is a Lie
quasi-character** (Beuzart-Plessis, Astérisque 418, §4.1). -/
theorem IsLieQuasiCharacter.mul_of_isLocallyConstant {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {κ θ : ↥𝔤 → ℂ}
    (hκ : IsLocallyConstant κ)
    (hconj : ∀ g ∈ G, ∀ Y Z : ↥𝔤, (Z : A) = (g : A) * Y * (↑g⁻¹ : A) → κ Z = κ Y)
    (hθ : IsLieQuasiCharacter G 𝔤 b ψ θ) :
    IsLieQuasiCharacter G 𝔤 b ψ (fun Z => κ Z * θ Z) := by
  refine ⟨fun g hg Y Z hYr hZ => ?_, fun X hXss => ?_⟩
  · dsimp only
    rw [hconj g hg Y Z hZ, hθ.1 g hg Y Z hYr hZ]
  · obtain ⟨c, hc⟩ := hθ.2 X hXss
    exact ⟨_, hc.mul_of_eventually_eq (hκ.eventually_eq X)⟩

end LieLocallyConstantMul

/-! ## 1. Factor central characters `χ_W`, `χ_V` of `χ : CentralCharOn d` -/

namespace CentralCharOn

variable {F : Type} [NontriviallyNormedField F] [LocalField F] {d : GGPData F}

/-- The `W`-scalar factor `c ↦ χ(scalarPair c 1)` of a central character `χ : CentralCharOn d`. -/
def chiW (χ : CentralCharOn d) : Fˣ →* Circle where
  toFun c := χ.toHom ⟨d.scalarPair c 1, d.scalarPair_mem_AG c 1⟩
  map_one' := by
    have h : (⟨d.scalarPair 1 1, d.scalarPair_mem_AG 1 1⟩ : ↥d.AG) = 1 :=
      Subtype.ext d.scalarPair_one_one
    rw [h, map_one]
  map_mul' a b := by
    rw [← map_mul]
    congr 1
    refine Subtype.ext ?_
    change d.scalarPair (a * b) 1 = d.scalarPair a 1 * d.scalarPair b 1
    rw [d.scalarPair_mul_scalarPair, one_mul]

/-- The `V`-scalar factor `c ↦ χ(scalarPair 1 c)` of a central character `χ : CentralCharOn d`. -/
def chiV (χ : CentralCharOn d) : Fˣ →* Circle where
  toFun c := χ.toHom ⟨d.scalarPair 1 c, d.scalarPair_mem_AG 1 c⟩
  map_one' := by
    have h : (⟨d.scalarPair 1 1, d.scalarPair_mem_AG 1 1⟩ : ↥d.AG) = 1 :=
      Subtype.ext d.scalarPair_one_one
    rw [h, map_one]
  map_mul' a b := by
    rw [← map_mul]
    congr 1
    refine Subtype.ext ?_
    change d.scalarPair 1 (a * b) = d.scalarPair 1 a * d.scalarPair 1 b
    rw [d.scalarPair_mul_scalarPair, one_mul]

/-- `χ_W(c) · χ_V(c) = 1`, since `(c, c) = diag(c) ∈ A_{G,H}(F)` and `χ` is trivial on
`A_{G,H}(F)`. -/
theorem chiW_mul_chiV (χ : CentralCharOn d) (c : Fˣ) : χ.chiW c * χ.chiV c = 1 := by
  change χ.toHom ⟨d.scalarPair c 1, d.scalarPair_mem_AG c 1⟩ *
    χ.toHom ⟨d.scalarPair 1 c, d.scalarPair_mem_AG 1 c⟩ = 1
  rw [← map_mul]
  have hdiag : d.scalarPair c 1 * d.scalarPair 1 c = d.diag (scalarGSpin d.QW c) := by
    rw [d.scalarPair_mul_scalarPair, mul_one, one_mul]
    change d.pair (scalarGSpin d.QW c, scalarGSpin d.QV c) =
      d.pair (scalarGSpin d.QW c, d.incl (scalarGSpin d.QW c))
    rw [d.incl_scalarGSpin c]
  have hmem : d.scalarPair c 1 * d.scalarPair 1 c ∈ d.AGH := by
    rw [hdiag]; exact ⟨c, rfl⟩
  exact χ.trivial_AGH _ hmem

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
  change χ.toHom _ = χ.toHom ⟨d.scalarPair c₁ 1, d.scalarPair_mem_AG c₁ 1⟩ *
    χ.toHom ⟨d.scalarPair 1 c₂, d.scalarPair_mem_AG 1 c₂⟩
  rw [← map_mul]
  congr 1
  refine Subtype.ext ?_
  change d.fixEmbed hx ((d.restrictFix x hx).scalarPair c₁ c₂) =
    d.scalarPair c₁ 1 * d.scalarPair 1 c₂
  rw [d.fixEmbed_scalarPair hx c₁ c₂, d.scalarPair_mul_scalarPair, mul_one, one_mul]

end CentralCharOn

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

set_option quotPrecheck false in
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

/-! ## 2. Domain helpers: `hcent`, `fixedSub`, `A_{G'_x} · Ω'`, and `η_x^G` -/

omit [IsUltrametricDist F] in
/-- Every image element `centProd p` commutes with `diag x` in `d.ambient`. -/
private theorem commute_centProd_diag
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (p : ↥(d').G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    Commute (((d.centProd hx p : ↥d.G) : d.ambientˣ) : d.ambient)
      (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) := by
  have h1 : d.centProd hx p ∈ Subgroup.centralizer {d.diag x} := by
    rw [← d.range_centProd hx hxss]; exact ⟨p, rfl⟩
  exact congrArg (fun u : ↥d.G => ((u : d.ambientˣ) : d.ambient))
    (Subgroup.mem_centralizer_singleton_iff.mp h1)

omit [IsUltrametricDist F] in
/-- Near `(1, x, x)`, `G_{centProd (n', k₁, k₂)} ⊆ G_x`. -/
theorem exists_nhds_hcent_centProd
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ N' ∈ 𝓝 (1 : ↥(d').G), ∃ N'' ∈ 𝓝 (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)),
      ∀ n' ∈ N', ∀ k₁ ∈ N'', ∀ k₂ ∈ N'', ∀ g : ↥d.G,
        g * d.centProd hx (n', (k₁, k₂)) = d.centProd hx (n', (k₁, k₂)) * g →
        g * d.diag x = d.diag x * g := by
  have hdx := isSS_diag_of_isSS d hxss
  obtain ⟨S, hSo, hxS, -, -, hS⟩ := exists_isOpen_centralizer_le (𝕜 := F) hdx
  set xT : ↥(d.torusOf x) := ⟨x, d.self_mem_torusOf x⟩
  let f : ↥(d').G × (↥(d.torusOf x) × ↥(d.torusOf x)) → d.ambient :=
    fun p => ((d.centProd hx p : ↥d.G) : d.ambientˣ)
  have hf : Continuous f :=
    Units.continuous_val.comp (continuous_subtypeVal.comp (d.continuous_centProd hx))
  have hf1 : f (1, (xT, xT)) = (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) := by
    change (((d.centProd hx (1, (xT, xT)) : ↥d.G) : d.ambientˣ) : d.ambient) = _
    rw [d.centProd_one_torus hx xT]; rfl
  have hpre : f ⁻¹' S ∈ 𝓝 ((1 : ↥(d').G), (xT, xT)) :=
    hf.continuousAt.preimage_mem_nhds (hf1 ▸ hSo.mem_nhds hxS)
  obtain ⟨N', hN', B, hB, hNB⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨N₁, hN₁, N₂, hN₂, hN₁₂⟩ := mem_nhds_prod_iff.mp hB
  refine ⟨N', hN', N₁ ∩ N₂, inter_mem hN₁ hN₂, fun n' hn' k₁ hk₁ k₂ hk₂ g hg => ?_⟩
  have hmem : f (n', (k₁, k₂)) ∈ S := hNB (Set.mk_mem_prod hn' (hN₁₂ (Set.mk_mem_prod hk₁.1 hk₂.2)))
  have hpx : Commute (f (n', (k₁, k₂))) (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) :=
    d.commute_centProd_diag hx hxss (n', (k₁, k₂))
  have hg' : ((g : d.ambientˣ) : d.ambient) * f (n', (k₁, k₂)) =
      f (n', (k₁, k₂)) * ((g : d.ambientˣ) : d.ambient) :=
    congrArg (fun k : ↥d.G => ((k : d.ambientˣ) : d.ambient)) hg
  exact Subtype.ext (Units.ext (hS _ hmem hpx _ hg').eq)

/-- For any product good domain `(Ω', Ω'')`, `A_{G'_x} · Ω'` is an invariant clopen set of `G'_x`
(`isInvariantClopen_AG_mul`). -/
theorem isInvariantClopen_AG_mul_left {M : Set ↥d.G} {M' : Set ↥(d').G}
    {M'' : Set ↥(d.torusOf x)} {Ω' : Set ↥(d').G} {Ω'' : Set ↥(d.torusOf x)}
    (hP : d.IsDiagProductDomain hx M M' M'' Ω' Ω'') :
    IsInvariantClopen (d') (((d').AG : Set ↥(d').G) * Ω') := by
  obtain ⟨K, -, hK, hKconj⟩ := hP.exists_isCompact_left
  exact (d').isInvariantClopen_AG_mul hP.isOpen_left hP.isClosed_left hP.conj_mem_left hK
    fun g hg => let ⟨s, k, hk, heq⟩ := hKconj g hg; ⟨s, k, hk, heq⟩

omit [IsUltrametricDist F] in
/-- Conjugating `t ∈ T_x` by `s ∈ T_x` preserves the property `fixedSub t = fixedSub x`. -/
private theorem fixedSub_eq_of_conj_torusOf {s t : ↥(d.torusOf x)}
    (h : fixedSub ((s * t * s⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) = fixedSub x) :
    fixedSub (t : ↥(GSpin d.QW)) = fixedSub x := by
  ext w
  change specP d.QW (t : ↥(GSpin d.QW)) w - w = 0 ↔ specP d.QW x w - w = 0
  rw [sub_eq_zero, sub_eq_zero]
  have h1 : ∀ v, specP d.QW (s : ↥(GSpin d.QW)) (specP d.QW (t : ↥(GSpin d.QW))
      (specP d.QW (s : ↥(GSpin d.QW))⁻¹ v)) = v ↔ specP d.QW x v = v := fun v => by
    have := SetLike.ext_iff.mp h v
    change specP d.QW ((s * t * s⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) v - v = 0 ↔
      specP d.QW x v - v = 0 at this
    simpa [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, mul_apply_eq_comp, sub_eq_zero] using this
  constructor
  · intro hw
    have hsw := (h1 (specP d.QW (s : ↥(GSpin d.QW)) w)).mp (by
      have hss : specP d.QW (s : ↥(GSpin d.QW))⁻¹ (specP d.QW (s : ↥(GSpin d.QW)) w) = w := by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [hss, hw])
    have hmem : specP d.QW (s : ↥(GSpin d.QW)) w ∈ fixedSub x := by
      simpa [fixedSub, sub_eq_zero] using hsw
    have hfix := s.property.2 _ hmem
    have heq : specP d.QW (s : ↥(GSpin d.QW)) w = w :=
      (specP d.QW (s : ↥(GSpin d.QW))).injective hfix
    rwa [heq] at hsw
  · intro hw
    have hwx : w ∈ fixedSub x := by simpa [fixedSub, sub_eq_zero] using hw
    have hsw : specP d.QW (s : ↥(GSpin d.QW)) w = w := s.property.2 w hwx
    have hsiw : specP d.QW (s : ↥(GSpin d.QW))⁻¹ w = w := by
      have hc := congrArg (specP d.QW (s : ↥(GSpin d.QW))⁻¹) hsw
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at hc
      exact hc.symm
    have h2 := (h1 w).mpr hw
    rw [hsiw] at h2
    have hc := congrArg (specP d.QW (s : ↥(GSpin d.QW))⁻¹) h2
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at hc
    exact hc.trans hsiw

/-- On any product good domain inside suitable neighbourhoods `M ∋ diag x`, `M'' ∋ x`, every
`t ∈ Ω''` satisfies `W'_t = W'_x`, and every `g' ∈ A_{G'_x} · Ω'` (off hyperbolic planes) and
`t₁, t₂ ∈ Ω''` satisfy `G_{centProd (g', t₁, t₂)} ⊆ G_x` and `η_x^G(centProd (g', t₁, t₂)) ≠ 0`. -/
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
    have hzG : ∀ g : ↥d.G, d.scalarPair c₁ c₂ * g = g * d.scalarPair c₁ c₂ := fun g =>
      Subtype.ext (Units.ext (by simp only [Subgroup.coe_mul, Units.val_mul]; exact hzc _))
    refine ⟨fun g hg => ?_, ?_⟩
    · rw [hy_eq] at hg
      have hgy₀ : g * y₀ = y₀ * g := by
        refine mul_left_cancel (a := d.scalarPair c₁ c₂) ?_
        calc d.scalarPair c₁ c₂ * (g * y₀)
            = g * (d.scalarPair c₁ c₂ * y₀) := by rw [← mul_assoc, hzG g, mul_assoc]
          _ = d.scalarPair c₁ c₂ * y₀ * g := hg
          _ = d.scalarPair c₁ c₂ * (y₀ * g) := by rw [mul_assoc]
      obtain ⟨k, hkx, hkyM⟩ := hP.small y₀ hy₀
      have hky_x : Commute (((k * y₀ * k⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient)
          (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) := by
        have hy₀x : y₀ * d.diag x = d.diag x * y₀ := hP.isGoodDomain.commute y₀ hy₀
        have hc : (k * y₀ * k⁻¹) * d.diag x = d.diag x * (k * y₀ * k⁻¹) := by
          have hkxi : k⁻¹ * d.diag x = d.diag x * k⁻¹ :=
            (Commute.inv_left (show Commute k (d.diag x) from hkx)).eq
          calc k * y₀ * k⁻¹ * d.diag x = k * y₀ * (d.diag x * k⁻¹) := by rw [mul_assoc, hkxi]
            _ = k * (d.diag x * y₀) * k⁻¹ := by
              rw [← mul_assoc, ← mul_assoc, mul_assoc k, hy₀x, ← mul_assoc]
            _ = d.diag x * (k * y₀ * k⁻¹) := by rw [← mul_assoc k, hkx]; group
        exact congrArg (fun u : ↥d.G => ((u : d.ambientˣ) : d.ambient)) hc
      have hkg : (k * g * k⁻¹) * (k * y₀ * k⁻¹) = (k * y₀ * k⁻¹) * (k * g * k⁻¹) := by
        calc (k * g * k⁻¹) * (k * y₀ * k⁻¹) = k * (g * y₀) * k⁻¹ := by group
          _ = k * (y₀ * g) * k⁻¹ := by rw [hgy₀]
          _ = _ := by group
      have hkgx : Commute (k * g * k⁻¹) (d.diag x) :=
        Subtype.ext (Units.ext (hS _ hkyM hky_x _
          (congrArg (fun u : ↥d.G => ((u : d.ambientˣ) : d.ambient)) hkg)).eq)
      have hkx' : Commute k (d.diag x) := hkx
      have hgeq : g = k⁻¹ * (k * g * k⁻¹) * k := by group
      rw [hgeq]
      exact ((hkx'.inv_left.mul_left hkgx).mul_left hkx').eq
    · rw [hy_eq, Subgroup.coe_mul, descentJac_central_mul d.lie hzc]
      exact hP.isGoodDomain.descentJac_ne_zero y₀ hy₀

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

/-! ## 3. Slices in the `g'` variable (`QC d' χ'`) -/

omit [IsUltrametricDist F] in
/-- `cliffTraceBilin d.QW X N = 0` for commuting `X` and nilpotent `N`. -/
private theorem cliffTraceBilin_eq_zero_of_commute_of_isNilpotent {X N : CliffordAlgebra d.QW}
    (hc : Commute X N) (hn : IsNilpotent N) : cliffTraceBilin d.QW X N = 0 :=
  cliffTrace_eq_zero_of_isNilpotent d.QW (hc.isNilpotent_mul_left hn)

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
  have ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    ht₁.1
  have ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    ht₂.1
  have hyss := d.isSS_centProd hx h' t₁ t₂ hss ht₁ss ht₂ss
  obtain ⟨c, hcfin, ω, hω, hexp⟩ := hθ.2 (d.centProd hx (h', (t₁, t₂))) hyss
  -- Step 1: regular `t₁, t₂` have abelian centralizers, so their nilpotent orbits are singletons
  have hsub₁ : Subsingleton (NilOrbit (grpCentralizer (d.txAmb x)
      ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
    (lieCentralizer (d.lieTx x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))) :=
    subsingleton_nilOrbit_of_isLieAbelian
      (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t₁ ht₁ss)
      (fun _ _ hc hn => d.cliffTraceBilin_eq_zero_of_commute_of_isNilpotent hc hn) ht₁.2
  have hsub₂ : Subsingleton (NilOrbit (grpCentralizer (d.txAmb x)
      ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
    (lieCentralizer (d.lieTx x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))) :=
    subsingleton_nilOrbit_of_isLieAbelian
      (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t₂ ht₂ss)
      (fun _ _ hc hn => d.cliffTraceBilin_eq_zero_of_commute_of_isNilpotent hc hn) ht₂.2
  let E₀ := d.nilOrbitCentProd hx hxss h' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  let E : NilOrbit (grpCentralizer (d').G (h' : (d').ambientˣ))
      (lieCentralizer (d').lie ((h' : (d').ambientˣ) : (d').ambient)) ≃
      NilOrbit (grpCentralizer d.G ((d.centProd hx (h', (t₁, t₂)) : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((d.centProd hx (h', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) :=
    { toFun := fun O' => E₀ (O', (HypVAux.zeroOrbit _ _, HypVAux.zeroOrbit _ _))
      invFun := fun O => (E₀.symm O).1
      left_inv := fun O' => by simp
      right_inv := fun O => by
        have h1 : (E₀.symm O).2.1 = HypVAux.zeroOrbit _ _ := Subsingleton.elim _ _
        have h2 : (E₀.symm O).2.2 = HypVAux.zeroOrbit _ _ := Subsingleton.elim _ _
        change E₀ ((E₀.symm O).1, (HypVAux.zeroOrbit _ _, HypVAux.zeroOrbit _ _)) = O
        rw [← h1, ← h2]
        exact E₀.apply_symm_apply O }
  have hΦc : Continuous (Φ) := IsModuleTopology.continuous_of_linearMap (Φ).toLinearMap
  have hω'pre : (Φ) ⁻¹' ω ∈ 𝓝 (0 : (d').ambient) :=
    hΦc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hω)
  have hω₃ := eventually_mem_of_isOpen_mul_expA (F := F) hω' hh'ω
  have hexpΦ : ∀ Z, Φ (expA F Z) = expA F (Φ Z) :=
    map_expA_of_algHom_injective (Φ) (d.fixAmb_injective hx)
  have hreg0₁ : IsRegularSS (lieCentralizer (d.lieTx x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) 0 :=
    isRegularSS_zero_of_isLieAbelian ht₁.2
  have hreg0₂ : IsRegularSS (lieCentralizer (d.lieTx x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) 0 :=
    isRegularSS_zero_of_isLieAbelian ht₂.2
  have hj1 : jHat (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTx x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (cliffTraceBilin d.QW) ψ (HypVAux.zeroOrbit _ _) (0 : CliffordAlgebra d.QW) = 1 :=
    jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen
      (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)) _ _ ψ
      (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t₁ ht₁ss)
      (d.isOpen_setOf_isRegularSS_lieTx_grpCentralizer hx hxss h' t₁ t₂ hss hf₁ hf₂ ht₁ss
        ht₂ss hcent)
      (zero_mem _) hreg0₁
  have hj2 : jHat (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTx x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (cliffTraceBilin d.QW) ψ (HypVAux.zeroOrbit _ _) (0 : CliffordAlgebra d.QW) = 1 :=
    jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen
      (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)) _ _ ψ
      (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t₂ ht₂ss)
      (d.isOpen_setOf_isRegularSS_lieTx_grpCentralizer_snd hx hxss h' t₁ t₂ hss hf₁ hf₂ ht₁ss
        ht₂ss hcent)
      (zero_mem _) hreg0₂
  -- Step 2: restrict `θ`'s local expansion at `centProd (h', t₁, t₂)` along `Φ` and apply
  -- `jHat_centProd_product`
  refine ⟨c ∘ E, hcfin.preimage E.injective.injOn, _, inter_mem hω'pre hω₃,
    fun Y' hY'ω hY' hY'r g' hg' => ?_⟩
  rw [Set.indicator_of_mem (hY'ω.2 g' hg')]
  have hY'0 : Φ Y' + ((0 : CliffordAlgebra d.QW),
      CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) 0) = Φ Y' := by
    rw [map_zero]; exact add_zero _
  have hΦY' : Φ Y' ∈ lieCentralizer d.lie
      (((d.centProd hx (h', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) :=
    (d.isIdealSum_centProd_outer hx hxss h' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent).le₁
      ((d.mem_lieMapFixAmb hx h').mpr ⟨Y', hY', rfl⟩)
  have hΦY'r : IsRegularSS (lieCentralizer d.lie
      (((d.centProd hx (h', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) (Φ Y') := by
    rw [← hY'0, d.isRegularSS_centProd_add_iff hx hxss h' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
      hY' (zero_mem _) (zero_mem _)]
    exact ⟨hY'r, hreg0₁, hreg0₂⟩
  have hcomm_tp : Commute (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient)
      (expA F (Φ Y')) := by
    have hf₁le : fixedSub x ≤ fixedSub (t₁ : ↥(GSpin d.QW)) := hf₁.ge
    have hf₂le : fixedSub x ≤ fixedSub (t₂ : ↥(GSpin d.QW)) := hf₂.ge
    rw [← hexpΦ]
    have h1 := congrArg Prod.fst (d.commute_fixAmb_of_fixedSub_le hx hf₁le (expA F Y')).eq
    have h2 := congrArg Prod.snd (d.commute_fixAmb_of_fixedSub_le hx hf₂le (expA F Y')).eq
    exact Prod.ext h1 h2
  have hz : (((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) =
      (((d.centProd hx (h', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) * expA F (Φ Y') := by
    change Φ ((g' : (d').ambientˣ) : (d').ambient) *
        (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) =
      Φ ((h' : (d').ambientˣ) : (d').ambient) *
        (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) * expA F (Φ Y')
    rw [hg', map_mul, hexpΦ, mul_assoc, mul_assoc, hcomm_tp.eq]
  rw [hexp (Φ Y') hY'ω.1 hΦY' hΦY'r (d.centProd hx (g', (t₁, t₂))) hz, ← finsum_comp_equiv E]
  refine finsum_congr fun O' => ?_
  have hp := d.jHat_centProd_product hx ψ hxss h' t₁ t₂ hss hf₁ hf₂ ht₁ss ht₂ss hcent O'
    (HypVAux.zeroOrbit _ _) (HypVAux.zeroOrbit _ _) hY' hY'r (zero_mem _) hreg0₁ (zero_mem _) hreg0₂
  rw [hY'0, hj1, hj2, mul_one, mul_one] at hp
  exact congrArg (c (E O') * ·) hp

/-- **`g'`-slices lie in `QC d' χ'`** (Beuzart-Plessis, Astérisque 418, Prop. 4.1.1(vi), p. 75,
and §11.2 / §11.6; generalizing `descended_mem_QC` to arbitrary regular pairs `(t₁, t₂)` in
`T_x(F)`): for `θ ∈ QC d χ`, regular `t₁, t₂ ∈ T_x(F)` with `W'_{tᵢ} = W'_x`, and an invariant
clopen `ω' ⊆ G'_x(F)` on which `G_{centProd (g', t₁, t₂)} ⊆ G_x`, the slice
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
        rw [← map_inv, ← map_mul, ← map_mul]
        congr 1; ext <;> simp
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
        (fun g hg => Set.indicator_of_notMem hg _) hh⟩
  · by_cases hgω : g ∈ ω'
    · rw [Set.indicator_of_mem (hωA a g hgω), Set.indicator_of_mem hgω, centProd_apply,
        centProd_apply]
      exact mul_fixEmbed_of_mem_QC d hx hW' hV' hθ (d.torusPairHom (t₁, t₂)) a g
        (hreg g hgω hg)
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
    funext g'
    by_cases hg : g' ∈ ω' <;> simp [κ, hg]
  have hκ_lc : IsLocallyConstant κ := by
    -- Step 1: local constancy of `κ = 1_{ω'} · √(η_x^G(centProd (·, t₁, t₂)))`
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g'
    by_cases hg : g' ∈ ω'
    · have hcont : Continuous (fun z : ↥(d').G => (z, (t₁, t₂))) :=
        continuous_id.prodMk continuous_const
      have hev := hcont.continuousAt.eventually
        (d.eventually_sqrt_descentJac_centProd_eq hx hxss (g', (t₁, t₂)) (hη g' hg))
      filter_upwards [hω'.1.mem_nhds hg, hev] with z hz hzeq
      simp only [κ, Set.indicator_of_mem hz, Set.indicator_of_mem hg]
      exact hzeq
    · filter_upwards [hω'.2.1.isOpen_compl.mem_nhds hg] with z hz
      simp only [κ, Set.indicator_of_notMem hz, Set.indicator_of_notMem hg]
  have hκ_conj : ∀ k g' : ↥(d').G, κ (k * g' * k⁻¹) = κ g' := by
    -- Step 2: `G'_x`-conjugation invariance of `κ` via `descentJac_conj`
    intro k g'
    by_cases hg : g' ∈ ω'
    · have hkg : k * g' * k⁻¹ ∈ ω' := hω'.2.2.1 k g' hg
      simp only [κ, Set.indicator_of_mem hg, Set.indicator_of_mem hkg]
      have e : d.centProd hx (k * g' * k⁻¹, (t₁, t₂)) =
          d.centProd hx (k, (1, 1)) * d.centProd hx (g', (t₁, t₂)) *
            (d.centProd hx (k, (1, 1)))⁻¹ := by
        rw [← map_inv, ← map_mul, ← map_mul]; congr 1; ext <;> simp
      have hkx := d.commute_centProd_diag hx hxss (k, (1, 1))
      rw [e, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        descentJac_conj d.lie (fun X hX => d.conj_mem_lie _ hX)
          (fun X hX => d.conj_mem_lie (d.centProd hx (k, (1, 1)))⁻¹ hX) hkx]
    · have hkg : k * g' * k⁻¹ ∉ ω' := mt (hω'.conj_mem_iff k g').1 hg
      simp only [κ, Set.indicator_of_notMem hg, Set.indicator_of_notMem hkg]
  have hκ_AG : ∀ (a : ↥(d').AG) (g' : ↥(d').G), κ ((a : ↥(d').G) * g') = κ g' := by
    -- Step 3: `A_{G'_x}`-invariance of `κ` via `descentJac_central_mul`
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

/-! ## 4. Descent to `𝔱_x` and slices in the `(Y₁, Y₂)` variables -/

open Classical in
/-- **Descent of a function on `T_x(F)` to `𝔱_x`** near `x` (Waldspurger 2010, §4.3, p. 1195; the
`T_x`-analogue of `descendLie`): `Y ↦ f (x e^Y)` for `Y ∈ ω` (when `x e^Y ∈ T_x(F)`), `0`
otherwise. -/
def descendTx (x : ↥(GSpin d.QW)) (ω : Set (CliffordAlgebra d.QW))
    (f : ↥(d.torusOf x) → ℂ) (Y : ↥(d.lieTx x)) : ℂ :=
  if h : (Y : CliffordAlgebra d.QW) ∈ ω ∧ ∃ t : ↥(d.torusOf x),
      (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * expA F (Y : CliffordAlgebra d.QW)
  then f h.2.choose else 0

theorem descendTx_eq {ω : Set (CliffordAlgebra d.QW)} (f : ↥(d.torusOf x) → ℂ)
    {Y : ↥(d.lieTx x)} (hY : (Y : CliffordAlgebra d.QW) ∈ ω) {t : ↥(d.torusOf x)}
    (ht : (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * expA F (Y : CliffordAlgebra d.QW)) :
    d.descendTx x ω f Y = f t := by
  have h : (Y : CliffordAlgebra d.QW) ∈ ω ∧ ∃ t : ↥(d.torusOf x),
      (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          expA F (Y : CliffordAlgebra d.QW) :=
    ⟨hY, t, ht⟩
  unfold descendTx
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg f (Subtype.ext (Subtype.ext (Units.ext (h.2.choose_spec.trans ht.symm))))

theorem descendTx_of_notMem {ω : Set (CliffordAlgebra d.QW)} (f : ↥(d.torusOf x) → ℂ)
    {Y : ↥(d.lieTx x)} (hY : (Y : CliffordAlgebra d.QW) ∉ ω) :
    d.descendTx x ω f Y = 0 := by
  unfold descendTx
  rw [dite_eq_right_of_eq_false (eq_false fun h => hY h.1)]

/-- `descendTx` conjugation invariance (`T_x`-analogue of `descendLie_conj`). -/
private theorem descendTx_conj {ω : Set (CliffordAlgebra d.QW)}
    (hωinv : ∀ s : ↥(d.torusOf x), ∀ Y ∈ ω,
      (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
        ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW) ∈ ω)
    {f : ↥(d.torusOf x) → ℂ} {s : ↥(d.torusOf x)} {Y Z : ↥(d.lieTx x)}
    (hZ : (Z : CliffordAlgebra d.QW) =
      (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
        ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW))
    (hf : (Y : CliffordAlgebra d.QW) ∈ ω → ∃ t : ↥(d.torusOf x),
      (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * expA F (Y : CliffordAlgebra d.QW) ∧
      f (s * t * s⁻¹) = f t) :
    d.descendTx x ω f Z = d.descendTx x ω f Y := by
  by_cases hYω : (Y : CliffordAlgebra d.QW) ∈ ω
  · have hZω : (Z : CliffordAlgebra d.QW) ∈ ω := by rw [hZ]; exact hωinv s _ hYω
    obtain ⟨t, ht, hft⟩ := hf hYω
    have hsx : (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
      congrArg (fun k : ↥(GSpin d.QW) => ((k : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
        (Subgroup.mem_centralizer_singleton_iff.mp s.property.1)
    have hst : (((s * t * s⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) =
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          expA F (Z : CliffordAlgebra d.QW) := by
      have hZ' : (Z : CliffordAlgebra d.QW) =
          (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
            ((((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
              CliffordAlgebra d.QW) := hZ
      rw [hZ', expA_units_conj]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, ht, ← mul_assoc, hsx]
    rw [d.descendTx_eq f hZω hst, d.descendTx_eq f hYω ht, hft]
  · have hZω : (Z : CliffordAlgebra d.QW) ∉ ω := fun h => hYω (by
      have := hωinv s⁻¹ _ h
      rw [hZ] at this
      simpa [mul_assoc] using this)
    rw [d.descendTx_of_notMem f hZω, d.descendTx_of_notMem f hYω]

/-- Polymorphic transport of germ coefficients across equal descent data `(H, 𝔥) = (H', 𝔥')`. -/
private theorem exists_coeff_transport_any {A : Type*} [Ring A] [Algebra F A]
    [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
    (ψ : NontrivialAddChar F) (b : LinearMap.BilinForm F A)
    (H H' : Subgroup Aˣ) (𝔥 𝔥' : LieSubalgebra F A) (hH : H = H') (h𝔥 : 𝔥 = 𝔥')
    (c' : NilOrbit H' 𝔥' → ℂ) :
    ∃ c : NilOrbit H 𝔥 → ℂ, ((Function.support c).Finite ↔ (Function.support c').Finite) ∧
      ∀ X, ∑ᶠ O, c O * jHat H 𝔥 b ψ O X = ∑ᶠ O, c' O * jHat H' 𝔥' b ψ O X := by
  subst hH h𝔥
  exact ⟨c', Iff.rfl, fun _ => rfl⟩

/-- **Descent of a function on `T_x(F)` to a Lie quasi-character on `𝔱_x`** (Waldspurger 2010,
§4.3, p. 1195; the `T_x`-analogue of `exists_nhds_isLieQuasiCharacter_descendLie`): there is a
neighbourhood `ω₀` of `0` in `C(W)` such that for every `ω` with `ω ∩ 𝔱_x` open and closed,
`T_x`-invariant, and contained in `ω₀^{T_x}`, and every `f : T_x(F) → ℂ` that is `T_x`-conjugation
invariant at regular `x e^Y` (`Y ∈ ω`) and admits a local expansion on
`(txAmb x, lieTx x, cliffTraceBilin d.QW)` at every semisimple `x e^Y` (`Y ∈ ω`), the descended
function `descendTx x ω f` is a Lie quasi-character on `(txAmb x, lieTx x)` for
`cliffTraceBilin d.QW`. -/
theorem exists_nhds_isLieQuasiCharacter_descendTx
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ ω : Set (CliffordAlgebra d.QW),
      IsOpen (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) →
      IsClosed (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) →
      (∀ s : ↥(d.torusOf x), ∀ Y ∈ ω,
        (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) ∈ ω) →
      (∀ Y ∈ ω, ∃ s : ↥(d.torusOf x), ∃ Z ∈ ω₀,
        Y = (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Z *
          ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW)) →
      ∀ (ψ : NontrivialAddChar F) (f : ↥(d.torusOf x) → ℂ),
        (∀ (s t : ↥(d.torusOf x)) (Y : ↥(d.lieTx x)), (Y : CliffordAlgebra d.QW) ∈ ω →
          (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
            ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
              expA F (Y : CliffordAlgebra d.QW) →
          d.txAmbEquiv x t ∈ regularSet (d.txAmb x) (d.lieTx x) → f (s * t * s⁻¹) = f t) →
        (∀ (t : ↥(d.torusOf x)) (Y : ↥(d.lieTx x)), (Y : CliffordAlgebra d.QW) ∈ ω →
          (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
            ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
              expA F (Y : CliffordAlgebra d.QW) →
          IsSS F (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
          ∃ c, HasGermExpansion (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
            (f ∘ (d.txAmbEquiv x).symm) (d.txAmbEquiv x t) c) →
        IsLieQuasiCharacter (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
          (d.descendTx x ω f) := by
  obtain ⟨ω₀, hω₀, hloc⟩ := d.exists_nhds_mul_expA_conj_tx hxss
  refine ⟨ω₀, hω₀, fun ω hωo hωc hωinv hsmall ψ f hfinv hfexp =>
    ⟨fun g hg Y Z hYr hZ => ?_, fun X hXss => ?_⟩⟩
  · -- `T_x`-conjugation invariance on regular elements
    obtain ⟨sG, hsG, rfl⟩ := hg
    set s : ↥(d.torusOf x) := ⟨sG, hsG⟩
    refine d.descendTx_conj hωinv (s := s) hZ fun hYω => ?_
    obtain ⟨t, ht, htc, htss, -, -⟩ := hloc _ Y.property (hsmall _ hYω)
    have h𝔤 : lieCentralizer (d.lieTx x) (Y : CliffordAlgebra d.QW) =
        lieCentralizer (d.lieTx x)
          (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      ext W
      simp only [mem_lieCentralizer]
      refine and_congr_right fun hW => ?_
      have hWx : Commute W ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
        (mem_lieTx.mp hW).2.1
      exact ⟨fun h => ((htc W).mpr ⟨hWx, h.symm⟩).eq.symm,
        fun h => (((htc W).mp h.symm).2).eq.symm⟩
    have htreg : d.txAmbEquiv x t ∈ regularSet (d.txAmb x) (d.lieTx x) :=
      ⟨htss hYr.2.1, h𝔤 ▸ hYr.2.2⟩
    exact ⟨t, ht, hfinv s t Y hYω ht htreg⟩
  · -- Local germ expansion at semisimple `X ∈ 𝔱_x`
    by_cases hXω : (X : CliffordAlgebra d.QW) ∈ ω
    · obtain ⟨t, ht, htc, htss, -, hadd⟩ := hloc _ X.property (hsmall _ hXω)
      have hG : lieGrpCentralizer (d.txAmb x) (X : CliffordAlgebra d.QW) =
          grpCentralizer (d.txAmb x) ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) := by
        ext g
        simp only [lieGrpCentralizer, grpCentralizer, Subgroup.mem_inf,
          Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_mk, Submonoid.mem_mk,
          Subsemigroup.mem_mk, Set.mem_ofPred_eq]
        refine and_congr_right fun hg => ?_
        obtain ⟨u, hu, rfl⟩ := hg
        have hux : Commute ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
            ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
          congrArg (fun k : ↥(GSpin d.QW) => ((k : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
            (Subgroup.mem_centralizer_singleton_iff.mp hu.1)
        change ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * (X : CliffordAlgebra d.QW) =
            (X : CliffordAlgebra d.QW) * _ ↔
          (u : (CliffordAlgebra d.QW)ˣ) * ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) =
            ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) * (u : (CliffordAlgebra d.QW)ˣ)
        rw [Units.ext_iff, Units.val_mul, Units.val_mul]
        exact ⟨fun h => (htc _).mpr ⟨hux, h⟩, fun h => ((htc _).mp h).2⟩
      have h𝔤 : lieCentralizer (d.lieTx x) (X : CliffordAlgebra d.QW) =
          lieCentralizer (d.lieTx x)
            (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
        ext W
        simp only [mem_lieCentralizer]
        refine and_congr_right fun hW => ?_
        have hWx : Commute W ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
          (mem_lieTx.mp hW).2.1
        exact ⟨fun h => ((htc W).mpr ⟨hWx, h.symm⟩).eq.symm,
          fun h => (((htc W).mp h.symm).2).eq.symm⟩
      obtain ⟨c, hcfin, ωt, hωt, hexp⟩ := hfexp t X hXω ht (htss hXss)
      obtain ⟨c', hfin', hsum⟩ :=
        exists_coeff_transport_any ψ (cliffTraceBilin d.QW) _ _ _ _ hG h𝔤 c
      refine ⟨c', hfin'.mpr hcfin, _,
        inter_mem (inter_mem (eventually_add_mem_of_isOpen hωo hXω) hadd) hωt,
        fun Y ⟨⟨hYω, hYadd⟩, hYt⟩ hY hYr Z hZ => ?_⟩
      have hZω : (Z : CliffordAlgebra d.QW) ∈ ω := hYω Z hZ
      obtain ⟨z, hz, -, -, -, -⟩ := hloc _ Z.property (hsmall _ hZω)
      have hzt : (((d.txAmbEquiv x z : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW) =
          (((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
            expA F Y := by
        change (((z : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
          (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * expA F Y
        rw [hz, hZ, hYadd (mem_lieCentralizer.mp hY).2, ht, mul_assoc]
      rw [d.descendTx_eq f hZω hz, hsum Y]
      have hev := hexp Y hYt (h𝔤 ▸ hY) (h𝔤 ▸ hYr) (d.txAmbEquiv x z) hzt
      simpa [Function.comp_apply] using hev
    · exact ⟨0, hasGermExpansionLie_zero_of_notMem_isClosed hωc
        (fun Z hZ => d.descendTx_of_notMem f hZ) hXω⟩

/-- Shared core for `exists_hasGermExpansion_centProd_txFst` and
`exists_hasGermExpansion_centProd_txSnd`: pull back `θ`'s local expansion at `y = centProd p`
along an embedding `ι : C(W) →ₗ[F] d.ambient` with `f (t) = θ (y e^{ι Z})` for `t = t₀ e^Z`. -/
private theorem hasGermExpansion_centProd_tx_core (ψ : NontrivialAddChar F)
    {θ : ↥d.G → ℂ} {y : ↥d.G} (hyss : IsSS F ((y : d.ambientˣ) : d.ambient))
    (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ)
    {t₀ : ↥(d.torusOf x)} (f : ↥(d.torusOf x) → ℂ)
    (ι : CliffordAlgebra d.QW →ₗ[F] d.ambient)
    (E : NilOrbit (grpCentralizer (d.txAmb x) ((t₀ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
        (lieCentralizer (d.lieTx x)
          (((t₀ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ≃
      NilOrbit (grpCentralizer d.G (y : d.ambientˣ))
        (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)))
    (hι_mem : ∀ {Z}, Z ∈ lieCentralizer (d.lieTx x)
        (((t₀ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
      ι Z ∈ lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient))
    (hι_reg : ∀ {Z}, Z ∈ lieCentralizer (d.lieTx x)
        (((t₀ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
      IsRegularSS (lieCentralizer (d.lieTx x)
        (((t₀ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) Z →
      IsRegularSS (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)) (ι Z))
    (hι_jHat : ∀ O {Z}, Z ∈ lieCentralizer (d.lieTx x)
        (((t₀ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
      IsRegularSS (lieCentralizer (d.lieTx x)
        (((t₀ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) Z →
      jHat (grpCentralizer d.G (y : d.ambientˣ))
        (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)) d.bilin ψ (E O) (ι Z) =
      jHat (grpCentralizer (d.txAmb x) ((t₀ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
        (lieCentralizer (d.lieTx x)
          (((t₀ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
        (cliffTraceBilin d.QW) ψ O Z)
    (hι_exp : ∀ᶠ Z in 𝓝 (0 : CliffordAlgebra d.QW), ∀ t : ↥(d.torusOf x),
      (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        (((t₀ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * expA F Z →
      ∃ z : ↥d.G, f t = θ z ∧
        ((z : d.ambientˣ) : d.ambient) = ((y : d.ambientˣ) : d.ambient) * expA F (ι Z)) :
    ∃ c, HasGermExpansion (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
      (f ∘ (d.txAmbEquiv x).symm) (d.txAmbEquiv x t₀) c := by
  obtain ⟨c, hcfin, ω, hω, hexp⟩ := hθ.2 y hyss
  have hιc : Continuous ι := IsModuleTopology.continuous_of_linearMap ι
  have hω_pre : ι ⁻¹' ω ∈ 𝓝 (0 : CliffordAlgebra d.QW) :=
    hιc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hω)
  refine ⟨c ∘ E, hcfin.preimage E.injective.injOn, _, inter_mem hω_pre hι_exp,
    fun Z hZω hZc hZr u hu => ?_⟩
  set t : ↥(d.torusOf x) := (d.txAmbEquiv x).symm u
  have ht_eq : (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      (((t₀ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * expA F Z := by
    have : (((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by simp [t]
    exact this.trans hu
  obtain ⟨z, hft, hz⟩ := hZω.2 t ht_eq
  change f t = _
  rw [hft, hexp (ι Z) hZω.1 (hι_mem hZc) (hι_reg hZc hZr) z hz, ← finsum_comp_equiv E]
  refine finsum_congr fun O => ?_
  exact congrArg (c (E O) * ·) (hι_jHat O hZc hZr)

/-- Local germ expansion on `(txAmb x, lieTx x, cliffTraceBilin d.QW)` of the first `T_x`-slice
`t₁ ↦ θ(centProd (g', t₁, t₂))` at semisimple `t₁`. -/
theorem exists_hasGermExpansion_centProd_txFst (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {θ : ↥d.G → ℂ} (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ)
    {g' : ↥(d').G} (hg' : g' ∈ regularSet (d').G (d').lie)
    (t₁ : ↥(d.torusOf x)) (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {t₂ : ↥(d.torusOf x)} (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₂ : d.txAmbEquiv x t₂ ∈ regularSet (d.txAmb x) (d.lieTx x))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (g', (t₁, t₂)) = d.centProd hx (g', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    ∃ c, HasGermExpansion (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
      ((fun t => θ (d.centProd hx (g', (t, t₂)))) ∘ (d.txAmbEquiv x).symm)
      (d.txAmbEquiv x t₁) c := by
  have hyss := d.isSS_centProd hx g' t₁ t₂ hg'.1 ht₁ss ht₂.1
  -- Step 1: `g'` and `t₂` are regular, so their nilpotent orbit sets collapse to `{0}`
  have : Subsingleton (NilOrbit (grpCentralizer (d').G (g' : (d').ambientˣ))
      (lieCentralizer (d').lie ((g' : (d').ambientˣ) : (d').ambient))) :=
    subsingleton_nilOrbit_of_isLieAbelian
      (restrictForm_lieCentralizer_nondegenerate (d') g' hg'.1)
      (fun _ _ hc hn => bilin_eq_zero_of_commute_of_isNilpotent (d') hc hn) hg'.2
  have : Subsingleton (NilOrbit (grpCentralizer (d.txAmb x)
        ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTx x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))) :=
    subsingleton_nilOrbit_of_isLieAbelian
      (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t₂ ht₂.1)
      (fun _ _ hc hn => d.cliffTraceBilin_eq_zero_of_commute_of_isNilpotent hc hn) ht₂.2
  let E₀ := d.nilOrbitCentProd hx hxss g' t₁ t₂ hf₁ hf₂ ht₁ss ht₂.1 hcent
  let E : NilOrbit (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTx x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ≃
      NilOrbit (grpCentralizer d.G ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) :=
    { toFun := fun O₁ => E₀ (HypVAux.zeroOrbit _ _, (O₁, HypVAux.zeroOrbit _ _))
      invFun := fun O => (E₀.symm O).2.1
      left_inv := fun O₁ => by simp
      right_inv := fun O => by
        have h0 : (E₀.symm O).1 = HypVAux.zeroOrbit _ _ := Subsingleton.elim _ _
        have h2 : (E₀.symm O).2.2 = HypVAux.zeroOrbit _ _ := Subsingleton.elim _ _
        change E₀ (HypVAux.zeroOrbit _ _, ((E₀.symm O).2.1, HypVAux.zeroOrbit _ _)) = O
        rw [← h0, ← h2]; exact E₀.apply_symm_apply O }
  have hreg0' : IsRegularSS (lieCentralizer (d').lie ((g' : (d').ambientˣ) : (d').ambient)) 0 :=
    isRegularSS_zero_of_isLieAbelian hg'.2
  have hreg0₂ : IsRegularSS (lieCentralizer (d.lieTx x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) 0 :=
    isRegularSS_zero_of_isLieAbelian ht₂.2
  have hj0' : jHat (grpCentralizer (d').G (g' : (d').ambientˣ))
      (lieCentralizer (d').lie ((g' : (d').ambientˣ) : (d').ambient)) (d').bilin ψ
      (HypVAux.zeroOrbit _ _) (0 : (d').ambient) = 1 :=
    jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen (grpCentralizer (d').G (g' : (d').ambientˣ))
      _ _ ψ (restrictForm_lieCentralizer_nondegenerate (d') g' hg'.1)
      (isOpen_setOf_isRegularSS_lieCentralizer (d') g' hg'.1) (zero_mem _) hreg0'
  have hj0₂ : jHat (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTx x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (cliffTraceBilin d.QW) ψ (HypVAux.zeroOrbit _ _) (0 : CliffordAlgebra d.QW) = 1 :=
    jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen
      (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)) _ _ ψ
      (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t₂ ht₂.1)
      (d.isOpen_setOf_isRegularSS_lieTx_grpCentralizer_snd hx hxss g' t₁ t₂ hg'.1 hf₁ hf₂ ht₁ss
        ht₂.1 hcent) (zero_mem _) hreg0₂
  have hι_eq : ∀ Z : CliffordAlgebra d.QW,
      Φ (0 : (d').ambient) + (Z, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) 0) =
        LinearMap.inl F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV) Z := fun Z => by
    simp [map_zero]
  -- Step 2: invoke `hasGermExpansion_centProd_tx_core` along `Z ↦ (Z, 0)`
  refine d.hasGermExpansion_centProd_tx_core ψ hyss hθ _
    (LinearMap.inl F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) E
    (fun {Z} hZ => ?_) (fun {Z} hZ hZr => ?_) (fun O {Z} hZ hZr => ?_) ?_
  · refine mem_lieCentralizer.mpr ⟨⟨(mem_lieTx.mp (mem_lieCentralizer.mp hZ).1).1, zero_mem _⟩, ?_⟩
    rw [centProd_apply, Subgroup.coe_mul, Units.val_mul]
    have hΦ := (d.commute_lieTx_fixAmb hx (mem_lieCentralizer.mp hZ).1 (zero_mem _)
      ((g' : (d').ambientˣ) : (d').ambient)).symm
    have hΦ1 := congrArg Prod.fst hΦ.eq
    simp only [Prod.fst_mul] at hΦ1
    refine Prod.ext ?_ (by simp)
    simp only [LinearMap.inl_apply, Prod.fst_mul]
    change (Φ ((g' : (d').ambientˣ) : (d').ambient)).1 *
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Z =
      Z * ((Φ ((g' : (d').ambientˣ) : (d').ambient)).1 *
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    rw [mul_assoc, (mem_lieCentralizer.mp hZ).2, ← mul_assoc, hΦ1, mul_assoc]
  · rw [← hι_eq Z, d.isRegularSS_centProd_add_iff hx hxss g' t₁ t₂ hf₁ hf₂ ht₁ss ht₂.1 hcent
      (zero_mem _) hZ (zero_mem _)]
    exact ⟨hreg0', hZr, hreg0₂⟩
  · have hp := d.jHat_centProd_product hx ψ hxss g' t₁ t₂ hg'.1 hf₁ hf₂ ht₁ss ht₂.1 hcent
      (HypVAux.zeroOrbit _ _) O (HypVAux.zeroOrbit _ _)
      (zero_mem _) hreg0' hZ hZr (zero_mem _) hreg0₂
    rw [hι_eq Z, hj0', hj0₂, one_mul, mul_one] at hp
    exact hp
  · have h1 := eventually_map_expA (F := F) (A := d.ambient)
      (LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) (fun p n => Prod.pow_fst p n)
    have h2 := eventually_map_expA (F := F) (A := d.ambient)
      (LinearMap.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) (fun p n => Prod.pow_snd p n)
    have hc : Continuous (LinearMap.inl F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) :=
      IsModuleTopology.continuous_of_linearMap _
    filter_upwards [hc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact inter_mem h1 h2)]
      with Z ⟨hZ1, hZ2⟩ t ht
    refine ⟨d.centProd hx (g', (t, t₂)), rfl, ?_⟩
    have hexpZ : expA F ((Z, (0 : CliffordAlgebra d.QV)) : d.ambient) = (expA F Z, 1) :=
      Prod.ext hZ1 (hZ2.trans (expA_zero_eq_one F))
    rw [centProd_apply, centProd_apply, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_mul,
      Units.val_mul, LinearMap.inl_apply, hexpZ]
    refine Prod.ext ?_ (by simp only [Prod.snd_mul, mul_one]; rfl)
    simp only [Prod.fst_mul]
    change (Φ ((g' : (d').ambientˣ) : (d').ambient)).1 *
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      (Φ ((g' : (d').ambientˣ) : (d').ambient)).1 *
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * expA F Z
    rw [ht, mul_assoc]

/-- Local germ expansion on `(txAmb x, lieTx x, cliffTraceBilin d.QW)` of the second `T_x`-slice
`t₂ ↦ θ(centProd (g', t₁, t₂))` at semisimple `t₂`. -/
theorem exists_hasGermExpansion_centProd_txSnd (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {θ : ↥d.G → ℂ} (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ)
    {g' : ↥(d').G} (hg' : g' ∈ regularSet (d').G (d').lie)
    {t₁ : ↥(d.torusOf x)} (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ : d.txAmbEquiv x t₁ ∈ regularSet (d.txAmb x) (d.lieTx x))
    (t₂ : ↥(d.torusOf x)) (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (g', (t₁, t₂)) = d.centProd hx (g', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    ∃ c, HasGermExpansion (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
      ((fun t => θ (d.centProd hx (g', (t₁, t)))) ∘ (d.txAmbEquiv x).symm)
      (d.txAmbEquiv x t₂) c := by
  set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  have hj_inj : Function.Injective j :=
    map_injective_of_injective _
      (injective_of_isNondeg (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg)
  have hyss := d.isSS_centProd hx g' t₁ t₂ hg'.1 ht₁.1 ht₂ss
  -- Step 1: `g'` and `t₁` are regular, so their nilpotent orbit sets collapse to `{0}`
  have : Subsingleton (NilOrbit (grpCentralizer (d').G (g' : (d').ambientˣ))
      (lieCentralizer (d').lie ((g' : (d').ambientˣ) : (d').ambient))) :=
    subsingleton_nilOrbit_of_isLieAbelian
      (restrictForm_lieCentralizer_nondegenerate (d') g' hg'.1)
      (fun _ _ hc hn => bilin_eq_zero_of_commute_of_isNilpotent (d') hc hn) hg'.2
  have : Subsingleton (NilOrbit (grpCentralizer (d.txAmb x)
        ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTx x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))) :=
    subsingleton_nilOrbit_of_isLieAbelian
      (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t₁ ht₁.1)
      (fun _ _ hc hn => d.cliffTraceBilin_eq_zero_of_commute_of_isNilpotent hc hn) ht₁.2
  let E₀ := d.nilOrbitCentProd hx hxss g' t₁ t₂ hf₁ hf₂ ht₁.1 ht₂ss hcent
  let E : NilOrbit (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTx x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ≃
      NilOrbit (grpCentralizer d.G ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) :=
    { toFun := fun O₂ => E₀ (HypVAux.zeroOrbit _ _, (HypVAux.zeroOrbit _ _, O₂))
      invFun := fun O => (E₀.symm O).2.2
      left_inv := fun O₂ => by simp
      right_inv := fun O => by
        have h0 : (E₀.symm O).1 = HypVAux.zeroOrbit _ _ := Subsingleton.elim _ _
        have h1 : (E₀.symm O).2.1 = HypVAux.zeroOrbit _ _ := Subsingleton.elim _ _
        change E₀ (HypVAux.zeroOrbit _ _, (HypVAux.zeroOrbit _ _, (E₀.symm O).2.2)) = O
        rw [← h0, ← h1]; exact E₀.apply_symm_apply O }
  have hreg0' : IsRegularSS (lieCentralizer (d').lie ((g' : (d').ambientˣ) : (d').ambient)) 0 :=
    isRegularSS_zero_of_isLieAbelian hg'.2
  have hreg0₁ : IsRegularSS (lieCentralizer (d.lieTx x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) 0 :=
    isRegularSS_zero_of_isLieAbelian ht₁.2
  have hj0' : jHat (grpCentralizer (d').G (g' : (d').ambientˣ))
      (lieCentralizer (d').lie ((g' : (d').ambientˣ) : (d').ambient)) (d').bilin ψ
      (HypVAux.zeroOrbit _ _) (0 : (d').ambient) = 1 :=
    jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen (grpCentralizer (d').G (g' : (d').ambientˣ))
      _ _ ψ (restrictForm_lieCentralizer_nondegenerate (d') g' hg'.1)
      (isOpen_setOf_isRegularSS_lieCentralizer (d') g' hg'.1) (zero_mem _) hreg0'
  have hj0₁ : jHat (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTx x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (cliffTraceBilin d.QW) ψ (HypVAux.zeroOrbit _ _) (0 : CliffordAlgebra d.QW) = 1 :=
    jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen
      (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)) _ _ ψ
      (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t₁ ht₁.1)
      (d.isOpen_setOf_isRegularSS_lieTx_grpCentralizer hx hxss g' t₁ t₂ hg'.1 hf₁ hf₂ ht₁.1
        ht₂ss hcent) (zero_mem _) hreg0₁
  let ι : CliffordAlgebra d.QW →ₗ[F] d.ambient :=
    (LinearMap.inr F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)).comp j.toLinearMap
  have hι_eq : ∀ Z : CliffordAlgebra d.QW,
      Φ (0 : (d').ambient) + (0, j Z) = ι Z := fun Z => by simp [ι, map_zero]
  -- Step 2: invoke `hasGermExpansion_centProd_tx_core` along `Z ↦ (0, j Z)`
  refine d.hasGermExpansion_centProd_tx_core ψ hyss hθ _ ι E
    (fun {Z} hZ => ?_) (fun {Z} hZ hZr => ?_) (fun O {Z} hZ hZr => ?_) ?_
  · refine mem_lieCentralizer.mpr
      ⟨⟨zero_mem _, map_mem_gspin_of_isNondeg _ d.nondeg
          (mem_lieTx.mp (mem_lieCentralizer.mp hZ).1).1⟩,
        ?_⟩
    rw [centProd_apply, Subgroup.coe_mul, Units.val_mul]
    have hΦ := (d.commute_lieTx_fixAmb hx (zero_mem _) (mem_lieCentralizer.mp hZ).1
      ((g' : (d').ambientˣ) : (d').ambient)).symm
    have hΦ2 := congrArg Prod.snd hΦ.eq
    simp only [Prod.snd_mul] at hΦ2
    refine Prod.ext (by simp [ι]) ?_
    simp only [ι, LinearMap.comp_apply, LinearMap.inr_apply, AlgHom.toLinearMap_apply, Prod.snd_mul]
    change (Φ ((g' : (d').ambientˣ) : (d').ambient)).2 *
        j (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * j Z =
      j Z * ((Φ ((g' : (d').ambientˣ) : (d').ambient)).2 *
        j (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    have ht2Z : j (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * j Z =
        j Z * j (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      rw [← map_mul, ← map_mul, (mem_lieCentralizer.mp hZ).2]
    rw [mul_assoc, ht2Z, ← mul_assoc, hΦ2, mul_assoc]
  · rw [← hι_eq Z, d.isRegularSS_centProd_add_iff hx hxss g' t₁ t₂ hf₁ hf₂ ht₁.1 ht₂ss hcent
      (zero_mem _) (zero_mem _) hZ]
    exact ⟨hreg0', hreg0₁, hZr⟩
  · have hp := d.jHat_centProd_product hx ψ hxss g' t₁ t₂ hg'.1 hf₁ hf₂ ht₁.1 ht₂ss hcent
      (HypVAux.zeroOrbit _ _) (HypVAux.zeroOrbit _ _) O
      (zero_mem _) hreg0' (zero_mem _) hreg0₁ hZ hZr
    rw [hι_eq Z, hj0', hj0₁, one_mul, one_mul] at hp
    exact hp
  · have h1 := eventually_map_expA (F := F) (A := d.ambient)
      (LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) (fun p n => Prod.pow_fst p n)
    have h2 := eventually_map_expA (F := F) (A := d.ambient)
      (LinearMap.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) (fun p n => Prod.pow_snd p n)
    have hc : Continuous ι := IsModuleTopology.continuous_of_linearMap ι
    have hexpj : ∀ Z, j (expA F Z) = expA F (j Z) := map_expA_of_algHom_injective j hj_inj
    filter_upwards [hc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact inter_mem h1 h2)]
      with Z ⟨hZ1, hZ2⟩ t ht
    refine ⟨d.centProd hx (g', (t₁, t)), rfl, ?_⟩
    have hexpZ : expA F (ι Z) = (1, j (expA F Z)) :=
      Prod.ext (hZ1.trans (expA_zero_eq_one F)) (hZ2.trans (hexpj Z).symm)
    rw [centProd_apply, centProd_apply, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_mul,
      Units.val_mul, hexpZ]
    refine Prod.ext (by simp only [Prod.fst_mul, mul_one]; rfl) ?_
    simp only [Prod.snd_mul]
    change (Φ ((g' : (d').ambientˣ) : (d').ambient)).2 *
        j (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      (Φ ((g' : (d').ambientˣ) : (d').ambient)).2 *
        j (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * j (expA F Z)
    rw [ht, map_mul, mul_assoc]

omit [IsUltrametricDist F] in
/-- Shared helper: `centProd (g', s t₁ s⁻¹, t₂) = centProd (1, s, 1) * centProd (g', t₁, t₂) * ...`
and its `t₂` twin, for conjugation invariance of slices and of `η_x^G`. -/
private theorem centProd_conj_txFst (g' : ↥(d').G) (s t₁ t₂ : ↥(d.torusOf x)) :
    d.centProd hx (g', (s * t₁ * s⁻¹, t₂)) =
      d.centProd hx (1, (s, 1)) * d.centProd hx (g', (t₁, t₂)) *
        (d.centProd hx (1, (s, 1)))⁻¹ := by
  rw [← map_inv, ← map_mul, ← map_mul]; congr 1; ext <;> simp

omit [IsUltrametricDist F] in
private theorem centProd_conj_txSnd (g' : ↥(d').G) (s t₁ t₂ : ↥(d.torusOf x)) :
    d.centProd hx (g', (t₁, s * t₂ * s⁻¹)) =
      d.centProd hx (1, (1, s)) * d.centProd hx (g', (t₁, t₂)) *
        (d.centProd hx (1, (1, s)))⁻¹ := by
  rw [← map_inv, ← map_mul, ← map_mul]; congr 1; ext <;> simp

/-- Shared helper for multiplying a `T_x`-slice germ expansion by `t ↦ √(η_x^G(centProd (p t)))`. -/
private theorem exists_hasGermExpansion_tx_mul_sqrt_descentJac (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {f : ↥(d.torusOf x) → ℂ} {t₀ : ↥(d.torusOf x)}
    (p : ↥(d.torusOf x) → ↥(d').G × (↥(d.torusOf x) × ↥(d.torusOf x))) (hp : Continuous p)
    (hη : descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
      ((d.centProd hx (p t₀) : ↥d.G) : d.ambientˣ) ≠ 0)
    (hexp : ∃ c, HasGermExpansion (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
      (f ∘ (d.txAmbEquiv x).symm) (d.txAmbEquiv x t₀) c) :
    ∃ c, HasGermExpansion (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
      ((fun t => (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
          ((d.centProd hx (p t) : ↥d.G) : d.ambientˣ)) : ℂ) * f t) ∘ (d.txAmbEquiv x).symm)
      (d.txAmbEquiv x t₀) c := by
  obtain ⟨c, hc⟩ := hexp
  have hsymm_cont : Continuous (d.txAmbEquiv x).symm := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff,
      Topology.IsInducing.subtypeVal.continuous_iff]
    have hval : (fun u : ↥(d.txAmb x) =>
        (((d.txAmbEquiv x).symm u : ↥(d.torusOf x)) : ↥(GSpin d.QW)) : ↥(d.txAmb x) →
          (CliffordAlgebra d.QW)ˣ) = Subtype.val := by
      funext u
      exact (d.coe_txAmbEquiv x ((d.txAmbEquiv x).symm u)).symm.trans
        (congrArg Subtype.val ((d.txAmbEquiv x).apply_symm_apply u))
    simpa [Function.comp_def, hval] using continuous_subtypeVal
  have hcont : Continuous (p ∘ (d.txAmbEquiv x).symm) := hp.comp hsymm_cont
  have hev0 := (hcont.continuousAt (x := d.txAmbEquiv x t₀)).eventually
    (by
      rw [Function.comp_apply, MulEquiv.symm_apply_apply]
      exact d.eventually_sqrt_descentJac_centProd_eq hx hxss (p t₀) hη)
  have hev : ∀ᶠ u in 𝓝 (d.txAmbEquiv x t₀),
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
        ((d.centProd hx (p ((d.txAmbEquiv x).symm u)) : ↥d.G) : d.ambientˣ)) : ℂ) =
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
        ((d.centProd hx (p ((d.txAmbEquiv x).symm (d.txAmbEquiv x t₀))) : ↥d.G) :
          d.ambientˣ)) : ℂ) := by
    filter_upwards [hev0] with u hu
    simpa [MulEquiv.symm_apply_apply] using hu
  exact ⟨_, hc.mul_of_eventually_eq hev⟩

/-- **Slices in the first `T_x` variable `Y₁` are Lie quasi-characters** on `(txAmb x, lieTx x)`
for `cliffTraceBilin d.QW` (Beuzart-Plessis, Astérisque 418, Prop. 4.1.1(vi), §5.7, §11.6;
Waldspurger 2010, §4.3). -/
theorem sliceTxFst_isLieQuasiCharacter
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ ω : Set (CliffordAlgebra d.QW),
      IsOpen (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) →
      IsClosed (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) →
      (∀ s : ↥(d.torusOf x), ∀ Y ∈ ω,
        (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) ∈ ω) →
      (∀ Y ∈ ω, ∃ s : ↥(d.torusOf x), ∃ Z ∈ ω₀,
        Y = (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Z *
          ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW)) →
      ∀ (ψ : NontrivialAddChar F) {θ : ↥d.G → ℂ}, IsQuasiCharacter d.G d.lie d.bilin ψ θ →
      ∀ {g' : ↥(d').G}, g' ∈ regularSet (d').G (d').lie →
      ∀ {t₂ : ↥(d.torusOf x)}, fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x →
      d.txAmbEquiv x t₂ ∈ regularSet (d.txAmb x) (d.lieTx x) →
      (∀ (t₁ : ↥(d.torusOf x)) (Y₁ : ↥(d.lieTx x)), (Y₁ : CliffordAlgebra d.QW) ∈ ω →
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
          ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
            expA F (Y₁ : CliffordAlgebra d.QW) →
        ∀ g : ↥d.G, g * d.centProd hx (g', (t₁, t₂)) = d.centProd hx (g', (t₁, t₂)) * g →
          g * d.diag x = d.diag x * g) →
      IsLieQuasiCharacter (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
        (d.descendTx x ω fun t₁ => θ (d.centProd hx (g', (t₁, t₂)))) := by
  obtain ⟨ω₁, hω₁, hdesc⟩ := d.exists_nhds_isLieQuasiCharacter_descendTx hxss
  obtain ⟨ω₂, hω₂, hloc⟩ := d.exists_nhds_mul_expA_conj_tx hxss
  refine ⟨ω₁ ∩ ω₂, inter_mem hω₁ hω₂,
    fun ω hωo hωc hωinv hsmall ψ θ hθ g' hg' t₂ hf₂ ht₂ hcent => ?_⟩
  have hsmall₁ : ∀ Y ∈ ω, ∃ s : ↥(d.torusOf x), ∃ Z ∈ ω₁, _ :=
    fun Y hY => let ⟨s, Z, hZ, h⟩ := hsmall Y hY; ⟨s, Z, hZ.1, h⟩
  have hfix : ∀ (t₁ : ↥(d.torusOf x)) (Y₁ : ↥(d.lieTx x)), (Y₁ : CliffordAlgebra d.QW) ∈ ω →
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          expA F (Y₁ : CliffordAlgebra d.QW) →
      fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x := fun t₁ Y₁ hY₁ ht₁ => by
    obtain ⟨s, Z, hZ, hYeq⟩ := hsmall _ hY₁
    obtain ⟨t', ht', -, -, ht'fix, -⟩ := hloc _ Y₁.property ⟨s, Z, hZ.2, hYeq⟩
    have : t₁ = t' := Subtype.ext (Subtype.ext (Units.ext (ht₁.trans ht'.symm)))
    exact this ▸ ht'fix
  refine hdesc ω hωo hωc hωinv hsmall₁ ψ _ (fun s t₁ Y₁ hY₁ ht₁ ht₁reg => ?_)
    (fun t₁ Y₁ hY₁ ht₁ ht₁ss => ?_)
  · rw [d.centProd_conj_txFst hx g' s t₁ t₂]
    exact hθ.1 _ _ (d.isRegularSS_centProd hx hxss (hfix t₁ Y₁ hY₁ ht₁) hf₂
      (hcent t₁ Y₁ hY₁ ht₁) hg' ht₁reg ht₂)
  · exact d.exists_hasGermExpansion_centProd_txFst hx ψ hxss hθ hg' t₁ (hfix t₁ Y₁ hY₁ ht₁) ht₁ss
      hf₂ ht₂ (hcent t₁ Y₁ hY₁ ht₁)

/-- **Slices in the second `T_x` variable `Y₂` are Lie quasi-characters** on `(txAmb x, lieTx x)`
for `cliffTraceBilin d.QW` (symmetric twin of `sliceTxFst_isLieQuasiCharacter`). -/
theorem sliceTxSnd_isLieQuasiCharacter
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ ω : Set (CliffordAlgebra d.QW),
      IsOpen (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) →
      IsClosed (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) →
      (∀ s : ↥(d.torusOf x), ∀ Y ∈ ω,
        (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) ∈ ω) →
      (∀ Y ∈ ω, ∃ s : ↥(d.torusOf x), ∃ Z ∈ ω₀,
        Y = (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Z *
          ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW)) →
      ∀ (ψ : NontrivialAddChar F) {θ : ↥d.G → ℂ}, IsQuasiCharacter d.G d.lie d.bilin ψ θ →
      ∀ {g' : ↥(d').G}, g' ∈ regularSet (d').G (d').lie →
      ∀ {t₁ : ↥(d.torusOf x)}, fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x →
      d.txAmbEquiv x t₁ ∈ regularSet (d.txAmb x) (d.lieTx x) →
      (∀ (t₂ : ↥(d.torusOf x)) (Y₂ : ↥(d.lieTx x)), (Y₂ : CliffordAlgebra d.QW) ∈ ω →
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
          ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
            expA F (Y₂ : CliffordAlgebra d.QW) →
        ∀ g : ↥d.G, g * d.centProd hx (g', (t₁, t₂)) = d.centProd hx (g', (t₁, t₂)) * g →
          g * d.diag x = d.diag x * g) →
      IsLieQuasiCharacter (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
        (d.descendTx x ω fun t₂ => θ (d.centProd hx (g', (t₁, t₂)))) := by
  obtain ⟨ω₁, hω₁, hdesc⟩ := d.exists_nhds_isLieQuasiCharacter_descendTx hxss
  obtain ⟨ω₂, hω₂, hloc⟩ := d.exists_nhds_mul_expA_conj_tx hxss
  refine ⟨ω₁ ∩ ω₂, inter_mem hω₁ hω₂,
    fun ω hωo hωc hωinv hsmall ψ θ hθ g' hg' t₁ hf₁ ht₁ hcent => ?_⟩
  have hsmall₁ : ∀ Y ∈ ω, ∃ s : ↥(d.torusOf x), ∃ Z ∈ ω₁, _ :=
    fun Y hY => let ⟨s, Z, hZ, h⟩ := hsmall Y hY; ⟨s, Z, hZ.1, h⟩
  have hfix : ∀ (t₂ : ↥(d.torusOf x)) (Y₂ : ↥(d.lieTx x)), (Y₂ : CliffordAlgebra d.QW) ∈ ω →
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          expA F (Y₂ : CliffordAlgebra d.QW) →
      fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x := fun t₂ Y₂ hY₂ ht₂ => by
    obtain ⟨s, Z, hZ, hYeq⟩ := hsmall _ hY₂
    obtain ⟨t', ht', -, -, ht'fix, -⟩ := hloc _ Y₂.property ⟨s, Z, hZ.2, hYeq⟩
    have : t₂ = t' := Subtype.ext (Subtype.ext (Units.ext (ht₂.trans ht'.symm)))
    exact this ▸ ht'fix
  refine hdesc ω hωo hωc hωinv hsmall₁ ψ _ (fun s t₂ Y₂ hY₂ ht₂ ht₂reg => ?_)
    (fun t₂ Y₂ hY₂ ht₂ ht₂ss => ?_)
  · rw [d.centProd_conj_txSnd hx g' s t₁ t₂]
    exact hθ.1 _ _ (d.isRegularSS_centProd hx hxss hf₁ (hfix t₂ Y₂ hY₂ ht₂)
      (hcent t₂ Y₂ hY₂ ht₂) hg' ht₁ ht₂reg)
  · exact d.exists_hasGermExpansion_centProd_txSnd hx ψ hxss hθ hg' hf₁ ht₁ t₂
      (hfix t₂ Y₂ hY₂ ht₂) ht₂ss (hcent t₂ Y₂ hY₂ ht₂)

/-- **`Y₁`-slices of `(η_x^G)^{1/2} θ` are Lie quasi-characters** on `(txAmb x, lieTx x)` for
`cliffTraceBilin d.QW`. -/
theorem sliceTxFst_mul_sqrt_descentJac_isLieQuasiCharacter
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ ω : Set (CliffordAlgebra d.QW),
      IsOpen (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) →
      IsClosed (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) →
      (∀ s : ↥(d.torusOf x), ∀ Y ∈ ω,
        (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) ∈ ω) →
      (∀ Y ∈ ω, ∃ s : ↥(d.torusOf x), ∃ Z ∈ ω₀,
        Y = (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Z *
          ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW)) →
      ∀ (ψ : NontrivialAddChar F) {θ : ↥d.G → ℂ}, IsQuasiCharacter d.G d.lie d.bilin ψ θ →
      ∀ {g' : ↥(d').G}, g' ∈ regularSet (d').G (d').lie →
      ∀ {t₂ : ↥(d.torusOf x)}, fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x →
      d.txAmbEquiv x t₂ ∈ regularSet (d.txAmb x) (d.lieTx x) →
      (∀ (t₁ : ↥(d.torusOf x)) (Y₁ : ↥(d.lieTx x)), (Y₁ : CliffordAlgebra d.QW) ∈ ω →
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
          ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
            expA F (Y₁ : CliffordAlgebra d.QW) →
        (∀ g : ↥d.G, g * d.centProd hx (g', (t₁, t₂)) = d.centProd hx (g', (t₁, t₂)) * g →
          g * d.diag x = d.diag x * g) ∧
        descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
          ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) ≠ 0) →
      IsLieQuasiCharacter (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
        (d.descendTx x ω fun t₁ =>
          (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
            ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) : ℂ) *
          θ (d.centProd hx (g', (t₁, t₂)))) := by
  obtain ⟨ω₁, hω₁, hdesc⟩ := d.exists_nhds_isLieQuasiCharacter_descendTx hxss
  obtain ⟨ω₂, hω₂, hloc⟩ := d.exists_nhds_mul_expA_conj_tx hxss
  refine ⟨ω₁ ∩ ω₂, inter_mem hω₁ hω₂,
    fun ω hωo hωc hωinv hsmall ψ θ hθ g' hg' t₂ hf₂ ht₂ hgood => ?_⟩
  have hsmall₁ : ∀ Y ∈ ω, ∃ s : ↥(d.torusOf x), ∃ Z ∈ ω₁, _ :=
    fun Y hY => let ⟨s, Z, hZ, h⟩ := hsmall Y hY; ⟨s, Z, hZ.1, h⟩
  have hfix : ∀ (t₁ : ↥(d.torusOf x)) (Y₁ : ↥(d.lieTx x)), (Y₁ : CliffordAlgebra d.QW) ∈ ω →
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          expA F (Y₁ : CliffordAlgebra d.QW) →
      fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x := fun t₁ Y₁ hY₁ ht₁ => by
    obtain ⟨s, Z, hZ, hYeq⟩ := hsmall _ hY₁
    obtain ⟨t', ht', -, -, ht'fix, -⟩ := hloc _ Y₁.property ⟨s, Z, hZ.2, hYeq⟩
    have : t₁ = t' := Subtype.ext (Subtype.ext (Units.ext (ht₁.trans ht'.symm)))
    exact this ▸ ht'fix
  refine hdesc ω hωo hωc hωinv hsmall₁ ψ _ (fun s t₁ Y₁ hY₁ ht₁ ht₁reg => ?_)
    (fun t₁ Y₁ hY₁ ht₁ ht₁ss => ?_)
  · rw [d.centProd_conj_txFst hx g' s t₁ t₂, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      descentJac_conj d.lie (fun X hX => d.conj_mem_lie _ hX)
        (fun X hX => d.conj_mem_lie (d.centProd hx (1, (s, 1)))⁻¹ hX)
        (d.commute_centProd_diag hx hxss (1, (s, 1))),
      hθ.1 _ _ (d.isRegularSS_centProd hx hxss (hfix t₁ Y₁ hY₁ ht₁) hf₂
        (hgood t₁ Y₁ hY₁ ht₁).1 hg' ht₁reg ht₂)]
  · exact d.exists_hasGermExpansion_tx_mul_sqrt_descentJac hx ψ hxss
      (fun t => (g', (t, t₂))) (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      (hgood t₁ Y₁ hY₁ ht₁).2
      (d.exists_hasGermExpansion_centProd_txFst hx ψ hxss hθ hg' t₁ (hfix t₁ Y₁ hY₁ ht₁) ht₁ss
        hf₂ ht₂ (hgood t₁ Y₁ hY₁ ht₁).1)

/-- **`Y₂`-slices of `(η_x^G)^{1/2} θ` are Lie quasi-characters** on `(txAmb x, lieTx x)` for
`cliffTraceBilin d.QW`. -/
theorem sliceTxSnd_mul_sqrt_descentJac_isLieQuasiCharacter
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ ω : Set (CliffordAlgebra d.QW),
      IsOpen (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) →
      IsClosed (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) →
      (∀ s : ↥(d.torusOf x), ∀ Y ∈ ω,
        (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) ∈ ω) →
      (∀ Y ∈ ω, ∃ s : ↥(d.torusOf x), ∃ Z ∈ ω₀,
        Y = (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Z *
          ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW)) →
      ∀ (ψ : NontrivialAddChar F) {θ : ↥d.G → ℂ}, IsQuasiCharacter d.G d.lie d.bilin ψ θ →
      ∀ {g' : ↥(d').G}, g' ∈ regularSet (d').G (d').lie →
      ∀ {t₁ : ↥(d.torusOf x)}, fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x →
      d.txAmbEquiv x t₁ ∈ regularSet (d.txAmb x) (d.lieTx x) →
      (∀ (t₂ : ↥(d.torusOf x)) (Y₂ : ↥(d.lieTx x)), (Y₂ : CliffordAlgebra d.QW) ∈ ω →
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
          ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
            expA F (Y₂ : CliffordAlgebra d.QW) →
        (∀ g : ↥d.G, g * d.centProd hx (g', (t₁, t₂)) = d.centProd hx (g', (t₁, t₂)) * g →
          g * d.diag x = d.diag x * g) ∧
        descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
          ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) ≠ 0) →
      IsLieQuasiCharacter (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
        (d.descendTx x ω fun t₂ =>
          (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
            ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) : ℂ) *
          θ (d.centProd hx (g', (t₁, t₂)))) := by
  obtain ⟨ω₁, hω₁, hdesc⟩ := d.exists_nhds_isLieQuasiCharacter_descendTx hxss
  obtain ⟨ω₂, hω₂, hloc⟩ := d.exists_nhds_mul_expA_conj_tx hxss
  refine ⟨ω₁ ∩ ω₂, inter_mem hω₁ hω₂,
    fun ω hωo hωc hωinv hsmall ψ θ hθ g' hg' t₁ hf₁ ht₁ hgood => ?_⟩
  have hsmall₁ : ∀ Y ∈ ω, ∃ s : ↥(d.torusOf x), ∃ Z ∈ ω₁, _ :=
    fun Y hY => let ⟨s, Z, hZ, h⟩ := hsmall Y hY; ⟨s, Z, hZ.1, h⟩
  have hfix : ∀ (t₂ : ↥(d.torusOf x)) (Y₂ : ↥(d.lieTx x)), (Y₂ : CliffordAlgebra d.QW) ∈ ω →
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          expA F (Y₂ : CliffordAlgebra d.QW) →
      fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x := fun t₂ Y₂ hY₂ ht₂ => by
    obtain ⟨s, Z, hZ, hYeq⟩ := hsmall _ hY₂
    obtain ⟨t', ht', -, -, ht'fix, -⟩ := hloc _ Y₂.property ⟨s, Z, hZ.2, hYeq⟩
    have : t₂ = t' := Subtype.ext (Subtype.ext (Units.ext (ht₂.trans ht'.symm)))
    exact this ▸ ht'fix
  refine hdesc ω hωo hωc hωinv hsmall₁ ψ _ (fun s t₂ Y₂ hY₂ ht₂ ht₂reg => ?_)
    (fun t₂ Y₂ hY₂ ht₂ ht₂ss => ?_)
  · rw [d.centProd_conj_txSnd hx g' s t₁ t₂, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      descentJac_conj d.lie (fun X hX => d.conj_mem_lie _ hX)
        (fun X hX => d.conj_mem_lie (d.centProd hx (1, (1, s)))⁻¹ hX)
        (d.commute_centProd_diag hx hxss (1, (1, s))),
      hθ.1 _ _ (d.isRegularSS_centProd hx hxss hf₁ (hfix t₂ Y₂ hY₂ ht₂)
        (hgood t₂ Y₂ hY₂ ht₂).1 hg' ht₁ ht₂reg)]
  · exact d.exists_hasGermExpansion_tx_mul_sqrt_descentJac hx ψ hxss
      (fun t => (g', (t₁, t))) (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (hgood t₂ Y₂ hY₂ ht₂).2
      (d.exists_hasGermExpansion_centProd_txSnd hx ψ hxss hθ hg' hf₁ ht₁ t₂
        (hfix t₂ Y₂ hY₂ ht₂) ht₂ss (hgood t₂ Y₂ hY₂ ht₂).1)

/-! ## 5. Central-scalar equivariance of `descendTx` slices -/

/-- Any open `T_x`-invariant subset `ω ⊆ 𝔱_x` that is compact modulo conjugation is stable under
addition of sufficiently small central scalars `r · 1`. -/
theorem exists_nhds_add_algebraMap_mem_iff {ω : Set (CliffordAlgebra d.QW)}
    (hωo : IsOpen (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)))
    (hωinv : ∀ s : ↥(d.torusOf x), ∀ Y ∈ ω,
      (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
        ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW) ∈ ω)
    (hK : ∃ K : Set ↥(d.lieTx x), IsCompact K ∧ (∀ Y ∈ K, (Y : CliffordAlgebra d.QW) ∈ ω) ∧
      ∀ Y : ↥(d.lieTx x), (Y : CliffordAlgebra d.QW) ∈ ω →
        ∃ s : ↥(d.torusOf x), ∃ k ∈ K,
          (Y : CliffordAlgebra d.QW) =
            (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
              (k : CliffordAlgebra d.QW) *
              ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
                CliffordAlgebra d.QW)) :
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
  have hbox : ∀ k ∈ K, ∃ U ∈ 𝓝 (0 : F), ∃ V ∈ 𝓝 k,
      U ×ˢ V ⊆ φ ⁻¹' (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) := fun k hk => by
    have hmem : ((0 : F), k) ∈ φ ⁻¹' (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) := by
      change (k : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) 0 ∈ ω
      rw [map_zero, add_zero]; exact hKω k hk
    exact mem_nhds_prod_iff.mp (hopen.mem_nhds hmem)
  -- Step 1: compact cover of `K` yields a uniform neighbourhood `U₀ ∋ 0` with `K + U₀ · 1 ⊆ ω`
  have hU_ex : ∃ U₀ ∈ 𝓝 (0 : F), ∀ r ∈ U₀, ∀ k ∈ K,
      (k : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r ∈ ω := by
    have hbox' : ∀ k : ↥(d.lieTx x), k ∈ K →
        ∃ U ∈ 𝓝 (0 : F), ∃ V ∈ 𝓝 k,
          U ×ˢ V ⊆ φ ⁻¹' (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) := hbox
    choose! U' hU' V' hV' hUV' using hbox'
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
    have hconj_a : (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
        algebraMap F (CliffordAlgebra d.QW) a *
        ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW) = algebraMap F (CliffordAlgebra d.QW) a := by
      have hi : ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW) =
          ((((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) := rfl
      rw [hi, mul_assoc, Algebra.commutes, ← mul_assoc, Units.mul_inv, one_mul]
    have hsum : (Z : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) a =
        (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          ((k : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) a) *
          ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) := by
      rw [mul_add, add_mul, hconj_a, ← hZk]
    rw [hsum]
    exact hωinv s _ (hU₀K a ha k hkK)
  refine ⟨fun h => ?_, hfwd r hr Y⟩
  have h1 := hfwd (-r) hrn (Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩) h
  simpa [map_neg, add_assoc] using h1

/-- Shared core for central-scalar equivariance of `descendTx` slices. -/
private theorem descendTx_add_algebraMap_core {ω : Set (CliffordAlgebra d.QW)} {U : Set F}
    (hωadd : ∀ r ∈ U, ∀ Y : ↥(d.lieTx x),
      (Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r ∈ ω ↔
        (Y : CliffordAlgebra d.QW) ∈ ω)
    {r : F} (hrU : r ∈ U) {c : Fˣ} (hc : (c : F) = expA F r)
    {Y : ↥(d.lieTx x)}
    (hadd : expA F ((Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r) =
      expA F (Y : CliffordAlgebra d.QW) * algebraMap F (CliffordAlgebra d.QW) (expA F r))
    (f : ↥(d.torusOf x) → ℂ) (lam : ℂ)
    (hf : (Y : CliffordAlgebra d.QW) ∈ ω → ∃ t : ↥(d.torusOf x),
      (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * expA F (Y : CliffordAlgebra d.QW) ∧
      f (d.txScalar x c * t) = lam * f t) :
    d.descendTx x ω f (Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩) =
      lam * d.descendTx x ω f Y := by
  have hYadd : ((Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩ :
      ↥(d.lieTx x)) : CliffordAlgebra d.QW) =
      (Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r := rfl
  by_cases hYω : (Y : CliffordAlgebra d.QW) ∈ ω
  · have hYrω : ((Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩ :
        ↥(d.lieTx x)) : CliffordAlgebra d.QW) ∈ ω := by
      rw [hYadd]; exact (hωadd r hrU Y).mpr hYω
    obtain ⟨t, ht, hft⟩ := hf hYω
    have ht' : (((d.txScalar x c * t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) =
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          expA F ((Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩ :
            ↥(d.lieTx x)) : CliffordAlgebra d.QW) := by
      rw [hYadd, hadd, ← hc, ← mul_assoc, ← ht]
      change algebraMap F (CliffordAlgebra d.QW) (c : F) *
          (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          algebraMap F (CliffordAlgebra d.QW) (c : F)
      exact Algebra.commutes (c : F) _
    rw [d.descendTx_eq f hYrω ht', d.descendTx_eq f hYω ht, hft]
  · have hYrω : ((Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩ :
        ↥(d.lieTx x)) : CliffordAlgebra d.QW) ∉ ω := by
      rw [hYadd]; exact mt (hωadd r hrU Y).mp hYω
    rw [d.descendTx_of_notMem f hYrω, d.descendTx_of_notMem f hYω, mul_zero]

omit [IsUltrametricDist F] in
/-- Regularity in `T_x` of `t = x e^Y` from regularity of `Y` in `𝔱_x` when `Commute W t ↔
Commute W x ∧ Commute W Y`. -/
private theorem mem_regularSet_tx_of_commute_iff {t : ↥(d.torusOf x)} {Y : ↥(d.lieTx x)}
    (htc : ∀ W : CliffordAlgebra d.QW,
      Commute W (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ↔
        Commute W ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
        Commute W (Y : CliffordAlgebra d.QW))
    (htss : IsSS F (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hYr : IsRegularSS (d.lieTx x) (Y : CliffordAlgebra d.QW)) :
    d.txAmbEquiv x t ∈ regularSet (d.txAmb x) (d.lieTx x) := by
  have h𝔤 : lieCentralizer (d.lieTx x) (Y : CliffordAlgebra d.QW) =
      lieCentralizer (d.lieTx x)
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    ext W
    simp only [mem_lieCentralizer]
    refine and_congr_right fun hW => ?_
    have hWx : Commute W ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
      (mem_lieTx.mp hW).2.1
    exact ⟨fun h => ((htc W).mpr ⟨hWx, h.symm⟩).eq.symm,
      fun h => (((htc W).mp h.symm).2).eq.symm⟩
  exact ⟨htss, h𝔤 ▸ hYr.2⟩

/-- **Central-scalar equivariance of `Y₁`-slices**: for `θ ∈ QC d χ` and `r ∈ F` near `0` (with
`c = e^r ∈ Fˣ`), adding `r · 1` to a regular `Y₁ ∈ 𝔱_x` multiplies the `Y₁`-slice by
`χ_W(e^r)⁻¹`. -/
theorem sliceTxFst_add_algebraMap
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω : Set (CliffordAlgebra d.QW)}
    {U : Set F}
    (hωadd : ∀ r ∈ U, ∀ Y : ↥(d.lieTx x),
      (Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r ∈ ω ↔
        (Y : CliffordAlgebra d.QW) ∈ ω)
    {g' : ↥(d').G} (hg' : g' ∈ regularSet (d').G (d').lie)
    {t₂ : ↥(d.torusOf x)} (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₂ : d.txAmbEquiv x t₂ ∈ regularSet (d.txAmb x) (d.lieTx x))
    (hωexp : ∀ Y : ↥(d.lieTx x), (Y : CliffordAlgebra d.QW) ∈ ω →
      ∃ t₁ : ↥(d.torusOf x),
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
          ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
            expA F (Y : CliffordAlgebra d.QW) ∧
        fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x ∧
        (∀ W : CliffordAlgebra d.QW,
          Commute W (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ↔
            Commute W ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
            Commute W (Y : CliffordAlgebra d.QW)) ∧
        (IsSS F (Y : CliffordAlgebra d.QW) →
          IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ∧
        ∀ g : ↥d.G, g * d.centProd hx (g', (t₁, t₂)) = d.centProd hx (g', (t₁, t₂)) * g →
          g * d.diag x = d.diag x * g)
    {r : F} (hrU : r ∈ U) {c : Fˣ} (hc : (c : F) = expA F r)
    {Y : ↥(d.lieTx x)} (hYr : IsRegularSS (d.lieTx x) (Y : CliffordAlgebra d.QW))
    (hadd : expA F ((Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r) =
      expA F (Y : CliffordAlgebra d.QW) * algebraMap F (CliffordAlgebra d.QW) (expA F r)) :
    d.descendTx x ω (fun t₁ => θ (d.centProd hx (g', (t₁, t₂))))
        (Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩) =
      (((χ.chiW c)⁻¹ : Circle) : ℂ) *
        d.descendTx x ω (fun t₁ => θ (d.centProd hx (g', (t₁, t₂)))) Y := by
  refine d.descendTx_add_algebraMap_core hωadd hrU hc hadd _ _ fun hYω => ?_
  obtain ⟨t₁, ht₁, hf₁, htc, htss, hcent⟩ := hωexp Y hYω
  have hreg := d.isRegularSS_centProd hx hxss hf₁ hf₂ hcent hg'
    (d.mem_regularSet_tx_of_commute_iff htc (htss hYr.1) hYr) ht₂
  refine ⟨t₁, ht₁, ?_⟩
  have hsp : d.centProd hx (g', (d.txScalar x c * t₁, t₂)) =
      d.scalarPair c 1 * d.centProd hx (g', (t₁, t₂)) := by
    rw [d.scalarPair_mul_centProd hx c 1 g' t₁ t₂]
    have h1 : d.txScalar x 1 = 1 := Subtype.ext (by simp [txScalar])
    rw [h1, one_mul]
  rw [hsp]
  exact hθ.2 ⟨d.scalarPair c 1, d.scalarPair_mem_AG c 1⟩ _ hreg

/-- **Central-scalar equivariance of `Y₂`-slices**: for `θ ∈ QC d χ` and `r ∈ F` near `0` (with
`c = e^r ∈ Fˣ`), adding `r · 1` to a regular `Y₂ ∈ 𝔱_x` multiplies the `Y₂`-slice by
`χ_V(e^r)⁻¹`. -/
theorem sliceTxSnd_add_algebraMap
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω : Set (CliffordAlgebra d.QW)}
    {U : Set F}
    (hωadd : ∀ r ∈ U, ∀ Y : ↥(d.lieTx x),
      (Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r ∈ ω ↔
        (Y : CliffordAlgebra d.QW) ∈ ω)
    {g' : ↥(d').G} (hg' : g' ∈ regularSet (d').G (d').lie)
    {t₁ : ↥(d.torusOf x)} (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ : d.txAmbEquiv x t₁ ∈ regularSet (d.txAmb x) (d.lieTx x))
    (hωexp : ∀ Y : ↥(d.lieTx x), (Y : CliffordAlgebra d.QW) ∈ ω →
      ∃ t₂ : ↥(d.torusOf x),
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
          ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
            expA F (Y : CliffordAlgebra d.QW) ∧
        fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x ∧
        (∀ W : CliffordAlgebra d.QW,
          Commute W (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ↔
            Commute W ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
            Commute W (Y : CliffordAlgebra d.QW)) ∧
        (IsSS F (Y : CliffordAlgebra d.QW) →
          IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ∧
        ∀ g : ↥d.G, g * d.centProd hx (g', (t₁, t₂)) = d.centProd hx (g', (t₁, t₂)) * g →
          g * d.diag x = d.diag x * g)
    {r : F} (hrU : r ∈ U) {c : Fˣ} (hc : (c : F) = expA F r)
    {Y : ↥(d.lieTx x)} (hYr : IsRegularSS (d.lieTx x) (Y : CliffordAlgebra d.QW))
    (hadd : expA F ((Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r) =
      expA F (Y : CliffordAlgebra d.QW) * algebraMap F (CliffordAlgebra d.QW) (expA F r)) :
    d.descendTx x ω (fun t₂ => θ (d.centProd hx (g', (t₁, t₂))))
        (Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩) =
      (((χ.chiV c)⁻¹ : Circle) : ℂ) *
        d.descendTx x ω (fun t₂ => θ (d.centProd hx (g', (t₁, t₂)))) Y := by
  refine d.descendTx_add_algebraMap_core hωadd hrU hc hadd _ _ fun hYω => ?_
  obtain ⟨t₂, ht₂, hf₂, htc, htss, hcent⟩ := hωexp Y hYω
  have hreg := d.isRegularSS_centProd hx hxss hf₁ hf₂ hcent hg' ht₁
    (d.mem_regularSet_tx_of_commute_iff htc (htss hYr.1) hYr)
  refine ⟨t₂, ht₂, ?_⟩
  have hsp : d.centProd hx (g', (t₁, d.txScalar x c * t₂)) =
      d.scalarPair 1 c * d.centProd hx (g', (t₁, t₂)) := by
    rw [d.scalarPair_mul_centProd hx 1 c g' t₁ t₂]
    have h1 : d.txScalar x 1 = 1 := Subtype.ext (by simp [txScalar])
    rw [h1, one_mul]
  rw [hsp]
  exact hθ.2 ⟨d.scalarPair 1 c, d.scalarPair_mem_AG 1 c⟩ _ hreg

/-- **Central-scalar equivariance of `Y₁`-slices of `(η_x^G)^{1/2} θ`**: adding `r · 1` multiplies
by `χ_W(e^r)⁻¹`, since `η_x^G` is invariant under central scalars (`descentJac_central_mul`). -/
theorem sliceTxFst_mul_sqrt_descentJac_add_algebraMap
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω : Set (CliffordAlgebra d.QW)}
    {U : Set F}
    (hωadd : ∀ r ∈ U, ∀ Y : ↥(d.lieTx x),
      (Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r ∈ ω ↔
        (Y : CliffordAlgebra d.QW) ∈ ω)
    {g' : ↥(d').G} (hg' : g' ∈ regularSet (d').G (d').lie)
    {t₂ : ↥(d.torusOf x)} (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₂ : d.txAmbEquiv x t₂ ∈ regularSet (d.txAmb x) (d.lieTx x))
    (hωexp : ∀ Y : ↥(d.lieTx x), (Y : CliffordAlgebra d.QW) ∈ ω →
      ∃ t₁ : ↥(d.torusOf x),
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
          ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
            expA F (Y : CliffordAlgebra d.QW) ∧
        fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x ∧
        (∀ W : CliffordAlgebra d.QW,
          Commute W (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ↔
            Commute W ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
            Commute W (Y : CliffordAlgebra d.QW)) ∧
        (IsSS F (Y : CliffordAlgebra d.QW) →
          IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ∧
        ∀ g : ↥d.G, g * d.centProd hx (g', (t₁, t₂)) = d.centProd hx (g', (t₁, t₂)) * g →
          g * d.diag x = d.diag x * g)
    {r : F} (hrU : r ∈ U) {c : Fˣ} (hc : (c : F) = expA F r)
    {Y : ↥(d.lieTx x)} (hYr : IsRegularSS (d.lieTx x) (Y : CliffordAlgebra d.QW))
    (hadd : expA F ((Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r) =
      expA F (Y : CliffordAlgebra d.QW) * algebraMap F (CliffordAlgebra d.QW) (expA F r)) :
    d.descendTx x ω (fun t₁ =>
        (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
          ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) : ℂ) *
        θ (d.centProd hx (g', (t₁, t₂))))
        (Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩) =
      (((χ.chiW c)⁻¹ : Circle) : ℂ) *
        d.descendTx x ω (fun t₁ =>
          (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
            ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) : ℂ) *
          θ (d.centProd hx (g', (t₁, t₂)))) Y := by
  refine d.descendTx_add_algebraMap_core hωadd hrU hc hadd _ _ fun hYω => ?_
  obtain ⟨t₁, ht₁, hf₁, htc, htss, hcent⟩ := hωexp Y hYω
  have hreg := d.isRegularSS_centProd hx hxss hf₁ hf₂ hcent hg'
    (d.mem_regularSet_tx_of_commute_iff htc (htss hYr.1) hYr) ht₂
  refine ⟨t₁, ht₁, ?_⟩
  have hsp : d.centProd hx (g', (d.txScalar x c * t₁, t₂)) =
      d.scalarPair c 1 * d.centProd hx (g', (t₁, t₂)) := by
    rw [d.scalarPair_mul_centProd hx c 1 g' t₁ t₂]
    have h1 : d.txScalar x 1 = 1 := Subtype.ext (by simp [txScalar])
    rw [h1, one_mul]
  rw [hsp, Subgroup.coe_mul, descentJac_central_mul d.lie (d.scalarPair_commute c 1),
    hθ.2 ⟨d.scalarPair c 1, d.scalarPair_mem_AG c 1⟩ _ hreg]
  have hchi : χ.chiW c = χ.toHom ⟨d.scalarPair c 1, d.scalarPair_mem_AG c 1⟩ := rfl
  rw [hchi]
  ring

/-- **Central-scalar equivariance of `Y₂`-slices of `(η_x^G)^{1/2} θ`**: adding `r · 1` multiplies
by `χ_V(e^r)⁻¹`, since `η_x^G` is invariant under central scalars (`descentJac_central_mul`). -/
theorem sliceTxSnd_mul_sqrt_descentJac_add_algebraMap
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω : Set (CliffordAlgebra d.QW)}
    {U : Set F}
    (hωadd : ∀ r ∈ U, ∀ Y : ↥(d.lieTx x),
      (Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r ∈ ω ↔
        (Y : CliffordAlgebra d.QW) ∈ ω)
    {g' : ↥(d').G} (hg' : g' ∈ regularSet (d').G (d').lie)
    {t₁ : ↥(d.torusOf x)} (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ : d.txAmbEquiv x t₁ ∈ regularSet (d.txAmb x) (d.lieTx x))
    (hωexp : ∀ Y : ↥(d.lieTx x), (Y : CliffordAlgebra d.QW) ∈ ω →
      ∃ t₂ : ↥(d.torusOf x),
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
          ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
            expA F (Y : CliffordAlgebra d.QW) ∧
        fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x ∧
        (∀ W : CliffordAlgebra d.QW,
          Commute W (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ↔
            Commute W ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
            Commute W (Y : CliffordAlgebra d.QW)) ∧
        (IsSS F (Y : CliffordAlgebra d.QW) →
          IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ∧
        ∀ g : ↥d.G, g * d.centProd hx (g', (t₁, t₂)) = d.centProd hx (g', (t₁, t₂)) * g →
          g * d.diag x = d.diag x * g)
    {r : F} (hrU : r ∈ U) {c : Fˣ} (hc : (c : F) = expA F r)
    {Y : ↥(d.lieTx x)} (hYr : IsRegularSS (d.lieTx x) (Y : CliffordAlgebra d.QW))
    (hadd : expA F ((Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r) =
      expA F (Y : CliffordAlgebra d.QW) * algebraMap F (CliffordAlgebra d.QW) (expA F r)) :
    d.descendTx x ω (fun t₂ =>
        (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
          ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) : ℂ) *
        θ (d.centProd hx (g', (t₁, t₂))))
        (Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩) =
      (((χ.chiV c)⁻¹ : Circle) : ℂ) *
        d.descendTx x ω (fun t₂ =>
          (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
            ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) : ℂ) *
          θ (d.centProd hx (g', (t₁, t₂)))) Y := by
  refine d.descendTx_add_algebraMap_core hωadd hrU hc hadd _ _ fun hYω => ?_
  obtain ⟨t₂, ht₂, hf₂, htc, htss, hcent⟩ := hωexp Y hYω
  have hreg := d.isRegularSS_centProd hx hxss hf₁ hf₂ hcent hg' ht₁
    (d.mem_regularSet_tx_of_commute_iff htc (htss hYr.1) hYr)
  refine ⟨t₂, ht₂, ?_⟩
  have hsp : d.centProd hx (g', (t₁, d.txScalar x c * t₂)) =
      d.scalarPair 1 c * d.centProd hx (g', (t₁, t₂)) := by
    rw [d.scalarPair_mul_centProd hx 1 c g' t₁ t₂]
    have h1 : d.txScalar x 1 = 1 := Subtype.ext (by simp [txScalar])
    rw [h1, one_mul]
  rw [hsp, Subgroup.coe_mul, descentJac_central_mul d.lie (d.scalarPair_commute 1 c),
    hθ.2 ⟨d.scalarPair 1 c, d.scalarPair_mem_AG 1 c⟩ _ hreg]
  have hchi : χ.chiV c = χ.toHom ⟨d.scalarPair 1 c, d.scalarPair_mem_AG 1 c⟩ := rfl
  rw [hchi]
  ring

end GGPData

end GSpinGGP
