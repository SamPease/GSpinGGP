/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.JHatTranslate
import GSpinGGP.TraceFormula.TxProductIdealSum
import GSpinGGP.TraceFormula.JHatAlgHom
import GSpinGGP.TraceFormula.JHatScaleForm

/-!
# Orbit measures and `ĵ` product formula at `centProd (y', t₁, t₂)`

Using the nested ideal-sum decomposition of `𝔤_y` from `TraceFormula/TxProductIdealSum.lean`
(Beuzart-Plessis, Astérisque 418, §3.2, p. 63, and (11.1.1), p. 234; Waldspurger 2010, Compositio
Math. 146, §3.1 and §4.3), this file establishes existence of orbit measures and `ĵ` on the torus
centralizers `((T_x)_t, 𝔱_{x, t})` and `(Z_{T_x}(Y), (𝔱_x)_Y)`, together with the nilpotent orbit
bijection and product formula for `ĵ` at `y = centProd (y', t₁, t₂)`.

## Main statements

* `GGPData.exists_nilOrbitEquiv_tx`, `GGPData.nilOrbitTx`, `GGPData.TxFactor.nilOrbitEquiv`,
  `GGPData.TxFactor.jHat_eq`, `GGPData.TxFactor.exists_jHat_txS`,
  `GGPData.TxFactor.exists_jHat_txT`: orbit bijections, existence of orbit measures and `ĵ`, and
  transport of `ĵ` for any embedded torus factor.
* `GGPData.nilOrbitCentProd`, `GGPData.nilOrbitCentProd_mem_nilReg_iff`,
  `GGPData.jHat_centProd_product`: nilpotent orbit bijection and product formula for `ĵ` on `𝔤_y`
  in terms of `d'.bilin` on `𝔤'_{y'}` and `cliffTraceBilin d.QW` on `𝔱_{x, t₁}` and `𝔱_{x, t₂}`.
* `GGPData.IsGoodCentProd.isOpen_txT`,
  `GGPData.exists_isOrbitMeasure_isJHat_lieTx_grpCentralizer`,
  `GGPData.exists_isOrbitMeasure_isJHat_lieTx_lieCentralizer`,
  `GGPData.isOpen_setOf_isRegularSS_lieTx_lieCentralizer`: openness of regular semisimple sets and
  unconditional existence of orbit measures and `ĵ` on `((T_x)_t, 𝔱_{x, t})` and
  `(Z_{T_x}(Y), (𝔱_x)_Y)` for every semisimple `Y ∈ 𝔱_x` (Beuzart-Plessis, Astérisque 418, §1.8,
  p. 34).
-/

noncomputable section

open CliffordAlgebra MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

/-! ## 1. Nilpotent orbits, openness, and `ĵ` on a torus factor -/

section TorusFactor

variable (d : GGPData F) {x : ↥(GSpin d.QW)}

omit [IsUltrametricDist F] in
/-- `Nil((T_x)_t, 𝔰_{x, t}) ≃ Nil((T_x)_t, 𝔱_{x, t})` preserving orbit sets. -/
theorem exists_nilOrbitEquiv_tx (t : ↥(d.torusOf x)) :
    ∃ E : NilOrbit (d.txH t) (d.txS t) ≃ NilOrbit (d.txH t) (d.txT t), ∀ O,
      (Subtype.val '' nilOrbitSet (E O) : Set (CliffordAlgebra d.QW)) =
        Subtype.val '' nilOrbitSet O :=
  exists_nilOrbitEquiv_of_le
    (fun _ h => mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp h).1.1, (mem_lieCentralizer.mp h).2⟩)
    fun _ hN hNn => mem_lieCentralizer.mpr ⟨⟨(mem_lieCentralizer.mp hN).1,
      (mem_lieTx.mp (mem_lieCentralizer.mp hN).1).1, cliffTrace_eq_zero_of_isNilpotent d.QW hNn⟩,
        (mem_lieCentralizer.mp hN).2⟩

/-- The chosen orbit bijection `Nil((T_x)_t, 𝔰_{x, t}) ≃ Nil((T_x)_t, 𝔱_{x, t})`. -/
def nilOrbitTx (t : ↥(d.torusOf x)) :
    NilOrbit (d.txH t) (d.txS t) ≃ NilOrbit (d.txH t) (d.txT t) :=
  (d.exists_nilOrbitEquiv_tx t).choose

namespace TxFactor

variable {d} {t : ↥(d.torusOf x)} {G : Subgroup d.ambientˣ} {𝔪 : LieSubalgebra F d.ambient}
  (E : d.TxFactor t G 𝔪)

/-- The form-scaling constant `E.c` viewed as a central unit of `C(W)`. -/
def unit : (CliffordAlgebra d.QW)ˣ :=
  Units.map (algebraMap F (CliffordAlgebra d.QW)).toMonoidHom (Units.mk0 E.c E.c_ne)

omit [IsUltrametricDist F] in
theorem unit_central (a : CliffordAlgebra d.QW) :
    (E.unit : CliffordAlgebra d.QW) * a = a * E.unit := Algebra.commutes _ a

omit [IsUltrametricDist F] in
theorem unit_mul_mem : ∀ Y ∈ d.txS t, (E.unit : CliffordAlgebra d.QW) * Y ∈ d.txS t :=
    fun Y hY => by
  change algebraMap F _ _ * Y ∈ _
  rw [← Algebra.smul_def]; exact (d.txS t).smul_mem _ hY

omit [IsUltrametricDist F] in
theorem unit_inv_mul_mem : ∀ Y ∈ d.txS t,
    ((E.unit⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y ∈ d.txS t := fun Y hY => by
  change algebraMap F _ _ * Y ∈ _
  rw [← Algebra.smul_def]; exact (d.txS t).smul_mem _ hY

theorem scaleForm_unit : scaleForm (cliffTraceBilin d.QW) (E.unit : CliffordAlgebra d.QW) =
    E.c • cliffTraceBilin d.QW := by
  refine LinearMap.ext₂ fun A B => ?_
  rw [scaleForm_apply]
  change cliffTraceBilin d.QW (algebraMap F _ _ * A) B = _
  rw [← Algebra.smul_def, map_smul]; rfl

/-- The orbit bijection `Nil((T_x)_t, 𝔱_{x, t}) ≃ Nil(G, 𝔪)`, incorporating scaling by `c⁻¹`. -/
def nilOrbitEquiv : NilOrbit (d.txH t) (d.txT t) ≃ NilOrbit G 𝔪 :=
  ((d.nilOrbitTx t).symm.trans (nilScaleEquiv E.unit E.unit_central E.unit_mul_mem
    E.unit_inv_mul_mem).symm).trans
    (nilOrbitEmbed E.e E.inj E.mem (d.conj_mem_txS t) E.conj₁ E.conj₂)

/-- `TxFactor.nilOrbitEquiv` preserves regular nilpotent orbits. -/
theorem nilOrbitEquiv_mem_nilReg_iff
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔪, (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ 𝔪)
    (O : NilOrbit (d.txH t) (d.txT t)) : E.nilOrbitEquiv O ∈ NilReg _ _ ↔ O ∈ NilReg _ _ := by
  obtain ⟨O, rfl⟩ := (d.nilOrbitTx t).surjective O
  refine (nilOrbitEmbed_mem_nilReg_iff _ E.inj E.mem _ E.conj₁ E.conj₂ hG _).trans ?_
  change nilScale _ (inv_mul_eq_mul_inv_of_central E.unit_central) E.unit_inv_mul_mem
      ((d.nilOrbitTx t).symm (d.nilOrbitTx t O)) ∈ _ ↔ _
  rw [Equiv.symm_apply_apply]
  refine (nilScale_mem_nilReg_iff E.unit⁻¹ (inv_mul_eq_mul_inv_of_central E.unit_central)
    E.unit_inv_mul_mem (d.conj_mem_txS t) _).trans ?_
  exact (GSpinGGP.nilOrbitEquiv_mem_nilReg_iff (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _)
    (d.disjoint_span_one_lieTxTraceless_cent _) (fun _ => d.commute_of_mem_span_one)
    (d.conj_mem_txS t) (d.conj_mem_txT t) _ (d.exists_nilOrbitEquiv_tx t).choose_spec O).symm

include E in
/-- Openness of the regular semisimple locus passes from `𝔪` to `𝔰_{x, t}`. -/
theorem isOpen_txS (hopen : IsOpen {Z : ↥𝔪 | IsRegularSS 𝔪 (Z : d.ambient)}) :
    IsOpen {S : ↥(d.txS t) | IsRegularSS (d.txS t) (S : CliffordAlgebra d.QW)} := by
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have hc : Continuous fun S : ↥(d.txS t) => (⟨E.e S, (E.mem _).mpr ⟨S, S.property, rfl⟩⟩ : ↥𝔪) :=
    ((IsModuleTopology.continuous_of_linearMap
      (E.e : CliffordAlgebra d.QW →ₗ[F] d.ambient)).comp continuous_subtypeVal).subtype_mk _
  convert hopen.preimage hc using 1
  ext S
  exact (isRegularSS_map_nonUnital_iff E.e E.inj E.mem (S : CliffordAlgebra d.QW)).symm

include E in
/-- Openness of the regular semisimple locus passes from `𝔪` to `𝔱_{x, t}`. -/
theorem isOpen_txT (hopen : IsOpen {Z : ↥𝔪 | IsRegularSS 𝔪 (Z : d.ambient)}) :
    IsOpen {S : ↥(d.txT t) | IsRegularSS (d.txT t) (S : CliffordAlgebra d.QW)} :=
  isOpen_setOf_isRegularSS_of_central (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _)
    (d.disjoint_span_one_lieTxTraceless_cent _) (fun _ => d.commute_of_mem_span_one)
    (fun _ => d.isSS_of_mem_span_one) (E.isOpen_txS hopen)

variable (ψ : NontrivialAddChar F)

/-- Orbit measures on `((T_x)_t, 𝔰_{x, t})` are unique for the scaled trace form `E.c • b`. -/
theorem unique_smul (O : NilOrbit (d.txH t) (d.txS t)) (μ ν : Measure ↥(d.txS t))
    (hμ : IsOrbitMeasure _ _ (E.c • cliffTraceBilin d.QW) ψ O μ)
    (hν : IsOrbitMeasure _ _ (E.c • cliffTraceBilin d.QW) ψ O ν) : μ = ν :=
  isOrbitMeasure_unique_smul_of_conj ψ E.c_ne (d.conj_mem_txS t) O
    (d.isOrbitMeasure_unique_lieTxTraceless_grpCentralizer (x := x) ψ _ O) μ ν hμ hν

include E in
/-- Orbit measures and `ĵ` on `((T_x)_t, 𝔰_{x, t})` from those on `(G, 𝔪)`. -/
theorem exists_jHat_txS (hnd : (restrictForm (d.txS t) (cliffTraceBilin d.QW)).Nondegenerate)
    (h : ∀ O : NilOrbit G 𝔪, (∃ μ, IsOrbitMeasure G 𝔪 d.bilin ψ O μ) ∧
      ∃ j, IsJHat G 𝔪 d.bilin ψ O j) (O : NilOrbit (d.txH t) (d.txS t)) :
    (∃ μ, IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O μ) ∧
      ∃ j, IsJHat _ _ (cliffTraceBilin d.QW) ψ O j := by
  have h1 := (exists_isOrbitMeasure_isJHat_nilOrbitEmbed_iff E.e E.inj E.mem (d.conj_mem_txS t)
    E.conj₁ E.conj₂ (b := E.c • cliffTraceBilin d.QW) (fun X _ Y _ => E.bilin X Y) ψ
    (E.unique_smul ψ) O).mp (h _)
  have h2 := exists_isOrbitMeasure_isJHat_smul ψ (inv_ne_zero E.c_ne) (d.conj_mem_txS t)
    ⟨fun a ha => hnd.1 a fun b => (mul_eq_zero.mp (ha b)).resolve_left E.c_ne,
      fun b hb => hnd.2 b fun a => (mul_eq_zero.mp (hb a)).resolve_left E.c_ne⟩ O
    (E.unique_smul ψ O) h1
  rwa [smul_smul, inv_mul_cancel₀ E.c_ne, one_smul] at h2

include E in
/-- Orbit measures and `ĵ` on `((T_x)_t, 𝔱_{x, t})` from those on `(G, 𝔪)`, lifted across
`𝔱_{x, t} = F · 1 ⊕ 𝔰_{x, t}`. -/
theorem exists_jHat_txT (hndT : (restrictForm (d.txT t) (cliffTraceBilin d.QW)).Nondegenerate)
    (hndS : (restrictForm (d.txS t) (cliffTraceBilin d.QW)).Nondegenerate)
    (h : ∀ O : NilOrbit G 𝔪, (∃ μ, IsOrbitMeasure G 𝔪 d.bilin ψ O μ) ∧
      ∃ j, IsJHat G 𝔪 d.bilin ψ O j) (O : NilOrbit (d.txH t) (d.txT t)) :
    (∃ μ, IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O μ) ∧
      ∃ j, IsJHat _ _ (cliffTraceBilin d.QW) ψ O j := by
  set O' := (d.nilOrbitTx t).symm O
  have hOO' : (Subtype.val '' nilOrbitSet O : Set (CliffordAlgebra d.QW)) =
      Subtype.val '' nilOrbitSet O' := by
    rw [← (d.exists_nilOrbitEquiv_tx t).choose_spec]
    exact congrArg _ (congrArg _ ((d.nilOrbitTx t).apply_symm_apply O).symm)
  obtain ⟨⟨μ', hμ'⟩, ⟨j', hj'⟩⟩ := E.exists_jHat_txS ψ hndS h O'
  have hle : d.txS t ≤ d.txT t :=
    fun _ h => mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp h).1.1, (mem_lieCentralizer.mp h).2⟩
  have horth : ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)}, ∀ Y ∈ d.txS t,
      cliffTraceBilin d.QW Z Y = 0 :=
    fun _ hZ _ hY => cliffTraceBilin_span_one_soSub d.QW hZ (mem_lieCentralizer.mp hY).1.2
  have hμ := isOrbitMeasure_map_of_central ψ (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _)
    (d.disjoint_span_one_lieTxTraceless_cent _) (fun _ => d.commute_of_mem_span_one) horth
    (d.conj_mem_txS t) hle hOO' hμ'
  have hμ_eq : orbitMeasure (d.txH t) (d.txT t) (cliffTraceBilin d.QW) ψ O =
      (orbitMeasure (d.txH t) (d.txS t) (cliffTraceBilin d.QW) ψ O').map
        fun m => ⟨m, hle m.property⟩ := by
    have hμ'spec : IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O'
        (orbitMeasure _ _ (cliffTraceBilin d.QW) ψ O') := by
      have hex : ∃ μ, IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O' μ := ⟨μ', hμ'⟩
      unfold orbitMeasure; rw [dite_eq_left hex]; exact hex.choose_spec
    have hmap := isOrbitMeasure_map_of_central ψ
      (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _)
      (d.disjoint_span_one_lieTxTraceless_cent _) (fun _ => d.commute_of_mem_span_one) horth
      (d.conj_mem_txS t) hle hOO' hμ'spec
    have hex : ∃ μ, IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O μ := ⟨_, hmap⟩
    refine d.isOrbitMeasure_unique_lieTx_grpCentralizer (x := x) ψ _ O _ _ ?_ hmap
    unfold orbitMeasure; rw [dite_eq_left hex]; exact hex.choose_spec
  obtain ⟨Φs, hΦs⟩ := exists_linearEquiv_prod_of_isCompl
    (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent (x := x) (d.txU t : CliffordAlgebra d.QW))
    (d.disjoint_span_one_lieTxTraceless_cent (x := x) (d.txU t : CliffordAlgebra d.QW))
  exact ⟨⟨_, hμ⟩, ⟨_, isJHat_comp_of_central ψ hle horth (fun _ => d.commute_of_mem_span_one)
    (fun _ => d.isSS_of_mem_span_one) hndT hndS Φs hΦs hμ_eq hj'⟩⟩

/-- **`ĵ` on a torus factor**: `ĵ_𝔪(E.nilOrbitEquiv O, E.e S) = ĵ_{𝔱_{x, t}}(O, r · 1 + S)` for
regular semisimple `r · 1 + S ∈ 𝔱_{x, t}`. -/
theorem jHat_eq (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (htss : IsSS F (d.txU t : CliffordAlgebra d.QW)) (D : JHatDatum G 𝔪 d.bilin ψ)
    (O : NilOrbit (d.txH t) (d.txT t)) (r : F) {S : CliffordAlgebra d.QW} (hS : S ∈ d.txS t)
    (hr : IsRegularSS (d.txT t) (r • (1 : CliffordAlgebra d.QW) + S)) :
    jHat G 𝔪 d.bilin ψ (E.nilOrbitEquiv O) (E.e S) =
      jHat (d.txH t) (d.txT t) (cliffTraceBilin d.QW) ψ O
        (r • (1 : CliffordAlgebra d.QW) + S) := by
  have hnd := d.restrictForm_cliffTraceBilin_lieTxTraceless_cent_nondegenerate hxss t htss
  have hSr := (d.isRegularSS_txT_iff t r hS).mp hr
  have hJ := E.exists_jHat_txS ψ hnd D.exists_jHat ((d.nilOrbitTx t).symm O)
  have hO : (Subtype.val '' nilOrbitSet O : Set (CliffordAlgebra d.QW)) =
      Subtype.val '' nilOrbitSet ((d.nilOrbitTx t).symm O) := by
    rw [← (d.exists_nilOrbitEquiv_tx t).choose_spec]
    exact congrArg _ (congrArg _ ((d.nilOrbitTx t).apply_symm_apply O).symm)
  rw [jHat_eq_of_central ψ (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _)
    (d.disjoint_span_one_lieTxTraceless_cent _) (fun _ => d.commute_of_mem_span_one)
    (fun _ => d.isSS_of_mem_span_one) (fun _ hZ _ hY => cliffTraceBilin_span_one_soSub d.QW hZ
      (mem_lieCentralizer.mp hY).1.2)
    (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t htss) hnd (d.conj_mem_txS t)
    (d.isOrbitMeasure_unique_lieTx_grpCentralizer (x := x) ψ _) (E.isOpen_txT D.isOpen) hO
    hJ.1 hJ.2 (Submodule.smul_mem _ r (Submodule.subset_span rfl)) hS hr]
  refine (jHat_nilOrbitEmbed E.e E.inj E.mem (d.conj_mem_txS t) E.conj₁ E.conj₂
    (b := scaleForm (cliffTraceBilin d.QW) (E.unit : CliffordAlgebra d.QW))
    (fun X _ Y _ => by rw [E.scaleForm_unit]; exact E.bilin X Y) ψ
    (by rw [E.scaleForm_unit]; exact E.unique_smul ψ) D.nondeg (E.isOpen_txS D.isOpen)
    _ hS hSr).trans ?_
  rw [jHat_scale ψ E.unit E.unit_central E.unit_mul_mem E.unit_inv_mul_mem
    (fun A B => by
      change scaleForm (cliffTraceBilin d.QW) (E.unit : CliffordAlgebra d.QW) A B = _
      rw [E.scaleForm_unit]
      change _ = cliffTraceBilin d.QW A (algebraMap F (CliffordAlgebra d.QW) E.c * B)
      rw [← Algebra.smul_def E.c B, map_smul]; rfl)
    hnd (E.isOpen_txS D.isOpen)
    (d.isOrbitMeasure_unique_lieTxTraceless_grpCentralizer (x := x) ψ _) _ S hS hSr]
  exact congrArg (fun O => jHat _ _ _ ψ O S)
    (nilScale_nilScale_inv E.unit E.unit_central E.unit_mul_mem E.unit_inv_mul_mem _)

end TxFactor

end TorusFactor

/-! ## 2. Nilpotent orbit bijection and product formula for `ĵ` at `y = centProd (y', t₁, t₂)` -/

section ProductFormula

variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
  {y' : ↥(d.restrictFix x hx).G} {t₁ t₂ : ↥(d.torusOf x)} (h : d.IsGoodCentProd hx y' t₁ t₂)

local notation "d'" => d.restrictFix x hx

set_option quotPrecheck false in
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

local notation "j" => CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)

include h in
/-- Conjugation correspondence between `G_y` and `Φ(G'_{y'})` on `Φ(𝔤'_{y'})`. -/
private theorem conj_centProd_fixAmb_iff :
    (∀ g ∈ (grpCentralizer (d').G (y' : (d').ambientˣ)).map (Units.map (Φ).toMonoidHom),
      ∃ k ∈ d.cpG hx y' t₁ t₂, ∀ Y ∈ d.lieMapFixAmb hx y',
        (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) = (k : d.ambient) * Y * (↑k⁻¹ : d.ambient)) ∧
    (∀ g ∈ d.cpG hx y' t₁ t₂,
      ∃ k ∈ (grpCentralizer (d').G (y' : (d').ambientˣ)).map (Units.map (Φ).toMonoidHom),
        ∀ Y ∈ d.lieMapFixAmb hx y',
          (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) = (k : d.ambient) * Y * (↑k⁻¹ : d.ambient)) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨haG, hac⟩ := Subgroup.mem_inf.mp ha
    set a' : ↥(d').G := ⟨a, haG⟩
    have ha'y' : a' * y' = y' * a' := Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hac)
    refine ⟨((d.centProd hx (a', (1, 1)) : ↥d.G) : d.ambientˣ), ?_, fun Y hY => ?_⟩
    · refine Subgroup.mem_inf.mpr ⟨Subtype.property _, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (?_ : d.centProd hx _ * d.centProd hx _ = _ * _))⟩
      rw [← map_mul, ← map_mul]
      exact congrArg (d.centProd hx) (Prod.ext ha'y' (by simp))
    · obtain ⟨Y', -, rfl⟩ := (d.mem_lieMapFixAmb hx y').mp hY
      change _ * Φ Y' * _ = _ * Φ Y' * _
      rw [d.centProd_conj_fixAmb hx a' 1 1 Y', map_mul, map_mul]; rfl
  · intro g hg
    obtain ⟨a', s₁, s₂, rfl, ha', -, -⟩ := d.exists_centProd_of_mem_grpCentralizer hx h.xss y'
      t₁ t₂ h.fix₁ h.fix₂ h.ss₁ h.ss₂ h.cent hg
    have ha'_mem : (a' : (d').ambientˣ) ∈ grpCentralizer (d').G (y' : (d').ambientˣ) :=
      Subgroup.mem_inf.mpr ⟨a'.property, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val ha')⟩
    refine ⟨Units.map (Φ).toMonoidHom (a' : (d').ambientˣ),
      Subgroup.mem_map_of_mem _ ha'_mem, fun Y hY => ?_⟩
    obtain ⟨Y', -, rfl⟩ := (d.mem_lieMapFixAmb hx y').mp hY
    change _ * Φ Y' * _ = _ * Φ Y' * _
    rw [d.centProd_conj_fixAmb hx a' s₁ s₂ Y', map_mul, map_mul]; rfl

include h in
/-- Factor-0 orbit bijection `Nil(G'_{y'}, 𝔤'_{y'}) ≃ Nil(G_y, Φ(𝔤'_{y'}))`. -/
private def nilOrbitCentProdFst :
    NilOrbit (grpCentralizer (d').G (y' : (d').ambientˣ))
        (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) ≃
      NilOrbit (d.cpG hx y' t₁ t₂) (d.lieMapFixAmb hx y') :=
  (nilOrbitMapEquiv Φ (d.fixAmb_injective hx) _ _).trans
    (nilOrbitCongrOfConj (conj_centProd_fixAmb_iff h).1 (conj_centProd_fixAmb_iff h).2)

/-- Shifting by a central scalar pair `(r₁, r₂)` in `d₀.ambient` does not change `ĵ` on
`(G_{y'}, 𝔤_{y'})`. -/
private theorem jHat_add_scalar_eq (d₀ : GGPData F) (ψ : NontrivialAddChar F)
    (y' : ↥d₀.G) (hy'ss : IsSS F ((y' : d₀.ambientˣ) : d₀.ambient))
    (O' : NilOrbit (grpCentralizer d₀.G (y' : d₀.ambientˣ))
      (lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient)))
    {Y' : d₀.ambient}
    (hY' : Y' ∈ lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient))
    (hY'r : IsRegularSS (lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient)) Y')
    (r₁ r₂ : F) :
    jHat (grpCentralizer d₀.G (y' : d₀.ambientˣ))
        (lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient)) d₀.bilin ψ O'
        (Y' + (algebraMap F _ r₁, algebraMap F _ r₂)) =
      jHat (grpCentralizer d₀.G (y' : d₀.ambientˣ))
        (lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient)) d₀.bilin ψ O' Y' :=
  jHat_add_eq_of_nondegenerate (b := d₀.bilin) (ψ := ψ) O'
    (restrictForm_lieCentralizer_nondegenerate d₀ y' hy'ss)
    ⟨(algebraMap F _ r₁, algebraMap F _ r₂), scalar_mem_lieCentralizer d₀ _ r₁ r₂⟩
    (fun N hN => bilin_eq_zero_of_commute_of_isNilpotent d₀
      (d₀.commute_scalar r₁ r₂ (N : d₀.ambient)) hN)
    (fun Z => isRegularSS_add_scalar_iff d₀ _ r₁ r₂ Z.property)
    (isOpen_setOf_isRegularSS_lieCentralizer d₀ y' hy'ss) le_rfl (X := ⟨Y', hY'⟩) hY'r

/-- Transporting `ĵ` along an injective algebra map `Ψ : d₀.ambient →ₐ[F] d.ambient` that scales
the trace form by a nonzero square `α²`. -/
private theorem jHat_map_algHom_sq (d₀ : GGPData F) (Ψ : d₀.ambient →ₐ[F] d.ambient)
    (hΨinj : Function.Injective Ψ) (ψ : NontrivialAddChar F)
    (y' : ↥d₀.G) (hy'ss : IsSS F ((y' : d₀.ambientˣ) : d₀.ambient))
    {α : F} (hα : α ≠ 0)
    (hbil : ∀ X Y : d₀.ambient, d.bilin (Ψ X) (Ψ Y) = (α ^ 2) * d₀.bilin X Y)
    (hnd : (restrictForm ((lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient)).map Ψ.toLieHom)
      d.bilin).Nondegenerate)
    (O' : NilOrbit (grpCentralizer d₀.G (y' : d₀.ambientˣ))
      (lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient)))
    {Y : d₀.ambient}
    (hY : Y ∈ lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient))
    (hYr : IsRegularSS (lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient)) Y) :
    jHat ((grpCentralizer d₀.G (y' : d₀.ambientˣ)).map (Units.map Ψ.toMonoidHom))
        ((lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient)).map Ψ.toLieHom) d.bilin ψ
        (nilOrbitMapEquiv Ψ hΨinj (grpCentralizer d₀.G (y' : d₀.ambientˣ))
          (lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient)) O') (Ψ Y) =
      jHat (grpCentralizer d₀.G (y' : d₀.ambientˣ))
        (lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient)) d₀.bilin ψ O' Y := by
  have hbil' : ∀ X Z : d₀.ambient, d.bilin (Ψ X) (Ψ Z) =
      scaleForm d₀.bilin (algebraMap F _ (α ^ 2), algebraMap F _ (α ^ 2)) X Z := fun X Z => by
    rw [hbil, scaleForm_apply]
    change α ^ 2 * d₀.bilin X Z = d₀.bilin (α ^ 2 • X) Z
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h1 := jHat_nilOrbitMapEquiv Ψ hΨinj (grpCentralizer d₀.G (y' : d₀.ambientˣ))
    (lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient))
    (fun _ hg _ hW => conj_mem_lieCentralizer (fun k hk Z hZ => d₀.conj_mem_lie ⟨k, hk⟩ hZ) hg hW)
    hbil' ψ hnd (isOpen_setOf_isRegularSS_lieCentralizer d₀ y' hy'ss)
    (fun O μ ν hμ hν => d₀.isOrbitMeasure_unique_scaleForm ψ y' hy'ss (pow_ne_zero 2 hα)
      (pow_ne_zero 2 hα) O μ ν hμ hν) O' hY hYr
  exact h1.trans (d₀.jHat_scaleForm_sq ψ y' hy'ss hα hα O' hY hYr)

include h in
/-- Factor-0 evaluation in `jHat_centProd_product`: `ĵ` on `Φ(𝔤'_{y'})` at `Φ(Y' + (r₁, r₂))`
equals `ĵ` on `𝔤'_{y'}` at `Y'`. -/
private theorem jHat_centProd_factor0 (ψ : NontrivialAddChar F)
    (O' : NilOrbit (grpCentralizer (d').G (y' : (d').ambientˣ))
      (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)))
    {Y' : (d').ambient}
    (hY' : Y' ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient))
    (hY'r : IsRegularSS (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) Y')
    (r₁ r₂ : F) :
    jHat (d.cpG hx y' t₁ t₂) (d.lieMapFixAmb hx y') d.bilin ψ (nilOrbitCentProdFst h O')
        (Φ (Y' + (algebraMap F _ r₁, algebraMap F _ r₂))) =
      jHat (grpCentralizer (d').G (y' : (d').ambientˣ))
        (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) (d').bilin ψ O' Y' := by
  have hY'' := add_mem hY' (scalar_mem_lieCentralizer (d') _ r₁ r₂)
  have hY''r := (isRegularSS_add_scalar_iff (d') _ r₁ r₂ hY').mpr hY'r
  obtain ⟨k, hk⟩ := d.even_m_sub_fixDim h.xss
  have h2k : (2 : F) ^ (d.m - d.fixDim x) = ((2 : F) ^ k) ^ 2 := by
    rw [hk, ← pow_mul, mul_two]
  have h0a := jHat_nilOrbitCongrOfConj (conj_centProd_fixAmb_iff h).1
    (conj_centProd_fixAmb_iff h).2 d.bilin ψ
    (nilOrbitMapEquiv Φ (d.fixAmb_injective hx) _ _ O')
    (Φ (Y' + (algebraMap F _ r₁, algebraMap F _ r₂)))
  have h0b := jHat_map_algHom_sq (d := d) (d') Φ (d.fixAmb_injective hx) ψ y' h.yss
    (pow_ne_zero k two_ne_zero) (fun X Y => by rw [d.bilin_fixAmb hx, h2k])
    (d.restrictForm_map_fixAmb_nondegenerate hx y' h.yss) O' hY'' hY''r
  exact h0a.trans (h0b.trans (jHat_add_scalar_eq (d') ψ y' h.yss O' hY' hY'r r₁ r₂))

include h in
/-- `JHatDatum` on `(G_y, 𝔤_y)` at a good point `y = centProd (y', t₁, t₂)`. -/
theorem jHatDatum_cp (ψ : NontrivialAddChar F) : JHatDatum (d.cpG hx y' t₁ t₂)
    (lieCentralizer d.lie (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient))
    d.bilin ψ := by
  have hyss := d.isSS_centProd hx y' t₁ t₂ h.yss h.ss₁ h.ss₂
  obtain ⟨Z, hZ, hZr⟩ := exists_isRegularSS_lieCentralizer d _ hyss
  exact ⟨restrictForm_lieCentralizer_nondegenerate d _ hyss,
    eventually_conj_eq_orbitMap_lieCentralizer d _,
    isOpen_setOf_isRegularSS_lieCentralizer d _ hyss,
    ⟨⟨Z, hZ⟩, hZr⟩, hc_exists_isOrbitMeasure_isJHat d ψ _ hyss⟩

include h in
/-- `JHatDatum` on the combined torus summand `𝔰_{x, t₁} × map j 𝔰_{x, t₂}`. -/
theorem jHatDatum_pair (ψ : NontrivialAddChar F) :
    JHatDatum (d.cpG hx y' t₁ t₂) (d.lieTxTracelessPair x t₁ t₂) d.bilin ψ :=
  (jHatDatum_cp h ψ).right h.outer (d.bilin_orth_centProd_outer hx y' t₁ t₂) d.bilin_lie_invariant
    (d.isSS_centProd_outer hx y' t₁ t₂)

include h in
/-- `JHatDatum` on the first torus summand `𝔰_{x, t₁} × 0`. -/
theorem jHatDatum_fst (ψ : NontrivialAddChar F) :
    JHatDatum (d.cpG hx y' t₁ t₂) (d.lieTxTracelessFst x t₁) d.bilin ψ :=
  (jHatDatum_pair h ψ).left h.inner (d.bilin_orth_centProd_inner t₁ t₂) d.bilin_lie_invariant
    (d.isSS_centProd_inner t₁ t₂)

include h in
/-- `JHatDatum` on the second torus summand `0 × map j 𝔰_{x, t₂}`. -/
theorem jHatDatum_snd (ψ : NontrivialAddChar F) :
    JHatDatum (d.cpG hx y' t₁ t₂) (d.lieTxTracelessSnd x t₂) d.bilin ψ :=
  (jHatDatum_pair h ψ).right h.inner (d.bilin_orth_centProd_inner t₁ t₂) d.bilin_lie_invariant
    (d.isSS_centProd_inner t₁ t₂)

include h in
/-- **Nilpotent orbit bijection at `y = centProd (y', t₁, t₂)`**:
`Nil(G'_{y'}, 𝔤'_{y'}) × Nil((T_x)_{t₁}, 𝔱_{x, t₁}) × Nil((T_x)_{t₂}, 𝔱_{x, t₂}) ≃ Nil(G_y, 𝔤_y)`.
The third factor incorporates `(nilScaleEquiv (2^(2r+1))).symm` to compensate for the factor
`2^(2r+1)` in `cliffTraceBilin d.QV (map j X) (map j Y) = 2^(2r+1) cliffTraceBilin d.QW X Y`, so
that `jHat_centProd_product` holds directly for `cliffTraceBilin d.QW` on both `T_x` factors. -/
def nilOrbitCentProd :
    NilOrbit (grpCentralizer (d').G (y' : (d').ambientˣ))
        (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) ×
      (NilOrbit (d.txH t₁) (d.txT t₁) × NilOrbit (d.txH t₂) (d.txT t₂)) ≃
    NilOrbit (d.cpG hx y' t₁ t₂)
      (lieCentralizer d.lie (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) :=
  ((nilOrbitCentProdFst h).prodCongr
    (((txFactorFst h).nilOrbitEquiv.prodCongr (txFactorSnd h).nilOrbitEquiv).trans
      h.inner.nilOrbitEquiv)).trans h.outer.nilOrbitEquiv

/-- `nilOrbitCentProd` preserves regular nilpotent orbits. -/
theorem nilOrbitCentProd_mem_nilReg_iff
    (O' : NilOrbit (grpCentralizer (d').G (y' : (d').ambientˣ))
      (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)))
    (O₁ : NilOrbit (d.txH t₁) (d.txT t₁)) (O₂ : NilOrbit (d.txH t₂) (d.txT t₂)) :
    nilOrbitCentProd h (O', (O₁, O₂)) ∈ NilReg _ _ ↔
      O' ∈ NilReg _ _ ∧ O₁ ∈ NilReg _ _ ∧ O₂ ∈ NilReg _ _ := by
  have hH0 : ∀ g ∈ grpCentralizer (d').G (y' : (d').ambientˣ),
      ∀ Y ∈ lieCentralizer (d').lie _, _ ∈ lieCentralizer _ _ := fun _ hg _ hY =>
    conj_mem_lieCentralizer (fun k hk W hW => (d').conj_mem_lie ⟨k, hk⟩ hW) hg hY
  have h0 := conj_centProd_fixAmb_iff h
  refine (h.outer.nilOrbitEquiv_mem_nilReg_iff _ _).trans (and_congr
    ((nilOrbitCongrOfConj_mem_nilReg_iff h0.1 h0.2 (conj_mem_map_algHom _ _ _ hH0) _).trans
      (nilOrbitMapEquiv_mem_nilReg_iff _ (d.fixAmb_injective hx) _ _ hH0 O')) ?_)
  exact (h.inner.nilOrbitEquiv_mem_nilReg_iff _ _).trans (and_congr
    ((txFactorFst h).nilOrbitEquiv_mem_nilReg_iff h.inner.conj₁ O₁)
    ((txFactorSnd h).nilOrbitEquiv_mem_nilReg_iff h.inner.conj₂ O₂))

/-- **Product formula for `ĵ` at `y = centProd (y', t₁, t₂)`**, for the decomposition
`G_x = G'_x × G''_x` of Beuzart-Plessis, Astérisque 418, (11.1.1), p. 234, with `ĵ(O, ·)` as in
§1.8, p. 34: for regular semisimple `Y' ∈ 𝔤'_{y'}`, `Z₁ ∈ 𝔱_{x, t₁}`, `Z₂ ∈ 𝔱_{x, t₂}`,

  `ĵ^{𝔤_y}(Φ O' + (O₁, j (2^{-(2r+1)} O₂)), Φ Y' + (Z₁, j Z₂)) =`
  `ĵ^{𝔤'_{y'}}(O', Y') · ĵ^{𝔱_{x, t₁}}(O₁, Z₁) · ĵ^{𝔱_{x, t₂}}(O₂, Z₂)`,

where `𝔤'_{y'}` carries `d'.bilin` and both `𝔱_{x, tᵢ}` carry `cliffTraceBilin d.QW`.  The orbit on
the left is `nilOrbitCentProd (O', (O₁, O₂))`; the factor `2^{-(2r+1)}` compensates
`cliffTraceBilin d.QV (j X) (j Y) = 2^{2r+1} cliffTraceBilin d.QW X Y`. -/
theorem jHat_centProd_product (ψ : NontrivialAddChar F)
    (O' : NilOrbit (grpCentralizer (d').G (y' : (d').ambientˣ))
      (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)))
    (O₁ : NilOrbit (d.txH t₁) (d.txT t₁)) (O₂ : NilOrbit (d.txH t₂) (d.txT t₂))
    {Y' : (d').ambient}
    (hY' : Y' ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient))
    (hY'r : IsRegularSS (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) Y')
    {Z₁ Z₂ : CliffordAlgebra d.QW} (hZ₁ : Z₁ ∈ d.txT t₁) (hZ₁r : IsRegularSS (d.txT t₁) Z₁)
    (hZ₂ : Z₂ ∈ d.txT t₂) (hZ₂r : IsRegularSS (d.txT t₂) Z₂) :
    jHat (d.cpG hx y' t₁ t₂)
        (lieCentralizer d.lie (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient))
        d.bilin ψ (nilOrbitCentProd h (O', (O₁, O₂))) (Φ Y' + (Z₁, j Z₂)) =
      jHat (grpCentralizer (d').G (y' : (d').ambientˣ))
          (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) (d').bilin ψ O' Y' *
        jHat (d.txH t₁) (d.txT t₁) (cliffTraceBilin d.QW) ψ O₁ Z₁ *
        jHat (d.txH t₂) (d.txT t₂) (cliffTraceBilin d.QW) ψ O₂ Z₂ := by
  have hr := (isRegularSS_centProd_add_iff h hY' hZ₁ hZ₂).mpr ⟨hY'r, hZ₁r, hZ₂r⟩
  obtain ⟨r₁, r₂, S₁, hS₁, S₂, hS₂, rfl, rfl, hs⟩ := exists_scalar_split (hx := hx) hZ₁ hZ₂
  have h₀ := (d.mem_lieMapFixAmb hx y').mpr
    ⟨_, add_mem hY' (scalar_mem_lieCentralizer _ _ r₁ r₂), rfl⟩
  have h₁ := ((txFactorFst h).mem _).mpr ⟨S₁, hS₁, rfl⟩
  have h₂ := ((txFactorSnd h).mem _).mpr ⟨S₂, hS₂, rfl⟩
  have D := jHatDatum_cp h ψ
  have D' := jHatDatum_pair h ψ
  have hssO := d.isSS_centProd_outer hx y' t₁ t₂
  have hssI := d.isSS_centProd_inner t₁ t₂
  rw [hs] at hr ⊢
  have hr' := ((h.outer.isRegularSS_add_iff hssO h₀
    (add_mem (h.inner.le₁ h₁) (h.inner.le₂ h₂))).mp hr).2
  refine (h.outer.jHat_sumEquiv_of_forall (d.bilin_orth_centProd_outer hx y' t₁ t₂)
    d.bilin_lie_invariant D.nondeg D.chart hssO D.isOpen D.exists_jHat
    (⟨_, h₀⟩, ⟨_, add_mem (h.inner.le₁ h₁) (h.inner.le₂ h₂)⟩) hr).trans ?_
  rw [mul_assoc]
  refine congrArg₂ _ (jHat_centProd_factor0 h ψ O' hY' hY'r r₁ r₂) ?_
  refine (h.inner.jHat_sumEquiv_of_forall (d.bilin_orth_centProd_inner t₁ t₂)
    d.bilin_lie_invariant D'.nondeg D'.chart hssI D'.isOpen D'.exists_jHat
    (⟨_, h₁⟩, ⟨_, h₂⟩) hr').trans ?_
  exact congrArg₂ _
    ((txFactorFst h).jHat_eq ψ h.xss h.ss₁ (jHatDatum_fst h ψ) O₁ r₁ hS₁ hZ₁r)
    ((txFactorSnd h).jHat_eq ψ h.xss h.ss₂ (jHatDatum_snd h ψ) O₂ r₂ hS₂ hZ₂r)

/-- Openness and nonemptiness of the regular semisimple locus pass to the right summand of an
ideal sum. -/
private theorem isOpen_right_of_isIdealSum {G : Subgroup d.ambientˣ}
    {𝔥 𝔪₁ 𝔪₂ : LieSubalgebra F d.ambient} (hS : IsIdealSum G 𝔥 𝔪₁ 𝔪₂)
    (hss : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, IsSS F (a + c) → IsSS F a ∧ IsSS F c)
    (hopen : IsOpen {Z : ↥𝔥 | IsRegularSS 𝔥 (Z : d.ambient)})
    (hex : ∃ Z : ↥𝔥, IsRegularSS 𝔥 (Z : d.ambient)) :
    IsOpen {Z : ↥𝔪₂ | IsRegularSS 𝔪₂ (Z : d.ambient)} ∧
      ∃ Z : ↥𝔪₂, IsRegularSS 𝔪₂ (Z : d.ambient) := by
  obtain ⟨Z, hZ⟩ := hex
  obtain ⟨⟨A₀, B₀⟩, rfl⟩ := hS.sumEquiv.surjective Z
  have hr := (hS.isRegularSS_sumEquiv_iff hss _).mp hZ
  refine ⟨?_, ⟨B₀, hr.2⟩⟩
  convert hopen.preimage (hS.sumHomeomorph.continuous.comp (Continuous.prodMk_right A₀)) using 1
  ext B
  exact ⟨fun hB => (hS.isRegularSS_sumEquiv_iff hss (A₀, B)).mpr ⟨hr.1, hB⟩,
    fun hB => ((hS.isRegularSS_sumEquiv_iff hss (A₀, B)).mp hB).2⟩

include h in
/-- The regular semisimple sets of `𝔱_{x, t₁}` and `𝔱_{x, t₂}` are open at any good point
`y = centProd (y', t₁, t₂)`. -/
theorem IsGoodCentProd.isOpen_txT :
    IsOpen {S : ↥(d.txT t₁) | IsRegularSS (d.txT t₁) (S : CliffordAlgebra d.QW)} ∧
      IsOpen {S : ↥(d.txT t₂) | IsRegularSS (d.txT t₂) (S : CliffordAlgebra d.QW)} := by
  have hyss := d.isSS_centProd hx y' t₁ t₂ h.yss h.ss₁ h.ss₂
  obtain ⟨Z, hZ, hZr⟩ := exists_isRegularSS_lieCentralizer d _ hyss
  have hpair := isOpen_right_of_isIdealSum h.outer (d.isSS_centProd_outer hx y' t₁ t₂)
    (isOpen_setOf_isRegularSS_lieCentralizer d _ hyss) ⟨⟨Z, hZ⟩, hZr⟩
  have hfst := isOpen_right_of_isIdealSum h.inner.symm
    (fun a ha c hc hac => (d.isSS_centProd_inner t₁ t₂ c hc a ha (add_comm a c ▸ hac)).symm)
    hpair.1 hpair.2
  have hsnd := isOpen_right_of_isIdealSum h.inner (d.isSS_centProd_inner t₁ t₂) hpair.1 hpair.2
  exact ⟨(txFactorFst h).isOpen_txT hfst.1, (txFactorSnd h).isOpen_txT hsnd.1⟩

include h in
/-- **Orbit measures and `ĵ` exist on `((T_x)_{t₁}, 𝔱_{x, t₁})`** at any good point
`y = centProd (y', t₁, t₂)`. -/
theorem exists_isOrbitMeasure_isJHat_lieTx_grpCentralizer (ψ : NontrivialAddChar F)
    (O : NilOrbit (d.txH t₁) (d.txT t₁)) :
    (∃ μ, IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O μ) ∧
      ∃ i, IsJHat _ _ (cliffTraceBilin d.QW) ψ O i :=
  (txFactorFst h).exists_jHat_txT ψ
    (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate h.xss t₁ h.ss₁)
    (d.restrictForm_cliffTraceBilin_lieTxTraceless_cent_nondegenerate h.xss t₁ h.ss₁)
    (jHatDatum_fst h ψ).exists_jHat O

end ProductFormula

/-! ## 3. Unconditional `IsJHat` and openness of regular sets on `(Z_{T_x}(Y), (𝔱_x)_Y)` -/

section LieCentralizer

variable (d : GGPData F) {x : ↥(GSpin d.QW)}

/-- For semisimple `x ∈ GSpin(W)(F)` and semisimple `Y ∈ 𝔱_x`, there is a small
`t = x e^{s Y} ∈ T_x` with `W'_t = W'_x`, `t` semisimple, `G_{centProd (1, t, x)} ⊆ G_x`, and
`(Z_{T_x}(Y), (𝔱_x)_Y) = ((T_x)_t, 𝔱_{x, t})`. -/
private theorem exists_torusOf_centProd_eq_lieCentralizer
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {Y : CliffordAlgebra d.QW} (hY : Y ∈ d.lieTx x) (hYss : IsSS F Y) :
    let hx := isNondeg_fixedSub_of_isSS d.nondeg x hxss
    ∃ t : ↥(d.torusOf x),
      fixedSub (t : ↥(GSpin d.QW)) = fixedSub x ∧
      IsSS F (d.txU t : CliffordAlgebra d.QW) ∧
      (∀ g : ↥d.G,
        g * d.centProd hx (1, (t, ⟨x, d.self_mem_torusOf x⟩)) =
          d.centProd hx (1, (t, ⟨x, d.self_mem_torusOf x⟩)) * g →
        g * d.diag x = d.diag x * g) ∧
      lieGrpCentralizer (d.txAmb x) Y = d.txH t ∧
      lieCentralizer (d.lieTx x) Y = d.txT t := by
  intro hx
  have := IsModuleTopology.toContinuousSMul F (CliffordAlgebra d.QW)
  obtain ⟨ω₀, hω₀, hexp⟩ := d.exists_nhds_mul_expA_conj_tx hxss
  obtain ⟨N', hN', N, hN, hcent⟩ := d.exists_nhds_hcent_centProd hx hxss
  obtain ⟨V, hV, hVN⟩ := (mem_nhds_subtype _ _ _).mp hN
  have ht_lim : Tendsto (fun s : F => s • Y) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' (0 : F) (0 : CliffordAlgebra d.QW)
      (zero_smul F Y)).mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨hsω, hsV⟩, hs0⟩ := ((ht_lim.eventually
    (inter_mem hω₀ (eventually_mul_expA_mem F hV))).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht_eq, htc, ht_ss, ht_fix, -⟩ :=
    hexp (s • Y) ((d.lieTx x).smul_mem s hY) ⟨1, s • Y, hsω, by simp⟩
  have hc : ∀ W : CliffordAlgebra d.QW,
      Commute W (d.txU t : CliffordAlgebra d.QW) ↔
        Commute W ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧ Commute W Y := by
    intro W
    refine (htc W).trans (and_congr_right fun _ => ⟨fun hW => ?_, fun hW => hW.smul_right s⟩)
    have hW' : W * (s • Y) = (s • Y) * W := hW.eq
    rw [mul_smul_comm, smul_mul_assoc] at hW'
    exact smul_right_injective _ hs0 hW'
  refine ⟨t, ht_fix, ht_ss (isSS_smul s hYss), hcent 1 (mem_of_mem_nhds hN') t
    (hVN (hsV _ ht_eq)) _ (mem_of_mem_nhds hN), ?_, ?_⟩
  · unfold txH
    rw [← lieGrpCentralizer_grpCentralizer_eq (G := d.txAmb x) hc, ← d.txAmb_eq_grpCentralizer]
  · unfold txT
    rw [← lieCentralizer_lieCentralizer_eq (𝔤 := d.lieTx x) hc, ← d.lieTx_eq_lieCentralizer]

/-- **Orbit measures and `ĵ` exist on `(Z_{T_x}(Y), (𝔱_x)_Y)`** for every semisimple
`x ∈ GSpin(W)(F)` and every semisimple `Y ∈ 𝔱_x` (Beuzart-Plessis, Astérisque 418, §1.8, p. 34):
take `t = x e^{s Y}` for tiny `s ≠ 0` so `(Z_{T_x}(Y), (𝔱_x)_Y) = ((T_x)_t, 𝔱_{x, t})` and
`y = centProd (1, t, x)` lies near `diag x`, then apply
`exists_isOrbitMeasure_isJHat_lieTx_grpCentralizer`. -/
theorem exists_isOrbitMeasure_isJHat_lieTx_lieCentralizer (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {Y : CliffordAlgebra d.QW} (hY : Y ∈ d.lieTx x) (hYss : IsSS F Y)
    (O : NilOrbit (lieGrpCentralizer (d.txAmb x) Y) (lieCentralizer (d.lieTx x) Y)) :
    (∃ μ, IsOrbitMeasure (lieGrpCentralizer (d.txAmb x) Y) (lieCentralizer (d.lieTx x) Y)
        (cliffTraceBilin d.QW) ψ O μ) ∧
      ∃ j, IsJHat (lieGrpCentralizer (d.txAmb x) Y) (lieCentralizer (d.lieTx x) Y)
        (cliffTraceBilin d.QW) ψ O j := by
  set hx := isNondeg_fixedSub_of_isSS d.nondeg x hxss
  obtain ⟨t, ht_fix, ht_ss, hcent, hG, h𝔤⟩ :=
    d.exists_torusOf_centProd_eq_lieCentralizer hxss hY hYss
  have hgood : d.IsGoodCentProd hx 1 t ⟨x, d.self_mem_torusOf x⟩ :=
    ⟨hxss, isSS_one F, ht_fix, rfl, ht_ss, hxss, hcent⟩
  exact (exists_isOrbitMeasure_nilOrbitCongr_iff hG h𝔤 (cliffTraceBilin d.QW) ψ O).mp
    (exists_isOrbitMeasure_isJHat_lieTx_grpCentralizer hgood ψ _)

/-- The regular semisimple set of `(𝔱_x)_Y` is open for every semisimple `Y ∈ 𝔱_x`. -/
theorem isOpen_setOf_isRegularSS_lieTx_lieCentralizer
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {Y : CliffordAlgebra d.QW} (hY : Y ∈ d.lieTx x) (hYss : IsSS F Y) :
    IsOpen {Z : ↥(lieCentralizer (d.lieTx x) Y) |
      IsRegularSS (lieCentralizer (d.lieTx x) Y) (Z : CliffordAlgebra d.QW)} := by
  set hx := isNondeg_fixedSub_of_isSS d.nondeg x hxss
  obtain ⟨t, ht_fix, ht_ss, hcent, -, h𝔤⟩ :=
    d.exists_torusOf_centProd_eq_lieCentralizer hxss hY hYss
  have hgood : d.IsGoodCentProd hx 1 t ⟨x, d.self_mem_torusOf x⟩ :=
    ⟨hxss, isSS_one F, ht_fix, rfl, ht_ss, hxss, hcent⟩
  rw [h𝔤]
  exact hgood.isOpen_txT.1

end LieCentralizer

end GGPData

end GSpinGGP
