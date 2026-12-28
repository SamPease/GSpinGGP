/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpinExp
import GSpinGGP.Foundations.SoCentralizer
import GSpinGGP.TraceFormula.TxTraceForm
import GSpinGGP.TraceFormula.TxConjMeasure
import GSpinGGP.TraceFormula.JHatScale
import GSpinGGP.TraceFormula.JHatCentral
import GSpinGGP.TraceFormula.DescentDomainTorus
import GSpinGGP.TraceFormula.EllipticLieDescent
import GSpinGGP.TraceFormula.CentProdFn
import GSpinGGP.GGP.TorusCount

/-!
# Exponential chart, trace form, and orbit-measure uniqueness on `T_x`

Let `x ∈ GSpin(W)(F)` be semisimple, `T_x = torusOf x`, `txAmb x ⊆ C(W)ˣ`, `𝔱_x = lieTx x`, and
`𝔰_x = lieTxTraceless x`.  This file collects the local structure of `T_x` near `x` needed for
the product centralizer decomposition and slices along `centProd` (Beuzart-Plessis, Astérisque 418,
§3.2, p. 63; Waldspurger 2010, Compositio Math. 146, §3.1):

* `GGPData.txU`, `GGPData.txH`, `GGPData.txT`, `GGPData.txS`: shorthands for a unit `t ∈ T_x(F)`
  and its centralizers `(T_x)_t`, `𝔱_{x, t}`, `𝔰_{x, t}`.
* `GGPData.txAmb_eq_grpCentralizer`, `GGPData.lieTx_eq_lieCentralizer`: `T_x` and `𝔱_x` centralize
  `x`.
* `GGPData.IsTxExp`, `GGPData.torusConj`, `GGPData.IsTxNbhd`: exponential relation `t = x e^Y`,
  `T_x`-conjugation on `C(W)`, and the small invariant clopen neighbourhoods in `𝔱_x`.
* `GGPData.eventually_expA_mem_torusOf`, `GGPData.eventually_expA_mem_txAmb`,
  `GGPData.eventually_mem_lieTx_of_expA_mem`, `GGPData.exists_nhds_fixedSub_eq_of_isTxExp`,
  `GGPData.exists_nhds_mul_expA_conj_tx`, `GGPData.exists_nhds_expA_add_algebraMap_conj_tx`:
  exponential charts for `T_x` at `1` and at `x`.
* `GGPData.exists_jordan_lieTxTraceless_cent`,
  `GGPData.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate`,
  `GGPData.restrictForm_cliffTraceBilin_lieTxTraceless_cent_nondegenerate`,
  `GGPData.isOrbitMeasure_unique_lieTx_grpCentralizer`,
  `GGPData.isOrbitMeasure_unique_lieTx_lieCentralizer`,
  `GGPData.isOrbitMeasure_unique_lieTxTraceless_grpCentralizer`: Jordan closure, nondegeneracy of
  the trace form, and orbit-measure uniqueness on centralizers in `T_x`.
* `GGPData.commute_centProd_diag`, `GGPData.exists_nhds_hcent_centProd`: local control
  `G_{centProd (n', k₁, k₂)} ⊆ G_x` near `(1, x, x)`.
-/

noncomputable section

open CliffordAlgebra MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

section Basic

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)}

/-- `t ∈ T_x(F)` viewed as a unit of `C(W)`. -/
abbrev txU (t : ↥(d.torusOf x)) : (CliffordAlgebra d.QW)ˣ := (t : ↥(GSpin d.QW))

/-- The group centralizer `(T_x)_t` inside `C(W)ˣ`. -/
abbrev txH (t : ↥(d.torusOf x)) : Subgroup (CliffordAlgebra d.QW)ˣ :=
  grpCentralizer (d.txAmb x) (d.txU t)

/-- The Lie centralizer `𝔱_{x, t}` inside `C(W)`. -/
abbrev txT (t : ↥(d.torusOf x)) : LieSubalgebra F (CliffordAlgebra d.QW) :=
  lieCentralizer (d.lieTx x) (d.txU t : CliffordAlgebra d.QW)

/-- The traceless Lie centralizer `𝔰_{x, t}` inside `C(W)`. -/
abbrev txS (t : ↥(d.torusOf x)) : LieSubalgebra F (CliffordAlgebra d.QW) :=
  lieCentralizer (d.lieTxTraceless x) (d.txU t : CliffordAlgebra d.QW)

/-- `T_x(F)` centralizes `x`. -/
theorem txAmb_eq_grpCentralizer :
    d.txAmb x = grpCentralizer (d.txAmb x) (x : (CliffordAlgebra d.QW)ˣ) := by
  refine le_antisymm (fun g hg => ⟨hg, ?_⟩) inf_le_left
  obtain ⟨u, hu, rfl⟩ := hg
  exact Subgroup.mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp hu.1))

/-- `𝔱_x` centralizes `x`. -/
theorem lieTx_eq_lieCentralizer : d.lieTx x =
    lieCentralizer (d.lieTx x) ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
  le_antisymm (fun _ hX => mem_lieCentralizer.mpr ⟨hX, (mem_lieTx.mp hX).2.1.symm⟩)
    fun _ hX => (mem_lieCentralizer.mp hX).1

/-- Conjugation by `g ∈ txAmb x` preserves `𝔱_x`. -/
private theorem conj_mem_lieTx_of_mem_txAmb {g : (CliffordAlgebra d.QW)ˣ} (hg : g ∈ d.txAmb x)
    {Y : CliffordAlgebra d.QW} (hY : Y ∈ d.lieTx x) :
    (g : CliffordAlgebra d.QW) * Y * (↑g⁻¹ : CliffordAlgebra d.QW) ∈ d.lieTx x := by
  obtain ⟨t, htT, rfl⟩ := hg
  exact conj_mem_lieTx ⟨t, htT⟩ hY

/-- Conjugation by `g ∈ txAmb x` preserves `𝔰_x`. -/
private theorem conj_mem_lieTxTraceless_of_mem_txAmb {g : (CliffordAlgebra d.QW)ˣ}
    (hg : g ∈ d.txAmb x) {Y : CliffordAlgebra d.QW} (hY : Y ∈ d.lieTxTraceless x) :
    (g : CliffordAlgebra d.QW) * Y * (↑g⁻¹ : CliffordAlgebra d.QW) ∈ d.lieTxTraceless x := by
  obtain ⟨t, htT, rfl⟩ := hg
  exact conj_mem_lieTxTraceless ⟨t, d.torusOf_le_pmNormalizer htT⟩ hY

/-- Conjugation by `(T_x)_t` preserves `𝔰_{x, t}`. -/
theorem conj_mem_txS (t : ↥(d.torusOf x)) : ∀ g ∈ d.txH t, ∀ Y ∈ d.txS t,
    (g : CliffordAlgebra d.QW) * Y * (↑g⁻¹ : CliffordAlgebra d.QW) ∈ d.txS t :=
  fun _ hg _ hY => conj_mem_lieCentralizer
    (fun _ hk _ hW => d.conj_mem_lieTxTraceless_of_mem_txAmb hk hW) hg hY

/-- Conjugation by `(T_x)_t` preserves `𝔱_{x, t}`. -/
theorem conj_mem_txT (t : ↥(d.torusOf x)) : ∀ g ∈ d.txH t, ∀ Y ∈ d.txT t,
    (g : CliffordAlgebra d.QW) * Y * (↑g⁻¹ : CliffordAlgebra d.QW) ∈ d.txT t :=
  fun _ hg _ hY => conj_mem_lieCentralizer
    (fun _ hk _ hW => d.conj_mem_lieTx_of_mem_txAmb hk hW) hg hY

/-- Elements of `F · 1 ⊆ C(W)` are central. -/
theorem commute_of_mem_span_one {Z : CliffordAlgebra d.QW}
    (hZ : Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)}) (a : CliffordAlgebra d.QW) :
    Commute Z a := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
  exact (Commute.one_left a).smul_left c

/-- `𝔱_{x, t} = F · 1 ⊕ 𝔰_{x, t}` (sum part). -/
theorem lieTx_cent_eq_span_one_sup_lieTxTraceless_cent (t : CliffordAlgebra d.QW) :
    (lieCentralizer (d.lieTx x) t).toSubmodule =
      Submodule.span F {(1 : CliffordAlgebra d.QW)} ⊔
        (lieCentralizer (d.lieTxTraceless x) t).toSubmodule := by
  have h1 : (1 : CliffordAlgebra d.QW) ∈ lieCentralizer (d.lieTx x) t :=
    mem_lieCentralizer.mpr ⟨by simpa using d.algebraMap_mem_lieTx (x := x) 1, by simp⟩
  apply le_antisymm
  · intro Z hZ
    obtain ⟨hZT, hZt⟩ := mem_lieCentralizer.mp hZ
    have hZ' : Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)} ⊔
        (d.lieTxTraceless x).toSubmodule := by
      rw [← d.lieTx_eq_span_one_sup_lieTxTraceless x]; exact hZT
    obtain ⟨a, ha, S, hS, rfl⟩ := Submodule.mem_sup.mp hZ'
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    have hat : t * (r • (1 : CliffordAlgebra d.QW)) = (r • (1 : CliffordAlgebra d.QW)) * t := by
      simp
    have hSt : t * S = S * t := by
      have := hZt
      rw [mul_add, add_mul, hat] at this
      exact add_left_cancel this
    exact Submodule.add_mem_sup (Submodule.smul_mem _ r (Submodule.subset_span rfl))
      (mem_lieCentralizer.mpr ⟨hS, hSt⟩)
  · refine sup_le ?_ (fun _ hS => mem_lieCentralizer.mpr
        ⟨(mem_lieCentralizer.mp hS).1.1, (mem_lieCentralizer.mp hS).2⟩)
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact h1

/-- `F · 1 ∩ 𝔰_{x, t} = 0`. -/
theorem disjoint_span_one_lieTxTraceless_cent (t : CliffordAlgebra d.QW) :
    Disjoint (Submodule.span F {(1 : CliffordAlgebra d.QW)})
      (lieCentralizer (d.lieTxTraceless x) t).toSubmodule :=
  (d.disjoint_span_one_lieTxTraceless x).mono_right fun _ h => (mem_lieCentralizer.mp h).1

/-- `𝔰_{x, t}` is closed under Jordan decomposition for any `t ∈ C(W)`. -/
theorem exists_jordan_lieTxTraceless_cent (t : CliffordAlgebra d.QW) {S : CliffordAlgebra d.QW}
    (hS : S ∈ lieCentralizer (d.lieTxTraceless x) t) :
    ∃ s ∈ lieCentralizer (d.lieTxTraceless x) t, ∃ n ∈ lieCentralizer (d.lieTxTraceless x) t,
      IsSS F s ∧ IsNilpotent n ∧ Commute s n ∧ S = s + n := by
  obtain ⟨⟨hST, -⟩, hSt⟩ := mem_lieCentralizer.mp hS
  obtain ⟨hSg, hSx, hSw⟩ := mem_lieTx.mp hST
  obtain ⟨s, -, n, hnadj, hss, hnil, hSsn, -, hn_g⟩ := exists_jordan_gspin (F := F) hSg
  have hcn : ∀ y : CliffordAlgebra d.QW, Commute S y → Commute n y := fun y hy =>
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hnadj hy.symm.eq).symm
  have hnw : ∀ w ∈ fixedSub x, adV d.QW n w = 0 := fun w hw => by
    have hSw' : Commute S (ι d.QW w) := by
      have h := ι_adV hSg w
      rw [hSw w hw, map_zero] at h
      exact sub_eq_zero.mp h.symm
    apply ι_injective d.QW
    rw [ι_adV hn_g w, (hcn _ hSw').eq, sub_self, map_zero]
  have hn_so : n ∈ soSub d.QW := ⟨hn_g, cliffTrace_eq_zero_of_isNilpotent d.QW hnil⟩
  have hn_mem : n ∈ lieCentralizer (d.lieTxTraceless x) t :=
    mem_lieCentralizer.mpr ⟨⟨mem_lieTx.mpr ⟨hn_g, (hcn _ hSx).eq, hnw⟩, hn_so⟩,
      (hcn t (show Commute S t from hSt.symm)).eq.symm⟩
  have hs_mem : s ∈ lieCentralizer (d.lieTxTraceless x) t := by
    rw [show s = S - n from eq_sub_of_add_eq hSsn.symm]
    exact (lieCentralizer (d.lieTxTraceless x) t).sub_mem hS hn_mem
  have hcsn : Commute s n := by
    have hSn : Commute n S := hcn S (Commute.refl S)
    rw [show s = S - n from eq_sub_of_add_eq hSsn.symm]
    exact hSn.symm.sub_left (Commute.refl n)
  exact ⟨s, hs_mem, n, hn_mem, hss, hnil, hcsn, hSsn⟩

variable (x) in
/-- Conjugation `s Y s⁻¹` in `C(W)` by `s ∈ T_x(F)`. -/
def torusConj (s : ↥(d.torusOf x)) (Y : CliffordAlgebra d.QW) : CliffordAlgebra d.QW :=
  (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
    ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)

variable (x) in
/-- An open and closed `T_x`-invariant subset `ω ⊆ 𝔱_x` contained in the `T_x`-conjugates of
`ω₀`. -/
structure IsTxNbhd (ω₀ ω : Set (CliffordAlgebra d.QW)) : Prop where
  isOpen : IsOpen (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x))
  isClosed : IsClosed (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x))
  conj_mem : ∀ s : ↥(d.torusOf x), ∀ Y ∈ ω, d.torusConj x s Y ∈ ω
  small : ∀ Y ∈ ω, ∃ s : ↥(d.torusOf x), ∃ Z ∈ ω₀, Y = d.torusConj x s Z

variable {d x} in
/-- `IsTxNbhd` is monotone in `ω₀`. -/
theorem IsTxNbhd.mono {ω₀ ω₀' ω : Set (CliffordAlgebra d.QW)} (h : d.IsTxNbhd x ω₀ ω)
    (hω : ω₀ ⊆ ω₀') : d.IsTxNbhd x ω₀' ω :=
  { h with small := fun Y hY => let ⟨s, Z, hZ, e⟩ := h.small Y hY; ⟨s, Z, hω hZ, e⟩ }

/-- Conjugating `t ∈ T_x` by `s ∈ T_x` preserves the property `fixedSub t = fixedSub x`. -/
theorem fixedSub_eq_of_conj_torusOf {s t : ↥(d.torusOf x)}
    (h : fixedSub ((s * t * s⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) = fixedSub x) :
    fixedSub (t : ↥(GSpin d.QW)) = fixedSub x := by
  have h1 := d.fixedSub_conj_eq_of_fixedSub_eq (s : ↥(GSpin d.QW))⁻¹ h
  have hst : (s : ↥(GSpin d.QW))⁻¹ * ((s * t * s⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) *
      ((s : ↥(GSpin d.QW))⁻¹)⁻¹ = (t : ↥(GSpin d.QW)) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]; group
  have hsx : (s : ↥(GSpin d.QW))⁻¹ * x * ((s : ↥(GSpin d.QW))⁻¹)⁻¹ = x := by
    have h := Subgroup.mem_centralizer_singleton_iff.mp s.property.1
    rw [inv_inv, mul_assoc, ← h, ← mul_assoc, inv_mul_cancel, one_mul]
  rwa [hst, hsx] at h1

/-- Every image element `centProd p` commutes with `diag x` in `d.ambient`. -/
theorem commute_centProd_diag (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    Commute (((d.centProd hx p : ↥d.G) : d.ambientˣ) : d.ambient)
      (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) := by
  have h1 : d.centProd hx p ∈ Subgroup.centralizer {d.diag x} := by
    rw [← d.range_centProd hx hxss]; exact ⟨p, rfl⟩
  exact congrArg (fun u : ↥d.G => ((u : d.ambientˣ) : d.ambient))
    (Subgroup.mem_centralizer_singleton_iff.mp h1)

/-- Near `(1, x, x)`, `G_{centProd (n', k₁, k₂)} ⊆ G_x`. -/
theorem exists_nhds_hcent_centProd (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ N' ∈ 𝓝 (1 : ↥(d.restrictFix x hx).G),
      ∃ N'' ∈ 𝓝 (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)),
        ∀ n' ∈ N', ∀ k₁ ∈ N'', ∀ k₂ ∈ N'', ∀ g : ↥d.G,
          g * d.centProd hx (n', (k₁, k₂)) = d.centProd hx (n', (k₁, k₂)) * g →
          g * d.diag x = d.diag x * g := by
  have hdx := isSS_diag_of_isSS d hxss
  obtain ⟨S, hSo, hxS, -, -, hS⟩ := exists_isOpen_centralizer_le (𝕜 := F) hdx
  set xT : ↥(d.torusOf x) := ⟨x, d.self_mem_torusOf x⟩
  let f : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)) → d.ambient :=
    fun p => ((d.centProd hx p : ↥d.G) : d.ambientˣ)
  have hf : Continuous f :=
    Units.continuous_val.comp (continuous_subtypeVal.comp (d.continuous_centProd hx))
  have hf1 : f (1, (xT, xT)) = (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) := by
    change (((d.centProd hx (1, (xT, xT)) : ↥d.G) : d.ambientˣ) : d.ambient) = _
    rw [centProd_apply, map_one, one_mul]; rfl
  have hpre : f ⁻¹' S ∈ 𝓝 ((1 : ↥(d.restrictFix x hx).G), (xT, xT)) :=
    hf.continuousAt.preimage_mem_nhds (hf1 ▸ hSo.mem_nhds hxS)
  obtain ⟨N', hN', B, hB, hNB⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨N₁, hN₁, N₂, hN₂, hN₁₂⟩ := mem_nhds_prod_iff.mp hB
  refine ⟨N', hN', N₁ ∩ N₂, inter_mem hN₁ hN₂, fun n' hn' k₁ hk₁ k₂ hk₂ g hg => ?_⟩
  have hmem : f (n', (k₁, k₂)) ∈ S := hNB (Set.mk_mem_prod hn' (hN₁₂ (Set.mk_mem_prod hk₁.1 hk₂.2)))
  have hpx := d.commute_centProd_diag hx hxss (n', (k₁, k₂))
  have hg' : ((g : d.ambientˣ) : d.ambient) * f (n', (k₁, k₂)) =
      f (n', (k₁, k₂)) * ((g : d.ambientˣ) : d.ambient) :=
    congrArg (fun k : ↥d.G => ((k : d.ambientˣ) : d.ambient)) hg
  exact Subtype.ext (Units.ext (hS _ hmem hpx _ hg').eq)

end Basic

section Ultrametric

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)}

/-- Elements of `F · 1 ⊆ C(W)` are semisimple. -/
theorem isSS_of_mem_span_one {Z : CliffordAlgebra d.QW}
    (hZ : Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)}) : IsSS F Z := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
  rw [← Algebra.algebraMap_eq_smul_one]; exact isSS_algebraMap c

variable (x) in
/-- `t = x e^Y` in `C(W)`. -/
def IsTxExp (t : ↥(d.torusOf x)) (Y : CliffordAlgebra d.QW) : Prop :=
  (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
    ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * expA F Y

/-- `e^Y ∈ T_x(F)` for `Y ∈ 𝔱_x` near `0`. -/
theorem eventually_expA_mem_torusOf :
    ∀ᶠ Y in 𝓝 (0 : CliffordAlgebra d.QW), Y ∈ d.lieTx x →
      ∃ t : ↥(d.torusOf x),
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F Y := by
  obtain ⟨U, hU, hGSpin⟩ := MovedPart.exists_nhds_expA_mem_GSpin (F := F) d.QW
  filter_upwards [hU] with Y hYU hY
  obtain ⟨g, hg⟩ := hGSpin Y hYU (mem_lieTx.mp hY).1
  exact ⟨⟨g, mem_torusOf_of_expA_of_mem_lieTx hY hg⟩, hg⟩

/-- `e^Y ∈ txAmb x` for `Y ∈ 𝔱_x` near `0`. -/
theorem eventually_expA_mem_txAmb :
    ∀ᶠ Y in 𝓝 (0 : CliffordAlgebra d.QW), Y ∈ d.lieTx x →
      ∃ t ∈ d.txAmb x, (t : CliffordAlgebra d.QW) = expA F Y := by
  filter_upwards [d.eventually_expA_mem_torusOf (x := x)] with Y hY hYl
  obtain ⟨t, ht⟩ := hY hYl
  exact ⟨(d.txAmbEquiv x t : (CliffordAlgebra d.QW)ˣ), (d.txAmbEquiv x t).property, ht⟩

/-- Converse: `e^Y ∈ txAmb x` for `Y` near `0` forces `Y ∈ 𝔱_x`. -/
theorem eventually_mem_lieTx_of_expA_mem :
    ∀ᶠ Y in 𝓝 (0 : CliffordAlgebra d.QW), ∀ t ∈ d.txAmb x,
      (t : CliffordAlgebra d.QW) = expA F Y → Y ∈ d.lieTx x := by
  obtain ⟨U, hU, hcomm⟩ := exists_nhds_commute_of_commute_expA F (A := CliffordAlgebra d.QW)
  filter_upwards [eventually_mem_gspin_of_expA_mem (F := F) d.QW, hU] with Y hYg hYU t ht hte
  obtain ⟨g, hgT, rfl⟩ := ht
  change ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F Y at hte
  have hYgs : Y ∈ gspin d.QW := hYg g hte
  have hgx : Commute ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) (expA F Y) := by
    have h := congrArg (fun k : ↥(GSpin d.QW) =>
      ((k : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (Subgroup.mem_centralizer_singleton_iff.mp hgT.1)
    change ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
        ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) at h
    rw [hte] at h
    exact h.symm
  refine mem_lieTx.mpr ⟨hYgs, (hcomm Y hYU _ hgx).eq.symm, fun w hw => ?_⟩
  have hgw : Commute (ι d.QW w) (expA F Y) := by
    have h := congrArg (ι d.QW) (hgT.2 w hw)
    rw [ι_specP] at h
    have h2 : ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * ι d.QW w =
        ι d.QW w * ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      calc ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * ι d.QW w
          = ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * ι d.QW w *
              (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
              ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
            rw [mul_assoc _ _ ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
              Units.inv_mul, mul_one]
        _ = ι d.QW w * ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by rw [h]
    rw [← hte]; exact h2.symm
  apply ι_injective d.QW
  rw [ι_adV hYgs w, (hcomm Y hYU (ι d.QW w) hgw).eq.symm, sub_self, map_zero]

/-- `cliffTraceBilin d.QW` is nondegenerate on `𝔱_{x, t}` for semisimple `x` and semisimple
`t ∈ T_x(F)`. -/
theorem restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (t : ↥(d.torusOf x))
    (htss : IsSS F (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (restrictForm (d.txT t) (cliffTraceBilin d.QW)).Nondegenerate :=
  restrictForm_lieCentralizer_nondegenerate_of_units
    (restrictForm_cliffTraceBilin_lieTx_nondegenerate hxss)
    (d.txU t) htss (fun _ hX => conj_mem_lieTx t hX) (fun X Y => cliffTraceBilin_conj d.QW _ X Y)

/-- `cliffTraceBilin d.QW` is nondegenerate on `𝔰_{x, t}` for semisimple `x` and semisimple
`t ∈ T_x(F)`. -/
theorem restrictForm_cliffTraceBilin_lieTxTraceless_cent_nondegenerate
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (t : ↥(d.torusOf x))
    (htss : IsSS F (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (restrictForm (d.txS t) (cliffTraceBilin d.QW)).Nondegenerate :=
  restrictForm_lieCentralizer_nondegenerate_of_units
    (restrictForm_cliffTraceBilin_lieTxTraceless_nondegenerate hxss)
    (d.txU t) htss
    (fun _ hX => conj_mem_lieTxTraceless ⟨t, d.torusOf_le_pmNormalizer t.property⟩ hX)
    (fun X Y => cliffTraceBilin_conj d.QW _ X Y)

/-- Uniqueness of orbit measures on `((T_x)_t, 𝔱_{x, t})`. -/
theorem isOrbitMeasure_unique_lieTx_grpCentralizer (ψ : NontrivialAddChar F)
    (t : (CliffordAlgebra d.QW)ˣ)
    (O : NilOrbit (grpCentralizer (d.txAmb x) t)
      (lieCentralizer (d.lieTx x) (t : CliffordAlgebra d.QW)))
    (μ ν : Measure ↥(lieCentralizer (d.lieTx x) (t : CliffordAlgebra d.QW)))
    (hμ : IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O μ)
    (hν : IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O ν) : μ = ν :=
  IsOrbitMeasure.eq_of_eventually_conj_eq_orbitMap
    (fun _ hg _ hY =>
      conj_mem_lieCentralizer (fun _ hk _ hZ => d.conj_mem_lieTx_of_mem_txAmb hk hZ) hg hY)
    (fun Y _ C hC _ hU => eventually_conj_eq_orbitMap F
      (eventually_expA_mem_grpCentralizer (d.eventually_expA_mem_txAmb (x := x)) t)
      (eventually_mem_lieCentralizer_of_expA_mem (d.eventually_mem_lieTx_of_expA_mem (x := x)) t)
      Y C hC hU) hμ hν

/-- Uniqueness of orbit measures on `(Z_{T_x}(Y), (𝔱_x)_Y)`. -/
theorem isOrbitMeasure_unique_lieTx_lieCentralizer (ψ : NontrivialAddChar F)
    (Y : CliffordAlgebra d.QW)
    (O : NilOrbit (lieGrpCentralizer (d.txAmb x) Y) (lieCentralizer (d.lieTx x) Y))
    (μ ν : Measure ↥(lieCentralizer (d.lieTx x) Y))
    (hμ : IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O μ)
    (hν : IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O ν) : μ = ν :=
  isOrbitMeasure_unique_lieCentralizer
    (fun _ hg _ hZ => d.conj_mem_lieTx_of_mem_txAmb (x := x) hg hZ)
    (d.eventually_expA_mem_txAmb (x := x))
    (d.eventually_mem_lieTx_of_expA_mem (x := x)) Y hμ hν

/-- Uniqueness of orbit measures on `((T_x)_t, 𝔰_{x, t})`. -/
theorem isOrbitMeasure_unique_lieTxTraceless_grpCentralizer (ψ : NontrivialAddChar F)
    (t : (CliffordAlgebra d.QW)ˣ)
    (O : NilOrbit (grpCentralizer (d.txAmb x) t)
      (lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW)))
    (μ ν : Measure ↥(lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW)))
    (hμ : IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O μ)
    (hν : IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O ν) : μ = ν := by
  have hle : lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW) ≤
      lieCentralizer (d.lieTx x) (t : CliffordAlgebra d.QW) :=
    fun _ h => mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp h).1.1, (mem_lieCentralizer.mp h).2⟩
  have hnil : ∀ N ∈ lieCentralizer (d.lieTx x) (t : CliffordAlgebra d.QW),
      IsNilpotent N → N ∈ lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW) :=
    fun _ hN hNn => mem_lieCentralizer.mpr
      ⟨⟨(mem_lieCentralizer.mp hN).1,
        ⟨(mem_lieTx.mp (mem_lieCentralizer.mp hN).1).1,
          cliffTrace_eq_zero_of_isNilpotent d.QW hNn⟩⟩,
        (mem_lieCentralizer.mp hN).2⟩
  obtain ⟨E, hE⟩ := exists_nilOrbitEquiv_of_le (G := grpCentralizer (d.txAmb x) t) hle hnil
  have horth : ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)},
      ∀ Y ∈ lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW),
        cliffTraceBilin d.QW Z Y = 0 :=
    fun _ hZ _ hY => cliffTraceBilin_span_one_soSub d.QW hZ (mem_lieCentralizer.mp hY).1.2
  have hG𝔪 : ∀ g ∈ grpCentralizer (d.txAmb x) t,
      ∀ Y ∈ lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW),
        (g : CliffordAlgebra d.QW) * Y * (↑g⁻¹ : CliffordAlgebra d.QW) ∈
          lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW) :=
    fun _ hg _ hY => conj_mem_lieCentralizer
      (fun _ hk _ hZ => d.conj_mem_lieTxTraceless_of_mem_txAmb (x := x) hk hZ) hg hY
  have hμ' := isOrbitMeasure_map_of_central ψ (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent t)
    (d.disjoint_span_one_lieTxTraceless_cent t) (fun _ => d.commute_of_mem_span_one) horth hG𝔪 hle
    (hE O) hμ
  have hν' := isOrbitMeasure_map_of_central ψ (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent t)
    (d.disjoint_span_one_lieTxTraceless_cent t) (fun _ => d.commute_of_mem_span_one) horth hG𝔪 hle
    (hE O) hν
  have heq := d.isOrbitMeasure_unique_lieTx_grpCentralizer (x := x) ψ t (E O) _ _ hμ' hν'
  set ι : ↥(lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW)) →
      ↥(lieCentralizer (d.lieTx x) (t : CliffordAlgebra d.QW)) := fun m => ⟨m, hle m.property⟩
  have hemb : MeasurableEmbedding ι := measurableEmbedding_inclusion (F := F) hle
  ext S hS
  have h1 := hemb.map_apply μ (ι '' S)
  have h2 := hemb.map_apply ν (ι '' S)
  rw [Set.preimage_image_eq _ hemb.injective] at h1 h2
  rw [← h1, ← h2, heq]

/-- `W'_t = W'_x` for `t = x e^Y` whenever `Y` is `T_x`-conjugate to an element near `0`. -/
theorem exists_nhds_fixedSub_eq_of_isTxExp
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ (s t : ↥(d.torusOf x)), ∀ Z ∈ ω₀,
      d.IsTxExp x t (d.torusConj x s Z) → fixedSub (t : ↥(GSpin d.QW)) = fixedSub x := by
  obtain ⟨V, hV, hVfix⟩ := d.exists_nhds_fixedSub_eq hxss
  obtain ⟨ω₀, hω₀, h⟩ := (eventually_mul_expA_mem F hV).exists_mem
  refine ⟨ω₀, hω₀, fun s t Z hZ ht => d.fixedSub_eq_of_conj_torusOf (s := s⁻¹) ?_⟩
  refine hVfix _ (h Z hZ _ ?_) (s⁻¹ * t * s⁻¹⁻¹ : ↥(d.torusOf x)).property
  have hsx : (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
      ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = _ * _ :=
    congrArg (fun k : ↥(GSpin d.QW) => ((k : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (Subgroup.mem_centralizer_singleton_iff.mp s.property.1)
  unfold IsTxExp torusConj at ht
  erw [expA_units_conj] at ht
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv, Units.val_mul, ht]
  simp only [mul_assoc, Units.inv_mul, mul_one]
  rw [← mul_assoc (_ : CliffordAlgebra d.QW) _ (expA F Z), ← hsx, mul_assoc,
    Units.inv_mul_cancel_left]

/-- **Exponential chart for `T_x` at the central point `x`** (analogous to
`exists_nhds_mul_expA_conj`, Waldspurger 2010 §3.1): for `X ∈ 𝔱_x` conjugate under `T_x(F)` to
an element near `0`, `t = x e^X ∈ T_x(F)`, an element of `C(W)` commutes with `t` iff it commutes
with `x` and `X`, `t` is semisimple when `X` is, `W'_t = W'_x`, and `e^{X + Z} = e^X e^Z` for `Z`
near `0` commuting with `X`. -/
theorem exists_nhds_mul_expA_conj_tx
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW),
      ∀ X ∈ d.lieTx x,
        (∃ s : ↥(d.torusOf x), ∃ Y ∈ ω₀,
          X = (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
            ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
              CliffordAlgebra d.QW)) →
        ∃ t : ↥(d.torusOf x),
          (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
            ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * expA F X ∧
          (∀ W : CliffordAlgebra d.QW,
            Commute W (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ↔
              Commute W ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧ Commute W X) ∧
          (IsSS F X →
            IsSS F (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ∧
          fixedSub (t : ↥(GSpin d.QW)) = fixedSub x ∧
          ∀ᶠ Z in 𝓝 (0 : CliffordAlgebra d.QW),
            Commute X Z → expA F (X + Z) = expA F X * expA F Z := by
  obtain ⟨ω₁, hω₁, hloc⟩ := exists_nhds_mul_expA_conj_of (G := d.txAmb x) (𝔤 := d.lieTx x)
    (⟨x, d.self_mem_torusOf x, rfl⟩ : (x : (CliffordAlgebra d.QW)ˣ) ∈ d.txAmb x) hxss
    (fun _ hg _ hX => d.conj_mem_lieTx_of_mem_txAmb hg hX)
    (d.eventually_expA_mem_torusOf.mono fun _ hY hYl =>
      (hY hYl).elim fun t ht => ⟨d.txAmbEquiv x t, ht⟩)
  obtain ⟨ω₂, hω₂, hfix⟩ := d.exists_nhds_fixedSub_eq_of_isTxExp hxss
  refine ⟨ω₁ ∩ ω₂, inter_mem hω₁ hω₂, ?_⟩
  rintro X hX ⟨s, Y, ⟨hY1, hY2⟩, rfl⟩
  have hX' :
      _ ∈ lieCentralizer (d.lieTx x) ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    d.lieTx_eq_lieCentralizer (x := x) ▸ hX
  have hs' : (d.txAmbEquiv x s : (CliffordAlgebra d.QW)ˣ) ∈
      grpCentralizer (d.txAmb x) (x : (CliffordAlgebra d.QW)ˣ) :=
    d.txAmb_eq_grpCentralizer (x := x) ▸ (d.txAmbEquiv x s).property
  obtain ⟨y, hy, hyc, hyss, hadd⟩ := hloc _ hX' ⟨_, hs', Y, hY1, rfl⟩
  set t : ↥(d.torusOf x) := (d.txAmbEquiv x).symm y
  have hty : (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      ((y : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    have h := (d.txAmbEquiv x).apply_symm_apply y
    exact congrArg
      (fun u : ↥(d.txAmb x) => ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) h
  rw [← hty] at hy hyc hyss
  exact ⟨t, hy, hyc, hyss, hfix s t Y hY2 (show d.IsTxExp x t (d.torusConj x s Y) from hy), hadd⟩

/-- Uniform central-scalar shift for `expA` on conjugates of a small neighbourhood of `0` in
`C(W)`: `e^{X + r·1} = e^X · e^r` uniformly for all `X` conjugate into `ω₀` and `r ∈ U₀`. -/
theorem exists_nhds_expA_add_algebraMap_conj_tx :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∃ U₀ ∈ 𝓝 (0 : F),
      ∀ (s : ↥(d.torusOf x)) (Y : CliffordAlgebra d.QW), Y ∈ ω₀ → ∀ r ∈ U₀,
        let X := (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          ((((s : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW)
        expA F (X + algebraMap F (CliffordAlgebra d.QW) r) =
          expA F X * algebraMap F (CliffordAlgebra d.QW) (expA F r) := by
  obtain ⟨U, hU, hadd⟩ := expA_add_of_commute F (A := CliffordAlgebra d.QW)
  have hmap := eventually_map_expA (F := F) (A := F) (B := CliffordAlgebra d.QW)
    (Algebra.linearMap F (CliffordAlgebra d.QW)) (fun _ _ => by simp)
  have halg_cont : Continuous (algebraMap F (CliffordAlgebra d.QW)) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F (CliffordAlgebra d.QW))
  have hU' : algebraMap F (CliffordAlgebra d.QW) ⁻¹' U ∈ 𝓝 (0 : F) :=
    halg_cont.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hU)
  obtain ⟨U₀, hU₀, hU₀_sub⟩ := Filter.Eventually.exists_mem (inter_mem hU' hmap)
  refine ⟨U, hU, U₀, hU₀, fun s Y hYU r hr => ?_⟩
  set su : (CliffordAlgebra d.QW)ˣ := ((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)
  have hconj_r : (su : CliffordAlgebra d.QW) * algebraMap F (CliffordAlgebra d.QW) r *
      ((su⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      algebraMap F (CliffordAlgebra d.QW) r := by
    rw [mul_assoc, Algebra.commutes, ← mul_assoc, Units.mul_inv, one_mul]
  have hX_eq : (su : CliffordAlgebra d.QW) * Y *
      ((su⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) +
      algebraMap F (CliffordAlgebra d.QW) r =
      (su : CliffordAlgebra d.QW) * (Y + algebraMap F (CliffordAlgebra d.QW) r) *
        ((su⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    rw [mul_add, add_mul, hconj_r]
  have hadd_Y : expA F (Y + algebraMap F (CliffordAlgebra d.QW) r) =
      expA F Y * expA F (algebraMap F (CliffordAlgebra d.QW) r) :=
    hadd Y hYU (algebraMap F _ r) (hU₀_sub r hr).1 (Algebra.commutes r Y).symm
  have hmap_r : expA F (algebraMap F (CliffordAlgebra d.QW) r) =
      algebraMap F (CliffordAlgebra d.QW) (expA F r) := (hU₀_sub r hr).2.symm
  change expA F ((su : CliffordAlgebra d.QW) * Y *
      ((su⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) +
      algebraMap F (CliffordAlgebra d.QW) r) =
    expA F ((su : CliffordAlgebra d.QW) * Y *
      ((su⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) *
      algebraMap F (CliffordAlgebra d.QW) (expA F r)
  rw [hX_eq, expA_units_conj, hadd_Y, hmap_r, expA_units_conj]
  calc (su : CliffordAlgebra d.QW) *
        (expA F Y * algebraMap F (CliffordAlgebra d.QW) (expA F r)) *
        ((su⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
      = (su : CliffordAlgebra d.QW) * expA F Y *
          (algebraMap F (CliffordAlgebra d.QW) (expA F r) *
            ((su⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) := by
        simp only [mul_assoc]
    _ = (su : CliffordAlgebra d.QW) * expA F Y *
          ((su⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          algebraMap F (CliffordAlgebra d.QW) (expA F r) := by
        rw [Algebra.commutes, ← mul_assoc]

end Ultrametric

end GGPData

end GSpinGGP
