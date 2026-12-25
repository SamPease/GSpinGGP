/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CentralizerIsoProd
import GSpinGGP.Foundations.JHatTranslate
import GSpinGGP.Foundations.GSpinExp
import GSpinGGP.Foundations.SoCentralizer
import GSpinGGP.TraceFormula.TxTraceForm
import GSpinGGP.TraceFormula.TxConjMeasure
import GSpinGGP.TraceFormula.FixCentralizerProduct
import GSpinGGP.TraceFormula.JHatAlgHom
import GSpinGGP.TraceFormula.JHatScaleForm
import GSpinGGP.TraceFormula.JHatIdealSumFactor
import GSpinGGP.TraceFormula.DescentDomain
import GSpinGGP.TraceFormula.DescentDomainTorus
import GSpinGGP.TraceFormula.EllipticLieDescent
import GSpinGGP.GGP.TorusCount

/-!
# Product centralizer decomposition and `ĵ` product formula at `centProd (y', t₁, t₂)`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `d' = d.restrictFix x hx`,
`Φ : C(W'_x) × C(V'_x) → C(W) × C(V)` the algebra embedding, `j : W ↪ V` the canonical isometry,
and `y = centProd (y', t₁, t₂) = fixEmbed(y') · (t₁, incl t₂) ∈ G_x(F)` with `y'`, `t₁`, `t₂`
semisimple, `W'_{t₁} = W'_{t₂} = W'_x`, and `G_y ⊆ G_x`.

In the semisimple descent at `diag x` (Beuzart-Plessis, Astérisque 418, §5.7 and §11.1–11.2,
pp. 121 and 234–243; Waldspurger 2010, Compositio Math. 146, §3.1 and §4.3), the centralizer
decomposes as a product `G_y = centProd (G'_{y'} × (T_x)_{t₁} × (T_x)_{t₂})` and its Lie algebra
splits as nested commuting ideals

  `𝔤_y = Φ(𝔤'_{y'}) ⊕ (𝔰_{x, t₁} × 0) ⊕ (0 × map j (𝔰_{x, t₂}))`,

where `𝔰_x = 𝔱_x ∩ so(W)` avoids the scalar overlap `F · 1` already contained in `Φ(𝔤'_{y'})`.

## Main statements

* `GGPData.eventually_expA_mem_torusOf`, `GGPData.eventually_expA_mem_txAmb`,
  `GGPData.eventually_mem_lieTx_of_expA_mem`, `GGPData.exists_nhds_mul_expA_conj_tx`: exponential
  chart for `T_x` at `1` and at `x`.
* `GGPData.isSS_centProd`, `GGPData.exists_centProd_of_commute_centProd`: semisimplicity and group
  splitting at `y = centProd (y', t₁, t₂)`.
* `GGPData.lieTxTracelessFst`, `GGPData.lieTxTracelessSnd`, `GGPData.lieTxTracelessPair`,
  `GGPData.isIdealSum_centProd_outer`, `GGPData.isIdealSum_centProd_inner`: the nested `IsIdealSum`
  decomposition of `𝔤_y`.
* `GGPData.isRegularSS_centProd_add_iff`, `GGPData.isRegularSS_centProd`: regular semisimple
  elements split across the three factors.
* `GGPData.exists_isOrbitMeasure_isJHat_lieTx_grpCentralizer`,
  `GGPData.exists_isOrbitMeasure_isJHat_lieTx_lieCentralizer`: existence of orbit measures and `ĵ`
  on `((T_x)_t, 𝔱_{x, t})` and `(Z_{T_x}(Y), (𝔱_x)_Y)` for every semisimple `Y ∈ 𝔱_x`
  (Beuzart-Plessis, Astérisque 418, §1.8).
* `GGPData.nilOrbitCentProd`, `GGPData.nilOrbitCentProd_mem_nilReg_iff`,
  `GGPData.jHat_centProd_product`: the nilpotent orbit bijection and product formula for `ĵ` on
  `𝔤_y` in terms of `d'.bilin` on `𝔤'_{y'}` and `cliffTraceBilin d.QW` on `𝔱_{x, t₁}` and
  `𝔱_{x, t₂}`.
-/

noncomputable section

open CliffordAlgebra MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)}

/-! ## 1. Exponential chart, conjugation, nondegeneracy, and orbit-measure uniqueness on `T_x` -/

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

omit [IsUltrametricDist F] in
/-- Conjugation by `g ∈ txAmb x` preserves `𝔱_x` (from `conj_mem_lieTx`). -/
private theorem conj_mem_lieTx_of_mem_txAmb {g : (CliffordAlgebra d.QW)ˣ} (hg : g ∈ d.txAmb x)
    {Y : CliffordAlgebra d.QW} (hY : Y ∈ d.lieTx x) :
    (g : CliffordAlgebra d.QW) * Y * (↑g⁻¹ : CliffordAlgebra d.QW) ∈ d.lieTx x := by
  obtain ⟨t, htT, rfl⟩ := hg
  exact conj_mem_lieTx ⟨t, htT⟩ hY

omit [IsUltrametricDist F] in
/-- Conjugation by `g ∈ txAmb x` preserves `𝔰_x` (from `conj_mem_lieTxTraceless`). -/
private theorem conj_mem_lieTxTraceless_of_mem_txAmb {g : (CliffordAlgebra d.QW)ˣ}
    (hg : g ∈ d.txAmb x) {Y : CliffordAlgebra d.QW} (hY : Y ∈ d.lieTxTraceless x) :
    (g : CliffordAlgebra d.QW) * Y * (↑g⁻¹ : CliffordAlgebra d.QW) ∈ d.lieTxTraceless x := by
  obtain ⟨t, htT, rfl⟩ := hg
  exact conj_mem_lieTxTraceless ⟨t, d.torusOf_le_pmNormalizer htT⟩ hY

omit [IsUltrametricDist F] in
/-- `𝔰_{x, t}` is closed under Jordan decomposition for any `t ∈ C(W)`. -/
theorem exists_jordan_lieTxTraceless_cent (t : CliffordAlgebra d.QW) {S : CliffordAlgebra d.QW}
    (hS : S ∈ lieCentralizer (d.lieTxTraceless x) t) :
    ∃ s ∈ lieCentralizer (d.lieTxTraceless x) t, ∃ n ∈ lieCentralizer (d.lieTxTraceless x) t,
      IsSS F s ∧ IsNilpotent n ∧ Commute s n ∧ S = s + n := by
  obtain ⟨⟨hST, hSso⟩, hSt⟩ := mem_lieCentralizer.mp hS
  obtain ⟨hSg, hSx, hSw⟩ := mem_lieTx.mp hST
  obtain ⟨s, -, n, hnadj, hss, hnil, hSsn, hs_g, hn_g⟩ := exists_jordan_gspin (F := F) hSg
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
    have hs_eq : s = S - n := eq_sub_of_add_eq hSsn.symm
    rw [hs_eq]
    exact (lieCentralizer (d.lieTxTraceless x) t).sub_mem hS hn_mem
  have hcsn : Commute s n := by
    have hSn : Commute n S := hcn S (Commute.refl S)
    rw [show s = S - n from eq_sub_of_add_eq hSsn.symm]
    exact hSn.symm.sub_left (Commute.refl n)
  exact ⟨s, hs_mem, n, hn_mem, hss, hnil, hcsn, hSsn⟩

/-- `cliffTraceBilin d.QW` is nondegenerate on `𝔱_{x, t}` for semisimple `x` and semisimple
`t ∈ T_x(F)`. -/
theorem restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (t : ↥(d.torusOf x))
    (htss : IsSS F (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (restrictForm (lieCentralizer (d.lieTx x)
      (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (cliffTraceBilin d.QW)).Nondegenerate :=
  restrictForm_lieCentralizer_nondegenerate_of_units
    (restrictForm_cliffTraceBilin_lieTx_nondegenerate hxss)
    ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) htss
    (fun _ hX => conj_mem_lieTx t hX)
    (fun X Y => cliffTraceBilin_conj d.QW _ X Y)

/-- `cliffTraceBilin d.QW` is nondegenerate on `𝔰_{x, t}` for semisimple `x` and semisimple
`t ∈ T_x(F)`. -/
theorem restrictForm_cliffTraceBilin_lieTxTraceless_cent_nondegenerate
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (t : ↥(d.torusOf x))
    (htss : IsSS F (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (restrictForm (lieCentralizer (d.lieTxTraceless x)
      (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (cliffTraceBilin d.QW)).Nondegenerate :=
  restrictForm_lieCentralizer_nondegenerate_of_units
    (restrictForm_cliffTraceBilin_lieTxTraceless_nondegenerate hxss)
    ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) htss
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

omit [IsUltrametricDist F] in
/-- `𝔱_{x, t} = F · 1 ⊕ 𝔰_{x, t}` (sum part). -/
private theorem lieTx_cent_eq_span_one_sup_lieTxTraceless_cent (t : CliffordAlgebra d.QW) :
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
  · refine sup_le ?_ (fun S hS => mem_lieCentralizer.mpr
        ⟨(mem_lieCentralizer.mp hS).1.1, (mem_lieCentralizer.mp hS).2⟩)
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact h1

omit [IsUltrametricDist F] in
/-- `F · 1 ∩ 𝔰_{x, t} = 0`. -/
private theorem disjoint_span_one_lieTxTraceless_cent (t : CliffordAlgebra d.QW) :
    Disjoint (Submodule.span F {(1 : CliffordAlgebra d.QW)})
      (lieCentralizer (d.lieTxTraceless x) t).toSubmodule :=
  (d.disjoint_span_one_lieTxTraceless x).mono_right fun _ h => (mem_lieCentralizer.mp h).1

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
    fun N hN hNn => mem_lieCentralizer.mpr
      ⟨⟨(mem_lieCentralizer.mp hN).1,
        ⟨(mem_lieTx.mp (mem_lieCentralizer.mp hN).1).1,
          cliffTrace_eq_zero_of_isNilpotent d.QW hNn⟩⟩,
        (mem_lieCentralizer.mp hN).2⟩
  obtain ⟨E, hE⟩ := exists_nilOrbitEquiv_of_le (G := grpCentralizer (d.txAmb x) t) hle hnil
  have hcen : ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)}, ∀ a : CliffordAlgebra d.QW,
      Commute Z a := by
    intro Z hZ a
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    change (r • (1 : CliffordAlgebra d.QW)) * a = a * (r • 1)
    simp
  have horth : ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)},
      ∀ Y ∈ lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW),
        cliffTraceBilin d.QW Z Y = 0 :=
    fun Z hZ _ hY => cliffTraceBilin_span_one_soSub d.QW hZ (mem_lieCentralizer.mp hY).1.2
  have hG𝔪 : ∀ g ∈ grpCentralizer (d.txAmb x) t,
      ∀ Y ∈ lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW),
        (g : CliffordAlgebra d.QW) * Y * (↑g⁻¹ : CliffordAlgebra d.QW) ∈
          lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW) :=
    fun _ hg _ hY => conj_mem_lieCentralizer
      (fun _ hk _ hZ => d.conj_mem_lieTxTraceless_of_mem_txAmb (x := x) hk hZ) hg hY
  have hμ' := isOrbitMeasure_map_of_central ψ (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent t)
    (d.disjoint_span_one_lieTxTraceless_cent t) hcen horth hG𝔪 hle (hE O) hμ
  have hν' := isOrbitMeasure_map_of_central ψ (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent t)
    (d.disjoint_span_one_lieTxTraceless_cent t) hcen horth hG𝔪 hle (hE O) hν
  have heq := d.isOrbitMeasure_unique_lieTx_grpCentralizer (x := x) ψ t (E O) _ _ hμ' hν'
  set ι : ↥(lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW)) →
      ↥(lieCentralizer (d.lieTx x) (t : CliffordAlgebra d.QW)) := fun m => ⟨m, hle m.property⟩
  have hemb : MeasurableEmbedding ι := measurableEmbedding_inclusion (F := F) hle
  ext S hS
  have h1 := hemb.map_apply μ (ι '' S)
  have h2 := hemb.map_apply ν (ι '' S)
  rw [Set.preimage_image_eq _ hemb.injective] at h1 h2
  rw [← h1, ← h2, heq]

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
  -- Step 1: intersect the five local neighbourhoods of `0` in `C(W)`
  have := isTopologicalRing_of_moduleTopology F (CliffordAlgebra d.QW)
  obtain ⟨U₁, hU₁, hcomm⟩ := exists_nhds_commute_mul_expA_conj_iff F hxss
  obtain ⟨U₂, hU₂, hss⟩ := exists_nhds_isSS_mul_expA_conj F (A := CliffordAlgebra d.QW)
  obtain ⟨U₃, hU₃, hadd⟩ := exists_nhds_eventually_expA_conj_add F (A := CliffordAlgebra d.QW)
  obtain ⟨U₄, hU₄, hexp⟩ := (d.eventually_expA_mem_torusOf (x := x)).exists_mem
  obtain ⟨V, hV, hVfix⟩ := d.exists_nhds_fixedSub_eq hxss
  set U₅ : Set (CliffordAlgebra d.QW) := {Y : CliffordAlgebra d.QW | ∀ k : ↥(GSpin d.QW),
      ((k : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * expA F Y → k ∈ V}
  have hU₅ : U₅ ∈ 𝓝 (0 : CliffordAlgebra d.QW) :=
    eventually_mul_expA_mem F hV
  refine ⟨U₁ ∩ U₂ ∩ (U₃ ∩ U₄ ∩ U₅),
    inter_mem (inter_mem hU₁ hU₂) (inter_mem (inter_mem hU₃ hU₄) hU₅), ?_⟩
  rintro X hX ⟨s, Y, ⟨⟨hY1, hY2⟩, ⟨⟨hY3, hY4⟩, hY5⟩⟩, rfl⟩
  set su : (CliffordAlgebra d.QW)ˣ := ((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)
  have hsx : Commute (su : CliffordAlgebra d.QW)
      ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    congrArg (fun k : ↥(GSpin d.QW) => ((k : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (Subgroup.mem_centralizer_singleton_iff.mp s.property.1)
  have hxX : Commute ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
      ((su : CliffordAlgebra d.QW) * Y *
        ((su⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :=
    (mem_lieTx.mp hX).2.1.symm
  have hxY : Commute ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) Y := by
    have h := (commute_units_conj_iff su _ Y).mp hxX
    rwa [mul_assoc, ← hsx.eq, ← mul_assoc, Units.inv_mul, one_mul] at h
  have hYT : Y ∈ d.lieTx x := by
    have := conj_mem_lieTx s⁻¹ hX
    simpa [su, mul_assoc] using this
  -- Step 2: construct `t = x · s k s⁻¹ ∈ T_x(F)` and verify `fixedSub t = fixedSub x`
  obtain ⟨k, hk⟩ := hexp Y hY4 hYT
  set xT : ↥(d.torusOf x) := ⟨x, d.self_mem_torusOf x⟩
  set t : ↥(d.torusOf x) := xT * (s * k * s⁻¹)
  have ht : (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
        expA F ((su : CliffordAlgebra d.QW) * Y *
          ((su⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) := by
    rw [expA_units_conj, ← hk]
    simp [t, xT, su, mul_assoc]
  have hxk_fix : fixedSub ((xT * k : ↥(d.torusOf x)) : ↥(GSpin d.QW)) = fixedSub x :=
    hVfix _ (hY5 _ (by simp [xT, hk])) (xT * k).property
  have ht_eq_conj : (t : ↥(GSpin d.QW)) =
      (s : ↥(GSpin d.QW)) * ((xT * k : ↥(d.torusOf x)) : ↥(GSpin d.QW)) *
        (s : ↥(GSpin d.QW))⁻¹ := by
    have hsx' : (s : ↥(GSpin d.QW)) * x = x * s :=
      Subgroup.mem_centralizer_singleton_iff.mp s.property.1
    change x * ((s : ↥(GSpin d.QW)) * k * (s : ↥(GSpin d.QW))⁻¹) =
      (s : ↥(GSpin d.QW)) * (x * k) * (s : ↥(GSpin d.QW))⁻¹
    rw [← mul_assoc, ← mul_assoc, ← hsx']
    simp only [mul_assoc]
  have ht_fix : fixedSub (t : ↥(GSpin d.QW)) = fixedSub x := by
    ext w
    change specP d.QW (t : ↥(GSpin d.QW)) w - w = 0 ↔ specP d.QW x w - w = 0
    rw [sub_eq_zero, sub_eq_zero, ht_eq_conj, map_mul, map_mul]
    constructor
    · intro hw
      have hsw : specP d.QW (s : ↥(GSpin d.QW))⁻¹ w =
          specP d.QW ((xT * k : ↥(d.torusOf x)) : ↥(GSpin d.QW))
            (specP d.QW (s : ↥(GSpin d.QW))⁻¹ w) := by
        have h := congrArg (specP d.QW (s : ↥(GSpin d.QW))⁻¹) hw
        simp only [mul_apply_eq_comp] at h
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at h
        exact h.symm
      have hmem : specP d.QW (s : ↥(GSpin d.QW))⁻¹ w ∈ fixedSub x := by
        rw [← hxk_fix]
        change specP d.QW ((xT * k : ↥(d.torusOf x)) : ↥(GSpin d.QW)) _ - _ = 0
        rw [sub_eq_zero]; exact hsw.symm
      have hfixs := s.property.2 _ hmem
      have hw' : w = specP d.QW (s : ↥(GSpin d.QW))⁻¹ w := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at hfixs
        exact hfixs
      rw [hw']
      simpa [fixedSub, sub_eq_zero] using hmem
    · intro hw
      have hwx : w ∈ fixedSub x := by simpa [fixedSub, sub_eq_zero] using hw
      have hsw : specP d.QW (s : ↥(GSpin d.QW)) w = w := s.property.2 w hwx
      have hsiw : specP d.QW (s : ↥(GSpin d.QW))⁻¹ w = w := by
        have h := congrArg (specP d.QW (s : ↥(GSpin d.QW))⁻¹) hsw
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at h
        exact h.symm
      have hxkw : specP d.QW ((xT * k : ↥(d.torusOf x)) : ↥(GSpin d.QW)) w = w := by
        have : w ∈ fixedSub ((xT * k : ↥(d.torusOf x)) : ↥(GSpin d.QW)) := hxk_fix.symm ▸ hwx
        simpa [fixedSub, sub_eq_zero] using this
      simp only [mul_apply_eq_comp, hsiw, hxkw, hsw]
  refine ⟨t, ht, ?_, ?_, ht_fix, hadd su Y hY3⟩
  · rw [ht]; exact hcomm su hsx Y hY1 hxY
  · rw [ht]; exact hss _ hxss su Y hY2 hxX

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
  -- Step 1: combine `expA_add_of_commute` with `eventually_map_expA` along `algebraMap`
  obtain ⟨U, hU, hadd⟩ := expA_add_of_commute F (A := CliffordAlgebra d.QW)
  have hmap := eventually_map_expA (F := F) (A := F) (B := CliffordAlgebra d.QW)
    (Algebra.linearMap F (CliffordAlgebra d.QW)) (fun r n => by simp)
  have halg_cont : Continuous (algebraMap F (CliffordAlgebra d.QW)) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F (CliffordAlgebra d.QW))
  have hU' : algebraMap F (CliffordAlgebra d.QW) ⁻¹' U ∈ 𝓝 (0 : F) :=
    halg_cont.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hU)
  obtain ⟨U₀, hU₀, hU₀_sub⟩ := Filter.Eventually.exists_mem (inter_mem hU' hmap)
  refine ⟨U, hU, U₀, hU₀, fun s Y hYU r hr => ?_⟩
  -- Step 2: conjugate the scalar shift through `su`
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

/-! ## 2. Group splitting and nested `IsIdealSum` decomposition at `y = centProd (y', t₁, t₂)` -/

section CentProd

variable (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

set_option quotPrecheck false in
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

omit [IsUltrametricDist F] in
/-- `torusPairHom (t₁, t₂)` commutes with `Φ b` in `d.ambient` for `t₁, t₂ ∈ T_x(F)`. -/
private theorem commute_torusPairHom_fixAmb (t₁ t₂ : ↥(d.torusOf x)) (b : (d').ambient) :
    Commute (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) (Φ b) := by
  have hf₁ : fixedSub x ≤ fixedSub (t₁ : ↥(GSpin d.QW)) := fun w hw => by
    simpa [fixedSub, sub_eq_zero] using t₁.property.2 w hw
  have hf₂ : fixedSub x ≤ fixedSub (t₂ : ↥(GSpin d.QW)) := fun w hw => by
    simpa [fixedSub, sub_eq_zero] using t₂.property.2 w hw
  have h1 := congrArg Prod.fst (d.commute_fixAmb_of_fixedSub_le hx hf₁ b).eq
  have h2 := congrArg Prod.snd (d.commute_fixAmb_of_fixedSub_le hx hf₂ b).eq
  exact Prod.ext h1 h2

/-- `centProd (y', t₁, t₂)` is semisimple whenever `y'`, `t₁`, `t₂` are semisimple. -/
theorem isSS_centProd (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hy'ss : IsSS F ((y' : (d').ambientˣ) : (d').ambient))
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    IsSS F (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) := by
  have hcoe : (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) =
      Φ ((y' : (d').ambientˣ) : (d').ambient) *
        (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) := by
    rw [centProd_apply, Subgroup.coe_mul, Units.val_mul]; rfl
  rw [hcoe]
  have htp_ss : IsSS F (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) :=
    isSS_prod ht₁ss (isSS_algHom (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)) ht₂ss)
  exact isSS_mul_of_commute (d.commute_torusPairHom_fixAmb hx t₁ t₂ _).symm
    (isSS_algHom Φ hy'ss) htp_ss

/-- **Group centralizer splitting at `y = centProd (y', t₁, t₂)`**: for semisimple `x`,
semisimple `t₁, t₂ ∈ T_x(F)` with `W'_{t₁} = W'_{t₂} = W'_x`, and `G_y ⊆ G_x`, every element of
`G_y` is `centProd (a', s₁, s₂)` with `a' ∈ G'_{y'}`, `s₁ ∈ (T_x)_{t₁}`, and `s₂ ∈ (T_x)_{t₂}`
(`range_centProd`, `centProd_eq_one_iff`, `commute_of_commute_specP_of_fixes`). -/
theorem exists_centProd_of_commute_centProd
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    {g : ↥d.G} (hg : g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g) :
    ∃ a' : ↥(d').G, ∃ s₁ s₂ : ↥(d.torusOf x),
      g = d.centProd hx (a', (s₁, s₂)) ∧
      a' * y' = y' * a' ∧ s₁ * t₁ = t₁ * s₁ ∧ s₂ * t₂ = t₂ * s₂ := by
  -- Step 1: `g ∈ G_x = range (centProd hx)`
  have hgx : g ∈ (d.centProd hx).range := by
    rw [d.range_centProd hx hxss]
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hcent g hg)
  obtain ⟨⟨a', s₁, s₂⟩, rfl⟩ := hgx
  -- Step 2: the commutator `[(a', s₁, s₂), (y', t₁, t₂)]` lies in `ker (centProd hx)`
  have hcomm_ker : d.centProd hx ((a' * y' * a'⁻¹ * y'⁻¹, (s₁ * t₁ * s₁⁻¹ * t₁⁻¹,
      s₂ * t₂ * s₂⁻¹ * t₂⁻¹))) = 1 := by
    have e : ((a' * y' * a'⁻¹ * y'⁻¹, (s₁ * t₁ * s₁⁻¹ * t₁⁻¹, s₂ * t₂ * s₂⁻¹ * t₂⁻¹)) :
        ↥(d').G × (↥(d.torusOf x) × ↥(d.torusOf x))) =
        (a', (s₁, s₂)) * (y', (t₁, t₂)) * (a', (s₁, s₂))⁻¹ * (y', (t₁, t₂))⁻¹ := by
      ext <;> rfl
    rw [e, map_mul, map_mul, map_mul, map_inv, map_inv, hg]
    group
  obtain ⟨c₁, c₂, ha', hs₁, hs₂⟩ := (d.centProd_eq_one_iff hx _ _).mp hcomm_ker
  -- Step 3: `sᵢ ∈ T_x` fixes `W'_{tᵢ} = W'_x` and `P(sᵢ)` commutes with `P(tᵢ)`, so `sᵢ tᵢ = tᵢ sᵢ`
  have hcomm_tx : ∀ (s t : ↥(d.torusOf x)) (c : Fˣ),
      fixedSub (t : ↥(GSpin d.QW)) = fixedSub x →
      IsSS F (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
      ((s * t * s⁻¹ * t⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) = scalarGSpin d.QW c⁻¹ →
      s * t = t * s ∧ c = 1 := by
    intro s t c hf htss hs
    have hP : Commute (specP d.QW (s : ↥(GSpin d.QW))) (specP d.QW (t : ↥(GSpin d.QW))) := by
      have h1 := congrArg (specP d.QW) hs
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, specP_scalarGSpin] at h1
      change specP d.QW (s : ↥(GSpin d.QW)) * specP d.QW (t : ↥(GSpin d.QW)) =
        specP d.QW (t : ↥(GSpin d.QW)) * specP d.QW (s : ↥(GSpin d.QW))
      calc specP d.QW (s : ↥(GSpin d.QW)) * specP d.QW (t : ↥(GSpin d.QW))
          = (specP d.QW (s : ↥(GSpin d.QW)) * specP d.QW (t : ↥(GSpin d.QW)) *
              (specP d.QW (s : ↥(GSpin d.QW)))⁻¹ * (specP d.QW (t : ↥(GSpin d.QW)))⁻¹) *
              (specP d.QW (t : ↥(GSpin d.QW)) * specP d.QW (s : ↥(GSpin d.QW))) := by group
        _ = 1 * (specP d.QW (t : ↥(GSpin d.QW)) * specP d.QW (s : ↥(GSpin d.QW))) := by
          rw [h1, inv_one]
        _ = _ := one_mul _
    have hst : Commute (s : ↥(GSpin d.QW)) (t : ↥(GSpin d.QW)) :=
      commute_of_commute_specP_of_fixes d.nondeg (t : ↥(GSpin d.QW)) htss hP
        (fun v hv => s.property.2 v (hf ▸ hv))
    have hst' : s * t = t * s := Subtype.ext hst.eq
    have hc1 : scalarGSpin d.QW c⁻¹ = 1 := by
      rw [← hs, hst']; simp
    have hc : c = 1 := inv_eq_one.mp (scalarGSpin_injective d.QW (hc1.trans (map_one _).symm))
    exact ⟨hst', hc⟩
  obtain ⟨hst₁, rfl⟩ := hcomm_tx s₁ t₁ c₁ hf₁ ht₁ss hs₁
  obtain ⟨hst₂, rfl⟩ := hcomm_tx s₂ t₂ c₂ hf₂ ht₂ss hs₂
  rw [scalarPair_one_one] at ha'
  have hay' : a' * y' = y' * a' := by
    calc a' * y' = (a' * y' * a'⁻¹ * y'⁻¹) * (y' * a') := by group
      _ = 1 * (y' * a') := by rw [ha']
      _ = y' * a' := one_mul _
  exact ⟨a', s₁, s₂, rfl, hay', hst₁, hst₂⟩

section TracelessFactors

attribute [local instance 2000] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The embedded first `T_x`-factor `𝔰_{x, t₁} × 0` inside `d.ambient = C(W) × C(V)`. -/
def lieTxTracelessFst (x : ↥(GSpin d.QW)) (t₁ : ↥(d.torusOf x)) : LieSubalgebra F d.ambient :=
  (lieCentralizer (d.lieTxTraceless x)
    (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)).map
    (inlLieHom (F := F) (A₂ := CliffordAlgebra d.QV))

/-- The embedded second `T_x`-factor `0 × map j (𝔰_{x, t₂})` inside `d.ambient = C(W) × C(V)`. -/
def lieTxTracelessSnd (x : ↥(GSpin d.QW)) (t₂ : ↥(d.torusOf x)) : LieSubalgebra F d.ambient :=
  ((lieCentralizer (d.lieTxTraceless x)
    (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)).map
    (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)).toLieHom).map
    (inrLieHom (F := F) (A₁ := CliffordAlgebra d.QW))

/-- The combined `T_x × T_x`-factor `𝔰_{x, t₁} × map j (𝔰_{x, t₂})` inside `d.ambient`. -/
def lieTxTracelessPair (x : ↥(GSpin d.QW)) (t₁ t₂ : ↥(d.torusOf x)) :
    LieSubalgebra F d.ambient where
  carrier := {Z | Z.1 ∈ lieCentralizer (d.lieTxTraceless x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
    ∃ S₂ ∈ lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
      Z.2 = CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂}
  add_mem' := by
    rintro X Y ⟨hX1, S₁, hS₁, hX2⟩ ⟨hY1, S₂, hS₂, hY2⟩
    exact ⟨add_mem hX1 hY1, S₁ + S₂, add_mem hS₁ hS₂, by
      change X.2 + Y.2 = _; rw [hX2, hY2, map_add]⟩
  zero_mem' := ⟨zero_mem _, 0, zero_mem _, (map_zero _).symm⟩
  smul_mem' := by
    rintro c X ⟨hX1, S, hS, hX2⟩
    exact ⟨Submodule.smul_mem _ c hX1, c • S, Submodule.smul_mem _ c hS, by
      change c • X.2 = _; rw [hX2, map_smul]⟩
  lie_mem' := by
    rintro X Y ⟨hX1, S₁, hS₁, hX2⟩ ⟨hY1, S₂, hS₂, hY2⟩
    refine ⟨(lieCentralizer (d.lieTxTraceless x) _).lie_mem hX1 hY1,
      ⁅S₁, S₂⁆, (lieCentralizer (d.lieTxTraceless x) _).lie_mem hS₁ hS₂, ?_⟩
    change X.2 * Y.2 - Y.2 * X.2 =
      CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) (S₁ * S₂ - S₂ * S₁)
    rw [hX2, hY2, map_sub, map_mul, map_mul]

end TracelessFactors

omit [IsUltrametricDist F] in
/-- Any `S₁ ∈ 𝔱_x` commutes with `Φ₁(b₁)` for every `b₁ ∈ C(W'_x)`, and `map j S₂` (`S₂ ∈ 𝔱_x`)
commutes with `Φ₂(b₂)` for every `b₂ ∈ C(V'_x)`. -/
theorem commute_lieTx_fixAmb {S₁ S₂ : CliffordAlgebra d.QW}
    (hS₁ : S₁ ∈ d.lieTx x) (hS₂ : S₂ ∈ d.lieTx x) (b : (d').ambient) :
    Commute ((S₁, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) : d.ambient)
      (Φ b) := by
  have h1 : ∀ w, Commute S₁ (ι d.QW (d.fixIsoW x w)) := fun w => by
    have h := ι_adV (mem_lieTx.mp hS₁).1 (d.fixIsoW x w)
    rw [(mem_lieTx.mp hS₁).2.2 _ (d.fixIsoW_mem x w), map_zero] at h
    exact sub_eq_zero.mp h.symm
  have hW : ∀ a, Commute S₁ (CliffordAlgebra.map (d.fixIsoW x) a) := fun a => by
    induction a using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r S₁).symm
    | ι w => rw [CliffordAlgebra.map_apply_ι]; exact h1 w
    | mul a₁ a₂ ha₁ ha₂ => rw [map_mul]; exact ha₁.mul_right ha₂
    | add a₁ a₂ ha₁ ha₂ => rw [map_add]; exact ha₁.add_right ha₂
  have h2 : ∀ v : (d').V,
      Commute (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂)
        (ι d.QV (d.fixIsoV hx v)) := by
    rintro ⟨w, z⟩
    have hZ : Commute (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂)
        (ι d.QV (0, z)) := by
      have hS2e : S₂ ∈ evenOdd d.QW 0 := by
        rw [← even_toSubmodule]; exact (mem_lieTx.mp hS₂).1.1
      exact map_even_commute_ι (QuadraticMap.Isometry.inl d.QW d.QZ) hS2e fun u => by
        simp [QuadraticMap.polar]
    have hWw : Commute (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂)
        (ι d.QV (d.fixIsoW x w, 0)) := by
      have h := ι_adV (mem_lieTx.mp hS₂).1 (d.fixIsoW x w)
      rw [(mem_lieTx.mp hS₂).2.2 _ (d.fixIsoW_mem x w), map_zero] at h
      have hc := (show Commute S₂ (ι d.QW (d.fixIsoW x w)) from sub_eq_zero.mp h.symm).map
        (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ))
      simpa [CliffordAlgebra.map_apply_ι] using hc
    have hv : ι d.QV (d.fixIsoV hx (w, z)) = ι d.QV (d.fixIsoW x w, 0) + ι d.QV (0, z) := by
      rw [← map_add]; congr 1
      rw [fixIsoV_apply]; exact Prod.ext (add_zero _).symm (zero_add _).symm
    rw [hv]
    exact hWw.add_right hZ
  have hV : ∀ a, Commute (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂)
      (CliffordAlgebra.map (d.fixIsoV hx) a) := fun a => by
    induction a using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
    | ι v => rw [CliffordAlgebra.map_apply_ι]; exact h2 v
    | mul a₁ a₂ ha₁ ha₂ => rw [map_mul]; exact ha₁.mul_right ha₂
    | add a₁ a₂ ha₁ ha₂ => rw [map_add]; exact ha₁.add_right ha₂
  exact Prod.ext (hW b.1).eq (hV b.2).eq

omit [IsUltrametricDist F] in
/-- Generalization of `exists_lieCentralizer_fixAmb_mul_sub` from `diag u` to
`torusPairHom (t₁, t₂)`: any `X ∈ 𝔤_y ∩ 𝔤_x` at `y = centProd (y', t₁, t₂)` writes `X = Φ Y₀ + C`
with `Y₀ ∈ 𝔤'_{y'}` and `C` commuting with `Φ` and with `torusPairHom (t₁, t₂)`. -/
private theorem exists_lieCentralizer_centProd_sub (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    {X : d.ambient} (hX : X ∈ d.lie)
    (hcx : (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) * X =
      X * (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient))
    (hcy : (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) * X =
      X * (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) :
    ∃ Y ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient),
      (∀ b, Commute (X - Φ Y) (Φ b)) ∧
        Commute (X - Φ Y) (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) := by
  obtain ⟨Y, hY, hYc⟩ := d.exists_commute_fixAmb_sub hx hX hcx
  set C := X - Φ Y with hCdef
  set a : (d').ambient := ((y' : (d').ambientˣ) : (d').ambient) with ha_def
  set ai : (d').ambient := (((y' : (d').ambientˣ)⁻¹ : (d').ambientˣ) : (d').ambient) with hai_def
  set uu : d.ambient := (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) with huu_def
  have huc : ∀ b, Commute uu (Φ b) := d.commute_torusPairHom_fixAmb hx t₁ t₂
  have hycoe : (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) = Φ a * uu := by
    rw [centProd_apply, Subgroup.coe_mul, Units.val_mul]; rfl
  rw [hycoe] at hcy
  have haai : a * ai = 1 := Units.mul_inv _
  have haia : ai * a = 1 := Units.inv_mul _
  have hXdef : X = Φ Y + C := by rw [hCdef]; abel
  have e1 : Φ (a * Y - Y * a) * uu = Φ a * (C * uu - uu * C) := by
    have h0 : Φ a * uu * X - X * (Φ a * uu) = 0 := sub_eq_zero.mpr hcy
    rw [hXdef] at h0
    have k1' : uu * Φ Y = Φ Y * uu := (huc Y).eq
    have k2 : ∀ z, C * (Φ a * z) = Φ a * (C * z) := fun z => by
      rw [← mul_assoc, (hYc a).eq, mul_assoc]
    rw [← sub_eq_zero, ← h0, map_sub, map_mul, map_mul]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, k1', k2]
    abel
  set w : (d').ambient := ai * Y * a - Y with hw_def
  have hwe : Φ w * uu = uu * C - C * uu := by
    have : w = -(ai * (a * Y - Y * a)) := by
      rw [hw_def, mul_sub, ← mul_assoc, haia, one_mul, mul_assoc]; abel
    rw [this, map_neg, map_mul, neg_mul, mul_assoc, e1, ← mul_assoc, ← map_mul, haia, map_one,
      one_mul, neg_sub]
  have hwl : w ∈ (d').lie := by
    refine (d').lie.sub_mem ?_ hY
    have := (d').conj_mem_lie y'⁻¹ hY
    simpa [ha_def, hai_def] using this
  have hwc : ∀ b, Commute (Φ w) (Φ b) := fun b => by
    have hu' : IsUnit uu := ((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ).isUnit
    refine (hu'.mul_left_inj).mp ?_
    change Φ w * Φ b * uu = Φ b * Φ w * uu
    have kc : Commute (uu * C - C * uu) (Φ b) :=
      Commute.sub_left ((huc b).mul_left (hYc b)) ((hYc b).mul_left (huc b))
    rw [mul_assoc, ← (huc b).eq, ← mul_assoc, hwe, mul_assoc (Φ b), hwe]
    exact kc.eq
  obtain ⟨r₁, r₂, hr⟩ := d.eq_algebraMap_of_commute_fixAmb hx hwl hwc
  have hw0 : w = 0 := d.conj_sub_eq_zero_of_eq_algebraMap hx (y' : (d').ambientˣ) Y hr
  refine ⟨Y, mem_lieCentralizer.mpr ⟨hY, ?_⟩, hYc, ?_⟩
  · have : ai * Y * a = Y := sub_eq_zero.mp hw0
    calc a * Y = a * (ai * Y * a) := by rw [this]
      _ = Y * a := by rw [← mul_assoc, ← mul_assoc, haai, one_mul]
  · rw [hw0, map_zero, zero_mul] at hwe
    exact (sub_eq_zero.mp hwe.symm).symm

/-- `lieTxTracelessPair` is closed under Jordan decomposition. -/
private theorem exists_jordan_lieTxTracelessPair (t₁ t₂ : ↥(d.torusOf x)) {Z : d.ambient}
    (hZ : Z ∈ d.lieTxTracelessPair x t₁ t₂) :
    ∃ s ∈ d.lieTxTracelessPair x t₁ t₂, ∃ n ∈ d.lieTxTracelessPair x t₁ t₂,
      IsSS F s ∧ IsNilpotent n ∧ Commute s n ∧ Z = s + n := by
  obtain ⟨hZ1, S₂, hS₂, hZ2⟩ := hZ
  obtain ⟨s₁, hs₁, n₁, hn₁, hss₁, hnil₁, hcsn₁, hZ1eq⟩ :=
    d.exists_jordan_lieTxTraceless_cent (x := x) _ hZ1
  obtain ⟨s₂, hs₂, n₂, hn₂, hss₂, hnil₂, hcsn₂, hS2eq⟩ :=
    d.exists_jordan_lieTxTraceless_cent (x := x) _ hS₂
  set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  refine ⟨(s₁, j s₂), ⟨hs₁, s₂, hs₂, rfl⟩, (n₁, j n₂), ⟨hn₁, n₂, hn₂, rfl⟩,
    isSS_prod hss₁ (isSS_algHom j hss₂),
    isNilpotent_prod_iff.mpr ⟨hnil₁, hnil₂.map j⟩,
    Prod.ext hcsn₁.eq (hcsn₂.map j).eq,
    Prod.ext hZ1eq ?_⟩
  change Z.2 = j s₂ + j n₂
  rw [hZ2, hS2eq, map_add]

omit [IsUltrametricDist F] in
/-- Conjugation by `centProd (a', s₁, s₂)` acts on `Φ Y'` as `Φ(a' Y' a'⁻¹)`. -/
private theorem centProd_conj_fixAmb (a' : ↥(d').G) (s₁ s₂ : ↥(d.torusOf x)) (Y' : (d').ambient) :
    (((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) : d.ambient) * Φ Y' *
      ((((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
    Φ (((a' : (d').ambientˣ) : (d').ambient) * Y' *
      (((a' : (d').ambientˣ)⁻¹ : (d').ambientˣ) : (d').ambient)) := by
  have hcoe : ((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) =
      ((d.fixEmbed hx a' : ↥d.G) : d.ambientˣ) * ((d.torusPairHom (s₁, s₂) : ↥d.G) : d.ambientˣ) :=
    by rw [centProd_apply]; rfl
  rw [hcoe, units_conj_mul_eq_left _ _ (d.commute_torusPairHom_fixAmb hx s₁ s₂ Y'),
    map_mul, map_mul]
  rfl

omit [IsUltrametricDist F] in
/-- Conjugation by `centProd (a', s₁, s₂)` acts on `(S₁, map j S₂)` (`S₁, S₂ ∈ 𝔱_x`) as
`(s₁ S₁ s₁⁻¹, map j (s₂ S₂ s₂⁻¹))`. -/
private theorem centProd_conj_txPair (a' : ↥(d').G) (s₁ s₂ : ↥(d.torusOf x))
    {S₁ S₂ : CliffordAlgebra d.QW} (hS₁ : S₁ ∈ d.lieTx x) (hS₂ : S₂ ∈ d.lieTx x) :
    (((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) : d.ambient) *
      (S₁, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) *
      ((((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
    ((((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * S₁ *
      ((((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW),
      CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
        ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * S₂ *
          ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW))) := by
  -- Step 1: factor both coordinates of `centProd (a', s₁, s₂)` and its inverse
  set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  have hT1 := conj_mem_lieTx s₁ hS₁
  have hT2 := conj_mem_lieTx s₂ hS₂
  have hc := (d.commute_lieTx_fixAmb hx hT1 hT2 ((a' : (d').ambientˣ) : (d').ambient)).symm
  have h1 : (((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) : d.ambient).1 =
      (Φ ((a' : (d').ambientˣ) : (d').ambient)).1 *
        (((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    rw [centProd_apply]; rfl
  have h1i : ((((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient).1 =
      ((((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW) *
        (Φ (((a' : (d').ambientˣ)⁻¹ : (d').ambientˣ) : (d').ambient)).1 := by
    have hi : ((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ)⁻¹ =
        ((d.centProd hx (a'⁻¹, (s₁⁻¹, s₂⁻¹)) : ↥d.G) : d.ambientˣ) := by
      rw [← Subgroup.coe_inv, ← map_inv]; rfl
    rw [hi, centProd_apply, Subgroup.coe_mul, Units.val_mul]
    have hcomm := congrArg Prod.fst
      (d.commute_torusPairHom_fixAmb hx s₁⁻¹ s₂⁻¹
        (((a'⁻¹ : ↥(d').G) : (d').ambientˣ) : (d').ambient)).eq
    exact hcomm.symm
  have h2 : (((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) : d.ambient).2 =
      (Φ ((a' : (d').ambientˣ) : (d').ambient)).2 *
        j (((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    rw [centProd_apply]; rfl
  have h2i : ((((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient).2 =
      j ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW) *
        (Φ (((a' : (d').ambientˣ)⁻¹ : (d').ambientˣ) : (d').ambient)).2 := by
    have hi : ((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ)⁻¹ =
        ((d.centProd hx (a'⁻¹, (s₁⁻¹, s₂⁻¹)) : ↥d.G) : d.ambientˣ) := by
      rw [← Subgroup.coe_inv, ← map_inv]; rfl
    rw [hi, centProd_apply, Subgroup.coe_mul, Units.val_mul]
    have hcomm := congrArg Prod.snd
      (d.commute_torusPairHom_fixAmb hx s₁⁻¹ s₂⁻¹
        (((a'⁻¹ : ↥(d').G) : (d').ambientˣ) : (d').ambient)).eq
    exact hcomm.symm
  -- Step 2: cancel `Φ(a')` and `Φ(a'⁻¹)` in each coordinate using `commute_lieTx_fixAmb`
  have ha1 : (Φ ((a' : (d').ambientˣ) : (d').ambient)).1 *
      (Φ (((a' : (d').ambientˣ)⁻¹ : (d').ambientˣ) : (d').ambient)).1 = 1 := by
    rw [← Prod.fst_mul, ← map_mul, Units.mul_inv, map_one]; rfl
  have ha2 : (Φ ((a' : (d').ambientˣ) : (d').ambient)).2 *
      (Φ (((a' : (d').ambientˣ)⁻¹ : (d').ambientˣ) : (d').ambient)).2 = 1 := by
    rw [← Prod.snd_mul, ← map_mul, Units.mul_inv, map_one]; rfl
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_mul, h1, h1i]
    have hc1 : (Φ ((a' : (d').ambientˣ) : (d').ambient)).1 *
        ((((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * S₁ *
          ((((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW)) =
        ((((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * S₁ *
          ((((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW)) *
        (Φ ((a' : (d').ambientˣ) : (d').ambient)).1 := by
      simpa [Prod.fst_mul] using congrArg Prod.fst hc.eq
    calc (Φ ((a' : (d').ambientˣ) : (d').ambient)).1 * _ * S₁ * (_ * _)
        = (Φ ((a' : (d').ambientˣ) : (d').ambient)).1 *
            ((((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * S₁ *
              ((((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
                CliffordAlgebra d.QW)) *
            (Φ (((a' : (d').ambientˣ)⁻¹ : (d').ambientˣ) : (d').ambient)).1 := by
          simp only [mul_assoc]
      _ = ((((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * S₁ *
            ((((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
              CliffordAlgebra d.QW)) *
            ((Φ ((a' : (d').ambientˣ) : (d').ambient)).1 *
              (Φ (((a' : (d').ambientˣ)⁻¹ : (d').ambientˣ) : (d').ambient)).1) := by
          rw [hc1, mul_assoc]
      _ = _ := by rw [ha1, mul_one]
  · simp only [Prod.snd_mul, h2, h2i]
    have hc2 : (Φ ((a' : (d').ambientˣ) : (d').ambient)).2 *
        j ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * S₂ *
          ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW)) =
        j ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * S₂ *
          ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW)) *
        (Φ ((a' : (d').ambientˣ) : (d').ambient)).2 := by
      simpa [Prod.snd_mul, j] using congrArg Prod.snd hc.eq
    have hjmul : j ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
        S₂ * ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW)) =
        j (((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * j S₂ *
          j ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) := by rw [map_mul, map_mul]
    calc (Φ ((a' : (d').ambientˣ) : (d').ambient)).2 * _ * j S₂ * (_ * _)
        = (Φ ((a' : (d').ambientˣ) : (d').ambient)).2 *
            j ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * S₂ *
              ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
                CliffordAlgebra d.QW)) *
            (Φ (((a' : (d').ambientˣ)⁻¹ : (d').ambientˣ) : (d').ambient)).2 := by
          rw [hjmul]; simp only [mul_assoc]
      _ = j ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * S₂ *
              ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
                CliffordAlgebra d.QW)) *
            ((Φ ((a' : (d').ambientˣ) : (d').ambient)).2 *
              (Φ (((a' : (d').ambientˣ)⁻¹ : (d').ambientˣ) : (d').ambient)).2) := by
          rw [hc2, mul_assoc]
      _ = _ := by rw [ha2, mul_one]

/-- Disjointness `Φ(𝔤'_{y'}) ∩ (𝔰_{x, t₁} × map j 𝔰_{x, t₂}) = 0`. -/
private theorem disjoint_lieMapFixAmb_lieTxTracelessPair (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x)) :
    Disjoint (d.lieMapFixAmb hx y').toSubmodule (d.lieTxTracelessPair x t₁ t₂).toSubmodule := by
  set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  have hj_inj : Function.Injective j :=
    map_injective_of_injective _
      (injective_of_isNondeg (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg)
  refine Submodule.disjoint_def.mpr fun Z hZ1 hZ2 => ?_
  obtain ⟨Y', hY', rfl⟩ := (d.mem_lieMapFixAmb hx y').mp hZ1
  obtain ⟨h1, S₂, hS₂, h2⟩ := hZ2
  have hYc : ∀ b, Commute (Φ Y') (Φ b) := fun b => by
    have : Φ Y' = ((Φ Y').1, j S₂) := Prod.ext rfl h2
    rw [this]
    exact d.commute_lieTx_fixAmb hx h1.1.1 hS₂.1.1 b
  obtain ⟨r₁, r₂, rfl⟩ := d.eq_algebraMap_of_commute_fixAmb hx (mem_lieCentralizer.mp hY').1 hYc
  have hr1 : algebraMap F (CliffordAlgebra d.QW) r₁ = 0 :=
    Submodule.disjoint_def.mp (disjoint_span_one_soSub d.QW) _
      (by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r₁ (Submodule.subset_span rfl))
      h1.1.2
  have hr2' : S₂ = algebraMap F (CliffordAlgebra d.QW) r₂ := hj_inj (by
    rw [← h2]; change algebraMap F (CliffordAlgebra d.QV) r₂ = j (algebraMap F _ r₂)
    exact (AlgHom.commutes j r₂).symm)
  have hr2 : algebraMap F (CliffordAlgebra d.QW) r₂ = 0 :=
    Submodule.disjoint_def.mp (disjoint_span_one_soSub d.QW) _
      (by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r₂ (Submodule.subset_span rfl))
      (hr2' ▸ hS₂.1.2)
  refine Prod.ext ?_ ?_
  · change CliffordAlgebra.map (d.fixIsoW x) (algebraMap F _ r₁) = 0
    rw [AlgHom.commutes]; exact hr1
  · change CliffordAlgebra.map (d.fixIsoV hx) (algebraMap F _ r₂) = 0
    rw [AlgHom.commutes, ← AlgHom.commutes j r₂, hr2, map_zero]

/-- Inclusion `Φ(𝔤'_{y'}) ⊔ (𝔰_{x, t₁} × map j 𝔰_{x, t₂}) ≤ 𝔤_y`. -/
private theorem sup_le_toSubmodule_lieCentralizer_centProd
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x)) :
    (d.lieMapFixAmb hx y').toSubmodule ⊔ (d.lieTxTracelessPair x t₁ t₂).toSubmodule ≤
      (lieCentralizer d.lie
        (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule := by
  set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  have hycoe : (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) =
      Φ ((y' : (d').ambientˣ) : (d').ambient) *
        (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) := by
    rw [centProd_apply, Subgroup.coe_mul, Units.val_mul]; rfl
  refine sup_le (fun Z hZ => ?_) (fun Z hZ => ?_)
  · obtain ⟨Y', hY', rfl⟩ := (d.mem_lieMapFixAmb hx y').mp hZ
    obtain ⟨hY'l, hY'y⟩ := mem_lieCentralizer.mp hY'
    refine mem_lieCentralizer.mpr
      ⟨⟨map_mem_gspin_of_isNondeg _ (d').nondeg hY'l.1,
        map_mem_gspin_of_isNondeg _ (d').nondeg_QV hY'l.2⟩, ?_⟩
    rw [hycoe]
    have hcΦ : Commute (Φ ((y' : (d').ambientˣ) : (d').ambient)) (Φ Y') := by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hY'y]
    exact (Commute.mul_left hcΦ (d.commute_torusPairHom_fixAmb hx t₁ t₂ Y')).eq
  · obtain ⟨h1, S₂, hS₂, h2⟩ := hZ
    have hZeq : Z = (Z.1, j S₂) := Prod.ext rfl h2
    refine mem_lieCentralizer.mpr ⟨⟨(mem_lieTx.mp h1.1.1).1,
      h2 ▸ map_mem_gspin_of_isNondeg _ d.nondeg (mem_lieTx.mp hS₂.1.1).1⟩, ?_⟩
    rw [hycoe, hZeq]
    have hc1 :=
      (d.commute_lieTx_fixAmb hx h1.1.1 hS₂.1.1 ((y' : (d').ambientˣ) : (d').ambient)).symm
    have hc2 : Commute (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient)
        (Z.1, j S₂) :=
      Prod.ext (mem_lieCentralizer.mp h1).2 (by
        change j (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          j S₂ = j S₂ * j _
        rw [← map_mul, ← map_mul, (mem_lieCentralizer.mp hS₂).2]; rfl)
    exact (hc1.mul_left hc2).eq

/-- Spanning `𝔤_y = Φ(𝔤'_{y'}) + (𝔰_{x, t₁} × map j 𝔰_{x, t₂})`. -/
private theorem toSubmodule_lieCentralizer_centProd_eq_sup
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    (lieCentralizer d.lie
        (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule =
      (d.lieMapFixAmb hx y').toSubmodule ⊔ (d.lieTxTracelessPair x t₁ t₂).toSubmodule := by
  refine le_antisymm ?_ (d.sup_le_toSubmodule_lieCentralizer_centProd hx y' t₁ t₂)
  set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  have hj_inj : Function.Injective j :=
    map_injective_of_injective _
      (injective_of_isNondeg (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg)
  intro X hX
  obtain ⟨hXl, hXy⟩ := mem_lieCentralizer.mp hX
  have hcx := d.commute_of_mem_lieCentralizer_of_grpCentralizer_le hcent hX
  obtain ⟨Y₀, hY₀, hCb, hCt⟩ :=
    d.exists_lieCentralizer_centProd_sub hx y' t₁ t₂ hXl hcx hXy
  set C := X - Φ Y₀ with hCdef
  have hC_lie : C ∈ d.lie :=
    d.lie.sub_mem hXl ⟨map_mem_gspin_of_isNondeg _ (d').nondeg (mem_lieCentralizer.mp hY₀).1.1,
      map_mem_gspin_of_isNondeg _ (d').nondeg_QV (mem_lieCentralizer.mp hY₀).1.2⟩
  have hCx : (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) * C =
      C * (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) := by
    have hY₀x := (d.commute_fixAmb_of_fixedSub_le hx le_rfl Y₀).eq
    rw [hCdef, mul_sub, sub_mul, hcx, hY₀x]
  -- `C.1 ∈ 𝔱_{x, t₁}`
  have hC1 : C.1 ∈ lieCentralizer (d.lieTx x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    refine mem_lieCentralizer.mpr ⟨mem_lieTx.mpr ⟨hC_lie.1, (congrArg Prod.fst hCx).symm,
      fun w hw => ?_⟩, (congrArg Prod.fst hCt.eq).symm⟩
    apply ι_injective d.QW
    rw [ι_adV hC_lie.1 w, map_zero, sub_eq_zero]
    obtain ⟨u, rfl⟩ := d.fixIsoW_surj x hw
    have h := congrArg Prod.fst (hCb (ι _ u, 0)).eq
    change C.1 * CliffordAlgebra.map (d.fixIsoW x) (ι _ u) =
      CliffordAlgebra.map (d.fixIsoW x) (ι _ u) * C.1 at h
    rw [CliffordAlgebra.map_apply_ι] at h
    exact h
  -- `C.2 = j Y₂ + r₂ · 1` with `Y₂ ∈ 𝔱_{x, t₂}` via `exists_snd_eq_map_inl_add`
  have h0C : ((0, C.2) : d.ambient) ∈ d.lie := ⟨zero_mem _, hC_lie.2⟩
  have h0Cb : ∀ b, Commute ((0, C.2) : d.ambient) (Φ b) := fun b =>
    Prod.ext (by simp) (by simpa [Prod.snd_mul] using congrArg Prod.snd (hCb b).eq)
  have h0Ct₂ : Commute ((0, C.2) : d.ambient)
      (((d.diag (t₂ : ↥(GSpin d.QW)) : ↥d.G) : d.ambientˣ) : d.ambient) :=
    Prod.ext (by simp) (by
      change C.2 * ((((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient)).2 =
        ((((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient)).2 * C.2
      simpa [Prod.snd_mul] using congrArg Prod.snd hCt.eq)
  obtain ⟨Y₂, hY₂c, hY₂w, r₂, hC2eq⟩ :=
    d.exists_snd_eq_map_inl_add hx hf₂ h0C h0Cb h0Ct₂
  have hY₂x : Y₂ * ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y₂ := by
    have hC2x := congrArg Prod.snd hCx
    change j ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * C.2 =
      C.2 * j ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) at hC2x
    rw [hC2eq, mul_add, add_mul, Algebra.commutes r₂, add_left_inj] at hC2x
    exact (hj_inj (by rw [map_mul, map_mul]; exact hC2x)).symm
  have hY₂ : Y₂ ∈ lieCentralizer (d.lieTx x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    obtain ⟨hY₂g, hY₂t⟩ := mem_lieCentralizer.mp hY₂c
    refine mem_lieCentralizer.mpr ⟨mem_lieTx.mpr ⟨hY₂g, hY₂x, fun w hw => ?_⟩, hY₂t⟩
    apply ι_injective d.QW
    rw [ι_adV hY₂g w, map_zero]
    exact hY₂w w (hf₂.symm ▸ hw)
  -- Split `C.1 = r₁ · 1 + S₁` and `Y₂ = r₂' · 1 + S₂` and absorb scalars into `Y₀`
  obtain ⟨a₁, ha₁, S₁, hS₁, hC1eq⟩ := Submodule.mem_sup.mp
    ((d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _).le hC1)
  obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp ha₁
  obtain ⟨a₂, ha₂, S₂, hS₂, hY₂eq⟩ := Submodule.mem_sup.mp
    ((d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _).le hY₂)
  obtain ⟨r₂', rfl⟩ := Submodule.mem_span_singleton.mp ha₂
  set rpair : (d').ambient := (algebraMap F _ r₁, algebraMap F _ (r₂' + r₂))
  have hrpair : rpair ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient) :=
    mem_lieCentralizer.mpr
      ⟨⟨by change algebraMap F _ r₁ ∈ gspin (d').QW
           rw [Algebra.algebraMap_eq_smul_one]
           exact (gspin (d').QW).smul_mem r₁ (one_mem_gspin (d').QW),
        by change algebraMap F _ (r₂' + r₂) ∈ gspin (d').QV
           rw [Algebra.algebraMap_eq_smul_one]
           exact (gspin (d').QV).smul_mem (r₂' + r₂) (one_mem_gspin (d').QV)⟩,
        ((d').commute_scalar r₁ (r₂' + r₂) _).symm.eq⟩
  refine Submodule.mem_sup.mpr ⟨Φ (Y₀ + rpair),
    (d.mem_lieMapFixAmb hx y').mpr ⟨Y₀ + rpair, add_mem hY₀ hrpair, rfl⟩,
    (S₁, j S₂), ⟨hS₁, S₂, hS₂, rfl⟩, ?_⟩
  have hXeq : X = Φ Y₀ + C := by rw [hCdef]; abel
  rw [hXeq, map_add, add_assoc]
  congr 1
  refine Prod.ext ?_ ?_
  · change CliffordAlgebra.map (d.fixIsoW x) (algebraMap F _ r₁) + S₁ = C.1
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, hC1eq]
  · change CliffordAlgebra.map (d.fixIsoV hx) (algebraMap F _ (r₂' + r₂)) + j S₂ = C.2
    rw [AlgHom.commutes, map_add, hC2eq, ← hY₂eq, map_add, map_smul, map_one,
      ← Algebra.algebraMap_eq_smul_one]
    abel

/-- Unpackaged form of `exists_centProd_of_commute_centProd` for `g ∈ grpCentralizer d.G y`. -/
private theorem exists_centProd_of_mem_grpCentralizer
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    {g : d.ambientˣ}
    (hg : g ∈ grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) :
    ∃ (a' : ↥(d').G) (s₁ s₂ : ↥(d.torusOf x)),
      g = ((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) ∧
      a' * y' = y' * a' ∧ s₁ * t₁ = t₁ * s₁ ∧ s₂ * t₂ = t₂ * s₂ := by
  obtain ⟨hgG, hgc⟩ := Subgroup.mem_inf.mp hg
  have hg' : (⟨g, hgG⟩ : ↥d.G) * d.centProd hx (y', (t₁, t₂)) =
      d.centProd hx (y', (t₁, t₂)) * ⟨g, hgG⟩ :=
    Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hgc)
  obtain ⟨a', s₁, s₂, heq, ha', hs₁, hs₂⟩ :=
    d.exists_centProd_of_commute_centProd hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
      (g := ⟨g, hgG⟩) hg'
  exact ⟨a', s₁, s₂, congrArg Subtype.val heq, ha', hs₁, hs₂⟩

/-- **Outer ideal sum**: `𝔤_y = Φ(𝔤'_{y'}) ⊕ (𝔰_{x, t₁} × map j (𝔰_{x, t₂}))` as an `IsIdealSum`
under `G_y` (generalizing `isIdealSum_fixAmb` to general `centProd (y', t₁, t₂)`). -/
theorem isIdealSum_centProd_outer
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    IsIdealSum (grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient))
      (d.lieMapFixAmb hx y') (d.lieTxTracelessPair x t₁ t₂) := by
  -- Step 1: direct sum, commutativity, and nilpotent splitting via Jordan decomposition
  set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  have hcomm_pair : ∀ a ∈ d.lieMapFixAmb hx y', ∀ c ∈ d.lieTxTracelessPair x t₁ t₂,
      Commute a c := by
    intro a ha c hc
    obtain ⟨Y', -, rfl⟩ := (d.mem_lieMapFixAmb hx y').mp ha
    obtain ⟨h1, S₂, hS₂, h2⟩ := hc
    have hceq : c = (c.1, j S₂) := Prod.ext rfl h2
    rw [hceq]
    exact (d.commute_lieTx_fixAmb hx h1.1.1 hS₂.1.1 Y').symm
  have hdisj := d.disjoint_lieMapFixAmb_lieTxTracelessPair hx y' t₁ t₂
  have hsum := d.toSubmodule_lieCentralizer_centProd_eq_sup hx y' t₁ t₂ hf₂ hcent
  have hsplit := fun g hg =>
    d.exists_centProd_of_mem_grpCentralizer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent (g := g) hg
  -- Step 2: `G_y`-stability of each summand and independent conjugation via `centProd`
  refine ⟨hsum, hdisj, hcomm_pair,
    fun _ ha _ hc hac => isNilpotent_of_isNilpotent_add_of_jordan hdisj hcomm_pair
      (fun _ h => d.exists_jordan_map_fixAmb hx y' h)
      (fun _ h => d.exists_jordan_lieTxTracelessPair t₁ t₂ h) ha hc hac,
    fun g hg Y hY => ?_, fun g hg Z hZ => ?_, fun g₁ hg₁ g₂ hg₂ => ?_⟩
  · obtain ⟨a', s₁, s₂, rfl, ha', -, -⟩ := hsplit g hg
    obtain ⟨Y', hY', rfl⟩ := (d.mem_lieMapFixAmb hx y').mp hY
    change (((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) : d.ambient) * Φ Y' *
      ((((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) ∈ _
    rw [d.centProd_conj_fixAmb hx a' s₁ s₂ Y']
    have ha'_mem : (a' : (d').ambientˣ) ∈ grpCentralizer (d').G (y' : (d').ambientˣ) :=
      Subgroup.mem_inf.mpr ⟨a'.property, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val ha')⟩
    exact (d.mem_lieMapFixAmb hx y').mpr
      ⟨_, conj_mem_lieCentralizer (fun k hk W hW => (d').conj_mem_lie ⟨k, hk⟩ hW) ha'_mem hY', rfl⟩
  · obtain ⟨a', s₁, s₂, rfl, -, hs₁, hs₂⟩ := hsplit g hg
    obtain ⟨h1, S₂, hS₂, h2⟩ := hZ
    have hZeq : Z = (Z.1, j S₂) := Prod.ext rfl h2
    rw [hZeq, d.centProd_conj_txPair hx a' s₁ s₂ h1.1.1 hS₂.1.1]
    have hs₁_mem : ((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) ∈
        grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :=
      Subgroup.mem_inf.mpr ⟨⟨s₁, s₁.property, rfl⟩, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg (fun k : ↥(d.torusOf x) => ((k : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)) hs₁)⟩
    have hs₂_mem : ((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) ∈
        grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :=
      Subgroup.mem_inf.mpr ⟨⟨s₂, s₂.property, rfl⟩, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg (fun k : ↥(d.torusOf x) => ((k : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)) hs₂)⟩
    exact ⟨conj_mem_lieCentralizer
        (fun _ hk _ hW => d.conj_mem_lieTxTraceless_of_mem_txAmb hk hW) hs₁_mem h1,
      _, conj_mem_lieCentralizer
        (fun _ hk _ hW => d.conj_mem_lieTxTraceless_of_mem_txAmb hk hW) hs₂_mem hS₂,
      rfl⟩
  · obtain ⟨a₁, s₁, s₂, rfl, ha₁, -, -⟩ := hsplit g₁ hg₁
    obtain ⟨a₂, u₁, u₂, rfl, -, hu₁, hu₂⟩ := hsplit g₂ hg₂
    refine ⟨((d.centProd hx (a₁, (u₁, u₂)) : ↥d.G) : d.ambientˣ), ?_,
      fun Y hY => ?_, fun Z hZ => ?_⟩
    · refine Subgroup.mem_inf.mpr ⟨(d.centProd hx (a₁, (u₁, u₂))).property,
        Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
      change ((d.centProd hx (a₁, (u₁, u₂)) : ↥d.G) : d.ambientˣ) *
          ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) =
        ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) *
          ((d.centProd hx (a₁, (u₁, u₂)) : ↥d.G) : d.ambientˣ)
      rw [← Subgroup.coe_mul, ← Subgroup.coe_mul]
      refine congrArg Subtype.val ?_
      rw [← map_mul, ← map_mul]
      exact congrArg (d.centProd hx) (Prod.ext ha₁ (Prod.ext hu₁ hu₂))
    · obtain ⟨Y', -, rfl⟩ := (d.mem_lieMapFixAmb hx y').mp hY
      change (((d.centProd hx (a₁, (u₁, u₂)) : ↥d.G) : d.ambientˣ) : d.ambient) * Φ Y' * _ =
        (((d.centProd hx (a₁, (s₁, s₂)) : ↥d.G) : d.ambientˣ) : d.ambient) * Φ Y' * _
      rw [d.centProd_conj_fixAmb hx a₁ u₁ u₂ Y', d.centProd_conj_fixAmb hx a₁ s₁ s₂ Y']
    · obtain ⟨h1, S₂, hS₂, h2⟩ := hZ
      have hZeq : Z = (Z.1, j S₂) := Prod.ext rfl h2
      rw [hZeq, d.centProd_conj_txPair hx a₁ u₁ u₂ h1.1.1 hS₂.1.1,
        d.centProd_conj_txPair hx a₂ u₁ u₂ h1.1.1 hS₂.1.1]

/-- **Inner ideal sum**: `(𝔰_{x, t₁} × map j 𝔰_{x, t₂}) = (𝔰_{x, t₁} × 0) ⊕ (0 × map j 𝔰_{x, t₂})`
as an `IsIdealSum` under `G_y` (`IsIdealSum.of_mul_eq_zero`). -/
theorem isIdealSum_centProd_inner
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    IsIdealSum (grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ))
      (d.lieTxTracelessPair x t₁ t₂) (d.lieTxTracelessFst x t₁) (d.lieTxTracelessSnd x t₂) := by
  -- Step 1: direct sum, disjointness, and zero mutual products in `C(W) × C(V)`
  set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  have hsum : (d.lieTxTracelessPair x t₁ t₂).toSubmodule =
      (d.lieTxTracelessFst x t₁).toSubmodule ⊔ (d.lieTxTracelessSnd x t₂).toSubmodule := by
    apply le_antisymm
    · rintro Z ⟨h1, S₂, hS₂, h2⟩
      refine Submodule.mem_sup.mpr ⟨(Z.1, 0),
        (LieSubalgebra.mem_map _ _ _).mpr ⟨Z.1, h1, rfl⟩,
        (0, j S₂), (LieSubalgebra.mem_map _ _ _).mpr ⟨j S₂,
          (LieSubalgebra.mem_map _ _ _).mpr ⟨S₂, hS₂, rfl⟩, rfl⟩,
        Prod.ext (add_zero _) (by change 0 + j S₂ = Z.2; rw [zero_add, h2])⟩
    · refine sup_le ?_ ?_
      · intro Z hZ
        obtain ⟨S₁, hS₁, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hZ
        exact ⟨hS₁, 0, zero_mem _, (map_zero j).symm⟩
      · intro Z hZ
        obtain ⟨_, ⟨S₂, hS₂, rfl⟩, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hZ
        exact ⟨zero_mem _, S₂, hS₂, rfl⟩
  have hdisj : Disjoint (d.lieTxTracelessFst x t₁).toSubmodule
      (d.lieTxTracelessSnd x t₂).toSubmodule := by
    refine Submodule.disjoint_def.mpr fun Z h1 h2 => ?_
    obtain ⟨S₁, -, hZ1⟩ := (LieSubalgebra.mem_map _ _ _).mp h1
    obtain ⟨_, ⟨S₂, -, rfl⟩, hZ2⟩ := (LieSubalgebra.mem_map _ _ _).mp h2
    exact Prod.ext (congrArg Prod.fst hZ2).symm (congrArg Prod.snd hZ1).symm
  have hmul : ∀ a ∈ d.lieTxTracelessFst x t₁, ∀ c ∈ d.lieTxTracelessSnd x t₂,
      a * c = 0 ∧ c * a = 0 := by
    intro a ha c hc
    obtain ⟨S₁, -, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp ha
    obtain ⟨_, ⟨S₂, -, rfl⟩, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hc
    exact ⟨Prod.ext (mul_zero _) (zero_mul _), Prod.ext (zero_mul _) (mul_zero _)⟩
  -- Step 2: `G_y`-stability and independent conjugation on each factor via `centProd_conj_txPair`
  have hsplit := fun g hg =>
    d.exists_centProd_of_mem_grpCentralizer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent (g := g) hg
  have hconj_fst : ∀ (a' : ↥(d').G) (s₁ s₂ : ↥(d.torusOf x)) {S₁ : CliffordAlgebra d.QW},
      S₁ ∈ d.lieTx x →
      (((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) : d.ambient) *
        (S₁, (0 : CliffordAlgebra d.QV)) *
        ((((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
      ((((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * S₁ *
        ((((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW), 0) := fun a' s₁ s₂ S₁ hS₁ => by
    have h := d.centProd_conj_txPair hx a' s₁ s₂ hS₁ (zero_mem _)
    simpa [map_zero] using h
  have hconj_snd : ∀ (a' : ↥(d').G) (s₁ s₂ : ↥(d.torusOf x)) {S₂ : CliffordAlgebra d.QW},
      S₂ ∈ d.lieTx x →
      (((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) : d.ambient) *
        ((0 : CliffordAlgebra d.QW), j S₂) *
        ((((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
      (0, j ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * S₂ *
        ((((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW))) := fun a' s₁ s₂ S₂ hS₂ => by
    have h := d.centProd_conj_txPair hx a' s₁ s₂ (zero_mem _) hS₂
    simpa using h
  refine IsIdealSum.of_mul_eq_zero hsum hdisj
    (fun a ha c hc => (hmul a ha c hc).1) (fun a ha c hc => (hmul a ha c hc).2)
    (fun g hg Y hY => ?_) (fun g hg Z hZ => ?_) (fun g₁ hg₁ g₂ hg₂ => ?_)
  · obtain ⟨a', s₁, s₂, rfl, -, hs₁, -⟩ := hsplit g hg
    obtain ⟨S₁, hS₁, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hY
    rw [show inlLieHom S₁ = (S₁, (0 : CliffordAlgebra d.QV)) from rfl,
      hconj_fst a' s₁ s₂ hS₁.1.1]
    have hs₁_mem : ((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) ∈
        grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :=
      Subgroup.mem_inf.mpr ⟨⟨s₁, s₁.property, rfl⟩, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg (fun k : ↥(d.torusOf x) => ((k : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)) hs₁)⟩
    exact (LieSubalgebra.mem_map _ _ _).mpr
      ⟨_, conj_mem_lieCentralizer
        (fun _ hk _ hW => d.conj_mem_lieTxTraceless_of_mem_txAmb hk hW) hs₁_mem hS₁, rfl⟩
  · obtain ⟨a', s₁, s₂, rfl, -, -, hs₂⟩ := hsplit g hg
    obtain ⟨_, ⟨S₂, hS₂, rfl⟩, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hZ
    change _ * ((0 : CliffordAlgebra d.QW), j S₂) * _ ∈ d.lieTxTracelessSnd x t₂
    rw [hconj_snd a' s₁ s₂ hS₂.1.1]
    have hs₂_mem : ((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) ∈
        grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :=
      Subgroup.mem_inf.mpr ⟨⟨s₂, s₂.property, rfl⟩, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg (fun k : ↥(d.torusOf x) => ((k : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)) hs₂)⟩
    exact (LieSubalgebra.mem_map _ _ _).mpr ⟨_, (LieSubalgebra.mem_map _ _ _).mpr
      ⟨_, conj_mem_lieCentralizer
        (fun _ hk _ hW => d.conj_mem_lieTxTraceless_of_mem_txAmb hk hW) hs₂_mem hS₂, rfl⟩, rfl⟩
  · obtain ⟨a₁, s₁, s₂, rfl, -, hs₁, -⟩ := hsplit g₁ hg₁
    obtain ⟨a₂, u₁, u₂, rfl, -, -, hu₂⟩ := hsplit g₂ hg₂
    refine ⟨((d.centProd hx (1, (s₁, u₂)) : ↥d.G) : d.ambientˣ), ?_, fun Y hY => ?_, fun Z hZ => ?_⟩
    · refine Subgroup.mem_inf.mpr ⟨(d.centProd hx (1, (s₁, u₂))).property,
        Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
      change ((d.centProd hx (1, (s₁, u₂)) : ↥d.G) : d.ambientˣ) *
          ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) =
        ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) *
          ((d.centProd hx (1, (s₁, u₂)) : ↥d.G) : d.ambientˣ)
      rw [← Subgroup.coe_mul, ← Subgroup.coe_mul]
      refine congrArg Subtype.val ?_
      rw [← map_mul, ← map_mul]
      exact congrArg (d.centProd hx) (Prod.ext (by simp) (Prod.ext hs₁ hu₂))
    · obtain ⟨S₁, hS₁, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hY
      rw [show inlLieHom S₁ = (S₁, (0 : CliffordAlgebra d.QV)) from rfl,
        hconj_fst 1 s₁ u₂ hS₁.1.1, hconj_fst a₁ s₁ s₂ hS₁.1.1]
    · obtain ⟨_, ⟨S₂, hS₂, rfl⟩, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hZ
      change _ * ((0 : CliffordAlgebra d.QW), j S₂) * _ =
        _ * ((0 : CliffordAlgebra d.QW), j S₂) * _
      rw [hconj_snd 1 s₁ u₂ hS₂.1.1, hconj_snd a₂ u₁ u₂ hS₂.1.1]

/-- **Regular semisimplicity splits across all three factors** at `y = centProd (y', t₁, t₂)`:
for `Y' ∈ 𝔤'_{y'}`, `Z₁ ∈ 𝔱_{x, t₁}`, `Z₂ ∈ 𝔱_{x, t₂}`, the element `Φ Y' + (Z₁, map j Z₂)` is
regular semisimple in `𝔤_y` iff `Y'`, `Z₁`, `Z₂` are regular semisimple in `𝔤'_{y'}`, `𝔱_{x, t₁}`,
`𝔱_{x, t₂}`. -/
theorem isRegularSS_centProd_add_iff
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    {Y' : (d').ambient}
    (hY' : Y' ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient))
    {Z₁ : CliffordAlgebra d.QW}
    (hZ₁ : Z₁ ∈ lieCentralizer (d.lieTx x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {Z₂ : CliffordAlgebra d.QW}
    (hZ₂ : Z₂ ∈ lieCentralizer (d.lieTx x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    IsRegularSS (lieCentralizer d.lie
        (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient))
        (Φ Y' + (Z₁, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) Z₂)) ↔
      IsRegularSS (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) Y' ∧
      IsRegularSS (lieCentralizer (d.lieTx x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) Z₁ ∧
      IsRegularSS (lieCentralizer (d.lieTx x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) Z₂ := by
  set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  have hj_inj : Function.Injective j :=
    map_injective_of_injective _
      (injective_of_isNondeg (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg)
  -- Step 1: split `Zᵢ = rᵢ · 1 + Sᵢ` with `Sᵢ ∈ 𝔰_{x, tᵢ}`
  obtain ⟨a₁, ha₁, S₁, hS₁, hZ1eq⟩ := Submodule.mem_sup.mp
    ((d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _).le hZ₁)
  obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp ha₁
  obtain ⟨a₂, ha₂, S₂, hS₂, hZ2eq⟩ := Submodule.mem_sup.mp
    ((d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _).le hZ₂)
  obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp ha₂
  set Y'' : (d').ambient := Y' + (algebraMap F _ r₁, algebraMap F _ r₂)
  have hY'' : Y'' ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient) :=
    add_mem hY' (mem_lieCentralizer.mpr
      ⟨⟨by change algebraMap F _ r₁ ∈ gspin (d').QW
           rw [Algebra.algebraMap_eq_smul_one]
           exact (gspin (d').QW).smul_mem r₁ (one_mem_gspin (d').QW),
        by change algebraMap F _ r₂ ∈ gspin (d').QV
           rw [Algebra.algebraMap_eq_smul_one]
           exact (gspin (d').QV).smul_mem r₂ (one_mem_gspin (d').QV)⟩,
        ((d').commute_scalar r₁ r₂ _).symm.eq⟩)
  have hsum_eq : Φ Y' + (Z₁, j Z₂) = Φ Y'' + ((S₁, 0) + (0, j S₂)) := by
    dsimp only [Y'']
    rw [map_add]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      change (Φ Y').1 + Z₁ =
        (Φ Y').1 + CliffordAlgebra.map (d.fixIsoW x) (algebraMap F _ r₁) + (S₁ + 0)
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, add_zero, ← hZ1eq, add_assoc]
    · simp only [Prod.snd_add]
      change (Φ Y').2 + j Z₂ =
        (Φ Y').2 + CliffordAlgebra.map (d.fixIsoV hx) (algebraMap F _ r₂) + (0 + j S₂)
      rw [AlgHom.commutes, zero_add, ← hZ2eq, map_add, map_smul, map_one,
        ← Algebra.algebraMap_eq_smul_one, add_assoc]
  -- Step 2: apply `IsIdealSum.isRegularSS_add_iff` to the outer and inner ideal sums
  have hO := d.isIdealSum_centProd_outer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hI := d.isIdealSum_centProd_inner hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hssO : ∀ a ∈ d.lieMapFixAmb hx y', ∀ c ∈ d.lieTxTracelessPair x t₁ t₂,
      IsSS F (a + c) → IsSS F a ∧ IsSS F c :=
    fun _ ha _ hc hac => isSS_of_isSS_add_of_jordan hO.disj hO.comm
      (fun _ h => d.exists_jordan_map_fixAmb hx y' h)
      (fun _ h => d.exists_jordan_lieTxTracelessPair t₁ t₂ h) ha hc hac
  have hssI : ∀ a ∈ d.lieTxTracelessFst x t₁, ∀ c ∈ d.lieTxTracelessSnd x t₂,
      IsSS F (a + c) → IsSS F a ∧ IsSS F c := by
    intro a ha c hc hac
    refine isSS_of_isSS_add_of_jordan hI.disj hI.comm ?_ ?_ ha hc hac
    · intro u hu
      obtain ⟨U₁, hU₁, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hu
      obtain ⟨s, hs, n, hn, hss, hnil, hcsn, rfl⟩ :=
        d.exists_jordan_lieTxTraceless_cent (x := x) _ hU₁
      exact ⟨(s, 0), (LieSubalgebra.mem_map _ _ _).mpr ⟨s, hs, rfl⟩,
        (n, 0), (LieSubalgebra.mem_map _ _ _).mpr ⟨n, hn, rfl⟩,
        isSS_prod hss (isSS_zero F), isNilpotent_prod_iff.mpr ⟨hnil, IsNilpotent.zero⟩,
        Prod.ext hcsn.eq (by simp), Prod.ext rfl (add_zero 0).symm⟩
    · intro u hu
      obtain ⟨_, ⟨U₂, hU₂, rfl⟩, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hu
      obtain ⟨s, hs, n, hn, hss, hnil, hcsn, rfl⟩ :=
        d.exists_jordan_lieTxTraceless_cent (x := x) _ hU₂
      exact ⟨(0, j s), (LieSubalgebra.mem_map _ _ _).mpr ⟨j s,
          (LieSubalgebra.mem_map _ _ _).mpr ⟨s, hs, rfl⟩, rfl⟩,
        (0, j n), (LieSubalgebra.mem_map _ _ _).mpr ⟨j n,
          (LieSubalgebra.mem_map _ _ _).mpr ⟨n, hn, rfl⟩, rfl⟩,
        isSS_prod (isSS_zero F) (isSS_algHom j hss),
        isNilpotent_prod_iff.mpr ⟨IsNilpotent.zero, hnil.map j⟩,
        Prod.ext (by simp) (hcsn.map j).eq, Prod.ext (add_zero 0).symm (map_add j s n)⟩
  have hS1_mem : ((S₁, 0) : d.ambient) ∈ d.lieTxTracelessFst x t₁ :=
    (LieSubalgebra.mem_map _ _ _).mpr ⟨S₁, hS₁, rfl⟩
  have hS2_mem : ((0, j S₂) : d.ambient) ∈ d.lieTxTracelessSnd x t₂ :=
    (LieSubalgebra.mem_map _ _ _).mpr ⟨j S₂, (LieSubalgebra.mem_map _ _ _).mpr ⟨S₂, hS₂, rfl⟩, rfl⟩
  have hpair_mem : ((S₁, 0) + (0, j S₂) : d.ambient) ∈ d.lieTxTracelessPair x t₁ t₂ :=
    add_mem (hI.le₁ hS1_mem) (hI.le₂ hS2_mem)
  have hY''_mem : Φ Y'' ∈ d.lieMapFixAmb hx y' := (d.mem_lieMapFixAmb hx y').mpr ⟨Y'', hY'', rfl⟩
  rw [hsum_eq, hO.isRegularSS_add_iff hssO hY''_mem hpair_mem,
    hI.isRegularSS_add_iff hssI hS1_mem hS2_mem]
  -- Step 3: match each factor with `𝔤'_{y'}`, `𝔱_{x, t₁}`, `𝔱_{x, t₂}`
  have hfac0 : IsRegularSS (d.lieMapFixAmb hx y') (Φ Y'') ↔
      IsRegularSS (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) Y' := by
    rw [lieMapFixAmb, isRegularSS_map_iff Φ (d.fixAmb_injective hx)]
    refine and_congr ?_ ?_
    · refine ⟨fun h => ?_, fun h => isSS_add_of_commute ((d').commute_scalar r₁ r₂ Y').symm h
        (isSS_prod (isSS_algebraMap r₁) (isSS_algebraMap r₂))⟩
      have h' : Y' = Y'' + (algebraMap F _ (-r₁), algebraMap F _ (-r₂)) := by
        ext <;> simp [Y'', map_neg]
      rw [h']
      exact isSS_add_of_commute ((d').commute_scalar (-r₁) (-r₂) Y'').symm h
        (isSS_prod (isSS_algebraMap (-r₁)) (isSS_algebraMap (-r₂)))
    · have hce : lieCentralizer
          (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) Y'' =
          lieCentralizer (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) Y' := by
        ext W
        simp only [mem_lieCentralizer, Y'', add_mul, mul_add, ((d').commute_scalar r₁ r₂ W).eq,
          add_left_inj]
      rw [hce]
  have hreg_tx : ∀ (t : ↥(d.torusOf x)) (r : F) {S : CliffordAlgebra d.QW},
      S ∈ lieCentralizer (d.lieTxTraceless x)
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
      (IsRegularSS (lieCentralizer (d.lieTxTraceless x)
          (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) S ↔
        IsRegularSS (lieCentralizer (d.lieTx x)
          (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
          (r • (1 : CliffordAlgebra d.QW) + S)) := by
    intro t r S hS
    have hcen : ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)}, ∀ a : CliffordAlgebra d.QW,
        Commute Z a := fun Z hZ a => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
      change (c • (1 : CliffordAlgebra d.QW)) * a = a * (c • 1)
      simp
    have hr1_mem : r • (1 : CliffordAlgebra d.QW) ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)} :=
      Submodule.smul_mem _ r (Submodule.subset_span rfl)
    have hr_ss : IsSS F (r • (1 : CliffordAlgebra d.QW)) := by
      rw [← Algebra.algebraMap_eq_smul_one]; exact isSS_algebraMap r
    have hr_neg_ss : IsSS F (-(r • (1 : CliffordAlgebra d.QW))) := by
      rw [← neg_smul, ← Algebra.algebraMap_eq_smul_one]; exact isSS_algebraMap (-r)
    constructor
    · intro hSr
      refine ⟨isSS_add_of_commute (hcen _ hr1_mem S) hr_ss hSr.1, ?_⟩
      rw [isLieAbelian_iff_forall_commute]
      intro W₁ h₁ W₂ h₂
      have hsub := d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent (x := x)
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
      have hce := lieCentralizer_toSubmodule_of_central hsub hcen hr1_mem (Y₀ := S)
      have hm1 : W₁ ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)} ⊔
          (lieCentralizer (lieCentralizer (d.lieTxTraceless x)
            (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
            S).toSubmodule := by
        rw [← hce]; exact h₁
      have hm2 : W₂ ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)} ⊔
          (lieCentralizer (lieCentralizer (d.lieTxTraceless x)
            (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
            S).toSubmodule := by
        rw [← hce]; exact h₂
      obtain ⟨z₁, hz₁, m₁, hm₁, rfl⟩ := Submodule.mem_sup.mp hm1
      obtain ⟨z₂, hz₂, m₂, hm₂, rfl⟩ := Submodule.mem_sup.mp hm2
      have h12 := isLieAbelian_iff_forall_commute.mp hSr.2 m₁ hm₁ m₂ hm₂
      exact ((hcen z₁ hz₁ _).add_left ((hcen z₂ hz₂ m₁).symm.add_right h12)).eq
    · intro hZr
      have hle : lieCentralizer (d.lieTxTraceless x)
            (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ≤
          lieCentralizer (d.lieTx x)
            (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
        fun _ h => mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp h).1.1,
          (mem_lieCentralizer.mp h).2⟩
      exact isRegularSS_of_central_add hle (hcen _ hr1_mem) hr_neg_ss hZr
  have hfac1 : IsRegularSS (d.lieTxTracelessFst x t₁) (S₁, 0) ↔
      IsRegularSS (lieCentralizer (d.lieTx x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) Z₁ := by
    let hι := CentralizerIso.prodInl (F := F)
      (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTxTraceless x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (cliffTraceBilin d.QW) (cliffTraceBilin d.QV)
    have hS₁' : S₁ ∈ lieCentralizer (d.lieTxTraceless x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := hS₁
    have h1 := hι.isRegularSS_iff S₁ (by simp only [Units.val_one, lieCentralizer_one]; exact hS₁')
    simp only [Units.val_one, lieCentralizer_one, hι, CentralizerIso.prodInl_lin] at h1
    exact h1.trans (hZ1eq ▸ hreg_tx t₁ r₁ hS₁')
  have hfac2 : IsRegularSS (d.lieTxTracelessSnd x t₂) (0, j S₂) ↔
      IsRegularSS (lieCentralizer (d.lieTx x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) Z₂ := by
    let hι := CentralizerIso.prodInr (F := F)
      ((grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)).map
        (Units.map j.toMonoidHom))
      ((lieCentralizer (d.lieTxTraceless x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)).map j.toLieHom)
      (cliffTraceBilin d.QW) (cliffTraceBilin d.QV)
    have hS₂' : S₂ ∈ lieCentralizer (d.lieTxTraceless x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := hS₂
    have h1 := hι.isRegularSS_iff (j S₂) (by
      simp only [Units.val_one, lieCentralizer_one]
      exact (LieSubalgebra.mem_map _ _ _).mpr ⟨S₂, hS₂', rfl⟩)
    simp only [Units.val_one, lieCentralizer_one, hι, CentralizerIso.prodInr_lin] at h1
    unfold lieTxTracelessSnd
    rw [h1, isRegularSS_map_iff j hj_inj]
    exact hZ2eq ▸ hreg_tx t₂ r₂ hS₂'
  exact and_congr hfac0 (and_congr hfac1 hfac2)

/-- **Group regularity transfers from the three factors to `G`**: if `g' ∈ G'_{x, reg}` and
`t₁, t₂ ∈ T_{x, reg}` with `W'_{tᵢ} = W'_x` and `G_y ⊆ G_x`, then `y = centProd (g', t₁, t₂)` is
regular semisimple in `G`. -/
theorem isRegularSS_centProd
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d').G} {t₁ t₂ : ↥(d.torusOf x)}
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (g', (t₁, t₂)) = d.centProd hx (g', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    (hg' : g' ∈ regularSet (d').G (d').lie)
    (ht₁ : d.txAmbEquiv x t₁ ∈ regularSet (d.txAmb x) (d.lieTx x))
    (ht₂ : d.txAmbEquiv x t₂ ∈ regularSet (d.txAmb x) (d.lieTx x)) :
    d.centProd hx (g', (t₁, t₂)) ∈ regularSet d.G d.lie := by
  have hyss : IsSS F (((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) :=
    d.isSS_centProd hx g' t₁ t₂ hg'.1 ht₁.1 ht₂.1
  refine ⟨hyss, ?_⟩
  have hreg0 : IsRegularSS (lieCentralizer d.lie
      (((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) (0 : d.ambient) := by
    have h0eq : (0 : d.ambient) =
        Φ (0 : (d').ambient) + ((0 : CliffordAlgebra d.QW),
          CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) 0) := by
      simp [map_zero]; rfl
    rw [h0eq, d.isRegularSS_centProd_add_iff hx hxss g' t₁ t₂ hf₁ hf₂ ht₁.1 ht₂.1 hcent
      (zero_mem _) (zero_mem _) (zero_mem _)]
    exact ⟨isRegularSS_zero_of_isLieAbelian hg'.2,
      isRegularSS_zero_of_isLieAbelian ht₁.2,
      isRegularSS_zero_of_isLieAbelian ht₂.2⟩
  have h2 := hreg0.2
  rwa [lieCentralizer_zero] at h2

/-! ## 3. Orbit measures and `ĵ` on `((T_x)_t, 𝔱_{x, t})` and `(Z_{T_x}(Y), (𝔱_x)_Y)` -/

omit [IsUltrametricDist F] in
/-- `d.bilin` is the product bilinear form of `cliffTraceBilin d.QW` and `cliffTraceBilin d.QV`. -/
private theorem bilin_eq_prodBilin :
    d.bilin = prodBilin (cliffTraceBilin d.QW) (cliffTraceBilin d.QV) := by
  refine LinearMap.ext₂ fun X Y => ?_
  rw [bilin_apply, prodBilin_apply, trace_mulLeft_prod]
  rfl

omit [IsUltrametricDist F] in
/-- `cliffTraceBilin d.QV` pulled back along `C(W) ↪ C(V)` is `2^(2r+1) · cliffTraceBilin d.QW`. -/
private theorem cliffTraceBilin_map_inl (X Y : CliffordAlgebra d.QW) :
    cliffTraceBilin d.QV (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X)
      (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) Y) =
    (2 : F) ^ (2 * d.r + 1) * cliffTraceBilin d.QW X Y := by
  change LinearMap.trace F (CliffordAlgebra d.QV) (LinearMap.mulLeft F (_ * _)) =
    (2 : F) ^ (2 * d.r + 1) * LinearMap.trace F (CliffordAlgebra d.QW) (LinearMap.mulLeft F (X * Y))
  rw [← map_mul, trace_mulLeft_eq_two_pow_mul_scalarTrace,
    trace_mulLeft_eq_two_pow_mul_scalarTrace, scalarTrace_map]
  simp only [Module.finrank_prod, Module.finrank_fin_fun, pow_add]
  ring

/-- Outer orthogonality: `Φ(𝔤'_{y'}) ⊥ (𝔰_{x, t₁} × map j 𝔰_{x, t₂})` for `d.bilin`. -/
private theorem bilin_orth_centProd_outer (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x)) :
    ∀ a ∈ d.lieMapFixAmb hx y', ∀ c ∈ d.lieTxTracelessPair x t₁ t₂,
      d.bilin a c = 0 ∧ d.bilin c a = 0 := by
  intro a ha c hc
  obtain ⟨Y', -, rfl⟩ := (d.mem_lieMapFixAmb hx y').mp ha
  obtain ⟨h1, S₂, hS₂, h2⟩ := hc
  have hcl : c ∈ d.lie :=
    ⟨(mem_lieTx.mp h1.1.1).1, h2 ▸ map_mem_gspin_of_isNondeg _ d.nondeg (mem_lieTx.mp hS₂.1.1).1⟩
  have hCb : ∀ b, Commute c (Φ b) := fun b => by
    have hceq : c = (c.1, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) :=
      Prod.ext rfl h2
    rw [hceq]
    exact d.commute_lieTx_fixAmb hx h1.1.1 hS₂.1.1 b
  have hca : d.bilin c (Φ Y') = 0 := by
    rw [d.bilin_fixAmb_of_commute hx hcl hCb Y']
    have htr1 : scalarTrace d.QW c.1 = 0 := scalarTrace_eq_zero_of_mem_soSub h1.1.2
    have htr2 : scalarTrace d.QV c.2 = 0 := by
      rw [h2, scalarTrace_map]; exact scalarTrace_eq_zero_of_mem_soSub hS₂.1.2
    rw [htr1, htr2, map_zero]
    change 2 ^ (d.m - d.fixDim x) * (d').bilin 0 Y' = 0
    simp
  exact ⟨by rw [ggp_bilin_symm]; exact hca, hca⟩

omit [IsUltrametricDist F] in
/-- Inner orthogonality: `(𝔰_{x, t₁} × 0) ⊥ (0 × map j 𝔰_{x, t₂})` for `d.bilin`. -/
private theorem bilin_orth_centProd_inner (t₁ t₂ : ↥(d.torusOf x)) :
    ∀ a ∈ d.lieTxTracelessFst x t₁, ∀ c ∈ d.lieTxTracelessSnd x t₂,
      d.bilin a c = 0 ∧ d.bilin c a = 0 := by
  intro a ha c hc
  obtain ⟨S₁, -, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp ha
  obtain ⟨_, ⟨S₂, -, rfl⟩, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hc
  have h1 : ((S₁, (0 : CliffordAlgebra d.QV)) : d.ambient) *
      ((0 : CliffordAlgebra d.QW),
        CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) = 0 :=
    Prod.ext (mul_zero _) (zero_mul _)
  have h2 : ((0 : CliffordAlgebra d.QW),
        CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) *
      ((S₁, (0 : CliffordAlgebra d.QV)) : d.ambient) = 0 :=
    Prod.ext (zero_mul _) (mul_zero _)
  exact ⟨by
      change LinearMap.trace F d.ambient (LinearMap.mulLeft F (((S₁, 0) : d.ambient) *
        (0, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂))) = 0
      rw [h1, LinearMap.mulLeft_zero_eq_zero, map_zero],
    by
      change LinearMap.trace F d.ambient (LinearMap.mulLeft F (((0,
        CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) : d.ambient) *
        (S₁, 0))) = 0
      rw [h2, LinearMap.mulLeft_zero_eq_zero, map_zero]⟩

/-- Jordan semisimplicity passes to summands of the outer and inner ideal sums. -/
private theorem isSS_centProd_outer (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x)) :
    ∀ a ∈ d.lieMapFixAmb hx y', ∀ c ∈ d.lieTxTracelessPair x t₁ t₂,
      IsSS F (a + c) → IsSS F a ∧ IsSS F c := by
  have hdisj := d.disjoint_lieMapFixAmb_lieTxTracelessPair hx y' t₁ t₂
  have hcomm : ∀ a ∈ d.lieMapFixAmb hx y', ∀ c ∈ d.lieTxTracelessPair x t₁ t₂, Commute a c := by
    intro a ha c hc
    obtain ⟨Y', -, rfl⟩ := (d.mem_lieMapFixAmb hx y').mp ha
    obtain ⟨h1, S₂, hS₂, h2⟩ := hc
    rw [show c = (c.1, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) from
      Prod.ext rfl h2]
    exact (d.commute_lieTx_fixAmb hx h1.1.1 hS₂.1.1 Y').symm
  exact fun _ ha _ hc hac => isSS_of_isSS_add_of_jordan hdisj hcomm
    (fun _ h => d.exists_jordan_map_fixAmb hx y' h)
    (fun _ h => d.exists_jordan_lieTxTracelessPair t₁ t₂ h) ha hc hac

private theorem isSS_centProd_inner (t₁ t₂ : ↥(d.torusOf x)) :
    ∀ a ∈ d.lieTxTracelessFst x t₁, ∀ c ∈ d.lieTxTracelessSnd x t₂,
      IsSS F (a + c) → IsSS F a ∧ IsSS F c := by
  intro a ha c hc hac
  obtain ⟨S₁, -, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp ha
  obtain ⟨_, ⟨S₂, -, rfl⟩, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hc
  have h1a := isSS_algHom (AlgHom.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hac
  have h1 : IsSS F ((S₁, (0 : CliffordAlgebra d.QV)) : d.ambient) :=
    isSS_prod (by simpa using h1a) (isSS_zero F)
  have h2 : IsSS F (((0 : CliffordAlgebra d.QW),
      CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) : d.ambient) :=
    isSS_prod (isSS_zero F)
      (by simpa using isSS_algHom (AlgHom.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hac)
  exact ⟨h1, h2⟩

/-- Conjugation correspondence between `G_y` and `Φ(G'_{y'})` on `Φ(𝔤'_{y'})`. -/
private theorem conj_centProd_fixAmb_iff
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    (∀ g ∈ (grpCentralizer (d').G (y' : (d').ambientˣ)).map (Units.map (Φ).toMonoidHom),
      ∃ k ∈ grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ),
        ∀ Y ∈ d.lieMapFixAmb hx y',
          (g : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) =
            (k : d.ambient) * Y * ((k⁻¹ : d.ambientˣ) : d.ambient)) ∧
    (∀ g ∈ grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ),
      ∃ k ∈ (grpCentralizer (d').G (y' : (d').ambientˣ)).map (Units.map (Φ).toMonoidHom),
        ∀ Y ∈ d.lieMapFixAmb hx y',
          (g : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) =
            (k : d.ambient) * Y * ((k⁻¹ : d.ambientˣ) : d.ambient)) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨haG, hac⟩ := Subgroup.mem_inf.mp ha
    set a' : ↥(d').G := ⟨a, haG⟩
    have ha'y' : a' * y' = y' * a' := Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hac)
    refine ⟨((d.centProd hx (a', (1, 1)) : ↥d.G) : d.ambientˣ), ?_, fun Y hY => ?_⟩
    · refine Subgroup.mem_inf.mpr ⟨(d.centProd hx (a', (1, 1))).property,
        Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
      change ((d.centProd hx (a', (1, 1)) : ↥d.G) : d.ambientˣ) *
          ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) =
        ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) *
          ((d.centProd hx (a', (1, 1)) : ↥d.G) : d.ambientˣ)
      rw [← Subgroup.coe_mul, ← Subgroup.coe_mul]
      refine congrArg Subtype.val ?_
      rw [← map_mul, ← map_mul]
      exact congrArg (d.centProd hx) (Prod.ext ha'y' (by simp))
    · obtain ⟨Y', -, rfl⟩ := (d.mem_lieMapFixAmb hx y').mp hY
      change _ * Φ Y' * _ = _ * Φ Y' * _
      rw [d.centProd_conj_fixAmb hx a' 1 1 Y', map_mul, map_mul]; rfl
  · intro g hg
    obtain ⟨a', s₁, s₂, rfl, ha', -, -⟩ :=
      d.exists_centProd_of_mem_grpCentralizer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent hg
    have ha'_mem : (a' : (d').ambientˣ) ∈ grpCentralizer (d').G (y' : (d').ambientˣ) :=
      Subgroup.mem_inf.mpr ⟨a'.property, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val ha')⟩
    refine ⟨Units.map (Φ).toMonoidHom (a' : (d').ambientˣ),
      Subgroup.mem_map_of_mem _ ha'_mem, fun Y hY => ?_⟩
    obtain ⟨Y', -, rfl⟩ := (d.mem_lieMapFixAmb hx y').mp hY
    change _ * Φ Y' * _ = _ * Φ Y' * _
    rw [d.centProd_conj_fixAmb hx a' s₁ s₂ Y', map_mul, map_mul]; rfl

/-- Conjugation correspondence between `G_y` and `(T_x)_{t₁} × 1` on `𝔰_{x, t₁} × 0`. -/
private theorem conj_centProd_txFst_iff
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    (∀ g ∈ (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)).map
        (inlUnitsHom (A₂ := CliffordAlgebra d.QV)),
      ∃ k ∈ grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ),
        ∀ Y ∈ d.lieTxTracelessFst x t₁,
          (g : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) =
            (k : d.ambient) * Y * ((k⁻¹ : d.ambientˣ) : d.ambient)) ∧
    (∀ g ∈ grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ),
      ∃ k ∈ (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)).map
          (inlUnitsHom (A₂ := CliffordAlgebra d.QV)),
        ∀ Y ∈ d.lieTxTracelessFst x t₁,
          (g : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) =
            (k : d.ambient) * Y * ((k⁻¹ : d.ambientˣ) : d.ambient)) := by
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨⟨sG, hsG, rfl⟩, hsc⟩ := Subgroup.mem_inf.mp hs
    set s₁ : ↥(d.torusOf x) := ⟨sG, hsG⟩
    have hs₁t₁ : s₁ * t₁ = t₁ * s₁ := Subtype.ext (Subtype.ext
      (Subgroup.mem_centralizer_singleton_iff.mp hsc))
    refine ⟨((d.centProd hx (1, (s₁, 1)) : ↥d.G) : d.ambientˣ), ?_, fun Y hY => ?_⟩
    · refine Subgroup.mem_inf.mpr ⟨(d.centProd hx (1, (s₁, 1))).property,
        Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
      change ((d.centProd hx (1, (s₁, 1)) : ↥d.G) : d.ambientˣ) *
          ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) =
        ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) *
          ((d.centProd hx (1, (s₁, 1)) : ↥d.G) : d.ambientˣ)
      rw [← Subgroup.coe_mul, ← Subgroup.coe_mul]
      refine congrArg Subtype.val ?_
      rw [← map_mul, ← map_mul]
      exact congrArg (d.centProd hx) (Prod.ext (by simp) (Prod.ext hs₁t₁ (by simp)))
    · obtain ⟨S₁, hS₁, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hY
      have h := d.centProd_conj_txPair hx 1 s₁ 1 hS₁.1.1 (zero_mem _)
      simp only [map_zero] at h
      rw [show inlLieHom S₁ = (S₁, (0 : CliffordAlgebra d.QV)) from rfl, h]
      refine Prod.ext ?_ (by simp)
      simp only [Prod.fst_mul, coe_inlUnitsHom, coe_inlUnitsHom_inv]; rfl
  · intro g hg
    obtain ⟨a', s₁, s₂, rfl, -, hs₁, -⟩ :=
      d.exists_centProd_of_mem_grpCentralizer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent hg
    have hs₁_mem : ((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) ∈
        grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :=
      Subgroup.mem_inf.mpr ⟨⟨s₁, s₁.property, rfl⟩, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg (fun k : ↥(d.torusOf x) => ((k : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)) hs₁)⟩
    refine ⟨inlUnitsHom ((s₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ),
      Subgroup.mem_map_of_mem _ hs₁_mem, fun Y hY => ?_⟩
    obtain ⟨S₁, hS₁, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hY
    have h := d.centProd_conj_txPair hx a' s₁ s₂ hS₁.1.1 (zero_mem _)
    simp only [map_zero] at h
    rw [show inlLieHom S₁ = (S₁, (0 : CliffordAlgebra d.QV)) from rfl, h]
    refine Prod.ext ?_ (by simp)
    simp only [Prod.fst_mul, coe_inlUnitsHom, coe_inlUnitsHom_inv]

/-- Conjugation correspondence between `G_y` and `1 × j((T_x)_{t₂})` on `0 × j(𝔰_{x, t₂})`. -/
private theorem conj_centProd_txSnd_iff
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    let j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
    (∀ g ∈ ((grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)).map
        (Units.map j.toMonoidHom)).map (inrUnitsHom (A₁ := CliffordAlgebra d.QW)),
      ∃ k ∈ grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ),
        ∀ Y ∈ d.lieTxTracelessSnd x t₂,
          (g : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) =
            (k : d.ambient) * Y * ((k⁻¹ : d.ambientˣ) : d.ambient)) ∧
    (∀ g ∈ grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ),
      ∃ k ∈ ((grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)).map
          (Units.map j.toMonoidHom)).map (inrUnitsHom (A₁ := CliffordAlgebra d.QW)),
        ∀ Y ∈ d.lieTxTracelessSnd x t₂,
          (g : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) =
            (k : d.ambient) * Y * ((k⁻¹ : d.ambientˣ) : d.ambient)) := by
  intro j
  constructor
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    obtain ⟨⟨sG, hsG, rfl⟩, hsc⟩ := Subgroup.mem_inf.mp hs
    set s₂ : ↥(d.torusOf x) := ⟨sG, hsG⟩
    have hs₂t₂ : s₂ * t₂ = t₂ * s₂ := Subtype.ext (Subtype.ext
      (Subgroup.mem_centralizer_singleton_iff.mp hsc))
    refine ⟨((d.centProd hx (1, (1, s₂)) : ↥d.G) : d.ambientˣ), ?_, fun Y hY => ?_⟩
    · refine Subgroup.mem_inf.mpr ⟨(d.centProd hx (1, (1, s₂))).property,
        Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
      change ((d.centProd hx (1, (1, s₂)) : ↥d.G) : d.ambientˣ) *
          ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) =
        ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) *
          ((d.centProd hx (1, (1, s₂)) : ↥d.G) : d.ambientˣ)
      rw [← Subgroup.coe_mul, ← Subgroup.coe_mul]
      refine congrArg Subtype.val ?_
      rw [← map_mul, ← map_mul]
      exact congrArg (d.centProd hx) (Prod.ext (by simp) (Prod.ext (by simp) hs₂t₂))
    · obtain ⟨_, ⟨S₂, hS₂, rfl⟩, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hY
      have h := d.centProd_conj_txPair hx 1 1 s₂ (zero_mem _) hS₂.1.1
      simp only [mul_zero, zero_mul] at h
      change _ * ((0 : CliffordAlgebra d.QW), j S₂) * _ =
        _ * ((0 : CliffordAlgebra d.QW), j S₂) * _
      rw [h]
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_mul, coe_inrUnitsHom, coe_inrUnitsHom_inv, map_mul]; rfl
  · intro g hg
    obtain ⟨a', s₁, s₂, rfl, -, -, hs₂⟩ :=
      d.exists_centProd_of_mem_grpCentralizer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent hg
    have hs₂_mem : ((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) ∈
        grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :=
      Subgroup.mem_inf.mpr ⟨⟨s₂, s₂.property, rfl⟩, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg (fun k : ↥(d.torusOf x) => ((k : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)) hs₂)⟩
    refine ⟨inrUnitsHom (Units.map j.toMonoidHom
        ((s₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)),
      Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ hs₂_mem), fun Y hY => ?_⟩
    obtain ⟨_, ⟨S₂, hS₂, rfl⟩, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hY
    have h := d.centProd_conj_txPair hx a' s₁ s₂ (zero_mem _) hS₂.1.1
    simp only [mul_zero, zero_mul] at h
    change _ * ((0 : CliffordAlgebra d.QW), j S₂) * _ =
      _ * ((0 : CliffordAlgebra d.QW), j S₂) * _
    rw [h]
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_mul, coe_inrUnitsHom, coe_inrUnitsHom_inv, map_mul]; rfl

/-- Explicit nilpotent-orbit bijection `Nil(𝔰_{x, t}) ≃ Nil(𝔱_{x, t})` preserving orbit sets. -/
private def nilOrbitEquivLieTxTraceless (t : CliffordAlgebra d.QW)
    (G : Subgroup (CliffordAlgebra d.QW)ˣ) :
    NilOrbit G (lieCentralizer (d.lieTxTraceless x) t) ≃
      NilOrbit G (lieCentralizer (d.lieTx x) t) :=
  Quotient.congr
    { toFun := fun X => ⟨X.val, mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp X.property.1).1.1,
        (mem_lieCentralizer.mp X.property.1).2⟩, X.property.2⟩
      invFun := fun X => ⟨X.val, mem_lieCentralizer.mpr ⟨⟨(mem_lieCentralizer.mp X.property.1).1,
        ⟨(mem_lieTx.mp (mem_lieCentralizer.mp X.property.1).1).1,
          cliffTrace_eq_zero_of_isNilpotent d.QW X.property.2⟩⟩,
        (mem_lieCentralizer.mp X.property.1).2⟩, X.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    fun _ _ => Iff.rfl

omit [IsUltrametricDist F] in
private theorem image_val_nilOrbitSet_nilOrbitEquivLieTxTraceless (t : CliffordAlgebra d.QW)
    (G : Subgroup (CliffordAlgebra d.QW)ˣ)
    (O : NilOrbit G (lieCentralizer (d.lieTxTraceless x) t)) :
    (Subtype.val '' nilOrbitSet (d.nilOrbitEquivLieTxTraceless (x := x) t G O) :
        Set (CliffordAlgebra d.QW)) =
      Subtype.val '' nilOrbitSet O := by
  rw [image_val_nilOrbitSet, image_val_nilOrbitSet]
  obtain ⟨X, rfl⟩ := Quotient.exists_rep O
  ext Y
  constructor
  · rintro ⟨hY, hYO⟩
    have hXmem : X.val ∈ lieCentralizer (d.lieTx x) t :=
      mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp X.property.1).1.1,
        (mem_lieCentralizer.mp X.property.1).2⟩
    change Quotient.mk (nilSetoid G _) ⟨Y, hY⟩ =
      Quotient.mk (nilSetoid G _) ⟨X.val, hXmem, X.property.2⟩ at hYO
    refine ⟨⟨mem_lieCentralizer.mpr ⟨⟨(mem_lieCentralizer.mp hY.1).1,
        ⟨(mem_lieTx.mp (mem_lieCentralizer.mp hY.1).1).1,
          cliffTrace_eq_zero_of_isNilpotent d.QW hY.2⟩⟩,
        (mem_lieCentralizer.mp hY.1).2⟩, hY.2⟩, Quotient.sound ?_⟩
    obtain ⟨g, hg, hgx⟩ := Quotient.exact hYO
    exact ⟨g, hg, hgx⟩
  · rintro ⟨hY, hYO⟩
    refine ⟨⟨mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp hY.1).1.1,
        (mem_lieCentralizer.mp hY.1).2⟩, hY.2⟩, Quotient.sound ?_⟩
    obtain ⟨g, hg, hgx⟩ := Quotient.exact hYO
    exact ⟨g, hg, hgx⟩

private theorem nilOrbitProdInlEquiv_eq {A₁ A₂ : Type*} [Ring A₁] [Algebra F A₁] [Ring A₂]
    [Algebra F A₂] [TopologicalSpace A₁] [Module.Finite F A₁] [IsModuleTopology F A₁]
    [TopologicalSpace A₂] [Module.Finite F A₂] [IsModuleTopology F A₂]
    (H₁ : Subgroup A₁ˣ) (𝔫₁ : LieSubalgebra F A₁)
    (hH₁ : ∀ g ∈ H₁, ∀ Y ∈ 𝔫₁, (g : A₁) * Y * (↑g⁻¹ : A₁) ∈ 𝔫₁)
    (b₁ : LinearMap.BilinForm F A₁) (b₂ : LinearMap.BilinForm F A₂) (O : NilOrbit H₁ 𝔫₁) :
    nilOrbitProdInlEquiv (F := F) (A₂ := A₂) H₁ 𝔫₁ O =
      nilOrbitCongr (grpCentralizer_one _) (lieCentralizer_one _)
        ((CentralizerIso.prodInl (F := F) H₁ 𝔫₁ b₁ b₂).nilOrbitEquiv hH₁
          (nilOrbitCongr (grpCentralizer_one _).symm (lieCentralizer_one _).symm O)) := by
  induction O using Quotient.inductionOn with | h X => ?_
  symm
  change nilOrbitCongr _ _ ((CentralizerIso.prodInl (F := F) H₁ 𝔫₁ b₁ b₂).nilOrbitMap
    (nilOrbitCongr _ _ (Quotient.mk _ X))) = _
  rw [nilOrbitCongr_mk]
  exact nilOrbitCongr_mk _ _ _

private theorem nilOrbitProdInrEquiv_eq {A₁ A₂ : Type*} [Ring A₁] [Algebra F A₁] [Ring A₂]
    [Algebra F A₂] [TopologicalSpace A₁] [Module.Finite F A₁] [IsModuleTopology F A₁]
    [TopologicalSpace A₂] [Module.Finite F A₂] [IsModuleTopology F A₂]
    (H₂ : Subgroup A₂ˣ) (𝔫₂ : LieSubalgebra F A₂)
    (hH₂ : ∀ g ∈ H₂, ∀ Y ∈ 𝔫₂, (g : A₂) * Y * (↑g⁻¹ : A₂) ∈ 𝔫₂)
    (b₁ : LinearMap.BilinForm F A₁) (b₂ : LinearMap.BilinForm F A₂) (O : NilOrbit H₂ 𝔫₂) :
    nilOrbitProdInrEquiv (F := F) (A₁ := A₁) H₂ 𝔫₂ O =
      nilOrbitCongr (grpCentralizer_one _) (lieCentralizer_one _)
        ((CentralizerIso.prodInr (F := F) H₂ 𝔫₂ b₁ b₂).nilOrbitEquiv hH₂
          (nilOrbitCongr (grpCentralizer_one _).symm (lieCentralizer_one _).symm O)) := by
  induction O using Quotient.inductionOn with | h X => ?_
  symm
  change nilOrbitCongr _ _ ((CentralizerIso.prodInr (F := F) H₂ 𝔫₂ b₁ b₂).nilOrbitMap
    (nilOrbitCongr _ _ (Quotient.mk _ X))) = _
  rw [nilOrbitCongr_mk]
  exact nilOrbitCongr_mk _ _ _

/-- Existence of regular semisimple elements in all three factors of `𝔤_y` at semisimple
`y = centProd (y', t₁, t₂)`. -/
private theorem exists_isRegularSS_centProd_factors
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hy'ss : IsSS F ((y' : (d').ambientˣ) : (d').ambient))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    ∃ Y' ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient),
      ∃ S₁ ∈ lieCentralizer (d.lieTxTraceless x)
          (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
        ∃ S₂ ∈ lieCentralizer (d.lieTxTraceless x)
            (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
          IsRegularSS (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) Y' ∧
          IsRegularSS (lieCentralizer (d.lieTx x)
            (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) S₁ ∧
          IsRegularSS (lieCentralizer (d.lieTx x)
            (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) S₂ ∧
          IsRegularSS (d.lieMapFixAmb hx y') (Φ Y') ∧
          IsRegularSS (d.lieTxTracelessFst x t₁) (S₁, 0) ∧
          IsRegularSS (d.lieTxTracelessSnd x t₂)
            (0, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) ∧
          IsRegularSS (lieCentralizer d.lie
              (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient))
            (Φ Y' + (S₁, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂)) := by
  have hyss := d.isSS_centProd hx y' t₁ t₂ hy'ss ht₁ss ht₂ss
  obtain ⟨W, hW, hWr⟩ := exists_isRegularSS_lieCentralizer d (d.centProd hx (y', (t₁, t₂))) hyss
  have hO := d.isIdealSum_centProd_outer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hI := d.isIdealSum_centProd_inner hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hW' : W ∈ (d.lieMapFixAmb hx y').toSubmodule ⊔ (d.lieTxTracelessPair x t₁ t₂).toSubmodule :=
    hO.sum ▸ hW
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hW'
  obtain ⟨Y', hY', rfl⟩ := (d.mem_lieMapFixAmb hx y').mp ha
  rcases hc with ⟨h1, S₂, hS₂, h2⟩
  have hceq : c = (c.1, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) :=
    Prod.ext rfl h2
  have hS₁ : c.1 ∈ lieCentralizer (d.lieTxTraceless x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := h1
  have hS₁t : c.1 ∈ lieCentralizer (d.lieTx x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp hS₁).1.1, (mem_lieCentralizer.mp hS₁).2⟩
  have hS₂t : S₂ ∈ lieCentralizer (d.lieTx x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp hS₂).1.1, (mem_lieCentralizer.mp hS₂).2⟩
  have hWr' : IsRegularSS (lieCentralizer d.lie
        (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient))
      (Φ Y' + (c.1, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂)) := by
    rwa [hceq] at hWr
  have ⟨hY'r, hS₁r, hS₂r⟩ :=
    (d.isRegularSS_centProd_add_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
      hY' hS₁t hS₂t).mp hWr'
  have hc' : (c.1, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) ∈
      d.lieTxTracelessPair x t₁ t₂ := ⟨h1, S₂, hS₂, rfl⟩
  have hsplit_O := (hO.isRegularSS_add_iff (d.isSS_centProd_outer hx y' t₁ t₂)
    ((d.mem_lieMapFixAmb hx y').mpr ⟨Y', hY', rfl⟩) hc').mp hWr'
  have hS12 : (c.1, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) =
      ((c.1, 0) : d.ambient) + (0, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  have hsplit_I := (hI.isRegularSS_add_iff (d.isSS_centProd_inner t₁ t₂)
    ((LieSubalgebra.mem_map _ _ _).mpr ⟨c.1, hS₁, rfl⟩)
    ((LieSubalgebra.mem_map _ _ _).mpr ⟨_, (LieSubalgebra.mem_map _ _ _).mpr ⟨S₂, hS₂, rfl⟩,
      rfl⟩)).mp (hS12 ▸ hsplit_O.2)
  exact ⟨Y', hY', c.1, hS₁, S₂, hS₂, hY'r, hS₁r, hS₂r, hsplit_O.1, hsplit_I.1, hsplit_I.2, hWr'⟩

/-- `Φ Y' + (Z₁, map j Z₂) ∈ 𝔤_y` for `Y' ∈ 𝔤'_{y'}`, `Z₁ ∈ 𝔱_{x, t₁}`, `Z₂ ∈ 𝔱_{x, t₂}`. -/
private theorem mem_lieCentralizer_centProd_add (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    {Y' : (d').ambient}
    (hY' : Y' ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient))
    {Z₁ : CliffordAlgebra d.QW}
    (hZ₁ : Z₁ ∈ lieCentralizer (d.lieTx x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {Z₂ : CliffordAlgebra d.QW}
    (hZ₂ : Z₂ ∈ lieCentralizer (d.lieTx x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    Φ Y' + (Z₁, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) Z₂) ∈
      lieCentralizer d.lie
        (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) := by
  set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  obtain ⟨a₁, ha₁, S₁, hS₁, hZ1eq⟩ := Submodule.mem_sup.mp
    ((d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent (x := x) _).le hZ₁)
  obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp ha₁
  obtain ⟨a₂, ha₂, S₂, hS₂, hZ2eq⟩ := Submodule.mem_sup.mp
    ((d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent (x := x) _).le hZ₂)
  obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp ha₂
  have hr : (algebraMap F _ r₁, algebraMap F _ r₂) ∈
      lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient) :=
    mem_lieCentralizer.mpr ⟨⟨by
        change algebraMap F _ r₁ ∈ gspin (d').QW
        rw [Algebra.algebraMap_eq_smul_one]
        exact (gspin (d').QW).smul_mem r₁ (one_mem_gspin (d').QW),
      by
        change algebraMap F _ r₂ ∈ gspin (d').QV
        rw [Algebra.algebraMap_eq_smul_one]
        exact (gspin (d').QV).smul_mem r₂ (one_mem_gspin (d').QV)⟩,
      ((d').commute_scalar r₁ r₂ _).symm.eq⟩
  have h1 : Φ Y' + (Z₁, j Z₂) =
      Φ (Y' + (algebraMap F _ r₁, algebraMap F _ r₂)) + (S₁, j S₂) := by
    rw [map_add]; refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      change (Φ Y').1 + Z₁ =
        (Φ Y').1 + CliffordAlgebra.map (d.fixIsoW x) (algebraMap F _ r₁) + S₁
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← hZ1eq, add_assoc]
    · simp only [Prod.snd_add]
      change (Φ Y').2 + j Z₂ =
        (Φ Y').2 + CliffordAlgebra.map (d.fixIsoV hx) (algebraMap F _ r₂) + j S₂
      rw [AlgHom.commutes, ← hZ2eq, map_add, map_smul, map_one,
        ← Algebra.algebraMap_eq_smul_one, add_assoc]
  rw [h1]
  have hle := d.sup_le_toSubmodule_lieCentralizer_centProd hx y' t₁ t₂
  exact hle (Submodule.add_mem_sup
    ((d.mem_lieMapFixAmb hx y').mpr ⟨_, add_mem hY' hr, rfl⟩) ⟨hS₁, S₂, hS₂, rfl⟩)

/-- The regular semisimple set of `𝔱_{x, t₁}` is open at a semisimple `y = centProd (y', t₁, t₂)`
with `W'_{tᵢ} = W'_x` and `G_y ⊆ G_x`. -/
theorem isOpen_setOf_isRegularSS_lieTx_grpCentralizer
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hy'ss : IsSS F ((y' : (d').ambientˣ) : (d').ambient))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    IsOpen {Z : ↥(lieCentralizer (d.lieTx x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) |
      IsRegularSS (lieCentralizer (d.lieTx x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
        (Z : CliffordAlgebra d.QW)} := by
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have hyss := d.isSS_centProd hx y' t₁ t₂ hy'ss ht₁ss ht₂ss
  have hopen := isOpen_setOf_isRegularSS_lieCentralizer d (d.centProd hx (y', (t₁, t₂))) hyss
  obtain ⟨Y', hY', -, -, S₂, hS₂, hY'r, -, hS₂r, -, -, -, -⟩ :=
    d.exists_isRegularSS_centProd_factors hx hxss y' t₁ t₂ hy'ss hf₁ hf₂ ht₁ss ht₂ss hcent
  have hS₂t : S₂ ∈ lieCentralizer (d.lieTx x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp hS₂).1.1, (mem_lieCentralizer.mp hS₂).2⟩
  set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  let f : ↥(lieCentralizer (d.lieTx x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) →
      ↥(lieCentralizer d.lie
        (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) :=
    fun Z => ⟨Φ Y' + ((Z : CliffordAlgebra d.QW), j S₂),
      d.mem_lieCentralizer_centProd_add hx y' t₁ t₂ hY' Z.property hS₂t⟩
  have hf : Continuous f :=
    (continuous_const.add (continuous_subtypeVal.prodMk continuous_const)).subtype_mk _
  have heq : {Z : ↥(lieCentralizer (d.lieTx x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) |
      IsRegularSS (lieCentralizer (d.lieTx x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
        (Z : CliffordAlgebra d.QW)} =
      f ⁻¹' {W | IsRegularSS (lieCentralizer d.lie
        (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) (W : d.ambient)} := by
    ext Z
    change IsRegularSS (lieCentralizer (d.lieTx x) _) (Z : CliffordAlgebra d.QW) ↔
      IsRegularSS (lieCentralizer d.lie _) (Φ Y' + ((Z : CliffordAlgebra d.QW), j S₂))
    rw [d.isRegularSS_centProd_add_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
      hY' Z.property hS₂t]
    exact ⟨fun h => ⟨hY'r, h, hS₂r⟩, fun h => h.2.1⟩
  rw [heq]
  exact hopen.preimage hf

/-- The regular semisimple set of `𝔱_{x, t₂}` is open at a semisimple `y = centProd (y', t₁, t₂)`
with `W'_{tᵢ} = W'_x` and `G_y ⊆ G_x` (twin of `isOpen_setOf_isRegularSS_lieTx_grpCentralizer`). -/
theorem isOpen_setOf_isRegularSS_lieTx_grpCentralizer_snd
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hy'ss : IsSS F ((y' : (d').ambientˣ) : (d').ambient))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    IsOpen {Z : ↥(lieCentralizer (d.lieTx x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) |
      IsRegularSS (lieCentralizer (d.lieTx x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
        (Z : CliffordAlgebra d.QW)} := by
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have hyss := d.isSS_centProd hx y' t₁ t₂ hy'ss ht₁ss ht₂ss
  have hopen := isOpen_setOf_isRegularSS_lieCentralizer d (d.centProd hx (y', (t₁, t₂))) hyss
  obtain ⟨Y', hY', S₁, hS₁, -, -, hY'r, hS₁r, -, -, -, -, -⟩ :=
    d.exists_isRegularSS_centProd_factors hx hxss y' t₁ t₂ hy'ss hf₁ hf₂ ht₁ss ht₂ss hcent
  have hS₁t : S₁ ∈ lieCentralizer (d.lieTx x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp hS₁).1.1, (mem_lieCentralizer.mp hS₁).2⟩
  set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  have hjc : Continuous j := IsModuleTopology.continuous_of_linearMap j.toLinearMap
  let f : ↥(lieCentralizer (d.lieTx x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) →
      ↥(lieCentralizer d.lie
        (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) :=
    fun Z => ⟨Φ Y' + (S₁, j (Z : CliffordAlgebra d.QW)),
      d.mem_lieCentralizer_centProd_add hx y' t₁ t₂ hY' hS₁t Z.property⟩
  have hf : Continuous f :=
    (continuous_const.add (continuous_const.prodMk (hjc.comp continuous_subtypeVal))).subtype_mk _
  have heq : {Z : ↥(lieCentralizer (d.lieTx x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) |
      IsRegularSS (lieCentralizer (d.lieTx x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
        (Z : CliffordAlgebra d.QW)} =
      f ⁻¹' {W | IsRegularSS (lieCentralizer d.lie
        (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) (W : d.ambient)} := by
    ext Z
    change IsRegularSS (lieCentralizer (d.lieTx x) _) (Z : CliffordAlgebra d.QW) ↔
      IsRegularSS (lieCentralizer d.lie _) (Φ Y' + (S₁, j (Z : CliffordAlgebra d.QW)))
    rw [d.isRegularSS_centProd_add_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
      hY' hS₁t Z.property]
    exact ⟨fun h => ⟨hY'r, hS₁r, h⟩, fun h => h.2.2⟩
  rw [heq]
  exact hopen.preimage hf

/-- Openness of the regular set of `𝔰_{x, t}` from that of `𝔱_{x, t}`. -/
private theorem isOpen_setOf_isRegularSS_lieTxTraceless_of_lieTx (t : CliffordAlgebra d.QW)
    (hopen : IsOpen {Z : ↥(lieCentralizer (d.lieTx x) t) |
      IsRegularSS (lieCentralizer (d.lieTx x) t) (Z : CliffordAlgebra d.QW)}) :
    IsOpen {S : ↥(lieCentralizer (d.lieTxTraceless x) t) |
      IsRegularSS (lieCentralizer (d.lieTxTraceless x) t) (S : CliffordAlgebra d.QW)} := by
  have hle : lieCentralizer (d.lieTxTraceless x) t ≤ lieCentralizer (d.lieTx x) t :=
    fun _ h => mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp h).1.1, (mem_lieCentralizer.mp h).2⟩
  let ι : ↥(lieCentralizer (d.lieTxTraceless x) t) → ↥(lieCentralizer (d.lieTx x) t) :=
    fun S => ⟨S.val, hle S.property⟩
  have hιc : Continuous ι := continuous_subtypeVal.subtype_mk _
  convert hopen.preimage hιc using 1
  ext S
  change IsRegularSS (lieCentralizer (d.lieTxTraceless x) t) (S : CliffordAlgebra d.QW) ↔
    IsRegularSS (lieCentralizer (d.lieTx x) t) (S : CliffordAlgebra d.QW)
  have hcen : ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)}, ∀ a : CliffordAlgebra d.QW,
      Commute Z a := fun Z hZ a => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    change (c • (1 : CliffordAlgebra d.QW)) * a = a * (c • 1); simp
  constructor
  · intro hSr
    refine ⟨hSr.1, ?_⟩
    rw [isLieAbelian_iff_forall_commute]
    intro W₁ h₁ W₂ h₂
    have hce := lieCentralizer_toSubmodule_of_central
      (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent (x := x) t) hcen
      (zero_mem (Submodule.span F {(1 : CliffordAlgebra d.QW)})) (Y₀ := (S : CliffordAlgebra d.QW))
    rw [zero_add] at hce
    have h1' : W₁ ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)} ⊔
        (lieCentralizer (lieCentralizer (d.lieTxTraceless x) t)
          (S : CliffordAlgebra d.QW)).toSubmodule := by
      rw [← hce]; exact h₁
    have h2' : W₂ ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)} ⊔
        (lieCentralizer (lieCentralizer (d.lieTxTraceless x) t)
          (S : CliffordAlgebra d.QW)).toSubmodule := by
      rw [← hce]; exact h₂
    obtain ⟨z₁, hz₁, m₁, hm₁, rfl⟩ := Submodule.mem_sup.mp h1'
    obtain ⟨z₂, hz₂, m₂, hm₂, rfl⟩ := Submodule.mem_sup.mp h2'
    have h12 := isLieAbelian_iff_forall_commute.mp hSr.2 m₁ hm₁ m₂ hm₂
    exact ((hcen z₁ hz₁ _).add_left ((hcen z₂ hz₂ m₁).symm.add_right h12)).eq
  · intro hZr
    have h0 : IsRegularSS (lieCentralizer (d.lieTx x) t) (0 + (S : CliffordAlgebra d.QW)) := by
      simpa using hZr
    exact isRegularSS_of_central_add hle (fun a => Commute.zero_left a) (by simp [isSS_zero]) h0

/-- Openness of the regular set of `𝔪₁₂ = 𝔰_{x, t₁} × map j 𝔰_{x, t₂}`. -/
private theorem isOpen_setOf_isRegularSS_lieTxTracelessPair
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hy'ss : IsSS F ((y' : (d').ambientˣ) : (d').ambient))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    IsOpen {Z : ↥(d.lieTxTracelessPair x t₁ t₂) |
      IsRegularSS (d.lieTxTracelessPair x t₁ t₂) (Z : d.ambient)} := by
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have hyss := d.isSS_centProd hx y' t₁ t₂ hy'ss ht₁ss ht₂ss
  have hopen := isOpen_setOf_isRegularSS_lieCentralizer d (d.centProd hx (y', (t₁, t₂))) hyss
  have hO := d.isIdealSum_centProd_outer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  obtain ⟨Y', hY', -, -, -, -, -, -, -, hΦY'r, -, -, -⟩ :=
    d.exists_isRegularSS_centProd_factors hx hxss y' t₁ t₂ hy'ss hf₁ hf₂ ht₁ss ht₂ss hcent
  have hΦY' : Φ Y' ∈ d.lieMapFixAmb hx y' := (d.mem_lieMapFixAmb hx y').mpr ⟨Y', hY', rfl⟩
  let f : ↥(d.lieTxTracelessPair x t₁ t₂) →
      ↥(lieCentralizer d.lie
        (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) :=
    fun Z => ⟨Φ Y' + (Z : d.ambient), add_mem (hO.le₁ hΦY') (hO.le₂ Z.property)⟩
  have hf : Continuous f := (continuous_const.add continuous_subtypeVal).subtype_mk _
  convert hopen.preimage hf using 1
  ext Z
  change IsRegularSS (d.lieTxTracelessPair x t₁ t₂) (Z : d.ambient) ↔
    IsRegularSS (lieCentralizer d.lie _) (Φ Y' + (Z : d.ambient))
  rw [hO.isRegularSS_add_iff (d.isSS_centProd_outer hx y' t₁ t₂) hΦY' Z.property]
  exact ⟨fun h => ⟨hΦY'r, h⟩, fun h => h.2⟩

/-- Existence of orbit measures and `ĵ` on `(G_y, 𝔪₁₂)` for every nilpotent orbit. -/
private theorem exists_isOrbitMeasure_isJHat_lieTxTracelessPair (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hy'ss : IsSS F ((y' : (d').ambientˣ) : (d').ambient))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    (O : NilOrbit (grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ))
      (d.lieTxTracelessPair x t₁ t₂)) :
    (∃ μ, IsOrbitMeasure _ _ d.bilin ψ O μ) ∧ ∃ j, IsJHat _ _ d.bilin ψ O j := by
  have hyss := d.isSS_centProd hx y' t₁ t₂ hy'ss ht₁ss ht₂ss
  have hO := d.isIdealSum_centProd_outer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hopen := isOpen_setOf_isRegularSS_lieCentralizer d (d.centProd hx (y', (t₁, t₂))) hyss
  have hnd := restrictForm_lieCentralizer_nondegenerate d (d.centProd hx (y', (t₁, t₂))) hyss
  have hsurj := eventually_conj_eq_orbitMap_lieCentralizer d (d.centProd hx (y', (t₁, t₂)))
  have hJ := hc_exists_isOrbitMeasure_isJHat d ψ (d.centProd hx (y', (t₁, t₂))) hyss
    (hO.nilOrbitEquiv (HypVAux.zeroOrbit _ _, O))
  obtain ⟨Y', hY', S₁, hS₁, S₂, hS₂, -, -, -, -, -, -, hWr⟩ :=
    d.exists_isRegularSS_centProd_factors hx hxss y' t₁ t₂ hy'ss hf₁ hf₂ ht₁ss ht₂ss hcent
  have hΦY' : Φ Y' ∈ d.lieMapFixAmb hx y' := (d.mem_lieMapFixAmb hx y').mpr ⟨Y', hY', rfl⟩
  have hS12 : (S₁, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) ∈
      d.lieTxTracelessPair x t₁ t₂ := ⟨hS₁, S₂, hS₂, rfl⟩
  have hV₁ : IsOpen {A : ↥(d.lieMapFixAmb hx y') |
      IsRegularSS (lieCentralizer d.lie _) (hO.sumEquiv (A, ⟨_, hS12⟩) : d.ambient)} :=
    hopen.preimage (hO.sumHomeomorph.continuous.comp (Continuous.prodMk_left _))
  refine ⟨hO.exists_isOrbitMeasure_right hJ.1,
    hO.exists_isJHat_right (d.bilin_orth_centProd_outer hx y' t₁ t₂) d.bilin_lie_invariant hnd
      hsurj hopen hV₁ ⟨⟨Φ Y', hΦY'⟩, by
        change IsRegularSS _ (hO.sumEquiv (⟨Φ Y', hΦY'⟩, ⟨_, hS12⟩) : d.ambient)
        rw [hO.coe_sumEquiv_apply]; exact hWr⟩
      (fun A hA => ((hO.isRegularSS_sumEquiv_iff (d.isSS_centProd_outer hx y' t₁ t₂) _).mp hA).1)
      hJ.1 hJ.2⟩

/-- Existence of orbit measures and `ĵ` on `((T_x)_{t₁}, 𝔰_{x, t₁})`. -/
private theorem exists_isOrbitMeasure_isJHat_lieTxTraceless_fst (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hy'ss : IsSS F ((y' : (d').ambientˣ) : (d').ambient))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    (O : NilOrbit (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTxTraceless x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))) :
    (∃ μ, IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O μ) ∧
      ∃ j, IsJHat _ _ (cliffTraceBilin d.QW) ψ O j := by
  -- Step 1: descend existence on `𝔪₁₂` to the left summand `𝔰_{x, t₁} × 0` via `IsIdealSum`
  have hyss := d.isSS_centProd hx y' t₁ t₂ hy'ss ht₁ss ht₂ss
  have hO := d.isIdealSum_centProd_outer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hI := d.isIdealSum_centProd_inner hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hnd := hO.restrictForm_nondegenerate_right (d.bilin_orth_centProd_outer hx y' t₁ t₂)
    (restrictForm_lieCentralizer_nondegenerate d (d.centProd hx (y', (t₁, t₂))) hyss)
  have hsurj : ∀ X : ↥(d.lieTxTracelessPair x t₁ t₂),
      ∀ C : Submodule F ↥(d.lieTxTracelessPair x t₁ t₂),
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(d.lieTxTracelessPair x t₁ t₂) X)) →
      ∀ U ∈ 𝓝 (0 : d.ambient), ∀ᶠ k : ↥(grpCentralizer d.G
        ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) in 𝓝 1,
      ∃ Y : ↥C, ((Y : ↥(d.lieTxTracelessPair x t₁ t₂)) : d.ambient) ∈ U ∧
        ((k : d.ambientˣ) : d.ambient) * (X : d.ambient) * (((k : d.ambientˣ)⁻¹ : d.ambientˣ) :
          d.ambient) = orbitMap F (X : d.ambient)
          ((Y : ↥(d.lieTxTracelessPair x t₁ t₂)) : d.ambient) :=
    fun X C hC U hU => eventually_conj_eq_orbitMap_of_commute_in hO.sum
      (fun Z hZ a ha => hO.commute₁₂ hZ ha) hO.le₂
      (eventually_conj_eq_orbitMap_lieCentralizer d (d.centProd hx (y', (t₁, t₂)))) X C hC hU
  have hopen := d.isOpen_setOf_isRegularSS_lieTxTracelessPair hx hxss y' t₁ t₂ hy'ss hf₁ hf₂ ht₁ss
    ht₂ss hcent
  have hconj := d.conj_centProd_txFst_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  set O_inl : NilOrbit ((grpCentralizer (d.txAmb x)
        ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)).map
        (inlUnitsHom (A₂ := CliffordAlgebra d.QV)))
      (d.lieTxTracelessFst x t₁) :=
    nilOrbitProdInlEquiv (F := F) (A₂ := CliffordAlgebra d.QV) _ _ O
  set O_Gy := nilOrbitCongrOfConj hconj.1 hconj.2 O_inl
  have hJ_pair := d.exists_isOrbitMeasure_isJHat_lieTxTracelessPair hx ψ hxss y' t₁ t₂ hy'ss hf₁
    hf₂ ht₁ss ht₂ss hcent (hI.nilOrbitEquiv (O_Gy, HypVAux.zeroOrbit _ _))
  obtain ⟨-, -, S₁, hS₁, S₂, hS₂, -, -, -, -, hS₁r, hS₂r, -⟩ :=
    d.exists_isRegularSS_centProd_factors hx hxss y' t₁ t₂ hy'ss hf₁ hf₂ ht₁ss ht₂ss hcent
  have hS1m : ((S₁, 0) : d.ambient) ∈ d.lieTxTracelessFst x t₁ :=
    (LieSubalgebra.mem_map _ _ _).mpr ⟨S₁, hS₁, rfl⟩
  have hS2m : ((0, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) : d.ambient) ∈
      d.lieTxTracelessSnd x t₂ :=
    (LieSubalgebra.mem_map _ _ _).mpr ⟨_, (LieSubalgebra.mem_map _ _ _).mpr ⟨S₂, hS₂, rfl⟩, rfl⟩
  have hV₂ : IsOpen {B : ↥(d.lieTxTracelessSnd x t₂) |
      IsRegularSS (d.lieTxTracelessPair x t₁ t₂) (hI.sumEquiv (⟨_, hS1m⟩, B) : d.ambient)} :=
    hopen.preimage (hI.sumHomeomorph.continuous.comp (Continuous.prodMk_right _))
  have hJ_Gy : (∃ μ, IsOrbitMeasure _ _ d.bilin ψ O_Gy μ) ∧ ∃ j, IsJHat _ _ d.bilin ψ O_Gy j :=
    ⟨hI.exists_isOrbitMeasure_left hJ_pair.1,
      hI.exists_isJHat_left (d.bilin_orth_centProd_inner t₁ t₂) d.bilin_lie_invariant hnd hsurj
        hopen hV₂ ⟨⟨_, hS2m⟩, by
          change IsRegularSS _ (hI.sumEquiv (⟨_, hS1m⟩, ⟨_, hS2m⟩) : d.ambient)
          rw [hI.coe_sumEquiv_apply]; exact hI.isRegularSS_add hS1m hS2m hS₁r hS₂r⟩
        (fun B hB => ((hI.isRegularSS_sumEquiv_iff (d.isSS_centProd_inner t₁ t₂) _).mp hB).2)
        hJ_pair.1 hJ_pair.2⟩
  -- Step 2: pull back across `nilOrbitCongrOfConj` and `CentralizerIso.prodInl`
  dsimp only [O_Gy] at hJ_Gy
  rw [isOrbitMeasure_nilOrbitCongrOfConj, isJHat_nilOrbitCongrOfConj] at hJ_Gy
  have hH₁ : ∀ g ∈ grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ),
      ∀ Y ∈ lieCentralizer (d.lieTxTraceless x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
      (g : CliffordAlgebra d.QW) * Y * ((g⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
        lieCentralizer (d.lieTxTraceless x)
          (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    fun _ hg _ hY =>
      conj_mem_lieCentralizer
        (fun _ hk _ hW => d.conj_mem_lieTxTraceless_of_mem_txAmb hk hW) hg hY
  let ι := CentralizerIso.prodInl (F := F)
    (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
    (lieCentralizer (d.lieTxTraceless x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (cliffTraceBilin d.QW) (cliffTraceBilin d.QV)
  change (∃ μ, IsOrbitMeasure _ _ d.bilin ψ
      (nilOrbitProdInlEquiv (F := F) (A₂ := CliffordAlgebra d.QV) _ _ O) μ) ∧
    ∃ j, IsJHat _ _ d.bilin ψ
      (nilOrbitProdInlEquiv (F := F) (A₂ := CliffordAlgebra d.QV) _ _ O) j at hJ_Gy
  rw [d.bilin_eq_prodBilin, nilOrbitProdInlEquiv_eq _ _ hH₁ (cliffTraceBilin d.QW)
    (cliffTraceBilin d.QV) O, exists_isOrbitMeasure_nilOrbitCongr_iff] at hJ_Gy
  have hu₁ : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer (grpCentralizer (d.txAmb x)
        ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)) 1)
      (lieCentralizer (lieCentralizer (d.lieTxTraceless x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (1 : _))
      (cliffTraceBilin d.QW) ψ O' μ →
    IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O' ν → μ = ν := by
    rw [grpCentralizer_one, lieCentralizer_one]
    exact fun O' μ ν hμ hν =>
      d.isOrbitMeasure_unique_lieTxTraceless_grpCentralizer (x := x) ψ _ O' μ ν hμ hν
  have h1 :=
    (ι.exists_isOrbitMeasure_isJHat_iff hH₁ ψ (ι.isOrbitMeasure_unique hH₁ ψ hu₁) _).mp hJ_Gy
  exact (exists_isOrbitMeasure_nilOrbitCongr_iff (grpCentralizer_one _).symm
    (lieCentralizer_one _).symm (cliffTraceBilin d.QW) ψ O).mp h1

/-- Existence of orbit measures and `ĵ` on `((T_x)_{t₂}, 𝔰_{x, t₂})`. -/
private theorem exists_isOrbitMeasure_isJHat_lieTxTraceless_snd (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hy'ss : IsSS F ((y' : (d').ambientˣ) : (d').ambient))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    (O : NilOrbit (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTxTraceless x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))) :
    (∃ μ, IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O μ) ∧
      ∃ j, IsJHat _ _ (cliffTraceBilin d.QW) ψ O j := by
  -- Step 1: descend existence on `𝔪₁₂` to the right summand `0 × map j 𝔰_{x, t₂}`
  have hyss := d.isSS_centProd hx y' t₁ t₂ hy'ss ht₁ss ht₂ss
  have hO := d.isIdealSum_centProd_outer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hI := d.isIdealSum_centProd_inner hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hnd := hO.restrictForm_nondegenerate_right (d.bilin_orth_centProd_outer hx y' t₁ t₂)
    (restrictForm_lieCentralizer_nondegenerate d (d.centProd hx (y', (t₁, t₂))) hyss)
  have hsurj : ∀ X : ↥(d.lieTxTracelessPair x t₁ t₂),
      ∀ C : Submodule F ↥(d.lieTxTracelessPair x t₁ t₂),
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(d.lieTxTracelessPair x t₁ t₂) X)) →
      ∀ U ∈ 𝓝 (0 : d.ambient), ∀ᶠ k : ↥(grpCentralizer d.G
        ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) in 𝓝 1,
      ∃ Y : ↥C, ((Y : ↥(d.lieTxTracelessPair x t₁ t₂)) : d.ambient) ∈ U ∧
        ((k : d.ambientˣ) : d.ambient) * (X : d.ambient) * (((k : d.ambientˣ)⁻¹ : d.ambientˣ) :
          d.ambient) = orbitMap F (X : d.ambient)
          ((Y : ↥(d.lieTxTracelessPair x t₁ t₂)) : d.ambient) :=
    fun X C hC U hU => eventually_conj_eq_orbitMap_of_commute_in hO.sum
      (fun Z hZ a ha => hO.commute₁₂ hZ ha) hO.le₂
      (eventually_conj_eq_orbitMap_lieCentralizer d (d.centProd hx (y', (t₁, t₂)))) X C hC hU
  have hopen := d.isOpen_setOf_isRegularSS_lieTxTracelessPair hx hxss y' t₁ t₂ hy'ss hf₁ hf₂ ht₁ss
    ht₂ss hcent
  set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  have hj_inj : Function.Injective j :=
    map_injective_of_injective _
      (injective_of_isNondeg (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg)
  have hconj := d.conj_centProd_txSnd_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  set O_j := nilOrbitMapEquiv j hj_inj _ _ O
  set O_inr : NilOrbit (((grpCentralizer (d.txAmb x)
        ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)).map (Units.map j.toMonoidHom)).map
        (inrUnitsHom (A₁ := CliffordAlgebra d.QW)))
      (d.lieTxTracelessSnd x t₂) :=
    nilOrbitProdInrEquiv (F := F) (A₁ := CliffordAlgebra d.QW) _ _ O_j
  set O_Gy := nilOrbitCongrOfConj hconj.1 hconj.2 O_inr
  have hJ_pair := d.exists_isOrbitMeasure_isJHat_lieTxTracelessPair hx ψ hxss y' t₁ t₂ hy'ss hf₁
    hf₂ ht₁ss ht₂ss hcent (hI.nilOrbitEquiv (HypVAux.zeroOrbit _ _, O_Gy))
  obtain ⟨-, -, S₁, hS₁, S₂, hS₂, -, -, -, -, hS₁r, hS₂r, -⟩ :=
    d.exists_isRegularSS_centProd_factors hx hxss y' t₁ t₂ hy'ss hf₁ hf₂ ht₁ss ht₂ss hcent
  have hS1m : ((S₁, 0) : d.ambient) ∈ d.lieTxTracelessFst x t₁ :=
    (LieSubalgebra.mem_map _ _ _).mpr ⟨S₁, hS₁, rfl⟩
  have hS2m : ((0, j S₂) : d.ambient) ∈ d.lieTxTracelessSnd x t₂ :=
    (LieSubalgebra.mem_map _ _ _).mpr ⟨_, (LieSubalgebra.mem_map _ _ _).mpr ⟨S₂, hS₂, rfl⟩, rfl⟩
  have hV₁ : IsOpen {A : ↥(d.lieTxTracelessFst x t₁) |
      IsRegularSS (d.lieTxTracelessPair x t₁ t₂) (hI.sumEquiv (A, ⟨_, hS2m⟩) : d.ambient)} :=
    hopen.preimage (hI.sumHomeomorph.continuous.comp (Continuous.prodMk_left _))
  have hJ_Gy : (∃ μ, IsOrbitMeasure _ _ d.bilin ψ O_Gy μ) ∧ ∃ j, IsJHat _ _ d.bilin ψ O_Gy j :=
    ⟨hI.exists_isOrbitMeasure_right hJ_pair.1,
      hI.exists_isJHat_right (d.bilin_orth_centProd_inner t₁ t₂) d.bilin_lie_invariant hnd hsurj
        hopen hV₁ ⟨⟨_, hS1m⟩, by
          change IsRegularSS _ (hI.sumEquiv (⟨_, hS1m⟩, ⟨_, hS2m⟩) : d.ambient)
          rw [hI.coe_sumEquiv_apply]; exact hI.isRegularSS_add hS1m hS2m hS₁r hS₂r⟩
        (fun A hA => ((hI.isRegularSS_sumEquiv_iff (d.isSS_centProd_inner t₁ t₂) _).mp hA).1)
        hJ_pair.1 hJ_pair.2⟩
  -- Step 2: pull back across `prodInr`, `map j`, and undo the `2^(2r+1)` trace-form scaling
  dsimp only [O_Gy] at hJ_Gy
  rw [isOrbitMeasure_nilOrbitCongrOfConj, isJHat_nilOrbitCongrOfConj] at hJ_Gy
  have hH₂ : ∀ g ∈ grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ),
      ∀ Y ∈ lieCentralizer (d.lieTxTraceless x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
      (g : CliffordAlgebra d.QW) * Y * ((g⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
        lieCentralizer (d.lieTxTraceless x)
          (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    fun _ hg _ hY =>
      conj_mem_lieCentralizer
        (fun _ hk _ hW => d.conj_mem_lieTxTraceless_of_mem_txAmb hk hW) hg hY
  have hH₂j := conj_mem_map_algHom j _ _ hH₂
  set cV : F := (2 : F) ^ (2 * d.r + 1)
  have hcV0 : cV ≠ 0 := pow_ne_zero _ two_ne_zero
  let ιj := CentralizerIso.ofAlgHom j hj_inj
    (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
    (lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (cV • cliffTraceBilin d.QW) (cliffTraceBilin d.QV)
    (fun X Y => d.cliffTraceBilin_map_inl X Y)
  let ιr := CentralizerIso.prodInr (F := F)
    ((grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)).map
      (Units.map j.toMonoidHom))
    ((lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)).map j.toLieHom)
    (cliffTraceBilin d.QW) (cliffTraceBilin d.QV)
  have hu_smul : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer (grpCentralizer (d.txAmb x)
        ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)) 1)
      (lieCentralizer (lieCentralizer (d.lieTxTraceless x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (1 : _))
      (cV • cliffTraceBilin d.QW) ψ O' μ →
    IsOrbitMeasure _ _ (cV • cliffTraceBilin d.QW) ψ O' ν → μ = ν := by
    rw [grpCentralizer_one, lieCentralizer_one]
    exact fun O' μ ν hμ hν => isOrbitMeasure_unique_smul_of_conj ψ hcV0 hH₂ O'
      (fun μ ν => d.isOrbitMeasure_unique_lieTxTraceless_grpCentralizer (x := x) ψ _ O' μ ν)
      μ ν hμ hν
  have hu_j := ιj.isOrbitMeasure_unique hH₂ ψ hu_smul
  have hu_r := ιr.isOrbitMeasure_unique hH₂j ψ hu_j
  change (∃ μ, IsOrbitMeasure _ _ d.bilin ψ
      (nilOrbitProdInrEquiv (F := F) (A₁ := CliffordAlgebra d.QW) _ _ O_j) μ) ∧
    ∃ j', IsJHat _ _ d.bilin ψ
      (nilOrbitProdInrEquiv (F := F) (A₁ := CliffordAlgebra d.QW) _ _ O_j) j' at hJ_Gy
  rw [d.bilin_eq_prodBilin, nilOrbitProdInrEquiv_eq _ _ hH₂j (cliffTraceBilin d.QW)
    (cliffTraceBilin d.QV) O_j, exists_isOrbitMeasure_nilOrbitCongr_iff] at hJ_Gy
  have hJ_j := (ιr.exists_isOrbitMeasure_isJHat_iff hH₂j ψ hu_r _).mp hJ_Gy
  have hJ_j' := (exists_isOrbitMeasure_nilOrbitCongr_iff (grpCentralizer_one _).symm
    (lieCentralizer_one _).symm (cliffTraceBilin d.QV) ψ O_j).mp hJ_j
  dsimp only [O_j] at hJ_j'
  rw [nilOrbitMapEquiv_eq j hj_inj _ _ hH₂ (b := cV • cliffTraceBilin d.QW)
    (b' := cliffTraceBilin d.QV) (fun X Y => d.cliffTraceBilin_map_inl X Y) O,
    exists_isOrbitMeasure_nilOrbitCongr_iff] at hJ_j'
  have hJ_c := (ιj.exists_isOrbitMeasure_isJHat_iff hH₂ ψ hu_j _).mp hJ_j'
  have hJ_c' := (exists_isOrbitMeasure_nilOrbitCongr_iff (grpCentralizer_one _).symm
    (lieCentralizer_one _).symm (cV • cliffTraceBilin d.QW) ψ O).mp hJ_c
  have hnd_s : (restrictForm (lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (cV • cliffTraceBilin d.QW)).Nondegenerate := by
    have hnd0 := d.restrictForm_cliffTraceBilin_lieTxTraceless_cent_nondegenerate hxss t₂ ht₂ss
    refine ⟨fun a ha => hnd0.1 a fun b => (mul_eq_zero.mp (ha b)).resolve_left hcV0,
      fun b hb => hnd0.2 b fun a => (mul_eq_zero.mp (hb a)).resolve_left hcV0⟩
  have hback := exists_isOrbitMeasure_isJHat_smul ψ (inv_ne_zero hcV0) hH₂ hnd_s O
    (fun μ ν => isOrbitMeasure_unique_smul_of_conj ψ hcV0 hH₂ O
      (fun μ ν => d.isOrbitMeasure_unique_lieTxTraceless_grpCentralizer (x := x) ψ _ O μ ν) μ ν)
    hJ_c'
  rwa [smul_smul, inv_mul_cancel₀ hcV0, one_smul] at hback

/-- **Orbit measures and `ĵ` exist on `((T_x)_{t₁}, 𝔱_{x, t₁})`** at any semisimple
`y = centProd (y', t₁, t₂)` with `W'_{tᵢ} = W'_x` and `G_y ⊆ G_x` (`IsIdealSum.exists_isJHat_right`
and `exists_isJHat_left` on the nested ideal sums, transported via `CentralizerIso.prodInl` and
lifted from `𝔰_{x, t₁}` to `𝔱_{x, t₁} = F · 1 ⊕ 𝔰_{x, t₁}` by `JHatCentral`). -/
theorem exists_isOrbitMeasure_isJHat_lieTx_grpCentralizer (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hy'ss : IsSS F ((y' : (d').ambientˣ) : (d').ambient))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    (O : NilOrbit (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTx x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))) :
    (∃ μ, IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O μ) ∧
      ∃ j, IsJHat _ _ (cliffTraceBilin d.QW) ψ O j := by
  -- Step 1: restrict the orbit `O` to `𝔰_{x, t₁}` and pull existence from factor 1
  let t : (CliffordAlgebra d.QW)ˣ := ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)
  set O' := (d.nilOrbitEquivLieTxTraceless (x := x) (t : CliffordAlgebra d.QW)
    (grpCentralizer (d.txAmb x) t)).symm O
  have hOO' : (Subtype.val '' nilOrbitSet O : Set (CliffordAlgebra d.QW)) =
      Subtype.val '' nilOrbitSet O' := by
    rw [← d.image_val_nilOrbitSet_nilOrbitEquivLieTxTraceless (x := x) (t : CliffordAlgebra d.QW)
      (grpCentralizer (d.txAmb x) t) O', Equiv.apply_symm_apply]
  obtain ⟨⟨μ', hμ'⟩, ⟨j', hj'⟩⟩ :=
    d.exists_isOrbitMeasure_isJHat_lieTxTraceless_fst hx ψ hxss y' t₁ t₂ hy'ss hf₁ hf₂ ht₁ss ht₂ss
      hcent O'
  have hle : lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW) ≤
      lieCentralizer (d.lieTx x) (t : CliffordAlgebra d.QW) :=
    fun _ h => mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp h).1.1, (mem_lieCentralizer.mp h).2⟩
  have hcen : ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)}, ∀ a : CliffordAlgebra d.QW,
      Commute Z a := fun Z hZ a => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    change (c • (1 : CliffordAlgebra d.QW)) * a = a * (c • 1); simp
  have horth : ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)},
      ∀ Y ∈ lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW),
        cliffTraceBilin d.QW Z Y = 0 :=
    fun Z hZ _ hY => cliffTraceBilin_span_one_soSub d.QW hZ (mem_lieCentralizer.mp hY).1.2
  have hssz : ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)}, IsSS F Z := fun Z hZ => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    rw [← Algebra.algebraMap_eq_smul_one]; exact isSS_algebraMap c
  -- Step 2: lift `IsOrbitMeasure` and `IsJHat` from `𝔰_{x, t₁}` to `𝔱_{x, t₁} = F · 1 ⊕ 𝔰_{x, t₁}`
  have hG𝔪 : ∀ g ∈ grpCentralizer (d.txAmb x) t,
      ∀ Y ∈ lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW),
        (g : CliffordAlgebra d.QW) * Y * ((g⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
          lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW) :=
    fun _ hg _ hY =>
      conj_mem_lieCentralizer
        (fun _ hk _ hW => d.conj_mem_lieTxTraceless_of_mem_txAmb hk hW) hg hY
  have hμ := isOrbitMeasure_map_of_central ψ
    (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent (x := x) (t : CliffordAlgebra d.QW))
    (d.disjoint_span_one_lieTxTraceless_cent (x := x) (t : CliffordAlgebra d.QW))
    hcen horth hG𝔪 hle hOO' hμ'
  have hμ_eq : orbitMeasure (grpCentralizer (d.txAmb x) t)
      (lieCentralizer (d.lieTx x) (t : CliffordAlgebra d.QW)) (cliffTraceBilin d.QW) ψ O =
      (orbitMeasure (grpCentralizer (d.txAmb x) t)
        (lieCentralizer (d.lieTxTraceless x) (t : CliffordAlgebra d.QW))
        (cliffTraceBilin d.QW) ψ O').map fun m => ⟨m, hle m.property⟩ := by
    have hμ'spec : IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O'
        (orbitMeasure _ _ (cliffTraceBilin d.QW) ψ O') := by
      have hex : ∃ μ, IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O' μ := ⟨μ', hμ'⟩
      unfold orbitMeasure; rw [dite_eq_left hex]; exact hex.choose_spec
    have hmap := isOrbitMeasure_map_of_central ψ
      (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent (x := x) (t : CliffordAlgebra d.QW))
      (d.disjoint_span_one_lieTxTraceless_cent (x := x) (t : CliffordAlgebra d.QW))
      hcen horth hG𝔪 hle hOO' hμ'spec
    have hex : ∃ μ, IsOrbitMeasure _ _ (cliffTraceBilin d.QW) ψ O μ := ⟨_, hmap⟩
    refine d.isOrbitMeasure_unique_lieTx_grpCentralizer (x := x) ψ t O _ _ ?_ hmap
    unfold orbitMeasure; rw [dite_eq_left hex]; exact hex.choose_spec
  obtain ⟨Φs, hΦs⟩ := exists_linearEquiv_prod_of_isCompl
    (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent (x := x) (t : CliffordAlgebra d.QW))
    (d.disjoint_span_one_lieTxTraceless_cent (x := x) (t : CliffordAlgebra d.QW))
  exact ⟨⟨_, hμ⟩, ⟨_, isJHat_comp_of_central ψ hle horth hcen hssz
    (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t₁ ht₁ss)
    (d.restrictForm_cliffTraceBilin_lieTxTraceless_cent_nondegenerate hxss t₁ ht₁ss)
    Φs hΦs hμ_eq hj'⟩⟩

/-! ## 4. Nilpotent orbit bijection and product formula for `ĵ` at `y = centProd (y', t₁, t₂)` -/

/-- Factor-0 orbit bijection `Nil(G'_{y'}, 𝔤'_{y'}) ≃ Nil(G_y, Φ(𝔤'_{y'}))`. -/
private def nilOrbitCentProdFst
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    NilOrbit (grpCentralizer (d').G (y' : (d').ambientˣ))
        (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) ≃
      NilOrbit (grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ))
        (d.lieMapFixAmb hx y') :=
  let h := d.conj_centProd_fixAmb_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  let e₁ : NilOrbit (grpCentralizer (d').G (y' : (d').ambientˣ))
        (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) ≃
      NilOrbit ((grpCentralizer (d').G (y' : (d').ambientˣ)).map (Units.map (Φ).toMonoidHom))
        (d.lieMapFixAmb hx y') :=
    nilOrbitMapEquiv Φ (d.fixAmb_injective hx)
      (grpCentralizer (d').G (y' : (d').ambientˣ))
      (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient))
  e₁.trans (nilOrbitCongrOfConj h.1 h.2)

/-- Factor-1 orbit bijection `Nil((T_x)_{t₁}, 𝔱_{x, t₁}) ≃ Nil(G_y, 𝔰_{x, t₁} × 0)`. -/
private def nilOrbitCentProdTxFst
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    NilOrbit (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
        (lieCentralizer (d.lieTx x)
          (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ≃
      NilOrbit (grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ))
        (d.lieTxTracelessFst x t₁) :=
  let h := d.conj_centProd_txFst_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  let e₁ := (d.nilOrbitEquivLieTxTraceless (x := x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
      (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))).symm
  let e₂ : NilOrbit (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
        (lieCentralizer (d.lieTxTraceless x)
          (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ≃
      NilOrbit ((grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)).map
          (inlUnitsHom (A₂ := CliffordAlgebra d.QV)))
        (d.lieTxTracelessFst x t₁) :=
    nilOrbitProdInlEquiv (F := F) (A₂ := CliffordAlgebra d.QV)
      (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTxTraceless x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
  (e₁.trans e₂).trans (nilOrbitCongrOfConj h.1 h.2)

/-- Central unit `2^(2r+1)` in `C(W)ˣ` compensating for the `V`-trace scaling in factor 2. -/
private def cVUnit : (CliffordAlgebra d.QW)ˣ :=
  Units.map (algebraMap F (CliffordAlgebra d.QW)).toMonoidHom
    (Units.mk0 ((2 : F) ^ (2 * d.r + 1)) (pow_ne_zero _ two_ne_zero))

omit [IsUltrametricDist F] in
private theorem cVUnit_central (a : CliffordAlgebra d.QW) :
    ((d.cVUnit : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * a =
      a * ((d.cVUnit : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
  Algebra.commutes _ a

omit [IsUltrametricDist F] in
private theorem cVUnit_mul_mem {𝔤 : LieSubalgebra F (CliffordAlgebra d.QW)}
    {Y : CliffordAlgebra d.QW} (hY : Y ∈ 𝔤) :
    ((d.cVUnit : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y ∈ 𝔤 := by
  change algebraMap F _ _ * Y ∈ 𝔤
  rw [← Algebra.smul_def]; exact 𝔤.smul_mem _ hY

omit [IsUltrametricDist F] in
private theorem cVUnit_inv_mul_mem {𝔤 : LieSubalgebra F (CliffordAlgebra d.QW)}
    {Y : CliffordAlgebra d.QW} (hY : Y ∈ 𝔤) :
    (((d.cVUnit⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) * Y ∈ 𝔤 := by
  change algebraMap F _ _ * Y ∈ 𝔤
  rw [← Algebra.smul_def]; exact 𝔤.smul_mem _ hY

/-- Factor-2 orbit bijection `Nil((T_x)_{t₂}, 𝔱_{x, t₂}) ≃ Nil(G_y, 0 × j(𝔰_{x, t₂}))`,
incorporating `(nilScaleEquiv (2^(2r+1))).symm`. -/
private def nilOrbitCentProdTxSnd
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    NilOrbit (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
        (lieCentralizer (d.lieTx x)
          (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ≃
      NilOrbit (grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ))
        (d.lieTxTracelessSnd x t₂) :=
  let j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  let hj_inj : Function.Injective j :=
    map_injective_of_injective _
      (injective_of_isNondeg (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg)
  let H₂ := grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)
  let 𝔫₂ := lieCentralizer (d.lieTxTraceless x)
    (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
  let h := d.conj_centProd_txSnd_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  let e₁ := (d.nilOrbitEquivLieTxTraceless (x := x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) H₂).symm
  let e₂ := (nilScaleEquiv (G := H₂) (𝔤 := 𝔫₂) d.cVUnit d.cVUnit_central
      (fun _ h => d.cVUnit_mul_mem h) (fun _ h => d.cVUnit_inv_mul_mem h)).symm
  let e₃ := nilOrbitMapEquiv j hj_inj H₂ 𝔫₂
  let e₄ : NilOrbit (H₂.map (Units.map j.toMonoidHom)) (𝔫₂.map j.toLieHom) ≃
      NilOrbit ((H₂.map (Units.map j.toMonoidHom)).map (inrUnitsHom (A₁ := CliffordAlgebra d.QW)))
        (d.lieTxTracelessSnd x t₂) :=
    nilOrbitProdInrEquiv (F := F) (A₁ := CliffordAlgebra d.QW)
      (H₂.map (Units.map j.toMonoidHom)) (𝔫₂.map j.toLieHom)
  (((e₁.trans e₂).trans e₃).trans e₄).trans (nilOrbitCongrOfConj h.1 h.2)

/-- **Nilpotent orbit bijection at `y = centProd (y', t₁, t₂)`**:
`Nil(G'_{y'}, 𝔤'_{y'}) × Nil((T_x)_{t₁}, 𝔱_{x, t₁}) × Nil((T_x)_{t₂}, 𝔱_{x, t₂}) ≃ Nil(G_y, 𝔤_y)`.
The third factor incorporates `(nilScaleEquiv (2^(2r+1))).symm` to compensate for the factor
`2^(2r+1)` in `cliffTraceBilin d.QV (map j X) (map j Y) = 2^(2r+1) cliffTraceBilin d.QW X Y`, so
that `jHat_centProd_product` holds directly for `cliffTraceBilin d.QW` on both `T_x` factors. -/
def nilOrbitCentProd
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    NilOrbit (grpCentralizer (d').G (y' : (d').ambientˣ))
        (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) ×
      (NilOrbit (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
          (lieCentralizer (d.lieTx x)
            (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ×
        NilOrbit (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
          (lieCentralizer (d.lieTx x)
            (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))) ≃
      NilOrbit (grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) :=
  ((d.nilOrbitCentProdFst hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent).prodCongr
    (((d.nilOrbitCentProdTxFst hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent).prodCongr
      (d.nilOrbitCentProdTxSnd hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent)).trans
      (d.isIdealSum_centProd_inner hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent).nilOrbitEquiv)).trans
    (d.isIdealSum_centProd_outer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent).nilOrbitEquiv

/-- `nilOrbitCentProd` preserves regular nilpotent orbits. -/
theorem nilOrbitCentProd_mem_nilReg_iff
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    (O' : NilOrbit (grpCentralizer (d').G (y' : (d').ambientˣ))
      (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)))
    (O₁ : NilOrbit (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTx x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)))
    (O₂ : NilOrbit (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTx x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))) :
    d.nilOrbitCentProd hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent (O', (O₁, O₂)) ∈ NilReg _ _ ↔
      O' ∈ NilReg _ _ ∧ O₁ ∈ NilReg _ _ ∧ O₂ ∈ NilReg _ _ := by
  have hO := d.isIdealSum_centProd_outer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hI := d.isIdealSum_centProd_inner hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  change hO.nilOrbitEquiv (d.nilOrbitCentProdFst hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent O',
    hI.nilOrbitEquiv (d.nilOrbitCentProdTxFst hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent O₁,
      d.nilOrbitCentProdTxSnd hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent O₂)) ∈ NilReg _ _ ↔ _
  rw [hO.nilOrbitEquiv_mem_nilReg_iff, hI.nilOrbitEquiv_mem_nilReg_iff]
  have hcen_tx : ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)}, ∀ a : CliffordAlgebra d.QW,
      Commute Z a := fun Z hZ a => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    change (c • (1 : CliffordAlgebra d.QW)) * a = a * (c • 1); simp
  have hconj_s : ∀ (t : ↥(d.torusOf x)),
      ∀ g ∈ grpCentralizer (d.txAmb x) ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ),
      ∀ Y ∈ lieCentralizer (d.lieTxTraceless x)
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
      (g : CliffordAlgebra d.QW) * Y * ((g⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
        lieCentralizer (d.lieTxTraceless x)
          (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    fun _ _ hg _ hY =>
      conj_mem_lieCentralizer
        (fun _ hk _ hW => d.conj_mem_lieTxTraceless_of_mem_txAmb hk hW) hg hY
  have hconj_t : ∀ (t : ↥(d.torusOf x)),
      ∀ g ∈ grpCentralizer (d.txAmb x) ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ),
      ∀ Y ∈ lieCentralizer (d.lieTx x)
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
      (g : CliffordAlgebra d.QW) * Y * ((g⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
        lieCentralizer (d.lieTx x)
          (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    fun _ _ hg _ hY => conj_mem_lieCentralizer
      (fun _ hk _ hW => d.conj_mem_lieTx_of_mem_txAmb hk hW) hg hY
  have hconj_inl : ∀ (t : ↥(d.torusOf x)),
      ∀ g ∈ (grpCentralizer (d.txAmb x) ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)).map
        (inlUnitsHom (A₂ := CliffordAlgebra d.QV)),
      ∀ Y ∈ d.lieTxTracelessFst x t,
      (g : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈ d.lieTxTracelessFst x t := by
    rintro t _ ⟨g, hg, rfl⟩ _ hY
    obtain ⟨S, hS, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hY
    refine (LieSubalgebra.mem_map _ _ _).mpr ⟨_, hconj_s t g hg S hS, ?_⟩
    refine Prod.ext ?_ (by simp)
    simp only [Prod.fst_mul, coe_inlUnitsHom, coe_inlUnitsHom_inv]; rfl
  refine and_congr ?_ (and_congr ?_ ?_)
  · -- Factor 0
    have hH0 : ∀ g ∈ grpCentralizer (d').G (y' : (d').ambientˣ),
        ∀ Y ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient),
        (g : (d').ambient) * Y * ((g⁻¹ : (d').ambientˣ) : (d').ambient) ∈
          lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient) :=
      fun _ hg _ hY => conj_mem_lieCentralizer (fun k hk W hW => (d').conj_mem_lie ⟨k, hk⟩ hW) hg hY
    have h0 := d.conj_centProd_fixAmb_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
    exact (nilOrbitCongrOfConj_mem_nilReg_iff h0.1 h0.2 (conj_mem_map_algHom Φ _ _ hH0)
        (nilOrbitMapEquiv Φ (d.fixAmb_injective hx) _ _ O')).trans
      (nilOrbitMapEquiv_mem_nilReg_iff Φ (d.fixAmb_injective hx) _ _ hH0 O')
  · -- Factor 1
    have h1 := d.conj_centProd_txFst_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
    refine (nilOrbitCongrOfConj_mem_nilReg_iff h1.1 h1.2 (hconj_inl t₁) _).trans ?_
    change nilOrbitProdInlEquiv (F := F) (A₂ := CliffordAlgebra d.QV) _ _
        ((d.nilOrbitEquivLieTxTraceless (x := x) _ _).symm O₁) ∈ NilReg _ _ ↔ _
    rw [nilOrbitProdInlEquiv_eq _ _ (hconj_s t₁) (cliffTraceBilin d.QW) (cliffTraceBilin d.QV)]
    refine (nilOrbitCongr_mem_nilReg_iff _ _ _).trans
      (((CentralizerIso.prodInl (F := F) _ _ (cliffTraceBilin d.QW)
        (cliffTraceBilin d.QV)).nilOrbitEquiv_mem_nilReg_iff (hconj_s t₁) (hconj_inl t₁) _).trans
        ((nilOrbitCongr_mem_nilReg_iff _ _ _).trans ?_))
    rw [← nilOrbitEquiv_mem_nilReg_iff
      (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent (x := x) _)
      (d.disjoint_span_one_lieTxTraceless_cent (x := x) _) hcen_tx (hconj_s t₁) (hconj_t t₁)
      (d.nilOrbitEquivLieTxTraceless (x := x) _ _)
      (d.image_val_nilOrbitSet_nilOrbitEquivLieTxTraceless (x := x) _ _)]
    simp only [Equiv.apply_symm_apply]
  · -- Factor 2
    set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
    have hj_inj : Function.Injective j :=
      map_injective_of_injective _
        (injective_of_isNondeg (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg)
    have hH2j := conj_mem_map_algHom j _ _ (hconj_s t₂)
    have hconj_inr : ∀ g ∈ ((grpCentralizer (d.txAmb x)
          ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)).map (Units.map j.toMonoidHom)).map
          (inrUnitsHom (A₁ := CliffordAlgebra d.QW)),
        ∀ Y ∈ d.lieTxTracelessSnd x t₂,
        (g : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈ d.lieTxTracelessSnd x t₂ := by
      rintro _ ⟨g, hg, rfl⟩ _ hY
      obtain ⟨W, hW, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hY
      refine (LieSubalgebra.mem_map _ _ _).mpr ⟨_, hH2j g hg W hW, ?_⟩
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_mul, coe_inrUnitsHom, coe_inrUnitsHom_inv]; rfl
    have h2 := d.conj_centProd_txSnd_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
    refine (nilOrbitCongrOfConj_mem_nilReg_iff h2.1 h2.2 hconj_inr _).trans ?_
    change nilOrbitProdInrEquiv (F := F) (A₁ := CliffordAlgebra d.QW) _ _
        (nilOrbitMapEquiv j hj_inj _ _
          ((nilScaleEquiv d.cVUnit d.cVUnit_central (fun _ h => d.cVUnit_mul_mem h)
            (fun _ h => d.cVUnit_inv_mul_mem h)).symm
            ((d.nilOrbitEquivLieTxTraceless (x := x) _ _).symm O₂))) ∈ NilReg _ _ ↔ _
    rw [nilOrbitProdInrEquiv_eq _ _ hH2j (cliffTraceBilin d.QW) (cliffTraceBilin d.QV)]
    refine (nilOrbitCongr_mem_nilReg_iff _ _ _).trans
      (((CentralizerIso.prodInr (F := F) _ _ (cliffTraceBilin d.QW)
        (cliffTraceBilin d.QV)).nilOrbitEquiv_mem_nilReg_iff hH2j hconj_inr _).trans
        ((nilOrbitCongr_mem_nilReg_iff _ _ _).trans
          ((nilOrbitMapEquiv_mem_nilReg_iff j hj_inj _ _ (hconj_s t₂) _).trans ?_)))
    change nilScale ((d.cVUnit⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
        (inv_mul_eq_mul_inv_of_central d.cVUnit_central) (fun _ h => d.cVUnit_inv_mul_mem h)
        ((d.nilOrbitEquivLieTxTraceless (x := x) _ _).symm O₂) ∈
      NilReg _ _ ↔ _
    rw [nilScale_mem_nilReg_iff d.cVUnit⁻¹ (inv_mul_eq_mul_inv_of_central d.cVUnit_central)
      (fun _ h => d.cVUnit_inv_mul_mem h) (hconj_s t₂),
      ← nilOrbitEquiv_mem_nilReg_iff
        (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent (x := x) _)
        (d.disjoint_span_one_lieTxTraceless_cent (x := x) _) hcen_tx (hconj_s t₂) (hconj_t t₂)
        (d.nilOrbitEquivLieTxTraceless (x := x) _ _)
        (d.image_val_nilOrbitSet_nilOrbitEquivLieTxTraceless (x := x) _ _)]
    simp only [Equiv.apply_symm_apply]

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
        (lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient)) d₀.bilin ψ O' Y' := by
  set rpair : d₀.ambient := (algebraMap F _ r₁, algebraMap F _ r₂)
  have hrpair : rpair ∈ lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient) :=
    mem_lieCentralizer.mpr ⟨⟨by
        change algebraMap F _ r₁ ∈ gspin d₀.QW
        rw [Algebra.algebraMap_eq_smul_one]
        exact (gspin d₀.QW).smul_mem r₁ (one_mem_gspin d₀.QW),
      by
        change algebraMap F _ r₂ ∈ gspin d₀.QV
        rw [Algebra.algebraMap_eq_smul_one]
        exact (gspin d₀.QV).smul_mem r₂ (one_mem_gspin d₀.QV)⟩,
      (d₀.commute_scalar r₁ r₂ _).symm.eq⟩
  have hreg_shift : ∀ Z : ↥(lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient)),
      IsRegularSS (lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient))
          ((Z : d₀.ambient) + rpair) ↔
        IsRegularSS (lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient))
          (Z : d₀.ambient) := fun Z => by
    have hce : lieCentralizer (lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient))
        ((Z : d₀.ambient) + rpair) =
        lieCentralizer (lieCentralizer d₀.lie ((y' : d₀.ambientˣ) : d₀.ambient))
          (Z : d₀.ambient) := by
      ext W
      simp only [mem_lieCentralizer, rpair, add_mul, mul_add,
        (d₀.commute_scalar r₁ r₂ W).eq, add_left_inj]
    refine and_congr ⟨fun h => ?_, fun h => isSS_add_of_commute
        (d₀.commute_scalar r₁ r₂ _).symm h
        (isSS_prod (isSS_algebraMap r₁) (isSS_algebraMap r₂))⟩ (by rw [hce])
    have h' : (Z : d₀.ambient) =
        ((Z : d₀.ambient) + rpair) + (algebraMap F _ (-r₁), algebraMap F _ (-r₂)) := by
      ext <;> simp [rpair, map_neg]
    rw [h']
    exact isSS_add_of_commute (d₀.commute_scalar (-r₁) (-r₂) _).symm h
      (isSS_prod (isSS_algebraMap (-r₁)) (isSS_algebraMap (-r₂)))
  exact jHat_add_eq_of_nondegenerate (b := d₀.bilin) (ψ := ψ) O'
    (restrictForm_lieCentralizer_nondegenerate d₀ y' hy'ss) ⟨rpair, hrpair⟩
    (fun N hN => bilin_eq_zero_of_commute_of_isNilpotent d₀
      (d₀.commute_scalar r₁ r₂ (N : d₀.ambient)) hN)
    hreg_shift (isOpen_setOf_isRegularSS_lieCentralizer d₀ y' hy'ss) le_rfl (X := ⟨Y', hY'⟩) hY'r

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

/-- Factor-0 evaluation in `jHat_centProd_product`: `ĵ` on `Φ(𝔤'_{y'})` at `Φ(Y' + (r₁, r₂))`
equals `ĵ` on `𝔤'_{y'}` at `Y'`. -/
private theorem jHat_centProd_factor0 (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hy'ss : IsSS F ((y' : (d').ambientˣ) : (d').ambient))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    (O' : NilOrbit (grpCentralizer (d').G (y' : (d').ambientˣ))
      (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)))
    {Y' : (d').ambient}
    (hY' : Y' ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient))
    (hY'r : IsRegularSS (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) Y')
    (r₁ r₂ : F) :
    let rpair : (d').ambient := (algebraMap F _ r₁, algebraMap F _ r₂)
    jHat (grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ))
        (d.lieMapFixAmb hx y') d.bilin ψ
        (d.nilOrbitCentProdFst hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent O') (Φ (Y' + rpair)) =
      jHat (grpCentralizer (d').G (y' : (d').ambientˣ))
        (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) (d').bilin ψ O' Y' := by
  intro rpair
  have hrpair : rpair ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient) :=
    mem_lieCentralizer.mpr ⟨⟨by
        change algebraMap F _ r₁ ∈ gspin (d').QW
        rw [Algebra.algebraMap_eq_smul_one]
        exact (gspin (d').QW).smul_mem r₁ (one_mem_gspin (d').QW),
      by
        change algebraMap F _ r₂ ∈ gspin (d').QV
        rw [Algebra.algebraMap_eq_smul_one]
        exact (gspin (d').QV).smul_mem r₂ (one_mem_gspin (d').QV)⟩,
      ((d').commute_scalar r₁ r₂ _).symm.eq⟩
  have hY'' : Y' + rpair ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient) :=
    add_mem hY' hrpair
  have hY''r : IsRegularSS (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient))
      (Y' + rpair) := by
    have hce : lieCentralizer (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient))
        (Y' + rpair) =
        lieCentralizer (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) Y' := by
      ext W
      simp only [mem_lieCentralizer, rpair, add_mul, mul_add,
        ((d').commute_scalar r₁ r₂ W).eq, add_left_inj]
    exact ⟨isSS_add_of_commute ((d').commute_scalar r₁ r₂ Y').symm hY'r.1
      (isSS_prod (isSS_algebraMap r₁) (isSS_algebraMap r₂)), by rw [hce]; exact hY'r.2⟩
  obtain ⟨k, hk⟩ := d.even_m_sub_fixDim hxss
  have h2k : (2 : F) ^ (d.m - d.fixDim x) = ((2 : F) ^ k) ^ 2 := by
    rw [hk, ← pow_mul, mul_two]
  have h0a := jHat_nilOrbitCongrOfConj
    (d.conj_centProd_fixAmb_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent).1
    (d.conj_centProd_fixAmb_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent).2 d.bilin ψ
    (nilOrbitMapEquiv Φ (d.fixAmb_injective hx) _ _ O') (Φ (Y' + rpair))
  have h0b := d.jHat_map_algHom_sq (d') Φ (d.fixAmb_injective hx) ψ y' hy'ss
    (pow_ne_zero k two_ne_zero) (fun X Y => by rw [d.bilin_fixAmb hx, h2k])
    (d.restrictForm_map_fixAmb_nondegenerate hx y' hy'ss) O' hY'' hY''r
  have h0c := jHat_add_scalar_eq (d') ψ y' hy'ss O' hY' hY'r r₁ r₂
  exact h0a.trans (h0b.trans h0c)

/-- Factor-1 evaluation in `jHat_centProd_product`: `ĵ` on `𝔰_{x, t₁} × 0` at `(S₁, 0)` equals
`ĵ` on `𝔱_{x, t₁}` at `r₁ · 1 + S₁`. -/
private theorem jHat_centProd_factor1 (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hy'ss : IsSS F ((y' : (d').ambientˣ) : (d').ambient))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    (O₁ : NilOrbit (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTx x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)))
    (r₁ : F) {S₁ : CliffordAlgebra d.QW}
    (hS₁m : S₁ ∈ lieCentralizer (d.lieTxTraceless x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hZ₁r : IsRegularSS (lieCentralizer (d.lieTx x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (r₁ • (1 : CliffordAlgebra d.QW) + S₁)) :
    jHat (grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ))
        (d.lieTxTracelessFst x t₁) d.bilin ψ
        (d.nilOrbitCentProdTxFst hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent O₁) (S₁, 0) =
      jHat (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
        (lieCentralizer (d.lieTx x)
          (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
        (cliffTraceBilin d.QW) ψ O₁ (r₁ • (1 : CliffordAlgebra d.QW) + S₁) := by
  -- Step 1: regularity, openness, and nondegeneracy on `𝔰_{x, t₁}` and `𝔰_{x, t₁} × 0`
  have hyss := d.isSS_centProd hx y' t₁ t₂ hy'ss ht₁ss ht₂ss
  have hO := d.isIdealSum_centProd_outer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hI := d.isIdealSum_centProd_inner hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hnd := restrictForm_lieCentralizer_nondegenerate d (d.centProd hx (y', (t₁, t₂))) hyss
  have hcen_tx : ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)}, ∀ a : CliffordAlgebra d.QW,
      Commute Z a := fun Z hZ a => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    change (c • (1 : CliffordAlgebra d.QW)) * a = a * (c • 1); simp
  have hssz_tx : ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)}, IsSS F Z := fun Z hZ => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    rw [← Algebra.algebraMap_eq_smul_one]; exact isSS_algebraMap c
  have hconj_s : ∀ g ∈ grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ),
      ∀ Y ∈ lieCentralizer (d.lieTxTraceless x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
      (g : CliffordAlgebra d.QW) * Y * ((g⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
        lieCentralizer (d.lieTxTraceless x)
          (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    fun _ hg _ hY =>
      conj_mem_lieCentralizer
        (fun _ hk _ hW => d.conj_mem_lieTxTraceless_of_mem_txAmb hk hW) hg hY
  set O₁' := (d.nilOrbitEquivLieTxTraceless (x := x) _ _).symm O₁
  -- Step 2: transport `ĵ` via `nilOrbitCongrOfConj`, `prodInl`, and `jHat_eq_of_central`
  have h1a := jHat_nilOrbitCongrOfConj
    (d.conj_centProd_txFst_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent).1
    (d.conj_centProd_txFst_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent).2 d.bilin ψ
    (nilOrbitProdInlEquiv (F := F) (A₂ := CliffordAlgebra d.QV) _ _ O₁') (S₁, 0)
  have hS₁r_s : IsRegularSS (lieCentralizer (d.lieTxTraceless x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) S₁ := by
    have hle : lieCentralizer (d.lieTxTraceless x)
          (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ≤
        lieCentralizer (d.lieTx x)
          (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
      fun _ h => mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp h).1.1, (mem_lieCentralizer.mp h).2⟩
    exact isRegularSS_of_central_add hle
      (hcen_tx _ (Submodule.smul_mem _ r₁ (Submodule.subset_span rfl)))
      (by rw [← neg_smul, ← Algebra.algebraMap_eq_smul_one]; exact isSS_algebraMap (-r₁)) hZ₁r
  have hopen1 := d.isOpen_setOf_isRegularSS_lieTx_grpCentralizer hx hxss y' t₁ t₂ hy'ss hf₁ hf₂
    ht₁ss ht₂ss hcent
  have hnd1 := d.restrictForm_cliffTraceBilin_lieTxTraceless_cent_nondegenerate hxss t₁ ht₁ss
  have hnd1_inl : (restrictForm (d.lieTxTracelessFst x t₁)
      (prodBilin (cliffTraceBilin d.QW) (cliffTraceBilin d.QV))).Nondegenerate := by
    rw [← d.bilin_eq_prodBilin]
    exact hI.restrictForm_nondegenerate_left (d.bilin_orth_centProd_inner t₁ t₂)
      (hO.restrictForm_nondegenerate_right (d.bilin_orth_centProd_outer hx y' t₁ t₂) hnd)
  have h1b : jHat _ (d.lieTxTracelessFst x t₁) d.bilin ψ
      (nilOrbitProdInlEquiv (F := F) (A₂ := CliffordAlgebra d.QV) _ _ O₁') (S₁, 0) =
      jHat _ (lieCentralizer (d.lieTxTraceless x) _) (cliffTraceBilin d.QW) ψ O₁' S₁ := by
    change jHat _ (LieSubalgebra.map (inlLieHom (F := F) (A₂ := CliffordAlgebra d.QV)) _) d.bilin ψ
      (nilOrbitProdInlEquiv (F := F) (A₂ := CliffordAlgebra d.QV) _ _ O₁') (S₁, 0) = _
    rw [d.bilin_eq_prodBilin, nilOrbitProdInlEquiv_eq _ _ hconj_s (cliffTraceBilin d.QW)
      (cliffTraceBilin d.QV) O₁']
    exact (CentralizerIso.prodInl (F := F) _ _ (cliffTraceBilin d.QW)
      (cliffTraceBilin d.QV)).jHat_map_of_eq_left hconj_s ψ
      (grpCentralizer_one _).symm (lieCentralizer_one _).symm (grpCentralizer_one _)
      (lieCentralizer_one _) hnd1_inl
      (d.isOpen_setOf_isRegularSS_lieTxTraceless_of_lieTx _ hopen1)
      (fun O μ ν hμ hν =>
        d.isOrbitMeasure_unique_lieTxTraceless_grpCentralizer (x := x) ψ _ O μ ν hμ hν)
      O₁' hS₁m hS₁r_s
  have hJ1 := d.exists_isOrbitMeasure_isJHat_lieTxTraceless_fst hx ψ hxss y' t₁ t₂ hy'ss hf₁ hf₂
    ht₁ss ht₂ss hcent O₁'
  have hOO1 : (Subtype.val '' nilOrbitSet O₁ : Set (CliffordAlgebra d.QW)) =
      Subtype.val '' nilOrbitSet O₁' := by
    rw [← d.image_val_nilOrbitSet_nilOrbitEquivLieTxTraceless (x := x) _ _ O₁',
      Equiv.apply_symm_apply]
  have h1c := jHat_eq_of_central ψ
    (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent (x := x) _)
    (d.disjoint_span_one_lieTxTraceless_cent (x := x) _)
    hcen_tx hssz_tx (fun Z hZ _ hY => cliffTraceBilin_span_one_soSub d.QW hZ
      (mem_lieCentralizer.mp hY).1.2)
    (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t₁ ht₁ss) hnd1 hconj_s
    (fun O μ ν hμ hν => d.isOrbitMeasure_unique_lieTx_grpCentralizer (x := x) ψ _ O μ ν hμ hν)
    hopen1 hOO1 hJ1.1 hJ1.2 (Submodule.smul_mem _ r₁ (Submodule.subset_span rfl)) hS₁m hZ₁r
  exact h1a.trans (h1b.trans h1c.symm)

/-- Helper for `jHat_centProd_factor2`: transport `ĵ` across `prodInr` and `CliffordAlgebra.map`
from `0 × map j 𝔰_{x, t₂}` (with `d.bilin`) to `𝔰_{x, t₂}` (with `scaleForm` by `2^(2r+1)`). -/
private theorem jHat_centProd_factor2_map_inl (ψ : NontrivialAddChar F) (t₂ : ↥(d.torusOf x))
    (hnd2 : (restrictForm (lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (cliffTraceBilin d.QW)).Nondegenerate)
    (hnd2_inr : (restrictForm (d.lieTxTracelessSnd x t₂)
      (prodBilin (cliffTraceBilin d.QW) (cliffTraceBilin d.QV))).Nondegenerate)
    (hopen2_s : IsOpen {S : ↥(lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) |
      IsRegularSS (lieCentralizer (d.lieTxTraceless x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
        (S : CliffordAlgebra d.QW)})
    (O₂'' : NilOrbit (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTxTraceless x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)))
    {S₂ : CliffordAlgebra d.QW}
    (hS₂m : S₂ ∈ lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hS₂r_s : IsRegularSS (lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) S₂) :
    let j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
    let hj_inj : Function.Injective j :=
      map_injective_of_injective _
        (injective_of_isNondeg (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg)
    jHat (((grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)).map
          (Units.map j.toMonoidHom)).map (inrUnitsHom (A₁ := CliffordAlgebra d.QW)))
        (d.lieTxTracelessSnd x t₂) d.bilin ψ
        (nilOrbitProdInrEquiv (F := F) (A₁ := CliffordAlgebra d.QW) _ _
          (nilOrbitMapEquiv j hj_inj _ _ O₂'')) (0, j S₂) =
      jHat (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
        (lieCentralizer (d.lieTxTraceless x)
          (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
        (scaleForm (cliffTraceBilin d.QW)
          ((d.cVUnit : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ψ O₂'' S₂ := by
  intro j hj_inj
  -- Step 1: nondegeneracy, scaled-form matching, openness, and uniqueness on `j(𝔰_{x, t₂})`
  have hconj_s : ∀ g ∈ grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ),
      ∀ Y ∈ lieCentralizer (d.lieTxTraceless x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
      (g : CliffordAlgebra d.QW) * Y * ((g⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
        lieCentralizer (d.lieTxTraceless x)
          (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    fun _ hg _ hY =>
      conj_mem_lieCentralizer
        (fun _ hk _ hW => d.conj_mem_lieTxTraceless_of_mem_txAmb hk hW) hg hY
  have hnd2_j : (restrictForm ((lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)).map j.toLieHom)
      (cliffTraceBilin d.QV)).Nondegenerate := by
    refine ⟨fun ⟨a, ha⟩ hzero => Subtype.ext ?_, fun ⟨b, hb⟩ hzero => Subtype.ext ?_⟩
    · obtain ⟨A, hA, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp ha
      have hA0 : (⟨A, hA⟩ : ↥(lieCentralizer (d.lieTxTraceless x) _)) = 0 := hnd2.1 _ fun B => by
        have := hzero ⟨j B, (LieSubalgebra.mem_map _ _ _).mpr ⟨B, B.property, rfl⟩⟩
        change cliffTraceBilin d.QV (j A) (j B) = 0 at this
        rw [d.cliffTraceBilin_map_inl] at this
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ two_ne_zero)
      have hA' : A = 0 := congrArg Subtype.val hA0
      change j A = 0
      rw [hA', map_zero]
    · obtain ⟨B, hB, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hb
      have hB0 : (⟨B, hB⟩ : ↥(lieCentralizer (d.lieTxTraceless x) _)) = 0 := hnd2.2 _ fun A => by
        have := hzero ⟨j A, (LieSubalgebra.mem_map _ _ _).mpr ⟨A, A.property, rfl⟩⟩
        change cliffTraceBilin d.QV (j A) (j B) = 0 at this
        rw [d.cliffTraceBilin_map_inl] at this
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ two_ne_zero)
      have hB' : B = 0 := congrArg Subtype.val hB0
      change j B = 0
      rw [hB', map_zero]
  have hH2j := conj_mem_map_algHom j _ _ hconj_s
  have hsc_eq : scaleForm (cliffTraceBilin d.QW)
      ((d.cVUnit : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      ((2 : F) ^ (2 * d.r + 1)) • cliffTraceBilin d.QW := by
    refine LinearMap.ext₂ fun A B => ?_
    rw [scaleForm_apply]
    change cliffTraceBilin d.QW (algebraMap F _ _ * A) B = _
    rw [← Algebra.smul_def, map_smul, LinearMap.smul_apply]; rfl
  have hbil_j : ∀ X Y : CliffordAlgebra d.QW,
      cliffTraceBilin d.QV (j X) (j Y) =
        scaleForm (cliffTraceBilin d.QW)
          ((d.cVUnit : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) X Y := fun X Y => by
    rw [hsc_eq, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    exact d.cliffTraceBilin_map_inl X Y
  have hu_sc : ∀ (O : NilOrbit (grpCentralizer (d.txAmb x)
          ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
        (lieCentralizer (d.lieTxTraceless x)
          (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))) μ ν,
      IsOrbitMeasure _ _ (scaleForm (cliffTraceBilin d.QW)
        ((d.cVUnit : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ψ O μ →
      IsOrbitMeasure _ _ (scaleForm (cliffTraceBilin d.QW)
        ((d.cVUnit : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ψ O ν → μ = ν := by
    rw [hsc_eq]
    exact fun O μ ν hμ hν => isOrbitMeasure_unique_smul_of_conj ψ (pow_ne_zero _ two_ne_zero)
      hconj_s O (fun μ ν =>
        d.isOrbitMeasure_unique_lieTxTraceless_grpCentralizer (x := x) ψ _ O μ ν) μ ν hμ hν
  let ιj := CentralizerIso.ofAlgHom j hj_inj
    (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
    (lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (scaleForm (cliffTraceBilin d.QW)
      ((d.cVUnit : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (cliffTraceBilin d.QV) hbil_j
  have hq₁ : lieCentralizer (lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      ((1 : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      lieCentralizer (d.lieTxTraceless x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    rw [Units.val_one, lieCentralizer_one]
  have hq₂ : lieCentralizer ((lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)).map j.toLieHom)
      ((1 : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) =
      (lieCentralizer (d.lieTxTraceless x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)).map
        j.toLieHom := by
    rw [Units.val_one, lieCentralizer_one]
  have hopen2_j : IsOpen {Z : ↥((lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)).map j.toLieHom) |
      IsRegularSS ((lieCentralizer (d.lieTxTraceless x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)).map j.toLieHom)
        (Z : CliffordAlgebra d.QV)} := by
    have h1 : ∀ {A : Type} [Ring A] [Algebra F A] [TopologicalSpace A]
        {𝔤₁ 𝔤₂ : LieSubalgebra F A}, 𝔤₁ = 𝔤₂ →
        IsOpen {Z : ↥𝔤₁ | IsRegularSS 𝔤₁ (Z : A)} → IsOpen {Z : ↥𝔤₂ | IsRegularSS 𝔤₂ (Z : A)} :=
      fun h ho => h ▸ ho
    exact h1 hq₂ (ιj.isOpen_setOf_isRegularSS (h1 hq₁.symm hopen2_s))
  have hu2_j : ∀ (O : NilOrbit ((grpCentralizer (d.txAmb x)
          ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)).map (Units.map j.toMonoidHom))
        ((lieCentralizer (d.lieTxTraceless x)
          (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)).map
          j.toLieHom)) μ ν,
      IsOrbitMeasure _ _ (cliffTraceBilin d.QV) ψ O μ →
      IsOrbitMeasure _ _ (cliffTraceBilin d.QV) ψ O ν → μ = ν := by
    have h1 : ∀ {A : Type} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A]
        [IsModuleTopology F A] {G₁ G₂ : Subgroup Aˣ} {𝔤₁ 𝔤₂ : LieSubalgebra F A}
        {b : LinearMap.BilinForm F A}, G₁ = G₂ → 𝔤₁ = 𝔤₂ →
        (∀ O μ ν, IsOrbitMeasure G₁ 𝔤₁ b ψ O μ → IsOrbitMeasure G₁ 𝔤₁ b ψ O ν → μ = ν) →
        (∀ O μ ν, IsOrbitMeasure G₂ 𝔤₂ b ψ O μ → IsOrbitMeasure G₂ 𝔤₂ b ψ O ν → μ = ν) := by
      rintro _ _ _ _ _ _ _ _ _ _ _ rfl rfl hu; exact hu
    exact h1 (grpCentralizer_one _) hq₂
      (ιj.isOrbitMeasure_unique hconj_s ψ (h1 (grpCentralizer_one _).symm hq₁.symm hu_sc))
  -- Step 2: compose `CentralizerIso.prodInr` and `jHat_nilOrbitMapEquiv`
  have h2b : jHat _ (d.lieTxTracelessSnd x t₂) d.bilin ψ
      (nilOrbitProdInrEquiv (F := F) (A₁ := CliffordAlgebra d.QW) _ _
        (nilOrbitMapEquiv j hj_inj _ _ O₂'')) (0, j S₂) =
      jHat _ _ (cliffTraceBilin d.QV) ψ (nilOrbitMapEquiv j hj_inj _ _ O₂'') (j S₂) := by
    change jHat _ (LieSubalgebra.map (inrLieHom (F := F) (A₁ := CliffordAlgebra d.QW)) _) d.bilin ψ
      (nilOrbitProdInrEquiv (F := F) (A₁ := CliffordAlgebra d.QW) _ _
        (nilOrbitMapEquiv j hj_inj _ _ O₂'')) (0, j S₂) = _
    rw [d.bilin_eq_prodBilin, nilOrbitProdInrEquiv_eq _ _ hH2j (cliffTraceBilin d.QW)
      (cliffTraceBilin d.QV)]
    exact (CentralizerIso.prodInr (F := F) _ _ (cliffTraceBilin d.QW)
      (cliffTraceBilin d.QV)).jHat_map_of_eq_left hH2j ψ
      (grpCentralizer_one _).symm (lieCentralizer_one _).symm (grpCentralizer_one _)
      (lieCentralizer_one _) hnd2_inr hopen2_j hu2_j _
      ((LieSubalgebra.mem_map _ _ _).mpr ⟨S₂, hS₂m, rfl⟩)
      ((isRegularSS_map_iff j hj_inj _ S₂).mpr hS₂r_s)
  exact h2b.trans (jHat_nilOrbitMapEquiv j hj_inj _ _ hconj_s hbil_j ψ hnd2_j hopen2_s hu_sc
    O₂'' hS₂m hS₂r_s)

/-- Factor-2 evaluation in `jHat_centProd_product`: `ĵ` on `0 × map j 𝔰_{x, t₂}` at `(0, map j S₂)`
equals `ĵ` on `𝔱_{x, t₂}` at `r₂ · 1 + S₂` for `cliffTraceBilin d.QW` (the scaling `2^(2r+1)`
cancels `(nilScaleEquiv (2^(2r+1))).symm`). -/
private theorem jHat_centProd_factor2 (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hy'ss : IsSS F ((y' : (d').ambientˣ) : (d').ambient))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    (O₂ : NilOrbit (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTx x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)))
    (r₂ : F) {S₂ : CliffordAlgebra d.QW}
    (hS₂m : S₂ ∈ lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hZ₂r : IsRegularSS (lieCentralizer (d.lieTx x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (r₂ • (1 : CliffordAlgebra d.QW) + S₂)) :
    jHat (grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ))
        (d.lieTxTracelessSnd x t₂) d.bilin ψ
        (d.nilOrbitCentProdTxSnd hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent O₂)
        (0, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) =
      jHat (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
        (lieCentralizer (d.lieTx x)
          (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
        (cliffTraceBilin d.QW) ψ O₂ (r₂ • (1 : CliffordAlgebra d.QW) + S₂) := by
  set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  have hj_inj : Function.Injective j :=
    map_injective_of_injective _
      (injective_of_isNondeg (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg)
  have hyss := d.isSS_centProd hx y' t₁ t₂ hy'ss ht₁ss ht₂ss
  have hO := d.isIdealSum_centProd_outer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hI := d.isIdealSum_centProd_inner hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hnd := restrictForm_lieCentralizer_nondegenerate d (d.centProd hx (y', (t₁, t₂))) hyss
  -- Step 1: regularity, openness, and nondegeneracy on `𝔰_{x, t₂}`
  have hcen_tx : ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)}, ∀ a : CliffordAlgebra d.QW,
      Commute Z a := fun Z hZ a => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    change (c • (1 : CliffordAlgebra d.QW)) * a = a * (c • 1); simp
  have hssz_tx : ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)}, IsSS F Z := fun Z hZ => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    rw [← Algebra.algebraMap_eq_smul_one]; exact isSS_algebraMap c
  have hconj_s : ∀ g ∈ grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ),
      ∀ Y ∈ lieCentralizer (d.lieTxTraceless x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
      (g : CliffordAlgebra d.QW) * Y * ((g⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
        lieCentralizer (d.lieTxTraceless x)
          (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    fun _ hg _ hY =>
      conj_mem_lieCentralizer
        (fun _ hk _ hW => d.conj_mem_lieTxTraceless_of_mem_txAmb hk hW) hg hY
  set O₂' := (d.nilOrbitEquivLieTxTraceless (x := x) _ _).symm O₂
  set O₂'' := (nilScaleEquiv d.cVUnit d.cVUnit_central (fun _ h => d.cVUnit_mul_mem h)
    (fun _ h => d.cVUnit_inv_mul_mem h)).symm O₂'
  have hS₂r_s : IsRegularSS (lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) S₂ := by
    have hle : lieCentralizer (d.lieTxTraceless x)
          (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ≤
        lieCentralizer (d.lieTx x)
          (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
      fun _ h => mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp h).1.1, (mem_lieCentralizer.mp h).2⟩
    exact isRegularSS_of_central_add hle
      (hcen_tx _ (Submodule.smul_mem _ r₂ (Submodule.subset_span rfl)))
      (by rw [← neg_smul, ← Algebra.algebraMap_eq_smul_one]; exact isSS_algebraMap (-r₂)) hZ₂r
  have hopen2 := d.isOpen_setOf_isRegularSS_lieTx_grpCentralizer_snd hx hxss y' t₁ t₂ hy'ss hf₁
    hf₂ ht₁ss ht₂ss hcent
  have hopen2_s := d.isOpen_setOf_isRegularSS_lieTxTraceless_of_lieTx _ hopen2
  have hnd2 := d.restrictForm_cliffTraceBilin_lieTxTraceless_cent_nondegenerate hxss t₂ ht₂ss
  have hnd2_inr : (restrictForm (d.lieTxTracelessSnd x t₂)
      (prodBilin (cliffTraceBilin d.QW) (cliffTraceBilin d.QV))).Nondegenerate := by
    rw [← d.bilin_eq_prodBilin]
    exact hI.restrictForm_nondegenerate_right (d.bilin_orth_centProd_inner t₁ t₂)
      (hO.restrictForm_nondegenerate_right (d.bilin_orth_centProd_outer hx y' t₁ t₂) hnd)
  -- Step 2: chain `nilOrbitCongrOfConj`, `jHat_centProd_factor2_map_inl`, `jHat_scale`, and
  -- `jHat_eq_of_central`
  have h2a := jHat_nilOrbitCongrOfConj
    (d.conj_centProd_txSnd_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent).1
    (d.conj_centProd_txSnd_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent).2 d.bilin ψ
    (nilOrbitProdInrEquiv (F := F) (A₁ := CliffordAlgebra d.QW) _ _
      (nilOrbitMapEquiv j hj_inj _ _ O₂'')) (0, j S₂)
  have h2bc := d.jHat_centProd_factor2_map_inl ψ t₂ hnd2 hnd2_inr hopen2_s O₂'' hS₂m hS₂r_s
  have h2d := jHat_scale ψ d.cVUnit d.cVUnit_central (fun _ h => d.cVUnit_mul_mem h)
    (fun _ h => d.cVUnit_inv_mul_mem h)
    (fun A B => by
      change cliffTraceBilin d.QW (algebraMap F _ _ * A) B =
        cliffTraceBilin d.QW A (algebraMap F _ _ * B)
      rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul, LinearMap.smul_apply])
    hnd2 hopen2_s (fun O μ ν hμ hν =>
      d.isOrbitMeasure_unique_lieTxTraceless_grpCentralizer (x := x) ψ _ O μ ν hμ hν)
    O₂'' S₂ hS₂m hS₂r_s
  have h2e : nilScale ((d.cVUnit : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
      d.cVUnit_central (fun _ h => d.cVUnit_mul_mem h) O₂'' = O₂' :=
    nilScale_nilScale_inv d.cVUnit d.cVUnit_central (fun _ h => d.cVUnit_mul_mem h)
      (fun _ h => d.cVUnit_inv_mul_mem h) O₂'
  have hJ2 := d.exists_isOrbitMeasure_isJHat_lieTxTraceless_snd hx ψ hxss y' t₁ t₂ hy'ss hf₁ hf₂
    ht₁ss ht₂ss hcent O₂'
  have hOO2 : (Subtype.val '' nilOrbitSet O₂ : Set (CliffordAlgebra d.QW)) =
      Subtype.val '' nilOrbitSet O₂' := by
    rw [← d.image_val_nilOrbitSet_nilOrbitEquivLieTxTraceless (x := x) _ _ O₂',
      Equiv.apply_symm_apply]
  have h2f := jHat_eq_of_central ψ
    (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent (x := x) _)
    (d.disjoint_span_one_lieTxTraceless_cent (x := x) _)
    hcen_tx hssz_tx (fun Z hZ _ hY => cliffTraceBilin_span_one_soSub d.QW hZ
      (mem_lieCentralizer.mp hY).1.2)
    (d.restrictForm_cliffTraceBilin_lieTx_cent_nondegenerate hxss t₂ ht₂ss) hnd2 hconj_s
    (fun O μ ν hμ hν => d.isOrbitMeasure_unique_lieTx_grpCentralizer (x := x) ψ _ O μ ν hμ hν)
    hopen2 hOO2 hJ2.1 hJ2.2 (Submodule.smul_mem _ r₂ (Submodule.subset_span rfl)) hS₂m hZ₂r
  rw [h2e] at h2d
  exact h2a.trans (h2bc.trans (h2d.trans h2f.symm))

/-- **Product formula for `ĵ` at `y = centProd (y', t₁, t₂)`** (Beuzart-Plessis, Astérisque 418,
§1.8 and §11.2, pp. 34 and 242): for regular semisimple `Y' ∈ 𝔤'_{y'}`, `Z₁ ∈ 𝔱_{x, t₁}`,
`Z₂ ∈ 𝔱_{x, t₂}`,

  `ĵ^{𝔤_y}(O' + O₁ + O₂, Φ Y' + (Z₁, map j Z₂)) =`
  `ĵ^{𝔤'_{y'}}(O', Y') · ĵ^{𝔱_{x, t₁}}(O₁, Z₁) · ĵ^{𝔱_{x, t₂}}(O₂, Z₂)`,

where `𝔤'_{y'}` carries `d'.bilin` and both `𝔱_{x, tᵢ}` carry `cliffTraceBilin d.QW`. -/
theorem jHat_centProd_product (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hy'ss : IsSS F ((y' : (d').ambientˣ) : (d').ambient))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    (O' : NilOrbit (grpCentralizer (d').G (y' : (d').ambientˣ))
      (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)))
    (O₁ : NilOrbit (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTx x)
        (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)))
    (O₂ : NilOrbit (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
      (lieCentralizer (d.lieTx x)
        (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)))
    {Y' : (d').ambient}
    (hY' : Y' ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient))
    (hY'r : IsRegularSS (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) Y')
    {Z₁ : CliffordAlgebra d.QW}
    (hZ₁ : Z₁ ∈ lieCentralizer (d.lieTx x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hZ₁r : IsRegularSS (lieCentralizer (d.lieTx x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) Z₁)
    {Z₂ : CliffordAlgebra d.QW}
    (hZ₂ : Z₂ ∈ lieCentralizer (d.lieTx x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hZ₂r : IsRegularSS (lieCentralizer (d.lieTx x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) Z₂) :
    jHat (grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient))
        d.bilin ψ
        (d.nilOrbitCentProd hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent (O', (O₁, O₂)))
        (Φ Y' + (Z₁, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) Z₂)) =
      jHat (grpCentralizer (d').G (y' : (d').ambientˣ))
          (lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient)) (d').bilin ψ O' Y' *
        jHat (grpCentralizer (d.txAmb x) ((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
          (lieCentralizer (d.lieTx x)
            (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
          (cliffTraceBilin d.QW) ψ O₁ Z₁ *
        jHat (grpCentralizer (d.txAmb x) ((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ))
          (lieCentralizer (d.lieTx x)
            (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
          (cliffTraceBilin d.QW) ψ O₂ Z₂ := by
  set j := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  -- Step 1: decompose `Zᵢ = rᵢ · 1 + Sᵢ` and absorb `(r₁, r₂)` into `Y'' = Y' + (r₁, r₂)`
  obtain ⟨a₁, ha₁, S₁, hS₁, hZ1eq⟩ := Submodule.mem_sup.mp
    ((d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _).le hZ₁)
  obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp ha₁
  obtain ⟨a₂, ha₂, S₂, hS₂, hZ2eq⟩ := Submodule.mem_sup.mp
    ((d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _).le hZ₂)
  obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp ha₂
  have hS₁m : S₁ ∈ lieCentralizer (d.lieTxTraceless x)
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := hS₁
  have hS₂m : S₂ ∈ lieCentralizer (d.lieTxTraceless x)
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := hS₂
  set rpair : (d').ambient := (algebraMap F _ r₁, algebraMap F _ r₂)
  have hrpair : rpair ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient) :=
    mem_lieCentralizer.mpr ⟨⟨by
        change algebraMap F _ r₁ ∈ gspin (d').QW
        rw [Algebra.algebraMap_eq_smul_one]
        exact (gspin (d').QW).smul_mem r₁ (one_mem_gspin (d').QW),
      by
        change algebraMap F _ r₂ ∈ gspin (d').QV
        rw [Algebra.algebraMap_eq_smul_one]
        exact (gspin (d').QV).smul_mem r₂ (one_mem_gspin (d').QV)⟩,
      ((d').commute_scalar r₁ r₂ _).symm.eq⟩
  set Y'' : (d').ambient := Y' + rpair
  have hY'' : Y'' ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient) :=
    add_mem hY' hrpair
  have hsum_eq : Φ Y' + (Z₁, j Z₂) = Φ Y'' + ((S₁, 0) + (0, j S₂)) := by
    dsimp only [Y'', rpair]; rw [map_add]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      change (Φ Y').1 + Z₁ = (Φ Y').1 + CliffordAlgebra.map (d.fixIsoW x) (algebraMap F _ r₁) +
        (S₁ + 0)
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, add_zero, ← hZ1eq, add_assoc]
    · simp only [Prod.snd_add]
      change (Φ Y').2 + j Z₂ = (Φ Y').2 + CliffordAlgebra.map (d.fixIsoV hx) (algebraMap F _ r₂) +
        (0 + j S₂)
      rw [AlgHom.commutes, zero_add, ← hZ2eq, map_add, map_smul, map_one,
        ← Algebra.algebraMap_eq_smul_one, add_assoc]
  -- Step 2: apply `jHat_sumEquiv_of_forall` to outer and inner ideal sums
  have hyss := d.isSS_centProd hx y' t₁ t₂ hy'ss ht₁ss ht₂ss
  have hO := d.isIdealSum_centProd_outer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hI := d.isIdealSum_centProd_inner hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
  have hnd := restrictForm_lieCentralizer_nondegenerate d (d.centProd hx (y', (t₁, t₂))) hyss
  have hopen := isOpen_setOf_isRegularSS_lieCentralizer d (d.centProd hx (y', (t₁, t₂))) hyss
  have hsurj := eventually_conj_eq_orbitMap_lieCentralizer d (d.centProd hx (y', (t₁, t₂)))
  have hreg_all : IsRegularSS (lieCentralizer d.lie
        (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient))
      (Φ Y'' + ((S₁, 0) + (0, j S₂))) := by
    rw [← hsum_eq]
    exact (d.isRegularSS_centProd_add_iff hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
      hY' hZ₁ hZ₂).mpr ⟨hY'r, hZ₁r, hZ₂r⟩
  have hΦY'' : Φ Y'' ∈ d.lieMapFixAmb hx y' := (d.mem_lieMapFixAmb hx y').mpr ⟨Y'', hY'', rfl⟩
  have hS1m' : ((S₁, 0) : d.ambient) ∈ d.lieTxTracelessFst x t₁ :=
    (LieSubalgebra.mem_map _ _ _).mpr ⟨S₁, hS₁m, rfl⟩
  have hS2m' : ((0, j S₂) : d.ambient) ∈ d.lieTxTracelessSnd x t₂ :=
    (LieSubalgebra.mem_map _ _ _).mpr ⟨_, (LieSubalgebra.mem_map _ _ _).mpr ⟨S₂, hS₂m, rfl⟩, rfl⟩
  have hpair_m : ((S₁, 0) + (0, j S₂) : d.ambient) ∈ d.lieTxTracelessPair x t₁ t₂ :=
    add_mem (hI.le₁ hS1m') (hI.le₂ hS2m')
  have hreg_O : IsRegularSS (lieCentralizer d.lie
        (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient))
      (hO.sumEquiv (⟨Φ Y'', hΦY''⟩, ⟨_, hpair_m⟩) : d.ambient) := by
    rw [hO.coe_sumEquiv_apply]; exact hreg_all
  have hreg_pair : IsRegularSS (d.lieTxTracelessPair x t₁ t₂)
      (hI.sumEquiv (⟨_, hS1m'⟩, ⟨_, hS2m'⟩) : d.ambient) := by
    rw [hI.coe_sumEquiv_apply]
    exact ((hO.isRegularSS_sumEquiv_iff (d.isSS_centProd_outer hx y' t₁ t₂) _).mp hreg_O).2
  have hsurj_I : ∀ X : ↥(d.lieTxTracelessPair x t₁ t₂),
      ∀ C : Submodule F ↥(d.lieTxTracelessPair x t₁ t₂),
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(d.lieTxTracelessPair x t₁ t₂) X)) →
      ∀ U ∈ 𝓝 (0 : d.ambient), ∀ᶠ k : ↥(grpCentralizer d.G
        ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) in 𝓝 1,
      ∃ Y : ↥C, ((Y : ↥(d.lieTxTracelessPair x t₁ t₂)) : d.ambient) ∈ U ∧
        ((k : d.ambientˣ) : d.ambient) * (X : d.ambient) * (((k : d.ambientˣ)⁻¹ : d.ambientˣ) :
          d.ambient) = orbitMap F (X : d.ambient)
          ((Y : ↥(d.lieTxTracelessPair x t₁ t₂)) : d.ambient) :=
    fun X C hC U hU => eventually_conj_eq_orbitMap_of_commute_in hO.sum
      (fun Z hZ a ha => hO.commute₁₂ hZ ha) hO.le₂ hsurj X C hC hU
  rw [hsum_eq]
  change jHat _ _ d.bilin ψ (hO.nilOrbitEquiv (d.nilOrbitCentProdFst hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss
      ht₂ss hcent O', hI.nilOrbitEquiv (d.nilOrbitCentProdTxFst hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss
      ht₂ss hcent O₁, d.nilOrbitCentProdTxSnd hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent O₂)))
    (Φ Y'' + ((S₁, 0) + (0, j S₂))) = _
  rw [hO.jHat_sumEquiv_of_forall (d.bilin_orth_centProd_outer hx y' t₁ t₂) d.bilin_lie_invariant hnd
      hsurj (d.isSS_centProd_outer hx y' t₁ t₂) hopen
      (hc_exists_isOrbitMeasure_isJHat d ψ (d.centProd hx (y', (t₁, t₂))) hyss)
      (⟨Φ Y'', hΦY''⟩, ⟨_, hpair_m⟩) hreg_O,
    hI.jHat_sumEquiv_of_forall (d.bilin_orth_centProd_inner t₁ t₂) d.bilin_lie_invariant
      (hO.restrictForm_nondegenerate_right (d.bilin_orth_centProd_outer hx y' t₁ t₂) hnd)
      hsurj_I (d.isSS_centProd_inner t₁ t₂)
      (d.isOpen_setOf_isRegularSS_lieTxTracelessPair hx hxss y' t₁ t₂ hy'ss hf₁ hf₂ ht₁ss
        ht₂ss hcent)
      (d.exists_isOrbitMeasure_isJHat_lieTxTracelessPair hx ψ hxss y' t₁ t₂ hy'ss hf₁ hf₂ ht₁ss
        ht₂ss hcent)
      (⟨_, hS1m'⟩, ⟨_, hS2m'⟩) hreg_pair,
    ← mul_assoc]
  -- Step 3: evaluate each of the three factors
  rw [d.jHat_centProd_factor0 hx ψ hxss y' t₁ t₂ hy'ss hf₁ hf₂ ht₁ss ht₂ss hcent O' hY' hY'r r₁ r₂,
    d.jHat_centProd_factor1 hx ψ hxss y' t₁ t₂ hy'ss hf₁ hf₂ ht₁ss ht₂ss hcent O₁ r₁ hS₁m
      (hZ1eq.symm ▸ hZ₁r),
    d.jHat_centProd_factor2 hx ψ hxss y' t₁ t₂ hy'ss hf₁ hf₂ ht₁ss ht₂ss hcent O₂ r₂ hS₂m
      (hZ2eq.symm ▸ hZ₂r),
    hZ1eq, hZ2eq]

end CentProd

/-! ## 5. Unconditional `IsJHat` and openness of regular sets on `(Z_{T_x}(Y), (𝔱_x)_Y)` -/

/-- For semisimple `x ∈ GSpin(W)(F)` and semisimple `Y ∈ 𝔱_x`, there is a small
`t = x e^{s Y} ∈ T_x` with `W'_t = W'_x`, `t` semisimple, `G_{centProd (1, t, x)} ⊆ G_x`, and
`(Z_{T_x}(Y), (𝔱_x)_Y) = ((T_x)_t, 𝔱_{x, t})`. -/
private theorem exists_torusOf_centProd_eq_lieCentralizer
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {Y : CliffordAlgebra d.QW} (hY : Y ∈ d.lieTx x) (hYss : IsSS F Y) :
    let hx := isNondeg_fixedSub_of_isSS d.nondeg x hxss
    ∃ t : ↥(d.torusOf x),
      fixedSub (t : ↥(GSpin d.QW)) = fixedSub x ∧
      IsSS F (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
      (∀ g : ↥d.G,
        g * d.centProd hx (1, (t, ⟨x, d.self_mem_torusOf x⟩)) =
          d.centProd hx (1, (t, ⟨x, d.self_mem_torusOf x⟩)) * g →
        g * d.diag x = d.diag x * g) ∧
      lieGrpCentralizer (d.txAmb x) Y =
        grpCentralizer (d.txAmb x) ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) ∧
      lieCentralizer (d.lieTx x) Y =
        lieCentralizer (d.lieTx x)
          (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
  intro hx
  -- Step 1: pick a small nonzero `s ∈ F` so `t = x e^{s Y}` lies in `T_x` and `centProd (1, t, x)`
  -- lies in the centralizer-controlling neighbourhood `S` of `diag x`
  have := isTopologicalRing_of_moduleTopology F (CliffordAlgebra d.QW)
  have := IsModuleTopology.toContinuousSMul F (CliffordAlgebra d.QW)
  have := isTopologicalRing_of_moduleTopology F d.ambient
  obtain ⟨ω₀, hω₀, hexp⟩ := d.exists_nhds_mul_expA_conj_tx hxss
  have hdiag_ss : IsSS F (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) :=
    isSS_prod hxss (isSS_algHom (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)) hxss)
  obtain ⟨S, hSo, hxS, -, -, hScent⟩ := exists_isOpen_centralizer_le (𝕜 := F) hdiag_ss
  have hcont_y : ContinuousAt (fun Z : CliffordAlgebra d.QW =>
      ((((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * expA F Z,
        CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
          ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) : d.ambient)) 0 :=
    (continuousAt_const.mul (continuousAt_expA_at_zero F)).prodMk continuousAt_const
  have hU_S : {Z : CliffordAlgebra d.QW |
      ((((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * expA F Z,
        CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
          ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) : d.ambient) ∈ S} ∈
      𝓝 (0 : CliffordAlgebra d.QW) := by
    refine hcont_y.preimage_mem_nhds ?_
    rw [expA_zero_eq_one, mul_one]
    exact hSo.mem_nhds hxS
  have ht_lim : Tendsto (fun s : F => s • Y) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' (0 : F) (0 : CliffordAlgebra d.QW)
      (zero_smul F Y)).mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨hsω, hsS⟩, hs0⟩ :=
    ((ht_lim.eventually (inter_mem hω₀ hU_S)).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht_eq, ht_comm, ht_ss, ht_fix, -⟩ :=
    hexp (s • Y) ((d.lieTx x).smul_mem s hY) ⟨1, s • Y, hsω, by simp⟩
  -- Step 2: verify `G_{centProd (1, t, x)} ⊆ G_x` and centralizer equality with `Y`
  have hcomm_iff : ∀ W : CliffordAlgebra d.QW,
      Commute W (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ↔
        Commute W ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧ Commute W Y :=
    fun W => by
      refine (ht_comm W).trans (and_congr_right fun _ => ⟨fun hW => ?_, fun hW => hW.smul_right s⟩)
      have hW' : W * (s • Y) = (s • Y) * W := hW.eq
      rw [mul_smul_comm, smul_mul_assoc] at hW'
      exact smul_right_injective _ hs0 hW'
  refine ⟨t, ht_fix, ht_ss (isSS_smul s hYss), fun g hg => ?_, ?_, ?_⟩
  · have hy_val : (((d.centProd hx (1, (t, ⟨x, d.self_mem_torusOf x⟩)) : ↥d.G) : d.ambientˣ) :
        d.ambient) =
        (((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * expA F (s • Y),
          CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
            ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) := by
      rw [centProd_apply, map_one, one_mul]
      exact Prod.ext ht_eq rfl
    have hy_comm : Commute (((d.centProd hx (1, (t, ⟨x, d.self_mem_torusOf x⟩)) : ↥d.G) :
        d.ambientˣ) : d.ambient) (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) := by
      rw [centProd_apply, map_one, one_mul]
      refine Prod.ext ?_ (Commute.refl _).eq
      exact congrArg
        (fun k : ↥(GSpin d.QW) => ((k : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
        (Subgroup.mem_centralizer_singleton_iff.mp t.property.1)
    have hgy : ((g : d.ambientˣ) : d.ambient) *
        (((d.centProd hx (1, (t, ⟨x, d.self_mem_torusOf x⟩)) : ↥d.G) : d.ambientˣ) : d.ambient) =
        (((d.centProd hx (1, (t, ⟨x, d.self_mem_torusOf x⟩)) : ↥d.G) : d.ambientˣ) : d.ambient) *
        ((g : d.ambientˣ) : d.ambient) :=
      congrArg (fun k : ↥d.G => ((k : d.ambientˣ) : d.ambient)) hg
    exact Subtype.ext (Units.ext (hScent _ (hy_val ▸ hsS) hy_comm _ hgy).eq)
  · ext g
    simp only [lieGrpCentralizer, grpCentralizer, Subgroup.mem_inf,
      Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_mk, Submonoid.mem_mk,
      Subsemigroup.mem_mk, Set.mem_ofPred_eq]
    refine and_congr_right fun hg => ?_
    obtain ⟨u, hu, rfl⟩ := hg
    have hux : Commute ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
      congrArg (fun k : ↥(GSpin d.QW) => ((k : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
        (Subgroup.mem_centralizer_singleton_iff.mp hu.1)
    change ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y = Y * _ ↔
      (u : (CliffordAlgebra d.QW)ˣ) * ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) =
        ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) * (u : (CliffordAlgebra d.QW)ˣ)
    rw [Units.ext_iff, Units.val_mul, Units.val_mul]
    exact ⟨fun h => (hcomm_iff _).mpr ⟨hux, h⟩, fun h => ((hcomm_iff _).mp h).2⟩
  · ext Z
    simp only [mem_lieCentralizer]
    refine and_congr_right fun hZ => ?_
    have hZx : Commute Z ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
      (mem_lieTx.mp hZ).2.1
    exact ⟨fun h => ((hcomm_iff Z).mpr ⟨hZx, h.symm⟩).eq.symm,
      fun h => (((hcomm_iff Z).mp h.symm).2).eq.symm⟩

/-- **Orbit measures and `ĵ` exist on `(Z_{T_x}(Y), (𝔱_x)_Y)`** for every semisimple
`x ∈ GSpin(W)(F)` and every semisimple `Y ∈ 𝔱_x`: take `t = x e^{s Y}` for tiny `s ≠ 0`
(`exists_nhds_mul_expA_conj_tx`) so that `(Z_{T_x}(Y), (𝔱_x)_Y) = ((T_x)_t, 𝔱_{x, t})` and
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
  exact (exists_isOrbitMeasure_nilOrbitCongr_iff hG h𝔤 (cliffTraceBilin d.QW) ψ O).mp
    (d.exists_isOrbitMeasure_isJHat_lieTx_grpCentralizer hx ψ hxss 1 t ⟨x, d.self_mem_torusOf x⟩
      (isSS_one F) ht_fix rfl ht_ss hxss hcent _)

/-- The regular semisimple set of `(𝔱_x)_Y` is open for every semisimple `Y ∈ 𝔱_x`. -/
theorem isOpen_setOf_isRegularSS_lieTx_lieCentralizer
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {Y : CliffordAlgebra d.QW} (hY : Y ∈ d.lieTx x) (hYss : IsSS F Y) :
    IsOpen {Z : ↥(lieCentralizer (d.lieTx x) Y) |
      IsRegularSS (lieCentralizer (d.lieTx x) Y) (Z : CliffordAlgebra d.QW)} := by
  set hx := isNondeg_fixedSub_of_isSS d.nondeg x hxss
  obtain ⟨t, ht_fix, ht_ss, hcent, -, h𝔤⟩ :=
    d.exists_torusOf_centProd_eq_lieCentralizer hxss hY hYss
  have hopen := d.isOpen_setOf_isRegularSS_lieTx_grpCentralizer hx hxss 1 t
    ⟨x, d.self_mem_torusOf x⟩ (isSS_one F) ht_fix rfl ht_ss hxss hcent
  rw [h𝔤]
  exact hopen

end GGPData

end GSpinGGP
