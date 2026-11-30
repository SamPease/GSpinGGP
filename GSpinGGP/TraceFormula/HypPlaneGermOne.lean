/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HypPlaneLieAG
import GSpinGGP.TraceFormula.SOVRegularNil
import GSpinGGP.TraceFormula.JHatScale
import GSpinGGP.TraceFormula.JHatTransport

/-!
# The germ at `1` from the germ of `τ` at `0` on `so(V)` (`W` a hyperbolic plane)

When `W` is a hyperbolic plane, `𝔤 = Lie(A_G) ⊕ 𝔰` with `𝔰 = 0 ⊕ so_Cliff(V)` the slice
(`TraceFormula/HypPlaneLieAG.lean`), `Lie(A_G)` central in `𝔤`, semisimple and orthogonal to `𝔰`,
and `𝔰 ≅ so(V)` as descent data at `1` for the form `b_V(c ·, ·)`, `c = 2^{dim V}/4`
(`sliceVCentralizerIso`).  Let `θ` on `G(F)` and `τ` on `so(V)` satisfy
`θ(a e^{σ X}) = χ(a)⁻¹ τ(X)` for `a ∈ A_G(F)` and `X` regular near `0` (`σ X` the slice element
with `ad_V`-image `X`), `τ` a quasi-character.  Then `θ` has a local expansion at `1` and
`c_{θ, E O}(1) = c_{τ, O}(0)` for a bijection `E` of nilpotent orbits matching the regular ones
(Thesis §12.4; BP §4.1, §4.5; Waldspurger 2010 §3.1):

* `exists_nilOrbitEquiv_soV_lieSliceV`: orbits of `so(V)` and of `𝔰` correspond, with
  `ĵ_{so(V), b_V}(O, ad_V Y₀) = ĵ_𝔰(M O, Y₀)` (`CentralizerIso.jHat_map`, and `jHat_scale`: the
  scalar `c` in the form moves orbits by `O ↦ c O`, which is built into `M`; `c ∈ 2·F^{×2}` need
  not be a square, so `c O = O` is not claimed here; for the chosen regular orbit it follows from
  the uniqueness of the regular nilpotent orbit, `LuoDatum.nilReg_soV_subsingleton`, `dim V` odd);
* `exists_nilOrbitEquiv_lieSliceV_lie`: orbits of `𝔰` and of `𝔤` correspond, with
  `ĵ_𝔤(E O, Z + Y₀) = ĵ_𝔰(O, Y₀)` for `Z ∈ Lie(A_G)` (`jHat_eq_of_central_in`);
* `germ_one_eq_germLie_soV_of_hypW`: for `Y = Z + σ X ∈ 𝔤` small and regular,
  `e^Y = e^Z e^{σ X}` with `e^Z ∈ A_G(F)`, `χ(e^Z) = 1`, so `θ(e^Y) = τ(X)`, and the expansion of
  `τ` at `0` gives one of `θ` at `1`; the regular coefficients agree by uniqueness on both sides
  (`germ_unique`, `LuoDatum.germLie_unique_SOV`).
-/

noncomputable section

open MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- Conjugation by `G(F)` preserves the slice `0 ⊕ so_Cliff(V)`. -/
theorem conj_mem_lieSliceV : ∀ g ∈ d.G, ∀ Y ∈ d.lieSliceV,
    (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ d.lieSliceV := by
  intro g hg Y hY
  refine ⟨d.conj_mem_lie0 ⟨g, hg⟩ hY.1, ?_⟩
  show ((g : d.ambient) * Y * (↑g⁻¹ : d.ambient)).1 = 0
  rw [Prod.fst_mul, Prod.fst_mul, hY.2, mul_zero, zero_mul]

end GGPData

namespace LuoDatum

variable (L : LuoDatum F)

/-- `(c · 1)⁻¹ = c⁻¹ · 1` in `End V`. -/
theorem scalarUnitV_inv {c : F} (hc : c ≠ 0) :
    (L.scalarUnitV hc)⁻¹ = L.scalarUnitV (inv_ne_zero hc) := by
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  rw [Units.val_mul, coe_scalarUnitV, coe_scalarUnitV, ← map_mul, mul_inv_cancel₀ hc, map_one,
    Units.val_one]

/-- A Lie subalgebra of `End V` is stable under multiplication by `c · 1`. -/
theorem scalarUnitV_mul_mem {c : F} (hc : c ≠ 0) {𝔤 : LieSubalgebra F L.EndV} {Y : L.EndV}
    (hY : Y ∈ 𝔤) : (L.scalarUnitV hc : L.EndV) * Y ∈ 𝔤 := by
  rw [coe_scalarUnitV, ← Algebra.smul_def]
  exact 𝔤.smul_mem c hY

theorem scalarUnitV_inv_mul_mem {c : F} (hc : c ≠ 0) {𝔤 : LieSubalgebra F L.EndV} {Y : L.EndV}
    (hY : Y ∈ 𝔤) : (((L.scalarUnitV hc)⁻¹ : L.EndVˣ) : L.EndV) * Y ∈ 𝔤 := by
  rw [scalarUnitV_inv]
  exact L.scalarUnitV_mul_mem _ hY

/-- `b_V(c Y, Z) = b_V(Y, c Z)` for the scalar `c · 1`. -/
theorem bV_scalarUnitV {c : F} (hc : c ≠ 0) (Y Z : L.EndV) :
    L.bV ((L.scalarUnitV hc : L.EndV) * Y) Z = L.bV Y ((L.scalarUnitV hc : L.EndV) * Z) := by
  rw [coe_scalarUnitV, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, LinearMap.smul_apply,
    map_smul]

/-- `so(V)_1 = so(V)_0`. -/
theorem lieCentralizer_soV_one_eq {X : L.EndV} (hX : X = 0) :
    lieCentralizer L.soV ((1 : L.EndVˣ) : L.EndV) = lieCentralizer L.soV X := by
  rw [hX, Units.val_one, lieCentralizer_one, lieCentralizer_zero]

/-- `SO(V)_1 = Z_{SO(V)}(0)`. -/
theorem grpCentralizer_SOV_one_eq {X : L.EndV} (hX : X = 0) :
    grpCentralizer L.SOV 1 = lieGrpCentralizer L.SOV X := by
  rw [grpCentralizer_one, hX]
  ext u
  exact ⟨fun h => ⟨h, by rw [mul_zero, zero_mul]⟩, fun h => h.1⟩

end LuoDatum

namespace GGPData

variable (d : GGPData F)

/-- The form `b_V(c ·, ·)` of `sliceVCentralizerIso` is nondegenerate on `so(V)_1`. -/
theorem restrictForm_soV_one_scaleForm_nondegenerate (hW : IsHypPlane d.QW) :
    (restrictForm (lieCentralizer d.luoOf.soV ((1 : d.luoOf.EndVˣ) : d.luoOf.EndV))
      (scaleForm d.luoOf.bV (d.luoOf.scalarUnitV (formConst_ne_zero (Module.finrank F d.V)) :
        d.luoOf.EndV))).Nondegenerate := by
  rw [Units.val_one, lieCentralizer_one]
  exact restrictForm_scaleForm_nondegenerate _ (fun Y hY => d.luoOf.scalarUnitV_mul_mem _ hY)
    (fun Y hY => d.luoOf.scalarUnitV_inv_mul_mem _ hY)
    (LuoDatum.restrictForm_soV_nondegenerate (L := d.luoOf) hW)

/-- The trace form is nondegenerate on the slice (it is `b_V(c ·, ·)` on `so(V)`,
`scaleForm_bV_sliceVLin`). -/
theorem restrictForm_lieSliceV_nondegenerate (hW : IsHypPlane d.QW) :
    (restrictForm (lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient))
      d.bilin).Nondegenerate := by
  change (restrictForm (lieCentralizer d.lieSliceV ((1 : d.ambientˣ) : d.ambient))
    d.bilin).Nondegenerate
  set ι := d.sliceVCentralizerIso
  have hnd' := d.restrictForm_soV_one_scaleForm_nondegenerate hW
  refine ⟨fun Y hY => ι.linEquiv.injective ?_, fun Z hZ => ι.linEquiv.injective ?_⟩
  · rw [map_zero]
    refine hnd'.1 _ fun Z' => ?_
    rw [← ι.linEquiv.apply_symm_apply Z', ι.restrictForm_linEquiv]
    exact hY _
  · rw [map_zero]
    refine hnd'.2 _ fun Y' => ?_
    rw [← ι.linEquiv.apply_symm_apply Y', ι.restrictForm_linEquiv]
    exact hZ _

/-- The regular semisimple set of `so(V)_1` is open. -/
theorem isOpen_setOf_isRegularSS_soV_one :
    IsOpen {Z : ↥(lieCentralizer d.luoOf.soV ((1 : d.luoOf.EndVˣ) : d.luoOf.EndV)) |
      IsRegularSS (lieCentralizer d.luoOf.soV ((1 : d.luoOf.EndVˣ) : d.luoOf.EndV))
        (Z : d.luoOf.EndV)} := by
  rw [d.luoOf.lieCentralizer_soV_one_eq (X := 0) rfl]
  exact d.luoOf.isOpen_setOf_isRegularSS_soV rfl

/-- The regular semisimple set of the slice is open (it corresponds to that of `so(V)`). -/
theorem isOpen_setOf_isRegularSS_lieSliceV :
    IsOpen {Y : ↥(lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient)) |
      IsRegularSS (lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient))
        (Y : d.ambient)} := by
  change IsOpen {Y : ↥(lieCentralizer d.lieSliceV ((1 : d.ambientˣ) : d.ambient)) |
      IsRegularSS (lieCentralizer d.lieSliceV ((1 : d.ambientˣ) : d.ambient)) (Y : d.ambient)}
  set ι := d.sliceVCentralizerIso
  have h := d.isOpen_setOf_isRegularSS_soV_one.preimage ι.continuous_linEquiv
  convert h using 1
  ext Y
  exact (ι.isRegularSS_iff Y Y.property).symm

variable (ψ : NontrivialAddChar F)

/-- **Orbits and `ĵ` of `so(V)` and of the slice correspond**: there is a bijection `M` of
nilpotent orbits, matching the regular ones, with `ĵ_{so(V), b_V}(O, ad_V Y₀) = ĵ_𝔰(M O, Y₀)` for
`Y₀` regular in the slice.  `M` is the inverse of `O ↦ c (ι O)` (`ι = sliceVCentralizerIso`,
`c = 2^{dim V}/4` acting by `nilScale`): `ĵ_{b_V(c·,·)}(ι O, ι Y₀) = ĵ_𝔰(O, Y₀)`
(`CentralizerIso.jHat_map`) and `ĵ_{b_V(c·,·)}(O', X) = ĵ_{b_V}(c O', X)` (`jHat_scale`). -/
theorem exists_nilOrbitEquiv_soV_lieSliceV (hW : IsHypPlane d.QW) :
    ∃ M : NilOrbit (lieGrpCentralizer d.luoOf.SOV (d.luoOf.extLie 0))
        (lieCentralizer d.luoOf.soV (d.luoOf.extLie 0)) ≃
      NilOrbit (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient)),
      (∀ O, M O ∈ NilReg _ _ ↔ O ∈ NilReg _ _) ∧
      ∀ O, ∀ Y₀ ∈ lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient),
        IsRegularSS (lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient)) Y₀ →
        jHat (lieGrpCentralizer d.luoOf.SOV (d.luoOf.extLie 0))
            (lieCentralizer d.luoOf.soV (d.luoOf.extLie 0)) d.luoOf.bV ψ O (d.sliceVLin Y₀) =
          jHat (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
            (lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient)) d.bilin ψ
            (M O) Y₀ := by
  classical
  set c := d.luoOf.scalarUnitV (formConst_ne_zero (Module.finrank F d.V))
  let ι := d.sliceVCentralizerIso
  have hG : ∀ g ∈ d.G, ∀ Y ∈ d.lieSliceV, (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈
      d.lieSliceV := d.conj_mem_lieSliceV
  have hc : ∀ a : d.luoOf.EndV, (c : d.luoOf.EndV) * a = a * c :=
    d.luoOf.scalarUnitV_central _
  have hc𝔤 : ∀ Y ∈ lieCentralizer d.luoOf.soV ((1 : d.luoOf.EndVˣ) : d.luoOf.EndV),
      (c : d.luoOf.EndV) * Y ∈ lieCentralizer d.luoOf.soV ((1 : d.luoOf.EndVˣ) : d.luoOf.EndV) :=
    fun Y hY => d.luoOf.scalarUnitV_mul_mem _ hY
  have hc𝔤' : ∀ Y ∈ lieCentralizer d.luoOf.soV ((1 : d.luoOf.EndVˣ) : d.luoOf.EndV),
      ((c⁻¹ : d.luoOf.EndVˣ) : d.luoOf.EndV) * Y ∈
        lieCentralizer d.luoOf.soV ((1 : d.luoOf.EndVˣ) : d.luoOf.EndV) :=
    fun Y hY => d.luoOf.scalarUnitV_inv_mul_mem _ hY
  have hG₁ : ∀ g ∈ grpCentralizer d.luoOf.SOV 1,
      ∀ Y ∈ lieCentralizer d.luoOf.soV ((1 : d.luoOf.EndVˣ) : d.luoOf.EndV),
      (g : d.luoOf.EndV) * Y * (↑g⁻¹ : d.luoOf.EndV) ∈
        lieCentralizer d.luoOf.soV ((1 : d.luoOf.EndVˣ) : d.luoOf.EndV) := by
    intro g hg Y hY
    rw [grpCentralizer_one] at hg
    rw [mem_lieCentralizer_units_one] at hY ⊢
    exact d.luoOf.conj_mem_soV g hg Y hY
  have hGV : ∀ g ∈ d.luoOf.SOV, ∀ Y ∈ d.luoOf.soV,
      (g : d.luoOf.EndV) * Y * (↑g⁻¹ : d.luoOf.EndV) ∈ d.luoOf.soV := d.luoOf.conj_mem_soV
  have eG := d.luoOf.grpCentralizer_SOV_one_eq (X := d.luoOf.extLie 0) (map_zero _)
  have e𝔤 := d.luoOf.lieCentralizer_soV_one_eq (X := d.luoOf.extLie 0) (map_zero _)
  have hu : ∀ (b : LinearMap.BilinForm F d.luoOf.EndV) O' μ ν,
      IsOrbitMeasure (grpCentralizer d.luoOf.SOV 1)
        (lieCentralizer d.luoOf.soV ((1 : d.luoOf.EndVˣ) : d.luoOf.EndV)) b ψ O' μ →
      IsOrbitMeasure (grpCentralizer d.luoOf.SOV 1)
        (lieCentralizer d.luoOf.soV ((1 : d.luoOf.EndVˣ) : d.luoOf.EndV)) b ψ O' ν → μ = ν := by
    intro b
    rw [eG, e𝔤]
    exact fun _ _ _ h1 h2 => d.luoOf.isOrbitMeasure_unique_soV _ h1 h2
  have hnd : (restrictForm (lieCentralizer d.luoOf.soV ((1 : d.luoOf.EndVˣ) : d.luoOf.EndV))
      d.luoOf.bV).Nondegenerate := by
    rw [Units.val_one, lieCentralizer_one]
    exact LuoDatum.restrictForm_soV_nondegenerate (L := d.luoOf) hW
  let S := nilScaleEquiv (G := grpCentralizer d.luoOf.SOV 1) c hc hc𝔤 hc𝔤'
  let C := nilOrbitCongr eG e𝔤
  let N := ι.nilOrbitEquiv hG
  refine ⟨C.symm.trans (S.symm.trans N.symm), fun O => ?_, fun O Y₀ hY₀ hY₀r => ?_⟩
  · have h1 := ι.nilOrbitEquiv_mem_nilReg_iff hG hGV (N.symm (S.symm (C.symm O)))
    rw [show ι.nilOrbitEquiv hG (N.symm (S.symm (C.symm O))) = S.symm (C.symm O) from
      N.apply_symm_apply _] at h1
    have h2 := nilScale_mem_nilReg_iff c hc hc𝔤 hG₁ (S.symm (C.symm O))
    rw [show nilScale (c : d.luoOf.EndV) hc hc𝔤 (S.symm (C.symm O)) = C.symm O from
      S.apply_symm_apply _] at h2
    have h3 := nilOrbitCongr_mem_nilReg_iff eG e𝔤 (C.symm O)
    rw [show nilOrbitCongr eG e𝔤 (C.symm O) = O from C.apply_symm_apply _] at h3
    exact h1.symm.trans (h2.symm.trans h3.symm)
  · change _ = jHat _ _ d.bilin ψ (N.symm (S.symm (C.symm O))) Y₀
    have hY₀' : Y₀ ∈ lieCentralizer d.lieSliceV ((1 : d.ambientˣ) : d.ambient) := hY₀
    have hY₀r' : IsRegularSS (lieCentralizer d.lieSliceV ((1 : d.ambientˣ) : d.ambient)) Y₀ :=
      hY₀r
    have hX := ι.bijOn.mapsTo hY₀'
    have hXr := (ι.isRegularSS_iff Y₀ hY₀').mpr hY₀r'
    rw [← ι.jHat_map hG ψ (d.restrictForm_soV_one_scaleForm_nondegenerate hW)
      d.isOpen_setOf_isRegularSS_soV_one (hu _) _ Y₀ hY₀' hY₀r',
      show ι.nilOrbitEquiv hG = N from rfl, Equiv.apply_symm_apply,
      jHat_scale ψ c hc hc𝔤 hc𝔤' (d.luoOf.bV_scalarUnitV _) hnd d.isOpen_setOf_isRegularSS_soV_one
        (hu _) _ _ hX hXr, ← nilScaleEquiv_apply c hc hc𝔤 hc𝔤', Equiv.apply_symm_apply,
      ← jHat_nilOrbitCongr eG e𝔤, Equiv.apply_symm_apply]
    rfl

/-- **Orbits and `ĵ` of the slice and of `𝔤` correspond** (`W` a hyperbolic plane): the
inclusion gives a bijection `E` of nilpotent orbits (every nilpotent element of `𝔤` lies in the
slice, `mem_lieSliceV_of_isNilpotent`), matching the regular ones, and
`ĵ_𝔤(E O, Z + Y₀) = ĵ_𝔰(O, Y₀)` for `Z ∈ Lie(A_G)` whenever `O` carries an orbit measure and a
function representing its Fourier transform (`jHat_eq_of_central_in`). -/
theorem exists_nilOrbitEquiv_lieSliceV_lie (hW : IsHypPlane d.QW) :
    ∃ E : NilOrbit (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient)) ≃
      NilOrbit (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient)),
      (∀ O, E O ∈ NilReg _ _ ↔ O ∈ NilReg _ _) ∧
      ∀ O, (∃ μ, IsOrbitMeasure (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
          (lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient)) d.bilin ψ O μ) →
        (∃ j, IsJHat (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
          (lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient)) d.bilin ψ O j) →
        ∀ Z ∈ d.lieCenterW,
        ∀ Y₀ ∈ lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient),
          IsRegularSS (lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient)) (Z + Y₀) →
          jHat (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
              (lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient)) d.bilin ψ (E O)
              (Z + Y₀) =
            jHat (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
              (lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient)) d.bilin ψ O
              Y₀ := by
  classical
  have hss1 : IsSS F (((1 : ↥d.G) : d.ambientˣ) : d.ambient) := by
    have := isSS_algebraMap (F := F) (A := d.ambient) 1
    rw [map_one] at this
    exact this
  have h1G : grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ) = d.G := grpCentralizer_one d.G
  have e1 : lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient) = d.lie := by
    ext Y; exact mem_lieCentralizer_units_one
  have e2 : lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient) = d.lieSliceV := by
    ext Y; exact mem_lieCentralizer_units_one
  have hsum : (lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule =
      d.lieCenterW ⊔ (lieCentralizer d.lieSliceV
        (((1 : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule := by
    rw [e1, e2]; exact d.lie_toSubmodule_eq_lieCenterW_sup
  have hdisj : Disjoint d.lieCenterW (lieCentralizer d.lieSliceV
      (((1 : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule := by
    rw [e2]; exact d.disjoint_lieCenterW_lieSliceV
  have hcen : ∀ Z ∈ d.lieCenterW, ∀ a ∈ lieCentralizer d.lie
      (((1 : ↥d.G) : d.ambientˣ) : d.ambient), Commute Z a := fun Z hZ a ha => by
    rw [e1] at ha; exact d.commute_of_mem_lieCenterW hW hZ ha
  have horth : ∀ Z ∈ d.lieCenterW, ∀ Y ∈ lieCentralizer d.lieSliceV
      (((1 : ↥d.G) : d.ambientˣ) : d.ambient), d.bilin Z Y = 0 := fun Z hZ Y hY => by
    rw [e2] at hY; exact d.bilin_lieCenterW_lieSliceV hZ hY
  have hG𝔪 : ∀ g ∈ grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ),
      ∀ Y ∈ lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient),
      (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈
        lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient) := by
    intro g hg Y hY
    rw [h1G] at hg; rw [e2] at hY ⊢
    exact d.conj_mem_lieSliceV g hg Y hY
  have hG𝔥 : ∀ g ∈ grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ),
      ∀ Y ∈ lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient),
      (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈
        lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient) := by
    intro g hg Y hY
    rw [h1G] at hg; rw [e1] at hY ⊢
    exact d.conj_mem_lie_of_mem g hg Y hY
  have hle : lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient) ≤
      lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient) :=
    fun W hW => mem_of_toSubmodule_eq_sup_right hsum hW
  have hnil : ∀ N ∈ lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient), IsNilpotent N →
      N ∈ lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient) := by
    intro N hN hn
    rw [e1] at hN; rw [e2]
    exact d.mem_lieSliceV_of_isNilpotent hW hN hn
  obtain ⟨E, hE⟩ := exists_nilOrbitEquiv_of_le (G := grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
    hle hnil
  refine ⟨E, fun O => nilOrbitEquiv_mem_nilReg_iff_in hsum hdisj hcen hG𝔪 hG𝔥 E hE O,
    fun O hμ hj Z hZ Y₀ hY₀ hreg => ?_⟩
  exact jHat_eq_of_central_in ψ hsum hdisj hcen (fun Z hZ => d.isSS_of_mem_lieCenterW hW hZ) horth
    (restrictForm_lieCentralizer_nondegenerate d 1 hss1) (d.restrictForm_lieSliceV_nondegenerate hW)
    hG𝔪 (fun O μ ν hμ hν => isOrbitMeasure_unique d ψ 1 hss1 O μ ν hμ hν)
    (isOpen_setOf_isRegularSS_lieCentralizer d 1 hss1) (hE O) hμ hj hZ hY₀ hreg

/-- **(G2) at `x = 1`**: `germ_one_eq_germLie_soV_of_hypW` with `1` in place of `d.diag 1`. -/
theorem germ_one_eq_germLie_soV_of_hypW_one (hW : IsHypPlane d.QW) (χ : CentralCharOn d) :
    ∃ E : NilOrbit (lieGrpCentralizer d.luoOf.SOV (d.luoOf.extLie 0))
        (lieCentralizer d.luoOf.soV (d.luoOf.extLie 0)) ≃
      NilOrbit (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient)),
      (∀ O, E O ∈ NilReg _ _ ↔ O ∈ NilReg _ _) ∧
      ∀ (θ : ↥d.G → ℂ) (τ : ↥d.luoOf.soV → ℂ), IsLieQuasiCharacter d.luoOf.SOV d.luoOf.soV
          d.luoOf.bV ψ τ →
        (∃ U ∈ 𝓝 (0 : ↥d.luoOf.soV), ∀ X ∈ U, IsRegularSS d.luoOf.soV (X : d.luoOf.EndV) →
          ∀ (a : ↥d.AG) (g : ↥d.G), ((g : d.ambientˣ) : d.ambient) =
            expA F ((d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ : ↥d.lieZero) : d.ambient) →
          θ ((a : ↥d.G) * g) = (((χ.toHom a)⁻¹ : Circle) : ℂ) * τ X) →
        (∃ c, HasGermExpansion d.G d.lie d.bilin ψ θ 1 c) ∧
        ∀ O, germ d.G d.lie d.bilin ψ θ 1 (E O) =
          germLie d.luoOf.SOV d.luoOf.soV d.luoOf.bV ψ τ (d.luoOf.extLie 0) O := by
  classical
  obtain ⟨M, hMreg, hMj⟩ := d.exists_nilOrbitEquiv_soV_lieSliceV ψ hW
  obtain ⟨Ec, hEreg, hEj⟩ := d.exists_nilOrbitEquiv_lieSliceV_lie ψ hW
  refine ⟨M.trans Ec, fun O => (hEreg (M O)).trans (hMreg O), fun θ τ hτ hθτ => ?_⟩
  set E := M.trans Ec with hEdef
  have hX₀ : d.luoOf.extLie 0 = 0 := map_zero _
  have hss1 : IsSS F (((1 : ↥d.G) : d.ambientˣ) : d.ambient) := by
    have := isSS_algebraMap (F := F) (A := d.ambient) 1
    rw [map_one] at this
    exact this
  have e1 : lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient) = d.lie := by
    ext Y; exact mem_lieCentralizer_units_one
  have e2 : lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient) = d.lieSliceV := by
    ext Y; exact mem_lieCentralizer_units_one
  have eV : lieCentralizer d.luoOf.soV (d.luoOf.extLie 0) = d.luoOf.soV := by
    rw [← d.luoOf.lieCentralizer_soV_one_eq hX₀, Units.val_one, lieCentralizer_one]
  obtain ⟨c', hc'⟩ := hτ.2 ⟨d.luoOf.extLie 0, by rw [hX₀]; exact d.luoOf.soV.zero_mem⟩
    (by change IsSS F (d.luoOf.extLie 0); rw [hX₀]; exact isSS_zero F)
  replace hc' : HasGermExpansionLie d.luoOf.SOV d.luoOf.soV d.luoOf.bV ψ τ
      (d.luoOf.extLie 0) c' := hc'
  -- regular elements of `so(V)` come from regular elements of the slice
  have hσ : ∀ X ∈ lieCentralizer d.luoOf.soV (d.luoOf.extLie 0),
      IsRegularSS (lieCentralizer d.luoOf.soV (d.luoOf.extLie 0)) X →
      ∃ Y₀ ∈ lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient),
        IsRegularSS (lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient)) Y₀ ∧
        d.sliceVLin Y₀ = X := by
    intro X hX hXr
    rw [eV] at hX hXr
    have hs := d.toSO_symm_pair_zero_mem_lieSliceV ⟨X, hX⟩
    have he := d.sliceVLin_toSO_symm_pair_zero ⟨X, hX⟩
    refine ⟨_, by rw [e2]; exact hs, ?_, he⟩
    rw [e2]
    exact (d.isRegularSS_sliceVLin_iff hs).mp (by rw [he]; exact hXr)
  -- slice orbits carrying an orbit measure and a `ĵ`
  set good : NilOrbit (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
      (lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient)) → Prop :=
    fun O' => (∃ μ, IsOrbitMeasure (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient)) d.bilin ψ O' μ) ∧
      ∃ j, IsJHat (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient)) d.bilin ψ O' j
    with hgood
  have hvan : ∀ O, ¬ good (M O) → ∀ X ∈ lieCentralizer d.luoOf.soV (d.luoOf.extLie 0),
      IsRegularSS (lieCentralizer d.luoOf.soV (d.luoOf.extLie 0)) X →
      jHat (lieGrpCentralizer d.luoOf.SOV (d.luoOf.extLie 0))
        (lieCentralizer d.luoOf.soV (d.luoOf.extLie 0)) d.luoOf.bV ψ O X = 0 := by
    intro O hO X hX hXr
    obtain ⟨Y₀, hY₀, hY₀r, rfl⟩ := hσ X hX hXr
    rw [hMj O Y₀ hY₀ hY₀r]
    exact jHat_eq_zero_of_not_exists ψ (d.restrictForm_lieSliceV_nondegenerate hW)
      d.isOpen_setOf_isRegularSS_lieSliceV hO hY₀ hY₀r
  -- the transported coefficients
  set c : NilOrbit (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient)) → ℂ :=
    fun P => if good (M (E.symm P)) then c' (E.symm P) else 0 with hcdef
  have hcE : ∀ O, c (E O) = if good (M O) then c' O else 0 := fun O => by
    simp only [hcdef, Equiv.symm_apply_apply]
  have hcfin : (Function.support c).Finite := by
    refine (hc'.1.image E).subset fun P hP => ⟨E.symm P, ?_, E.apply_symm_apply P⟩
    by_contra h0
    apply hP
    simp [hcdef, Function.notMem_support.mp h0]
  have hcexp : HasGermExpansion d.G d.lie d.bilin ψ θ 1 c := by
    obtain ⟨U, hU, hθ⟩ := hθτ
    obtain ⟨-, ω', hω', hexp'⟩ := hc'
    obtain ⟨Ua, hUa, hadd⟩ := expA_add_of_commute F (A := d.ambient)
    have hsl : Continuous d.sliceVLin := IsModuleTopology.continuous_of_linearMap d.sliceVLin
    have halg : Continuous (algebraMap F (CliffordAlgebra d.QV)) :=
      IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F (CliffordAlgebra d.QV))
    set Zf : d.ambient → d.ambient :=
      fun Y => ((Y.1, algebraMap F _ (d.cenCoord Y).2) : d.ambient) with hZf
    have hZc : Continuous Zf := _root_.continuous_fst.prodMk
      (halg.comp (_root_.continuous_snd.comp d.continuous_cenCoord))
    have hZ0 : Zf 0 = 0 := by simp [hZf, d.cenCoord_zero]
    have hZt : Tendsto Zf (𝓝 0) (𝓝 0) := by
      have := hZc.tendsto 0; rwa [hZ0] at this
    have hwt : Tendsto (fun Y : d.ambient => (Y.1, (d.cenCoord Y).2)) (𝓝 0) (𝓝 0) := by
      have := (_root_.continuous_fst.prodMk
        (_root_.continuous_snd.comp d.continuous_cenCoord)).tendsto (0 : d.ambient)
      simp only [Function.comp_apply, Prod.fst_zero, d.cenCoord_zero, Prod.snd_zero,
        Prod.mk_zero_zero] at this
      exact this
    have hst : Tendsto d.sliceVLin (𝓝 0) (𝓝 0) := (map_zero d.sliceVLin) ▸ hsl.tendsto 0
    have hYt : Tendsto (fun Y => Y - Zf Y) (𝓝 0) (𝓝 0) := by
      have : Tendsto (fun Y => Y - Zf Y) (𝓝 0) (𝓝 (0 - Zf 0)) :=
        (continuous_id.sub hZc).tendsto 0
      rwa [hZ0, sub_zero] at this
    obtain ⟨t, ht, htU⟩ : ∃ t ∈ 𝓝 ((0 : ↥d.luoOf.soV) : d.luoOf.EndV), Subtype.val ⁻¹' t ⊆ U := by
      rw [Topology.IsInducing.subtypeVal.nhds_eq_comap] at hU
      exact Filter.mem_comap.mp hU
    have hall := (hZt.eventually ((Filter.eventually_mem_set.mpr hUa).and
        (d.eventually_centralChar_expA χ))).and
      ((hwt.eventually (d.eventually_expA_pair_algebraMap_mem_AG hW)).and
        ((hst.eventually ((Filter.eventually_mem_set.mpr ht).and
          (Filter.eventually_mem_set.mpr hω'))).and
          (hYt.eventually (Filter.eventually_mem_set.mpr hUa))))
    refine ⟨hcfin, _, hall, fun Y hYω hY hYr y hy => ?_⟩
    obtain ⟨⟨hZUa, hχ⟩, hAG, ⟨hst', hsω⟩, hY0Ua⟩ := hYω
    have hYl : Y ∈ d.lie := mem_lieCentralizer_units_one.mp hY
    obtain ⟨h0, hdec⟩ := d.slice_decomp_of_mem_lie hYl
    set Y₀ : d.ambient := ((0, Y.2 - algebraMap F _ (d.cenCoord Y).2) : d.ambient) with hY₀def
    have hYZ : Y = Zf Y + Y₀ := hdec
    have hZW : Zf Y ∈ d.lieCenterW := d.mem_lieCenterW.2 ⟨hYl.1, _, rfl⟩
    have hY₀s : Y₀ ∈ d.lieSliceV := ⟨h0, rfl⟩
    have hY₀1 : Y₀ ∈ lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient) := by
      rw [e2]; exact hY₀s
    have hY₀lie : Y₀ ∈ d.lie := d.lieZero_le_lie (d.lieSliceV_le_lieZero hY₀s)
    have hsY : d.sliceVLin Y₀ = d.sliceVLin Y := by
      rw [sliceVLin_apply, sliceVLin_apply]
      change adV d.QV (Y.2 - algebraMap F _ (d.cenCoord Y).2) = _
      rw [map_sub, adV_algebraMap, sub_zero]
    have hle : lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient) ≤
        lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient) := by
      rw [e1, e2]; exact fun W hW => d.lieZero_le_lie (d.lieSliceV_le_lieZero hW)
    have hreg : IsRegularSS (lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient))
        (Zf Y + Y₀) := hYZ ▸ hYr
    have hY₀r1 : IsRegularSS (lieCentralizer d.lieSliceV (((1 : ↥d.G) : d.ambientˣ) : d.ambient))
        Y₀ :=
      isRegularSS_of_central_add_in hle
        (fun a ha => d.commute_of_mem_lieCenterW hW hZW (mem_lieCentralizer_units_one.mp ha))
        (d.commute_of_mem_lieCenterW hW hZW hY₀lie)
        (d.isSS_of_mem_lieCenterW hW (d.lieCenterW.neg_mem hZW)) hreg
    have hXV : d.sliceVLin Y ∈ d.luoOf.soV := hsY ▸ d.sliceVLin_mem_soV hY₀s
    set X : ↥d.luoOf.soV := ⟨d.sliceVLin Y, hXV⟩ with hXdef
    have hXr : IsRegularSS d.luoOf.soV (X : d.luoOf.EndV) := by
      change IsRegularSS d.luoOf.soV (d.sliceVLin Y)
      rw [← hsY]
      exact (d.isRegularSS_sliceVLin_iff hY₀s).mpr (by rw [e2] at hY₀r1; exact hY₀r1)
    have hσX : ((d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ : ↥d.lieZero) : d.ambient) = Y₀ :=
      d.eq_of_sliceVLin_eq (d.toSO_symm_pair_zero_mem_lieSliceV X) hY₀s
        ((d.sliceVLin_toSO_symm_pair_zero X).trans hsY.symm)
    have hY₀Ua : Y₀ ∈ Ua := by
      have : Y - Zf Y = Y₀ := sub_eq_iff_eq_add'.mpr hYZ
      rw [← this]; exact hY0Ua
    obtain ⟨a, haAG, ha⟩ := hAG hYl.1
    have ha' : ((a : d.ambientˣ) : d.ambient) = expA F (Zf Y) := ha
    have hχa : χ.toHom ⟨a, haAG⟩ = 1 := hχ ⟨a, haAG⟩ ha'
    have hexpY : expA F Y = expA F (Zf Y) * expA F Y₀ := by
      conv_lhs => rw [hYZ]
      exact hadd _ hZUa _ hY₀Ua (d.commute_of_mem_lieCenterW hW hZW hY₀lie)
    set g : ↥d.G := a⁻¹ * y
    have hg : ((g : d.ambientˣ) : d.ambient) =
        expA F ((d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ : ↥d.lieZero) : d.ambient) := by
      have e : ((g : d.ambientˣ) : d.ambient) =
          (((a : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) * ((y : d.ambientˣ) : d.ambient) := rfl
      rw [e, hy, hσX, show (((1 : ↥d.G) : d.ambientˣ) : d.ambient) = 1 from rfl, one_mul, hexpY,
        ← ha', ← mul_assoc, Units.inv_mul, one_mul]
    have hyg : y = ((⟨a, haAG⟩ : ↥d.AG) : ↥d.G) * g := by simp [g]
    have hXU : X ∈ U := htU (show (X : d.luoOf.EndV) ∈ t from hst')
    have hXm : (X : d.luoOf.EndV) ∈ lieCentralizer d.luoOf.soV (d.luoOf.extLie 0) := by
      rw [eV]; exact X.property
    have hXr0 : IsRegularSS (lieCentralizer d.luoOf.soV (d.luoOf.extLie 0)) (X : d.luoOf.EndV) := by
      rw [eV]; exact hXr
    rw [hyg, hθ X hXU hXr ⟨a, haAG⟩ g hg, hχa, inv_one, Circle.coe_one, one_mul,
      hexp' (X : d.luoOf.EndV) hsω hXm hXr0 X
        (by rw [hX₀]; exact (zero_add (X : d.luoOf.EndV)).symm),
      ← finsum_comp_equiv E]
    refine finsum_congr fun O => ?_
    rw [hcE]
    by_cases hgO : good (M O)
    · simp only [hgO, ↓reduceIte]
      congr 1
      have hj := hEj (M O) hgO.1 hgO.2 (Zf Y) hZW Y₀ hY₀1 hreg
      rw [← hYZ] at hj
      rw [show E O = Ec (M O) from rfl, hj, ← hMj O Y₀ hY₀1 hY₀r1, hsY]
    · simp only [hgO, ↓reduceIte, zero_mul]
      rw [hvan O hgO _ hXm hXr0, mul_zero]
  refine ⟨⟨c, hcexp⟩, fun O => ?_⟩
  by_cases hO : O ∈ NilReg (lieGrpCentralizer d.luoOf.SOV (d.luoOf.extLie 0))
      (lieCentralizer d.luoOf.soV (d.luoOf.extLie 0))
  · have hEO : E O ∈ NilReg _ _ := ((hEreg (M O)).trans (hMreg O)).mpr hO
    change germ d.G d.lie d.bilin ψ θ 1 (E O) = _
    rw [germ_eq_of_hasGermExpansion d ψ hss1 hcexp hEO, hcE]
    have hex : ∃ c, HasGermExpansionLie d.luoOf.SOV d.luoOf.soV d.luoOf.bV ψ τ
        (d.luoOf.extLie 0) c := ⟨c', hc'⟩
    have hgl : germLie d.luoOf.SOV d.luoOf.soV d.luoOf.bV ψ τ (d.luoOf.extLie 0) O = c' O := by
      simp only [germLie, hO, hex, ↓reduceIte, ↓reduceDIte]
      exact LuoDatum.germLie_unique_SOV hW ψ τ hX₀ _ _ hex.choose_spec hc' O hO
    rw [hgl]
    split_ifs with hgO
    · rfl
    · -- `ĵ(O, ·) = 0` on the regular set, so `c'` with `c'_O := 0` is an expansion too
      obtain ⟨hfin, ω, hω, hexp⟩ := id hc'
      have hc'' : HasGermExpansionLie d.luoOf.SOV d.luoOf.soV d.luoOf.bV ψ τ (d.luoOf.extLie 0)
          (Function.update c' O 0) := by
        refine ⟨hfin.subset fun O₁ hO₁ => ?_, ω, hω, fun Y hYω hY hYr Z hZ => ?_⟩
        · by_cases h : O₁ = O
          · subst h; simp at hO₁
          · simpa [Function.update_of_ne h] using hO₁
        · rw [hexp Y hYω hY hYr Z hZ]
          refine finsum_congr fun O₁ => ?_
          by_cases h : O₁ = O
          · subst h; rw [hvan O₁ hgO Y hY hYr, mul_zero, mul_zero]
          · simp [Function.update_of_ne h]
      have := LuoDatum.germLie_unique_SOV hW ψ τ hX₀ _ _ hc' hc'' O hO
      simpa using this.symm
  · change germ d.G d.lie d.bilin ψ θ 1 (Ec (M O)) = _
    rw [germ_of_not_mem (fun h => hO (((hEreg (M O)).trans (hMreg O)).mp h))]
    simp [germLie, hO]

/-- **(G2) germ transport**: if `θ(a e^{σX}) = χ(a)⁻¹ τ(X)` for `X` regular in a neighbourhood of
`0` in `so(V)` and `a ∈ A_G(F)`, and `τ` is a quasi-character on `so(V)`, then `θ` has a local
expansion at `1` and `c_{θ, E O}(1) = c_{τ, O}(0)` for a bijection `E` of nilpotent orbits
matching the regular ones. -/
theorem germ_one_eq_germLie_soV_of_hypW (hW : IsHypPlane d.QW) (χ : CentralCharOn d) :
    ∃ E : NilOrbit (lieGrpCentralizer d.luoOf.SOV (d.luoOf.extLie 0))
        (lieCentralizer d.luoOf.soV (d.luoOf.extLie 0)) ≃
      NilOrbit (grpCentralizer d.G ((d.diag 1 : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((d.diag 1 : ↥d.G) : d.ambientˣ) : d.ambient)),
      (∀ O, E O ∈ NilReg _ _ ↔ O ∈ NilReg _ _) ∧
      ∀ (θ : ↥d.G → ℂ) (τ : ↥d.luoOf.soV → ℂ), IsLieQuasiCharacter d.luoOf.SOV d.luoOf.soV
          d.luoOf.bV ψ τ →
        (∃ U ∈ 𝓝 (0 : ↥d.luoOf.soV), ∀ X ∈ U, IsRegularSS d.luoOf.soV (X : d.luoOf.EndV) →
          ∀ (a : ↥d.AG) (g : ↥d.G), ((g : d.ambientˣ) : d.ambient) =
            expA F ((d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ : ↥d.lieZero) : d.ambient) →
          θ ((a : ↥d.G) * g) = (((χ.toHom a)⁻¹ : Circle) : ℂ) * τ X) →
        (∃ c, HasGermExpansion d.G d.lie d.bilin ψ θ (d.diag 1) c) ∧
        ∀ O, germ d.G d.lie d.bilin ψ θ (d.diag 1) (E O) =
          germLie d.luoOf.SOV d.luoOf.soV d.luoOf.bV ψ τ (d.luoOf.extLie 0) O := by
  rw [map_one d.diag]
  exact d.germ_one_eq_germLie_soV_of_hypW_one ψ hW χ

end GGPData

end GSpinGGP
