/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ThetaF
import GSpinGGP.GGP.LeviTransport
import GSpinGGP.Foundations.OrthogonalExp
import GSpinGGP.GGP.SpecialK
import GSpinGGP.GGP.SpecialLatticeMax

/-!
# Automorphisms of `G = GSpin(W) × GSpin(V)` induced by isometries, and transport of `θ_f`

A pair of orthogonal automorphisms `φW : O(W)`, `φV : O(V)` (in general with determinant `±1`, so
not necessarily in `SO`) induces topological group automorphisms `GSpin.isomAut` of `GSpin(W)` and
`GSpin(V)` (via `GSpin.map`, `Foundations/GSpin.lean`), hence a topological group automorphism
  (in general outer, acting as conjugation by `Pin(W) × Pin(V)`).

This file develops the transport of harmonic-analytic objects on `G(F)` along `d.isomAut φW φV`:
* `GSpin.isomAut`, `GGPData.isomAut`: the topological group automorphisms; `isomAut_scalarPair`
  (fixes the central scalars pointwise, hence fixes `A_G(F)` pointwise off hyperbolic planes).
* `map_isomAut_haar`: `d.isomAut φW φV` preserves `Measure.haar` on `G(F)`.  Proof: `(φW², φV²)`
  has determinant `1` (`det_sq_eq_one_of_isOrthogonal`), hence lifts to an element of `G(F)`
  (`gspin_specP_surjective_SO`), so `(d.isomAut φW φV)²` is inner conjugation, which preserves
  Haar measure (`isMulRightInvariant_haar_G`); since `mulEquivHaarChar ≥ 0`, its modulus is `1`.
* `isStronglyCuspidal_comp_isomAut`, `comp_isomAut_mem_scuspTestFn`: `d.isomAut φW φV` carries
  parabolic subgroups to parabolic subgroups (`IsotropicFlag.map`), preserving strong cuspidality
  and (off hyperbolic planes) `ScuspTestFn d χ`.
* `SpecialLattice.IsAdapted.map`, `FlagLeviDatum.mapIsom`, `ReducedLeviDatum.mapIsom`:
  transport of adapted special lattices (`SpecialLattice.map`, `GGP/SpecialLatticeMax.lean`),
  reduced Levi data, special compact subgroups, `IsMx`, `d_c t`, `v_M`, and `thetaFBP`
  (`thetaFBP_mapIsom`).
* `thetaF_comp_isomAut_of_cusp` and `thetaF_comp_isomAut`: for strongly cuspidal `f ∈ C_c^∞(G(F))`
  (via `waldspurger2010_lemme_5_3`, `thetaF_eq_thetaFBP`), and for `f ∈ ScuspTestFn d χ` off
  hyperbolic planes (via the cutoff `agCutoff`, `TraceFormula/ThetaF.lean`),
  `thetaF d (f ∘ d.isomAut φW φV) g = thetaF d f (d.isomAut φW φV g)`.
-/

noncomputable section

open MeasureTheory Topology Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

section GSpinAut

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
variable {Q : QuadraticForm K V}

/-- **Automorphism of `GSpin(Q)` induced by an isometry `φ : O(V, Q)`** (via `GSpin.map`,
Thesis §5.1.2; in general outer when `det φ = -1`). -/
def GSpin.isomMulEquiv (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) : GSpin Q ≃* GSpin Q where
  toFun := GSpin.map φ.toIsometry hQ
  invFun := GSpin.map φ.symm.toIsometry hQ
  left_inv g := GSpin.map_symm_map φ hQ hQ g
  right_inv g := GSpin.map_symm_map φ.symm hQ hQ g
  map_mul' := map_mul (GSpin.map φ.toIsometry hQ)

/-- `specP` conjugates by `φ` under `GSpin.isomMulEquiv`. -/
theorem specP_isomMulEquiv (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) (g : GSpin Q) (v : V) :
    specP Q (GSpin.isomMulEquiv hQ φ g) (φ v) = φ (specP Q g v) := by
  sorry

/-- `GSpin.isomMulEquiv` fixes central scalars pointwise. -/
theorem isomMulEquiv_scalarGSpin (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) (c : Kˣ) :
    GSpin.isomMulEquiv hQ φ (scalarGSpin Q c) = scalarGSpin Q c := by
  sorry

/-- `GSpin.isomMulEquiv` carries `flagStab Fl` onto `flagStab (Fl.map φ)`. -/
theorem isomMulEquiv_mem_flagStab_map_iff (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q)
    (Fl : IsotropicFlag Q) (g : GSpin Q) :
    GSpin.isomMulEquiv hQ φ g ∈ flagStab (Fl.map φ) ↔ g ∈ flagStab Fl := by
  sorry

/-- `GSpin.isomMulEquiv` carries `flagUnip Fl` onto `flagUnip (Fl.map φ)`. -/
theorem isomMulEquiv_mem_flagUnip_map_iff (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q)
    (Fl : IsotropicFlag Q) (g : GSpin Q) :
    GSpin.isomMulEquiv hQ φ g ∈ flagUnip (Fl.map φ) ↔ g ∈ flagUnip Fl := by
  sorry

end GSpinAut

section GSpinAutTop

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
  [TopologicalSpace V] [IsModuleTopology F V]
variable {Q : QuadraticForm F V}

/-- **Topological group automorphism of `GSpin(Q)(F)` induced by an isometry `φ : O(V, Q)`**. -/
def GSpin.isomAut (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) : GSpin Q ≃ₜ* GSpin Q where
  toMulEquiv := GSpin.isomMulEquiv hQ φ
  continuous_toFun := GSpin.continuous_map φ.toIsometry hQ
  continuous_invFun := GSpin.continuous_map φ.symm.toIsometry hQ

end GSpinAutTop

section SpecialLatticeMap

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {V : Type*} [AddCommGroup V] [Module F V]

theorem SpecialLattice.IsAdapted.map {Q : QuadraticForm F V} {S : SpecialLattice Q}
    {ι : Type*} {b : Basis ι F V} {wt : ι → ℤ} (hS : S.IsAdapted b wt)
    (φ : Q.IsometryEquiv Q) :
    (S.map φ).IsAdapted (b.map φ.toLinearEquiv) wt := by
  sorry

end SpecialLatticeMap

namespace GGPData

section GAut

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F)

/-- **Topological group automorphism of `G = GSpin(W) × GSpin(V)` induced by isometries
`φW : O(W)`, `φV : O(V)`** (in general outer when `det φW = -1` or `det φV = -1`). -/
def isomAut (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) :
    ↥d.G ≃ₜ* ↥d.G where
  toFun g := d.pair (GSpin.isomAut d.nondeg φW (d.fst g), GSpin.isomAut d.nondeg_QV φV (d.snd g))
  invFun g :=
    d.pair (GSpin.isomAut d.nondeg φW.symm (d.fst g), GSpin.isomAut d.nondeg_QV φV.symm (d.snd g))
  left_inv g := d.G_ext (GSpin.map_symm_map φW d.nondeg d.nondeg _)
    (GSpin.map_symm_map φV d.nondeg_QV d.nondeg_QV _)
  right_inv g := d.G_ext (GSpin.map_symm_map φW.symm d.nondeg d.nondeg _)
    (GSpin.map_symm_map φV.symm d.nondeg_QV d.nondeg_QV _)
  map_mul' g h := d.G_ext (by simp [fst_pair]) (by simp [snd_pair])
  continuous_toFun := d.continuous_pair.comp
    (((GSpin.isomAut d.nondeg φW).continuous.comp d.continuous_fst).prodMk
      ((GSpin.isomAut d.nondeg_QV φV).continuous.comp d.continuous_snd))
  continuous_invFun := d.continuous_pair.comp
    (((GSpin.isomAut d.nondeg φW.symm).continuous.comp d.continuous_fst).prodMk
      ((GSpin.isomAut d.nondeg_QV φV.symm).continuous.comp d.continuous_snd))

/-- `d.isomAut φW φV` fixes scalar pairs pointwise. -/
theorem isomAut_scalarPair (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (c₁ c₂ : Fˣ) : d.isomAut φW φV (d.scalarPair c₁ c₂) = d.scalarPair c₁ c₂ := by
  sorry

/-- Off hyperbolic planes, `d.isomAut φW φV` fixes `A_G(F)` pointwise. -/
theorem isomAut_eq_self_of_mem_AG (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) {a : ↥d.G} (ha : a ∈ d.AG) :
    d.isomAut φW φV a = a := by
  sorry

/-- `d.isomAut φW φV` preserves the regular semisimple set `G_reg(F)`. -/
theorem isomAut_mem_regularSet_iff (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (g : ↥d.G) : d.isomAut φW φV g ∈ regularSet d.G d.lie ↔ g ∈ regularSet d.G d.lie := by
  sorry

end GAut

section PAdicTransport

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F)

/-- **`d.isomAut φW φV` preserves `Measure.haar` on `G(F)`**: its square is inner conjugation
(`det_sq_eq_one_of_isOrthogonal`, `gspin_specP_surjective_SO`), which preserves Haar measure
(`isMulRightInvariant_haar_G`), so its Haar modulus is `1`. -/
theorem map_isomAut_haar (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) :
    (Measure.haar : Measure ↥d.G).map (d.isomAut φW φV) = Measure.haar := by
  sorry

/-- `d.isomAut φW φV` preserves `IsStronglyCuspidal` on `G(F)`. -/
theorem isStronglyCuspidal_comp_isomAut (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {f : ↥d.G → ℂ} (hf : IsStronglyCuspidal d f) :
    IsStronglyCuspidal d (f ∘ d.isomAut φW φV) := by
  sorry

/-- `d.isomAut φW φV` preserves `IsStronglyCuspidalInline` on `G(F)`. -/
theorem isStronglyCuspidalInline_comp_isomAut (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {f : ↥d.G → ℂ} (hf : IsStronglyCuspidalInline d f) :
    IsStronglyCuspidalInline d (f ∘ d.isomAut φW φV) := by
  sorry

/-- `d.isomAut φW φV` preserves `testFunctions ↥d.G`. -/
theorem comp_isomAut_mem_testFunctions (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {f : ↥d.G → ℂ} (hf : f ∈ testFunctions ↥d.G) :
    f ∘ d.isomAut φW φV ∈ testFunctions ↥d.G := by
  sorry

/-- Off hyperbolic planes, `d.isomAut φW φV` preserves `ScuspTestFn d χ`. -/
theorem comp_isomAut_mem_scuspTestFn (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) {χ : CentralCharOn d}
    {f : ↥d.G → ℂ} (hf : f ∈ ScuspTestFn d χ) :
    f ∘ d.isomAut φW φV ∈ ScuspTestFn d χ := by
  sorry

/-- **Image of a flag Levi datum under `(φW, φV)`** (generalizing `FlagLeviDatum.conjV`). -/
def FlagLeviDatum.mapIsom {d : GGPData F} (L : d.FlagLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) : d.FlagLeviDatum where
  FW := L.FW.map φW
  FV := L.FV.map φV
  ιW := L.ιW
  ιV := L.ιV
  bW := L.bW.map φW.toLinearEquiv
  wtW := L.wtW
  bV := L.bV.map φV.toLinearEquiv
  wtV := L.wtV
  hsW := L.hsW.map φW
  hsV := L.hsV.map φV

/-- **Image of a reduced Levi datum under `(φW, φV)`**. -/
def ReducedLeviDatum.mapIsom {d : GGPData F} (L : d.ReducedLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) : d.ReducedLeviDatum where
  toFlagLeviDatum := L.toFlagLeviDatum.mapIsom φW φV
  reducedW := by sorry
  reducedV := by sorry

/-- `L.mapIsom φW φV` is `M(α(g))` whenever `L` is `M(g)`. -/
theorem ReducedLeviDatum.isMx_mapIsom {d : GGPData F} {L : d.ReducedLeviDatum}
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) {g : ↥d.G} (hL : L.IsMx g) :
    (L.mapIsom φW φV).IsMx (d.isomAut φW φV g) := by
  sorry

/-- **Transport of `thetaFBP` along `d.isomAut φW φV`**: for any reduced Levi datum `L`,
special good compact subgroup `K`, and regular `g ∈ L.M`, `thetaFBP` for the transported
presentation at `α(g)` equals `thetaFBP` of `f ∘ α` at `g`. -/
theorem ReducedLeviDatum.thetaFBP_mapIsom {d : GGPData F} (L : d.ReducedLeviDatum)
    (K : d.GoodK L.toFlagLeviDatum) (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) (hK : K.IsSpecial) :
    ∃ K' : d.GoodK (L.mapIsom φW φV).toFlagLeviDatum, K'.IsSpecial ∧
      ∀ (f : ↥d.G → ℂ) {g : ↥d.G}, g ∈ regularSet d.G d.lie → g ∈ L.M →
        (L.mapIsom φW φV).thetaFBP K' f (d.isomAut φW φV g) =
          L.thetaFBP K (f ∘ d.isomAut φW φV) g := by
  sorry

/-- **Transport of `thetaF` along `d.isomAut φW φV`** for strongly cuspidal `f ∈ C_c^∞(G(F))`
(via `thetaF_eq_thetaFBP` and `waldspurger2010_lemme_5_3`):
`thetaF d (f ∘ d.isomAut φW φV) g = thetaF d f (d.isomAut φW φV g)`. -/
theorem thetaF_comp_isomAut_of_cusp (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {f : ↥d.G → ℂ} (hf : f ∈ testFunctions ↥d.G)
    (hcusp : IsStronglyCuspidalInline d f) (g : ↥d.G) :
    thetaF d (f ∘ d.isomAut φW φV) g = thetaF d f (d.isomAut φW φV g) := by
  sorry

/-- **Transport of `thetaF` along `d.isomAut φW φV`** for `f ∈ ScuspTestFn d χ` (off hyperbolic
planes): `thetaF d (f ∘ d.isomAut φW φV) g = thetaF d f (d.isomAut φW φV g)`. -/
theorem thetaF_comp_isomAut (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) {χ : CentralCharOn d}
    {f : ↥d.G → ℂ} (hf : f ∈ ScuspTestFn d χ) (g : ↥d.G) :
    thetaF d (f ∘ d.isomAut φW φV) g = thetaF d f (d.isomAut φW φV g) := by
  sorry

end PAdicTransport

end GGPData

end GSpinGGP
