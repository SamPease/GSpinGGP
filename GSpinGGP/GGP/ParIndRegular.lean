/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CompactExhaustion
import GSpinGGP.Foundations.RegularQuotient
import GSpinGGP.GGP.Contraction
import GSpinGGP.GGP.Levi
import GSpinGGP.HarmonicAnalysis.UnitaryIndRegular
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

/-!
# Parabolic induction preserves temperedness

If the inducing representation `σ` of the Levi quotient `M = P/U` is weakly contained in the
regular representation `λ_M`, then `i_P^G(σ)` is weakly contained in `λ_G` (Beuzart-Plessis,
Astérisque 418, §2.3, p. 44: "It is a tempered representation of `G(F)`"; Waldspurger 2003,
Lemme III.2.3, for `F` non-archimedean).  These sources define temperedness by a bound on matrix
coefficients; what is proved here is the corresponding statement for weak containment in the regular
representation, the form used in `IsTempered` (see its docstring for the relation).

## Main results

* `GGPData.weaklyContainedIn_parInd_of_isCoeffLimit_one`: the statement over every local field,
  given that the trivial representation of the unipotent radical `U` is weakly contained in `λ_U`.
* `GGPData.isCoeffLimit_one_whittU`: this holds for `F` non-archimedean, since every compact subset
  of `U` lies in a compact open subgroup.
* `GGPData.weaklyContainedIn_parInd`: the statement for `F` non-archimedean.

## Method

`σ` is weakly contained in `λ_{P/U}`, whose inflation to `P` is weakly contained in `λ_P` because
the trivial representation of `U` is weakly contained in `λ_U` (`WeaklyContainedIn.comap_mk`).
Unitary induction preserves weak containment in the regular representation
(`weaklyContainedIn_unitaryInd`).  An element of `G` that contracts `U`
(`GGPData.exists_tendsto_conj_whittB`) gives the compact open subgroups of `U`
(`exists_isOpen_isCompact_subgroup_of_tendsto_conj`).

For `F` real or complex, `U` is a nilpotent Lie group, hence amenable, so the hypothesis of the
first theorem holds as well; only this last point is specific to the non-archimedean case here.
-/

noncomputable section

open MeasureTheory Topology Filter

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

/-- The unipotent radical `U`, as a subgroup of `P`, is locally compact. -/
instance locallyCompactSpace_whittU_subgroupOf (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) :
    LocallyCompactSpace ↥((d.whittU FW FV).subgroupOf (d.whittB FW FV)) :=
  (d.isClosed_whittU_subgroupOf FW FV).locallyCompactSpace

variable {d} in
/-- **Parabolic induction preserves weak containment in the regular representation**, over every
local field, given that the trivial representation of `U` is weakly contained in `λ_U` (the constant
function `1` on `U` is a limit, uniformly on compact sets, of sums of diagonal coefficients of
`λ_U`). -/
theorem weaklyContainedIn_parInd_of_isCoeffLimit_one (D : d.ParIndData)
    (hU : IsCoeffLimit (leftRegular ↥((d.whittU D.FW D.FV).subgroupOf (d.whittB D.FW D.FV)))
      fun _ => 1)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV))) :
    WeaklyContainedIn (d.parInd D) (leftRegular ↥d.G) :=
  weaklyContainedIn_unitaryInd D.toIwasawaDecomp (hσ.comap_mk hU)

/-- **The unipotent radical is exhausted by compact open subgroups** for `F` non-archimedean, so the
trivial representation of `U` is weakly contained in `λ_U`. -/
theorem isCoeffLimit_one_whittU [IsUltrametricDist F] (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) :
    IsCoeffLimit (leftRegular ↥((d.whittU FW FV).subgroupOf (d.whittB FW FV))) fun _ => 1 := by
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨c, hc⟩ := d.exists_tendsto_conj_whittB FW FV
  -- `c` contracts `U` to `1`
  have hc1 : ∀ u ∈ d.whittU FW FV, Tendsto (fun k : ℕ => c ^ k * u * (c ^ k)⁻¹) atTop (𝓝 1) := by
    obtain ⟨L, hL⟩ := hc 1 (one_mem _)
    have h1 : L = 1 := tendsto_nhds_unique (hL 1 (one_mem _)) (by simp)
    intro u hu
    simpa [h1] using hL u hu
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe (d.whittU_le_whittB FW FV)
  refine isCoeffLimit_one_of_forall_exists_subgroup fun C hC => ?_
  obtain ⟨V, hVo, hVc, hCV⟩ := exists_isOpen_isCompact_subgroup_of_tendsto_conj
    (d.isClosed_whittU FW FV) hc1 (hC.image e.continuous)
  exact ⟨V.comap e.toMonoidHom, hVo.preimage e.continuous,
    e.toHomeomorph.isCompact_preimage.2 hVc, fun u hu => hCV ⟨u, hu, rfl⟩⟩

variable {d} in
/-- **A representation parabolically induced from a tempered one is tempered** (Beuzart-Plessis,
Astérisque 418, §2.3, p. 44; Waldspurger 2003, Lemme III.2.3), for `F` non-archimedean.  The sources
define temperedness by a bound on matrix coefficients; proved here is the weak-containment form: if
`σ` is weakly contained in `λ_M`, then `i_P^G(σ)` is weakly contained in `λ_G`.  No
irreducibility or admissibility is assumed. -/
theorem weaklyContainedIn_parInd [IsUltrametricDist F] (D : d.ParIndData)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV))) :
    WeaklyContainedIn (d.parInd D) (leftRegular ↥d.G) :=
  weaklyContainedIn_parInd_of_isCoeffLimit_one D (d.isCoeffLimit_one_whittU D.FW D.FV) hσ

end GGPData

end GSpinGGP
