/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.Levi
import GSpinGGP.HarmonicAnalysis.ParabolicQuotient
import GSpinGGP.Foundations.OpenQuotientSection
import GSpinGGP.Foundations.RegularQuotient

/-!
# Temperedness and central action of representations induced from a Levi quotient

For `R : ParQuot G M`, that is a cocompact `P ⊆ G` with an open projection `q : P → M`:

* `ParQuot.weaklyContainedIn_ind`: if `τ` is weakly contained in the regular representation of `M`
  and `1` is weakly contained in the regular representation of `ker q`, then `R.ind τ` is weakly
  contained in the regular representation of `G`;
* `ParQuot.ind_rho_eq_smul_of_mem_center`: a central element `a ∈ P` which acts on `τ` through `q`
  by a scalar acts on `R.ind τ` by the same scalar.

Unified: no field occurs.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology

namespace GSpinGGP

universe u

namespace ParQuot

variable {G M : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [(haar : Measure G).IsMulRightInvariant]
  [Group M] [TopologicalSpace M]

/-- **Induction from a Levi quotient preserves weak containment in the regular representation**, if
`1 ≺ λ_U` for the kernel `U` of the projection `q : P → M`. -/
theorem weaklyContainedIn_ind [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (R : ParQuot G M)
    {U : Subgroup G} (hU : ∀ p : ↥R.P, R.q p = 1 ↔ (p : G) ∈ U) (hUc : IsClosed (U : Set G))
    (h1 : ∀ [LocallyCompactSpace ↥(U.subgroupOf R.P)],
      IsCoeffLimit (leftRegular ↥(U.subgroupOf R.P)) fun _ => 1)
    {τ : UnitaryRep M} (hτ : WeaklyContainedIn τ (leftRegular M)) :
    WeaklyContainedIn (R.ind τ) (leftRegular G) := by
  have : LocallyCompactSpace ↥R.P := R.isClosed_P.locallyCompactSpace
  have hker : R.q.ker = U.subgroupOf R.P := Subgroup.ext hU
  have : (U.subgroupOf R.P).Normal := hker ▸ R.q.normal_ker
  have hc : IsClosed ((U.subgroupOf R.P : Subgroup ↥R.P) : Set ↥R.P) :=
    hUc.preimage continuous_subtypeVal
  have : LocallyCompactSpace ↥(U.subgroupOf R.P) := hc.locallyCompactSpace
  borelize (↥R.P ⧸ U.subgroupOf R.P)
  obtain ⟨e, he⟩ := exists_continuousMulEquiv_of_isOpenQuotientMap
    (f := QuotientGroup.mk' (U.subgroupOf R.P)) QuotientGroup.isOpenQuotientMap_mk
    R.isOpenQuotientMap_q fun p => (QuotientGroup.eq_one_iff p).trans (hU p).symm
  have h2 := ((weaklyContainedIn_comapCME_iff e τ).2 hτ).comap_mk h1
  refine weaklyContainedIn_unitaryInd R.toIwasawaDecomp
    (h2.of_isometry (π' := τ.comap R.q R.isOpenQuotientMap_q.continuous) LinearIsometry.id
      fun p v => ?_)
  exact congrArg (fun m => τ.ρ m v) (he p).symm

/-- A central element `a ∈ P` which acts on `τ ∘ q` by a scalar acts on `R.ind τ` by the same
scalar. -/
theorem ind_rho_eq_smul_of_mem_center (R : ParQuot G M) {τ : UnitaryRep M} {a : G}
    (ha : a ∈ Subgroup.center G) (haP : a ∈ R.P) {z : ℂ} (h : τ.ρ (R.q ⟨a, haP⟩) = z • 1) :
    (R.ind τ).ρ a = z • 1 :=
  unitaryInd_rho_eq_smul_of_mem_center R.toIwasawaDecomp _ ha haP h

end ParQuot

end GSpinGGP
