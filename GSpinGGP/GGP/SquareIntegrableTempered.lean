/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.SquareIntegrableTempered
import GSpinGGP.GGP.LeviModulus
import GSpinGGP.GGP.TwistSlice

/-!
# Square-integrable representations of Levi subgroups are tempered

Specializes `IsSquareIntegrableMod.weaklyContainedIn_leftRegular`
(`Foundations/SquareIntegrableTempered.lean`) to a reduced Levi subgroup `M = L.M` of
`G = GSpin(W) × GSpin(V)` and its parabolic induction quotient `P/U`:

* `ReducedLeviDatum.IsSquareIntegrable.weaklyContainedIn_leftRegular`, `.isTempered`: every
  square-integrable representation `ω` of `L.M` modulo `A_M(F)` is weakly contained in
  `leftRegular ↥L.M` and hence tempered (using unimodularity `modularCharacter_M_eq_one`, the
  homomorphism `L.HMHom`, compact open kernel `HM_eq_zero_iff_mem_latticeK`, and full-rank
  lattice `span_HMAMF_eq_top` / `rangeHM_isLattice`).
* `ParIndData.weaklyContainedIn_σ_of_isSquareIntegrable`, `.isTempered_σ_of_isSquareIntegrable`:
  transport along `M ≃ₜ* P/U` (`hL.leviQuotEquiv`) gives weak containment and temperedness of
  `D.σ` on `d.LeviQuot D.FW D.FV`.

**Three cases.**  All statements inherit `[PAdicField F]` from `ReducedLeviDatum`
(`GGP/Unramified.lean`, `GGP/LeviLattice.lean`, `GGP/LeviModulus.lean`).  Over `ℝ` and `ℂ`, the
counterpart is Harish-Chandra's theorem that discrete-series representations modulo `A_M` are
tempered, proved by the archimedean (volume-based) cutoff counterpart of
`IsSquareIntegrableMod.weaklyContainedIn_leftRegular`.
-/

noncomputable section

open MeasureTheory Topology

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace ReducedLeviDatum

variable {L : d.ReducedLeviDatum}

/-- **Every square-integrable representation of `M = L.M` modulo `A_M(F)` is weakly contained in
`leftRegular ↥L.M`**, proved from `IsSquareIntegrableMod.weaklyContainedIn_leftRegular` using
unimodularity of `M` (`modularCharacter_M_eq_one`), `L.HMHom`, compact open kernel
(`HM_eq_zero_iff_mem_latticeK`), and the full-rank lattice `H_M(A_M(F))` (`span_HMAMF_eq_top`,
`rangeHM_isLattice`). -/
theorem IsSquareIntegrable.weaklyContainedIn_leftRegular {ω : UnitaryRep ↥L.M}
    (hω : L.IsSquareIntegrable ω) : WeaklyContainedIn ω (leftRegular ↥L.M) := by
  -- Step 1: topological group instances and unimodularity of `M = L.M`.
  have : IsTopologicalGroup ↥d.G := subgroup_isTopologicalGroup F d.ambient d.G
  have : T2Space ↥d.G := subgroup_t2Space F d.ambient d.G
  have : LocallyCompactSpace ↥d.G :=
    subgroup_locallyCompactSpace_of_isClosed F d.ambient d.G d.isClosed_G
  have : SecondCountableTopology ↥d.G := subgroup_secondCountableTopology F d.ambient d.G
  have : LocallyCompactSpace ↥L.M :=
    L.isLevi.isClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : (Measure.haar : Measure ↥L.M).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_modularCharacter_eq_one_of_regular _ fun m =>
      L.modularCharacter_M_eq_one m
  -- Step 2: `ker(H_M|_{A_M(F)}) = A_M(F) ∩ K_L` is compact open in `A_M(F)`.
  have hA_closed : IsClosed ((L.AMF.subgroupOf L.M : Subgroup ↥L.M) : Set ↥L.M) :=
    L.isClosed_AMF.preimage continuous_subtypeVal
  have : LocallyCompactSpace ↥(L.AMF.subgroupOf L.M) := hA_closed.locallyCompactSpace
  have hker_eq : (((L.HMHom.comp (L.AMF.subgroupOf L.M).subtype).ker :
      Subgroup ↥(L.AMF.subgroupOf L.M)) : Set ↥(L.AMF.subgroupOf L.M)) =
      (fun a : ↥(L.AMF.subgroupOf L.M) => ((a.val : ↥L.M) : ↥d.G)) ⁻¹'
        (d.latticeK L.bWFin L.bVFin : Set ↥d.G) := by
    ext a
    change Multiplicative.ofAdd (L.HM a.val) = 1 ↔ ((a.val : ↥L.M) : ↥d.G) ∈ d.latticeK _ _
    exact (Equiv.apply_eq_iff_eq Multiplicative.ofAdd).trans
      (L.HM_eq_zero_iff_mem_latticeK a.property)
  have hker_open : IsOpen (((L.HMHom.comp (L.AMF.subgroupOf L.M).subtype).ker :
      Subgroup ↥(L.AMF.subgroupOf L.M)) : Set ↥(L.AMF.subgroupOf L.M)) := by
    rw [hker_eq]
    exact (d.isOpen_latticeK L.bWFin L.bVFin).preimage
      (continuous_subtypeVal.comp continuous_subtypeVal)
  have hker_compact : IsCompact (((L.HMHom.comp (L.AMF.subgroupOf L.M).subtype).ker :
      Subgroup ↥(L.AMF.subgroupOf L.M)) : Set ↥(L.AMF.subgroupOf L.M)) := by
    rw [hker_eq]
    have hemb : Topology.IsClosedEmbedding
        (fun a : ↥(L.AMF.subgroupOf L.M) => ((a.val : ↥L.M) : ↥d.G)) :=
      L.isLevi.isClosed.isClosedEmbedding_subtypeVal.comp hA_closed.isClosedEmbedding_subtypeVal
    exact hemb.isCompact_preimage (d.isCompact_latticeK L.bWFin L.bVFin)
  -- Step 3: `H_M(A_M(F))` is a discrete cocompact `ℤ`-lattice in `a_M`.
  let Λ : AddSubgroup L.aM :=
    { carrier := L.HMAMF
      zero_mem' := ⟨⟨1, L.AMF.one_mem⟩, L.HM_one⟩
      add_mem' := by
        rintro _ _ ⟨⟨a, ha⟩, rfl⟩ ⟨⟨b, hb⟩, rfl⟩
        exact ⟨⟨a * b, L.AMF.mul_mem ha hb⟩, L.HM_mul a b⟩
      neg_mem' := by
        rintro _ ⟨⟨a, ha⟩, rfl⟩
        exact ⟨⟨a⁻¹, L.AMF.inv_mem ha⟩, L.HM_inv a⟩ }
  have hΛ : ∀ e : L.aM, e ∈ Λ ↔
      ∃ a : ↥(L.AMF.subgroupOf L.M), Multiplicative.toAdd (L.HMHom a.val) = e := fun e => by
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨⟨a.val, a.property⟩, rfl⟩
  have hΛ_disc : DiscreteTopology Λ.toIntSubmodule := by
    have : DiscreteTopology L.rangeHM.toIntSubmodule := L.rangeHM_isLattice.1
    let ι : Λ.toIntSubmodule → L.rangeHM.toIntSubmodule := fun x =>
      ⟨x.val, by obtain ⟨a, ha⟩ := (hΛ x.val).1 x.property; exact ⟨a.val, ha⟩⟩
    have hι_inj : Function.Injective ι := fun x y h =>
      Subtype.ext (congrArg (fun z : L.rangeHM.toIntSubmodule => z.val) h)
    have hι_cont : Continuous ι := continuous_subtypeVal.subtype_mk _
    exact DiscreteTopology.of_continuous_injective hι_cont hι_inj
  exact IsSquareIntegrableMod.weaklyContainedIn_leftRegular hA_closed L.HMHom L.continuous_HM
    hker_open hker_compact Λ hΛ hΛ_disc L.span_HMAMF_eq_top hω

/-- **Every square-integrable representation of `M = L.M` is tempered.** -/
theorem IsSquareIntegrable.isTempered {ω : UnitaryRep ↥L.M} (hω : L.IsSquareIntegrable ω) :
    IsTempered ω :=
  ⟨hω.1, hω.weaklyContainedIn_leftRegular⟩

end ReducedLeviDatum

/-- Transport of `D.leviRep hL` along `hL.leviQuotContinuousMulEquiv.symm : P/U ≃ₜ* M` is
unitarily equivalent to `D.σ`. -/
private theorem ParIndData.isEquivalent_comap_leviRep (D : d.ParIndData) (L : d.ReducedLeviDatum)
    (hL : d.IsLevi D.FW D.FV L.M) :
    ((D.leviRep hL).comap hL.leviQuotContinuousMulEquiv.symm.toMonoidHom
      hL.leviQuotContinuousMulEquiv.symm.continuous).IsEquivalent D.σ :=
  ⟨LinearIsometryEquiv.refl ℂ D.σ.H, fun q v => by
    change D.σ.ρ (hL.leviQuotContinuousMulEquiv (hL.leviQuotContinuousMulEquiv.symm q)) v =
      D.σ.ρ q v
    rw [ContinuousMulEquiv.apply_symm_apply]⟩

/-- **For `ParIndData` with square-integrable inducing representation, `D.σ` is weakly contained
in `leftRegular (P/U)`.** -/
theorem ParIndData.weaklyContainedIn_σ_of_isSquareIntegrable (D : d.ParIndData)
    (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)
    (hsq : L.IsSquareIntegrable (D.leviRep hL)) :
    WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)) := by
  let e : d.LeviQuot D.FW D.FV ≃ₜ* ↥L.M := hL.leviQuotContinuousMulEquiv.symm
  have hw : WeaklyContainedIn ((D.leviRep hL).comap e.toMonoidHom e.continuous)
      (leftRegular (d.LeviQuot D.FW D.FV)) :=
    hsq.weaklyContainedIn_leftRegular.comap_leftRegular e.toMonoidHom e.toHomeomorph.isProperMap
  exact hw.of_equiv (D.isEquivalent_comap_leviRep L hL)

/-- **For `ParIndData` with square-integrable inducing representation, `D.σ` is tempered.** -/
theorem ParIndData.isTempered_σ_of_isSquareIntegrable (D : d.ParIndData)
    (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)
    (hsq : L.IsSquareIntegrable (D.leviRep hL)) :
    IsTempered D.σ := by
  refine ⟨?_, D.weaklyContainedIn_σ_of_isSquareIntegrable L hL hsq⟩
  refine (UnitaryRep.isIrreducible_congr (D.isEquivalent_comap_leviRep L hL)).1
    ⟨hsq.1.1, fun W hW hWi => hsq.1.2 W hW fun m v hv => ?_⟩
  have h := hWi (hL.leviQuotContinuousMulEquiv m) v hv
  change (D.leviRep hL).ρ
    (hL.leviQuotContinuousMulEquiv.symm (hL.leviQuotContinuousMulEquiv m)) v ∈ W at h
  rwa [ContinuousMulEquiv.symm_apply_apply] at h

end GGPData

end GSpinGGP
