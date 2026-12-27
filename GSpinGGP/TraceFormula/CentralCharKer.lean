/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ThetaF
import GSpinGGP.Foundations.VanDantzig
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups

/-!
# The kernel of a central character is open

A continuous character `χ : A_G(F) → S¹` of the split centre is trivial on an open subgroup:
`ker χ` is open in `A_G(F)` (`CentralCharOn.isOpen_ker`).  The circle has no small subgroups
(it embeds in `ℂˣ`, `TauCeti.hasNoSmallSubgroups_units`), so `χ` restricted to the compact open,
totally disconnected subgroup `A_G(F) ∩ ker H_G` has open kernel
(`ContinuousMonoidHom.isOpen_ker_of_hasNoSmallSubgroups`).

Consequences: `ker χ` contains a compact open subgroup of `A_G(F)`
(`CentralCharOn.exists_compact_open_le_ker`), and `χ ∘ exp = 1` near `0` on any subspace that
`exp` maps into `A_G(F)`.  This is what makes `χ`-equivariant functions on `G(F)` locally
invariant under `A_G(F)`, as used when a test function on `G(F)` is built from one on `𝔤⁰(F)` and
a cut-off on `A_G(F)`.
-/

noncomputable section

open Topology Filter

namespace GSpinGGP

/-- **The circle has no small subgroups** (it is a subgroup of `ℂˣ` with the induced topology). -/
theorem hasNoSmallSubgroups_circle : TauCeti.HasNoSmallSubgroups Circle := by
  refine (TauCeti.hasNoSmallSubgroups_units ℂ).of_injective Circle.toUnits ?_ ?_
  · refine Continuous.continuousAt (Units.continuous_iff.mpr ⟨?_, ?_⟩)
    · exact continuous_subtypeVal
    · have : (fun z : Circle => ((Circle.toUnits z)⁻¹ : ℂˣ).val) = fun z => ((z⁻¹ : Circle) : ℂ) := by
        funext z; simp [Circle.toUnits]; rfl
      rw [this]
      exact continuous_subtypeVal.comp continuous_inv
  · intro z w h
    exact Circle.ext (congrArg Units.val h)

section GeneralCharacters

open MeasureTheory Module

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G]

/-- **A continuous unitary character of a totally disconnected locally compact group has open
kernel.** -/
theorem isOpen_ker_circle (χ : G →ₜ* Circle) : IsOpen ((χ : G →* Circle).ker : Set G) := by
  obtain ⟨N, hN, hker⟩ :=
    χ.exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups hasNoSmallSubgroups_circle
  obtain ⟨K, hKo, -, hKN⟩ := exists_compactOpenSubgroup_subset N hN
  exact Subgroup.isOpen_mono (hker K hKN) hKo

variable [MeasurableSpace G] [BorelSpace G]

/-- **A one-dimensional unitary representation on which `G` acts by `χ` has character `χ`.** -/
theorem isCharacterOf_of_forall_smul (ρ : UnitaryRep G) (χ : G →ₜ* Circle)
    (hρ : ∀ g v, ρ.ρ g v = (χ g : ℂ) • v) (hd : finrank ℂ ρ.H = 1) :
    IsCharacterOf ρ (fun g => (χ g : ℂ)) := by
  refine ⟨(continuous_subtypeVal.comp χ.continuous).locallyIntegrable, fun f hf => ?_⟩
  obtain ⟨K, hKo, hKc, hKb⟩ := exists_biInvariant exists_compactOpenSubgroup_subset hf
  have : FiniteDimensional ℂ ρ.H := Module.finite_of_finrank_pos (by omega)
  let K' : Subgroup G := K ⊓ (χ : G →* Circle).ker
  have hK'o : IsOpen (K' : Set G) := hKo.inter (isOpen_ker_circle χ)
  have hK'b : ∀ k ∈ K', ∀ g, f (k * g) = f g ∧ f (g * k) = f g := fun k hk g => hKb k hk.1 g
  have hfix : fixedSpace ρ K' = ⊤ := eq_top_iff.2 fun v _ k hk => by
    rw [hρ, show χ k = 1 from hk.2, Circle.coe_one, one_smul]
  have hTD : TraceDatum ρ f K' :=
    ⟨hK'o, hKc.of_isClosed_subset (Subgroup.isClosed_of_isOpen K' hK'o) Set.inter_subset_left,
      hK'b, inferInstance, fun v hv => opOf_mem_fixedSpace _ hf hK'b hv⟩
  have hres : (opOf ρ f).toLinearMap.restrict hTD.2.2.2.2 =
      (∫ g, (χ g : ℂ) * f g ∂(Measure.haar : Measure G)) • LinearMap.id := by
    ext v
    change opOf ρ f v = _ • (v : ρ.H)
    rw [opOf_apply _ (opIntegrable_of_mem_testFunctions _ hf), ← integral_smul_const]
    simp_rw [hρ, smul_smul, mul_comm]
  rw [traceOf_eq _ _ K' hTD, hres, map_smul, LinearMap.trace_id, hfix, finrank_top, hd]
  simp

end GeneralCharacters

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace CentralCharOn

variable {d : GGPData F} (χ : CentralCharOn d)

/-- **`ker χ` is open in `A_G(F)`** for every continuous character `χ` of `A_G(F)`. -/
theorem isOpen_ker : IsOpen (χ.toHom.ker : Set ↥d.AG) := by
  have : WeaklyLocallyCompactSpace ↥d.AG := ⟨fun a =>
    ⟨(a * ·) '' (d.hcA.ker : Set ↥d.AG),
      d.isCompact_ker_hcA.image (continuous_const.mul continuous_id),
      (isOpenMap_mul_left a _ d.isOpen_ker_hcA).mem_nhds ⟨1, d.hcA.ker.one_mem, mul_one a⟩⟩⟩
  exact isOpen_ker_circle ⟨χ.toHom, χ.continuous⟩

/-- `ker χ` contains a compact open subgroup of `A_G(F)`: `ker χ ∩ (A_G(F) ∩ ker H_G)`. -/
theorem exists_compact_open_le_ker :
    ∃ K : Subgroup ↥d.AG, IsCompact (K : Set ↥d.AG) ∧ IsOpen (K : Set ↥d.AG) ∧ K ≤ χ.toHom.ker := by
  set K : Subgroup ↥d.AG := χ.toHom.ker ⊓ d.hcA.ker
  have hKo : IsOpen (K : Set ↥d.AG) := χ.isOpen_ker.inter d.isOpen_ker_hcA
  exact ⟨K, d.isCompact_ker_hcA.of_isClosed_subset (Subgroup.isClosed_of_isOpen K hKo)
    inf_le_right, hKo, inf_le_left⟩

/-- `χ = 1` near `1`. -/
theorem eventually_eq_one : ∀ᶠ a in 𝓝 (1 : ↥d.AG), χ.toHom a = 1 :=
  χ.isOpen_ker.mem_nhds χ.toHom.ker.one_mem

end CentralCharOn

end GSpinGGP
