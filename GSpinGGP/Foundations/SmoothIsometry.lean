/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.DenseSmoothVectors
import GSpinGGP.Foundations.FiniteLengthFixed
import GSpinGGP.Foundations.SmoothRepresentations
import GSpinGGP.Foundations.UnitarySchur
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.LinearAlgebra.SesquilinearForm.Separating
import TauCeti.RepresentationTheory.Continuous.Unitary.InvariantForm
import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap
import TauCeti.RepresentationTheory.Smooth.Dual.SesquilinearForm

/-!
# Isometries of unitary representations from injective maps of smooth vectors

Let `π`, `π'` be unitary representations of a group `G` whose neighbourhoods of `1` contain compact
open subgroups, `π` irreducible and admissible.

* `Representation.IsInvariantSesqForm.exists_eq_smul`: Schur's lemma for invariant sesquilinear
  forms on an irreducible admissible representation.
* `UnitaryRep.exists_isometry_of_injective_smoothRep`: if `π^∞` maps injectively to `π'^∞`, then `π`
  embeds isometrically in `π'`.  No irreducibility of `π'` is needed.
* `isEquivalent_of_injective_smoothRep`: if moreover `π'` is irreducible, `π ≃ π'`.

**Three cases.**  This is the totally disconnected case.  Over `ℝ` and `ℂ` the counterpart is
Harish-Chandra's theorem that infinitesimally equivalent irreducible unitary representations are
unitarily equivalent.
-/

noncomputable section

open Topology
open scoped InnerProductSpace

/-- **Schur's lemma for invariant sesquilinear forms**: on an irreducible admissible representation
every invariant sesquilinear form `B'` is a multiple of an invariant form `B` with `B x x ≠ 0` for
`x ≠ 0`. -/
theorem Representation.IsInvariantSesqForm.exists_eq_smul {k G V : Type*} [Field k] [StarRing k]
    [IsAlgClosed k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [AddCommGroup V]
    [Module k V] {ρ : Representation k G V} [ρ.IsIrreducible] [ρ.IsAdmissible]
    (hG : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U)
    {B B' : V →ₗ⋆[k] V →ₗ[k] k} (hB : ρ.IsInvariantSesqForm B) (hdef : ∀ x, x ≠ 0 → B x x ≠ 0)
    (hB' : ρ.IsInvariantSesqForm B') : ∃ c : k, B' = c • B := by
  -- `B' x = B (S x)`
  have key (x : V) : ∃ y, ∀ w, B y w = B' x w := by
    obtain ⟨K, hKo, hKc, hK⟩ := hG _ ((IsSmooth.isOpen_stabilizer (ρ := ρ) x).mem_nhds (one_mem _))
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    have := IsAdmissible.finite_invariants (ρ := ρ) ⟨K, hKo⟩ hKc
    obtain ⟨y, -, hy⟩ := hB.exists_forall_apply_eq hdef K (l := B' x) fun g hg =>
      mem_stabilizer_dual_iff.2 fun w => by
        rw [← inv_inv g, ← hB'.apply_left, mem_stabilizer.1 (hK (inv_mem hg))]
    exact ⟨y, hy⟩
  choose S hS using key
  have huniq {y y' : V} (h : ∀ w, B y w = B y' w) : y = y' := LinearMap.eq_of_forall_sesq_eq hdef h
  let T : ρ.IntertwiningMap ρ :=
    ⟨{ toFun := S
       map_add' := fun a b => huniq fun w => by simp [hS]
       map_smul' := fun a b => huniq fun w => by simp [hS] },
      fun g => LinearMap.ext fun v => huniq fun w => by
        change B (S (ρ g v)) w = B (ρ g (S v)) w
        rw [hS, hB'.apply_left, hB.apply_left, hS]⟩
  -- `S` is a scalar
  obtain ⟨K, hKo, hKc, -⟩ := hG _ Filter.univ_mem
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible (ρ := ρ)
    ⟨⟨K, hKo⟩, hKc⟩).2 T
  refine ⟨starRingEnd k c, LinearMap.ext fun v => LinearMap.ext fun w => ?_⟩
  have h : S v = c • v := (DFunLike.congr_fun hc v).symm
  rw [← hS, h]; simp

namespace GSpinGGP

/-- If `‖y‖² = r ‖x‖²` with `r > 0`, then `r^{-1/2} y` has the norm of `x`. -/
theorem norm_inv_sqrt_smul {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace ℂ F] {r : ℝ} (hr : 0 < r) {x : E} {y : F} (h : ‖y‖ ^ 2 = r * ‖x‖ ^ 2) :
    ‖(((Real.sqrt r)⁻¹ : ℝ) : ℂ) • y‖ = ‖x‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.sqrt_sq
    (norm_nonneg y), h, Real.sqrt_mul hr.le, Real.sqrt_sq (norm_nonneg _),
    inv_mul_cancel_left₀ (Real.sqrt_pos.2 hr).ne']

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **From an injective map of smooth vectors to an isometry.**  Let `π` be an irreducible
admissible unitary representation of a group whose neighbourhoods of `1` contain compact open
subgroups.  If `π^∞` maps injectively to `π'^∞`, then `π` embeds isometrically in `π'`. -/
theorem UnitaryRep.exists_isometry_of_injective_smoothRep [LocallyCompactSpace G] [T2Space G]
    (hG : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U)
    {π π' : UnitaryRep G} (hπ : π.IsIrreducible) (hadm : IsAdmissible π)
    (f : (smoothRep π).IntertwiningMap (smoothRep π')) (hf : Function.Injective f) :
    ∃ T : π.H →ₗᵢ[ℂ] π'.H, ∀ g v, T (π.ρ g v) = π'.ρ g (T v) := by
  have hd := dense_smoothVectors_of_compactOpen hG π
  have := hπ.1
  have hne : smoothVectors π ≠ ⊥ := smoothVectors_ne_bot_of_dense hd
  have : π.toRepresentation.smoothVectors.toRepresentation.IsIrreducible :=
    isIrreducible_smoothRep hG hπ hne hadm
  have : π.toRepresentation.smoothVectors.toRepresentation.IsAdmissible :=
    (isAdmissible_iff_isAdmissible_smoothRep π).1 hadm
  let φ : (smoothRep π).IntertwiningMap π'.toRepresentation :=
    π'.toRepresentation.smoothVectors.subtype.comp f
  have hφ (g : G) (v : ↥(smoothVectors π)) : φ (smoothRep π g v) = π'.ρ g (φ v) :=
    DFunLike.congr_fun (φ.isIntertwining' g) v
  -- `‖φ v‖² = |c| ‖v‖²` with `|c| > 0`
  obtain ⟨c, hc⟩ := (π.isUnitary.isInvariantSesqForm_innerₛₗ.comp_compl₂
      π.toRepresentation.smoothVectors.subtype).exists_eq_smul hG
    (fun x hx h => hx (Subtype.ext (inner_self_eq_zero.1 h)))
    (π'.isUnitary.isInvariantSesqForm_innerₛₗ.comp_compl₂ φ)
  have hc' (v : ↥(smoothVectors π)) : ‖φ v‖ ^ 2 = ‖c‖ * ‖(v : π.H)‖ ^ 2 := by
    have h : ⟪φ v, φ v⟫_ℂ = c * ⟪(v : π.H), (v : π.H)⟫_ℂ :=
      LinearMap.congr_fun (LinearMap.congr_fun hc v) v
    simpa [inner_self_eq_norm_sq_to_K] using congrArg norm h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hr : 0 < ‖c‖ := (norm_nonneg c).lt_of_ne' fun h => hx0 <| by
    have h0 : φ ⟨x, hx⟩ = 0 := by simpa [h] using hc' ⟨x, hx⟩
    exact congrArg Subtype.val (hf ((Subtype.ext h0).trans (map_zero f).symm))
  -- extend the isometry `|c|^{-1/2} φ` to `π`
  let e : ↥(smoothVectors π) →ₗ[ℂ] π.H := (smoothVectors π).subtype
  have hde : DenseRange e := by simpa [DenseRange, e] using hd
  let T := ((((Real.sqrt ‖c‖)⁻¹ : ℝ) : ℂ) • φ.toLinearMap).extendOfIsometry hde
    fun v => norm_inv_sqrt_smul hr (hc' v)
  have hT (v : ↥(smoothVectors π)) : T (v : π.H) = (((Real.sqrt ‖c‖)⁻¹ : ℝ) : ℂ) • φ v :=
    LinearMap.extendOfIsometry_eq _ hde _ v
  refine ⟨T, fun g => congrFun (hde.equalizer (T.continuous.comp (π.ρ g).continuous)
    ((π'.ρ g).continuous.comp T.continuous) (funext fun w => ?_))⟩
  change T ((smoothRep π g w : ↥(smoothVectors π)) : π.H) = π'.ρ g (T (w : π.H))
  rw [hT, hT, hφ, map_smul]

/-- **Smooth and unitary equivalence**: for irreducible unitary representations `π`, `π'`, `π`
admissible, an injective `G`-map `π^∞ → π'^∞` gives a unitary equivalence `π ≃ π'`. -/
theorem isEquivalent_of_injective_smoothRep [LocallyCompactSpace G] [T2Space G]
    (hG : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U)
    {π π' : UnitaryRep G} (hπ : π.IsIrreducible) (hadm : IsAdmissible π) (hπ' : π'.IsIrreducible)
    (f : (smoothRep π).IntertwiningMap (smoothRep π')) (hf : Function.Injective f) :
    π.IsEquivalent π' := by
  obtain ⟨T, hT⟩ := UnitaryRep.exists_isometry_of_injective_smoothRep hG hπ hadm f hf
  have := hπ.1
  obtain ⟨x, hx⟩ := exists_ne (0 : π.H)
  refine isEquivalent_of_intertwines_of_isIrreducible hπ hπ' T.toContinuousLinearMap
    (fun h => ?_) hT
  exact hx (T.injective ((DFunLike.congr_fun h x).trans (map_zero T).symm))

end GSpinGGP
