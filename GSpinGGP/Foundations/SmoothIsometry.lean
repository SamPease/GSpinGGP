/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.DenseSmoothVectors
import GSpinGGP.Foundations.FiniteLengthFixed
import GSpinGGP.Foundations.SmoothRepresentations
import Mathlib.Analysis.Complex.Cardinality
import TauCeti.RepresentationTheory.Smooth.Dual.SesquilinearForm
import TauCeti.RepresentationTheory.Smooth.Schur

/-!
# Isometries of unitary representations from injective maps of smooth vectors

Let `π`, `π'` be unitary representations of a group `G` whose neighbourhoods of `1` contain compact
open subgroups, `π` irreducible and admissible.

* `exists_norm_sq_eq`: a linear `G`-map `φ : π^∞ → π'` multiplies the norm by a constant (Schur's
  lemma for the invariant scalar products on `π^∞`).
* `UnitaryRep.exists_isometry_of_injective_smoothRep`: if `π^∞` maps injectively to `π'^∞`, then `π`
  embeds isometrically in `π'`.  No irreducibility of `π'` is needed.

**Three cases.**  This is the totally disconnected case.  Over `ℝ` and `ℂ` the counterpart is
Harish-Chandra's theorem that infinitesimally equivalent irreducible unitary representations are
unitarily equivalent.
-/

noncomputable section

open Topology
open scoped InnerProductSpace

namespace GSpinGGP

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The scalar product of a unitary representation `π`, as an invariant form on `π^∞`. -/
private theorem isInvariantSesqForm_smoothRep (π : UnitaryRep G) :
    Representation.IsInvariantSesqForm (smoothRep π)
      ((innerₛₗ ℂ : π.H →ₗ⋆[ℂ] π.H →ₗ[ℂ] ℂ).domRestrict₁₂ (smoothVectors π) (smoothVectors π)) :=
  Representation.isInvariantSesqForm_iff.2 fun g v w => π.isUnitary.inner_map_map g v.val w.val

/-- **Invariant scalar products on `π^∞` are proportional**: for `π^∞` irreducible and admissible,
a linear `G`-map `φ : π^∞ → π'` multiplies the norm by a constant. -/
theorem exists_norm_sq_eq [TopologicalSpace.SeparableSpace G] {π π' : UnitaryRep G}
    (hirr : (smoothRep π).IsIrreducible) (hadm : (smoothRep π).IsAdmissible)
    (hG : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U)
    (φ : ↥(smoothVectors π) →ₗ[ℂ] π'.H) (hφ : ∀ g v, φ (smoothRep π g v) = π'.ρ g (φ v)) :
    ∃ c : ℂ, ∀ v, ((‖φ v‖ ^ 2 : ℝ) : ℂ) = c * ((‖(v : π.H)‖ ^ 2 : ℝ) : ℂ) := by
  have := hadm.toIsSmooth
  have hinv (g : G) (v w : ↥(smoothVectors π)) :
      ⟪φ (smoothRep π g v), φ w⟫_ℂ = ⟪φ v, φ (smoothRep π g⁻¹ w)⟫_ℂ := by
    have h : φ w = π'.ρ g (φ (smoothRep π g⁻¹ w)) := by
      rw [← hφ, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [hφ, h]
    exact π'.isUnitary.inner_map_map g _ _
  have hinv' (g : G) (v w : ↥(smoothVectors π)) :
      ⟪φ (smoothRep π g⁻¹ v), φ w⟫_ℂ = ⟪φ v, φ (smoothRep π g w)⟫_ℂ := by
    rw [hinv, inv_inv]
  -- `⟪φ x, φ v⟫ = ⟪S x, v⟫`
  have key (x : ↥(smoothVectors π)) :
      ∃ y : ↥(smoothVectors π), ∀ w : ↥(smoothVectors π),
        ⟪(y : π.H), (w : π.H)⟫_ℂ = ⟪φ x, φ w⟫_ℂ := by
    obtain ⟨U, hUo, hU⟩ := (mem_smoothVectors_iff _).1 x.property
    obtain ⟨K, hKo, hKc, hKU⟩ := hG _ (hUo.mem_nhds U.one_mem)
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    have := hadm.finite_invariants ⟨K, hKo⟩ hKc
    obtain ⟨y, -, hy⟩ := (isInvariantSesqForm_smoothRep π).exists_forall_apply_eq
      (fun v hv h => hv (Subtype.ext (inner_self_eq_zero.1 h))) K
      (l := (innerₛₗ ℂ (φ x)) ∘ₗ φ) fun k hk => Representation.mem_stabilizer_dual_iff.2 fun w => by
        change ⟪φ x, φ (smoothRep π k w)⟫_ℂ = ⟪φ x, φ w⟫_ℂ
        have hk' : smoothRep π k⁻¹ x = x := Subtype.ext (hU _ (hKU (K.inv_mem hk)))
        rw [← hinv' k, hk']
    exact ⟨y, hy⟩
  choose S hS using key
  have huniq {y y' : ↥(smoothVectors π)}
      (h : ∀ w : ↥(smoothVectors π), ⟪(y : π.H), (w : π.H)⟫_ℂ = ⟪(y' : π.H), (w : π.H)⟫_ℂ) :
      y = y' := by
    refine Subtype.ext (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℂ).1 ?_))
    have := h (y - y')
    rwa [← sub_eq_zero, ← inner_sub_left] at this
  let T : ↥(smoothVectors π) →ₗ[ℂ] ↥(smoothVectors π) :=
    { toFun := S
      map_add' := fun a b => huniq fun w => by
        rw [Submodule.coe_add, inner_add_left, hS, hS, hS, map_add, inner_add_left]
      map_smul' := fun a b => huniq fun w => by
        rw [RingHom.id_apply, Submodule.coe_smul, inner_smul_left, hS, hS, map_smul,
          inner_smul_left] }
  have : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.1 (by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  obtain ⟨c, hc⟩ := hirr.exists_forall_apply_eq_smul_of_isSmooth
    (fun _ => QuotientGroup.countable_of_isOpen) T fun g v => huniq fun w => by
      change ⟪(S (smoothRep π g v) : π.H), (w : π.H)⟫_ℂ = ⟪π.ρ g (S v), (w : π.H)⟫_ℂ
      rw [hS, hinv, ← hS]
      have := (isInvariantSesqForm_smoothRep π).apply_left g (S v) w
      exact this.symm
  refine ⟨starRingEnd ℂ c, fun v => ?_⟩
  have h := hS v v
  rw [show S v = c • v from hc v, Submodule.coe_smul, inner_smul_left, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  push_cast
  exact h.symm

/-- **From an injective map of smooth vectors to an isometry.**  Let `π` be an irreducible
admissible unitary representation of a group whose neighbourhoods of `1` contain compact open
subgroups.  If `π^∞` maps injectively to `π'^∞`, then `π` embeds isometrically in `π'`. -/
theorem UnitaryRep.exists_isometry_of_injective_smoothRep [LocallyCompactSpace G] [T2Space G]
    [TopologicalSpace.SeparableSpace G]
    (hG : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U)
    {π π' : UnitaryRep G} (hπ : π.IsIrreducible) (hadm : IsAdmissible π)
    (f : (smoothRep π).IntertwiningMap (smoothRep π')) (hf : Function.Injective f) :
    ∃ T : π.H →ₗᵢ[ℂ] π'.H, ∀ g v, T (π.ρ g v) = π'.ρ g (T v) := by
  have hd := dense_smoothVectors_of_compactOpen hG π
  have := hπ.1
  have hne : smoothVectors π ≠ ⊥ := smoothVectors_ne_bot_of_dense hd
  let φ : ↥(smoothVectors π) →ₗ[ℂ] π'.H := (smoothVectors π').subtype ∘ₗ f.toLinearMap
  have hφ (g : G) (v : ↥(smoothVectors π)) : φ (smoothRep π g v) = π'.ρ g (φ v) :=
    congrArg Subtype.val (DFunLike.congr_fun (f.isIntertwining' g) v)
  obtain ⟨c, hc⟩ := exists_norm_sq_eq (isIrreducible_smoothRep hG hπ hne hadm)
    ((isAdmissible_iff_isAdmissible_smoothRep π).1 hadm) hG φ hφ
  -- the constant is positive
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have hpos' : 0 < ‖φ ⟨x, hx⟩‖ ^ 2 := by
    have : φ ⟨x, hx⟩ ≠ 0 := fun h => hx0 <| congrArg Subtype.val <|
      (Subtype.val_injective.comp hf : Function.Injective φ) (h.trans (map_zero φ).symm)
    positivity
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ (r : ℂ) = c := by
    refine ⟨‖φ ⟨x, hx⟩‖ ^ 2 / ‖x‖ ^ 2, div_pos hpos' hpos, ?_⟩
    rw [Complex.ofReal_div, hc, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hpos.ne')]
  have hs := Real.sqrt_pos.2 hr
  have hn (v : ↥(smoothVectors π)) : ‖(((Real.sqrt r)⁻¹ : ℝ) : ℂ) • φ v‖ = ‖(v : π.H)‖ := by
    have h1 : ‖φ v‖ ^ 2 = r * ‖(v : π.H)‖ ^ 2 := by exact_mod_cast hc v
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hs).le,
      ← Real.sqrt_sq (norm_nonneg (φ v)), h1, Real.sqrt_mul hr.le, Real.sqrt_sq (norm_nonneg _),
      inv_mul_cancel_left₀ hs.ne']
  -- extend the isometry `r^{-1/2} φ` to `π`
  let J : ↥(smoothVectors π) →ₗᵢ[ℂ] π'.H := ⟨(((Real.sqrt r)⁻¹ : ℝ) : ℂ) • φ, hn⟩
  let e : ↥(smoothVectors π) →L[ℂ] π.H := (smoothVectors π).subtypeL
  have hde : DenseRange e := by simpa [DenseRange, e] using hd
  let T : π.H →L[ℂ] π'.H := J.toContinuousLinearMap.extend e
  have hT (v : ↥(smoothVectors π)) : T (v : π.H) = J v :=
    ContinuousLinearMap.extend_eq _ hde isUniformEmbedding_subtypeVal.isUniformInducing v
  have hTn (v : π.H) : ‖T v‖ = ‖v‖ :=
    congrFun (hde.equalizer T.continuous.norm continuous_norm
      (funext fun w => (congrArg norm (hT w)).trans (hn w))) v
  have hTg (g : G) (v : π.H) : T (π.ρ g v) = π'.ρ g (T v) :=
    congrFun (hde.equalizer (T.continuous.comp (π.ρ g).continuous)
      ((π'.ρ g).continuous.comp T.continuous) (funext fun w => by
        change T ((smoothRep π g w : ↥(smoothVectors π)) : π.H) = π'.ρ g (T (w : π.H))
        rw [hT, hT]
        change (((Real.sqrt r)⁻¹ : ℝ) : ℂ) • φ (smoothRep π g w) =
          π'.ρ g ((((Real.sqrt r)⁻¹ : ℝ) : ℂ) • φ w)
        rw [hφ, map_smul])) v
  exact ⟨⟨T.toLinearMap, hTn⟩, hTg⟩

end GSpinGGP
