/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.IsotropicFlagMap
import GSpinGGP.Foundations.SquareIntegrableTempered
import GSpinGGP.GGP.LatticeK
import GSpinGGP.GGP.LeviModulus
import GSpinGGP.GGP.LeviParabolics
import GSpinGGP.GGP.ParIndCompact
import GSpinGGP.GGP.TwistSlice

/-!
# Density of `G`-regular unramified twists and temperedness of square-integrable representations

This file proves two ingredients needed to pass from `G`-regular unramified twists to all twists
in the slice `ReducedLeviDatum.chiSlice`:

1. **Density of `G`-regular twists.** Let `L` be a reduced Levi datum with Levi subgroup `M = L.M`
   and split centre `A_M(F) = L.AMF`. Any `n ∈ N_G(M)` pushes the splitting bases of `L` forward by
   `P(n⁻¹)` to reduced splittings with the same Levi subgroup. By `range_wtSpan_eq_of_flagLevi_eq`
   and `wtSpan_zero_eq_of_wtSpan_eq`, `P(n⁻¹)` preserves each weight-`0` space and acts on the
   nonzero weight spaces by a signed permutation `s(n)` of the positive weights `1, …, len` of each
   factor. Consequently `Ad(n)` normalizes `A_M(F)`, acts on `H_M` through a coordinate signed
   permutation depending only on `s(n)`, and satisfies `n ∈ M ↔ s(n) = id`. Whenever `n ∉ M`, the
   nontrivial permutation occurs in a factor that is not a hyperbolic plane (since
   `flagLevi = ⊤` on a hyperbolic plane), so `Ad(n)` moves a non-central coordinate of `a_M` and
   hence acts nontrivially on `(a_M^G)^*`. Grouping `N_G(M) ∖ M` into the finitely many classes of
   `s(n)`, the bad locus for each class is closed with empty interior in `(a_M^G)^*`; its complement
   is open and dense, so the intersection over all classes is open and dense.

2. **Square-integrable implies weakly contained in the left regular representation (tempered).**
   Specializing `IsSquareIntegrableMod.weaklyContainedIn_leftRegular` to `M = L.M`,
   `A = A_M(F) ∩ M`, and `H = L.HM` (whose kernel on `A_M(F)` is `A_M(F) ∩ latticeK`, compact open
   by `ReducedLeviDatum.HM_eq_zero_iff_mem_latticeK`, and whose image `L.HMAMF` is a full-rank
   `ℤ`-lattice by `L.rangeHM_isLattice` and `L.span_HMAMF_eq_top`), every square-integrable
   representation of `M` is weakly contained in `leftRegular M` and therefore tempered. Transporting
   along `M ≃ₜ* P/U` gives `WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV))`.

## Main results

* `IsFlagSplitting.exists_normalizer_signedPerm`: algebraic action of `N_{GSpin(Q)}(flagLevi)` on
  weight spaces, `wtScalar`, and `wtDet` (unified over any field `K` of char `≠ 2` containing a
  nonzero element of infinite multiplicative order).
* `ReducedLeviDatum.dense_isGRegular_unramTwist_shift`: for any nontrivial unitary representation
  `ω` of `L.M` with a unitary central character on `A_M(F)` and any `ν₀ ∈ a*_M`,
  `{x : ↥L.aMGDual | IsGRegular L.M (L.unramTwist ω (ν₀ + x))}` is dense in `(a_M^G)^*`.
* `GGPData.ParIndData.dense_isGRegular_unramTwist_shift`: the same for
  `(D.unramTwist L hL (ν₀ + x)).leviRep hL`.
* `ReducedLeviDatum.IsSquareIntegrable.weaklyContainedIn_leftRegular`,
  `ReducedLeviDatum.IsSquareIntegrable.isTempered`,
  `GGPData.ParIndData.weaklyContainedIn_σ_of_isSquareIntegrable`: square-integrability implies
  weak containment in the left regular representation.

**Three cases.** Section 1 (`IsFlagSplitting.exists_normalizer_signedPerm`) is unified over any
field `K` with `Invertible (2 : K)` and an element of infinite multiplicative order (so `ℝ`, `ℂ`,
and all `p`-adic fields). `dense_circleExp_linear_ne` is unified (no field). Sections 2 and 3
inherit `[PAdicField F]` from `GGPData`, `ReducedLeviDatum`, `ParIndData`, and `LatticeK`; their
mathematical statements hold identically over `ℝ` and `ℂ` (with `H_M` using `|·|_ℝ` or `|·|_ℂ`).
-/

noncomputable section

open Topology MeasureTheory Module
open scoped Real

namespace GSpinGGP

/-! ## 1. Action of the normalizer of `flagLevi` on weight spaces and `wtDet` -/

section AlgebraicNormalizer

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {Fl : IsotropicFlag Q}
variable {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}

/-- Pushing a splitting basis forward along an isometry `e : Q ≃_Q Q` yields a splitting of the
image flag `Fl.map e` with the same weights. -/
theorem IsFlagSplitting.map (hs : IsFlagSplitting Fl b wt) (e : Q.IsometryEquiv Q) :
    IsFlagSplitting (Fl.map e) (b.map e.toLinearEquiv) wt where
  mem i := by
    rw [flagWt_map, Basis.map_apply]
    exact ⟨b i, hs.mem i, rfl⟩
  repr_eq_zero w v hv i hi := by
    rw [flagWt_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    change (b.map e.toLinearEquiv).repr (e.toLinearEquiv u) i = 0
    rw [Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact hs.repr_eq_zero w u hu i hi
  orth i j h := by
    rw [Basis.map_apply, Basis.map_apply]
    exact (bform_isometry e.toIsometry (b i) (b j)).trans (hs.orth i j h)
  sum_wt := hs.sum_wt

omit [Invertible (2 : K)] [Fintype ι] in
/-- The weight-`w` space of the pushed-forward basis is the image of `wtSpan b wt w`. -/
theorem wtSpan_map (e : V ≃ₗ[K] V) (w : ℤ) :
    wtSpan (b.map e) wt w = (wtSpan b wt w).map (e : V →ₗ[K] V) := by
  simp only [wtSpan, Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Basis.map_apply, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨b j, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩

omit [Invertible (2 : K)] [Fintype ι] in
/-- The weight-`w` projection of `b.map e` is `e ∘ wtProj b wt w ∘ e⁻¹`. -/
private theorem wtProj_map (e : V ≃ₗ[K] V) (w : ℤ) :
    wtProj (b.map e) wt w = (e : V →ₗ[K] V) ∘ₗ wtProj b wt w ∘ₗ (e.symm : V →ₗ[K] V) := by
  refine (b.map e).ext fun j => ?_
  rw [wtProj_basis, LinearMap.comp_apply, LinearMap.comp_apply, Basis.map_apply]
  change (if wt j = w then e (b j) else 0) = e (wtProj b wt w (e.symm (e (b j))))
  rw [LinearEquiv.symm_apply_apply, wtProj_basis]
  split_ifs <;> simp

omit [Invertible (2 : K)] [Fintype ι] in
/-- Conjugation identity for `wtBlock`:
`wtBlock (b.map e) wt w A = e ∘ wtBlock b wt w (e⁻¹ ∘ A ∘ e) ∘ e⁻¹`. -/
private theorem wtBlock_map (e : V ≃ₗ[K] V) (w : ℤ) (A : V →ₗ[K] V) :
    wtBlock (b.map e) wt w A =
      (e : V →ₗ[K] V) ∘ₗ wtBlock b wt w ((e.symm : V →ₗ[K] V) ∘ₗ A ∘ₗ (e : V →ₗ[K] V)) ∘ₗ
        (e.symm : V →ₗ[K] V) := by
  refine (b.map e).ext fun j => ?_
  simp only [wtBlock, wtProj_map, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, Basis.map_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rw [← map_sub, ← map_add]

omit [Fintype ι] in
/-- `g ∈ flagLevi (b.map (specP Q n)) wt ↔ n⁻¹ * g * n ∈ flagLevi b wt`. -/
private theorem mem_flagLevi_map_iff (n g : GSpin Q) :
    g ∈ flagLevi (Q := Q) (b.map (specP Q n)) wt ↔
      n⁻¹ * g * n ∈ flagLevi (Q := Q) b wt := by
  simp only [mem_flagLevi_iff, IsHomog]
  refine forall_congr' fun j => forall_congr' fun i => forall_congr' fun _ => ?_
  rw [Basis.map_apply, Basis.map_repr, LinearEquiv.trans_apply]
  have h1 : (specP Q n).symm (specP Q g (specP Q n (b j))) =
      specP Q (n⁻¹ * g * n) (b j) := by
    simp only [map_mul, map_inv]
    rfl
  rw [h1]

omit [Fintype ι] in
/-- `g ∈ wtScalar Q (b.map (specP Q n)) wt ↔ n⁻¹ * g * n ∈ wtScalar Q b wt`. -/
private theorem mem_wtScalar_map_iff (n g : GSpin Q) :
    g ∈ wtScalar Q (b.map (specP Q n)) wt ↔
      n⁻¹ * g * n ∈ wtScalar Q b wt := by
  simp only [wtScalar, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq]
  refine exists_congr fun t => and_congr_right fun _ => forall_congr' fun j => ?_
  rw [Basis.map_apply]
  have h1 : specP Q (n⁻¹ * g * n) (b j) =
      (specP Q n).symm (specP Q g (specP Q n (b j))) := by
    simp only [map_mul, map_inv]
    rfl
  rw [h1]
  constructor
  · intro h
    rw [h, map_smul, LinearEquiv.symm_apply_apply]
  · intro h
    have h' := congrArg (specP Q n) h
    rw [LinearEquiv.apply_symm_apply, map_smul] at h'
    exact h'

private theorem wt_ge_neg_len (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt) (j : ι) :
    -(Fl.len : ℤ) ≤ wt j := by
  obtain ⟨k, hk, -⟩ := exists_bform_ne_of_orth hQ hs.orth j
  have hle := hs.wt_le k
  omega

/-- **Action of the normalizer of `flagLevi` on weight spaces, `wtScalar`, and `wtDet`**:
if `n ∈ GSpin(Q)` normalizes `flagLevi b wt` and the weight-`0` space is not a hyperbolic plane,
then `P(n⁻¹)` permutes the nonzero weight spaces by a signed permutation
`p : Fin Fl.len → Fin Fl.len × Bool` such that:
1. `n * a * n⁻¹ ∈ wtScalar Q b wt` for every `a ∈ wtScalar Q b wt`;
2. for every `m ∈ flagLevi b wt` and `i : Fin Fl.len`,
   `wtDet (i + 1) (n * m * n⁻¹) = (wtDet (j + 1) m)^{±1}` where `(j, sign) = p i`;
3. if `p i = (i, false)` for every `i`, then `n ∈ flagLevi b wt`.

Unified over any field `K` of characteristic `≠ 2` containing a nonzero element of infinite
multiplicative order (`ℝ`, `ℂ`, and all `p`-adic fields). -/
theorem IsFlagSplitting.exists_normalizer_signedPerm [FiniteDimensional K V]
    (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt)
    (hred : ¬ IsHypPlane (Q.comp (wtSpan b wt 0).subtype))
    (hτ : ∃ τ : K, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k))
    {n : GSpin Q}
    (hn : ∀ m, m ∈ flagLevi (Q := Q) b wt ↔ n * m * n⁻¹ ∈ flagLevi (Q := Q) b wt) :
    ∃ p : Fin Fl.len → Fin Fl.len × Bool,
      (∀ a ∈ wtScalar Q b wt, n * a * n⁻¹ ∈ wtScalar Q b wt) ∧
      (∀ (m : ↥(flagLevi (Q := Q) b wt)) (i : Fin Fl.len),
        let m' : ↥(flagLevi (Q := Q) b wt) := ⟨n * (m : GSpin Q) * n⁻¹, (hn m).1 m.2⟩
        wtDet (Q := Q) b wt ((i : ℤ) + 1) m' =
          if (p i).2 then (wtDet (Q := Q) b wt (((p i).1 : ℤ) + 1) m)⁻¹
          else wtDet (Q := Q) b wt (((p i).1 : ℤ) + 1) m) ∧
      ((∀ i : Fin Fl.len, p i = (i, false)) → n ∈ flagLevi (Q := Q) b wt) := by
  classical
  let e : Q.IsometryEquiv Q := specPIso n⁻¹
  let Fl' : IsotropicFlag Q := Fl.map e
  let b' : Basis ι K V := b.map (specP Q n⁻¹)
  have hs' : IsFlagSplitting Fl' b' wt := hs.map e
  have hlevi_eq : flagLevi (Q := Q) b' wt = flagLevi (Q := Q) b wt := by
    ext g
    rw [mem_flagLevi_map_iff, inv_inv]
    exact (hn g).symm
  have hred' : ¬ IsHypPlane (Q.comp (wtSpan b' wt 0).subtype) := by
    intro hH'
    apply hred
    have h0eq : wtSpan b' wt 0 = (wtSpan b wt 0).map (e.toLinearEquiv : V →ₗ[K] V) :=
      wtSpan_map e.toLinearEquiv 0
    let e0 : (Q.comp (wtSpan b wt 0).subtype).IsometryEquiv
        (Q.comp (wtSpan b' wt 0).subtype) :=
      { toLinearEquiv :=
          LinearEquiv.ofLinearMap
            (LinearMap.codRestrict (wtSpan b' wt 0)
              ((e.toLinearEquiv : V →ₗ[K] V).comp (wtSpan b wt 0).subtype)
              fun v => h0eq ▸ ⟨v.1, v.2, rfl⟩)
            (LinearMap.codRestrict (wtSpan b wt 0)
              ((e.symm.toLinearEquiv : V →ₗ[K] V).comp (wtSpan b' wt 0).subtype)
              fun v => by
                have hv' : v.1 ∈ (wtSpan b wt 0).map (e.toLinearEquiv : V →ₗ[K] V) := h0eq ▸ v.2
                obtain ⟨u, hu, huv⟩ := hv'
                change e.symm v.1 ∈ wtSpan b wt 0
                rw [← huv]
                simpa using hu)
            (by ext v; exact e.apply_symm_apply v.1)
            (by ext v; exact e.symm_apply_apply v.1)
        map_app' := fun v => e.map_app v.1 }
    exact isHypPlane_of_isometryEquiv e0.symm hH'
  have hrange : Set.range (wtSpan b' wt) = Set.range (wtSpan b wt) :=
    range_wtSpan_eq_of_flagLevi_eq hQ hs hs' hred hred' hτ hlevi_eq
  have hmem_range : ∀ u : ℤ, ∃ u' : ℤ, wtSpan b wt u = wtSpan b' wt u' := fun u => by
    have : wtSpan b wt u ∈ Set.range (wtSpan b' wt) := hrange.symm ▸ ⟨u, rfl⟩
    obtain ⟨u', hu'⟩ := this
    exact ⟨u', hu'.symm⟩
  have hmem_range' : ∀ u' : ℤ, ∃ u : ℤ, wtSpan b' wt u' = wtSpan b wt u := fun u' => by
    have : wtSpan b' wt u' ∈ Set.range (wtSpan b wt) := hrange ▸ ⟨u', rfl⟩
    obtain ⟨u, hu⟩ := this
    exact ⟨u, hu.symm⟩
  have hzero_eq : wtSpan b' wt 0 = wtSpan b wt 0 :=
    wtSpan_zero_eq_of_wtSpan_eq hQ hs.orth hs'.orth hmem_range hmem_range'
  have hex_w : ∀ i : Fin Fl.len, ∃ w : ℤ, w ≠ 0 ∧ -(Fl.len : ℤ) ≤ w ∧ w ≤ Fl.len ∧
      wtSpan b' wt ((i : ℤ) + 1) = wtSpan b wt w := fun i => by
    obtain ⟨w, hw⟩ := hmem_range' ((i : ℤ) + 1)
    have hne : wtSpan b' wt ((i : ℤ) + 1) ≠ ⊥ := by
      obtain ⟨j, hj⟩ := hs'.exists_wt_eq (w := (i : ℤ) + 1) (by omega)
        (by rw [IsotropicFlag.map_len]; have := i.isLt; omega)
      intro hbot
      exact b'.ne_zero j ((Submodule.mem_bot K).1
        (hbot ▸ (hj ▸ basis_mem_wtSpan (b := b') (wt := wt) j)))
    have hw_ne_bot : wtSpan b wt w ≠ ⊥ := hw ▸ hne
    obtain ⟨k, hk⟩ := exists_wt_eq_of_wtSpan_ne_bot hw_ne_bot
    have hw0 : w ≠ 0 := by
      rintro rfl
      have hdisj := disjoint_wtSpan (b := b') (wt := wt) (show ((i : ℤ) + 1) ≠ 0 by omega)
      have hle : wtSpan b' wt ((i : ℤ) + 1) ≤ wtSpan b' wt 0 := by rw [hw, hzero_eq]
      exact hne (hdisj.eq_bot_of_le hle)
    exact ⟨w, hw0, hk ▸ wt_ge_neg_len hQ hs k, hk ▸ hs.wt_le k, hw⟩
  let wMap : Fin Fl.len → ℤ := fun i => (hex_w i).choose
  have hwMap_spec : ∀ i : Fin Fl.len, wMap i ≠ 0 ∧ -(Fl.len : ℤ) ≤ wMap i ∧ wMap i ≤ Fl.len ∧
      wtSpan b' wt ((i : ℤ) + 1) = wtSpan b wt (wMap i) := fun i => (hex_w i).choose_spec
  let p : Fin Fl.len → Fin Fl.len × Bool := fun i =>
    if hpos : 0 < wMap i then
      (⟨(wMap i - 1).toNat, by have := (hwMap_spec i).2.2.1; omega⟩, false)
    else
      (⟨(-wMap i - 1).toNat, by have := (hwMap_spec i).1; have := (hwMap_spec i).2.1; omega⟩, true)
  have hp_val : ∀ i : Fin Fl.len,
      wMap i = if (p i).2 then -(((p i).1 : ℤ) + 1) else (((p i).1 : ℤ) + 1) := fun i => by
    have hne0 := (hwMap_spec i).1
    by_cases hpos : 0 < wMap i
    · simp only [p, hpos, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [p, hpos, ↓reduceDIte, ↓reduceIte]; omega
  refine ⟨p, ?_, ?_, ?_⟩
  · -- (1) `Ad(n)` normalizes `wtScalar Q b wt`.
    intro a ha
    have hle : wtScalar Q b wt ≤ wtScalar Q b' wt := wtScalar_le_of_wtSpan_eq hmem_range' hzero_eq
    have ha' : a ∈ wtScalar Q b' wt := hle ha
    rwa [mem_wtScalar_map_iff, inv_inv] at ha'
  · -- (2) Action on `wtDet`.
    intro m i
    dsimp only
    ext
    have hdet_conj :
        LinearMap.det (wtBlock b wt ((i : ℤ) + 1) (specP Q (n * (m : GSpin Q) * n⁻¹) : V →ₗ[K] V)) =
        LinearMap.det (wtBlock b' wt ((i : ℤ) + 1) (specP Q (m : GSpin Q) : V →ₗ[K] V)) := by
      have hA : (specP Q (n * (m : GSpin Q) * n⁻¹) : V →ₗ[K] V) =
          ((specP Q n⁻¹).symm : V →ₗ[K] V) ∘ₗ (specP Q (m : GSpin Q) : V →ₗ[K] V) ∘ₗ
            (specP Q n⁻¹ : V →ₗ[K] V) := by
        ext v
        simp only [map_mul, map_inv]
        rfl
      rw [show wtBlock b' wt ((i : ℤ) + 1) (specP Q (m : GSpin Q) : V →ₗ[K] V) =
          (specP Q n⁻¹ : V →ₗ[K] V) ∘ₗ
            wtBlock b wt ((i : ℤ) + 1) (specP Q (n * (m : GSpin Q) * n⁻¹) : V →ₗ[K] V) ∘ₗ
            ((specP Q n⁻¹).symm : V →ₗ[K] V) from by
        rw [hA]; exact wtBlock_map (specP Q n⁻¹) ((i : ℤ) + 1) _]
      rw [LinearMap.det_conj]
    have hblk : wtBlock b' wt ((i : ℤ) + 1) (specP Q (m : GSpin Q) : V →ₗ[K] V) =
        wtBlock b wt (wMap i) (specP Q (m : GSpin Q) : V →ₗ[K] V) :=
      wtBlock_eq_of_wtSpan_eq hmem_range (hwMap_spec i).2.2.2 _
    rw [wtDet_apply, hdet_conj, hblk, hp_val i]
    split_ifs with hsign
    · rw [Units.val_inv_eq_inv_val, wtDet_apply]
      have hmul := det_wtBlock_neg_mul hQ hs m.2 (((p i).1 : ℤ) + 1)
      rw [wtBlock_neg_wt] at hmul
      exact eq_inv_of_mul_eq_one_left hmul
    · rfl
  · -- (3) If `p = id`, then `n ∈ flagLevi b wt`.
    intro hp_id
    have hneg_eq : ∀ i : Fin Fl.len,
        wtSpan b' wt (-((i : ℤ) + 1)) = wtSpan b wt (-((i : ℤ) + 1)) := fun i => by
      obtain ⟨u, hu⟩ := hmem_range' (-((i : ℤ) + 1))
      obtain ⟨j, hj⟩ := hs'.exists_wt_eq (w := (i : ℤ) + 1) (by omega)
        (by rw [IsotropicFlag.map_len]; have := i.isLt; omega)
      obtain ⟨k, hk, hjk⟩ := exists_bform_ne_of_orth hQ hs'.orth j
      have hpos_i : wtSpan b' wt ((i : ℤ) + 1) = wtSpan b wt ((i : ℤ) + 1) := by
        have h1 := (hwMap_spec i).2.2.2
        have h2 := hp_val i
        rw [hp_id i] at h2
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        rwa [h2] at h1
      have hbj : b' j ∈ wtSpan b wt ((i : ℤ) + 1) := by
        rw [← hpos_i, ← hj]; exact basis_mem_wtSpan (b := b') (wt := wt) j
      have hbk : b' k ∈ wtSpan b wt u := by
        rw [← hu, show (-((i : ℤ) + 1)) = wt k by omega]
        exact basis_mem_wtSpan (b := b') (wt := wt) k
      have hsum0 : ((i : ℤ) + 1) + u = 0 := by
        by_contra hne0
        exact hjk (bform_eq_zero_of_mem_wtSpan hs.orth hbj hbk hne0)
      rw [hu, show u = -((i : ℤ) + 1) by omega]
    have hinv_mem : n⁻¹ ∈ flagLevi (Q := Q) b wt := by
      refine mem_flagLevi_iff.2 fun j => isHomog_iff_mem_wtSpan.2 ?_
      change b' j ∈ wtSpan b wt (wt j)
      have hbj : b' j ∈ wtSpan b' wt (wt j) := basis_mem_wtSpan (b := b') (wt := wt) j
      have hle := hs.wt_le j
      have hge := wt_ge_neg_len hQ hs j
      by_cases hw0 : wt j = 0
      · rw [hw0, ← hzero_eq]; exact hw0 ▸ hbj
      · by_cases hwpos : 0 < wt j
        · let i : Fin Fl.len := ⟨(wt j - 1).toNat, by omega⟩
          have hi : ((i : ℤ) + 1) = wt j := by dsimp [i]; omega
          have hpos_i : wtSpan b' wt ((i : ℤ) + 1) = wtSpan b wt ((i : ℤ) + 1) := by
            have h1 := (hwMap_spec i).2.2.2
            have h2 := hp_val i
            rw [hp_id i] at h2
            simp only [Bool.false_eq_true, ↓reduceIte] at h2
            rwa [h2] at h1
          rw [← hi, ← hpos_i, hi]; exact hbj
        · let i : Fin Fl.len := ⟨(-wt j - 1).toNat, by omega⟩
          have hi : -((i : ℤ) + 1) = wt j := by dsimp [i]; omega
          rw [← hi, ← hneg_eq i, hi]; exact hbj
    simpa only [inv_inv] using (flagLevi (Q := Q) b wt).inv_mem hinv_mem

end AlgebraicNormalizer

/-! ## 2. Open dense complements of affine level sets of `Circle.exp ∘ ℓ` -/

section CircleLinearDense

/-- For any nonzero continuous linear functional `ℓ : E →L[ℝ] ℝ` on a real normed space and any
`z : ℂ`, the set `{x : E | (Circle.exp (ℓ x) : ℂ) ≠ z}` is open and dense in `E`.
Unified: no field is involved. -/
theorem isOpen_and_dense_circleExp_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (z : ℂ) :
    IsOpen {x : E | (Circle.exp (ℓ x) : ℂ) ≠ z} ∧
      Dense {x : E | (Circle.exp (ℓ x) : ℂ) ≠ z} := by
  have hopen : IsOpen {x : E | (Circle.exp (ℓ x) : ℂ) ≠ z} :=
    (isClosed_eq (continuous_subtypeVal.comp (Circle.exp.continuous.comp ℓ.continuous))
      continuous_const).isOpen_compl
  refine ⟨hopen, ?_⟩
  rw [Metric.dense_iff]
  intro x r hr
  have hv_ex : ∃ v : E, ℓ v ≠ 0 := by
    by_contra! h
    exact hℓ (ContinuousLinearMap.ext h)
  obtain ⟨v, hv⟩ := hv_ex
  have hv_ne : v ≠ 0 := fun h0 => hv (by rw [h0, map_zero])
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  by_cases hx : (Circle.exp (ℓ x) : ℂ) ≠ z
  · exact ⟨x, Metric.mem_ball_self hr, hx⟩
  · push Not at hx
    let t : ℝ := min (r / (2 * ‖v‖)) (π / |ℓ v|)
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    refine ⟨x + t • v, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      calc t * ‖v‖ ≤ (r / (2 * ‖v‖)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hnv.le
        _ = r / 2 := by field_simp [hnv.ne']
        _ < r := half_lt_self hr
    · intro heq
      have hmul : (Circle.exp (ℓ (x + t • v)) : ℂ) =
          (Circle.exp (ℓ x) : ℂ) * (Circle.exp (t * ℓ v) : ℂ) := by
        rw [map_add, map_smul, smul_eq_mul, Circle.exp_add, Circle.coe_mul]
      rw [hmul, hx] at heq
      have hz0 : z ≠ 0 := by rw [← hx]; exact Circle.coe_ne_zero _
      have h1 : (Circle.exp (t * ℓ v) : ℂ) = 1 :=
        mul_left_cancel₀ hz0 (heq.trans (mul_one z).symm)
      have h1' : Circle.exp (t * ℓ v) = 1 := Subtype.ext h1
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h1'
      have htv_pos : 0 < |t * ℓ v| := abs_pos.2 (mul_ne_zero ht_pos.ne' hv)
      have htv_le : |t * ℓ v| ≤ π := by
        rw [abs_mul, abs_of_nonneg ht_pos.le]
        calc t * |ℓ v| ≤ (π / |ℓ v|) * |ℓ v| :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
          _ = π := div_mul_cancel₀ π (abs_ne_zero.2 hv)
      have hk_ne : k ≠ 0 := by
        rintro rfl
        rw [Int.cast_zero, zero_mul] at hk
        exact htv_pos.ne' (by rw [hk, abs_zero])
      have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
        exact_mod_cast h1
      have hge2pi : 2 * π ≤ |t * ℓ v| := by
        rw [hk, abs_mul, abs_of_pos Real.two_pi_pos]
        calc 2 * π = 1 * (2 * π) := (one_mul _).symm
          _ ≤ |(k : ℝ)| * (2 * π) := mul_le_mul_of_nonneg_right hk_ge Real.two_pi_pos.le
      linarith [Real.pi_pos]

/-- A finite intersection of open dense sets is open and dense. -/
private theorem isOpen_and_dense_iInter_finite {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {s : ι → Set X} (h : ∀ i, IsOpen (s i) ∧ Dense (s i)) :
    IsOpen (⋂ i, s i) ∧ Dense (⋂ i, s i) := by
  classical
  have := Fintype.ofFinite ι
  have hfin : ∀ F : Finset ι, IsOpen (⋂ i ∈ F, s i) ∧ Dense (⋂ i ∈ F, s i) := fun F => by
    induction F using Finset.induction with
    | empty => simp [dense_univ]
    | insert a F _ ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(h a).1.inter ih.1, (h a).2.inter_of_isOpen_left ih.2 (h a).1⟩
  simpa using hfin Finset.univ

end CircleLinearDense

/-! ## 3. Density of `G`-regular twists for a `ReducedLeviDatum` -/

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace ReducedLeviDatum

variable (L : d.ReducedLeviDatum)

/-- The finite index set of signed permutations of the positive weights of both flags of `L`. -/
private abbrev SignedPermPair : Type :=
  (Fin L.FW.len → Fin L.FW.len × Bool) × (Fin L.FV.len → Fin L.FV.len × Bool)

omit [PAdicField F] in
private theorem exists_pow_injective_padic :
    ∃ τ : F, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k) := by
  obtain ⟨τ, hτ0, hτ1⟩ := NormedField.exists_norm_lt_one F
  refine ⟨τ, norm_pos_iff.1 hτ0, fun k₁ k₂ h => ?_⟩
  have hn : ‖τ‖ ^ k₁ = ‖τ‖ ^ k₂ := by
    simpa only [norm_zpow] using congrArg norm h
  exact (zpow_right_strictAnti₀ hτ0 hτ1).injective hn

/-- **Action of `N_G(M)` on `A_M(F)` and `H_M`**: every `n ∈ N_G(M)` determines a signed
permutation `s : SignedPermPair L` such that `Ad(n)` normalizes `L.AMF`, acts on `L.HM` by the
coordinate signed permutation `s`, and satisfies `n ∈ L.M` whenever `s = id`. -/
private theorem exists_normalizer_HM_signedPerm
    (n : ↥(Subgroup.normalizer (L.M : Set ↥d.G))) :
    ∃ s : L.SignedPermPair,
      (∀ a ∈ L.AMF, (n : ↥d.G) * a * (n : ↥d.G)⁻¹ ∈ L.AMF) ∧
      (∀ m : ↥L.M,
        (∀ i : Fin L.FW.len,
          L.HM (L.M.normalizerConj n m) (Sum.inl (Sum.inl i)) =
            if (s.1 i).2 then -L.HM m (Sum.inl (Sum.inl (s.1 i).1))
            else L.HM m (Sum.inl (Sum.inl (s.1 i).1))) ∧
        L.HM (L.M.normalizerConj n m) (Sum.inl (Sum.inr ())) = L.HM m (Sum.inl (Sum.inr ())) ∧
        (∀ i : Fin L.FV.len,
          L.HM (L.M.normalizerConj n m) (Sum.inr (Sum.inl i)) =
            if (s.2 i).2 then -L.HM m (Sum.inr (Sum.inl (s.2 i).1))
            else L.HM m (Sum.inr (Sum.inl (s.2 i).1))) ∧
        L.HM (L.M.normalizerConj n m) (Sum.inr (Sum.inr ())) = L.HM m (Sum.inr (Sum.inr ()))) ∧
      ((∀ i, s.1 i = (i, false)) ∧ (∀ i, s.2 i = (i, false)) → (n : ↥d.G) ∈ L.M) := by
  have hnM : ∀ m : ↥d.G, m ∈ L.M ↔ (n : ↥d.G) * m * (n : ↥d.G)⁻¹ ∈ L.M := fun m =>
    n.property m
  have hnW : ∀ m : GSpin d.QW,
      m ∈ flagLevi (Q := d.QW) L.bW L.wtW ↔
        d.fst n * m * (d.fst n)⁻¹ ∈ flagLevi (Q := d.QW) L.bW L.wtW := fun m => by
    have h := hnM (d.pair (m, 1))
    have h1 : d.pair (m, 1) ∈ L.M ↔ m ∈ flagLevi (Q := d.QW) L.bW L.wtW := by
      simp only [FlagLeviDatum.M, GGPData.flagLeviG, Subgroup.mem_inf, Subgroup.mem_comap,
        d.fst_pair, d.snd_pair]
      exact and_iff_left (Subgroup.one_mem _)
    have h2 : (n : ↥d.G) * d.pair (m, 1) * (n : ↥d.G)⁻¹ ∈ L.M ↔
        d.fst n * m * (d.fst n)⁻¹ ∈ flagLevi (Q := d.QW) L.bW L.wtW := by
      simp only [FlagLeviDatum.M, GGPData.flagLeviG, Subgroup.mem_inf, Subgroup.mem_comap,
        map_mul, map_inv, d.fst_pair, d.snd_pair, mul_one, mul_inv_cancel]
      exact and_iff_left (Subgroup.one_mem _)
    exact h1.symm.trans (h.trans h2)
  have hnV : ∀ m : GSpin d.QV,
      m ∈ flagLevi (Q := d.QV) L.bV L.wtV ↔
        d.snd n * m * (d.snd n)⁻¹ ∈ flagLevi (Q := d.QV) L.bV L.wtV := fun m => by
    have h := hnM (d.pair (1, m))
    have h1 : d.pair (1, m) ∈ L.M ↔ m ∈ flagLevi (Q := d.QV) L.bV L.wtV := by
      simp only [FlagLeviDatum.M, GGPData.flagLeviG, Subgroup.mem_inf, Subgroup.mem_comap,
        d.fst_pair, d.snd_pair]
      exact and_iff_right (Subgroup.one_mem _)
    have h2 : (n : ↥d.G) * d.pair (1, m) * (n : ↥d.G)⁻¹ ∈ L.M ↔
        d.snd n * m * (d.snd n)⁻¹ ∈ flagLevi (Q := d.QV) L.bV L.wtV := by
      simp only [FlagLeviDatum.M, GGPData.flagLeviG, Subgroup.mem_inf, Subgroup.mem_comap,
        map_mul, map_inv, d.fst_pair, d.snd_pair, mul_one, mul_inv_cancel]
      exact and_iff_right (Subgroup.one_mem _)
    exact h1.symm.trans (h.trans h2)
  obtain ⟨pW, hAM_W, hdet_W, hid_W⟩ :=
    L.hsW.exists_normalizer_signedPerm d.nondeg L.reducedW exists_pow_injective_padic hnW
  obtain ⟨pV, hAM_V, hdet_V, hid_V⟩ :=
    L.hsV.exists_normalizer_signedPerm d.nondeg_QV L.reducedV exists_pow_injective_padic hnV
  refine ⟨(pW, pV), ?_, ?_, ?_⟩
  · intro a ha
    rw [L.mem_AMF_iff] at ha ⊢
    simp only [map_mul, map_inv]
    exact ⟨hAM_W _ ha.1, hAM_V _ ha.2⟩
  · intro m
    refine ⟨fun i => ?_, ?_, fun i => ?_, ?_⟩
    · have h1 := hdet_W ⟨d.fst m, m.2.1⟩ i
      have harg : ((d.fst.comp L.M.subtype).codRestrict (flagLevi (Q := d.QW) L.bW L.wtW)
            (fun x => x.2.1) (L.M.normalizerConj n m)) =
          ⟨d.fst n * d.fst m * (d.fst n)⁻¹, (hnW (d.fst m)).1 m.2.1⟩ :=
        Subtype.ext (by
          change d.fst ((L.M.normalizerConj n m : ↥L.M) : ↥d.G) = _
          simp [Subgroup.coe_normalizerConj_apply, map_mul, map_inv])
      have hchar : L.char (Sum.inl (Sum.inl i)) (L.M.normalizerConj n m) =
          if (pW i).2 then (L.char (Sum.inl (Sum.inl (pW i).1)) m)⁻¹
          else L.char (Sum.inl (Sum.inl (pW i).1)) m := by
        change wtDet (Q := d.QW) L.bW L.wtW ((i : ℤ) + 1) _ = _
        rw [harg]
        exact h1
      simp only [ReducedLeviDatum.HM, hchar]
      split_ifs <;> simp [Units.val_inv_eq_inv_val]
    · simp only [ReducedLeviDatum.HM, ReducedLeviDatum.char, MonoidHom.comp_apply,
        Subgroup.coe_subtype, Subgroup.coe_normalizerConj_apply, Subgroup.coe_inv, map_mul,
        map_inv]
      rw [mul_comm (detChar d.QW (d.fst n)), mul_assoc, mul_inv_cancel, mul_one]
    · have h1 := hdet_V ⟨d.snd m, m.2.2⟩ i
      have harg : ((d.snd.comp L.M.subtype).codRestrict (flagLevi (Q := d.QV) L.bV L.wtV)
            (fun x => x.2.2) (L.M.normalizerConj n m)) =
          ⟨d.snd n * d.snd m * (d.snd n)⁻¹, (hnV (d.snd m)).1 m.2.2⟩ :=
        Subtype.ext (by
          change d.snd ((L.M.normalizerConj n m : ↥L.M) : ↥d.G) = _
          simp [Subgroup.coe_normalizerConj_apply, map_mul, map_inv])
      have hchar : L.char (Sum.inr (Sum.inl i)) (L.M.normalizerConj n m) =
          if (pV i).2 then (L.char (Sum.inr (Sum.inl (pV i).1)) m)⁻¹
          else L.char (Sum.inr (Sum.inl (pV i).1)) m := by
        change wtDet (Q := d.QV) L.bV L.wtV ((i : ℤ) + 1) _ = _
        rw [harg]
        exact h1
      simp only [ReducedLeviDatum.HM, hchar]
      split_ifs <;> simp [Units.val_inv_eq_inv_val]
    · simp only [ReducedLeviDatum.HM, ReducedLeviDatum.char, MonoidHom.comp_apply,
        Subgroup.coe_subtype, Subgroup.coe_normalizerConj_apply, Subgroup.coe_inv, map_mul,
        map_inv]
      rw [mul_comm (detChar d.QV (d.snd n)), mul_assoc, mul_inv_cancel, mul_one]
  · rintro ⟨hW, hV⟩
    exact ⟨hid_W hW, hid_V hV⟩

/-- Choose the signed permutation `s(n)` for each `n ∈ N_G(M)`. -/
private def normalizerPerm (n : ↥(Subgroup.normalizer (L.M : Set ↥d.G))) : L.SignedPermPair :=
  (L.exists_normalizer_HM_signedPerm n).choose

private theorem normalizerPerm_AMF (n : ↥(Subgroup.normalizer (L.M : Set ↥d.G)))
    {a : ↥d.G} (ha : a ∈ L.AMF) : (n : ↥d.G) * a * (n : ↥d.G)⁻¹ ∈ L.AMF :=
  (L.exists_normalizer_HM_signedPerm n).choose_spec.1 a ha

/-- For `n ∈ N_G(M) ∖ M`, `Ad(n)` acts nontrivially on `H_M(A_M(F))` as paired with `(a_M^G)^*`. -/
private theorem exists_aMGDual_AMF_dualPair_ne_zero
    (n : ↥(Subgroup.normalizer (L.M : Set ↥d.G))) (hn : (n : ↥d.G) ∉ L.M) :
    ∃ (x : ↥L.aMGDual) (a : ↥L.M), (a : ↥d.G) ∈ L.AMF ∧
      L.dualPair x.1 (L.HM (L.M.normalizerConj n a) - L.HM a) ≠ 0 := by
  classical
  have hspec := (L.exists_normalizer_HM_signedPerm n).choose_spec
  set s := L.normalizerPerm n
  have hnot_id : ¬ ((∀ i, s.1 i = (i, false)) ∧ (∀ i, s.2 i = (i, false))) :=
    fun hid => hn (hspec.2.2 hid)
  -- Helper: given a non-central coordinate `c₀` where `HM(n m n⁻¹) c₀ = ± HM(m) c₁` with
  -- `(c₁, sign) ≠ (c₀, false)`, find `a ∈ A_M(F)` with `HM(n a n⁻¹) c₀ - HM(a) c₀ ≠ 0`.
  have hstep : ∀ (c₀ c₁ : L.Coord) (sign : Bool),
      ¬ L.IsCentralCoord c₀ →
      (c₁ ≠ c₀ ∨ sign = true) →
      (∀ m : ↥L.M, L.HM (L.M.normalizerConj n m) c₀ =
        if sign then -L.HM m c₁ else L.HM m c₁) →
      ∃ (x : ↥L.aMGDual) (a : ↥L.M), (a : ↥d.G) ∈ L.AMF ∧
        L.dualPair x.1 (L.HM (L.M.normalizerConj n a) - L.HM a) ≠ 0 := by
    intro c₀ c₁ sign hnc hne hHM
    let x₀ : L.aMDual := Pi.single c₀ (1 : ℝ)
    have hx₀ : x₀ ∈ L.aMGDual := L.mem_aMGDual_iff.2 fun c hc => by
      have hne_c : c ≠ c₀ := fun h => hnc (h ▸ hc)
      exact Pi.single_eq_of_ne hne_c _
    let v₀ : L.aMDual :=
      (if sign then (-1 : ℝ) else 1) • Pi.single c₁ (1 : ℝ) - Pi.single c₀ (1 : ℝ)
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have hc0 := congrFun h0 c₀
      simp only [v₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Pi.single_eq_same] at hc0
      rcases hne with hne | rfl
      · rw [Pi.single_eq_of_ne hne.symm, mul_zero, zero_sub] at hc0
        norm_num at hc0
      · by_cases hcc : c₀ = c₁
        · subst hcc; simp only [↓reduceIte, Pi.single_eq_same, mul_one] at hc0; norm_num at hc0
        · rw [Pi.single_eq_of_ne hcc, mul_zero, zero_sub] at hc0
          norm_num at hc0
    have hex_a : ∃ a : ↥L.M, (a : ↥d.G) ∈ L.AMF ∧ L.dualPair v₀ (L.HM a) ≠ 0 := by
      by_contra! hall
      exact hv₀_ne (L.eq_zero_of_dualPair_eq_zero L.span_HMAMF_eq_top fun H hH => by
        obtain ⟨⟨a, ha⟩, rfl⟩ := hH
        exact hall a ha)
    obtain ⟨a, ha, ha_ne⟩ := hex_a
    refine ⟨⟨x₀, hx₀⟩, a, ha, ?_⟩
    have hval :
        L.dualPair x₀ (L.HM (L.M.normalizerConj n a) - L.HM a) = L.dualPair v₀ (L.HM a) := by
      have h1 : L.dualPair x₀ (L.HM (L.M.normalizerConj n a) - L.HM a) =
          L.HM (L.M.normalizerConj n a) c₀ - L.HM a c₀ := by
        simp [dualPair, x₀, Pi.single_apply]
      have h2 : L.dualPair v₀ (L.HM a) =
          (if sign then -L.HM a c₁ else L.HM a c₁) - L.HM a c₀ := by
        rw [dualPair_sub_left]
        simp only [dualPair, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
          mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        split_ifs <;> ring
      rw [h1, h2, hHM a]
    rwa [hval]
  have hid_coord : ∀ (c₀ c₁ : L.Coord) (sign : Bool),
      (∀ m : ↥L.M, L.HM m c₀ = if sign then -L.HM m c₁ else L.HM m c₁) →
      c₁ = c₀ ∧ sign = false := by
    intro c₀ c₁ sign hHM
    let v₀ : L.aMDual :=
      (if sign then (-1 : ℝ) else 1) • Pi.single c₁ (1 : ℝ) - Pi.single c₀ (1 : ℝ)
    have hv₀_zero : v₀ = 0 := L.eq_zero_of_dualPair_eq_zero L.span_HMAMF_eq_top fun H hH => by
      obtain ⟨⟨m, _⟩, rfl⟩ := hH
      rw [dualPair_sub_left]
      simp only [dualPair, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hm := hHM m
      split_ifs at hm ⊢ <;> linarith
    have hc0 := congrFun hv₀_zero c₀
    simp only [v₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Pi.single_eq_same] at hc0
    by_cases hcc : c₀ = c₁
    · subst hcc
      refine ⟨rfl, ?_⟩
      cases sign
      · rfl
      · simp only [↓reduceIte] at hc0; norm_num at hc0
    · rw [Pi.single_eq_of_ne hcc] at hc0
      norm_num at hc0
  by_cases hW : ∀ i, s.1 i = (i, false)
  · have hV : ¬ ∀ i, s.2 i = (i, false) := fun hV => hnot_id ⟨hW, hV⟩
    push Not at hV
    obtain ⟨i, hi⟩ := hV
    have hnotH : ¬ IsHypPlane d.QV := by
      intro hH
      have hcent : d.snd n ∈ Subgroup.center (GSpin d.QV) := by
        apply splitCentralGSpin_le_center
        rw [splitCentralGSpin, ite_eq_left_of_eq_true _ _ (eq_true hH)]
        trivial
      have hHM_eq : ∀ m : ↥L.M,
          L.HM (L.M.normalizerConj n m) (Sum.inr (Sum.inl i)) = L.HM m (Sum.inr (Sum.inl i)) := by
        intro m
        have hcomm : d.snd n * d.snd m * (d.snd n)⁻¹ = d.snd m := by
          rw [← Subgroup.mem_center_iff.1 hcent (d.snd m), mul_inv_cancel_right]
        exact congrArg
          (fun x => Real.log ‖((wtDet (Q := d.QV) L.bV L.wtV ((i : ℤ) + 1) x : Fˣ) : F)‖)
          (Subtype.ext (by
            change d.snd ((L.M.normalizerConj n m : ↥L.M) : ↥d.G) = d.snd m
            simp only [Subgroup.coe_normalizerConj_apply, Subgroup.coe_inv, map_mul, map_inv,
              hcomm]))
      have hsame := hid_coord (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl (s.2 i).1)) (s.2 i).2
        (fun m => by have h1 := (hspec.2.1 m).2.2.1 i; rwa [hHM_eq m] at h1)
      exact hi (Prod.ext (Sum.inl.inj (Sum.inr.inj hsame.1)) hsame.2)
    refine hstep (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl (s.2 i).1)) (s.2 i).2 hnotH ?_
      (fun m => (hspec.2.1 m).2.2.1 i)
    cases hpair : s.2 i with
    | mk j b =>
      cases b
      · left; intro heq
        apply hi
        rw [hpair]
        congr 1
        exact Sum.inl.inj (Sum.inr.inj heq)
      · right; rfl
  · push Not at hW
    obtain ⟨i, hi⟩ := hW
    have hnotH : ¬ IsHypPlane d.QW := by
      intro hH
      have hcent : d.fst n ∈ Subgroup.center (GSpin d.QW) := by
        apply splitCentralGSpin_le_center
        rw [splitCentralGSpin, ite_eq_left_of_eq_true _ _ (eq_true hH)]
        trivial
      have hHM_eq : ∀ m : ↥L.M,
          L.HM (L.M.normalizerConj n m) (Sum.inl (Sum.inl i)) = L.HM m (Sum.inl (Sum.inl i)) := by
        intro m
        have hcomm : d.fst n * d.fst m * (d.fst n)⁻¹ = d.fst m := by
          rw [← Subgroup.mem_center_iff.1 hcent (d.fst m), mul_inv_cancel_right]
        exact congrArg
          (fun x => Real.log ‖((wtDet (Q := d.QW) L.bW L.wtW ((i : ℤ) + 1) x : Fˣ) : F)‖)
          (Subtype.ext (by
            change d.fst ((L.M.normalizerConj n m : ↥L.M) : ↥d.G) = d.fst m
            simp only [Subgroup.coe_normalizerConj_apply, Subgroup.coe_inv, map_mul, map_inv,
              hcomm]))
      have hsame := hid_coord (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl (s.1 i).1)) (s.1 i).2
        (fun m => by have h1 := (hspec.2.1 m).1 i; rwa [hHM_eq m] at h1)
      exact hi (Prod.ext (Sum.inl.inj (Sum.inl.inj hsame.1)) hsame.2)
    refine hstep (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl (s.1 i).1)) (s.1 i).2 hnotH ?_
      (fun m => (hspec.2.1 m).1 i)
    cases hpair : s.1 i with
    | mk j b =>
      cases b
      · left; intro heq
        apply hi
        rw [hpair]
        congr 1
        exact Sum.inl.inj (Sum.inl.inj heq)
      · right; rfl

/-- If `n₁, n₂ ∈ N_G(M)` induce the same signed permutation `normalizerPerm`,
then `n₂ * n₁⁻¹ ∈ M`. -/
private theorem mul_inv_mem_M_of_normalizerPerm_eq
    (n₁ n₂ : ↥(Subgroup.normalizer (L.M : Set ↥d.G)))
    (heq : L.normalizerPerm n₁ = L.normalizerPerm n₂) :
    (n₂ : ↥d.G) * (n₁ : ↥d.G)⁻¹ ∈ L.M := by
  have h1 := (L.exists_normalizer_HM_signedPerm n₁).choose_spec
  have h2 := (L.exists_normalizer_HM_signedPerm n₂).choose_spec
  let q : ↥(Subgroup.normalizer (L.M : Set ↥d.G)) := n₂ * n₁⁻¹
  have hq_spec := (L.exists_normalizer_HM_signedPerm q).choose_spec
  dsimp only [normalizerPerm] at heq
  have hHM_q : ∀ m : ↥L.M, L.HM (L.M.normalizerConj q m) = L.HM m := fun m => by
    let m₁ : ↥L.M := L.M.normalizerConj n₁⁻¹ m
    have hconj : L.M.normalizerConj q m = L.M.normalizerConj n₂ m₁ := by
      apply Subtype.ext
      simp only [q, m₁, Subgroup.coe_normalizerConj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
      group
    have hconj₁ : L.M.normalizerConj n₁ m₁ = m := by
      apply Subtype.ext
      simp only [m₁, Subgroup.coe_normalizerConj_apply, Subgroup.coe_inv]
      group
    rw [hconj]
    funext c
    rcases c with (i | _) | (i | _)
    · rw [(h2.2.1 m₁).1 i, ← heq, ← (h1.2.1 m₁).1 i, hconj₁]
    · rw [(h2.2.1 m₁).2.1, ← (h1.2.1 m₁).2.1, hconj₁]
    · rw [(h2.2.1 m₁).2.2.1 i, ← heq, ← (h1.2.1 m₁).2.2.1 i, hconj₁]
    · rw [(h2.2.1 m₁).2.2.2, ← (h1.2.1 m₁).2.2.2, hconj₁]
  have hid_coord : ∀ (c₀ c₁ : L.Coord) (sign : Bool),
      (∀ m : ↥L.M, L.HM m c₀ = if sign then -L.HM m c₁ else L.HM m c₁) →
      c₁ = c₀ ∧ sign = false := by
    intro c₀ c₁ sign hHM
    let v₀ : L.aMDual :=
      (if sign then (-1 : ℝ) else 1) • Pi.single c₁ (1 : ℝ) - Pi.single c₀ (1 : ℝ)
    have hv₀_zero : v₀ = 0 := L.eq_zero_of_dualPair_eq_zero L.span_HMAMF_eq_top fun H hH => by
      obtain ⟨⟨m, _⟩, rfl⟩ := hH
      rw [dualPair_sub_left]
      simp only [dualPair, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hm := hHM m
      split_ifs at hm ⊢ <;> linarith
    have hc0 := congrFun hv₀_zero c₀
    simp only [v₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Pi.single_eq_same] at hc0
    by_cases hcc : c₀ = c₁
    · subst hcc
      refine ⟨rfl, ?_⟩
      cases sign
      · rfl
      · simp only [↓reduceIte] at hc0; norm_num at hc0
    · rw [Pi.single_eq_of_ne hcc] at hc0
      norm_num at hc0
  refine hq_spec.2.2 ⟨fun i => ?_, fun i => ?_⟩
  · have h := hid_coord (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl ((L.normalizerPerm q).1 i).1))
      ((L.normalizerPerm q).1 i).2
      (fun m => by have h1 := (hq_spec.2.1 m).1 i; rwa [hHM_q m] at h1)
    exact Prod.ext (Sum.inl.inj (Sum.inl.inj h.1)) h.2
  · have h := hid_coord (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl ((L.normalizerPerm q).2 i).1))
      ((L.normalizerPerm q).2 i).2
      (fun m => by have h1 := (hq_spec.2.1 m).2.2.1 i; rwa [hHM_q m] at h1)
    exact Prod.ext (Sum.inl.inj (Sum.inr.inj h.1)) h.2

/-- Scalar algebraic manipulation for `dense_isGRegular_unramTwist_shift`. -/
private theorem circleExp_eq_of_char_intertwine
    {ν₀ : L.aMDual} {x : ↥L.aMGDual} {H₁ H₂ : L.aM} {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0)
    (hscalar : ((Circle.exp (L.dualPair (ν₀ + x.1) H₁) : Circle) : ℂ) * z₁ =
      ((Circle.exp (L.dualPair (ν₀ + x.1) H₂) : Circle) : ℂ) * z₂) :
    (Circle.exp (L.dualPair x.1 (H₁ - H₂)) : ℂ) =
      ((Circle.exp (L.dualPair ν₀ (H₁ - H₂)) : Circle) : ℂ)⁻¹ * (z₁⁻¹ * z₂) := by
  have hsubR : ∀ μ : L.aMDual,
      L.dualPair μ H₁ - L.dualPair μ H₂ = L.dualPair μ (H₁ - H₂) := fun μ => by
    have := L.dualPair_add_right μ (H₁ - H₂) H₂
    rw [sub_add_cancel] at this
    linarith
  have hsub : L.dualPair (ν₀ + x.1) H₁ - L.dualPair (ν₀ + x.1) H₂ =
      L.dualPair ν₀ (H₁ - H₂) + L.dualPair x.1 (H₁ - H₂) := by
    rw [hsubR (ν₀ + x.1), L.dualPair_add_left]
  have hinv_c : ((Circle.exp (L.dualPair (ν₀ + x.1) H₂) : Circle) : ℂ)⁻¹ =
      ((Circle.exp (-L.dualPair (ν₀ + x.1) H₂) : Circle) : ℂ) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
  have hexp_split :
      ((Circle.exp (L.dualPair (ν₀ + x.1) H₁) : Circle) : ℂ) *
        ((Circle.exp (L.dualPair (ν₀ + x.1) H₂) : Circle) : ℂ)⁻¹ =
      ((Circle.exp (L.dualPair ν₀ (H₁ - H₂)) : Circle) : ℂ) *
        ((Circle.exp (L.dualPair x.1 (H₁ - H₂)) : Circle) : ℂ) := by
    rw [hinv_c, ← Circle.coe_mul, ← Circle.exp_add, ← sub_eq_add_neg, hsub,
      Circle.exp_add, Circle.coe_mul]
  have hu_ne : ((Circle.exp (L.dualPair (ν₀ + x.1) H₂) : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hν0_ne : ((Circle.exp (L.dualPair ν₀ (H₁ - H₂)) : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hprod :
      ((Circle.exp (L.dualPair ν₀ (H₁ - H₂)) : Circle) : ℂ) *
        ((Circle.exp (L.dualPair x.1 (H₁ - H₂)) : Circle) : ℂ) = z₁⁻¹ * z₂ := by
    rw [← hexp_split]
    field_simp [hu_ne, hz₁]
    linear_combination hscalar
  exact (eq_inv_mul_iff_mul_eq₀ hν0_ne).2 hprod

/-- Given `n₀ ∈ N_G(M) ∖ M`, `a ∈ A_M(F)` with `L.dualPair x₀ (HM(n₀ a n₀⁻¹) - HM(a)) ≠ 0`, and
any `n ∈ N_G(M)` with the same signed permutation as `n₀`, an intertwining equivalence between
`ω_{ν₀+x} ∘ Ad(n)` and `ω_{ν₀+x}` forces `Circle.exp ⟨x, HM(n₀ a n₀⁻¹) - HM(a)⟩` to equal a
fixed constant independent of `x` and `n`. -/
private theorem circleExp_eq_of_unramTwist_equiv {ω : UnitaryRep ↥L.M} [Nontrivial ω.H]
    {ψ : ↥(L.AMF.subgroupOf L.M) →* unitary ℂ}
    (hψ : ∀ (z : ↥(L.AMF.subgroupOf L.M)) (v : ω.H), ω.ρ z.1 v = (ψ z : ℂ) • v)
    (ν₀ : L.aMDual) (x : ↥L.aMGDual)
    {n₀ n : ↥(Subgroup.normalizer (L.M : Set ↥d.G))}
    (hperm_eq : L.normalizerPerm n₀ = L.normalizerPerm n)
    {a : ↥L.M} (ha : (a : ↥d.G) ∈ L.AMF)
    (heq : ((L.unramTwist ω (ν₀ + x.1)).comap (L.M.normalizerConj n).toMonoidHom
      (L.M.normalizerConj n).continuous).IsEquivalent (L.unramTwist ω (ν₀ + x.1))) :
    let Hdiff := L.HM (L.M.normalizerConj n₀ a) - L.HM a
    let a' : ↥(L.AMF.subgroupOf L.M) := ⟨L.M.normalizerConj n₀ a, L.normalizerPerm_AMF n₀ ha⟩
    (Circle.exp (L.dualPair x.1 Hdiff) : ℂ) =
      ((Circle.exp (L.dualPair ν₀ Hdiff) : Circle) : ℂ)⁻¹ *
        ((ψ a' : ℂ)⁻¹ * (ψ ⟨a, ha⟩ : ℂ)) := by
  obtain ⟨E, hE⟩ := heq
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : ω.H)
  have hqM : (n : ↥d.G) * (n₀ : ↥d.G)⁻¹ ∈ L.M :=
    L.mul_inv_mem_M_of_normalizerPerm_eq n₀ n hperm_eq
  let m : ↥L.M := ⟨(n : ↥d.G) * (n₀ : ↥d.G)⁻¹, hqM⟩
  have hconj_eq : L.M.normalizerConj n a = m * L.M.normalizerConj n₀ a * m⁻¹ := by
    apply Subtype.ext
    simp only [m, Subgroup.coe_normalizerConj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have hHM_eq : L.HM (L.M.normalizerConj n a) = L.HM (L.M.normalizerConj n₀ a) := by
    rw [hconj_eq, L.HM_conj]
  have hψ_conj : ∀ (b : ↥(L.AMF.subgroupOf L.M)),
      (ψ ⟨m * b.1 * m⁻¹, L.conj_mem_AMF m.2 b.2⟩ : ℂ) = (ψ b : ℂ) := fun b => by
    have h1 : ω.ρ (m * b.1 * m⁻¹) v₀ = (ψ ⟨m * b.1 * m⁻¹, L.conj_mem_AMF m.2 b.2⟩ : ℂ) • v₀ :=
      hψ ⟨m * b.1 * m⁻¹, L.conj_mem_AMF m.2 b.2⟩ v₀
    have h2 : ω.ρ (m * b.1 * m⁻¹) v₀ = (ψ b : ℂ) • v₀ := by
      have hm1 : ω.ρ (m * b.1 * m⁻¹) v₀ = ω.ρ m (ω.ρ b.1 (ω.ρ m⁻¹ v₀)) := by
        rw [map_mul, map_mul]; rfl
      have hb1 : ω.ρ b.1 (ω.ρ m⁻¹ v₀) = (ψ b : ℂ) • ω.ρ m⁻¹ v₀ := hψ b (ω.ρ m⁻¹ v₀)
      have hm2 : ω.ρ m (ω.ρ m⁻¹ v₀) = v₀ := by
        have := congrArg (fun T => T v₀) (map_mul ω.ρ m m⁻¹)
        rw [mul_inv_cancel, map_one] at this
        exact this.symm
      rw [hm1, hb1, map_smul, hm2]
    exact smul_left_injective ℂ hv₀ (h1.symm.trans h2)
  have hψ_eq : (ψ ⟨L.M.normalizerConj n a, L.normalizerPerm_AMF n ha⟩ : ℂ) =
      (ψ ⟨L.M.normalizerConj n₀ a, L.normalizerPerm_AMF n₀ ha⟩ : ℂ) := by
    have hsub : (⟨L.M.normalizerConj n a, L.normalizerPerm_AMF n ha⟩ :
        ↥(L.AMF.subgroupOf L.M)) =
        ⟨m * L.M.normalizerConj n₀ a * m⁻¹,
          L.conj_mem_AMF m.2 (L.normalizerPerm_AMF n₀ ha)⟩ :=
      Subtype.ext hconj_eq
    rw [hsub]
    exact hψ_conj ⟨L.M.normalizerConj n₀ a, L.normalizerPerm_AMF n₀ ha⟩
  have hEv₀ : E v₀ ≠ 0 := fun h0 => hv₀ (E.injective (h0.trans (map_zero E).symm))
  have hact_lhs : E ((L.unramTwist ω (ν₀ + x.1)).ρ (L.M.normalizerConj n a) v₀) =
      (((L.unitaryUnramChar (ν₀ + x.1) (L.M.normalizerConj n a) : Circle) : ℂ) *
        (ψ ⟨L.M.normalizerConj n a, L.normalizerPerm_AMF n ha⟩ : ℂ)) • E v₀ := by
    have h1 : (L.unramTwist ω (ν₀ + x.1)).ρ (L.M.normalizerConj n a) v₀ =
        (((L.unitaryUnramChar (ν₀ + x.1) (L.M.normalizerConj n a) : Circle) : ℂ) *
          (ψ ⟨L.M.normalizerConj n a, L.normalizerPerm_AMF n ha⟩ : ℂ)) • v₀ := by
      change ((L.unitaryUnramChar (ν₀ + x.1) (L.M.normalizerConj n a) : Circle) : ℂ) •
        ω.ρ (L.M.normalizerConj n a) v₀ = _
      rw [hψ ⟨L.M.normalizerConj n a, L.normalizerPerm_AMF n ha⟩ v₀, smul_smul]
    rw [h1]
    exact E.map_smul _ v₀
  have hact_rhs : (L.unramTwist ω (ν₀ + x.1)).ρ a (E v₀) =
      (((L.unitaryUnramChar (ν₀ + x.1) a : Circle) : ℂ) * (ψ ⟨a, ha⟩ : ℂ)) • E v₀ := by
    change ((L.unitaryUnramChar (ν₀ + x.1) a : Circle) : ℂ) • ω.ρ a (E v₀) = _
    rw [hψ ⟨a, ha⟩ (E v₀)]
    exact smul_smul _ _ (E v₀)
  have hscalar :
      ((Circle.exp (L.dualPair (ν₀ + x.1) (L.HM (L.M.normalizerConj n₀ a))) : Circle) : ℂ) *
        (ψ ⟨L.M.normalizerConj n₀ a, L.normalizerPerm_AMF n₀ ha⟩ : ℂ) =
      ((Circle.exp (L.dualPair (ν₀ + x.1) (L.HM a)) : Circle) : ℂ) * (ψ ⟨a, ha⟩ : ℂ) := by
    have hs := smul_left_injective ℂ hEv₀ (hact_lhs.symm.trans ((hE a v₀).trans hact_rhs))
    rwa [unitaryUnramChar_apply, unitaryUnramChar_apply, hHM_eq, hψ_eq] at hs
  have hψ_ne : (ψ ⟨L.M.normalizerConj n₀ a, L.normalizerPerm_AMF n₀ ha⟩ : ℂ) ≠ 0 := by
    intro h0
    have h1 := (ψ ⟨L.M.normalizerConj n₀ a, L.normalizerPerm_AMF n₀ ha⟩).property.2
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact L.circleExp_eq_of_char_intertwine hψ_ne hscalar

/-- **The `G`-regular twists are dense in each translate `ν₀ + (a_M^G)^*`** (in fact they contain
an open dense set): for any nontrivial unitary representation `ω` of `M = L.M` with a unitary
central character on `A_M(F)` and any `ν₀ ∈ a*_M`, the set of `x ∈ (a_M^G)^*` for which
`ω_{i(ν₀ + x)}` is `G`-regular is dense in `(a_M^G)^*`. -/
theorem dense_isGRegular_unramTwist_shift {ω : UnitaryRep ↥L.M} [Nontrivial ω.H]
    (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter (L.AMF.subgroupOf L.M))
    (ν₀ : L.aMDual) :
    Dense {x : ↥L.aMGDual | IsGRegular L.M (L.unramTwist ω (ν₀ + x.1))} := by
  classical
  obtain ⟨ψ, hψ⟩ := hχ
  have hgood : ∀ s : L.SignedPermPair,
      ∃ U : Set ↥L.aMGDual, IsOpen U ∧ Dense U ∧
        ∀ x ∈ U, ∀ n : ↥(Subgroup.normalizer (L.M : Set ↥d.G)),
          (n : ↥d.G) ∉ L.M → L.normalizerPerm n = s →
          ¬ ((L.unramTwist ω (ν₀ + x.1)).comap (L.M.normalizerConj n).toMonoidHom
            (L.M.normalizerConj n).continuous).IsEquivalent (L.unramTwist ω (ν₀ + x.1)) := by
    intro s
    by_cases h : ∃ n : ↥(Subgroup.normalizer (L.M : Set ↥d.G)),
        (n : ↥d.G) ∉ L.M ∧ L.normalizerPerm n = s
    · obtain ⟨n₀, hn₀, hperm₀⟩ := h
      obtain ⟨x₀, a, ha, hne⟩ := L.exists_aMGDual_AMF_dualPair_ne_zero n₀ hn₀
      let Hdiff : L.aM := L.HM (L.M.normalizerConj n₀ a) - L.HM a
      let a' : ↥(L.AMF.subgroupOf L.M) := ⟨L.M.normalizerConj n₀ a, L.normalizerPerm_AMF n₀ ha⟩
      let z : ℂ := ((Circle.exp (L.dualPair ν₀ Hdiff) : Circle) : ℂ)⁻¹ *
        ((ψ a' : ℂ)⁻¹ * (ψ ⟨a, ha⟩ : ℂ))
      let ℓ : ↥L.aMGDual →L[ℝ] ℝ :=
        { toFun := fun x : ↥L.aMGDual => L.dualPair x.1 Hdiff
          map_add' := fun x y => L.dualPair_add_left x.1 y.1 Hdiff
          map_smul' := fun r x => by
            simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, dualPair,
              Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
          cont := (L.continuous_dualPair_left Hdiff).comp continuous_subtypeVal }
      have hℓ_ne : ℓ ≠ 0 := fun h0 => hne (congrArg (fun f => f x₀) h0)
      obtain ⟨hUo, hUd⟩ := isOpen_and_dense_circleExp_ne ℓ hℓ_ne z
      refine ⟨{x : ↥L.aMGDual | (Circle.exp (ℓ x) : ℂ) ≠ z}, hUo, hUd,
        fun x hx n _ hpermn heq => hx ?_⟩
      exact L.circleExp_eq_of_unramTwist_equiv hψ ν₀ x (hperm₀.trans hpermn.symm) ha heq
    · exact ⟨Set.univ, isOpen_univ, dense_univ, fun _ _ n hn hpermn _ => h ⟨n, hn, hpermn⟩⟩
  choose U hUo hUd hU_reg using hgood
  have hInter := isOpen_and_dense_iInter_finite fun s => ⟨hUo s, hUd s⟩
  refine hInter.2.mono fun x hx n hn heq => ?_
  exact hU_reg (L.normalizerPerm n) x (Set.mem_iInter.1 hx (L.normalizerPerm n)) n hn rfl heq

/-- Corollary of `dense_isGRegular_unramTwist_shift` for square-integrable `ω`. -/
theorem dense_isGRegular_unramTwist_shift_of_isSquareIntegrable {ω : UnitaryRep ↥L.M}
    (hω : L.IsSquareIntegrable ω) (ν₀ : L.aMDual) :
    Dense {x : ↥L.aMGDual | IsGRegular L.M (L.unramTwist ω (ν₀ + x.1))} := by
  have : Nontrivial ω.H := hω.1.1
  exact L.dense_isGRegular_unramTwist_shift hω.2.choose ν₀

end ReducedLeviDatum

/-- **Density of `G`-regular twists for `ParIndData`**: if `D.leviRep hL` is square-integrable,
then in every translate `ν₀ + (a_M^G)^*` the `x ∈ (a_M^G)^*` for which
`(D.unramTwist L hL (ν₀ + x)).leviRep hL` is `G`-regular are dense in `(a_M^G)^*`. -/
theorem ParIndData.dense_isGRegular_unramTwist_shift (D : d.ParIndData)
    (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)
    (hσ : L.IsSquareIntegrable (D.leviRep hL)) (ν₀ : L.aMDual) :
    Dense {x : ↥L.aMGDual | IsGRegular L.M ((D.unramTwist L hL (ν₀ + x.1)).leviRep hL)} := by
  have heq : {x : ↥L.aMGDual | IsGRegular L.M ((D.unramTwist L hL (ν₀ + x.1)).leviRep hL)} =
      {x : ↥L.aMGDual | IsGRegular L.M (L.unramTwist (D.leviRep hL) (ν₀ + x.1))} := by
    ext x
    exact isGRegular_congr (D.isEquivalent_comap_unramTwist L hL (ν₀ + x.1))
  rw [heq]
  exact L.dense_isGRegular_unramTwist_shift_of_isSquareIntegrable hσ ν₀

/-! ## 4. Square-integrable implies weakly contained in the left regular representation -/

namespace ReducedLeviDatum

variable (L : d.ReducedLeviDatum)

/-- **Every square-integrable representation of `M = L.M` is weakly contained in `leftRegular M`.**
Specialization of `IsSquareIntegrableMod.weaklyContainedIn_leftRegular` to `M = L.M`,
`A = A_M(F) ∩ M`, and `H = L.HM`. -/
theorem IsSquareIntegrable.weaklyContainedIn_leftRegular {ω : UnitaryRep ↥L.M}
    (hω : L.IsSquareIntegrable ω) :
    WeaklyContainedIn ω (leftRegular ↥L.M) := by
  have : (Measure.haar : Measure ↥L.M).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_modularCharacter_eq_one_of_regular Measure.haar
      L.modularCharacter_M_eq_one
  have hA_closed : IsClosed ((L.AMF.subgroupOf L.M : Subgroup ↥L.M) : Set ↥L.M) :=
    L.isClosed_AMF.preimage continuous_subtypeVal
  have hker_eq : {a : ↥(L.AMF.subgroupOf L.M) | L.HM a.1 = 0} =
      {a : ↥(L.AMF.subgroupOf L.M) | ((a.1 : ↥L.M) : ↥d.G) ∈ d.latticeK L.bWFin L.bVFin} := by
    ext a
    exact L.HM_eq_zero_iff_mem_latticeK a.2
  have hker_open : IsOpen {a : ↥(L.AMF.subgroupOf L.M) | L.HM a.1 = 0} := by
    rw [hker_eq]
    exact (d.isOpen_latticeK L.bWFin L.bVFin).preimage
      (continuous_subtypeVal.comp continuous_subtypeVal)
  have hker_compact : IsCompact {a : ↥(L.AMF.subgroupOf L.M) | L.HM a.1 = 0} := by
    rw [hker_eq]
    let emb : ↥(L.AMF.subgroupOf L.M) → ↥d.G := fun a => (a.1 : ↥L.M)
    have hemb : Topology.IsClosedEmbedding emb :=
      L.isLevi.isClosed.isClosedEmbedding_subtypeVal.comp hA_closed.isClosedEmbedding_subtypeVal
    exact hemb.isCompact_preimage (d.isCompact_latticeK L.bWFin L.bVFin)
  let Λ : AddSubgroup L.aM :=
    { carrier := L.HMAMF
      zero_mem' := ⟨⟨1, L.AMF.one_mem⟩, L.HM_one⟩
      add_mem' := by
        rintro _ _ ⟨⟨a, ha⟩, rfl⟩ ⟨⟨b, hb⟩, rfl⟩
        exact ⟨⟨a * b, L.AMF.mul_mem ha hb⟩, L.HM_mul a b⟩
      neg_mem' := by
        rintro _ ⟨⟨a, ha⟩, rfl⟩
        exact ⟨⟨a⁻¹, L.AMF.inv_mem ha⟩, L.HM_inv a⟩ }
  have hΛ : ∀ e : L.aM, e ∈ Λ ↔ ∃ a : ↥(L.AMF.subgroupOf L.M), L.HM a.1 = e := fun e => by
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨⟨a.1, a.2⟩, rfl⟩
  have hΛ_disc : DiscreteTopology Λ.toIntSubmodule := by
    have : DiscreteTopology L.rangeHM.toIntSubmodule := L.rangeHM_isLattice.1
    let ι : Λ.toIntSubmodule → L.rangeHM.toIntSubmodule := fun x =>
      ⟨x.1, by obtain ⟨a, ha⟩ := (hΛ x.1).1 x.2; exact ⟨a.1, ha⟩⟩
    have hι_inj : Function.Injective ι := fun x y h => Subtype.ext (congrArg (fun z => z.1) h)
    have hι_cont : Continuous ι := continuous_subtypeVal.subtype_mk _
    exact DiscreteTopology.of_continuous_injective hι_cont hι_inj
  have hΛ_span : Submodule.span ℝ (Λ.toIntSubmodule : Set L.aM) = ⊤ := L.span_HMAMF_eq_top
  exact IsSquareIntegrableMod.weaklyContainedIn_leftRegular hA_closed L.HM L.HM_one L.HM_mul
    L.continuous_HM hker_open hker_compact Λ hΛ hΛ_disc hΛ_span hω

/-- **Every square-integrable representation of `M = L.M` is tempered.** -/
theorem IsSquareIntegrable.isTempered {ω : UnitaryRep ↥L.M} (hω : L.IsSquareIntegrable ω) :
    IsTempered ω :=
  ⟨hω.1, hω.weaklyContainedIn_leftRegular⟩

end ReducedLeviDatum

/-- **For `ParIndData` with square-integrable inducing representation, `D.σ` is weakly contained
in `leftRegular (P/U)`.** -/
theorem ParIndData.weaklyContainedIn_σ_of_isSquareIntegrable (D : d.ParIndData)
    (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)
    (hσ : L.IsSquareIntegrable (D.leviRep hL)) :
    WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)) := by
  let e : d.LeviQuot D.FW D.FV ≃ₜ* ↥L.M := hL.leviQuotContinuousMulEquiv.symm
  have hw : WeaklyContainedIn ((D.leviRep hL).comap e.toMonoidHom e.continuous)
      (leftRegular (d.LeviQuot D.FW D.FV)) :=
    hσ.weaklyContainedIn_leftRegular.comap_leftRegular e.toMonoidHom e.toHomeomorph.isProperMap
  refine hw.of_equiv ⟨LinearIsometryEquiv.refl ℂ D.σ.H, fun q v => ?_⟩
  change D.σ.ρ (hL.leviQuotContinuousMulEquiv (hL.leviQuotContinuousMulEquiv.symm q)) v = D.σ.ρ q v
  rw [ContinuousMulEquiv.apply_symm_apply]

/-- **For `ParIndData` with square-integrable inducing representation, `D.σ` is tempered.** -/
theorem ParIndData.isTempered_σ_of_isSquareIntegrable (D : d.ParIndData)
    (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)
    (hσ : L.IsSquareIntegrable (D.leviRep hL)) :
    IsTempered D.σ := by
  refine ⟨?_, D.weaklyContainedIn_σ_of_isSquareIntegrable L hL hσ⟩
  let e : d.LeviQuot D.FW D.FV ≃ₜ* ↥L.M := hL.leviQuotContinuousMulEquiv.symm
  have heq : ((D.leviRep hL).comap e.toMonoidHom e.continuous).IsEquivalent D.σ :=
    ⟨LinearIsometryEquiv.refl ℂ D.σ.H, fun q v => by
      change D.σ.ρ (hL.leviQuotContinuousMulEquiv (hL.leviQuotContinuousMulEquiv.symm q)) v =
        D.σ.ρ q v
      rw [ContinuousMulEquiv.apply_symm_apply]⟩
  refine (UnitaryRep.isIrreducible_congr heq).1 ⟨hσ.1.1, fun W hW hWi => ?_⟩
  exact hσ.1.2 W hW fun m v hv => by
    have h := hWi (hL.leviQuotContinuousMulEquiv m) v hv
    change (D.leviRep hL).ρ (e (hL.leviQuotContinuousMulEquiv m)) v ∈ W at h
    rwa [ContinuousMulEquiv.symm_apply_apply] at h

end GGPData

end GSpinGGP
