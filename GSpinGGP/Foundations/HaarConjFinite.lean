/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.HaarLocal
import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj

/-!
# Conjugation by an element of finite order modulo a subgroup

If `w` normalizes a unimodular subgroup `S ≤ G` and a power `wⁿ`, `n ≠ 0`, lies in `S`, conjugation
by `w` preserves the Haar measures of `S` (`MeasureTheory.map_normalizerConj_eq_self_of_pow_mem`).
-/

open Subgroup MeasureTheory.Measure

namespace MeasureTheory

/-- **Conjugation by an element of finite order modulo `S` preserves Haar measure on `S`**, for `S`
unimodular: if `wⁿ ∈ S`, `n ≠ 0`, the `n`-th power of the conjugation is an inner automorphism of
`S`, so its modulus is `1`, and the modulus is multiplicative on the normalizer of `S`. -/
theorem map_normalizerConj_eq_self_of_pow_mem {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {S : Subgroup G} [LocallyCompactSpace ↥S] [MeasurableSpace ↥S]
    [BorelSpace ↥S] (μ : Measure ↥S) [μ.IsHaarMeasure] [μ.Regular] [μ.IsMulRightInvariant]
    (w : normalizer (S : Set G)) {n : ℕ} (hn : n ≠ 0) (hw : (w : G) ^ n ∈ S) :
    μ.map (S.normalizerConj w) = μ := by
  let χ : normalizer (S : Set G) →* NNReal :=
    ⟨⟨fun g => mulEquivHaarChar (S.normalizerConj g), by
      rw [normalizerConj_one, mulEquivHaarChar_refl]⟩, mulEquivHaarChar_normalizerConj_mul⟩
  have h : χ (w ^ n) = 1 := mulEquivHaarChar_eq_one_of_map_eq μ (by
    rw [show (S.normalizerConj (w ^ n) : ↥S → ↥S) =
        (· * (⟨_, hw⟩ : ↥S)⁻¹) ∘ ((⟨_, hw⟩ : ↥S) * ·) from funext fun s => Subtype.ext (by simp),
      ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self, map_mul_right_eq_self])
  rw [map_pow, pow_eq_one_iff_of_nonneg (by positivity) hn] at h
  simpa [show mulEquivHaarChar (S.normalizerConj w) = 1 from h] using
    mulEquivHaarChar_smul_map μ (S.normalizerConj w)

end MeasureTheory
