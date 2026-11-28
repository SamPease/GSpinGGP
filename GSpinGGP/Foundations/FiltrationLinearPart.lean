/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.FiltrationHaar

/-!
# Injective maps that are triangular for a filtration carry Haar measure to Haar measure

Let `E = Fil 0 ⊇ Fil 1 ⊇ ⋯ ⊇ Fil n = 0` be a decreasing filtration of a finite-dimensional vector
space and `T : E → E` a map that is *graded-linear*: for `y ∈ Fil k`, `T y ∈ Fil k`, and modulo
`Fil (k + 1)` the map `y ↦ T y` is additive, homogeneous, and `T (x + y) ≡ T x + T y` for every
`x`.  If `T` is injective, then its graded pieces are injective as well, and `T` has a *linear
part*: a linear automorphism `L` of `E` preserving the filtration with
`T (x + y) − T x − L y ∈ Fil (k + 1)` for `y ∈ Fil k`
(`Submodule.exists_linearMap_of_antitone_graded`).  Then
`L⁻¹ ∘ T` is unipotent for the filtration, so it preserves Haar measure
(`measurePreserving_of_filtration_of_t2`), and `T` carries every additive Haar measure to its image
under `L`, again an additive Haar measure (`exists_map_eq_map_of_filtration`,
`isAddHaarMeasure_map_of_filtration`).

This is the change of variables `N ↦ log (e^{−X} e^{X + N})` on the Lie algebra of a unipotent
radical, whose linear part `(1 − e^{−ad X}) / ad X` is not the identity; here the linear part is
obtained from the graded pieces of the map itself, and its invertibility from the injectivity of
the map, so no power series in `ad X` is needed.
-/

open MeasureTheory Measure Function

namespace Submodule

section Algebra

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- **Successive approximation**: a map `T` with `T 0 = 0` whose increments on `Fil j` (`j ≥ m`)
are given, modulo `Fil (j + 1)`, by a linear map `L` that is onto each `Fil j` from `Fil j`, takes
every value in `Fil m` at a point of `Fil m`. -/
theorem exists_eq_of_antitone_of_linear_approx {Fil : ℕ → Submodule K E} (hanti : Antitone Fil)
    {n : ℕ}
    (hn : Fil n = ⊥) {T : E → E} {L : E →ₗ[K] E} {m : ℕ} (hT0 : T 0 = 0)
    (hL : ∀ j, m ≤ j → ∀ r ∈ Fil j, ∃ y ∈ Fil j, L y = r)
    (hTL : ∀ j, m ≤ j → ∀ x, ∀ y ∈ Fil j, T (x + y) - T x - L y ∈ Fil (j + 1))
    {z : E} (hz : z ∈ Fil m) : ∃ x ∈ Fil m, T x = z := by
  have key : ∀ i : ℕ, ∃ x ∈ Fil m, z - T x ∈ Fil (m + i) := by
    intro i
    induction i with
    | zero => exact ⟨0, zero_mem _, by simpa [hT0] using hz⟩
    | succ i ih =>
      obtain ⟨x, hx, hr⟩ := ih
      obtain ⟨y, hy, hLy⟩ := hL (m + i) (by omega) _ hr
      refine ⟨x + y, add_mem hx (hanti (by omega) hy), ?_⟩
      have h := hTL (m + i) (by omega) x y hy
      have e : z - T (x + y) = -(T (x + y) - T x - L y) := by rw [hLy]; abel
      rw [e, ← add_assoc]
      exact neg_mem h
  obtain ⟨x, hx, hr⟩ := key n
  refine ⟨x, hx, ?_⟩
  have : z - T x ∈ Fil n := hanti (by omega) hr
  rw [hn, Submodule.mem_bot, sub_eq_zero] at this
  exact this.symm

/-- A linear map that preserves `Fil j` and is injective on the graded pieces `Fil j / Fil (j + 1)`
for `j ≥ m` maps `Fil j` onto `Fil j` (`j ≥ m`, finite dimension). -/
theorem exists_apply_eq_of_antitone [FiniteDimensional K E] {Fil : ℕ → Submodule K E}
    (hanti : Antitone Fil) {n : ℕ} (hn : Fil n = ⊥) {L : E →ₗ[K] E} {m : ℕ}
    (hpres : ∀ j, m ≤ j → ∀ y ∈ Fil j, L y ∈ Fil j)
    (hgr : ∀ j, m ≤ j → ∀ y ∈ Fil j, L y ∈ Fil (j + 1) → y ∈ Fil (j + 1))
    {j : ℕ} (hj : m ≤ j) {r : E} (hr : r ∈ Fil j) : ∃ y ∈ Fil j, L y = r := by
  set Lj : Fil j →ₗ[K] Fil j := L.restrict (fun y hy => hpres j hj y hy)
  have hinj : Injective Lj := by
    intro y y' hyy'
    have h0 : L ((y : E) - y') = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hyy'
    have hmem : ∀ i, (y : E) - y' ∈ Fil (j + i) := by
      intro i
      induction i with
      | zero => exact sub_mem y.2 y'.2
      | succ i ih => exact hgr (j + i) (by omega) _ ih (by rw [h0]; exact zero_mem _)
    have := hanti (show n ≤ j + n by omega) (hmem n)
    rw [hn, Submodule.mem_bot, sub_eq_zero] at this
    exact Subtype.ext this
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨r, hr⟩
  exact ⟨y, y.2, congrArg Subtype.val hy⟩

/-- **The linear part of an injective graded-linear map.**  Let `Fil` be a decreasing filtration
of a finite-dimensional space with `Fil n = 0`, and `T` injective with, for `y ∈ Fil k`:
`T y ∈ Fil k`, `T (x + y) − T x − T y ∈ Fil (k + 1)` for every `x`, and
`T (c • y) − c • T y ∈ Fil (k + 1)`.  Then there is a linear map `L` with, for `y ∈ Fil k`:
`L y ∈ Fil k`, `T y − L y ∈ Fil (k + 1)`, and `L y ∈ Fil (k + 1) → y ∈ Fil (k + 1)` (the graded
pieces of `L` are injective).

Downward induction on `k`: on `Fil (k + 1)` the map `T` is onto
(`exists_eq_of_antitone_of_linear_approx`, using
the linear part already built there), so `T y ∈ Fil (k + 1)` with `y ∈ Fil k` forces
`y ∈ Fil (k + 1)` by injectivity; on a complement of `Fil (k + 1)` in `Fil k` take a linear lift of
the linear map `y ↦ T y mod Fil (k + 1)`. -/
theorem exists_linearMap_of_antitone_graded [FiniteDimensional K E] {Fil : ℕ → Submodule K E}
    (hanti : Antitone Fil) {n : ℕ} (hn : Fil n = ⊥) {T : E → E} (hinj : Injective T)
    (hpres : ∀ k, ∀ y ∈ Fil k, T y ∈ Fil k)
    (hadd : ∀ k x, ∀ y ∈ Fil k, T (x + y) - T x - T y ∈ Fil (k + 1))
    (hsmul : ∀ k (c : K), ∀ y ∈ Fil k, T (c • y) - c • T y ∈ Fil (k + 1)) :
    ∃ L : E →ₗ[K] E, ∀ k, ∀ y ∈ Fil k, L y ∈ Fil k ∧ T y - L y ∈ Fil (k + 1) ∧
      (L y ∈ Fil (k + 1) → y ∈ Fil (k + 1)) := by
  have hbot : ∀ j, n ≤ j → ∀ y ∈ Fil j, y = 0 := fun j hj y hy => by
    have := hanti hj hy
    rwa [hn, Submodule.mem_bot] at this
  have hT0 : T 0 = 0 := hbot n le_rfl _ (by
    have := hadd n 0 0 (zero_mem _)
    simp only [add_zero, sub_self, zero_sub, neg_mem_iff] at this
    exact hanti (by omega) this)
  let P : ℕ → Prop := fun k => ∃ L : E →ₗ[K] E, ∀ j, k ≤ j → ∀ y ∈ Fil j, L y ∈ Fil j ∧
      T y - L y ∈ Fil (j + 1) ∧ (L y ∈ Fil (j + 1) → y ∈ Fil (j + 1))
  have hstep : ∀ k, P (k + 1) → P k := by
    rintro k ⟨L', hL'⟩
    have hsurj : ∀ z ∈ Fil (k + 1), ∃ x ∈ Fil (k + 1), T x = z := fun z hz =>
      exists_eq_of_antitone_of_linear_approx hanti hn hT0
        (fun j hj r hr => exists_apply_eq_of_antitone hanti hn
          (fun j' hj' y hy => (hL' j' hj' y hy).1) (fun j' hj' y hy => (hL' j' hj' y hy).2.2)
          hj hr)
        (fun j hj x y hy => by
          have e : T (x + y) - T x - L' y = (T (x + y) - T x - T y) + (T y - L' y) := by abel
          rw [e]
          exact add_mem (hadd j x y hy) (hL' j hj y hy).2.1) hz
    obtain ⟨Ck, hCk⟩ := Submodule.exists_isCompl (Fil k)
    obtain ⟨C1, hC1⟩ := Submodule.exists_isCompl (Fil (k + 1))
    set Q := (Fil k).projection Ck hCk with hQdef
    set Pr := (Fil (k + 1)).projection C1 hC1 with hPrdef
    have hQ : ∀ y, Q y ∈ Fil k := fun y => Submodule.projection_apply_mem _ _
    have hQ' : ∀ y ∈ Fil k, Q y = y := fun y hy => Submodule.projection_apply_of_mem_left _ hy
    have hPr : ∀ y, Pr y ∈ Fil (k + 1) := fun y => Submodule.projection_apply_mem _ _
    have hPr' : ∀ y ∈ Fil (k + 1), Pr y = y := fun y hy =>
      Submodule.projection_apply_of_mem_left _ hy
    let ℓ : E →ₗ[K] E ⧸ Fil (k + 1) :=
      { toFun := fun y => Submodule.Quotient.mk (T (Q y))
        map_add' := fun y y' => by
          rw [map_add, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq, ← sub_sub]
          exact hadd k (Q y) (Q y') (hQ y')
        map_smul' := fun c y => by
          rw [map_smul, RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
          exact hsmul k c (Q y) (hQ y) }
    obtain ⟨s, hs⟩ :=
      (Fil (k + 1)).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
    have hsℓ : ∀ y, T (Q y) - s (ℓ y) ∈ Fil (k + 1) := fun y => by
      have h1 : (Fil (k + 1)).mkQ (s (ℓ y)) = ℓ y := LinearMap.congr_fun hs (ℓ y)
      rw [← Submodule.Quotient.eq]
      exact h1.symm
    let L₀ : E →ₗ[K] E := s ∘ₗ ℓ ∘ₗ (LinearMap.id - Pr) + L' ∘ₗ Pr
    have hL₀ : ∀ y, L₀ y = s (ℓ (y - Pr y)) + L' (Pr y) := fun y => rfl
    refine ⟨L₀, fun j hj y hy => ?_⟩
    rcases hj.lt_or_eq with hj | rfl
    · have hy1 : y ∈ Fil (k + 1) := hanti hj hy
      have e : L₀ y = L' y := by
        rw [hL₀, hPr' y hy1, sub_self, map_zero, map_zero, zero_add]
      rw [e]
      exact hL' j hj y hy
    · have hy₀ : y - Pr y ∈ Fil k := sub_mem hy (hanti (by omega) (hPr y))
      have e := hL₀ y
      have hb : T y - (s (ℓ (y - Pr y)) + L' (Pr y)) ∈ Fil (k + 1) := by
        have e2 : T y - (s (ℓ (y - Pr y)) + L' (Pr y)) =
            (T ((y - Pr y) + Pr y) - T (y - Pr y) - T (Pr y)) +
              (T (Q (y - Pr y)) - s (ℓ (y - Pr y))) + (T (Pr y) - L' (Pr y)) := by
          rw [hQ' _ hy₀, sub_add_cancel]
          abel
        rw [e2]
        refine add_mem (add_mem (hadd k _ _ (hanti (by omega) (hPr y))) (hsℓ _)) ?_
        exact sub_mem (hpres _ _ (hPr y)) (hL' (k + 1) le_rfl _ (hPr y)).1
      rw [e]
      refine ⟨?_, hb, fun hLy => ?_⟩
      · have := sub_mem (hpres k y hy) (hanti (by omega) hb)
        simpa using this
      · have hTy : T y ∈ Fil (k + 1) := by
          have := add_mem hb hLy
          simpa using this
        obtain ⟨x, hx, hTx⟩ := hsurj _ hTy
        rw [← hinj hTx]
        exact hx
  have hP : ∀ i, P (n - i) := by
    intro i
    induction i with
    | zero => exact ⟨0, fun j hj y hy => by rw [hbot j (by omega) y hy]; simp [hT0]⟩
    | succ i ih =>
      by_cases h : i < n
      · have e : n - i = (n - (i + 1)) + 1 := by omega
        rw [e] at ih
        exact hstep _ ih
      · have e : n - (i + 1) = n - i := by omega
        rw [e]
        exact ih
  obtain ⟨L, hL⟩ := hP n
  exact ⟨L, fun k y hy => hL k (by omega) y hy⟩

end Algebra

end Submodule

namespace MeasureTheory

section Measure

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]

/-- **An injective graded-linear map carries Haar measure as its linear part does.**  For a
continuous injective `T` on a finite-dimensional Hausdorff topological vector space filtered by
`E = Fil 0 ⊇ ⋯ ⊇ Fil n = 0`, with (for `y ∈ Fil k`) `T y ∈ Fil k`,
`T (x + y) − T x − T y ∈ Fil (k + 1)` and `T (c • y) − c • T y ∈ Fil (k + 1)`, there is a continuous
linear automorphism `L` with `T_* μ = L_* μ` for every additive Haar measure `μ`
(`Submodule.exists_linearMap_of_antitone_graded`, then `measurePreserving_of_filtration_of_t2`
for `L⁻¹ ∘ T`). -/
theorem exists_map_eq_map_of_filtration {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
    [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) (Fil : ℕ → Submodule 𝕜 E) (hanti : Antitone Fil) (h0 : Fil 0 = ⊤)
    (hn : Fil n = ⊥) {T : E → E} (hT : Continuous T) (hinj : Injective T)
    (hpres : ∀ k, ∀ y ∈ Fil k, T y ∈ Fil k)
    (hadd : ∀ k x, ∀ y ∈ Fil k, T (x + y) - T x - T y ∈ Fil (k + 1))
    (hsmul : ∀ k (c : 𝕜), ∀ y ∈ Fil k, T (c • y) - c • T y ∈ Fil (k + 1))
    (μ : Measure E) [μ.IsAddHaarMeasure] : ∃ L : E ≃L[𝕜] E, μ.map T = μ.map L := by
  have : ProperSpace 𝕜 := .of_locallyCompactSpace 𝕜
  obtain ⟨L, hL⟩ := Submodule.exists_linearMap_of_antitone_graded hanti hn hinj hpres hadd hsmul
  have hLinj : Injective L := by
    intro y y' hyy'
    have h0' : L (y - y') = 0 := by rw [map_sub, hyy', sub_self]
    have hmem : ∀ i, y - y' ∈ Fil i := by
      intro i
      induction i with
      | zero => rw [h0]; exact Submodule.mem_top
      | succ i ih => exact (hL i _ ih).2.2 (by rw [h0']; exact zero_mem _)
    have := hmem n
    rwa [hn, Submodule.mem_bot, sub_eq_zero] at this
  let Le : E ≃L[𝕜] E := (LinearEquiv.ofInjectiveEndo L hLinj).toContinuousLinearEquiv
  have hLe : ∀ y, Le y = L y := fun _ => rfl
  have hinv : ∀ k, ∀ z ∈ Fil k, Le.symm z ∈ Fil k := fun k z hz => by
    obtain ⟨y, hy, hLy⟩ := Submodule.exists_apply_eq_of_antitone hanti hn (m := 0)
      (fun j _ y hy => (hL j y hy).1) (fun j _ y hy => (hL j y hy).2.2) (Nat.zero_le k) hz
    have e : Le.symm z = y := by rw [ContinuousLinearEquiv.symm_apply_eq, hLe, hLy]
    rw [e]
    exact hy
  set T' : E → E := fun x => Le.symm (T x) with hT'def
  have hT' : Continuous T' := Le.symm.continuous.comp hT
  have hT'k : ∀ k x, ∀ y ∈ Fil k, T' (x + y) - T' x - y ∈ Fil (k + 1) := by
    intro k x y hy
    have e : T' (x + y) - T' x - y = Le.symm ((T (x + y) - T x - T y) + (T y - L y)) := by
      simp only [T', map_add, map_sub]
      rw [← hLe y, ContinuousLinearEquiv.symm_apply_apply]
      abel
    rw [e]
    exact hinv _ _ (add_mem (hadd k x y hy) (hL k y hy).2.1)
  have hmp := measurePreserving_of_filtration_of_t2 n Fil hanti h0 hn hT' hT'k μ
  refine ⟨Le, ?_⟩
  have hTe : T = Le ∘ T' := funext fun x => by simp [T']
  rw [hTe, ← Measure.map_map Le.continuous.measurable hT'.measurable, hmp.map_eq]

/-- An injective graded-linear map carries every additive Haar measure to an additive Haar measure
(`exists_map_eq_map_of_filtration`). -/
theorem isAddHaarMeasure_map_of_filtration {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
    [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) (Fil : ℕ → Submodule 𝕜 E) (hanti : Antitone Fil) (h0 : Fil 0 = ⊤)
    (hn : Fil n = ⊥) {T : E → E} (hT : Continuous T) (hinj : Injective T)
    (hpres : ∀ k, ∀ y ∈ Fil k, T y ∈ Fil k)
    (hadd : ∀ k x, ∀ y ∈ Fil k, T (x + y) - T x - T y ∈ Fil (k + 1))
    (hsmul : ∀ k (c : 𝕜), ∀ y ∈ Fil k, T (c • y) - c • T y ∈ Fil (k + 1))
    (μ : Measure E) [μ.IsAddHaarMeasure] : (μ.map T).IsAddHaarMeasure := by
  obtain ⟨L, hL⟩ :=
    exists_map_eq_map_of_filtration n Fil hanti h0 hn hT hinj hpres hadd hsmul μ
  rw [hL]
  exact L.isAddHaarMeasure_map μ

end Measure

end MeasureTheory
