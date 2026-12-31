/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.HeckeDensity
import GSpinGGP.TraceFormula.ExplicitIntertwining

/-!
# Test functions `f` with `𝓛_π(π(f)) ≠ 0`

Let `π` be tempered with `m(π) ≤ 1` and `𝓛_π ≠ 0`.  Then `𝓛_π(π(f)) ≠ 0` for some
`f ∈ C_c^∞(G(F))`, where `𝓛_π(T) = ∑ᵢ 𝓛_π(T bᵢ, bᵢ)`, `(bᵢ)` an orthonormal basis of `π^{K'}`
(`GGPData.exists_sum_Lpi_opOf_ne_zero`); one can take `f = 1_{K'}`.  This is the choice of the section
`T¹` in the proof of Thesis Theorem 9.2.1 (§9.4; Beuzart-Plessis, Astérisque 418, §7.5): the section
`ν ↦ π_ν(f)` is defined for all `ν` and invariant under intertwining operators.

The reason is that `𝓛_π` is hermitian of rank one, hence semi-definite:
`𝓛(b, b) ∑ᵢ 𝓛(bᵢ, bᵢ) = ∑ᵢ |𝓛(b, bᵢ)|²`.

**Three cases.**  The identity `𝓛(b, b) 𝓛(b', b') = |𝓛(b, b')|²` holds over the three fields.  Over `ℝ`
and `ℂ`, `π^{K'}` is replaced by a sum of finitely many `K`-types.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}
  {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) {π : UnitaryRep ↥d.G}

/-- `𝓛_π(a, a) 𝓛_π(b, b) = |𝓛_π(a, b)|²` when `m(π) ≤ 1`. -/
theorem Lpi_self_mul_Lpi_self (hπ : d.IsTemperedChi χ π) (hm : mult ψ d π ≤ 1) {a b : π.H}
    (ha : a ∈ localSmoothVectors F π) (hb : b ∈ localSmoothVectors F π) :
    d.Lpi χ ψ IW π a a * d.Lpi χ ψ IW π b b = ((‖d.Lpi χ ψ IW π a b‖ ^ 2 : ℝ) : ℂ) := by
  rw [d.Lpi_mul_Lpi ψ IW hπ hm ha ha hb hb, d.Lpi_conj_symm ψ IW hπ ha hb, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- **If `m(π) ≤ 1` and `𝓛_π ≠ 0` on `π^{K'}`, then `∑ᵢ 𝓛_π(bᵢ, bᵢ) ≠ 0`** for every orthonormal basis
`(bᵢ)` of `π^{K'}`. -/
theorem sum_Lpi_ne_zero (hπ : d.IsTemperedChi χ π) (hm : mult ψ d π ≤ 1)
    {W : Submodule ℂ π.H} (hW : W ≤ localSmoothVectors F π) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ↥W) {p q : π.H} (hp : p ∈ W) (hq : q ∈ W)
    (h : d.Lpi χ ψ IW π p q ≠ 0) : ∑ i, d.Lpi χ ψ IW π (b i) (b i) ≠ 0 := by
  have hb (i : ι) : (b i : π.H) ∈ localSmoothVectors F π := hW (b i).property
  -- a form that vanishes on the basis vanishes on `W`
  have hzero {e : π.H} (he : e ∈ W) (h0 : ∀ i, d.Lpi χ ψ IW π (b i) e = 0) {x : π.H} (hx : x ∈ W) :
      d.Lpi χ ψ IW π x e = 0 := by
    have h1 : (d.LpiForm ψ IW hπ ⟨e, hW he⟩ : Module.Dual ℂ ↥(localSmoothVectors F π)) ∘ₗ
        Submodule.inclusion hW = 0 := b.toBasis.ext fun i => by
      rw [b.coe_toBasis]; exact h0 i
    exact LinearMap.congr_fun h1 ⟨x, hx⟩
  -- so some `𝓛(b_k, b_k)` is not zero
  obtain ⟨k, hk⟩ : ∃ k, d.Lpi χ ψ IW π (b k) (b k) ≠ 0 := by
    by_contra! h0
    have h1 (i j : ι) : d.Lpi χ ψ IW π (b i) (b j) = 0 := by
      have h2 := d.Lpi_self_mul_Lpi_self ψ IW hπ hm (hb i) (hb j)
      rw [h0 i, zero_mul] at h2
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (Complex.ofReal_eq_zero.1 h2.symm))
    have h3 (i : ι) : d.Lpi χ ψ IW π (b i) q = 0 := by
      rw [d.Lpi_conj_symm ψ IW hπ (hW hq) (hb i), hzero (b i).property (fun j => h1 j i) hq,
        map_zero]
    exact h (hzero hq h3 hp)
  -- `𝓛(b_k, b_k) ∑ᵢ 𝓛(bᵢ, bᵢ) = ∑ᵢ |𝓛(b_k, bᵢ)|² > 0`
  intro h0
  have h1 : ((∑ i, ‖d.Lpi χ ψ IW π (b k) (b i)‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sum, ← mul_zero (d.Lpi χ ψ IW π (b k) (b k)), ← h0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (d.Lpi_self_mul_Lpi_self ψ IW hπ hm (hb k) (hb i)).symm
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1
    (Complex.ofReal_eq_zero.1 h1) k (Finset.mem_univ k)
  exact hk (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))

/-- **A test function `f` with `𝓛_π(π(f)) ≠ 0`**, for `π` tempered and admissible with `m(π) ≤ 1` and
`𝓛_π ≠ 0`. -/
theorem exists_sum_Lpi_opOf_ne_zero (hπ : d.IsTemperedChi χ π) (hm : mult ψ d π ≤ 1)
    {p q : π.H} (hp : p ∈ localSmoothVectors F π) (hq : q ∈ localSmoothVectors F π)
    (h : d.Lpi χ ψ IW π p q ≠ 0) :
    ∃ f ∈ testFunctions ↥d.G, ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
      IsCompact (K' : Set ↥d.G) ∧ IsBiInvariant K' f ∧
      ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ ↥(fixedSpace π K')),
        ∑ i, d.Lpi χ ψ IW π (opOf π f (b i)) (b i) ≠ 0 := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have hp' := hp
  have hq' := hq
  rw [localSmoothVectors_of_isUltrametricDist] at hp' hq'
  obtain ⟨U, hU, hpU⟩ := (mem_smoothVectors_iff π).1 hp'
  obtain ⟨U', hU', hqU⟩ := (mem_smoothVectors_iff π).1 hq'
  obtain ⟨K, hKo, hKc, hK⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _
    ((hU.inter hU').mem_nhds ⟨U.one_mem, U'.one_mem⟩)
  have hW : fixedSpace π K ≤ localSmoothVectors F π := by
    rw [localSmoothVectors_of_isUltrametricDist]
    exact fixedSpace_le_smoothVectors π hKo
  refine ⟨_, indicator_mem_testFunctions_of_isOpen hKo hKc, K, hKo, hKc, fun k hk g =>
    ⟨indicator_subgroup_mul_left hk g, indicator_subgroup_mul_right hk g⟩, fun {ι} _ b => ?_⟩
  have hop (i : ι) : opOf π ((K : Set ↥d.G).indicator 1) (b i) = _ • (b i : π.H) :=
    apply_opOf_indicator hKo hKc (ContinuousLinearMap.id ℂ π.H) fun k hk => (b i).property k hk
  simp only [hop, Lpi_smul_left, ← Finset.mul_sum]
  exact mul_ne_zero (integral_indicator_subgroup_ne_zero hKo hKc)
    (d.sum_Lpi_ne_zero ψ IW hπ hm hW b (fun k hk => hpU k (hK hk).1)
      (fun k hk => hqU k (hK hk).2) h)

end GGPData

end GSpinGGP
