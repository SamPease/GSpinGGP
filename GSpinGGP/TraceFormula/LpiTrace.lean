/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.HeckeDensity
import GSpinGGP.Foundations.RankOneForm
import GSpinGGP.TraceFormula.ExplicitIntertwining

/-!
# Test functions `f` with `𝓛_π(π(f)) ≠ 0`

Let `π` be tempered, with `𝓛_π ≠ 0` of rank at most one, that is

  `𝓛_π(a, b) 𝓛_π(c, e) = 𝓛_π(a, e) 𝓛_π(c, b)`   for smooth `a`, `b`, `c`, `e`.

This is Thesis Lemma 9.2.3(ii) (Beuzart-Plessis, Astérisque 418, Lemma 7.2.2(ii), p. 164) for
operators of rank one; it holds if `m(π) ≤ 1` (`GGPData.Lpi_mul_Lpi`).  Then `𝓛_π(π(f)) ≠ 0` for
some `f ∈ C_c^∞(G(F))`, where `𝓛_π(T) = ∑ᵢ 𝓛_π(T bᵢ, bᵢ)`, `(bᵢ)` an orthonormal basis of `π^{K'}`
(`GGPData.exists_sum_Lpi_opOf_ne_zero`); one can take `f = 1_{K'}`.  This is the choice of the
section `T¹` in the proof of Thesis Theorem 9.2.1 (§9.4; Beuzart-Plessis, §7.5): the section
`ν ↦ π_ν(f)` is defined for all `ν` and invariant under intertwining operators.  There `π` is an
induced representation, in general reducible, so the hypothesis is the identity, not `m(π) ≤ 1`.

The reason is that a hermitian form of rank one is semi-definite
(`LinearMap.sum_apply_self_ne_zero_of_rank_le_one`).

**Three cases.**  The identity and `sum_Lpi_ne_zero` have the same form over the three fields.  Over
`ℝ` and `ℂ`, `π^{K'}` is replaced by a sum of finitely many `K`-types.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}
  {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) {π : UnitaryRep ↥d.G}

/-- `𝓛_π` as a hermitian form on a space `W` whose matrix coefficients lie in `𝒞^w`,
`(e', e) ↦ 𝓛_π(e, e')`. -/
private def LpiFormOnOfMem {W : Submodule ℂ π.H}
    (hmem : ∀ x ∈ W, ∀ y ∈ W, d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW) :
    ↥W →ₗ⋆[ℂ] ↥W →ₗ[ℂ] ℂ where
  toFun e' :=
    { toFun := fun e => d.Lpi χ ψ IW π e e'
      map_add' := fun a b => d.Lpi_add_left_of_mem ψ IW
        (hmem a a.property e' e'.property) (hmem b b.property e' e'.property)
      map_smul' := fun c a => d.Lpi_smul_left ψ IW (π := π) c a e' }
  map_add' a b := LinearMap.ext fun x =>
    d.Lpi_add_right_of_mem ψ IW (hmem x x.property a a.property) (hmem x x.property b b.property)
  map_smul' c a := LinearMap.ext fun x =>
    d.Lpi_smul_right ψ IW (π := π) c x a

/-- **If `𝓛_π` has rank at most one and is not zero on `W`, then `∑ᵢ 𝓛_π(bᵢ, bᵢ) ≠ 0`** for
every finite basis `(bᵢ)` of `W`, assuming only weak-Schwartz membership of matrix coefficients
on `W`. -/
theorem sum_Lpi_ne_zero_of_mem {W : Submodule ℂ π.H}
    (hmem : ∀ x ∈ W, ∀ y ∈ W, d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    (hrank : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ e ∈ W,
      d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e = d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ ↥W) {p q : π.H} (hp : p ∈ W) (hq : q ∈ W)
    (h : d.Lpi χ ψ IW π p q ≠ 0) : ∑ i, d.Lpi χ ψ IW π (b i) (b i) ≠ 0 :=
  LinearMap.sum_apply_self_ne_zero_of_rank_le_one (B := LpiFormOnOfMem ψ IW hmem)
    (fun x y => (d.Lpi_conj_symm_of_mem ψ IW (hmem y y.property x x.property)).symm)
    (fun x y z t => hrank y y.property x x.property t t.property z z.property)
    (fun h0 => h (LinearMap.congr_fun (LinearMap.congr_fun h0 ⟨q, hq⟩) ⟨p, hp⟩)) b

/-- **If `𝓛_π` has rank at most one and is not zero on `W ⊆ π^∞`, then `∑ᵢ 𝓛_π(bᵢ, bᵢ) ≠ 0`** for
every finite basis `(bᵢ)` of `W`. -/
theorem sum_Lpi_ne_zero (hπ : d.IsTemperedChi χ π) {W : Submodule ℂ π.H}
    (hW : W ≤ localSmoothVectors F π)
    (hrank : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ e ∈ W,
      d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e = d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ ↥W) {p q : π.H} (hp : p ∈ W) (hq : q ∈ W)
    (h : d.Lpi χ ψ IW π p q ≠ 0) : ∑ i, d.Lpi χ ψ IW π (b i) (b i) ≠ 0 :=
  d.sum_Lpi_ne_zero_of_mem ψ IW
    (fun _ hx _ hy => d.matCoeff_mem_weakSchwartzChi IW hπ (hW hx) (hW hy)) hrank b hp hq h

/-- **A test function `f` with `𝓛_π(π(f)) ≠ 0`**, assuming only that smooth matrix coefficients of
`π` lie in `𝒞^w(A_G(F)\G(F), χ⁻¹)` and `𝓛_π ≠ 0` has rank at most one. -/
theorem exists_sum_Lpi_opOf_ne_zero_of_mem
    (hmem : ∀ x ∈ localSmoothVectors F π, ∀ y ∈ localSmoothVectors F π,
      d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    (hrank : ∀ a ∈ localSmoothVectors F π, ∀ b ∈ localSmoothVectors F π,
      ∀ c ∈ localSmoothVectors F π, ∀ e ∈ localSmoothVectors F π,
        d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e = d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b)
    {p q : π.H} (hp : p ∈ localSmoothVectors F π) (hq : q ∈ localSmoothVectors F π)
    (h : d.Lpi χ ψ IW π p q ≠ 0) :
    ∃ f ∈ testFunctions ↥d.G, ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
      IsCompact (K' : Set ↥d.G) ∧ IsBiInvariant K' f ∧
      ∀ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ ↥(fixedSpace π K')),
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
  have hne := d.sum_Lpi_ne_zero_of_mem ψ IW (fun _ hx _ hy => hmem _ (hW hx) _ (hW hy))
    (fun a ha b hb c hc e he => hrank a (hW ha) b (hW hb) c (hW hc) e (hW he))
    b.toBasis (fun k hk => hpU k (hK hk).1) (fun k hk => hqU k (hK hk).2) h
  simp only [b.coe_toBasis] at hne
  simp only [hop, Lpi_smul_left, ← Finset.mul_sum]
  exact mul_ne_zero (integral_indicator_one_ne_zero hKo hKc ⟨1, K.one_mem⟩) hne

/-- **A test function `f` with `𝓛_π(π(f)) ≠ 0`**, for `π` tempered with `𝓛_π ≠ 0` of rank at most
one.  The conclusion is about the finite orthonormal bases of `π^{K'}`; they exist if `π` is
admissible. -/
theorem exists_sum_Lpi_opOf_ne_zero (hπ : d.IsTemperedChi χ π)
    (hrank : ∀ a ∈ localSmoothVectors F π, ∀ b ∈ localSmoothVectors F π,
      ∀ c ∈ localSmoothVectors F π, ∀ e ∈ localSmoothVectors F π,
        d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e = d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b)
    {p q : π.H} (hp : p ∈ localSmoothVectors F π) (hq : q ∈ localSmoothVectors F π)
    (h : d.Lpi χ ψ IW π p q ≠ 0) :
    ∃ f ∈ testFunctions ↥d.G, ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
      IsCompact (K' : Set ↥d.G) ∧ IsBiInvariant K' f ∧
      ∀ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ ↥(fixedSpace π K')),
        ∑ i, d.Lpi χ ψ IW π (opOf π f (b i)) (b i) ≠ 0 :=
  d.exists_sum_Lpi_opOf_ne_zero_of_mem ψ IW
    (fun _ hx _ hy => d.matCoeff_mem_weakSchwartzChi IW hπ hx hy) hrank hp hq h

/-- `exists_sum_Lpi_opOf_ne_zero` for `m(π) ≤ 1`. -/
theorem exists_sum_Lpi_opOf_ne_zero_of_mult_le_one (hπ : d.IsTemperedChi χ π) (hm : mult ψ d π ≤ 1)
    {p q : π.H} (hp : p ∈ localSmoothVectors F π) (hq : q ∈ localSmoothVectors F π)
    (h : d.Lpi χ ψ IW π p q ≠ 0) :
    ∃ f ∈ testFunctions ↥d.G, ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
      IsCompact (K' : Set ↥d.G) ∧ IsBiInvariant K' f ∧
      ∀ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ ↥(fixedSpace π K')),
        ∑ i, d.Lpi χ ψ IW π (opOf π f (b i)) (b i) ≠ 0 :=
  d.exists_sum_Lpi_opOf_ne_zero ψ IW hπ (fun _ ha _ hb _ hc _ he =>
    d.Lpi_mul_Lpi ψ IW hπ hm ha hb hc he) hp hq h

end GGPData

end GSpinGGP
