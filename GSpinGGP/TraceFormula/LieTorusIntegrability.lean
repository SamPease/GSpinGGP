/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DeltaIntegrability
import GSpinGGP.TraceFormula.OrbitSpecUnique
import GSpinGGP.GGP.GammaClassFinite

/-!
# Convergence of `m^Lie_{geom,s}` and the limit `s^d m^Lie_{geom,s} → 0`

Thesis Prop 12.1.1(i), proof, (12.1.10) and (12.1.16) (BP Astérisque 418, §11.2, (11.2.14) and
(11.2.20), pp. 244–245): for a torus `T = T_x` of `𝒯` and `θ` with `D^G(X)^{1/2} c_{θ,O_X}(X)`
bounded and compactly supported on `𝔱⁰_♮(F)`,

* `integrable_gammaIntegrandLie_of_bound`: the integral
  `∫_{𝔱⁰(F)} D^G(X)^{1/2} c_{θ,O_X}(X) Δ(X)^{s−1/2} dX` converges absolutely for `s > 0`;
* `tendsto_rpow_mul_torusIntegralLie_of_bound` ((12.1.16)): for every `e > dim W`,
  `s^e ∫_{𝔱⁰(F)} D^G(X)^{1/2} c_{θ,O_X}(X) Δ(X)^{s−1/2} dX → 0` as `s → 0⁺`; the exponent does
  not depend on `T` or `θ`;
* `tendsto_rpow_mul_mGeomLieS_of_bound`: the same for `m^Lie_{geom,s}(θ)` (finitely many classes
  of tori, `finite_gammaClass`).

The dissertation derives both from "the fact that for all `θ ∈ QC_c(𝔤⁰(F))` the function
`(D^G)^{1/2} c_{θ,O_X}` is locally bounded and compactly supported modulo conjugation" (the Lie
algebra case of BP Prop 4.1.1(ii), Prop 4.5.1) and BP Lemma B.1.2(ii).  Here that fact enters as
explicit hypotheses on the function `X ↦ D^G(X)^{1/2} c_{θ,O_X}(X)` on `𝔱⁰(F)` (`0` off
`𝔱⁰_♮(F)`), which is `gammaIntegrandLie ψ θ T (1/2)` (`Δ^0 = 1`): it is a.e.-strongly
measurable, bounded, and zero off a compact set.

The input on `Δ` is proved: on `𝔱⁰_♮(F)` the image of `X` on `W` is `W''_x`
(`range_adV_eq_movedSub`), so `Δ(X) = |det(ad X|_{W''_x})|_F` (`deltaLie_eq_absF_det`), and
`tendsto_rpow_mul_setIntegral_absF_det_adV_rpow` is the limit form of
`locallyIntegrable_absF_det_adV_rpow` (the gauge decomposition of
`Foundations/DetIntegrability.lean` with `tendsto_rpow_mul_setIntegral_prod_gauge_rpow`).
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.style.haveILetI false

namespace GSpinGGP

/-- Determinants of the restrictions of an endomorphism to two equal invariant subspaces agree. -/
theorem det_restrict_eq_of_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) {p q : Submodule K V} (h : p = q) (hp : ∀ v ∈ p, f v ∈ p)
    (hq : ∀ v ∈ q, f v ∈ q) : LinearMap.det (f.restrict hp) = LinearMap.det (f.restrict hq) := by
  subst h
  rfl

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F) (ψ : NontrivialAddChar F)

/-! ## 1. The limit form of the determinant estimate on `𝔱⁰(F)` -/

-- the elaboration of the restricted endomorphisms of `K` and the transport to `F^n` is slow
set_option maxHeartbeats 800000 in
/-- **The limit form of the Lie-algebra estimate at `t₀ ∈ T_x`** (Thesis (12.1.16), BP Astérisque
418, (11.2.20) and Lemma B.1.2(ii), p. 281): for `x ∈ Γ(G,H)`, `t₀ ∈ T_x`, a compact `S ⊆ 𝔱⁰(F)`,
`φ` bounded on `S` and `e > dim W`,
`σ^e ∫_S φ(X) |det(ad X|_K)|_F^{σ−1/2} dX → 0` as `σ → 0⁺`, `K = W''_x ∩ ker(P(t₀) − 1)`.
From `exists_oddPow_adV_restrict` and `tendsto_rpow_mul_setIntegral_absF_det_rpow_of_odd_pow`
(after transporting `𝔱⁰(F)` to `F^n`); `dim K ≤ dim W < e`. -/
theorem tendsto_rpow_mul_setIntegral_absF_det_adV_rpow {x t₀ : ↥(GSpin d.QW)}
    (hx : d.IsGammaElt x) (ht₀ : t₀ ∈ d.torusOf x)
    (μ : Measure ↥(d.lieTorus (d.torusOf x))) [μ.IsAddHaarMeasure]
    {S : Set ↥(d.lieTorus (d.torusOf x))} (hS : IsCompact S)
    {φ : ↥(d.lieTorus (d.torusOf x)) → ℂ} {B : ℝ} (hφ : ∀ X ∈ S, ‖φ X‖ ≤ B) {e : ℝ}
    (he : (d.m : ℝ) < e) :
    Tendsto (fun σ : ℝ => ((σ ^ e : ℝ) : ℂ) *
        ∫ X in S, φ X * ((absF (LinearMap.det ((adV d.QW (X : CliffordAlgebra d.QW)).restrict
          (d.adV_mapsTo_movedSub_inf_ker ht₀ X))) ^ (σ - 1 / 2) : ℝ) : ℂ) ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  classical
  obtain ⟨A, hAss, hAinj, hAc, hρA, hρodd⟩ := d.exists_oddPow_adV_restrict hx ht₀
  set K := movedSub x ⊓ LinearMap.ker ((specP d.QW t₀ : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) - 1)
  let ρ : ↥(d.lieTorus (d.torusOf x)) →ₗ[F] Module.End F K :=
    { toFun := fun X => (adV d.QW (X : CliffordAlgebra d.QW)).restrict
        (d.adV_mapsTo_movedSub_inf_ker ht₀ X)
      map_add' := fun X X' => LinearMap.ext fun u => Subtype.ext (by simp)
      map_smul' := fun c X => LinearMap.ext fun u => Subtype.ext (by simp) }
  -- transport to `F^n`
  letI := isTopologicalRing_of_moduleTopology F (CliffordAlgebra d.QW)
  haveI := t2Space_of_moduleTopology F (CliffordAlgebra d.QW)
  haveI := submodule_isTopologicalAddGroup (d.lieTorus (d.torusOf x))
  haveI := submodule_isModuleTopology (d.lieTorus (d.torusOf x))
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  letI : MeasurableSpace F := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  obtain ⟨_, _, _, _, _⟩ := submodule_topology (d.lieTorus (d.torusOf x))
  haveI : T2Space ↥(d.lieTorus (d.torusOf x)) :=
    (IsEmbedding.mk IsInducing.subtypeVal Subtype.val_injective).t2Space
  let ε : ↥(d.lieTorus (d.torusOf x)) ≃L[F]
      (Fin (Module.finrank F ↥(d.lieTorus (d.torusOf x))) → F) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  haveI : (μ.map ε).IsAddHaarMeasure := ε.isAddHaarMeasure_map μ
  have hK : (Module.finrank F K : ℝ) < e := by
    refine lt_of_le_of_lt ?_ he
    have := Submodule.finrank_le K
    rw [Module.finrank_fin_fun] at this
    exact_mod_cast this
  have key := tendsto_rpow_mul_setIntegral_absF_det_rpow_of_odd_pow (μ.map ε)
    (ρ ∘ₗ ε.symm.toLinearMap) hAss hAinj hAc (fun w => hρA _)
    (fun k => by
      obtain ⟨X, hX⟩ := hρodd k
      exact ⟨ε X, by simpa [ρ] using hX⟩) (hS.image ε.continuous) (φ := φ ∘ ε.symm) (B := B)
    (by
      rintro _ ⟨X, hX, rfl⟩
      simpa using hφ X hX) hK
  have hme : MeasurableEmbedding ε := ε.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  refine key.congr fun σ => ?_
  rw [hme.setIntegral_map, Set.preimage_image_eq _ ε.injective]
  simp [ρ]

/-! ## 2. `Δ` on `𝔱⁰_♮(F)` -/

/-- **On `𝔱⁰_♮(F)` the image of `X` on `W` is `W''_x`**: for `x ∈ Γ(G,H)` and `X ∈ 𝔱⁰_♮(F)`
(`T = T_x`), `ker X = W'_x`, `X` preserves `W''_x` (it commutes with `P(x)`) and
`W = W'_x ⊕ W''_x`. -/
theorem range_adV_eq_movedSub {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {X : CliffordAlgebra d.QW} (hX : d.IsGammaEltLie (d.torusOf x) X) :
    LinearMap.range (adV d.QW X) = movedSub x := by
  have hXg : X ∈ gspin d.QW := hX.1.1.1
  have hc : Commute (specP d.QW x : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) (adV d.QW X) :=
    commute_specP_adV d.QW hXg (hX.1.2.1 x (d.self_mem_torusOf x))
  have hker : LinearMap.ker (adV d.QW X) = fixedSub x := by
    rw [hX.2.1, d.commonFixed_torusOf]
  have hcompl : IsCompl (movedSub x) (fixedSub x) :=
    (isCompl_fixedSub_movedSub x (fixedSub_inf_movedSub_of_isSS x hx.1)).symm
  have hle : LinearMap.range (adV d.QW X) ≤ movedSub x := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨m, f', hmf, -⟩ := Submodule.existsUnique_add_of_isCompl hcompl v
    have hf : adV d.QW X f' = 0 := LinearMap.mem_ker.mp (by rw [hker]; exact f'.2)
    rw [← hmf, map_add, hf, add_zero]
    exact d.mapsTo_movedSub_of_commute hc m m.2
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have h1 := LinearMap.finrank_range_add_finrank_ker (adV d.QW X)
  have h2 := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [hker] at h1
  omega

/-- **`Δ(X) = |det(ad X|_{W''_x})|_F` on `𝔱⁰_♮(F)`** (Thesis (6.5.9), Lie version), written with
`K = W''_x ∩ ker(P(1) − 1) = W''_x` as in `locallyIntegrable_absF_det_adV_rpow` at `t₀ = 1`. -/
theorem deltaLie_eq_absF_det {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {X : ↥(d.lieTorus (d.torusOf x))} (hX : d.IsGammaEltLie (d.torusOf x) X) :
    d.deltaLie X = absF (LinearMap.det ((adV d.QW (X : CliffordAlgebra d.QW)).restrict
      (d.adV_mapsTo_movedSub_inf_ker (d.torusOf x).one_mem X))) := by
  have hK : LinearMap.range (adV d.QW (X : CliffordAlgebra d.QW)) =
      movedSub x ⊓ LinearMap.ker ((specP d.QW (1 : ↥(GSpin d.QW)) :
        (Fin d.m → F) →ₗ[F] (Fin d.m → F)) - 1) := by
    rw [d.range_adV_eq_movedSub hx hX, map_one]
    have h1 : ((1 : (Fin d.m → F) ≃ₗ[F] (Fin d.m → F)) : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) -
        1 = 0 := by
      ext v; simp
    rw [h1, LinearMap.ker_zero, inf_top_eq]
  unfold deltaLie
  rw [det_restrict_eq_of_eq _ hK]

/-- The integrand of `m^Lie_{geom,s}` on `𝔱⁰(F)` is the `s = 1/2` integrand
`D^G(X)^{1/2} c_{θ,O_X}(X) 1_{𝔱⁰_♮}(X)` times `|det(ad X|_{W''_x})|_F^{s−1/2}`. -/
theorem gammaIntegrandLie_eq_mul {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    (θ : ↥d.lieZero → ℂ) (s : ℝ) (X : ↥(d.lieTorus (d.torusOf x))) :
    d.gammaIntegrandLie ψ θ (d.torusOf x) s X =
      d.gammaIntegrandLie ψ θ (d.torusOf x) (1 / 2) X *
        ((absF (LinearMap.det ((adV d.QW (X : CliffordAlgebra d.QW)).restrict
          (d.adV_mapsTo_movedSub_inf_ker (d.torusOf x).one_mem X))) ^ (s - 1 / 2) : ℝ) : ℂ) := by
  unfold gammaIntegrandLie
  split_ifs with h
  · rw [d.deltaLie_eq_absF_det hx h, sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one]
  · rw [zero_mul]

/-! ## 3. Convergence and the limit (Thesis (12.1.10), (12.1.16)) -/

/-- The measure on `𝔱⁰(F)` for `T = T_x`, `x ∈ Γ(G,H)`, is an additive Haar measure. -/
theorem isAddHaarMeasure_measLieTorus {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    (d.measLieTorus (d.torusOf x)).IsAddHaarMeasure := by
  obtain ⟨μ, hμ⟩ := d.exists_isExpCompatT ⟨d.torusOf x, x, hx, rfl⟩
  rw [d.measLieTorus_eq hμ]
  exact hμ.1

/-- **Absolute convergence of `m^Lie_{geom,s}` torus by torus** (Thesis Prop 12.1.1(i), proof,
(12.1.10); BP Astérisque 418, (11.2.14), p. 244): for `x ∈ Γ(G,H)`, `T = T_x`, and `θ` such that
`X ↦ D^G(X)^{1/2} c_{θ,O_X}(X) 1_{𝔱⁰_♮}(X)` (`gammaIntegrandLie ψ θ T (1/2)`) is a.e.-strongly
measurable, bounded and zero off a compact `K ⊆ 𝔱⁰(F)`, the integrand
`D^G(X)^{1/2} c_{θ,O_X}(X) Δ(X)^{s−1/2}` is integrable on `𝔱⁰(F)` for every `s > 0`. -/
theorem integrable_gammaIntegrandLie_of_bound {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {θ : ↥d.lieZero → ℂ} {K : Set ↥(d.lieTorus (d.torusOf x))} (hK : IsCompact K) {C : ℝ}
    (hmeas : AEStronglyMeasurable (fun X : ↥(d.lieTorus (d.torusOf x)) =>
      d.gammaIntegrandLie ψ θ (d.torusOf x) (1 / 2) X) (d.measLieTorus (d.torusOf x)))
    (hC : ∀ X : ↥(d.lieTorus (d.torusOf x)), ‖d.gammaIntegrandLie ψ θ (d.torusOf x) (1 / 2) X‖ ≤ C)
    (hK0 : ∀ X ∉ K, d.gammaIntegrandLie ψ θ (d.torusOf x) (1 / 2) X = 0) {s : ℝ} (hs : 0 < s) :
    Integrable (fun X : ↥(d.lieTorus (d.torusOf x)) =>
      d.gammaIntegrandLie ψ θ (d.torusOf x) s X) (d.measLieTorus (d.torusOf x)) := by
  haveI := d.isAddHaarMeasure_measLieTorus hx
  set μ := d.measLieTorus (d.torusOf x)
  set h : ↥(d.lieTorus (d.torusOf x)) → ℝ := fun X =>
    absF (LinearMap.det ((adV d.QW (X : CliffordAlgebra d.QW)).restrict
      (d.adV_mapsTo_movedSub_inf_ker (d.torusOf x).one_mem X))) ^ (s - 1 / 2)
  have hL : LocallyIntegrable h μ :=
    d.locallyIntegrable_absF_det_adV_rpow hx (d.torusOf x).one_mem (by linarith) μ
  have hKi : IntegrableOn h K μ := hL.integrableOn_isCompact hK
  have heq : (fun X : ↥(d.lieTorus (d.torusOf x)) => d.gammaIntegrandLie ψ θ (d.torusOf x) s X) =
      fun X : ↥(d.lieTorus (d.torusOf x)) =>
        d.gammaIntegrandLie ψ θ (d.torusOf x) (1 / 2) X * (h X : ℂ) :=
    funext fun X => d.gammaIntegrandLie_eq_mul ψ hx θ s X
  rw [heq]
  refine (integrableOn_iff_integrable_of_support_subset (s := K) fun X hX => ?_).mp ?_
  · by_contra hXK
    exact hX (by simp only [hK0 X hXK, zero_mul])
  refine Integrable.mono' (hKi.norm.const_mul C)
    (hmeas.restrict.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
      hKi.aestronglyMeasurable)) (Eventually.of_forall fun X => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hC X) (norm_nonneg _)

/-- **Thesis (12.1.16)** (BP Astérisque 418, (11.2.20), p. 245, from Lemma B.1.2(ii)): for every
`e > dim W`, every `x ∈ Γ(G,H)` (`T = T_x`) and every `θ` such that
`X ↦ D^G(X)^{1/2} c_{θ,O_X}(X) 1_{𝔱⁰_♮}(X)` (`gammaIntegrandLie ψ θ T (1/2)`) is a.e.-strongly
measurable, bounded and zero off a compact subset of `𝔱⁰(F)`,
`s^e ∫_{𝔱⁰(F)} D^G(X)^{1/2} c_{θ,O_X}(X) Δ(X)^{s−1/2} dX → 0` as `s → 0⁺`.
The dissertation asks for some `d` for each `T`; here one exponent serves every `T` and `θ`.
(It cannot be `0`: for `𝔱⁰ = 0` the integral is constant in `s`.) -/
theorem tendsto_rpow_mul_torusIntegralLie_of_bound {e : ℝ} (he : (d.m : ℝ) < e)
    {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {θ : ↥d.lieZero → ℂ} {K : Set ↥(d.lieTorus (d.torusOf x))} (hK : IsCompact K) {C : ℝ}
    (hC : ∀ X : ↥(d.lieTorus (d.torusOf x)), ‖d.gammaIntegrandLie ψ θ (d.torusOf x) (1 / 2) X‖ ≤ C)
    (hK0 : ∀ X ∉ K, d.gammaIntegrandLie ψ θ (d.torusOf x) (1 / 2) X = 0) :
    Tendsto (fun s : ℝ => ((s ^ e : ℝ) : ℂ) * d.torusIntegralLie ψ θ (d.torusOf x) s)
      (𝓝[>] 0) (𝓝 0) := by
  haveI := d.isAddHaarMeasure_measLieTorus hx
  have key := d.tendsto_rpow_mul_setIntegral_absF_det_adV_rpow hx (d.torusOf x).one_mem
    (d.measLieTorus (d.torusOf x)) hK
    (φ := fun X => d.gammaIntegrandLie ψ θ (d.torusOf x) (1 / 2) X)
    (fun X _ => hC X) he
  refine key.congr fun s => ?_
  congr 1
  unfold torusIntegralLie
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX => by rw [hK0 X hX, zero_mul]]
  exact integral_congr_ae
    (Eventually.of_forall fun X => (d.gammaIntegrandLie_eq_mul ψ hx θ s X).symm)

/-- **Thesis (12.1.16) for `m^Lie_{geom,s}`**: if the hypotheses of
`tendsto_rpow_mul_torusIntegralLie_of_bound` hold on every torus of `𝒯`, then
`s^e m^Lie_{geom,s}(θ) → 0` as `s → 0⁺` for every `e > dim W` (finitely many classes of tori,
`finite_gammaClass`). -/
theorem tendsto_rpow_mul_mGeomLieS_of_bound {e : ℝ} (he : (d.m : ℝ) < e) {θ : ↥d.lieZero → ℂ}
    (hb : ∀ x : ↥(GSpin d.QW), d.IsGammaElt x → ∃ K : Set ↥(d.lieTorus (d.torusOf x)),
      IsCompact K ∧ ∃ C : ℝ,
        (∀ X : ↥(d.lieTorus (d.torusOf x)),
          ‖d.gammaIntegrandLie ψ θ (d.torusOf x) (1 / 2) X‖ ≤ C) ∧
        ∀ X ∉ K, d.gammaIntegrandLie ψ θ (d.torusOf x) (1 / 2) X = 0) :
    Tendsto (fun s : ℝ => ((s ^ e : ℝ) : ℂ) * d.mGeomLieS ψ θ s) (𝓝[>] 0) (𝓝 0) := by
  classical
  haveI : Finite (GammaClass d) := finite_gammaClass d
  haveI := Fintype.ofFinite (GammaClass d)
  have hterm : ∀ c : GammaClass d, Tendsto (fun s : ℝ => ((s ^ e : ℝ) : ℂ) *
      (((weylCard d c : ℂ))⁻¹ * d.torusIntegralLie ψ θ (Quot.out c).1 s)) (𝓝[>] 0) (𝓝 0) := by
    intro c
    obtain ⟨x, hx, hxT⟩ := (Quot.out c).2
    obtain ⟨K, hK, C, hC, hK0⟩ := hb x hx
    have := (d.tendsto_rpow_mul_torusIntegralLie_of_bound ψ he hx hK hC hK0).const_mul
      ((weylCard d c : ℂ))⁻¹
    rw [mul_zero] at this
    rw [← hxT]
    exact this.congr fun s => by ring
  have hsum := tendsto_finsetSum (Finset.univ : Finset (GammaClass d)) fun c _ => hterm c
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr fun s => ?_
  rw [mGeomLieS, tsum_fintype, Finset.mul_sum]

end GGPData

end GSpinGGP
