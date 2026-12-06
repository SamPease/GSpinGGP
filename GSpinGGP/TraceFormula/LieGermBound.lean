/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GermBoundTorus
import GSpinGGP.TraceFormula.LieQCScale
import GSpinGGP.TraceFormula.CThetaTransport
import GSpinGGP.TraceFormula.OrbitSpecUnique
import GSpinGGP.Foundations.WeylDiscLieRay
import GSpinGGP.Foundations.CharpolyProper
import GSpinGGP.TraceFormula.TorusSliceGerm
import GSpinGGP.TraceFormula.LieTorusScale
import GSpinGGP.TraceFormula.LieTorusIntegrability

/-!
# The bound on `(D^G)^{1/2} c_{θ,O}` for quasi-characters on `𝔤⁰`

Lie-algebra form of `TraceFormula/GermBoundTorus.lean` (an input of the Lie-algebra step of
Thesis Prop 12.1.1(i)): for a quasi-character `θ` on `𝔤⁰(F)` (neither `W` nor `V` a hyperbolic
plane), a semisimple `D ∈ 𝔤⁰` and `O₀ ∈ Nil_reg(𝔤⁰_D)`, `D^G(D)^{1/2} |c_{θ,O₀}(D)|` is bounded by a
constant times any bound `B` for `(D^G)^{1/2}|θ|` on the regular points of a neighbourhood of `D`
(BP Prop 4.1.1(ii), `bp_sqrt_weylDiscLie_mul_locallyBounded`).

* `nilReg_coeff_eq_zero_of_sum_jHat_eq_zero_lieZero`: the regular `ĵ(O, ·)` on `(Z_G(D), 𝔤⁰_D)` are
  linearly independent modulo the others near `0` (`germLie0_unique` applied to `θ = 0`);
  `exists_finset_bound_nilReg_coeff_lieZero` turns this into a bound by finitely many values.
* `jHat_sq_smul_lieCentralizer_lieZero`: `ĵ(O, t² X) = |t|^{-dim O} ĵ(O, X)` (BP (1.8.5)).
* `sqrt_weylDiscLie_mul_norm_sum_le`: along the ray `D + ϖ^{2k} X`, `X ∈ 𝔤⁰_D` regular semisimple,
  `D^G(D)^{1/2} D^{G_D}(X)^{1/2} |∑_{O ∈ Nil_reg(𝔤⁰_D)} c_O ĵ(O, X)| ≤ B`
  (`eventually_weylDiscLie_add_smul`).
* `sqrt_weylDiscLie_mul_norm_coeff_le`: the bound on one regular coefficient.
* `integrable_gammaIntegrandLie`: absolute convergence of `m^Lie_{geom,s}` torus by torus; hence
  the torus integrals and `m^Lie_{geom,s}`, `s > 0`, are linear on quasi-characters with support
  compact modulo conjugation (`torusIntegralLie_add`, `mGeomLieS_add`, `mGeomLieS_sub`).
-/

noncomputable section

open Topology Filter MeasureTheory

set_option linter.unusedSectionVars false

namespace GSpinGGP

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F) (ψ : NontrivialAddChar F)

/-! ## 1. Separating the regular germs -/

/-- **Linear independence of the regular `ĵ(O, ·)` near `0` on `(Z_G(D), 𝔤⁰_D)`**
(Harish-Chandra; BP Astérisque 418 §4.5): for `D ∈ 𝔤⁰` semisimple, a finite combination
`∑_O a_O ĵ(O, X)` vanishing at the regular points `X ∈ 𝔤⁰_D` of a neighbourhood of `0` has
`a_O = 0` for every regular `O`. This is `germLie0_unique` for `θ = 0`. -/
theorem nilReg_coeff_eq_zero_of_sum_jHat_eq_zero_lieZero (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {D : d.ambient} (hD : D ∈ d.lieZero) (hss : IsSS F D)
    (a : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) → ℂ)
    (ha : (Function.support a).Finite) {ω : Set d.ambient} (hω : ω ∈ 𝓝 (0 : d.ambient))
    (h : ∀ X ∈ ω, X ∈ lieCentralizer d.lieZero D → IsRegularSS (lieCentralizer d.lieZero D) X →
      ∑ᶠ O, a O * jHat (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) d.bilin ψ O X = 0) :
    ∀ O ∈ NilReg (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D), a O = 0 :=
  d.germLie0_unique ψ hW hV 0 hD hss a 0
    ⟨ha, ω, hω, fun Y hY hYc hYr _ _ => (h Y hY hYc hYr).symm⟩
    ⟨by simp, Set.univ, Filter.univ_mem, fun _ _ _ _ _ _ => by simp⟩

/-- **Bounding one regular coefficient by finitely many values on `(Z_G(D), 𝔤⁰_D)`**: for
`D ∈ 𝔤⁰` semisimple, a finite set `s` of nilpotent orbits containing a regular `O₀` and a
neighbourhood `ω` of `0`, there are finitely many regular points `X ∈ ω ∩ 𝔤⁰_D` and `C ≥ 0` with
`|a_{O₀}| ≤ C · max_X |∑_{O ∈ s} a_O ĵ(O, X)|` for every `a`. -/
theorem exists_finset_bound_nilReg_coeff_lieZero (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {D : d.ambient} (hD : D ∈ d.lieZero) (hss : IsSS F D)
    (s : Finset (NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)))
    {ω : Set d.ambient} (hω : ω ∈ 𝓝 (0 : d.ambient))
    {O₀ : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)}
    (hO₀ : O₀ ∈ NilReg (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)) (hO₀s : O₀ ∈ s) :
    ∃ (σ : Finset d.ambient) (C : ℝ), 0 ≤ C ∧
      (∀ X ∈ σ, X ∈ ω ∧ X ∈ lieCentralizer d.lieZero D ∧
        IsRegularSS (lieCentralizer d.lieZero D) X) ∧
      ∀ (a : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) → ℂ) (M : ℝ),
        (∀ X ∈ σ, ‖∑ O ∈ s, a O * jHat (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)
          d.bilin ψ O X‖ ≤ M) → ‖a O₀‖ ≤ C * M :=
  exists_finset_bound_nilReg_coeff_of_indep ψ _ _ d.bilin s hO₀ hO₀s
    fun a ha h => d.nilReg_coeff_eq_zero_of_sum_jHat_eq_zero_lieZero ψ hW hV hD hss a ha hω h

/-! ## 2. Homogeneity -/

/-- **`ĵ(O, t² X) = |t|_F^{-dim O} ĵ(O, X)`** on `(Z_G(D), 𝔤⁰_D)`, `D ∈ 𝔤⁰` semisimple, `X ∈ 𝔤⁰_D`
regular, `dim O = dim 𝔤⁰_D − dim 𝔤⁰_{D,X₀}` for any `X₀ ∈ O` (BP Astérisque 418, (1.8.5) and §1.8;
`t² O = O` by `nilScale_sq_eq_lieZero`). -/
theorem jHat_sq_smul_lieCentralizer_lieZero {D : d.ambient} (hD : D ∈ d.lieZero)
    (hss : IsSS F D) (O : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D))
    {X₀ : ↥(lieCentralizer d.lieZero D)} (hX₀ : X₀ ∈ nilOrbitSet O) {t : F} (ht : t ≠ 0)
    (X : d.ambient) (hX : X ∈ lieCentralizer d.lieZero D)
    (hXr : IsRegularSS (lieCentralizer d.lieZero D) X) :
    jHat (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) d.bilin ψ O ((t ^ 2) • X) =
      (((absF t ^ (Module.finrank F ↥(lieCentralizer d.lieZero D) -
          Module.finrank F ↥(lieCentralizer (lieCentralizer d.lieZero D) (X₀ : d.ambient))) :
            ℝ)⁻¹ : ℝ) : ℂ) *
        jHat (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) d.bilin ψ O X := by
  have h := jHat_smul_of_mem ψ (pow_ne_zero 2 ht)
    (fun g hg Y hY => d.conj_mem_lieCentralizer_lieZero hg hY)
    (d.restrictForm_lieCentralizer_lieZero_nondegenerate hD hss)
    (d.isOpen_setOf_isRegularSS_lieCentralizer_lieZero hD hss)
    (fun O' μ ν hμ hν => d.isOrbitMeasure_unique_lieZero ψ hD hss O' μ ν hμ hν) O hX₀ X hX hXr
  rw [h, d.nilScale_sq_eq_lieZero (d.lieZero_le_lie hD) hss ht, absFHalfPow_pow_two]

/-! ## 3. The bound at one point -/

section Point

variable {θ : ↥d.lieZero → ℂ}

set_option hygiene false in
/-- `Z_G(D)`, for the bound variable `D`. -/
local notation "G'" => lieGrpCentralizer d.G D

set_option hygiene false in
/-- `𝔤⁰_D`, for the bound variable `D`. -/
local notation "𝔤'" => lieCentralizer d.lieZero D

/-- **The regular part of the expansion along one direction**, Lie-algebra case (BP Astérisque
418, proof of Prop 4.5.1, evaluated along a ray): let `D ∈ 𝔤⁰` be semisimple, `c` a local expansion
of `θ` at `D`, `s = Nil_reg(𝔤⁰_D)`, `X ∈ 𝔤⁰_D` regular semisimple, and `(D^G)^{1/2}|θ| ≤ B` on the
regular points of a neighbourhood `U` of `D`. Then
`D^G(D)^{1/2} D^{G_D}(X)^{1/2} |∑_{O ∈ s} c_O ĵ(O, X)| ≤ B`.
Along `D + ϖ^{2k} X`: `θ(D + ϖ^{2k} X) = ∑_O c_O |ϖ|^{-k dim O} ĵ(O, X)`
(`jHat_sq_smul_lieCentralizer_lieZero`) and `D^G(D + λX) = D^G(D) |λ|^{δ} D^{G_D}(X)`
(`eventually_weylDiscLie_add_smul`), `δ = dim 𝔤⁰_D − dim 𝔤⁰_{D,X}`, as in
`sqrt_weylDisc_mul_norm_sum_le`. -/
theorem sqrt_weylDiscLie_mul_norm_sum_le {D : d.ambient} (hD : D ∈ d.lieZero) (hss : IsSS F D)
    {c : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) → ℂ}
    (hc : HasGermExpansionLie d.G d.lieZero d.bilin ψ θ D c)
    (s : Finset (NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)))
    (hs : ∀ O, O ∈ s ↔ O ∈ NilReg (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D))
    {X : d.ambient} (hX : X ∈ lieCentralizer d.lieZero D)
    (hXr : IsRegularSS (lieCentralizer d.lieZero D) X)
    {U : Set ↥d.lieZero} (hU : U ∈ 𝓝 (⟨D, hD⟩ : ↥d.lieZero)) {B : ℝ}
    (hB : ∀ Z ∈ U, (Z : d.ambient) ∈ regularSetLie d.lieZero →
      Real.sqrt (weylDiscLie d.lieZero (Z : d.ambient)) * ‖θ Z‖ ≤ B) :
    Real.sqrt (weylDiscLie d.lieZero D) *
        Real.sqrt (weylDiscLie (lieCentralizer d.lieZero D) X) *
      ‖∑ O ∈ s, c O * jHat (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)
        d.bilin ψ O X‖ ≤ B := by
  classical
  obtain ⟨hfin, ω, hω, hexp⟩ := hc
  have hXm : X ∈ d.lieZero := (mem_lieCentralizer.mp hX).1
  -- dimensions
  set rep : NilOrbit G' 𝔤' → ↥𝔤' := fun O => ⟨(Quotient.out O).val, (Quotient.out O).property.1⟩
  set e : NilOrbit G' 𝔤' → ℕ := fun O =>
    Module.finrank F ↥𝔤' - Module.finrank F ↥(lieCentralizer 𝔤' ((rep O : ↥𝔤') : d.ambient))
  set er : ℕ := Module.finrank F ↥𝔤' - lieRank 𝔤'
  set δ : ℕ := Module.finrank F ↥𝔤' - Module.finrank F ↥(lieCentralizer 𝔤' X)
  have hδ : δ ≤ er := by
    simp only [δ, er]
    have := lieRank_le_finrank_lieCentralizer d 𝔤' hX
    have := finrank_lieCentralizer_le d 𝔤' X
    omega
  have hrk : ∀ O, lieRank 𝔤' ≤ Module.finrank F ↥(lieCentralizer 𝔤' ((rep O : ↥𝔤') : d.ambient)) ∧
      Module.finrank F ↥(lieCentralizer 𝔤' ((rep O : ↥𝔤') : d.ambient)) ≤ Module.finrank F ↥𝔤' :=
    fun O => ⟨lieRank_le_finrank_lieCentralizer d 𝔤' (rep O).property,
      finrank_lieCentralizer_le d 𝔤' _⟩
  have hreg : ∀ O, O ∈ NilReg G' 𝔤' ↔
      Module.finrank F ↥(lieCentralizer 𝔤' ((rep O : ↥𝔤') : d.ambient)) = lieRank 𝔤' := fun O =>
    ⟨fun h => h.2.2, fun h => ⟨(Quotient.out O).property.1, (Quotient.out O).property.2, h⟩⟩
  have he_reg : ∀ O, O ∈ NilReg G' 𝔤' → er - e O = 0 := fun O hO => by
    have := (hreg O).mp hO; have := hrk O; simp only [e, er]; omega
  have he_nreg : ∀ O, O ∉ NilReg G' 𝔤' → 0 < er - e O := fun O hO => by
    have h1 := (hreg O).not.mp hO; have := hrk O; simp only [e, er]; omega
  have he_le : ∀ O, e O ≤ er := fun O => by have := hrk O; simp only [e, er]; omega
  -- the finite set of orbits
  set S : Finset (NilOrbit G' 𝔤') := hfin.toFinset ∪ s
  have hsS : s ⊆ S := Finset.subset_union_right
  -- a uniformizer-like element
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one F
  have hϖne : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  set a : ℝ := absF ϖ
  have ha0 : 0 < a := absF_pos hϖne
  have ha1 : a < 1 := absF_lt_one_of_norm_lt_one hϖ1
  have hpow : Tendsto (fun k : ℕ => ϖ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hϖ1
  have hlam : Tendsto (fun k : ℕ => (ϖ ^ k) ^ 2) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using hpow.pow 2
    · exact Eventually.of_forall fun k => pow_ne_zero _ (pow_ne_zero _ hϖne)
  have := IsModuleTopology.toContinuousSMul F d.ambient
  have := isTopologicalRing_of_moduleTopology F d.ambient
  -- the points `D + λX` of `𝔤⁰`
  let Zf : F → ↥d.lieZero := fun l => ⟨D + l • X, add_mem hD (d.lieZero.smul_mem l hXm)⟩
  have hZf : Continuous Zf :=
    Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
  have hZf0 : Zf 0 = ⟨D, hD⟩ := Subtype.ext (by simp [Zf])
  have hsm : Tendsto (fun l : F => l • X) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun l : F => l • X := continuous_id.smul continuous_const
    simpa using h.tendsto 0
  -- the events
  obtain ⟨ωr, hωr, hregadd⟩ := exists_nhds_isRegularSS_add F d.lieZero hss
  have hev0 : ∀ᶠ l in 𝓝[≠] (0 : F), l • X ∈ ω ∧ l • X ∈ ωr ∧ Zf l ∈ U ∧
      weylDiscLie d.lieZero (D + l • X) = weylDiscLie d.lieZero D * absF l ^ δ *
        weylDiscLie 𝔤' X := by
    have h1 : ∀ᶠ l in 𝓝 (0 : F), l • X ∈ ω ∧ l • X ∈ ωr ∧ Zf l ∈ U :=
      (hsm.eventually hω).and ((hsm.eventually hωr).and
        (hZf.continuousAt.preimage_mem_nhds (hZf0 ▸ hU)))
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds,
      eventually_weylDiscLie_add_smul d.lieZero hD hss hX hXr.1] with l ⟨h1, h2, h3⟩ h4
    exact ⟨h1, h2, h3, h4⟩
  have hev := hlam.eventually hev0
  -- the bracket `f_k`
  set f : ℕ → ℂ := fun k => ∑ O ∈ S, c O * (((a ^ k) ^ (er - e O) : ℝ) : ℂ) *
    jHat G' 𝔤' d.bilin ψ O X
  have hf : Tendsto f atTop (𝓝 (∑ O ∈ s, c O * jHat G' 𝔤' d.bilin ψ O X)) := by
    have hlim : (∑ O ∈ s, c O * jHat G' 𝔤' d.bilin ψ O X) =
        ∑ O ∈ S, (if O ∈ s then c O * jHat G' 𝔤' d.bilin ψ O X else 0) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsS]
    rw [hlim]
    refine tendsto_finsetSum _ fun O _ => ?_
    by_cases hO : O ∈ s
    · simp only [hO, ↓reduceIte, he_reg O ((hs O).mp hO), pow_zero, Complex.ofReal_one, mul_one]
      exact tendsto_const_nhds
    · simp only [hO, ↓reduceIte]
      have hpos := he_nreg O (fun h => hO ((hs O).mpr h))
      have h0 : Tendsto (fun k : ℕ => (a ^ k) ^ (er - e O)) atTop (𝓝 0) := by
        simpa [zero_pow hpos.ne'] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).pow (er - e O)
      have h0' := ((Complex.continuous_ofReal.tendsto 0).comp h0).const_mul (c O) |>.mul_const
        (jHat G' 𝔤' d.bilin ψ O X)
      simpa using h0'
  -- the bound for large `k`
  have hbound : ∀ᶠ k in atTop, Real.sqrt (weylDiscLie d.lieZero D) *
      Real.sqrt (weylDiscLie 𝔤' X) * ‖f k‖ ≤ B := by
    filter_upwards [hev] with k ⟨hkω, hkωr, hkU, hkD⟩
    set t : F := ϖ ^ k
    have ht : t ≠ 0 := pow_ne_zero _ hϖne
    have hat : absF t = a ^ k := absF_pow ϖ k
    set Y : d.ambient := (t ^ 2) • X
    have hYc : Y ∈ 𝔤' := LieSubalgebra.smul_mem _ _ hX
    have hYr : IsRegularSS 𝔤' Y := (isRegularSS_smul_iff (pow_ne_zero 2 ht) X).mpr hXr
    have hyr : ((Zf (t ^ 2) : ↥d.lieZero) : d.ambient) ∈ regularSetLie d.lieZero :=
      ⟨(Zf (t ^ 2)).property, hregadd Y hkωr hYc hYr⟩
    have hθy := hexp Y hkω hYc hYr (Zf (t ^ 2)) rfl
    have hBy := hB _ hkU hyr
    -- `θ(D + Y) = (|t|^{e})⁻¹ f_k`
    set b : ℝ := a ^ k
    have hb0 : 0 < b := pow_pos ha0 k
    have hb1 : b ≤ 1 := pow_le_one₀ ha0.le ha1.le
    have hθf : θ (Zf (t ^ 2)) = (((b ^ er)⁻¹ : ℝ) : ℂ) * f k := by
      rw [hθy, finsum_eq_sum_of_support_subset (s := S) _ (fun O hO => by
        have : O ∈ Function.support c := Function.support_mul_subset_left _ _ hO
        exact Finset.mem_union_left _ (hfin.mem_toFinset.mpr this)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun O _ => ?_
      rw [d.jHat_sq_smul_lieCentralizer_lieZero ψ hD hss O (out_mem_nilOrbitSet O) ht X hX hXr,
        hat]
      have hsplit : b ^ er = b ^ (er - e O) * b ^ e O := by
        rw [← pow_add, Nat.sub_add_cancel (he_le O)]
      have hbe : b ^ e O ≠ 0 := (pow_pos hb0 _).ne'
      have hbr : b ^ er ≠ 0 := (pow_pos hb0 _).ne'
      have key : ((b ^ e O)⁻¹ : ℝ) = (b ^ er)⁻¹ * b ^ (er - e O) := by
        rw [hsplit]; field_simp
      have heO : Module.finrank F ↥𝔤' - Module.finrank F ↥(lieCentralizer 𝔤'
          ((⟨(Quotient.out O).val, (Quotient.out O).property.1⟩ : ↥𝔤') : d.ambient)) = e O := rfl
      have hab : a ^ k = b := rfl
      rw [heO, hab, key]
      push_cast
      ring
    -- `D^G(D + Y)^{1/2} = D^G(D)^{1/2} b^δ D'(X)^{1/2}`
    have hDy : Real.sqrt (weylDiscLie d.lieZero ((Zf (t ^ 2) : ↥d.lieZero) : d.ambient)) =
        Real.sqrt (weylDiscLie d.lieZero D) * b ^ δ * Real.sqrt (weylDiscLie 𝔤' X) := by
      change Real.sqrt (weylDiscLie d.lieZero (D + (t ^ 2) • X)) = _
      rw [hkD, absF_pow, hat, ← pow_mul, mul_comm 2 δ, pow_mul,
        Real.sqrt_mul (by positivity [(weylDiscLie_pos d d.lieZero hD).le]),
        Real.sqrt_mul (weylDiscLie_pos d d.lieZero hD).le, Real.sqrt_sq (by positivity)]
    rw [hDy, hθf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr
      (pow_nonneg hb0.le _))] at hBy
    have hbδ : b ^ er ≤ b ^ δ := pow_le_pow_of_le_one hb0.le hb1 hδ
    have hratio : 1 ≤ b ^ δ * (b ^ er)⁻¹ := by
      rw [le_mul_inv_iff₀ (pow_pos hb0 _), one_mul]; exact hbδ
    have hnn : 0 ≤ Real.sqrt (weylDiscLie d.lieZero D) * Real.sqrt (weylDiscLie 𝔤' X) *
        ‖f k‖ := by positivity
    calc Real.sqrt (weylDiscLie d.lieZero D) * Real.sqrt (weylDiscLie 𝔤' X) * ‖f k‖
        ≤ Real.sqrt (weylDiscLie d.lieZero D) * Real.sqrt (weylDiscLie 𝔤' X) * ‖f k‖ *
          (b ^ δ * (b ^ er)⁻¹) := le_mul_of_one_le_right hnn hratio
      _ = Real.sqrt (weylDiscLie d.lieZero D) * b ^ δ * Real.sqrt (weylDiscLie 𝔤' X) *
          ((b ^ er)⁻¹ * ‖f k‖) := by ring
      _ ≤ B := hBy
  exact le_of_tendsto ((tendsto_const_nhds.mul hf.norm)) hbound

/-- **Each regular coefficient is bounded by finitely many directions**, Lie-algebra case: with
`X_1, …, X_n ∈ 𝔤⁰_D` regular semisimple separating the regular `ĵ(O, ·)` (constant `C`, as given by
`exists_finset_bound_nilReg_coeff_lieZero`) and `0 < m ≤ D^{G_D}(X_j)^{1/2}`,
`D^G(D)^{1/2} |c_{O₀}| ≤ C B / m` (`sqrt_weylDiscLie_mul_norm_sum_le` at each `X_j`). -/
theorem sqrt_weylDiscLie_mul_norm_coeff_le {D : d.ambient} (hD : D ∈ d.lieZero) (hss : IsSS F D)
    {c : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) → ℂ}
    (hc : HasGermExpansionLie d.G d.lieZero d.bilin ψ θ D c)
    (s : Finset (NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)))
    (hs : ∀ O, O ∈ s ↔ O ∈ NilReg (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D))
    (O₀ : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D))
    {σ : Finset d.ambient} {C : ℝ}
    (hσ : ∀ X ∈ σ, X ∈ lieCentralizer d.lieZero D ∧ IsRegularSS (lieCentralizer d.lieZero D) X)
    (hlin : ∀ (a : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) → ℂ) (M : ℝ),
      (∀ X ∈ σ, ‖∑ O ∈ s, a O * jHat (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)
        d.bilin ψ O X‖ ≤ M) → ‖a O₀‖ ≤ C * M)
    {m : ℝ} (hm : 0 < m)
    (hmX : ∀ X ∈ σ, m ≤ Real.sqrt (weylDiscLie (lieCentralizer d.lieZero D) X))
    {U : Set ↥d.lieZero} (hU : U ∈ 𝓝 (⟨D, hD⟩ : ↥d.lieZero)) {B : ℝ}
    (hB : ∀ Z ∈ U, (Z : d.ambient) ∈ regularSetLie d.lieZero →
      Real.sqrt (weylDiscLie d.lieZero (Z : d.ambient)) * ‖θ Z‖ ≤ B) :
    Real.sqrt (weylDiscLie d.lieZero D) * ‖c O₀‖ ≤ C * (B / m) := by
  have hD0 : 0 < Real.sqrt (weylDiscLie d.lieZero D) :=
    Real.sqrt_pos.mpr (weylDiscLie_pos d d.lieZero hD)
  have hM := hlin c (B / (Real.sqrt (weylDiscLie d.lieZero D) * m)) fun X hX => by
    have h := d.sqrt_weylDiscLie_mul_norm_sum_le ψ hD hss hc s hs (hσ X hX).1 (hσ X hX).2 hU hB
    have hmX' := hmX X hX
    have hDX : 0 < Real.sqrt (weylDiscLie (lieCentralizer d.lieZero D) X) := hm.trans_le hmX'
    rw [le_div_iff₀ (by positivity)]
    calc ‖_‖ * (Real.sqrt (weylDiscLie d.lieZero D) * m)
        ≤ ‖_‖ * (Real.sqrt (weylDiscLie d.lieZero D) *
          Real.sqrt (weylDiscLie (lieCentralizer d.lieZero D) X)) := by gcongr
      _ ≤ B := by linarith
  calc Real.sqrt (weylDiscLie d.lieZero D) * ‖c O₀‖
      ≤ Real.sqrt (weylDiscLie d.lieZero D) *
        (C * (B / (Real.sqrt (weylDiscLie d.lieZero D) * m))) := by gcongr
    _ = C * (B / m) := by field_simp

end Point

/-! ## 4. Support -/

/-- Elements of `𝔱⁰(F)`, `T = T_x`, `x ∈ Γ(G,H)`, are semisimple
(`isSS_of_commute_of_isGammaElt`). -/
theorem isSS_of_mem_lieTorus_torusOf {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {X : CliffordAlgebra d.QW} (hX : X ∈ d.lieTorus (d.torusOf x)) : IsSS F X := by
  refine d.isSS_of_commute_of_isGammaElt hx hX.1.1 (hX.2.1 x (d.self_mem_torusOf x))
    fun v hv => hX.2.2 v ?_
  rw [d.commonFixed_torusOf]
  exact hv

omit [PAdicField F] in
/-- The characteristic polynomial of `L_Y` is invariant under conjugation of `Y` by a unit. -/
theorem charpoly_mulLeft_units_conj {A : Type*} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (g : Aˣ) (Y : A) :
    (LinearMap.mulLeft F ((g : A) * Y * ((g⁻¹ : Aˣ) : A))).charpoly =
      (LinearMap.mulLeft F Y).charpoly := by
  let e : A ≃ₗ[F] A :=
    { LinearMap.mulLeft F (g : A) with
      invFun := fun v => ((g⁻¹ : Aˣ) : A) * v
      left_inv := fun v => by simp [← mul_assoc]
      right_inv := fun v => by simp [← mul_assoc] }
  rw [← LinearEquiv.charpoly_conj e (LinearMap.mulLeft F Y)]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp [e, LinearEquiv.conj_apply, mul_assoc]

/-- **`D^G(X)^{1/2} c_{θ,O_X}(X) Δ(X)^{s−1/2}` vanishes off a compact subset of `𝔱⁰(F)`** for `θ`
with support compact modulo conjugation (`HasCompactSupportModConjLie`), `T = T_x`, `x ∈ Γ(G,H)`,
neither `W` nor `V` a hyperbolic plane. With `C` the compact set of the support condition and `R`
a bound on `∑_{i < dim} |a_i(Z)|` on `C` (`a_i(Z)` the coefficients of the characteristic
polynomial of `L_Z`, a conjugation-invariant continuous function), `θ` vanishes at the regular
points of the open set where this sum exceeds `R`, hence so do the germs there
(`germLie0_eq_zero_of_eqOn_zero_of_mem`). The `X ∈ 𝔱⁰(F)` where the sum at `(X, X)` is `≤ R` form
a compact set (`isCompact_setOf_charpoly_coeff_le`: elements of `𝔱⁰(F)` are semisimple). -/
theorem exists_isCompact_gammaIntegrandLie_eq_zero (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {θ : ↥d.lieZero → ℂ} (hsupp : d.HasCompactSupportModConjLie θ)
    {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    ∃ K : Set ↥(d.lieTorus (d.torusOf x)), IsCompact K ∧
      ∀ s : ℝ, ∀ X ∉ K, d.gammaIntegrandLie ψ θ (d.torusOf x) s X = 0 := by
  classical
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨C, hC, hCθ⟩ := hsupp
  set N := Module.finrank F d.ambient
  let g : d.ambient → ℝ := fun Z =>
    ∑ i ∈ Finset.range N, ‖(LinearMap.mulLeft F Z).charpoly.coeff i‖
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    (continuous_charpoly_coeff_of_continuous (LinearMap.id : d.ambient →ₗ[F] d.ambient)
      Function.injective_id (fun Z => LinearMap.mulLeft F Z)
      (fun v => continuous_id.mul continuous_const) i).norm
  obtain ⟨R, hR⟩ := (hC.image (hg.comp continuous_subtypeVal)).bddAbove
  set U : Set d.ambient := {Z | R < g Z}
  have hU : IsOpen U := isOpen_lt continuous_const hg
  have h0 : ∀ Z : ↥d.lieZero, (Z : d.ambient) ∈ U → IsRegularSS d.lieZero (Z : d.ambient) →
      θ Z = 0 := by
    intro Z hZU hZr
    by_contra hθ
    obtain ⟨h, Y, hY, rfl⟩ := hCθ Z hZr hθ
    have hgY : g (d.adLie0 h Y : d.ambient) = g (Y : d.ambient) := by
      simp only [g, coe_adLie0, charpoly_mulLeft_units_conj]
    have hZU' : R < g (d.adLie0 h Y : d.ambient) := hZU
    rw [hgY] at hZU'
    exact absurd (hR ⟨Y, hY, rfl⟩) (not_le.mpr hZU')
  let φ : CliffordAlgebra d.QW →ₗ[F] d.ambient := LinearMap.prod LinearMap.id
    (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)).toLinearMap
  have hφ : ∀ X, φ X = d.diagLie X := fun X => rfl
  have hK' := isCompact_setOf_charpoly_coeff_le (d.lieTorus (d.torusOf x)) φ
    (fun X _ h => congrArg Prod.fst h)
    (fun X hX => d.isSS_diagLie (d.isSS_of_mem_lieTorus_torusOf hx hX)) R
  refine ⟨Subtype.val ⁻¹' {X | X ∈ d.lieTorus (d.torusOf x) ∧ ∀ i < N,
    ‖(LinearMap.mulLeft F (φ X)).charpoly.coeff i‖ ≤ R}, ?_, fun s X hX => ?_⟩
  · rw [Subtype.isCompact_iff, Set.image_preimage_eq_inter_range, Subtype.range_coe]
    convert hK' using 1
    ext X
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe]
    tauto
  · unfold gammaIntegrandLie
    split_ifs with hG
    · have hD : d.diagLie (X : CliffordAlgebra d.QW) ∈ d.lieZero :=
        d.diagLie_mem_lieZero X.property.1
      have hDU : d.diagLie (X : CliffordAlgebra d.QW) ∈ U := by
        by_contra hnU
        refine hX ⟨X.property, fun i hi => ?_⟩
        rw [hφ]
        exact le_trans (Finset.single_le_sum (f := fun j =>
          ‖(LinearMap.mulLeft F (d.diagLie (X : CliffordAlgebra d.QW))).charpoly.coeff j‖)
          (fun j _ => norm_nonneg _) (Finset.mem_range.mpr hi)) (not_lt.mp hnU)
      rw [d.germLie0_eq_zero_of_eqOn_zero_of_mem ψ hW hV hU h0 hD hDU
        (d.isSS_diagLie (d.isSS_of_mem_lieTorus_torusOf hx X.property)), mul_zero, zero_mul]
    · rfl

/-! ## 5. Uniformity on `𝔱⁰_♮` -/

/-- `Nil_reg(𝔤⁰_x)` is finite at `x ∈ Γ(G,H)`: the nilpotent orbits of `𝔤⁰_x` and `𝔤_x = 𝔷 ⊕ 𝔤⁰_x`
correspond, regular to regular (`exists_nilOrbitEquiv_of_le`, `nilOrbitEquiv_mem_nilReg_iff`), and
`Nil_reg(𝔤_x)` is finite (`finite_nilReg_diag_of_isGammaElt`). -/
theorem finite_nilReg_lieZero_diag_of_isGammaElt {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    (NilReg (grpCentralizer d.G ((d.diag x : ↥d.G) : d.ambientˣ))
      (lieCentralizer d.lieZero (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient))).Finite := by
  classical
  set y : ↥d.G := d.diag x
  have hsum := d.lieCentralizer_lie_eq_lieCenter_sup ((y : d.ambientˣ) : d.ambient)
  have hdisj := d.disjoint_lieCenter_lieCentralizer_lieZero ((y : d.ambientˣ) : d.ambient)
  have hcen : ∀ Z ∈ d.lieCenter, ∀ a : d.ambient, Commute Z a :=
    fun Z hZ a => d.commute_of_mem_lieCenter hZ a
  have hG𝔪 : ∀ g ∈ grpCentralizer d.G (y : d.ambientˣ),
      ∀ Y ∈ lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient),
      (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈
        lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient) :=
    fun g hg Y hY => conj_mem_lieCentralizer (fun g hg Y hY => d.conj_mem_lie0 ⟨g, hg⟩ hY) hg hY
  have hG𝔥 : ∀ g ∈ grpCentralizer d.G (y : d.ambientˣ),
      ∀ Y ∈ lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient),
      (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈
        lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient) :=
    fun g hg Y hY => conj_mem_lieCentralizer d.conj_mem_lie_of_mem hg hY
  have hle : lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient) ≤
      lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient) := fun W hW => by
    have : W ∈ (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)).toSubmodule := by
      rw [hsum]; exact Submodule.mem_sup_right hW
    exact this
  have hnil : ∀ N ∈ lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient), IsNilpotent N →
      N ∈ lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient) := fun N hN hn => by
    obtain ⟨hNl, hNy⟩ := mem_lieCentralizer.mp hN
    exact mem_lieCentralizer.mpr ⟨d.mem_lie0_of_isNilpotent hNl hn, hNy⟩
  obtain ⟨E, hE⟩ := exists_nilOrbitEquiv_of_le (G := grpCentralizer d.G (y : d.ambientˣ)) hle hnil
  refine ((d.finite_nilReg_diag_of_isGammaElt hx).preimage E.injective.injOn).subset
    fun O hO => ?_
  exact (nilOrbitEquiv_mem_nilReg_iff hsum hdisj hcen hG𝔪 hG𝔥 E hE O).mpr hO

/-- **`(X, X)` has the commutant of some `t ∈ T_♮`**, for `X ∈ 𝔱⁰_♮(F)`, `T = T_x`,
`x ∈ Γ(G,H)`: with `c ≠ 0` small, `t = e^{cX} ∈ T(F)` lies in `T_♮`
(`exists_nhds_isGammaElt_expA_iff_of_diagLie_conj`) and `e^{c(X,X)} = diag(t)` has the commutant of
`c(X, X)` (`exists_nhds_commute_expA_conj_iff`), which is that of `(X, X)`. -/
theorem exists_isGammaElt_commute_iff_diagLie {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {X : CliffordAlgebra d.QW} (hX : d.IsGammaEltLie (d.torusOf x) X) :
    ∃ t : ↥(GSpin d.QW), d.IsGammaElt t ∧ t ∈ d.torusOf x ∧ d.torusOf t = d.torusOf x ∧
      ∀ W : d.ambient, Commute W (d.diagLie X) ↔
        Commute W (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient) := by
  have := IsModuleTopology.toContinuousSMul F d.ambient
  have := IsModuleTopology.toContinuousSMul F (CliffordAlgebra d.QW)
  obtain ⟨ω₀, hω₀, hγ⟩ := d.exists_nhds_isGammaElt_expA_iff_of_diagLie_conj
  obtain ⟨U₁, hU₁, hcomm⟩ := exists_nhds_commute_expA_conj_iff F (A := d.ambient)
  have hU₂ := d.eventually_exists_mem_torusOf_eq_expA x
  have hc1 : Tendsto (fun c : F => c • d.diagLie X) (𝓝[≠] 0) (𝓝 0) := by
    have h : Continuous fun c : F => c • d.diagLie X := continuous_id.smul continuous_const
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hc2 : Tendsto (fun c : F => c • X) (𝓝[≠] 0) (𝓝 0) := by
    have h : Continuous fun c : F => c • X := continuous_id.smul continuous_const
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨c, ⟨hcω, hcU⟩, hcT, hc0⟩ := ((hc1.eventually (inter_mem hω₀ hU₁)).and
    ((hc2.eventually hU₂).and self_mem_nhdsWithin)).exists
  have hc0 : c ≠ 0 := hc0
  have hdl : d.diagLie (c • X) = c • d.diagLie X := by
    simp only [diagLie, map_smul, Prod.smul_mk]
  have hXc : c • X ∈ d.lieTorus (d.torusOf x) := (d.lieTorus _).smul_mem c hX.1
  obtain ⟨t, ht⟩ := hcT hXc
  have hγc : d.IsGammaEltLie (d.torusOf x) (c • X) :=
    (d.isGammaEltLie_smul_iff _ hc0 X).mpr hX
  obtain ⟨htΓ, htT⟩ := (hγ ⟨d.torusOf x, x, hx, rfl⟩ (c • X) hXc
    ⟨1, d.diagLie (c • X), by rw [hdl]; exact hcω, by simp⟩ (t : ↥(GSpin d.QW)) ht).mpr hγc
  refine ⟨t, htΓ, t.property, htT, fun W => ?_⟩
  have hexp0 : expA F (c • X) ≠ 0 := by rw [← ht]; exact Units.ne_zero _
  have hdiag : (((d.diag (t : ↥(GSpin d.QW)) : ↥d.G) : d.ambientˣ) : d.ambient) =
      expA F (c • d.diagLie X) := by
    rw [coe_diag_eq_diagLie, ht, ← d.expA_diagLie hexp0, hdl]
  have h1 := hcomm 1 (c • d.diagLie X) hcU W
  simp only [Units.val_one, inv_one, one_mul, mul_one] at h1
  rw [hdiag, h1]
  constructor
  · exact fun h => h.smul_right c
  · intro h
    have := h.smul_right c⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this

/-- **The centralizers of `(X, X)` are constant on `𝔱⁰_♮(F)`**: for `X ∈ 𝔱⁰_♮(F)`, `T = T_x`,
`Z_G((X,X)) = G_x` and `𝔤⁰_{(X,X)} = 𝔤⁰_x` (`exists_isGammaElt_commute_iff_diagLie`, then
`grpCentralizer_diag_eq_of_torusOf_eq`, `lieCentralizer_diag_eq_of_torusOf_eq`). -/
theorem centralizers_diagLie_eq_of_isGammaEltLie {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {X : CliffordAlgebra d.QW} (hX : d.IsGammaEltLie (d.torusOf x) X) :
    lieGrpCentralizer d.G (d.diagLie X) = grpCentralizer d.G ((d.diag x : ↥d.G) : d.ambientˣ) ∧
      lieCentralizer d.lieZero (d.diagLie X) =
        lieCentralizer d.lieZero (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) := by
  obtain ⟨t, htΓ, htx, htT, hcomm⟩ := d.exists_isGammaElt_commute_iff_diagLie hx hX
  refine ⟨(grpCentralizer_eq_lieGrpCentralizer fun W => (hcomm W).symm).symm.trans
    (grpCentralizer_diag_eq_of_torusOf_eq d hx htΓ htx htT), ?_⟩
  rw [lieCentralizer_eq_of_commute_iff hcomm]
  have hlie := lieCentralizer_diag_eq_of_torusOf_eq d hx htΓ htx htT
  refine LieSubalgebra.ext _ _ fun Y => ?_
  rw [mem_lieCentralizer, mem_lieCentralizer]
  constructor
  · rintro ⟨h0, hc⟩
    have : Y ∈ lieCentralizer d.lie (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient) :=
      mem_lieCentralizer.mpr ⟨d.lieZero_le_lie h0, hc⟩
    rw [hlie] at this
    exact ⟨h0, (mem_lieCentralizer.mp this).2⟩
  · rintro ⟨h0, hc⟩
    have : Y ∈ lieCentralizer d.lie (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) :=
      mem_lieCentralizer.mpr ⟨d.lieZero_le_lie h0, hc⟩
    rw [← hlie] at this
    exact ⟨h0, (mem_lieCentralizer.mp this).2⟩

/-- `nilOrbitCongr` is the identity up to `HEq`. -/
theorem heq_nilOrbitCongr {G G' : Subgroup d.ambientˣ} {𝔤 𝔤' : LieSubalgebra F d.ambient}
    (hG : G = G') (h𝔤 : 𝔤 = 𝔤') (O : NilOrbit G 𝔤) : HEq (nilOrbitCongr hG h𝔤 O) O := by
  subst hG h𝔤
  rfl

/-- **The chosen orbits agree on `𝔱⁰_♮(F)`**: `O_X` and `O_{X'}` correspond for
`X, X' ∈ 𝔱⁰_♮(F)` (equal centralizers, and `OrbitSpecAt` only depends on `ker X = W'_T`). -/
theorem orbitChoiceLie_heq_of_isGammaEltLie {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {X X' : CliffordAlgebra d.QW} (hX : d.IsGammaEltLie (d.torusOf x) X)
    (hX' : d.IsGammaEltLie (d.torusOf x) X') :
    HEq (d.orbitChoiceLie X) (d.orbitChoiceLie X') := by
  classical
  have key : ∀ {X : CliffordAlgebra d.QW}, d.IsGammaEltLie (d.torusOf x) X →
      HEq (d.orbitChoiceLie X)
        (if h : ∃ O ∈ NilReg (grpCentralizer d.G ((d.diag x : ↥d.G) : d.ambientˣ))
            (lieCentralizer d.lieZero (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient)),
            ∃ Y ∈ nilOrbitSet O, d.OrbitSpecAt (commonFixed (d.torusOf x)) (Y : d.ambient)
          then h.choose
          else Quotient.mk (nilSetoid _ _) ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩) := by
    intro X hX
    obtain ⟨hG, h𝔤⟩ := d.centralizers_diagLie_eq_of_isGammaEltLie hx hX
    unfold orbitChoiceLie
    rw [hX.2.1, dite_nilReg_choice_congr hG.symm h𝔤.symm]
    exact heq_nilOrbitCongr d _ _ _
  exact (key hX).trans (key hX').symm

variable {θ : ↥d.lieZero → ℂ}

/-- The bound of `sqrt_weylDiscLie_mul_norm_coeff_le` stated for data indexed by abstract `G'`,
`𝔤'` equal to the centralizers of `D` (so that one choice of data serves several `D`). -/
theorem norm_sqrt_weylDiscLie_mul_germLie0_le_of_eq (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ)
    {D : d.ambient} (hD : D ∈ d.lieZero) (hss : IsSS F D)
    {G' : Subgroup d.ambientˣ} {𝔤' : LieSubalgebra F d.ambient}
    (hG : lieGrpCentralizer d.G D = G') (h𝔤 : lieCentralizer d.lieZero D = 𝔤')
    (s : Finset (NilOrbit G' 𝔤')) (hs : ∀ O, O ∈ s ↔ O ∈ NilReg G' 𝔤')
    {O₀ : NilOrbit G' 𝔤'} (hO₀ : O₀ ∈ NilReg G' 𝔤')
    {σ : Finset d.ambient} {C : ℝ} (hσ : ∀ X ∈ σ, X ∈ 𝔤' ∧ IsRegularSS 𝔤' X)
    (hlin : ∀ (a : NilOrbit G' 𝔤' → ℂ) (M : ℝ),
      (∀ X ∈ σ, ‖∑ O ∈ s, a O * jHat G' 𝔤' d.bilin ψ O X‖ ≤ M) → ‖a O₀‖ ≤ C * M)
    {m : ℝ} (hm : 0 < m) (hmX : ∀ X ∈ σ, m ≤ Real.sqrt (weylDiscLie 𝔤' X))
    {U : Set ↥d.lieZero} (hU : U ∈ 𝓝 (⟨D, hD⟩ : ↥d.lieZero)) {B : ℝ}
    (hB : ∀ Z ∈ U, (Z : d.ambient) ∈ regularSetLie d.lieZero →
      Real.sqrt (weylDiscLie d.lieZero (Z : d.ambient)) * ‖θ Z‖ ≤ B)
    (O : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)) (hO : HEq O O₀) :
    ‖(Real.sqrt (weylDiscLie d.lieZero D) : ℂ) * d.germLie0 ψ θ D O‖ ≤ C * (B / m) := by
  subst hG h𝔤
  cases hO
  obtain ⟨c, hc⟩ := hθ.2 ⟨D, hD⟩ hss
  rw [d.germLie0_eq_of_hasGermExpansionLie ψ hW hV hD hss hc hO₀, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact d.sqrt_weylDiscLie_mul_norm_coeff_le ψ hD hss hc s hs O hσ hlin hm hmX hU hB

/-- **A bound on `𝔱⁰_♮(F)` uniform in the point**: for `T = T_x`, `x ∈ Γ(G,H)`, there is `K ≥ 0`
such that for every `X ∈ 𝔱⁰_♮(F)`, every neighbourhood `U` of `(X, X)` in `𝔤⁰(F)` and every
`B ≥ 0` bounding `(D^G)^{1/2}|θ|` on the regular points of `U`,
`D^G(X)^{1/2} |c_{θ,O_X}(X)| ≤ K B`. The centralizers of `(X, X)` and `O_X` do not depend on
`X ∈ 𝔱⁰_♮(F)` (`centralizers_diagLie_eq_of_isGammaEltLie`, `orbitChoiceLie_heq_of_isGammaEltLie`)
and `Nil_reg` is finite there (`finite_nilReg_lieZero_diag_of_isGammaElt`), so the directions and
constants of `exists_finset_bound_nilReg_coeff_lieZero` at one point serve every point. -/
theorem exists_uniform_germLie0_bound (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) {x : ↥(GSpin d.QW)}
    (hx : d.IsGammaElt x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : CliffordAlgebra d.QW, d.IsGammaEltLie (d.torusOf x) X →
      ∀ (hXm : d.diagLie X ∈ d.lieZero), ∀ U ∈ 𝓝 (⟨d.diagLie X, hXm⟩ : ↥d.lieZero),
      ∀ B : ℝ, 0 ≤ B →
      (∀ Z ∈ U, (Z : d.ambient) ∈ regularSetLie d.lieZero →
        Real.sqrt (weylDiscLie d.lieZero (Z : d.ambient)) * ‖θ Z‖ ≤ B) →
      ‖(Real.sqrt (weylDiscLie d.lieZero (d.diagLie X)) : ℂ) *
        d.germLie0 ψ θ (d.diagLie X) (d.orbitChoiceLie X)‖ ≤ K * B := by
  classical
  by_cases hne : ∃ X₀, d.IsGammaEltLie (d.torusOf x) X₀
  swap
  · exact ⟨0, le_rfl, fun X hX => (hne ⟨X, hX⟩).elim⟩
  obtain ⟨X₀, hX₀⟩ := hne
  have hD₀ : d.diagLie X₀ ∈ d.lieZero := d.diagLie_mem_lieZero hX₀.1.1
  have hss : ∀ {X : CliffordAlgebra d.QW}, d.IsGammaEltLie (d.torusOf x) X →
      IsSS F (d.diagLie X) := fun hX => d.isSS_diagLie (d.isSS_of_mem_lieTorus_torusOf hx hX.1)
  have hdata : ∀ X : CliffordAlgebra d.QW, d.IsGammaEltLie (d.torusOf x) X →
      lieGrpCentralizer d.G (d.diagLie X) = lieGrpCentralizer d.G (d.diagLie X₀) ∧
      lieCentralizer d.lieZero (d.diagLie X) = lieCentralizer d.lieZero (d.diagLie X₀) ∧
      HEq (d.orbitChoiceLie X) (d.orbitChoiceLie X₀) := fun X hX =>
    ⟨(d.centralizers_diagLie_eq_of_isGammaEltLie hx hX).1.trans
        (d.centralizers_diagLie_eq_of_isGammaEltLie hx hX₀).1.symm,
      (d.centralizers_diagLie_eq_of_isGammaEltLie hx hX).2.trans
        (d.centralizers_diagLie_eq_of_isGammaEltLie hx hX₀).2.symm,
      d.orbitChoiceLie_heq_of_isGammaEltLie hx hX hX₀⟩
  by_cases hO₀ : d.orbitChoiceLie X₀ ∈ NilReg (lieGrpCentralizer d.G (d.diagLie X₀))
      (lieCentralizer d.lieZero (d.diagLie X₀))
  · have hfin : (NilReg (lieGrpCentralizer d.G (d.diagLie X₀))
        (lieCentralizer d.lieZero (d.diagLie X₀))).Finite := by
      obtain ⟨hG, h𝔤⟩ := d.centralizers_diagLie_eq_of_isGammaEltLie hx hX₀
      rw [hG, h𝔤]
      exact d.finite_nilReg_lieZero_diag_of_isGammaElt hx
    set s := hfin.toFinset
    have hs : ∀ O, O ∈ s ↔ O ∈ NilReg (lieGrpCentralizer d.G (d.diagLie X₀))
        (lieCentralizer d.lieZero (d.diagLie X₀)) := fun O => Set.Finite.mem_toFinset _
    obtain ⟨σ, C, hC, hσ, hlin⟩ := d.exists_finset_bound_nilReg_coeff_lieZero ψ hW hV hD₀
      (hss hX₀) s Filter.univ_mem hO₀ ((hs _).mpr hO₀)
    obtain ⟨m, hm, hmX⟩ : ∃ m : ℝ, 0 < m ∧ ∀ X ∈ σ, m ≤ Real.sqrt (weylDiscLie
        (lieCentralizer d.lieZero (d.diagLie X₀)) X) := by
      by_cases hσe : σ.Nonempty
      · refine ⟨σ.inf' hσe fun X => Real.sqrt (weylDiscLie
          (lieCentralizer d.lieZero (d.diagLie X₀)) X), ?_, fun X hX => Finset.inf'_le _ hX⟩
        rw [Finset.lt_inf'_iff]
        exact fun X hX => Real.sqrt_pos.mpr (weylDiscLie_pos d _ (hσ X hX).2.1)
      · exact ⟨1, one_pos, fun X hX => (hσe ⟨X, hX⟩).elim⟩
    refine ⟨C / m, div_nonneg hC hm.le, fun X hX hXm U hU B _ hB => ?_⟩
    obtain ⟨hG, h𝔤, hO⟩ := hdata X hX
    have := d.norm_sqrt_weylDiscLie_mul_germLie0_le_of_eq ψ hW hV hθ hXm (hss hX) hG h𝔤 s hs
      hO₀ (fun X hX => ⟨(hσ X hX).2.1, (hσ X hX).2.2⟩) hlin hm hmX hU hB _ hO
    calc _ ≤ C * (B / m) := this
      _ = C / m * B := by ring
  · refine ⟨0, le_rfl, fun X hX _ U _ B _ _ => ?_⟩
    obtain ⟨hG, h𝔤, hO⟩ := hdata X hX
    rw [d.germLie0_of_not_mem_nilReg ψ (fun h => hO₀ ((mem_nilReg_congr d hG h𝔤 hO).mp h))]
    simp

/-! ## 6. The bound on `𝔱⁰(F)` and Thesis (12.1.16) -/

/-- **`D^G(X)^{1/2} |c_{θ,O_X}(X)|` is bounded on `𝔱⁰(F)`** (`0` off `𝔱⁰_♮(F)`), for a
quasi-character `θ` on `𝔤⁰(F)` with support compact modulo conjugation, `T = T_x`, `x ∈ Γ(G,H)`,
neither `W` nor `V` a hyperbolic plane (the Lie-algebra form of Thesis Prop 12.1.1(i), (12.1.2)).
Near each point of `𝔱⁰(F)`, BP Prop 4.1.1(ii) (`bp_sqrt_weylDiscLie_mul_locallyBounded`) bounds
`(D^G)^{1/2}|θ|` on the regular points of a neighbourhood of `(X, X)`, which
`exists_uniform_germLie0_bound` turns into a bound on `𝔱⁰_♮(F)` nearby; finitely many such
neighbourhoods cover the compact set off which the function vanishes
(`exists_isCompact_gammaIntegrandLie_eq_zero`). -/
theorem exists_bound_gammaIntegrandLie (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (hsupp : d.HasCompactSupportModConjLie θ)
    {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    ∃ C : ℝ, ∀ X : ↥(d.lieTorus (d.torusOf x)),
      ‖d.gammaIntegrandLie ψ θ (d.torusOf x) (1 / 2) X‖ ≤ C := by
  classical
  obtain ⟨K, hK, hK0⟩ := d.exists_isCompact_gammaIntegrandLie_eq_zero ψ hW hV hsupp hx
  obtain ⟨κ, hκ0, hκ⟩ := d.exists_uniform_germLie0_bound ψ hW hV hθ hx
  let φ : CliffordAlgebra d.QW →ₗ[F] d.ambient := LinearMap.prod LinearMap.id
    (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)).toLinearMap
  let ι : ↥(d.lieTorus (d.torusOf x)) → ↥d.lieZero := fun X =>
    ⟨d.diagLie X, d.diagLie_mem_lieZero X.property.1⟩
  have hι : Continuous ι :=
    ((IsModuleTopology.continuous_of_linearMap φ).comp continuous_subtypeVal).subtype_mk _
  have hloc : ∀ Y : ↥(d.lieTorus (d.torusOf x)), ∃ V ∈ 𝓝 Y, ∃ B : ℝ, 0 ≤ B ∧
      ∀ X ∈ V, ‖d.gammaIntegrandLie ψ θ (d.torusOf x) (1 / 2) X‖ ≤ κ * B := by
    intro Y
    obtain ⟨U, hU, B, hB⟩ := bp_sqrt_weylDiscLie_mul_locallyBounded d ψ hθ (ι Y)
    refine ⟨ι ⁻¹' interior U, hι.continuousAt.preimage_mem_nhds (interior_mem_nhds.mpr hU),
      max B 0, le_max_right _ _, fun X hX => ?_⟩
    unfold gammaIntegrandLie
    split_ifs with hG
    · rw [sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one]
      exact hκ X hG _ (interior U) (isOpen_interior.mem_nhds hX) (max B 0) (le_max_right _ _)
        fun Z hZ hZr => (hB Z (interior_subset hZ) hZr).trans (le_max_left _ _)
    · rw [norm_zero]
      exact mul_nonneg hκ0 (le_max_right _ _)
  choose V hV B hB0 hVB using hloc
  obtain ⟨t, -, hcover⟩ := hK.elim_nhds_subcover V fun Y _ => hV Y
  refine ⟨κ * ∑ y ∈ t, B y, fun X => ?_⟩
  by_cases hXK : X ∈ K
  · obtain ⟨y, hy, hXy⟩ := Set.mem_iUnion₂.mp (hcover hXK)
    exact (hVB y X hXy).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => hB0 i) hy) hκ0)
  · rw [hK0 _ X hXK, norm_zero]
    exact mul_nonneg hκ0 (Finset.sum_nonneg fun i _ => hB0 i)

/-- **Thesis (12.1.16) on one torus, Lie-algebra case**: for a quasi-character `θ` on `𝔤⁰(F)` with
support compact modulo conjugation (neither `W` nor `V` a hyperbolic plane), `T = T_x`,
`x ∈ Γ(G,H)`, and `e > dim W`, `s^e ∫_{𝔱⁰(F)} D^G(X)^{1/2} c_{θ,O_X}(X) Δ(X)^{s−1/2} dX → 0` as
`s → 0⁺` (`tendsto_rpow_mul_torusIntegralLie_of_bound` with `exists_bound_gammaIntegrandLie` and
`exists_isCompact_gammaIntegrandLie_eq_zero`). -/
theorem tendsto_rpow_mul_torusIntegralLie (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {e : ℝ} (he : (d.m : ℝ) < e) {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ)
    (hsupp : d.HasCompactSupportModConjLie θ) :
    Tendsto (fun s : ℝ => ((s ^ e : ℝ) : ℂ) * d.torusIntegralLie ψ θ (d.torusOf x) s)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, hK, hK0⟩ := d.exists_isCompact_gammaIntegrandLie_eq_zero ψ hW hV hsupp hx
  obtain ⟨C, hC⟩ := d.exists_bound_gammaIntegrandLie ψ hW hV hθ hsupp hx
  exact d.tendsto_rpow_mul_torusIntegralLie_of_bound ψ he hx hK hC (hK0 (1 / 2))

/-- **Thesis (12.1.16) for `m^Lie_{geom,s}`**: for a quasi-character `θ` on `𝔤⁰(F)` with support
compact modulo conjugation (neither `W` nor `V` a hyperbolic plane) and `e > dim W`,
`s^e m^Lie_{geom,s}(θ) → 0` as `s → 0⁺` (`tendsto_rpow_mul_mGeomLieS_of_bound`). -/
theorem tendsto_rpow_mul_mGeomLieS (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {e : ℝ} (he : (d.m : ℝ) < e) (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ)
    (hsupp : d.HasCompactSupportModConjLie θ) :
    Tendsto (fun s : ℝ => ((s ^ e : ℝ) : ℂ) * d.mGeomLieS ψ θ s) (𝓝[>] 0) (𝓝 0) :=
  d.tendsto_rpow_mul_mGeomLieS_of_bound ψ he fun x hx => by
    obtain ⟨K, hK, hK0⟩ := d.exists_isCompact_gammaIntegrandLie_eq_zero ψ hW hV hsupp hx
    obtain ⟨C, hC⟩ := d.exists_bound_gammaIntegrandLie ψ hW hV hθ hsupp hx
    exact ⟨K, hK, C, hC, hK0 (1 / 2)⟩

/-! ## 7. Measurability and absolute convergence (Thesis (12.1.10)) -/

/-- **`𝔱⁰_♮(F)` is open in `𝔱⁰(F)`**, `T = T_x`, `x ∈ Γ(G,H)` (Lie form of `isOpen_torusNat`).
Near `X₀ ∈ 𝔱⁰_♮(F)`: `ker X ⊇ W'` for every `X ∈ 𝔱⁰`, so `ker X = W'` by upper semicontinuity of
the kernel dimension (`eventually_ker_eq_of_le`); likewise, among the `Y ∈ so(W)` killing `W'`,
those commuting with `X ∈ 𝔱⁰` contain those commuting with `X₀` (these lie in `𝔱⁰`, which is
abelian, `commute_of_mem_lieTorus_torusOf`), so the two sets agree near `X₀`. -/
theorem isOpen_isGammaEltLie {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    IsOpen {X : ↥(d.lieTorus (d.torusOf x)) | d.IsGammaEltLie (d.torusOf x) X} := by
  set T := d.torusOf x with hT
  rw [isOpen_iff_mem_nhds]
  intro X₀ hX₀
  have hval : Continuous fun X : ↥(d.lieTorus T) => (X : CliffordAlgebra d.QW) :=
    continuous_subtypeVal
  -- `ker X = W'` near `X₀`
  let f : ↥(d.lieTorus T) → (Fin d.m → F) →ₗ[F] (Fin d.m → F) := fun X => adV d.QW X
  have hfc : ∀ v, Continuous fun X => f X v := fun v =>
    (IsModuleTopology.continuous_of_linearMap ((LinearMap.applyₗ v) ∘ₗ adV d.QW)).comp hval
  have hE1 := eventually_ker_eq_of_le f hfc X₀ (Eventually.of_forall fun X v hv => by
    have hv' : v ∈ LinearMap.ker (adV d.QW (X₀ : CliffordAlgebra d.QW)) := hv
    rw [hX₀.2.1] at hv'
    exact LinearMap.mem_ker.mpr (X.property.2.2 v hv'))
  -- the commutant clause near `X₀`
  obtain ⟨M, hM⟩ : ∃ M : Submodule F (CliffordAlgebra d.QW), ∀ Y, Y ∈ M ↔
      Y ∈ soSub d.QW ∧ ∀ w ∈ commonFixed T, adV d.QW Y w = 0 :=
    ⟨(soSub d.QW).toSubmodule ⊓ ⨅ w : ↥(commonFixed T),
      LinearMap.ker ((LinearMap.applyₗ (w : Fin d.m → F)) ∘ₗ adV d.QW),
      fun Y => by simp [Submodule.mem_iInf]⟩
  let g : ↥(d.lieTorus T) → ↥M →ₗ[F] CliffordAlgebra d.QW := fun X =>
    (LinearMap.mulLeft F (X : CliffordAlgebra d.QW) -
      LinearMap.mulRight F (X : CliffordAlgebra d.QW)) ∘ₗ M.subtype
  have hgker : ∀ X (Y : ↥M), Y ∈ LinearMap.ker (g X) ↔
      (Y : CliffordAlgebra d.QW) * X = X * Y := fun X Y => by
    simp only [LinearMap.mem_ker, g, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Submodule.subtype_apply, sub_eq_zero]
    exact eq_comm
  have hgc : ∀ Y, Continuous fun X => g X Y := fun Y =>
    (hval.mul continuous_const).sub (continuous_const.mul hval)
  have hE2 := eventually_ker_eq_of_le g hgc X₀ (Eventually.of_forall fun X Y hY => by
    rw [hgker] at hY ⊢
    have hYT : (Y : CliffordAlgebra d.QW) ∈ d.lieTorus T :=
      hX₀.2.2 Y ((hM Y).mp Y.property).1 hY ((hM Y).mp Y.property).2
    exact (d.commute_of_mem_lieTorus_torusOf hx hYT X.property).eq)
  filter_upwards [hE1, hE2] with X h1 h2
  refine ⟨X.property, h1.trans hX₀.2.1, fun Y hY hYX hYk => ?_⟩
  have hYM : Y ∈ M := (hM Y).mpr ⟨hY, hYk⟩
  have hk : (⟨Y, hYM⟩ : ↥M) ∈ LinearMap.ker (g X) := (hgker X _).mpr hYX
  rw [h2] at hk
  exact hX₀.2.2 Y hY ((hgker X₀ _).mp hk) hYk

/-- `X ↦ (X, X)` is continuous on `𝔱⁰(F)`. -/
theorem continuous_diagLie_lieTorus (T : Subgroup ↥(GSpin d.QW)) :
    Continuous fun X : ↥(d.lieTorus T) => d.diagLie (X : CliffordAlgebra d.QW) :=
  (IsModuleTopology.continuous_of_linearMap (LinearMap.prod LinearMap.id
    (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)).toLinearMap)).comp
    continuous_subtypeVal

/-- **`D^G((X, X))` is continuous on `𝔱⁰_♮(F)`**, `T = T_x`, `x ∈ Γ(G,H)`: the elements `(X, X)`
commute, and their centralizer in `𝔤⁰` is `𝔤⁰_x` on `𝔱⁰_♮(F)`
(`centralizers_diagLie_eq_of_isGammaEltLie`), so `continuousAt_weylDiscLie_comp` applies (Lie form
of `continuousOn_weylDisc_torusNat`). -/
theorem continuousOn_weylDiscLie_isGammaEltLie {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    ContinuousOn (fun X : ↥(d.lieTorus (d.torusOf x)) =>
        weylDiscLie d.lieZero (d.diagLie (X : CliffordAlgebra d.QW)))
      {X | d.IsGammaEltLie (d.torusOf x) X} := by
  rw [(d.isOpen_isGammaEltLie hx).continuousOn_iff]
  intro X₀ hX₀
  refine continuousAt_weylDiscLie_comp d.lieZero (d.continuous_diagLie_lieTorus _)
    (fun X => d.diagLie_mem_lieZero X.property.1)
    (d.isSS_diagLie (d.isSS_of_mem_lieTorus_torusOf hx X₀.property))
    (fun X => d.commute_diagLie (d.commute_of_mem_lieTorus_torusOf hx X.property X₀.property)) ?_
  filter_upwards [(d.isOpen_isGammaEltLie hx).mem_nhds hX₀] with X hX W hW
  have key : ∀ Z : d.ambient, Commute W Z ↔ W ∈ lieCentralizer d.lieZero Z := fun Z =>
    ⟨fun h => mem_lieCentralizer.mpr ⟨hW, h.symm.eq⟩,
      fun h => (show Commute Z W from (mem_lieCentralizer.mp h).2).symm⟩
  rw [key, key, (d.centralizers_diagLie_eq_of_isGammaEltLie hx hX).2,
    (d.centralizers_diagLie_eq_of_isGammaEltLie hx hX₀).2]

/-- **Translation by a small central semisimple element preserves the germs**, Lie-algebra case:
for a quasi-character `θ` on `𝔤⁰(F)` (neither `W` nor `V` a hyperbolic plane) and `D₀ ∈ 𝔤⁰`
semisimple, there is a neighbourhood `N` of `0` such that for `Y ∈ N ∩ 𝔤⁰_{D₀}` semisimple and
central in `𝔤⁰_{D₀}`, and `D = D₀ + Y` with the same centralizers as `D₀`,
`c_{θ,O}(D) = c_{θ,O}(D₀)`. For `Z ∈ 𝔤⁰_D = 𝔤⁰_{D₀}` small and regular,
`θ(D + Z) = θ(D₀ + Y + Z) = ∑ c_O ĵ(O, Y + Z) = ∑ c_O ĵ(O, Z)` (`jHat_add_eq_of_nondegenerate`),
so a local expansion at `D₀` is one at `D` (Lie form of `exists_nhds_germ_eq_of_central`). -/
theorem exists_nhds_germLie0_eq_of_central (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) {D₀ : d.ambient} (hD₀ : D₀ ∈ d.lieZero)
    (hss : IsSS F D₀) :
    ∃ N ∈ 𝓝 (0 : d.ambient), ∀ Y ∈ N, Y ∈ lieCentralizer d.lieZero D₀ →
      (∀ W ∈ lieCentralizer d.lieZero D₀, Commute W Y) → IsSS F Y →
      ∀ {D : d.ambient}, D = D₀ + Y →
      ∀ (hG : lieGrpCentralizer d.G D = lieGrpCentralizer d.G D₀)
        (h𝔤 : lieCentralizer d.lieZero D = lieCentralizer d.lieZero D₀)
        (O : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)),
      d.germLie0 ψ θ D O = d.germLie0 ψ θ D₀ (nilOrbitCongr hG h𝔤 O) := by
  obtain ⟨c, hc⟩ := hθ.2 ⟨D₀, hD₀⟩ hss
  obtain ⟨hfin, ω, hω, hexp⟩ := id hc
  obtain ⟨ω₁, hω₁, hhalf⟩ := exists_nhds_zero_half hω
  have hnd := d.restrictForm_lieCentralizer_lieZero_nondegenerate hD₀ hss
  have hopen := d.isOpen_setOf_isRegularSS_lieCentralizer_lieZero hD₀ hss
  refine ⟨ω₁, hω₁, fun Y hYN hY hYc hYss D hDY hG h𝔤 O => ?_⟩
  subst hDY
  obtain ⟨hYl, hD₀Y⟩ := mem_lieCentralizer.mp hY
  have hD : D₀ + Y ∈ d.lieZero := d.lieZero.add_mem hD₀ hYl
  have hssD : IsSS F (D₀ + Y) := isSS_add_of_commute hD₀Y hss hYss
  set E := nilOrbitCongr hG h𝔤
  have hc' : HasGermExpansionLie d.G d.lieZero d.bilin ψ θ (D₀ + Y) (c ∘ E) := by
    refine ⟨hfin.preimage E.injective.injOn, ω₁, hω₁, fun Z hZ hZc hZr Z' hZ' => ?_⟩
    rw [h𝔤] at hZc hZr
    have hZYc : Z + Y ∈ lieCentralizer d.lieZero D₀ := (lieCentralizer d.lieZero D₀).add_mem hZc hY
    have hZYr : IsRegularSS (lieCentralizer d.lieZero D₀) (Z + Y) :=
      (isRegularSS_add_iff_of_central hYss hYc hZc).mpr hZr
    rw [hexp (Z + Y) (hhalf Z hZ Y hYN) hZYc hZYr Z' (by rw [hZ']; abel)]
    rw [← finsum_comp_equiv E.symm]
    refine finsum_congr fun O' => ?_
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [← jHat_nilOrbitCongr hG h𝔤 d.bilin ψ (E.symm O') Z]
    simp only [E, Equiv.apply_symm_apply]
    congr 1
    exact jHat_add_eq_of_nondegenerate (X := ⟨Z, hZc⟩) O' hnd ⟨Y, hY⟩
      (fun N hN => bilin_eq_zero_of_commute_of_isNilpotent d (hYc N N.property).symm hN)
      (fun Z => isRegularSS_add_iff_of_central hYss hYc Z.property) hopen subset_rfl hZr
  by_cases hO : O ∈ NilReg _ _
  · rw [d.germLie0_eq_of_hasGermExpansionLie ψ hW hV hD hssD hc' hO,
      d.germLie0_eq_of_hasGermExpansionLie ψ hW hV hD₀ hss hc
        ((nilOrbitCongr_mem_nilReg_iff hG h𝔤 O).mpr hO)]
    rfl
  · rw [d.germLie0_of_not_mem_nilReg ψ hO, d.germLie0_of_not_mem_nilReg ψ
      (fun h => hO ((nilOrbitCongr_mem_nilReg_iff hG h𝔤 O).mp h))]

/-- **The germ term is locally constant on `𝔱⁰_♮(F)`**, `T = T_x`, `x ∈ Γ(G,H)`, for a
quasi-character `θ` on `𝔤⁰(F)` (neither `W` nor `V` a hyperbolic plane): for `X, X₀ ∈ 𝔱⁰_♮(F)`
with `X` near `X₀`, `Y = (X − X₀, X − X₀)` is small, semisimple and central in
`𝔤⁰_{(X₀,X₀)} = 𝔤⁰_{(X,X)}`, and `O_X = O_{X₀}` (`orbitChoiceLie_heq_of_isGammaEltLie`), so
`exists_nhds_germLie0_eq_of_central` applies (Lie form of `continuousOn_germ_of_mem_QC`). -/
theorem continuousOn_germLie0_isGammaEltLie (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) {x : ↥(GSpin d.QW)}
    (hx : d.IsGammaElt x) :
    ContinuousOn (fun X : ↥(d.lieTorus (d.torusOf x)) =>
        d.germLie0 ψ θ (d.diagLie (X : CliffordAlgebra d.QW)) (d.orbitChoiceLie X))
      {X | d.IsGammaEltLie (d.torusOf x) X} := by
  rw [(d.isOpen_isGammaEltLie hx).continuousOn_iff]
  intro X₀ hX₀
  have hD₀ : d.diagLie (X₀ : CliffordAlgebra d.QW) ∈ d.lieZero := d.diagLie_mem_lieZero X₀.property.1
  obtain ⟨N, hN, hgerm⟩ := d.exists_nhds_germLie0_eq_of_central ψ hW hV hθ hD₀
    (d.isSS_diagLie (d.isSS_of_mem_lieTorus_torusOf hx X₀.property))
  have hY : Tendsto (fun X : ↥(d.lieTorus (d.torusOf x)) =>
      d.diagLie (X : CliffordAlgebra d.QW) - d.diagLie (X₀ : CliffordAlgebra d.QW)) (𝓝 X₀)
      (𝓝 0) := by
    have hc : Continuous fun X : ↥(d.lieTorus (d.torusOf x)) =>
        d.diagLie (X : CliffordAlgebra d.QW) - d.diagLie (X₀ : CliffordAlgebra d.QW) :=
      (d.continuous_diagLie_lieTorus _).sub continuous_const
    exact hc.tendsto' X₀ 0 (sub_self _)
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [(d.isOpen_isGammaEltLie hx).mem_nhds hX₀, hY.eventually hN] with X hX hXN
  have hX' : d.IsGammaEltLie (d.torusOf x) X := hX
  obtain ⟨hG, h𝔤⟩ := d.centralizers_diagLie_eq_of_isGammaEltLie hx hX'
  obtain ⟨hG₀, h𝔤₀⟩ := d.centralizers_diagLie_eq_of_isGammaEltLie hx hX₀
  have hsub : d.diagLie (X : CliffordAlgebra d.QW) - d.diagLie (X₀ : CliffordAlgebra d.QW) =
      d.diagLie ((X : CliffordAlgebra d.QW) - X₀) := (d.diagLie_sub _ _).symm
  have hcomm : Commute (d.diagLie (X : CliffordAlgebra d.QW))
      (d.diagLie (X₀ : CliffordAlgebra d.QW)) :=
    d.commute_diagLie (d.commute_of_mem_lieTorus_torusOf hx X.property X₀.property)
  have hYc : d.diagLie (X : CliffordAlgebra d.QW) - d.diagLie (X₀ : CliffordAlgebra d.QW) ∈
      lieCentralizer d.lieZero (d.diagLie (X₀ : CliffordAlgebra d.QW)) :=
    mem_lieCentralizer.mpr ⟨d.lieZero.sub_mem (d.diagLie_mem_lieZero X.property.1) hD₀,
      (hcomm.symm.sub_right (Commute.refl _)).eq⟩
  have hcen : ∀ W ∈ lieCentralizer d.lieZero (d.diagLie (X₀ : CliffordAlgebra d.QW)),
      Commute W (d.diagLie (X : CliffordAlgebra d.QW) -
        d.diagLie (X₀ : CliffordAlgebra d.QW)) := fun W hW => by
    have h1 : Commute (d.diagLie (X₀ : CliffordAlgebra d.QW)) W := (mem_lieCentralizer.mp hW).2
    have hW' : W ∈ lieCentralizer d.lieZero (d.diagLie (X : CliffordAlgebra d.QW)) := by
      rw [h𝔤, ← h𝔤₀]; exact hW
    have h2 : Commute (d.diagLie (X : CliffordAlgebra d.QW)) W := (mem_lieCentralizer.mp hW').2
    exact h2.symm.sub_right h1.symm
  have hYss : IsSS F (d.diagLie (X : CliffordAlgebra d.QW) -
      d.diagLie (X₀ : CliffordAlgebra d.QW)) := by
    rw [hsub]
    exact d.isSS_diagLie (d.isSS_of_mem_lieTorus_torusOf hx
      (Submodule.sub_mem _ X.property X₀.property))
  have h := hgerm _ hXN hYc hcen hYss (D := d.diagLie (X : CliffordAlgebra d.QW)) (by abel)
    (hG.trans hG₀.symm) (h𝔤.trans h𝔤₀.symm) (d.orbitChoiceLie X)
  rw [h]
  congr 1
  exact eq_of_heq ((heq_nilOrbitCongr d _ _ _).trans
    (d.orbitChoiceLie_heq_of_isGammaEltLie hx hX' hX₀))

/-- **The integrand of `m^Lie_{geom,s}` is a.e.-strongly measurable on `𝔱⁰(F)`**, `T = T_x`,
`x ∈ Γ(G,H)`, for a quasi-character `θ` on `𝔤⁰(F)` (neither `W` nor `V` a hyperbolic plane). At
`s = 1/2` it is the extension by `0` of a function continuous on the open set `𝔱⁰_♮(F)`
(`isOpen_isGammaEltLie`, `continuousOn_weylDiscLie_isGammaEltLie`,
`continuousOn_germLie0_isGammaEltLie`); in general it is that function times
`|det(ad X|_{W''_x})|_F^{s−1/2}` (`gammaIntegrandLie_eq_mul`), a continuous function to a power. -/
theorem aestronglyMeasurable_gammaIntegrandLie (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) {x : ↥(GSpin d.QW)}
    (hx : d.IsGammaElt x) (s : ℝ) :
    AEStronglyMeasurable (fun X : ↥(d.lieTorus (d.torusOf x)) =>
      d.gammaIntegrandLie ψ θ (d.torusOf x) s X) (d.measLieTorus (d.torusOf x)) := by
  classical
  set U := {X : ↥(d.lieTorus (d.torusOf x)) | d.IsGammaEltLie (d.torusOf x) X}
  have hU : IsOpen U := d.isOpen_isGammaEltLie hx
  have h12 : AEStronglyMeasurable (fun X : ↥(d.lieTorus (d.torusOf x)) =>
      d.gammaIntegrandLie ψ θ (d.torusOf x) (1 / 2) X) (d.measLieTorus (d.torusOf x)) := by
    have hind : (fun X : ↥(d.lieTorus (d.torusOf x)) =>
        d.gammaIntegrandLie ψ θ (d.torusOf x) (1 / 2) X) = U.indicator (fun X =>
          (Real.sqrt (weylDiscLie d.lieZero (d.diagLie (X : CliffordAlgebra d.QW))) : ℂ) *
            d.germLie0 ψ θ (d.diagLie (X : CliffordAlgebra d.QW)) (d.orbitChoiceLie X)) := by
      funext X
      by_cases hX : X ∈ U
      · have hX' : d.IsGammaEltLie (d.torusOf x) X := hX
        rw [Set.indicator_of_mem hX]
        simp only [gammaIntegrandLie, hX', ↓reduceIte, sub_self, Real.rpow_zero,
          Complex.ofReal_one, mul_one]
      · have hX' : ¬ d.IsGammaEltLie (d.torusOf x) X := hX
        rw [Set.indicator_of_notMem hX]
        simp only [gammaIntegrandLie, hX', ↓reduceIte]
    rw [hind, aestronglyMeasurable_indicator_iff hU.measurableSet]
    exact ((Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn
      (d.continuousOn_weylDiscLie_isGammaEltLie hx))).mul
      (d.continuousOn_germLie0_isGammaEltLie ψ hW hV hθ hx)).aestronglyMeasurable
      hU.measurableSet
  -- the factor `|det(ad X|_{W''_x})|_F^{s−1/2}`
  set K := movedSub x ⊓ LinearMap.ker ((specP d.QW (1 : ↥(GSpin d.QW)) :
    (Fin d.m → F) →ₗ[F] (Fin d.m → F)) - 1)
  have hdet : Continuous fun X : ↥(d.lieTorus (d.torusOf x)) =>
      LinearMap.det ((adV d.QW (X : CliffordAlgebra d.QW)).restrict
        (d.adV_mapsTo_movedSub_inf_ker (d.torusOf x).one_mem X)) :=
    continuous_det_restrict_of_continuous (K := F) LinearMap.id Function.injective_id
      (fun X : ↥(d.lieTorus (d.torusOf x)) => adV d.QW (X : CliffordAlgebra d.QW))
      (fun v => (IsModuleTopology.continuous_of_linearMap
        ((LinearMap.applyₗ v) ∘ₗ adV d.QW)).comp continuous_subtypeVal) K
      (fun X => d.adV_mapsTo_movedSub_inf_ker (d.torusOf x).one_mem X)
  have hfac : AEStronglyMeasurable (fun X : ↥(d.lieTorus (d.torusOf x)) =>
      ((absF (LinearMap.det ((adV d.QW (X : CliffordAlgebra d.QW)).restrict
        (d.adV_mapsTo_movedSub_inf_ker (d.torusOf x).one_mem X))) ^ (s - 1 / 2) : ℝ) : ℂ))
      (d.measLieTorus (d.torusOf x)) :=
    (Complex.measurable_ofReal.comp
      ((continuous_absF.comp hdet).measurable.pow_const _)).aestronglyMeasurable
  exact (h12.mul hfac).congr (Eventually.of_forall fun X =>
    (d.gammaIntegrandLie_eq_mul ψ hx θ s X).symm)

/-- **Absolute convergence of `m^Lie_{geom,s}` torus by torus** (Thesis Prop 12.1.1(i), proof,
(12.1.10); BP Astérisque 418, (11.2.14), p. 244): for a quasi-character `θ` on `𝔤⁰(F)` with support
compact modulo conjugation (neither `W` nor `V` a hyperbolic plane), `T = T_x`, `x ∈ Γ(G,H)` and
`s > 0`, `X ↦ D^G(X)^{1/2} c_{θ,O_X}(X) Δ(X)^{s−1/2}` is integrable on `𝔱⁰(F)`
(`integrable_gammaIntegrandLie_of_bound` with `aestronglyMeasurable_gammaIntegrandLie`,
`exists_bound_gammaIntegrandLie` and `exists_isCompact_gammaIntegrandLie_eq_zero`). -/
theorem integrable_gammaIntegrandLie (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (hsupp : d.HasCompactSupportModConjLie θ)
    {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) {s : ℝ} (hs : 0 < s) :
    Integrable (fun X : ↥(d.lieTorus (d.torusOf x)) =>
      d.gammaIntegrandLie ψ θ (d.torusOf x) s X) (d.measLieTorus (d.torusOf x)) := by
  obtain ⟨K, hK, hK0⟩ := d.exists_isCompact_gammaIntegrandLie_eq_zero ψ hW hV hsupp hx
  obtain ⟨C, hC⟩ := d.exists_bound_gammaIntegrandLie ψ hW hV hθ hsupp hx
  exact d.integrable_gammaIntegrandLie_of_bound ψ hx hK
    (d.aestronglyMeasurable_gammaIntegrandLie ψ hW hV hθ hx (1 / 2)) hC (hK0 (1 / 2)) hs

end GGPData

namespace GGPData

variable (d : GGPData F) (ψ : NontrivialAddChar F)

/-! ## Linearity of the torus integrals and of `m^Lie_{geom,s}`, `s > 0` -/

/-- `integrable_gammaIntegrandLie` for a torus `T ∈ Γ^Lie(G,H)` given as an element of
`GammaTorus`: for `θ` a quasi-character on `𝔤⁰(F)` with support compact modulo conjugation and
`s > 0`, `X ↦ D^G(X)^{1/2} c_{θ,O_X}(X) Δ(X)^{s−1/2}` is integrable on `𝔱⁰(F)`. -/
theorem integrable_gammaIntegrandLie_of_gammaTorus (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {θ : ↥d.lieZero → ℂ}
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (hc : d.HasCompactSupportModConjLie θ)
    (T : d.GammaTorus) {s : ℝ} (hs : 0 < s) :
    Integrable (fun X : ↥(d.lieTorus T.1) => d.gammaIntegrandLie ψ θ T.1 s X)
      (d.measLieTorus T.1) := by
  obtain ⟨T, x, hx, rfl⟩ := T
  exact d.integrable_gammaIntegrandLie ψ hW hV hθ hc hx hs

/-- `∫_{𝔱⁰} D^{1/2} c_{θ,O_X} Δ^{s−1/2}` is additive on quasi-characters with support compact
modulo conjugation, `s > 0` (`integrable_gammaIntegrandLie`). -/
theorem torusIntegralLie_add (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {θ₁ θ₂ : ↥d.lieZero → ℂ} (h₁ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₁)
    (h₂ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₂)
    (hc₁ : d.HasCompactSupportModConjLie θ₁) (hc₂ : d.HasCompactSupportModConjLie θ₂)
    (T : d.GammaTorus) {s : ℝ} (hs : 0 < s) :
    d.torusIntegralLie ψ (θ₁ + θ₂) T.1 s =
      d.torusIntegralLie ψ θ₁ T.1 s + d.torusIntegralLie ψ θ₂ T.1 s := by
  unfold torusIntegralLie
  simp_rw [d.gammaIntegrandLie_add ψ hW hV h₁ h₂ T s]
  exact integral_add (d.integrable_gammaIntegrandLie_of_gammaTorus ψ hW hV h₁ hc₁ T hs)
    (d.integrable_gammaIntegrandLie_of_gammaTorus ψ hW hV h₂ hc₂ T hs)

/-- `∫_{𝔱⁰} D^{1/2} c_{θ,O_X} Δ^{s−1/2}` is additive on quasi-characters with support compact
modulo conjugation, `s > 0`: differences. -/
theorem torusIntegralLie_sub (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {θ₁ θ₂ : ↥d.lieZero → ℂ} (h₁ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₁)
    (h₂ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₂)
    (hc₁ : d.HasCompactSupportModConjLie θ₁) (hc₂ : d.HasCompactSupportModConjLie θ₂)
    (T : d.GammaTorus) {s : ℝ} (hs : 0 < s) :
    d.torusIntegralLie ψ (θ₁ - θ₂) T.1 s =
      d.torusIntegralLie ψ θ₁ T.1 s - d.torusIntegralLie ψ θ₂ T.1 s := by
  have : θ₁ - θ₂ = θ₁ + fun Z => (-1 : ℂ) * θ₂ Z := funext fun Z => by simp [sub_eq_add_neg]
  rw [this, d.torusIntegralLie_add ψ hW hV h₁ (h₂.const_mul _) hc₁ (hc₂.const_mul d _) T hs,
    d.torusIntegralLie_const_mul ψ hW hV h₂ _ T s]
  ring

/-- `m^Lie_{geom,s}` is additive on quasi-characters with support compact modulo conjugation,
`s > 0`: differences. -/
theorem mGeomLieS_sub (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {θ₁ θ₂ : ↥d.lieZero → ℂ} (h₁ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₁)
    (h₂ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₂)
    (hc₁ : d.HasCompactSupportModConjLie θ₁) (hc₂ : d.HasCompactSupportModConjLie θ₂)
    {s : ℝ} (hs : 0 < s) :
    d.mGeomLieS ψ (θ₁ - θ₂) s = d.mGeomLieS ψ θ₁ s - d.mGeomLieS ψ θ₂ s := by
  have : Finite (GammaClass d) := finite_gammaClass d
  have := Fintype.ofFinite (GammaClass d)
  simp only [mGeomLieS, tsum_fintype, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.sum_congr rfl fun c _ => by
    rw [d.torusIntegralLie_sub ψ hW hV h₁ h₂ hc₁ hc₂ (Quot.out c) hs]

/-- `m^Lie_{geom,s}` is additive on quasi-characters with support compact modulo conjugation,
`s > 0`. -/
theorem mGeomLieS_add (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {θ₁ θ₂ : ↥d.lieZero → ℂ} (h₁ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₁)
    (h₂ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₂)
    (hc₁ : d.HasCompactSupportModConjLie θ₁) (hc₂ : d.HasCompactSupportModConjLie θ₂)
    {s : ℝ} (hs : 0 < s) :
    d.mGeomLieS ψ (θ₁ + θ₂) s = d.mGeomLieS ψ θ₁ s + d.mGeomLieS ψ θ₂ s := by
  have : Finite (GammaClass d) := finite_gammaClass d
  have := Fintype.ofFinite (GammaClass d)
  simp only [mGeomLieS, tsum_fintype, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun c _ => by
    rw [d.torusIntegralLie_add ψ hW hV h₁ h₂ hc₁ hc₂ (Quot.out c) hs]

end GGPData

end GSpinGGP
