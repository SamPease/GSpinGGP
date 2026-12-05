/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GermBoundTorus
import GSpinGGP.TraceFormula.LieQCScale
import GSpinGGP.TraceFormula.CThetaTransport
import GSpinGGP.TraceFormula.OrbitSpecUnique
import GSpinGGP.Foundations.WeylDiscLieRay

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
-/

noncomputable section

open Topology Filter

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

end GGPData

end GSpinGGP
