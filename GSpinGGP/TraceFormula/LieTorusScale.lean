/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CharpolyScale
import GSpinGGP.Foundations.TorusIntegrability
import GSpinGGP.TraceFormula.LieQCScale
import GSpinGGP.TraceFormula.CThetaTransport

/-!
# Scaling `X ↦ λX` in the Lie torus integrals (Thesis §12.1; BP §11.2)

The ingredients of the change of variables `X ↦ λX` in
`∫_{𝔱⁰(F)} D^G(X)^{1/2} c_{θ,O_X}(X) Δ(X)^{s−1/2} dX` (`torusIntegralLie`):

* `weylDiscLie_smul`: `D(cX) = |c|^{dim 𝔤 − k} D(X)`, `k` the trailing degree of the
  characteristic polynomial of `ad X` on `𝔤` (`k = dim 𝔤_X` for `X` semisimple);
* `deltaLie_smul`: `Δ(cX) = |c|^{dim W''_X} Δ(X)`, `W''_X` the image of `X` on `W`;
* `isGammaEltLie_smul_iff`, `diagLie_smul`, `orbitChoiceLie_smul`: `𝔱⁰_♮`, the diagonal embedding
  and the orbit `O_X` are compatible with `X ↦ cX`;
* `gammaIntegrandLie_lieScale_sq`: the integrand of `M_{t²}θ` at `t²X` is an explicit power of
  `|t|` times the integrand of `θ` at `X`;
* `torusIntegralLie_lieScale_sq`: the torus integral of `M_{t²}θ` is
  `|t|^{2 dim 𝔱⁰ + 2r(s − 1/2)}` times that of `θ`, `r = dim W''_X`, given the identity
  `(dim 𝔤⁰ − dim 𝔤⁰_X) + dim O_X = δ(G)` at the `X ∈ 𝔱⁰_♮` with `O_X` regular.
-/

noncomputable section

open MeasureTheory Filter Topology Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. The Weyl discriminant and `Δ` under scaling -/

section General

variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A]
  [IsModuleTopology F A]

/-- `ad X = L_X − R_X` preserves `𝔤` (true for `X ∈ 𝔤`), the condition under which
`weylDiscLie 𝔤 X` is the discriminant of `ad X` on `𝔤` (BP Astérisque 418, §1.2, p. 12). -/
abbrev AdPreserves (𝔤 : LieSubalgebra F A) (X : A) : Prop :=
  ∀ Y ∈ 𝔤.toSubmodule, (LinearMap.mulLeft F X - LinearMap.mulRight F X) Y ∈ 𝔤.toSubmodule

theorem mulLeft_sub_mulRight_smul (c : F) (X : A) :
    LinearMap.mulLeft F (c • X) - LinearMap.mulRight F (c • X) =
      c • (LinearMap.mulLeft F X - LinearMap.mulRight F X) := by
  ext Y
  simp [smul_sub]

theorem AdPreserves.smul {𝔤 : LieSubalgebra F A} {X : A} (h : AdPreserves 𝔤 X) (c : F) :
    AdPreserves 𝔤 (c • X) := fun Y hY => by
  rw [mulLeft_sub_mulRight_smul, LinearMap.smul_apply]
  exact 𝔤.toSubmodule.smul_mem c (h Y hY)

open Classical in
/-- The exponent `dim 𝔤 − k` of `D(cX) = |c|^{dim 𝔤 − k} D(X)` (`D^G` as in BP Astérisque 418,
§1.2, p. 12), `k` the trailing degree of the characteristic polynomial of `ad X` on `𝔤`
(`k = dim 𝔤_X` for `X ∈ 𝔤` semisimple); `0` if `ad X` does not preserve `𝔤` (then `D(X) = 0`). -/
def weylDiscLieExp (𝔤 : LieSubalgebra F A) (X : A) : ℕ :=
  if h : AdPreserves 𝔤 X then finrank F ↥𝔤.toSubmodule -
    (LinearMap.charpoly ((LinearMap.mulLeft F X - LinearMap.mulRight F X).restrict h)
      ).natTrailingDegree
  else 0

/-- Sanity check: `weylDiscLieExp 𝔤 0 = 0` (`ad 0 = 0` has characteristic polynomial
`T^{dim 𝔤}`). -/
theorem weylDiscLieExp_zero (𝔤 : LieSubalgebra F A) : weylDiscLieExp 𝔤 (0 : A) = 0 := by
  classical
  have h : AdPreserves 𝔤 (0 : A) := fun Y hY => by simp
  have h0 : (LinearMap.mulLeft F (0 : A) - LinearMap.mulRight F (0 : A)).restrict h = 0 := by
    ext Y
    simp
  rw [weylDiscLieExp, dite_eq_left_of_eq_true (eq_true h), h0, LinearMap.charpoly_zero,
    Polynomial.natTrailingDegree_X_pow, Nat.sub_self]

/-- **`D(cX) = |c|^{dim 𝔤 − k} D(X)`** for `c ≠ 0` (BP §1.2, p. 12, definition of `D^G`),
`dim 𝔤 − k = weylDiscLieExp 𝔤 X`. -/
theorem weylDiscLie_smul (𝔤 : LieSubalgebra F A) {c : F} (hc : c ≠ 0) (X : A) :
    weylDiscLie 𝔤 (c • X) = absF c ^ weylDiscLieExp 𝔤 X * weylDiscLie 𝔤 X := by
  classical
  by_cases h : AdPreserves 𝔤 X
  · have h' := h.smul c
    have hr : (LinearMap.mulLeft F (c • X) - LinearMap.mulRight F (c • X)).restrict h' =
        c • (LinearMap.mulLeft F X - LinearMap.mulRight F X).restrict h := by
      ext Y
      simp only [LinearMap.coe_restrict_apply, LinearMap.smul_apply, SetLike.val_smul,
        mulLeft_sub_mulRight_smul]
    rw [weylDiscLie, dite_eq_left_of_eq_true (eq_true h'), weylDiscLie,
      dite_eq_left_of_eq_true (eq_true h), hr, LinearMap.trailingCoeff_charpoly_smul _ hc,
      absF_mul, absF_pow, weylDiscLieExp, dite_eq_left_of_eq_true (eq_true h)]
  · have h' : ¬ AdPreserves 𝔤 (c • X) := fun h' => h (by
      simpa [smul_smul, inv_mul_cancel₀ hc] using h'.smul c⁻¹)
    have e1 : weylDiscLie 𝔤 X = 0 := dite_eq_right_iff.mpr fun h'' => absurd h'' h
    have e2 : weylDiscLie 𝔤 (c • X) = 0 := dite_eq_right_iff.mpr fun h'' => absurd h'' h'
    rw [e1, e2, mul_zero]

/-- Transport of `nilOrbitCongr` along a chain of equalities. -/
theorem nilOrbitCongr_trans {G G' G'' : Subgroup Aˣ} {𝔤 𝔤' 𝔤'' : LieSubalgebra F A}
    (hG : G = G') (h𝔤 : 𝔤 = 𝔤') (hG' : G' = G'') (h𝔤' : 𝔤' = 𝔤'') (O : NilOrbit G 𝔤) :
    nilOrbitCongr hG' h𝔤' (nilOrbitCongr hG h𝔤 O) =
      nilOrbitCongr (hG.trans hG') (h𝔤.trans h𝔤') O := by
  subst hG h𝔤 hG' h𝔤'
  rfl

theorem nilOrbitCongr_refl {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} (hG : G = G) (h𝔤 : 𝔤 = 𝔤)
    (O : NilOrbit G 𝔤) : nilOrbitCongr hG h𝔤 O = O :=
  rfl

open Classical in
/-- A choice of a regular nilpotent orbit containing an element with a property `P`
(`orbitChoiceLie` is of this form) is compatible with `nilOrbitCongr`. -/
theorem dite_nilReg_choice_congr {G G' : Subgroup Aˣ} {𝔤 𝔤' : LieSubalgebra F A} (hG : G = G')
    (h𝔤 : 𝔤 = 𝔤') (P : A → Prop) :
    (if h : ∃ O ∈ NilReg G' 𝔤', ∃ Y ∈ nilOrbitSet O, P (Y : A) then h.choose
      else Quotient.mk (nilSetoid _ _) ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩) =
      nilOrbitCongr hG h𝔤
        (if h : ∃ O ∈ NilReg G 𝔤, ∃ Y ∈ nilOrbitSet O, P (Y : A) then h.choose
          else Quotient.mk (nilSetoid _ _) ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩) := by
  subst hG h𝔤
  rfl

end General

namespace GGPData

variable (d : GGPData F) (ψ : NontrivialAddChar F)

/-- **`Δ(cX) = |c|^{dim W''_X} Δ(X)`** for `c ≠ 0`, `W''_X` the image of `X` on `W` (Thesis
(6.5.9), Lie version; Waldspurger 2010 §7.9): `cX` has the same image as `X`. -/
theorem deltaLie_smul {c : F} (hc : c ≠ 0) (X : CliffordAlgebra d.QW) :
    d.deltaLie (c • X) =
      absF c ^ finrank F ↥(LinearMap.range (adV d.QW X)) * d.deltaLie X := by
  have hf : adV d.QW (c • X) = c • adV d.QW X := map_smul _ _ _
  have hR : LinearMap.range (adV d.QW (c • X)) = LinearMap.range (adV d.QW X) := by
    rw [hf, LinearMap.range_smul _ _ hc]
  have hp : ∀ v ∈ LinearMap.range (adV d.QW X), adV d.QW (c • X) v ∈
      LinearMap.range (adV d.QW X) := fun v _ => hR ▸ LinearMap.mem_range_self _ v
  have hX : ∀ v ∈ LinearMap.range (adV d.QW X), adV d.QW X v ∈
      LinearMap.range (adV d.QW X) := fun v _ => LinearMap.mem_range_self _ v
  have hr : (adV d.QW (c • X)).restrict hp = c • (adV d.QW X).restrict hX := by
    ext v
    simp only [LinearMap.coe_restrict_apply, LinearMap.smul_apply, SetLike.val_smul, hf]
  rw [deltaLie]
  erw [IsomCent.det_restrict_congr (adV d.QW (c • X)) hR _ hp]
  rw [hr, LinearMap.det_smul, absF_mul, absF_pow, deltaLie]

/-- `(cX, cX)` is `c (X, X)`. -/
theorem diagLie_smul (c : F) (X : CliffordAlgebra d.QW) :
    d.diagLie (c • X) = c • d.diagLie X := by
  simp [diagLie, map_smul]

/-- `(X − X', X − X')` is `(X, X) − (X', X')`. -/
theorem diagLie_sub (X X' : CliffordAlgebra d.QW) :
    d.diagLie (X - X') = d.diagLie X - d.diagLie X' := by
  simp [diagLie, map_sub]

/-- `X ↦ (X, X)` preserves commutation. -/
theorem commute_diagLie {X X' : CliffordAlgebra d.QW} (h : Commute X X') :
    Commute (d.diagLie X) (d.diagLie X') := by
  change d.diagLie X * d.diagLie X' = d.diagLie X' * d.diagLie X
  simp only [diagLie, Prod.mk_mul_mk, ← map_mul, h.eq]

theorem ker_adV_smul {c : F} (hc : c ≠ 0) (X : CliffordAlgebra d.QW) :
    LinearMap.ker (adV d.QW (c • X)) = LinearMap.ker (adV d.QW X) := by
  rw [map_smul, LinearMap.ker_smul _ _ hc]

/-- **`𝔱⁰_♮` is stable under `X ↦ cX`**, `c ≠ 0`. -/
theorem isGammaEltLie_smul_iff (T : Subgroup ↥(GSpin d.QW)) {c : F} (hc : c ≠ 0)
    (X : CliffordAlgebra d.QW) : d.IsGammaEltLie T (c • X) ↔ d.IsGammaEltLie T X := by
  unfold IsGammaEltLie
  rw [Submodule.smul_mem_iff _ hc, d.ker_adV_smul hc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun Y => imp_congr_right fun _ => imp_congr_left ?_
  simp only [mul_smul_comm, smul_mul_assoc, smul_right_inj hc]

theorem lieGrpCentralizer_diagLie_smul {c : F} (hc : c ≠ 0) (X : CliffordAlgebra d.QW) :
    lieGrpCentralizer d.G (d.diagLie X) = lieGrpCentralizer d.G (d.diagLie (c • X)) := by
  rw [d.diagLie_smul, lieGrpCentralizer_smul d.G hc]

theorem lieCentralizer_diagLie_smul {c : F} (hc : c ≠ 0) (X : CliffordAlgebra d.QW) :
    lieCentralizer d.lieZero (d.diagLie X) = lieCentralizer d.lieZero (d.diagLie (c • X)) := by
  rw [d.diagLie_smul, lieCentralizer_smul hc]

/-- **The orbit `O_{cX}` is `O_X`** (read in `𝔤⁰_{cX} = 𝔤⁰_X`), `c ≠ 0`: the recipe only
involves `ker X = ker cX` and the centralizers. -/
theorem orbitChoiceLie_smul {c : F} (hc : c ≠ 0) (X : CliffordAlgebra d.QW) :
    d.orbitChoiceLie (c • X) = nilOrbitCongr (d.lieGrpCentralizer_diagLie_smul hc X)
      (d.lieCentralizer_diagLie_smul hc X) (d.orbitChoiceLie X) := by
  unfold orbitChoiceLie
  rw [d.ker_adV_smul hc]
  exact dite_nilReg_choice_congr _ _ _

/-- `germLie0_lieScale_sq` at a point `D₁` equal to `t² D`. -/
theorem germLie0_lieScale_sq_of_eq (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV) {t : F}
    (ht : t ≠ 0) {θ : ↥d.lieZero → ℂ} {D D₁ : d.ambient} (hD : D ∈ d.lieZero) (hss : IsSS F D)
    (hex : ∃ e, HasGermExpansionLie d.G d.lieZero d.bilin ψ θ D e) (h : D₁ = (t ^ 2) • D)
    (O : NilOrbit (lieGrpCentralizer d.G D₁) (lieCentralizer d.lieZero D₁)) :
    d.germLie0 ψ (GSpinGGP.lieScale (t ^ 2) θ) D₁ O =
      ((absF (t ^ 2) ^ (-(lieDelta d.lieZero : ℝ) / 2) : ℝ) : ℂ) *
        (((absF t ^ nilOrbitDim O : ℝ) : ℂ) *
          d.germLie0 ψ θ D (nilOrbitCongr
            (h ▸ lieGrpCentralizer_smul d.G (pow_ne_zero 2 ht) D)
            (h ▸ lieCentralizer_smul (pow_ne_zero 2 ht) D) O)) := by
  subst h
  exact d.germLie0_lieScale_sq ψ hW hV ht hD hss hex O

/-- **The integrand of `M_{t²}θ` at `t²X`** (Thesis §12.1, proof of (12.1.15);
BP Astérisque 418, §11.2, proof of (11.2.19)): for `θ` a quasi-character on `𝔤⁰` and `X ∈ 𝔱⁰`,
`D(t²X)^{1/2} c_{M_{t²}θ, O_{t²X}}(t²X) Δ(t²X)^{s−1/2}` is
`|t²|^{(dim 𝔤⁰ − k_X)/2} |t²|^{−δ(G)/2} |t|^{dim O_X} |t²|^{r_X (s − 1/2)}` times
`D(X)^{1/2} c_{θ, O_X}(X) Δ(X)^{s−1/2}`, with `dim 𝔤⁰ − k_X = weylDiscLieExp 𝔤⁰ X` and
`r_X = dim W''_X` (`weylDiscLie_smul`, `germLie0_lieScale_sq`, `deltaLie_smul`). -/
theorem gammaIntegrandLie_lieScale_sq (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (T : d.GammaTorus) {t : F} (ht : t ≠ 0) {θ : ↥d.lieZero → ℂ}
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (s : ℝ) (X : CliffordAlgebra d.QW) :
    d.gammaIntegrandLie ψ (GSpinGGP.lieScale (t ^ 2) θ) T.1 s ((t ^ 2) • X) =
      ((Real.sqrt (absF (t ^ 2) ^ weylDiscLieExp d.lieZero (d.diagLie X)) *
          absF (t ^ 2) ^ (-(lieDelta d.lieZero : ℝ) / 2) *
          absF t ^ nilOrbitDim (d.orbitChoiceLie X) *
          (absF (t ^ 2) ^ finrank F ↥(LinearMap.range (adV d.QW X))) ^ (s - 1 / 2) : ℝ) : ℂ) *
        d.gammaIntegrandLie ψ θ T.1 s X := by
  have hc : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  unfold gammaIntegrandLie
  by_cases hX : d.IsGammaEltLie T.1 X
  · have hX' : d.IsGammaEltLie T.1 ((t ^ 2) • X) := (d.isGammaEltLie_smul_iff T.1 hc X).mpr hX
    simp only [hX', hX, ↓reduceIte]
    have hD := d.diagLie_mem_lieZero hX.1.1
    have hss := d.isSS_diagLie (d.isSS_of_isGammaEltLie T hX)
    have hex := hθ.2 ⟨_, hD⟩ hss
    rw [d.germLie0_lieScale_sq_of_eq ψ hW hV ht hD hss hex (d.diagLie_smul _ X),
      d.orbitChoiceLie_smul hc, nilOrbitCongr_trans, nilOrbitCongr_refl, nilOrbitDim_nilOrbitCongr,
      d.diagLie_smul, weylDiscLie_smul _ hc, Real.sqrt_mul (pow_nonneg (absF_nonneg _) _),
      d.deltaLie_smul hc,
      Real.mul_rpow (x := absF (t ^ 2) ^ _) (y := d.deltaLie X) (pow_nonneg (absF_nonneg _) _)
        (absF_nonneg _)]
    push_cast
    ring
  · have hX' : ¬ d.IsGammaEltLie T.1 ((t ^ 2) • X) := fun h =>
      hX ((d.isGammaEltLie_smul_iff T.1 hc X).mp h)
    simp only [hX', hX, ↓reduceIte, mul_zero]

/-- **Change of variables `X ↦ cX` in `∫_{𝔱⁰(F)}`**: if the integrand of `θ'` at `cX` is `κ` times
the integrand of `θ` at `X` on `𝔱⁰(F)`, then the torus integral of `θ'` is `|c|^{dim 𝔱⁰} κ` times
that of `θ` (`measLieTorus` is a Haar measure, or `0`; `integral_comp_smul_absF`). -/
theorem torusIntegralLie_of_smul (T : Subgroup ↥(GSpin d.QW)) {c : F} (hc : c ≠ 0)
    {θ θ' : ↥d.lieZero → ℂ} {s : ℝ} (κ : ℂ)
    (h : ∀ X : ↥(d.lieTorus T),
      d.gammaIntegrandLie ψ θ' T s (c • (X : CliffordAlgebra d.QW)) =
        κ * d.gammaIntegrandLie ψ θ T s X) :
    d.torusIntegralLie ψ θ' T s =
      ((absF c ^ finrank F ↥(d.lieTorus T) : ℝ) : ℂ) * κ * d.torusIntegralLie ψ θ T s := by
  classical
  unfold torusIntegralLie measLieTorus
  by_cases hμ : ∃ μ, d.IsExpCompatT T μ
  · rw [dite_eq_left_of_eq_true (eq_true hμ)]
    have : hμ.choose.IsAddHaarMeasure := hμ.choose_spec.1
    have : IsModuleTopology F ↥(d.lieTorus T) := submodule_isModuleTopology _
    have key := integral_comp_smul_absF hμ.choose hc
      (fun Y : ↥(d.lieTorus T) => d.gammaIntegrandLie ψ θ' T s (Y : CliffordAlgebra d.QW))
    simp only [Submodule.coe_smul, h, integral_const_mul] at key
    have hpos : absF c ^ finrank F ↥(d.lieTorus T) ≠ 0 := pow_ne_zero _ (absF_pos hc).ne'
    rw [mul_assoc, key, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos,
      Complex.ofReal_one, one_mul]
  · rw [dite_eq_right_iff.mpr fun h' => absurd h' hμ]
    simp

/-- The scalar identity behind the exponent count: for `a > 0` and `m + n = δ`,
`√((a²)^m) (a²)^{−δ/2} aⁿ ((a²)^r)^{s−1/2} = a^{2r(s−1/2)}`. -/
theorem scale_factor_eq {a : ℝ} (ha : 0 < a) {m n δ r : ℕ} (hmn : m + n = δ) (s : ℝ) :
    Real.sqrt ((a ^ 2) ^ m) * (a ^ 2) ^ (-(δ : ℝ) / 2) * a ^ n * ((a ^ 2) ^ r) ^ (s - 1 / 2) =
      a ^ (2 * (r : ℝ) * (s - 1 / 2)) := by
  have h1 : Real.sqrt ((a ^ 2) ^ m) = a ^ (m : ℝ) := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg ha.le _), Real.rpow_natCast]
  have h2 : (a ^ 2) ^ (-(δ : ℝ) / 2) = a ^ (-(δ : ℝ)) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
    congr 1
    push_cast
    ring
  have h3 : ((a ^ 2) ^ r) ^ (s - 1 / 2) = a ^ (2 * (r : ℝ) * (s - 1 / 2)) := by
    rw [← pow_mul, ← Real.rpow_natCast a (2 * r), ← Real.rpow_mul ha.le]
    push_cast
    ring_nf
  rw [h1, h2, h3, ← Real.rpow_natCast a n, ← Real.rpow_add ha, ← Real.rpow_add ha]
  have : (m : ℝ) + -(δ : ℝ) + (n : ℝ) = 0 := by
    rw [← hmn]
    push_cast
    ring
  rw [this, Real.rpow_zero, one_mul]

/-- **Homogeneity of the Lie torus integrals** (Thesis §12.1, proof of (12.1.15);
BP Astérisque 418, §11.2, proof of (11.2.19)): for `θ` a quasi-character on `𝔤⁰`, `t ∈ F^×`
and `T` a torus of `Γ^Lie(G,H)`, `∫_{𝔱⁰} D^{1/2} c_{M_{t²}θ,O_X} Δ^{s−1/2}` is
`|t|^{2 dim 𝔱⁰ + 2r(s − 1/2)} ∫_{𝔱⁰} D^{1/2} c_{θ,O_X} Δ^{s−1/2}`, where
`r = dim W − dim W' = dim W''_X` on `𝔱⁰_♮`.

The hypothesis `hk` is an obligation of the consumer, not proved here: at every `X ∈ 𝔱⁰_♮` with
`O_X` regular, `weylDiscLieExp 𝔤⁰ (X, X) + dim O_X = δ(G)`.  With `D = (X, X)` it amounts to
(a) the trailing degree of the characteristic polynomial of `ad D` on `𝔤⁰` is `dim 𝔤⁰_D`
(`D` semisimple), and (b) `lieRank 𝔤⁰_D = lieRank 𝔤⁰`; then, `O_X` being regular,
`dim O_X = dim 𝔤⁰_D − lieRank 𝔤⁰_D`, and the sum is `dim 𝔤⁰ − lieRank 𝔤⁰ = δ(G)`.
With `r = 2 dim 𝔱⁰` the factor is `|t²|^{2s dim 𝔱⁰}`. -/
theorem torusIntegralLie_lieScale_sq (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (T : d.GammaTorus) {t : F} (ht : t ≠ 0) {θ : ↥d.lieZero → ℂ}
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (s : ℝ)
    (hk : ∀ X, d.IsGammaEltLie T.1 X → d.orbitChoiceLie X ∈ NilReg _ _ →
      weylDiscLieExp d.lieZero (d.diagLie X) + nilOrbitDim (d.orbitChoiceLie X) =
        lieDelta d.lieZero) :
    d.torusIntegralLie ψ (GSpinGGP.lieScale (t ^ 2) θ) T.1 s =
      ((absF t ^ (2 * (finrank F ↥(d.lieTorus T.1) : ℝ) +
        2 * ((d.m - finrank F ↥(commonFixed T.1) : ℕ) : ℝ) * (s - 1 / 2)) : ℝ) : ℂ) *
        d.torusIntegralLie ψ θ T.1 s := by
  have ha : 0 < absF t := absF_pos ht
  set r := d.m - finrank F ↥(commonFixed T.1) with hrdef
  have hr : ∀ X, d.IsGammaEltLie T.1 X → finrank F ↥(LinearMap.range (adV d.QW X)) = r := by
    intro X hX
    have h := LinearMap.finrank_range_add_finrank_ker (adV d.QW X)
    rw [hX.2.1, Module.finrank_fin_fun] at h
    omega
  have hpt : ∀ X : ↥(d.lieTorus T.1),
      d.gammaIntegrandLie ψ (GSpinGGP.lieScale (t ^ 2) θ) T.1 s
          ((t ^ 2) • (X : CliffordAlgebra d.QW)) =
        ((absF t ^ (2 * (r : ℝ) * (s - 1 / 2)) : ℝ) : ℂ) *
          d.gammaIntegrandLie ψ θ T.1 s X := fun X => by
    rw [d.gammaIntegrandLie_lieScale_sq ψ hW hV T ht hθ s X]
    by_cases hX : d.IsGammaEltLie T.1 X
    · by_cases hO : d.orbitChoiceLie X ∈ NilReg _ _
      · rw [absF_pow, hr X hX, scale_factor_eq ha (hk X hX hO)]
      · simp [gammaIntegrandLie, hX, d.germLie0_of_not_mem_nilReg ψ hO]
    · simp [gammaIntegrandLie, hX]
  rw [d.torusIntegralLie_of_smul ψ T.1 (pow_ne_zero 2 ht) _ hpt, ← Complex.ofReal_mul, absF_pow,
    ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add ha]
  push_cast
  ring_nf

end GGPData

end GSpinGGP
