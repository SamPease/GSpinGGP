/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.BPQuasiCharacterDecomp
import GSpinGGP.Sanity.ToyThetaF
import GSpinGGP.TraceFormula.EllipticLocalSurj

/-!
# Checks of `exists_scusp_lift_ell`

The statement `exists_scusp_lift_ell` (lift of quasi-characters of `𝔤_x(F)` to strongly cuspidal
functions on `G(F)` near an elliptic `x`; Waldspurger 2010, Prop. 6.4 and Lemme 6.2) is tested
without using it.

* `exists_scusp_lift_ell_check_zero`: for every datum and every semisimple `x`, the clauses on
  `(ω, Ω)` hold for the good neighbourhoods of `waldspurger_goodNbhd`, and `f = 0` lifts `θ' = 0`.
* `toyD_isEllipticSS`: at `toyD` (`G ≅ F^× × F^×`, `A_G = G`) every `x`, in particular `x = 1`, is
  elliptic, so the hypothesis holds.
* `toyD_exists_scusp_lift_ell`: the whole conclusion at `toyD`, for every `x`.  There
  `θ_f = c f`, `c = dcScaleAG`, a quasi-character `θ'` of `𝔤(F)` is locally constant, and
  `f(x e^X) = c⁻¹ θ'(X)` lifts it.
* `toyD_exists_scusp_lift_ell_ne_zero`: at `toyD` some admissible `θ'` has `θ'(0) = 1`, so the lift
  clause is not only about `θ' = 0`.

Not covered: `𝔤_x` with a nonzero nilpotent orbit, or `G` with a proper parabolic subgroup.
-/

noncomputable section

open Topology Filter GSpinGGP GSpinGGP.Sanity

namespace GSpinGGP.AxiomRedTeam

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝕋" => (toyD (F := F))

/-- The set `Ω` of `waldspurger_goodNbhd` in the form used by `exists_scusp_lift_ell`. -/
theorem goodNbhd_eq_conj_mul_expA {d : GGPData F} {x : ↥d.G} {ω : Set d.ambient} {E Ω : Set ↥d.G}
    (e : ↥ω ≃ₜ ↥E)
    (he : ∀ X : ↥ω, ((((e X : ↥E) : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X : d.ambient))
    (hΩ : Ω = {g | ∃ y z : ↥d.G, z ∈ E ∧ g = y * (x * z) * y⁻¹}) :
    Ω = {g | ∃ y z : ↥d.G, ∃ X ∈ ω, ((z : d.ambientˣ) : d.ambient) =
      ((x : d.ambientˣ) : d.ambient) * expA F X ∧ g = y * z * y⁻¹} := by
  rw [hΩ]
  ext g
  constructor
  · rintro ⟨y, z, hz, rfl⟩
    exact ⟨y, x * z, e.symm ⟨z, hz⟩, (e.symm ⟨z, hz⟩).2, by simp [← he], rfl⟩
  · rintro ⟨y, z, X, hX, hz, rfl⟩
    have h : z = x * (e ⟨X, hX⟩ : ↥d.G) := Subtype.ext (Units.ext (by simp [hz, he]))
    exact ⟨y, _, (e ⟨X, hX⟩).2, by rw [h]⟩

/-- **`exists_scusp_lift_ell` at `θ' = 0`**, every datum and every semisimple `x`. -/
theorem exists_scusp_lift_ell_check_zero (d : GGPData F) (x : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) {ω₀ : Set d.ambient}
    (hω₀ : ω₀ ∈ 𝓝 (0 : d.ambient)) :
    ∃ (ω : Set d.ambient) (Ω : Set ↥d.G),
      ω ⊆ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient) ∧ (0 : d.ambient) ∈ ω ∧
      IsOpen (Subtype.val ⁻¹' ω : Set ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) ∧
      IsClosed (Subtype.val ⁻¹' ω : Set ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) ∧
      (∀ g : ↥d.G, g * x = x * g → ∀ X ∈ ω,
        ((g : d.ambientˣ) : d.ambient) * X * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈ ω) ∧
      (∀ X ∈ ω, ∃ g : ↥d.G, g * x = x * g ∧ ∃ Y ∈ ω₀,
        X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) ∧
      IsOpen Ω ∧ IsClosed Ω ∧
      Ω = {g | ∃ y z : ↥d.G, ∃ X ∈ ω, ((z : d.ambientˣ) : d.ambient) =
        ((x : d.ambientˣ) : d.ambient) * expA F X ∧ g = y * z * y⁻¹} ∧
      (∃ K : Set ↥d.G, IsCompact K ∧ ∀ g ∈ Ω, ∃ (y k : ↥d.G), k ∈ K ∧ g = y * k * y⁻¹) ∧
      ∃ f ∈ testFunctions ↥d.G, IsStronglyCuspidalInline d f ∧
        ∀ z ∈ regularSet d.G d.lie, thetaF d f z = 0 := by
  obtain ⟨ω, E, Ω, h1, h2, h3, h4, h5, -, -, -, -, ⟨e, he⟩, h6, h7, -, h8, h9, h10⟩ :=
    waldspurger_goodNbhd d x hx hω₀
  exact ⟨ω, Ω, h1, h2, h3, h4, h5, h10, h6, h7, goodNbhd_eq_conj_mul_expA e he h8, h9, 0,
    zero_mem _, fun FW FV _ p _ => by simp, fun z _ => by rw [thetaF_zero_fun]; rfl⟩

/-- Every element of `G(F)` is elliptic at `toyD`. -/
theorem toyD_isEllipticSS (x : ↥(𝕋).G) : (𝕋).IsEllipticSS x :=
  GGPData.isEllipticSS_of_mem_ellRegSet _ (by rw [toyD_ellRegSet]; trivial)

/-- At `toyD` a quasi-character of `𝔤_x(F)` is locally constant. -/
theorem toyD_isLocallyConstant_of_isLieQC (ψ : NontrivialAddChar F) {x : ↥(𝕋).G}
    {θ' : ↥(lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient)) → ℂ}
    (hθ : IsLieQuasiCharacter (grpCentralizer (𝕋).G (x : (𝕋).ambientˣ))
      (lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient)) (𝕋).bilin ψ θ') :
    IsLocallyConstant θ' := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro X
  obtain ⟨c, -, U, hU, hexp⟩ := hθ.2 X (toyD_isRegularSS _ inf_le_left X).1
  have hL : lieCentralizer (lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient))
      (X : (𝕋).ambient) ≤ (𝕋).lie := inf_le_left.trans inf_le_left
  have hsd : ∃ μ, IsSelfDual μ (restrictForm (lieCentralizer (lieCentralizer (𝕋).lie
      ((x : (𝕋).ambientˣ) : (𝕋).ambient)) (X : (𝕋).ambient)) (𝕋).bilin) ψ := by
    rw [toy_lieCentralizer_eq, toy_lieCentralizer_eq]
    exact exists_isSelfDual_toyLie ψ
  -- near `X`, `θ'` is the coefficient of the zero orbit
  have key : ∀ Z : ↥(lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient)),
      (Z : (𝕋).ambient) - X ∈ U → θ' Z = c (zeroOrbit _ _) := fun Z hZ => by
    have hZL : (Z : (𝕋).ambient) - X ∈ lieCentralizer (lieCentralizer (𝕋).lie
        ((x : (𝕋).ambientˣ) : (𝕋).ambient)) (X : (𝕋).ambient) := by
      rw [toy_lieCentralizer_eq]; exact sub_mem Z.2 X.2
    rw [hexp _ hZ hZL (toyD_isRegularSS _ hL ⟨_, hZL⟩) Z (by abel),
      finsum_eq_single _ (zeroOrbit _ _)
        (fun O hO => (hO (toyD_nilOrbit_eq_zero _ _ hL O)).elim),
      jHat_zeroOrbit_eq_one _ _ _ ψ hsd (toyD_isRegularSS _ hL) hZL, mul_one]
  have := isTopologicalRing_of_moduleTopology F (𝕋).ambient
  have hc : Continuous fun Z : ↥(lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient)) =>
      (Z : (𝕋).ambient) - X := continuous_subtypeVal.sub continuous_const
  filter_upwards [hc.continuousAt.preimage_mem_nhds (by simpa using hU)] with Z hZ
  rw [key Z hZ, key X (by simpa using mem_of_mem_nhds hU)]

/-- **The conclusion of `exists_scusp_lift_ell` at `toyD`**, for every `x`. -/
theorem toyD_exists_scusp_lift_ell (x : ↥(𝕋).G) {ω₀ : Set (𝕋).ambient}
    (hω₀ : ω₀ ∈ 𝓝 (0 : (𝕋).ambient)) :
    type_of% (exists_scusp_lift_ell (𝕋) x (toyD_isEllipticSS x) hω₀) := by
  classical
  obtain ⟨ω, E, Ω, h1, h2, h3, h4, h5, -, -, -, -, ⟨e, he⟩, h6, h7, -, h8, ⟨K, hK, hKΩ⟩, h10⟩ :=
    waldspurger_goodNbhd (𝕋) x (toyD_isEllipticSS x).isSS hω₀
  refine ⟨ω, Ω, h1, h2, h3, h4, h5, h10, h6, h7, goodNbhd_eq_conj_mul_expA e he h8, ⟨K, hK, hKΩ⟩,
    fun θ' hθ' _ => ?_⟩
  obtain ⟨ψ⟩ := nonempty_nontrivialAddChar (F := F)
  have hlc := toyD_isLocallyConstant_of_isLieQC ψ (hθ' ψ)
  -- `Ω = x E`
  have hmem : ∀ g : ↥(𝕋).G, g ∈ Ω ↔ x⁻¹ * g ∈ E := fun g => by
    rw [h8]
    constructor
    · rintro ⟨y, z, hz, rfl⟩
      rwa [toyD_G_comm y, mul_inv_cancel_right, inv_mul_cancel_left]
    · exact fun hg => ⟨1, _, hg, by group⟩
  set c : ℂ := ((𝕋).dcScaleAG.toReal : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 (𝕋).dcScaleAG_toReal_pos.ne'
  -- the chart `Ω → ω`, `x e^X ↦ X`
  set φ : ↥Ω → ↥(lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient)) := fun g =>
    ⟨e.symm ⟨x⁻¹ * g, (hmem g).1 g.2⟩, h1 (e.symm _).2⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk (continuous_subtypeVal.comp (e.symm.continuous.comp ?_)) _
    exact (continuous_const.mul continuous_subtypeVal).subtype_mk _
  set f : ↥(𝕋).G → ℂ := fun g => if h : g ∈ Ω then c⁻¹ * θ' (φ ⟨g, h⟩) else 0
  have hfs : Function.support f ⊆ Ω := fun g hg => by
    by_contra h
    exact hg (by simp [f, h])
  refine ⟨f, ⟨?_, ?_⟩, fun FW FV hP => (toyD_not_isProperFlagPair FW FV hP).elim,
    fun X z hX hz _ => ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    by_cases hg : g ∈ Ω
    · have hev := (IsLocallyConstant.iff_eventually_eq _).1 (hlc.comp_continuous hφ) ⟨g, hg⟩
      rw [← h6.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨g, hg⟩, eventually_map]
      filter_upwards [hev] with y hy
      simp only [f, y.2, hg, ↓reduceDIte]
      exact congrArg (c⁻¹ * ·) hy
    · filter_upwards [h7.isOpen_compl.mem_nhds hg] with y hy
      simp only [f, hg, show y ∉ Ω from hy, ↓reduceDIte]
  · refine HasCompactSupport.intro hK fun g hg => ?_
    by_contra hne
    obtain ⟨y, k, hk, rfl⟩ := hKΩ g (hfs hne)
    exact hg (by rwa [toyD_G_comm y, mul_inv_cancel_right])
  · have hzE : x⁻¹ * z = (e ⟨X, hX⟩ : ↥(𝕋).G) :=
      Subtype.ext (Units.ext (by simp [he, hz]))
    have hzΩ : z ∈ Ω := (hmem z).2 (by rw [hzE]; exact (e ⟨X, hX⟩).2)
    have hφz : φ ⟨z, hzΩ⟩ = X := Subtype.ext (by simp [φ, hzE])
    rw [toyD_thetaF_eq]
    simp only [Pi.smul_apply, smul_eq_mul, f, hzΩ, ↓reduceDIte, hφz]
    exact mul_inv_cancel_left₀ hc _

/-- At `toyD`, `x = 1`, the hypotheses on `θ'` hold for the indicator of any `ω` as in
`exists_scusp_lift_ell`; it is `1` at `0`. -/
theorem toyD_exists_scusp_lift_ell_ne_zero {ω : Set (𝕋).ambient} (h0 : (0 : (𝕋).ambient) ∈ ω)
    (ho : IsOpen (Subtype.val ⁻¹' ω : Set ↥(𝕋).lie))
    (hc : IsClosed (Subtype.val ⁻¹' ω : Set ↥(𝕋).lie)) :
    ∃ θ' : ↥(𝕋).lie → ℂ,
      (∀ ψ : NontrivialAddChar F, IsLieQuasiCharacter (𝕋).G (𝕋).lie (𝕋).bilin ψ θ') ∧
      (∀ X : ↥(𝕋).lie, (X : (𝕋).ambient) ∉ ω → θ' X = 0) ∧ θ' 0 = 1 :=
  ⟨(Subtype.val ⁻¹' ω : Set ↥(𝕋).lie).indicator fun _ => 1,
    fun ψ => toyD_isLieQuasiCharacter_of_isLocallyConstant ψ
      (isLocallyConstant_indicator_of_isClopen ⟨hc, ho⟩ (IsLocallyConstant.const 1)),
    fun _ hX => Set.indicator_of_notMem (s := Subtype.val ⁻¹' ω) hX _,
    Set.indicator_of_mem (s := Subtype.val ⁻¹' ω) (by simpa using h0) _⟩

end GSpinGGP.AxiomRedTeam
