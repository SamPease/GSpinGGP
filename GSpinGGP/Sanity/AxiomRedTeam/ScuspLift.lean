/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.BPJHatQuasiCharacter
import GSpinGGP.Sanity.AxiomRedTeam.BPQuasiCharacterDecomp
import GSpinGGP.Sanity.AxiomRedTeam.TxHarmonic
import GSpinGGP.Sanity.GL2IsMx
import GSpinGGP.Sanity.ToyThetaF
import GSpinGGP.TraceFormula.EllipticLocalSurj
import GSpinGGP.TraceFormula.GxThetaRead
import GSpinGGP.TraceFormula.LieQCAddChar

/-!
# Checks of `waldspurger2010_lift_ell`

The axiom `waldspurger2010_lift_ell` lifts quasi-characters of `𝔤_x(F)` to strongly cuspidal
functions on `G(F)` near an elliptic `x` (Waldspurger 2010, §3.1, Prop. 6.4 and Lemme 6.2).

**Instances proved without it.**
* `waldspurger2010_lift_ell_check_zero`: for every datum and every semisimple `x`, the clauses on
  `(ω, Ω)` hold for the good neighbourhoods of `waldspurger_goodNbhd`, and `f = 0` lifts `θ' = 0`.
* `toyD_waldspurger2010_lift_ell`: the whole statement at `toyD` (`G ≅ F^× × F^×`, `A_G = G`), for
  every `x`, with `y = x`.  There `θ_f = c f`, `c = dcScaleAG`, a quasi-character `θ'` of `𝔤(F)` is
  locally constant, and `f(x e^X) = c⁻¹ θ'(X)` lifts it.  `toyD_exists_scusp_lift_ell` is the same
  for `exists_scusp_lift_ell`; `toyD_exists_scusp_lift_ell_ne_zero`: some admissible `θ'` has
  `θ'(0) = 1`.

**The hypotheses.**
* `lift_ell_hyps_regular`, `lift_ell_hyps_central`: they hold for `x = y`, and for `x` central.
* `lift_ell_hyps_iff`: some `y` satisfies them iff `IsEllipticSS x`.
* `lift_ell_hyps_conj`, `lift_ell_hyps_mul_AG`: stable under conjugation and `A_G(F)`.
* `lift_ell_hyps_hypPlane`, `not_isProperFlagPair_of_hypPlane`: `W` a hyperbolic plane.
* `gl2_lift_ell_hyps_false`: they fail at a split regular `x` when `GSpin(V) ≅ GL₂`.
* `lift_ell_value_vacuous_of_not_summable`: junk values of `expA` never satisfy the value clause's
  premise.

**Consequences, compared with print.**
* `lift_ell_forces_separation`: `θ'` agrees at `X, X' ∈ ω` with `x e^X`, `x e^{X'}` conjugate.
* `isLiftOn_smul`, `isLiftOn_translate_AG`: compatibility with scalars and with `A_G(F)`.
* `exists_lift_ne_zero`, `exists_lift_jHat`: the lifts of `1_ω` and `1_ω ĵ(O, ·)`.

`automation_probe_lift_ell`: `simp_all` finds no contradiction at `toyD`.

Instances where `G` has a proper parabolic subgroup and `θ' ≠ 0` are in `ScuspLiftRegular.lean`
(every regular `x`) and `ScuspLiftExamples.lean`.  Not covered: such an instance, proved without the
axiom, at an `x` that is not regular.
-/

noncomputable section

open MeasureTheory Topology Filter Module GSpinGGP GSpinGGP.Sanity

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

/-- **(V) `waldspurger2010_lift_ell` at `θ' = 0`**, every datum and every semisimple `x`: the
clauses on `(ω, Ω)`, and `f = 0` lifts `0`. -/
theorem waldspurger2010_lift_ell_check_zero (d : GGPData F) (x : ↥d.G)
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
        ∀ θ : ↥d.G → ℂ, d.IsBPThetaF f θ → ∀ z ∈ regularSet d.G d.lie, θ z = 0 := by
  obtain ⟨ω, E, Ω, h1, h2, h3, h4, h5, -, -, -, -, ⟨e, he⟩, h6, h7, -, h8, h9, h10⟩ :=
    waldspurger_goodNbhd d x hx hω₀
  exact ⟨ω, Ω, h1, h2, h3, h4, h5, h10, h6, h7, goodNbhd_eq_conj_mul_expA e he h8, h9, 0,
    zero_mem _, fun FW FV _ p _ => by simp, fun _ hθ _ hz => isBPThetaF_zero_eq hθ hz⟩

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

/-- `IsLieQuasiCharacter` along equalities of the group and the Lie algebra. -/
private theorem isLieQuasiCharacter_of_eq {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A]
    [Module.Finite F A] [IsModuleTopology F A] {G G' : Subgroup Aˣ} {𝔤 𝔤' : LieSubalgebra F A}
    (hG : G' = G) (h𝔤 : 𝔤' = 𝔤) {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F}
    {φ : A → ℂ} (h : IsLieQuasiCharacter G' 𝔤' b ψ fun Y => φ Y) :
    IsLieQuasiCharacter G 𝔤 b ψ fun Y => φ Y := by
  subst hG h𝔤; exact h

/-- At `toyD` the hypotheses on `θ'` hold, at every `x`, for the indicator of any `ω` as in
`waldspurger2010_lift_ell`; it is `1` at `0`. -/
theorem toyD_exists_scusp_lift_ell_ne_zero (x : ↥(𝕋).G) {ω : Set (𝕋).ambient}
    (h0 : (0 : (𝕋).ambient) ∈ ω)
    (ho : IsOpen (Subtype.val ⁻¹' ω :
      Set ↥(lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient))))
    (hc : IsClosed (Subtype.val ⁻¹' ω :
      Set ↥(lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient)))) :
    ∃ θ' : ↥(lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient)) → ℂ,
      (∀ ψ : NontrivialAddChar F, IsLieQuasiCharacter (grpCentralizer (𝕋).G (x : (𝕋).ambientˣ))
        (lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient)) (𝕋).bilin ψ θ') ∧
      (∀ X : ↥(lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient)),
        (X : (𝕋).ambient) ∉ ω → θ' X = 0) ∧ θ' 0 = 1 := by
  have h𝔤 := toy_lieCentralizer_eq (F := F) (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient)
  rw [h𝔤] at ho hc
  have hG : (𝕋).G = grpCentralizer (𝕋).G (x : (𝕋).ambientˣ) :=
    le_antisymm (fun g hg => ⟨hg, Subgroup.mem_centralizer_singleton_iff.2
      (congrArg Subtype.val (toyD_G_comm ⟨g, hg⟩ x))⟩) inf_le_left
  exact ⟨fun X => ω.indicator 1 (X : (𝕋).ambient),
    fun ψ => isLieQuasiCharacter_of_eq hG h𝔤.symm
      (toyD_isLieQuasiCharacter_of_isLocallyConstant ψ
        (isLocallyConstant_indicator_of_isClopen ⟨hc, ho⟩ (IsLocallyConstant.const 1))),
    fun _ hX => Set.indicator_of_notMem hX _, Set.indicator_of_mem (by simpa using h0) _⟩

/-- At `toyD`, `thetaF f` satisfies `IsBPThetaF f` for every `f`, without the axioms on `θ_f`. -/
theorem isBPThetaF_toyD_thetaF (f : ↥(𝕋).G → ℂ) : (𝕋).IsBPThetaF f (thetaF (𝕋) f) :=
  (toyD_isBPThetaF_iff f _).2 fun x => by
    rw [toyD_thetaF_eq, Pi.smul_apply, smul_eq_mul, GGPData.toyD_dcScaleAG]
    rfl

/-- **(V) The whole statement of `waldspurger2010_lift_ell` at `toyD`**, for every `x`, with
`y = x`.  Proved without it and without the axioms on `θ_f` (`toyD_isBPThetaF`). -/
theorem toyD_waldspurger2010_lift_ell (x : ↥(𝕋).G)
    (hy : x ∈ ellipticRegularSet (𝕋).G (𝕋).lie (𝕋).AG) {ω₀ : Set (𝕋).ambient}
    (hω₀ : ω₀ ∈ 𝓝 (0 : (𝕋).ambient)) :
    type_of% (waldspurger2010_lift_ell (𝕋) x x (toyD_isEllipticSS x).isSS hy le_rfl hω₀) := by
  obtain ⟨ω, Ω, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hlift⟩ := toyD_exists_scusp_lift_ell x hω₀
  refine ⟨ω, Ω, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun θ' hqc hsupp => ?_⟩
  obtain ⟨f, hf, hcusp, hθ'⟩ := hlift θ' hqc hsupp
  refine ⟨f, hf, hcusp, fun θ hθ X z hX hz hreg => ?_⟩
  have hv : thetaF (𝕋) f z = θ' X := hθ' X z hX hz hreg
  rw [hθ.eq (isBPThetaF_toyD_thetaF f) hreg, hv]

/-! ## The hypotheses -/

section Hypotheses

variable {d : GGPData F} {x y : ↥d.G}

/-- The hypotheses of `waldspurger2010_lift_ell` hold for `x = y` elliptic regular. -/
theorem lift_ell_hyps_regular (hy : y ∈ ellipticRegularSet d.G d.lie d.AG) :
    IsSS F ((y : d.ambientˣ) : d.ambient) ∧ d.centG y ≤ d.centG y := ⟨hy.1.1, le_rfl⟩

/-- For `x` central, `Z_G(y)(F) ⊆ Z_G(x)(F)` for every `y`. -/
theorem lift_ell_hyps_central (hx : x ∈ Subgroup.center ↥d.G) (y : ↥d.G) :
    d.centG y ≤ d.centG x := fun g _ =>
  Subgroup.mem_centralizer_singleton_iff.2 (Subgroup.mem_center_iff.1 hx g)

/-- **The hypotheses on `y` are equivalent to `IsEllipticSS x`** for our `G`: nothing is lost by
stating the axiom for a pair `(x, y)`. -/
theorem lift_ell_hyps_iff (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) :
    (∃ y ∈ ellipticRegularSet d.G d.lie d.AG, d.centG y ≤ d.centG x) ↔ d.IsEllipticSS x :=
  ⟨fun ⟨y, hy, h⟩ => ⟨hx, y, hy, (Subgroup.mem_centralizer_singleton_iff.1
      (h (Subgroup.mem_centralizer_singleton_iff.2 rfl))).symm⟩,
    fun ⟨_, y, hy, hxy⟩ => ⟨y, hy, GGPData.centG_le_centG_of_mem hy.1
      (Subgroup.mem_centralizer_singleton_iff.2 hxy.symm)⟩⟩

/-- The hypothesis `Z_G(y)(F) ⊆ Z_G(x)(F)` is stable under simultaneous conjugation. -/
theorem lift_ell_hyps_conj (g : ↥d.G) (h : d.centG y ≤ d.centG x) :
    d.centG (g * y * g⁻¹) ≤ d.centG (g * x * g⁻¹) := by
  have key : ∀ z w : ↥d.G, w ∈ d.centG (g * z * g⁻¹) ↔ g⁻¹ * w * g ∈ d.centG z := fun z w => by
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
    constructor <;> intro e
    · calc g⁻¹ * w * g * z = g⁻¹ * (w * (g * z * g⁻¹)) * g := by group
        _ = z * (g⁻¹ * w * g) := by rw [e]; group
    · calc w * (g * z * g⁻¹) = g * (g⁻¹ * w * g * z) * g⁻¹ := by group
        _ = g * z * g⁻¹ * w := by rw [e]; group
  exact fun w hw => (key x w).2 (h ((key y w).1 hw))

/-- The hypothesis `Z_G(y)(F) ⊆ Z_G(x)(F)` is stable under `x ↦ a x`, `a ∈ A_G(F)`. -/
theorem lift_ell_hyps_mul_AG {a : ↥d.G} (ha : a ∈ d.AG) (h : d.centG y ≤ d.centG x) :
    d.centG y ≤ d.centG (a * x) := by rwa [d.centG_mul_AG x ha]

/-- **`W` a hyperbolic plane**: every `(w, 1)`, `w ∈ GSpin(W)`, lies in `A_G(F)`, so the hypothesis
`Z_G(y)(F) ⊆ Z_G(x)(F)` holds at `x = (w, 1)` for every `y`. -/
theorem lift_ell_hyps_hypPlane (hW : IsHypPlane d.QW) (w : GSpin d.QW) (y : ↥d.G) :
    d.pair (w, 1) ∈ d.AG ∧ d.centG y ≤ d.centG (d.pair (w, 1)) := by
  have h : d.pair (w, 1) ∈ d.AG := by
    refine ⟨(w, 1), ⟨?_, one_mem _⟩, rfl⟩
    simp [splitCentralGSpin, hW]
  exact ⟨h, lift_ell_hyps_central (d.AG_le_center h) y⟩

/-- **`W` a hyperbolic plane**: a flag pair that is nonempty only on `W` is not proper, so it
imposes nothing on a strongly cuspidal `f`. -/
theorem not_isProperFlagPair_of_hypPlane (hW : IsHypPlane d.QW) (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) (hV : FV.len = 0) : ¬ d.IsProperFlagPair FW FV := by
  refine not_not_intro ?_
  have h : flagStab FW = ⊤ := top_le_iff.1 (by
    simpa [splitCentralGSpin, hW] using splitCentralGSpin_le_flagStab d.QW FW)
  rw [GGPData.whittB, h, flagStab_eq_top_of_len_eq_zero FV hV, Subgroup.comap_top,
    Subgroup.comap_top, top_inf_eq]

/-- **Junk values of `expA`**: where the exponential series diverges `expA F X = 0`, and no
`z ∈ G(F)` satisfies `z = x · expA F X`. -/
theorem lift_ell_value_vacuous_of_not_summable [Nontrivial d.ambient] (X : d.ambient)
    (h : letI := isTopologicalRing_of_moduleTopology F d.ambient
      ¬ Summable (fun n : ℕ => ((n.factorial : F)⁻¹) • X ^ n)) (z : ↥d.G) :
    ((z : d.ambientˣ) : d.ambient) ≠ ((x : d.ambientˣ) : d.ambient) * expA F X := by
  rw [TxHarmonicCheck.expA_eq_zero_of_not_summable X h, mul_zero]
  exact Units.ne_zero _

end Hypotheses

section GL2

open GGPData

local notation "𝔾" => (gl2Data (F := F))

local notation "𝐟" => (gl2Basis (F := F))

/-- **The hypotheses fail at a split regular `x`** (`G = F^× × GSpin₃`, `GSpin₃ ≅ GL₂`,
`x = inr (gl2Torus c)`, `c ≠ 1`): no elliptic regular `y` has `Z_G(y)(F) ⊆ Z_G(x)(F)`.  Otherwise
the two centralizers are equal, and `A_G(F)\Z_G(x)(F)` is not compact (`gl2TopLevi_not_isMx`). -/
theorem gl2_lift_ell_hyps_false {c : Fˣ} (hc : (c : F) ≠ 1) (y : ↥(𝔾).G)
    (hy : y ∈ ellipticRegularSet (𝔾).G (𝔾).lie (𝔾).AG) :
    ¬ (𝔾).centG y ≤ (𝔾).centG ((𝔾).inr (gl2Torus c)) := by
  intro h
  set x := (𝔾).inr (gl2Torus c)
  have hxy : (𝔾).centG x ≤ (𝔾).centG y :=
    GGPData.centG_le_centG_of_mem (gl2_torus_mem_regularSet hc)
      (Subgroup.mem_centralizer_singleton_iff.2 (Subgroup.mem_centralizer_singleton_iff.1
        (h (Subgroup.mem_centralizer_singleton_iff.2 rfl))).symm)
  -- the absolute value of the eigenvalue on `𝐟 2`, constant on `A_G(F)`-cosets
  set φ : ↥(𝔾).G → ℝ := fun g => ‖𝐟.repr (specP (𝔾).QV ((𝔾).snd g) (𝐟 2)) 2‖
  have hφ : Continuous φ :=
    continuous_norm.comp (((𝐟.coord 2).continuous_of_finiteDimensional).comp
      (continuous_specP_apply (𝔾).continuous_snd _))
  have hA : ∀ a ∈ (𝔾).AG, ∀ v, specP (𝔾).QV ((𝔾).snd a) v = v := by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ v
    simp only [splitCentralGSpin, gl2_not_isHypPlane_V, ↓reduceIte] at hp
    obtain ⟨t, ht⟩ := hp
    rw [GGPData.snd_pair, ← ht, specP_scalarGSpin_eq_one]
    rfl
  have hφA : ∀ g, ∀ a ∈ (𝔾).AG, φ g = φ (g * a) := fun g a ha => by
    have e : specP (𝔾).QV ((𝔾).snd (g * a)) (𝐟 2) = specP (𝔾).QV ((𝔾).snd g) (𝐟 2) := by
      rw [map_mul, specP_mul_apply, hA a ha]
    exact congrArg (fun v => ‖𝐟.repr v 2‖) e.symm
  let ψ : ↥(𝔾).G ⧸ (𝔾).AG → ℝ := Quotient.lift φ fun g k hgk =>
    (hφA g _ (QuotientGroup.leftRel_apply.1 hgk)).trans (congrArg φ (mul_inv_cancel_left g k))
  have hψ : Continuous ψ := hφ.quotient_lift _
  obtain ⟨B, hB⟩ := (hy.2.image hψ).bddAbove
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm F (max B 0)
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have hle : φ ((𝔾).inr (gl2Torus (Units.mk0 a ha0)⁻¹)) ≤ B :=
    hB ⟨_, ⟨_, hxy (gl2_torus_mem_centG c (Units.mk0 a ha0)⁻¹), rfl⟩, rfl⟩
  simp only [φ, snd_inr, gl2_torus_apply, map_smul, Basis.repr_self] at hle
  simp at hle
  exact absurd (lt_of_le_of_lt (le_max_left B 0) ha) (not_lt.2 hle)

end GL2

/-! ## Consequences of the axiom -/

section Consequences

variable {d : GGPData F}

/-- The value clause of `waldspurger2010_lift_ell`: `f` lifts `θ'` on `ω` at `x`. -/
def IsLiftOn (d : GGPData F) (x : ↥d.G) (ω : Set d.ambient) (f : ↥d.G → ℂ)
    (θ' : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) → ℂ) : Prop :=
  ∀ θ : ↥d.G → ℂ, d.IsBPThetaF f θ →
    ∀ (X : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) (z : ↥d.G),
      (X : d.ambient) ∈ ω →
      ((z : d.ambientˣ) : d.ambient) =
        ((x : d.ambientˣ) : d.ambient) * expA F (X : d.ambient) →
      z ∈ regularSet d.G d.lie → θ z = θ' X

/-- **The lift separates no conjugate points**: if `f` lifts `θ'` on `ω` and `x e^X`, `x e^{X'}` are
regular and conjugate in `G(F)`, `X, X' ∈ ω`, then `θ'(X) = θ'(X')`, as `θ_f` is invariant.  So
this is forced on every admissible `θ'` by the axiom; for a good `ω` it holds by (4), (2) of
Waldspurger 2010, §3.1, p. 1192, and it is why `ω` and the lift are given by one existential. -/
theorem lift_ell_forces_separation {x : ↥d.G} {ω : Set d.ambient} {f : ↥d.G → ℂ}
    {θ' : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) → ℂ}
    (hf : f ∈ testFunctions ↥d.G) (hcusp : IsStronglyCuspidalInline d f)
    (hlift : IsLiftOn d x ω f θ')
    {X X' : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))} {g z : ↥d.G}
    (hX : (X : d.ambient) ∈ ω) (hX' : (X' : d.ambient) ∈ ω)
    (hz : ((z : d.ambientˣ) : d.ambient) =
      ((x : d.ambientˣ) : d.ambient) * expA F (X : d.ambient))
    (hz' : (((g * z * g⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) =
      ((x : d.ambientˣ) : d.ambient) * expA F (X' : d.ambient))
    (hreg : z ∈ regularSet d.G d.lie) : θ' X = θ' X' := by
  have hθ := hlift _ (isBPThetaF_thetaF hf hcusp)
  rw [← hθ X z hX hz hreg, ← hθ X' _ hX' hz' (conj_mem_regularSet d g z hreg),
    thetaF_conj_of_cusp hf hcusp g z hreg]

/-- **Scaling**: if `f` lifts `θ'` then `c f` lifts `c θ'`, on the same `ω`. -/
theorem isLiftOn_smul (c : ℂ) {x : ↥d.G} {ω : Set d.ambient} {f : ↥d.G → ℂ}
    {θ' : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) → ℂ}
    (hlift : IsLiftOn d x ω f θ') : IsLiftOn d x ω (c • f) (c • θ') := by
  intro θ hθ X z hX hz hreg
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul] at hθ ⊢
    exact isBPThetaF_zero_eq hθ hreg
  · -- `c⁻¹ θ` is `θ_f`
    have h₁ : d.IsBPThetaF f (c⁻¹ • θ) := fun g hg => ⟨(hθ g hg).1, fun L K hL hK => by
      have h := L.thetaFBP_mul_invariant K.toIwasawaK (κ := fun _ => c) (fun _ _ => rfl) f g
      rw [Pi.smul_apply, (hθ g hg).2 L K hL hK, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hc]
      exact h⟩
    rw [Pi.smul_apply, ← hlift _ h₁ X z hX hz hreg, Pi.smul_apply, smul_inv_smul₀ hc]

/-- **Translation by `a ∈ A_G(F)`**: if `f` lifts `θ'` on `ω ⊆ 𝔤_x(F)` at `x`, then `f(a⁻¹ ·)` lifts
it on the same `ω` at `a x` (`𝔤_{a x} = 𝔤_x`; `θ''` is `θ'` read on `𝔤_{a x}(F)`). -/
theorem isLiftOn_translate_AG {x : ↥d.G} {ω : Set d.ambient} {f : ↥d.G → ℂ}
    {θ' : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) → ℂ}
    (hω : ω ⊆ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
    (hlift : IsLiftOn d x ω f θ') (a : ↥d.AG)
    {θ'' : ↥(lieCentralizer d.lie ((((a : ↥d.G) * x : ↥d.G) : d.ambientˣ) : d.ambient)) → ℂ}
    (hθ'' : ∀ (X : ↥(lieCentralizer d.lie ((((a : ↥d.G) * x : ↥d.G) : d.ambientˣ) : d.ambient)))
      (X' : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))),
      (X : d.ambient) = X' → θ'' X = θ' X') :
    IsLiftOn d ((a : ↥d.G) * x) ω (fun g => f ((a : ↥d.G)⁻¹ * g)) θ'' := by
  intro θ hθ X z hX hz hreg
  -- `g ↦ θ(a g)` is `θ_f`
  have h₁ : d.IsBPThetaF f fun g => θ ((a : ↥d.G) * g) := fun g hg => by
    have hag := mul_mem_regularSet_of_mem_AG d a hg
    have hc := d.centG_mul_AG g a.2
    obtain ⟨⟨L, K, hL, hK⟩, h⟩ := hθ _ hag
    exact ⟨⟨L, K, hL.of_centG_eq hg hc.symm, hK⟩, fun L K hL hK =>
      (h L K (hL.of_centG_eq hag hc) hK).trans (L.thetaFBP_translate_AG d K.toIwasawaK f a g)⟩
  have hz' : ((((a : ↥d.G)⁻¹ * z : ↥d.G) : d.ambientˣ) : d.ambient) =
      ((x : d.ambientˣ) : d.ambient) * expA F (X : d.ambient) := by
    simp [hz, ← mul_assoc]
  have hr : (a : ↥d.G)⁻¹ * z ∈ regularSet d.G d.lie := by
    simpa using mul_mem_regularSet_of_mem_AG d a⁻¹ hreg
  rw [hθ'' X ⟨(X : d.ambient), hω hX⟩ rfl, ← hlift _ h₁ ⟨(X : d.ambient), hω hX⟩ _ hX hz' hr,
    mul_inv_cancel_left]

/-- The constant `1` is a quasi-character of `G(F)`, for every datum: `ĵ(0, ·) = 1` on the regular
set of each `𝔤_x(F)`. -/
theorem isQuasiCharacter_const_one (d : GGPData F) (ψ : NontrivialAddChar F) :
    IsQuasiCharacter d.G d.lie d.bilin ψ fun _ => 1 := by
  classical
  refine ⟨fun _ _ _ => rfl, fun x hx => ⟨fun O => if O = zeroOrbit _ _ then 1 else 0,
    (Set.finite_singleton (zeroOrbit _ _)).subset fun O hO => ?_, Set.univ, univ_mem,
    fun X _ hXL hXr _ _ => ?_⟩⟩
  · by_contra hne
    exact hO (by simp [show O ≠ zeroOrbit _ _ from hne])
  · rw [finsum_eq_single _ (zeroOrbit _ _) (fun O hO => by simp [hO]),
      jHat_zeroOrbit_eq_one_of_isRegularSS _ _ _ ψ
        (restrictForm_lieCentralizer_nondegenerate d x hx)
        (isOpen_setOf_isRegularSS_lieCentralizer d x hx) hXL hXr]
    simp

/-- **The axiom is not only about `θ' = 0`**: for every datum with an elliptic `x` it gives a
nonzero strongly cuspidal `f ∈ C_c^∞(G(F))`, a lift of `θ' = 1_ω`.  This agrees with
Waldspurger 2010, Lemme 6.3(iv), p. 1207. -/
theorem exists_lift_ne_zero (d : GGPData F) {x : ↥d.G} (hx : d.IsEllipticSS x) :
    ∃ f ∈ testFunctions ↥d.G, IsStronglyCuspidalInline d f ∧ f ≠ 0 := by
  obtain ⟨ω₀, hω₀, hdesc⟩ := d.exists_nhds_isLieQuasiCharacter_descendLie x hx.isSS
  obtain ⟨y, hy, hyx⟩ := (lift_ell_hyps_iff hx.isSS).2 hx
  obtain ⟨ω, Ω, hωlie, h0, hωo, hωc, hωinv, hsmall, hΩo, -, hΩeq, -, hlift⟩ :=
    waldspurger2010_lift_ell d x y hx.isSS hy hyx hω₀
  obtain ⟨f, hf, hcusp, hθ⟩ := hlift (d.descendLie x ω fun _ => 1)
    (fun ψ => hdesc ω hωo hωc hωinv hsmall ψ _ (isQuasiCharacter_const_one d ψ))
    (fun X hX => GGPData.descendLie_of_notMem _ hX)
  refine ⟨f, hf, hcusp, ?_⟩
  rintro rfl
  -- a regular point of the open set `Ω ∋ x`
  have hxΩ : x ∈ Ω := by
    rw [hΩeq]
    exact ⟨1, x, 0, h0, by rw [expA_zero_eq_one, mul_one], by group⟩
  obtain ⟨g, hgΩ, hg⟩ := (hc_regular_open_dense_conull d).2.1.inter_open_nonempty Ω hΩo ⟨x, hxΩ⟩
  have hgr : g ∈ regularSet d.G d.lie := (hcDisc_ne_zero_iff_mem_regularSet d g).1 hg
  rw [hΩeq] at hgΩ
  obtain ⟨u, z, X, hX, hz, rfl⟩ := hgΩ
  have hzr : z ∈ regularSet d.G d.lie := by
    simpa [mul_assoc] using conj_mem_regularSet d u⁻¹ _ hgr
  have hB := isBPThetaF_thetaF hf hcusp
  have h1 := hθ _ hB ⟨X, hωlie hX⟩ z hX hz hzr
  rw [GGPData.descendLie_eq _ (X := ⟨X, hωlie hX⟩) hX hz, isBPThetaF_zero_eq hB hzr] at h1
  exact zero_ne_one h1

/-- Cutting a Lie quasi-character by an open and closed invariant set. -/
private theorem isLieQuasiCharacter_indicator {A : Type*} [Ring A] [Algebra F A]
    [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A] {G : Subgroup Aˣ}
    {𝔤 : LieSubalgebra F A} {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F}
    {θ : ↥𝔤 → ℂ} {S : Set ↥𝔤} (hS : IsClopen S)
    (hinv : ∀ g ∈ G, ∀ Y Z : ↥𝔤, (Z : A) = (g : A) * Y * ((g⁻¹ : Aˣ) : A) → (Z ∈ S ↔ Y ∈ S))
    (hθ : IsLieQuasiCharacter G 𝔤 b ψ θ) : IsLieQuasiCharacter G 𝔤 b ψ (S.indicator θ) := by
  classical
  refine ⟨fun g hg Y Z hY hZ => ?_, fun X hXss => ?_⟩
  · simp only [Set.indicator_apply, hinv g hg Y Z hZ, hθ.1 g hg Y Z hY hZ]
  · by_cases hX : X ∈ S
    · obtain ⟨c, hfin, ω, hω, hexp⟩ := hθ.2 X hXss
      refine ⟨c, hfin, _, inter_mem hω (eventually_add_mem_of_isOpen hS.isOpen hX),
        fun Y hY hYc hYr Z hZ => ?_⟩
      rw [Set.indicator_of_mem (hY.2 Z hZ)]
      exact hexp Y hY.1 hYc hYr Z hZ
    · exact ⟨0, hasGermExpansionLie_zero_of_notMem_isClosed hS.isClosed
        (fun Y hY => Set.indicator_of_notMem hY θ) hX⟩

/-- `ĵ_ψ(O, ·)` is a quasi-character of `𝔤(F)` for every additive character `ψ'`. -/
private theorem isLieQuasiCharacter_jHat_lie (d : GGPData F) (ψ ψ' : NontrivialAddChar F)
    (O : NilOrbit d.G d.lie) : IsLieQuasiCharacter d.G d.lie d.bilin ψ'
      (fun Y => jHat d.G d.lie d.bilin ψ O (Y : d.ambient)) := by
  have hC : ∀ D ∈ d.lie, IsSS F D → ∃ g : ↥d.G, IsSS F ((g : d.ambientˣ) : d.ambient) ∧
      lieGrpCentralizer d.G D = grpCentralizer d.G (g : d.ambientˣ) ∧
      lieCentralizer d.lie D = lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) :=
    fun D hD hss => by
      obtain ⟨g, hg, hcomm⟩ := d.exists_commute_iff hD hss
      refine ⟨g, hg, ?_, (lieCentralizer_eq_of_commute_iff hcomm).symm⟩
      ext u
      change u ∈ d.G ∧ (u : d.ambient) * D = D * u ↔
        u ∈ d.G ∧ u ∈ Subgroup.centralizer {(g : d.ambientˣ)}
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact and_congr_right fun _ => (hcomm (u : d.ambient)).symm.trans Commute.units_val_iff
  refine (bp_prop_4_1_1_i_jHat d ψ O).of_addChar ψ ψ' d.conj_mem_lie_of_mem (fun D hD hss => ?_)
    (fun D hD hss => ?_) fun D hD hss => ?_
  · obtain ⟨g, hg, -, e⟩ := hC D hD hss
    rw [e]; exact restrictForm_lieCentralizer_nondegenerate d g hg
  · obtain ⟨g, hg, -, e⟩ := hC D hD hss
    rw [e]; exact isOpen_setOf_isRegularSS_lieCentralizer d g hg
  · obtain ⟨g, hg, e₁, e⟩ := hC D hD hss
    rw [e₁, e]; exact isOrbitMeasure_unique d ψ g hg

/-- **Nonzero nilpotent orbits**: if `G(F)` has an elliptic regular element, the axiom at `x = 1`
with `θ' = 1_ω ĵ(O, ·)` makes every `ĵ(O, ·)`, `O ∈ Nil(𝔤)`, a `θ_f(exp ·)` near `0`.  This is
a case of Waldspurger 2010, Lemme 6.3(iii), p. 1207, carried to the group. -/
theorem exists_lift_jHat (d : GGPData F) (hell : (ellipticRegularSet d.G d.lie d.AG).Nonempty)
    (ψ : NontrivialAddChar F) (O : NilOrbit d.G d.lie) :
    ∃ (ω : Set d.ambient) (f : ↥d.G → ℂ), (0 : d.ambient) ∈ ω ∧
      IsOpen (Subtype.val ⁻¹' ω : Set ↥d.lie) ∧ f ∈ testFunctions ↥d.G ∧
      IsStronglyCuspidalInline d f ∧ ∀ θ : ↥d.G → ℂ, d.IsBPThetaF f θ →
        ∀ X ∈ ω, ∀ z ∈ regularSet d.G d.lie, ((z : d.ambientˣ) : d.ambient) = expA F X →
          θ z = jHat d.G d.lie d.bilin ψ O X := by
  classical
  obtain ⟨y, hy⟩ := hell
  have hss : IsSS F (((1 : ↥d.G) : d.ambientˣ) : d.ambient) := by
    unfold IsSS
    simp only [OneMemClass.coe_one, Units.val_one, LinearMap.mulLeft_one]
    exact Module.End.isSemisimple_id
  have h𝔤 : d.lie = lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient) :=
    (lieCentralizer_one d.lie).symm
  have hG : d.G = grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ) := (grpCentralizer_one d.G).symm
  obtain ⟨ω, -, hωlie, h0, hωo, hωc, hωinv, -, -, -, -, -, hlift⟩ :=
    waldspurger2010_lift_ell d 1 y hss hy (lift_ell_hyps_central (one_mem _) y) univ_mem
  have hωo' : IsOpen (Subtype.val ⁻¹' ω : Set ↥d.lie) := by rw [h𝔤]; exact hωo
  have hωc' : IsClosed (Subtype.val ⁻¹' ω : Set ↥d.lie) := by rw [h𝔤]; exact hωc
  have hinv : ∀ g ∈ d.G, ∀ Y Z : ↥d.lie,
      (Z : d.ambient) = (g : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) →
      (Z ∈ (Subtype.val ⁻¹' ω : Set ↥d.lie) ↔ Y ∈ (Subtype.val ⁻¹' ω : Set ↥d.lie)) := by
    refine fun g hg Y Z hZ => ⟨fun h => ?_, fun h => ?_⟩
    · have := hωinv ⟨g, hg⟩⁻¹ (by simp) _ h
      simpa [hZ, mul_assoc] using this
    · have := hωinv ⟨g, hg⟩ (by simp) _ h
      simpa [hZ] using this
  -- `φ = 1_ω ĵ(O, ·)` on the ambient algebra
  set φ : d.ambient → ℂ := ω.indicator (jHat d.G d.lie d.bilin ψ O)
  obtain ⟨f, hf, hcusp, hθ⟩ := hlift (fun X => φ X)
    (fun ψ' => isLieQuasiCharacter_of_eq hG h𝔤 (isLieQuasiCharacter_indicator ⟨hωc', hωo'⟩ hinv
      (isLieQuasiCharacter_jHat_lie d ψ ψ' O)))
    (fun X hX => Set.indicator_of_notMem hX _)
  refine ⟨ω, f, h0, hωo', hf, hcusp, fun θ hB X hX z hz hzX => ?_⟩
  rw [hθ θ hB ⟨X, hωlie hX⟩ z hX (by simp [hzX]) hz]
  exact Set.indicator_of_mem hX _

end Consequences

/-! ## Automation probe -/

set_option maxHeartbeats 1000000 in
-- `simp_all` works through the hypotheses of the instantiated axioms.
/-- **Automation probe on `waldspurger2010_lift_ell`** at `toyD`, `x = y = 1`, `ω₀ = univ`,
the `θ'` of `toyD_exists_scusp_lift_ell_ne_zero` (so `θ'(0) = 1` and `f(1) ≠ 0`), with the axioms on
`θ_f` of `Literature/BPThetaF.lean`: `simp_all` does not derive `False`. -/
theorem automation_probe_lift_ell {F : Type} [NontriviallyNormedField F] [PAdicField F] : True := by
  have hreg : (1 : ↥(toyD (F := F)).G) ∈ regularSet (toyD (F := F)).G (toyD (F := F)).lie := by
    rw [toy_regularSet_eq_univ]; trivial
  obtain ⟨ω, Ω, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hlift⟩ :=
    waldspurger2010_lift_ell (toyD (F := F)) 1 1 (toyD_isEllipticSS 1).isSS
      (show (1 : ↥(toyD (F := F)).G) ∈ (toyD (F := F)).ellRegSet by
        rw [toyD_ellRegSet]; trivial) le_rfl Filter.univ_mem
  obtain ⟨θ', hqc, hsupp, hθ0⟩ := toyD_exists_scusp_lift_ell_ne_zero 1 h2 h3 h4
  obtain ⟨f, hf, hcusp, hθ⟩ := hlift θ' hqc hsupp
  have hB := toyD_isBPThetaF f
  have hv := (hθ _ hB 0 1 h2 (by simp [expA_zero_eq_one]) hreg).trans hθ0
  obtain ⟨h53, h53'⟩ := waldspurger2010_lemme_5_3 (toyD (F := F)) hf hcusp
  have h53b := h53' _ hB
  have h59 := waldspurger2010_cor_5_9 (toyD (F := F)) hf hcusp _ hB
  obtain ⟨μ, hμ, hiv⟩ := bp_thm_5_5_1_iv (toyD (F := F))
  have hiv' := hiv f hf hcusp _ hB f hf
  fail_if_success (exfalso; simp_all; done)
  trivial

end GSpinGGP.AxiomRedTeam
