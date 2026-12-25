/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.ScuspLiftRegular
import GSpinGGP.Sanity.GL2Elliptic

/-!
# Examples for `waldspurger2010_lift_ell`

**Without the axiom.**
* `gl2_waldspurger2010_lift_ell`, `gl2_exists_lift_one`: the whole statement of the axiom, and a
  lift with `θ_f(x) = 1`, at the elliptic regular `x = inr (gl2Ell e)` of `GSpin₃ ≅ GL₂`, where `G`
  has a proper parabolic subgroup.
* `toyD_waldspurger2010_lift_ell_q2`: the statement at `toyD` over `ℚ_[2]`.
* `isLieQuasiCharacter_indicator_zero`, `isLiftOn_zero_indicator_zero`: when `1` is not regular,
  `θ' = 1_{{0}}` is an admissible quasi-character of `𝔤(F)`, and `f = 0` lifts it, as neither
  notion sees a value off the regular set; for `GL₂`, `gl2_one_notMem_regularSet`.

**With the axiom.**
* `exists_lift_jHat_germ`: the regular germs at `1` of the lift of `ĵ(O, ·)` are `δ_{O,O'}`, by
  `germ_unique`; `gl2_exists_lift_jHat_germ` for `GL₂`.
-/

noncomputable section

open MeasureTheory Topology Filter Module GSpinGGP GSpinGGP.Sanity

namespace GSpinGGP.AxiomRedTeam

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝔾" => (GGPData.gl2Data (F := F))

/-! ## An elliptic regular element of `GL₂` -/

/-- **The whole statement of the axiom at an elliptic regular `x` of `GL₂`, without the axiom.** -/
theorem gl2_waldspurger2010_lift_ell {e : Fˣ} (he : ¬ IsSquare (e : F)) {ω₀ : Set (𝔾).ambient}
    (hω₀ : ω₀ ∈ 𝓝 (0 : (𝔾).ambient)) :
    type_of% (waldspurger2010_lift_ell 𝔾 ((𝔾).inr (GGPData.gl2Ell e)) _
      (GGPData.gl2Ell_isSS he) (GGPData.gl2Ell_mem_ellRegSet he) le_rfl hω₀) :=
  waldspurger2010_lift_ell_of_regular 𝔾 (GGPData.gl2Ell_mem_regularSet he)
    (GGPData.gl2Ell_mem_ellRegSet he) le_rfl hω₀

/-- **`GL₂` has a strongly cuspidal `f ∈ C_c^∞` with `θ_f(x) = 1`** at an elliptic regular `x`. -/
theorem gl2_exists_lift_one : ∃ x ∈ (𝔾).ellRegSet, ∃ f ∈ testFunctions ↥(𝔾).G,
    IsStronglyCuspidalInline 𝔾 f ∧ ∀ θ : ↥(𝔾).G → ℂ, (𝔾).IsBPThetaF f θ → θ x = 1 := by
  obtain ⟨x, hx⟩ := GGPData.gl2_ellRegSet_nonempty (F := F)
  exact ⟨x, hx, exists_lift_one_of_regular 𝔾 hx⟩

/-! ## Residue characteristic `2` -/

/-- `toyD_waldspurger2010_lift_ell` over `ℚ_[2]`. -/
theorem toyD_waldspurger2010_lift_ell_q2 (x : ↥(toyD (F := ℚ_[2])).G)
    (hy : x ∈ ellipticRegularSet (toyD (F := ℚ_[2])).G (toyD (F := ℚ_[2])).lie
      (toyD (F := ℚ_[2])).AG) {ω₀ : Set (toyD (F := ℚ_[2])).ambient}
    (hω₀ : ω₀ ∈ 𝓝 (0 : (toyD (F := ℚ_[2])).ambient)) :
    type_of% (waldspurger2010_lift_ell (toyD (F := ℚ_[2])) x x (toyD_isEllipticSS x).isSS hy
      le_rfl hω₀) :=
  toyD_waldspurger2010_lift_ell x hy hω₀

/-! ## `θ'` supported at `0` -/

variable {d : GGPData F}

private theorem one_mem_regularSet_of_isRegularSS_zero
    (h : IsRegularSS (lieCentralizer (lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient))
      (0 : d.ambient)) (0 : d.ambient)) : (1 : ↥d.G) ∈ regularSet d.G d.lie := by
  refine ⟨?_, ?_⟩
  · unfold IsSS
    simp only [OneMemClass.coe_one, Units.val_one, LinearMap.mulLeft_one]
    exact Module.End.isSemisimple_id
  · have hab := h.2
    rwa [lieCentralizer_zero, lieCentralizer_zero] at hab

/-- **`θ' = 1_{{0}}` is a quasi-character of `𝔤(F)`** when `1` is not regular: a quasi-character is
read on the regular set, which does not contain `0`, so all its local expansions are `0`. -/
theorem isLieQuasiCharacter_indicator_zero (h1 : (1 : ↥d.G) ∉ regularSet d.G d.lie)
    (ψ : NontrivialAddChar F) :
    IsLieQuasiCharacter (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient)) d.bilin ψ
      (({0} : Set _).indicator fun _ => (1 : ℂ)) := by
  have := t2Space_of_moduleTopology F d.ambient
  refine ⟨fun g _ Y Z _ hZ => ?_, fun X hX => ?_⟩
  · have h : Z = 0 ↔ Y = 0 := by
      rw [← Subtype.coe_inj, ← Subtype.coe_inj (b := (0 : ↥(lieCentralizer _ _))), hZ,
        ZeroMemClass.coe_zero,
        Units.mul_left_eq_zero, Units.mul_right_eq_zero]
    by_cases hY : Y = 0
    · rw [h.2 hY, hY]
    · rw [Set.indicator_of_notMem (mt h.1 hY), Set.indicator_of_notMem (s := {0}) hY]
  · classical
    rcases eq_or_ne X 0 with rfl | h0
    · refine ⟨0, by simp, Set.univ, univ_mem, fun Y _ hY hreg Z hZ => ?_⟩
      have hZ0 : Z ≠ 0 := by
        rintro rfl
        have hY0 : Y = 0 := by simpa using hZ.symm
        subst hY0
        exact h1 (one_mem_regularSet_of_isRegularSS_zero hreg)
      simp [hZ0]
    · exact ⟨0, hasGermExpansionLie_zero_of_notMem_isClosed isClosed_singleton
        (fun Y hY => Set.indicator_of_notMem hY _) h0⟩

/-- **`f = 0` lifts `θ' = 1_{{0}}`** at `x = 1` when `1` is not regular: the value clause of the
axiom is only about regular `x e^X`, so it does not see `θ'(0) = 1`. -/
theorem isLiftOn_zero_indicator_zero (h1 : (1 : ↥d.G) ∉ regularSet d.G d.lie)
    (ω : Set d.ambient) :
    IsLiftOn d 1 ω 0 (({0} : Set _).indicator fun _ => (1 : ℂ)) := by
  intro θ hθ X z _ hz hreg
  rw [isBPThetaF_zero_eq hθ hreg, Set.indicator_of_notMem]
  rintro rfl
  refine h1 ?_
  have : z = 1 := Subtype.ext (Units.ext (by simp [hz, expA_zero_eq_one]))
  rwa [← this]

/-- `1` is not regular in `GL₂`: its centralizer is not commutative. -/
theorem gl2_one_notMem_regularSet : (1 : ↥(𝔾).G) ∉ regularSet (𝔾).G (𝔾).lie := by
  intro h
  refine GGPData.gl2_M_ne_top (F := F) (top_unique fun g _ => ?_)
  have hm' : ((-1 : Fˣ) : F) ≠ 1 := by
    rw [Units.val_neg, Units.val_one]; norm_num
  have h1 : ∀ g : ↥(𝔾).G, g ∈ (𝔾).centG 1 := fun g =>
    Subgroup.mem_centralizer_singleton_iff.2 ((mul_one g).trans (one_mul g).symm)
  have hc : g ∈ (𝔾).centG ((𝔾).inr (GGPData.gl2Torus (-1))) :=
    GGPData.centG_le_centG_of_mem h (Subgroup.one_mem _) (h1 g)
  exact GGPData.gl2Levi.AMF_le_M (GGPData.gl2_centG_le_AMF hm' hc)

/-! ## The germs of the lift of `ĵ(O, ·)` -/

open Classical in
/-- **The regular germs at `1` of a lift of `ĵ(O, ·)`** are `c_{θ_f,O'}(1) = δ_{O,O'}`, by the
uniqueness of germs (`germ_unique`), as they must be: `θ_f(e^X) = ĵ(O, X)` near `0`. -/
theorem exists_lift_jHat_germ (d : GGPData F)
    (hell : (ellipticRegularSet d.G d.lie d.AG).Nonempty) (ψ : NontrivialAddChar F)
    (O : NilOrbit (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient))) :
    ∃ f ∈ testFunctions ↥d.G, IsStronglyCuspidalInline d f ∧ ∀ θ : ↥d.G → ℂ, d.IsBPThetaF f θ →
      ∀ O' ∈ NilReg (grpCentralizer d.G ((1 : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient)),
        germ d.G d.lie d.bilin ψ θ 1 O' = if O' = O then 1 else 0 := by
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have hss : IsSS F (((1 : ↥d.G) : d.ambientˣ) : d.ambient) := by
    unfold IsSS
    simp only [OneMemClass.coe_one, Units.val_one, LinearMap.mulLeft_one]
    exact Module.End.isSemisimple_id
  -- `exists_lift_jHat` for `G_1 = G`, `𝔤_1 = 𝔤`
  have key : ∀ (G' : Subgroup d.ambientˣ) (𝔤' : LieSubalgebra F d.ambient), G' = d.G →
      𝔤' = d.lie → ∀ O : NilOrbit G' 𝔤', ∃ (ω : Set d.ambient) (f : ↥d.G → ℂ),
        (0 : d.ambient) ∈ ω ∧ IsOpen (Subtype.val ⁻¹' ω : Set ↥d.lie) ∧ f ∈ testFunctions ↥d.G ∧
        IsStronglyCuspidalInline d f ∧ ∀ θ : ↥d.G → ℂ, d.IsBPThetaF f θ →
          ∀ X ∈ ω, ∀ z ∈ regularSet d.G d.lie, ((z : d.ambientˣ) : d.ambient) = expA F X →
            θ z = jHat G' 𝔤' d.bilin ψ O X := by
    rintro G' 𝔤' rfl rfl O
    exact exists_lift_jHat d hell ψ O
  obtain ⟨ω, f, h0, hωo, hf, hcusp, hθ⟩ := key _ _ (grpCentralizer_one d.G)
    (lieCentralizer_one d.lie) O
  refine ⟨f, hf, hcusp, fun θ hB O' hO' => ?_⟩
  have hexp : HasGermExpansion d.G d.lie d.bilin ψ θ 1 (Pi.single O 1) := by
    obtain ⟨t, ht, hte⟩ := isOpen_induced_iff.1 hωo
    have h0t : (0 : d.ambient) ∈ t := by
      have : (0 : ↥d.lie) ∈ (Subtype.val ⁻¹' t : Set ↥d.lie) := by rw [hte]; exact h0
      exact this
    obtain ⟨ω₁, hω₁, hreg⟩ := exists_nhds_mul_expA_mem_regularSet (d := d) 1 hss
    refine ⟨(Set.finite_singleton O).subset Pi.support_single_subset, t ∩ ω₁,
      inter_mem (ht.mem_nhds h0t) hω₁, fun X hX hXc hXr y hy => ?_⟩
    have hXω : X ∈ ω := by
      have : (⟨X, (mem_lieCentralizer.1 hXc).1⟩ : ↥d.lie) ∈ (Subtype.val ⁻¹' ω : Set ↥d.lie) := by
        rw [← hte]; exact hX.1
      exact this
    rw [hθ θ hB X hXω y (hreg X hX.2 hXc hXr y hy) (by simpa using hy),
      finsum_eq_single _ O fun O'' hO'' => by rw [Pi.single_eq_of_ne hO'', zero_mul]]
    simp
  have h : ∃ c, HasGermExpansion d.G d.lie d.bilin ψ θ 1 c := ⟨_, hexp⟩
  rw [germ, ite_eq_left hO', dite_eq_left h,
    germ_unique d ψ θ 1 hss _ _ h.choose_spec hexp O' hO', Pi.single_apply]

open Classical in
/-- `exists_lift_jHat_germ` for `GL₂`, where `G_ell,reg(F) ≠ ∅` is proved. -/
theorem gl2_exists_lift_jHat_germ (ψ : NontrivialAddChar F)
    (O : NilOrbit (grpCentralizer (𝔾).G ((1 : ↥(𝔾).G) : (𝔾).ambientˣ))
      (lieCentralizer (𝔾).lie (((1 : ↥(𝔾).G) : (𝔾).ambientˣ) : (𝔾).ambient))) :
    type_of% (exists_lift_jHat_germ 𝔾 GGPData.gl2_ellRegSet_nonempty ψ O) :=
  exists_lift_jHat_germ 𝔾 GGPData.gl2_ellRegSet_nonempty ψ O

end GSpinGGP.AxiomRedTeam
