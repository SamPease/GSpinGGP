/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.BPQuasiCharacterLie
import GSpinGGP.Sanity.AxiomRedTeam.Common
import GSpinGGP.TraceFormula.LieDecomp

/-!
# Check of `bp_prop_4_6_1_i` (BP Astérisque 418, Prop 4.6.1(i))

* **V for `θ = 0` on every datum** (`zero_decomp_check`): all hypotheses of `bp_prop_4_6_1_i` hold
  without any axiom (`isLieQuasiCharacter_lie_zero`, `hasCompactSupportModConj_zero`,
  `hasGermExpansionLie_lie_zero`), and the conclusion is proved without the axiom (`θ₁ = θ₂ = 0`).
* **V at `toyD`, every `θ` satisfying the hypotheses** (`toyD_decomp_check`): `toyD` is the split
  torus `G ≅ F^× × F^×` with abelian Lie algebra `𝔤 ≅ F × F`, where `Nil(𝔤) = Nil_reg(𝔤) = {0}`
  and `ĵ(0, ·) = 1`; thus `e O = 0` on `Nil_reg` forces `θ` to vanish on a neighbourhood of `0`, so
  `θ₁ = 0`, `θ₂ = θ` proves the conclusion without the axiom.
* **Non-vacuity on a nontrivial `θ ≠ 0` at `toyD`** (`toyD_exists_nontrivial_hyps`): the indicator
  of a compact open annulus `B₁ \ B₀` around `0` in `𝔤 ≅ F × F` is nonzero and satisfies every
  hypothesis of `bp_prop_4_6_1_i`.
* **Necessity of `h0` and `1 ≤ k`** (`toyD_not_decomp_of_germ_ne_zero`): on `toyD`, `δ(𝔤) = 0`, so
  `(M_c − 1)^k θ₁` vanishes at `0 ∈ 𝔤_reg` for every `k ≥ 1`; the indicator `1_{cenBox}` satisfies
  every hypothesis of `bp_prop_4_6_1_i` except `h0` (its germ at `0` is `1`), and admits no
  decomposition `1_{cenBox} = (M_c − 1)^k θ₁ + θ₂` with `θ₂` vanishing near `0`.
* **Necessity of `|c| ≠ 1`** (`iterate_lieScale_sub_eq_zero_near_zero_of_absF_eq_one`): when
  `|c| = 1`, `M_c = θ_c` fixes functions constant near `0`, so `(M_c − 1)^k θ₁` vanishes near `0`
  whenever `θ₁` is constant near `0` (as occurs for every quasi-character when `Nil(𝔤) = {0}` and
  `Nil_reg(𝔤) = ∅`, e.g. anisotropic nonabelian `G`).
* **Junk values off `𝔤_reg(F)`** (`hasCompactSupportModConj_congr_regularSet`,
  `iterate_lieScale_sub_congr_regularSet`): `HasCompactSupportModConj`, `(M_c − 1)^k` on `𝔤_reg`,
  and the vanishing condition near `0` see only values on `𝔤_reg(F)`, so arbitrary values off
  `𝔤_reg` cannot break the statement.
* **C for `exists_decomp_lieZero` on `toyD`** (`toyD_lieZero_decomp_check`): on `toyD`, `𝔤⁰ = 0`
  and `h0` forces `θ' = 0`, consistent with `θ₁ = θ₂ = 0` and with
  `bp_sqrt_weylDiscLie_mul_locallyBounded`.

Not covered: nonabelian `G` with `δ(G) > 0` and nontrivial non-regular nilpotent orbits (where
`θ₁` must be genuinely nonzero to absorb the non-regular terms near `0`).
-/

open MeasureTheory Topology Filter GSpinGGP GSpinGGP.Sanity

noncomputable section

namespace GSpinGGP.AxiomRedTeam

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝕋" => (toyD (F := F))

/-! ## 1. `θ = 0` on every datum (V, axiom-free) -/

/-- `θ = 0` has the zero local expansion at every `X` on `d.lie`. -/
theorem hasGermExpansionLie_lie_zero (d : GGPData F) (ψ : NontrivialAddChar F) (X : d.ambient) :
    HasGermExpansionLie d.G d.lie d.bilin ψ (0 : ↥d.lie → ℂ) X 0 :=
  ⟨by simp, Set.univ, Filter.univ_mem, fun _ _ _ _ _ _ => by simp⟩

/-- `θ = 0` is a Lie quasi-character on `d.lie`, for every datum. -/
theorem isLieQuasiCharacter_lie_zero (d : GGPData F) (ψ : NontrivialAddChar F) :
    IsLieQuasiCharacter d.G d.lie d.bilin ψ (0 : ↥d.lie → ℂ) :=
  ⟨fun _ _ _ _ _ _ => rfl, fun X _ => ⟨0, hasGermExpansionLie_lie_zero d ψ (X : d.ambient)⟩⟩

/-- `(M_c − 1)^k 0 = 0`. -/
theorem iterate_lieScale_sub_zero {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A]
    [Module.Finite F A] [IsModuleTopology F A] {𝔤 : LieSubalgebra F A} (c : F) (k : ℕ) :
    (fun φ : ↥𝔤 → ℂ => GSpinGGP.lieScale c φ - φ)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, lieScale_zero_fun, sub_self]

/-- **The conclusion of `bp_prop_4_6_1_i` for `θ = 0` on every datum**, proved without the axiom. -/
theorem zero_decomp_check (d : GGPData F) (ψ : NontrivialAddChar F) (c : F) (k : ℕ) :
    ∃ θ₁ θ₂ : ↥d.lie → ℂ,
      IsLieQuasiCharacter d.G d.lie d.bilin ψ θ₁ ∧ HasCompactSupportModConj d.G d.lie θ₁ ∧
      IsLieQuasiCharacter d.G d.lie d.bilin ψ θ₂ ∧ HasCompactSupportModConj d.G d.lie θ₂ ∧
      (∀ X : ↥d.lie, IsRegularSS d.lie (X : d.ambient) →
        (0 : ↥d.lie → ℂ) X = ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ₁) X + θ₂ X) ∧
      ∃ U ∈ 𝓝 (0 : ↥d.lie), ∀ X ∈ U, IsRegularSS d.lie (X : d.ambient) → θ₂ X = 0 :=
  ⟨0, 0, isLieQuasiCharacter_lie_zero d ψ, hasCompactSupportModConj_zero d.G d.lie,
    isLieQuasiCharacter_lie_zero d ψ, hasCompactSupportModConj_zero d.G d.lie,
    fun X _ => by rw [iterate_lieScale_sub_zero]; simp,
    Set.univ, Filter.univ_mem, fun _ _ _ => rfl⟩

/-- Non-vacuity of `bp_prop_4_6_1_i` on every datum, for `θ = 0`. -/
example (d : GGPData F) (ψ : NontrivialAddChar F) {c : F} (hc : c ≠ 0) (habs : absF c ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ θ₁ θ₂ : ↥d.lie → ℂ,
      IsLieQuasiCharacter d.G d.lie d.bilin ψ θ₁ ∧ HasCompactSupportModConj d.G d.lie θ₁ ∧
      IsLieQuasiCharacter d.G d.lie d.bilin ψ θ₂ ∧ HasCompactSupportModConj d.G d.lie θ₂ ∧
      (∀ X : ↥d.lie, IsRegularSS d.lie (X : d.ambient) →
        (0 : ↥d.lie → ℂ) X = ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ₁) X + θ₂ X) ∧
      ∃ U ∈ 𝓝 (0 : ↥d.lie), ∀ X ∈ U, IsRegularSS d.lie (X : d.ambient) → θ₂ X = 0 :=
  bp_prop_4_6_1_i d ψ hc habs hk (isLieQuasiCharacter_lie_zero d ψ)
    (hasCompactSupportModConj_zero d.G d.lie) (hasGermExpansionLie_lie_zero d ψ 0)
    (fun _ _ => rfl)

/-! ## 2. The split torus `toyD` (`G ≅ F^× × F^×`, `𝔤 ≅ F × F`): V for every `θ` -/

/-- On `toyD`, `δ(𝔤) = 0` (`𝔤` is abelian, so `lieRank 𝔤 = dim 𝔤`). -/
theorem toyD_lieDelta_eq_zero : lieDelta (𝕋).lie = 0 := by
  unfold lieDelta lieRank
  have hc : ∀ X : ↥(𝕋).lie,
      Module.finrank F ↥(lieCentralizer (𝕋).lie (X : (𝕋).ambient)) = Module.finrank F ↥(𝕋).lie :=
    fun X => by rw [toy_lieCentralizer_eq]
  simp only [hc, ciInf_const, Nat.sub_self]

/-- **The conclusion of `bp_prop_4_6_1_i` at `toyD`, for every `θ` satisfying its hypotheses**,
proved without `bp_prop_4_6_1_i` (uses only `exists_isSelfDual` if needed, in fact here not even
that: `e = 0` directly forces `θ = 0` near `0`!). -/
theorem toyD_decomp_check (ψ : NontrivialAddChar F) (c : F) (k : ℕ)
    {θ : ↥(𝕋).lie → ℂ} (hθ : IsLieQuasiCharacter (𝕋).G (𝕋).lie (𝕋).bilin ψ θ)
    (hsupp : HasCompactSupportModConj (𝕋).G (𝕋).lie θ)
    {e : NilOrbit (lieGrpCentralizer (𝕋).G 0) (lieCentralizer (𝕋).lie 0) → ℂ}
    (he : HasGermExpansionLie (𝕋).G (𝕋).lie (𝕋).bilin ψ θ 0 e)
    (h0 : ∀ O ∈ NilReg (lieGrpCentralizer (𝕋).G 0) (lieCentralizer (𝕋).lie 0), e O = 0) :
    ∃ θ₁ θ₂ : ↥(𝕋).lie → ℂ,
      IsLieQuasiCharacter (𝕋).G (𝕋).lie (𝕋).bilin ψ θ₁ ∧
      HasCompactSupportModConj (𝕋).G (𝕋).lie θ₁ ∧
      IsLieQuasiCharacter (𝕋).G (𝕋).lie (𝕋).bilin ψ θ₂ ∧
      HasCompactSupportModConj (𝕋).G (𝕋).lie θ₂ ∧
      (∀ X : ↥(𝕋).lie, IsRegularSS (𝕋).lie (X : (𝕋).ambient) →
        θ X = ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ₁) X + θ₂ X) ∧
      ∃ U ∈ 𝓝 (0 : ↥(𝕋).lie), ∀ X ∈ U, IsRegularSS (𝕋).lie (X : (𝕋).ambient) → θ₂ X = 0 := by
  have he0 : ∀ O, e O = 0 := fun O => h0 O (toyD_mem_nilReg _ _ O)
  obtain ⟨-, ω, hω, hexp⟩ := he
  refine ⟨0, θ, isLieQuasiCharacter_lie_zero (𝕋) ψ, hasCompactSupportModConj_zero (𝕋).G (𝕋).lie,
    hθ, hsupp, fun X _ => by rw [iterate_lieScale_sub_zero]; simp,
    Subtype.val ⁻¹' ω, continuous_subtypeVal.continuousAt.preimage_mem_nhds (by simpa using hω),
    fun X hX _ => ?_⟩
  have hXL : (X : (𝕋).ambient) ∈ lieCentralizer (𝕋).lie 0 := by
    rw [lieCentralizer_zero]; exact X.property
  have hXreg : IsRegularSS (lieCentralizer (𝕋).lie 0) (X : (𝕋).ambient) :=
    toyD_isRegularSS _ inf_le_left ⟨(X : (𝕋).ambient), hXL⟩
  have h := hexp (X : (𝕋).ambient) hX hXL hXreg X (by simp)
  simpa [he0] using h

/-- On `toyD`, every locally constant function `θ : ↥(𝕋).lie → ℂ` is a Lie quasi-character
(uses `exists_isSelfDual_toyLie` for `ĵ(0, ·) = 1`). -/
theorem toyD_isLieQuasiCharacter_of_isLocallyConstant (ψ : NontrivialAddChar F)
    {θ : ↥(𝕋).lie → ℂ} (hθ : IsLocallyConstant θ) :
    IsLieQuasiCharacter (𝕋).G (𝕋).lie (𝕋).bilin ψ θ := by
  refine ⟨fun g _ Y Z _ hZ => ?_, fun X _ => ?_⟩
  · have hYZ : Z = Y := Subtype.ext (by
      rw [hZ, toyD_ambient_comm (g : (𝕋).ambient) (Y : (𝕋).ambient), mul_assoc, Units.mul_inv,
        mul_one])
    rw [hYZ]
  · have hL : lieCentralizer (𝕋).lie (X : (𝕋).ambient) ≤ (𝕋).lie := inf_le_left
    haveI : Subsingleton (NilOrbit (lieGrpCentralizer (𝕋).G (X : (𝕋).ambient))
        (lieCentralizer (𝕋).lie (X : (𝕋).ambient))) :=
      ⟨fun a b => (toyD_nilOrbit_eq_zero _ _ hL a).trans (toyD_nilOrbit_eq_zero _ _ hL b).symm⟩
    have hsd : ∃ μ, IsSelfDual μ
        (restrictForm (lieCentralizer (𝕋).lie (X : (𝕋).ambient)) (𝕋).bilin) ψ := by
      rw [toy_lieCentralizer_eq]
      exact exists_isSelfDual_toyLie ψ
    have hev := (IsLocallyConstant.iff_eventually_eq θ).mp hθ X
    obtain ⟨U, hU, hUX⟩ := hev.exists_mem
    obtain ⟨V, hVU, hVopen, hXV⟩ := mem_nhds_iff.mp hU
    obtain ⟨W, hWopen, hWV⟩ := isOpen_induced_iff.mp hVopen
    have hXW : (X : (𝕋).ambient) ∈ W := by
      have : X ∈ Subtype.val ⁻¹' W := by rw [hWV]; exact hXV
      exact this
    have hcont : Continuous fun Y : (𝕋).ambient => (X : (𝕋).ambient) + Y :=
      continuous_const.add continuous_id
    refine ⟨fun _ => θ X, Set.toFinite _, _,
      hcont.continuousAt.preimage_mem_nhds (by rw [add_zero]; exact hWopen.mem_nhds hXW),
      fun Y hY hYL _ Z hZ => ?_⟩
    have hZV : Z ∈ V := by
      have : Z ∈ Subtype.val ⁻¹' W := by change (Z : (𝕋).ambient) ∈ W; rw [hZ]; exact hY
      rwa [hWV] at this
    rw [hUX Z (hVU hZV),
      finsum_eq_single _ (zeroOrbit _ _) (fun O' hO' => (hO' (Subsingleton.elim _ _)).elim),
      jHat_zeroOrbit_eq_one _ _ _ ψ hsd (toyD_isRegularSS _ hL) hYL, mul_one]

/-- On `toyD`, the indicator of `cenCoord ⁻¹' cenBox` is a Lie quasi-character with compact support
modulo conjugation, taking value `1` at `0`. -/
def toyD_boxIndicator : ↥(𝕋).lie → ℂ :=
  open Classical in
  fun X => if (𝕋).cenCoord (X : (𝕋).ambient) ∈ GGPData.cenBox (F := F) then 1 else 0

theorem toyD_boxIndicator_zero : toyD_boxIndicator (F := F) 0 = 1 := by
  classical
  simp [toyD_boxIndicator, GGPData.cenCoord_zero, GGPData.zero_mem_cenBox]

private theorem isLocallyConstant_ite_of_isClopen {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClopen S) [DecidablePred (· ∈ S)] :
    IsLocallyConstant (fun x : X => if x ∈ S then (1 : ℂ) else 0) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ S
  · filter_upwards [hS.2.mem_nhds hx] with y hy
    simp [hx, hy]
  · filter_upwards [hS.1.isOpen_compl.mem_nhds hx] with y hy
    have hy' : y ∉ S := hy
    simp [hx, hy']

theorem toyD_boxIndicator_isLocallyConstant : IsLocallyConstant (toyD_boxIndicator (F := F)) := by
  classical
  have hcl : IsClopen ((fun X : ↥(𝕋).lie => (𝕋).cenCoord (X : (𝕋).ambient)) ⁻¹'
      GGPData.cenBox (F := F)) :=
    ⟨(GGPData.isClosed_cenBox (F := F)).preimage
        ((𝕋).continuous_cenCoord.comp continuous_subtypeVal),
      (GGPData.isOpen_cenBox (F := F)).preimage
        ((𝕋).continuous_cenCoord.comp continuous_subtypeVal)⟩
  exact isLocallyConstant_ite_of_isClopen hcl

theorem toyD_boxIndicator_isLieQC (ψ : NontrivialAddChar F) :
    IsLieQuasiCharacter (𝕋).G (𝕋).lie (𝕋).bilin ψ (toyD_boxIndicator (F := F)) :=
  toyD_isLieQuasiCharacter_of_isLocallyConstant ψ toyD_boxIndicator_isLocallyConstant

theorem toyD_boxIndicator_hasCompactSupportModConj :
    HasCompactSupportModConj (𝕋).G (𝕋).lie (toyD_boxIndicator (F := F)) := by
  classical
  let f : F × F → ↥(𝕋).lie := fun w => ⟨(𝕋).cenAlg w, (𝕋).cenAlg_mem_lie w⟩
  have hf : Continuous f := Continuous.subtype_mk (𝕋).continuous_cenAlg _
  refine ⟨f '' GGPData.cenBox (F := F), (GGPData.isCompact_cenBox (F := F)).image hf,
    fun X _ hX0 => ?_⟩
  have hmem : (𝕋).cenCoord (X : (𝕋).ambient) ∈ GGPData.cenBox (F := F) := by
    by_contra hnot
    exact hX0 (by simp [toyD_boxIndicator, hnot])
  refine ⟨1, (𝕋).G.one_mem, f ((𝕋).cenCoord (X : (𝕋).ambient)),
    ⟨(𝕋).cenCoord (X : (𝕋).ambient), hmem, rfl⟩, ?_⟩
  have h0 : ((𝕋).projLieZero X : (𝕋).ambient) = 0 := toyD_lie0_eq_zero ((𝕋).projLieZero X).property
  have hXeq : (X : (𝕋).ambient) = (𝕋).cenAlg ((𝕋).cenCoord (X : (𝕋).ambient)) :=
    sub_eq_zero.mp h0
  change (X : (𝕋).ambient) =
    ((1 : (𝕋).ambientˣ) : (𝕋).ambient) * (𝕋).cenAlg ((𝕋).cenCoord (X : (𝕋).ambient)) *
      (((1 : (𝕋).ambientˣ)⁻¹ : (𝕋).ambientˣ) : (𝕋).ambient)
  rw [inv_one, Units.val_one, one_mul, mul_one]
  exact hXeq

/-- **Non-vacuity on a nontrivial `θ ≠ 0` at `toyD`**: there exists a nonzero Lie quasi-character
on `toyD` with compact support modulo conjugation and zero local expansion at `0`. -/
theorem toyD_exists_nontrivial_hyps (ψ : NontrivialAddChar F) :
    ∃ θ : ↥(𝕋).lie → ℂ, θ ≠ 0 ∧
      IsLieQuasiCharacter (𝕋).G (𝕋).lie (𝕋).bilin ψ θ ∧
      HasCompactSupportModConj (𝕋).G (𝕋).lie θ ∧
      HasGermExpansionLie (𝕋).G (𝕋).lie (𝕋).bilin ψ θ 0 0 := by
  classical
  obtain ⟨r, hrpos, hr1⟩ := NormedField.exists_norm_lt F one_pos
  have hr0 : r ≠ 0 := norm_pos_iff.mp hrpos
  let B₀ : Set (F × F) :=
    Metric.closedBall (0 : F) (‖r‖ / 2) ×ˢ Metric.closedBall (0 : F) (‖r‖ / 2)
  have hB₀open : IsOpen B₀ :=
    (IsUltrametricDist.isOpen_closedBall (0 : F) (half_pos hrpos).ne').prod
      (IsUltrametricDist.isOpen_closedBall (0 : F) (half_pos hrpos).ne')
  have hB₀closed : IsClosed B₀ := Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
  have h0B₀ : (0 : F × F) ∈ B₀ :=
    ⟨Metric.mem_closedBall_self (half_pos hrpos).le,
      Metric.mem_closedBall_self (half_pos hrpos).le⟩
  let S : Set (F × F) := GGPData.cenBox (F := F) \ B₀
  have hSclopen : IsClopen S :=
    ⟨(GGPData.isClosed_cenBox (F := F)).inter hB₀open.isClosed_compl,
      (GGPData.isOpen_cenBox (F := F)).inter hB₀closed.isOpen_compl⟩
  let θ : ↥(𝕋).lie → ℂ := fun X => if (𝕋).cenCoord (X : (𝕋).ambient) ∈ S then 1 else 0
  have hne : θ ≠ 0 := by
    intro hzero
    let Xr : ↥(𝕋).lie := ⟨(𝕋).cenAlg (r, 0), (𝕋).cenAlg_mem_lie (r, 0)⟩
    have hcen : (𝕋).cenCoord (Xr : (𝕋).ambient) = (r, 0) := by
      have h := (𝕋).cenCoord_cenAlg_add (w := (r, 0)) (𝕋).lie0.zero_mem
      rw [add_zero] at h
      exact h
    have hin : (r, (0 : F)) ∈ S := by
      refine ⟨⟨by simpa [Metric.mem_closedBall] using hr1.le,
          Metric.mem_closedBall_self zero_le_one⟩, fun h => ?_⟩
      have hle : ‖r‖ ≤ ‖r‖ / 2 := by simpa [Metric.mem_closedBall] using h.1
      linarith
    have hval : θ Xr = 1 := by simp [θ, hcen, hin]
    have hval0 : θ Xr = 0 := congrFun hzero Xr
    exact one_ne_zero (hval.symm.trans hval0)
  have hloc : IsLocallyConstant θ := by
    have hcl : IsClopen ((fun X : ↥(𝕋).lie => (𝕋).cenCoord (X : (𝕋).ambient)) ⁻¹' S) :=
      ⟨hSclopen.1.preimage ((𝕋).continuous_cenCoord.comp continuous_subtypeVal),
        hSclopen.2.preimage ((𝕋).continuous_cenCoord.comp continuous_subtypeVal)⟩
    simpa only [Set.mem_preimage] using isLocallyConstant_ite_of_isClopen hcl
  have hsupp : HasCompactSupportModConj (𝕋).G (𝕋).lie θ := by
    obtain ⟨C, hC, hCs⟩ := toyD_boxIndicator_hasCompactSupportModConj (F := F)
    refine ⟨C, hC, fun X hXr hX0 => hCs X hXr ?_⟩
    have hin : (𝕋).cenCoord (X : (𝕋).ambient) ∈ S := by
      by_contra hnot; exact hX0 (by simp [θ, hnot])
    simp [toyD_boxIndicator, hin.1]
  have hexp : HasGermExpansionLie (𝕋).G (𝕋).lie (𝕋).bilin ψ θ 0 0 := by
    refine ⟨by simp, (𝕋).cenCoord ⁻¹' B₀,
      (𝕋).continuous_cenCoord.continuousAt.preimage_mem_nhds
        (by rw [(𝕋).cenCoord_zero]; exact hB₀open.mem_nhds h0B₀),
      fun Y hY _ _ Z hZ => ?_⟩
    have hZB₀ : (𝕋).cenCoord (Z : (𝕋).ambient) ∈ B₀ := by
      have : (Z : (𝕋).ambient) = Y := by simpa using hZ
      rw [this]; exact hY
    simp [θ, S, hZB₀]
  exact ⟨θ, hne, toyD_isLieQuasiCharacter_of_isLocallyConstant ψ hloc, hsupp, hexp⟩

/-! ## 3. Necessity of hypotheses `h0`, `1 ≤ k`, and `|c| ≠ 1` -/

/-- On `toyD`, `(M_c − 1)^k φ` vanishes at `0` for every `k ≥ 1`, `c : F`, and `φ : ↥(𝕋).lie → ℂ`
(since `δ(𝔤) = 0`, `M_c φ 0 = φ 0`). -/
theorem toyD_iterate_lieScale_sub_zero_eval (c : F) {k : ℕ} (hk : 1 ≤ k) (φ : ↥(𝕋).lie → ℂ) :
    ((fun ψ => GSpinGGP.lieScale c ψ - ψ)^[k] φ) 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_succ_apply']
  set ψ := (fun ψ => GSpinGGP.lieScale c ψ - ψ)^[m] φ
  change GSpinGGP.lieScale c ψ 0 - ψ 0 = 0
  rw [lieScale_apply, toyD_lieDelta_eq_zero]
  simp

/-- **Necessity of the vanishing-germ hypothesis `h0` (and of `1 ≤ k`)**: on `toyD`, `1_{cenBox}`
satisfies every hypothesis of `bp_prop_4_6_1_i` except `h0` (its germ at `0` is `1`), and for every
`k ≥ 1` and `c : F` admits NO decomposition `1_{cenBox} = (M_c − 1)^k θ₁ + θ₂` on `𝔤_reg` with
`θ₂` vanishing near `0`. -/
theorem toyD_not_decomp_of_germ_ne_zero (c : F) {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ θ₁ θ₂ : ↥(𝕋).lie → ℂ,
      (∀ X : ↥(𝕋).lie, IsRegularSS (𝕋).lie (X : (𝕋).ambient) →
        toyD_boxIndicator (F := F) X = ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ₁) X + θ₂ X) ∧
      ∃ U ∈ 𝓝 (0 : ↥(𝕋).lie), ∀ X ∈ U, IsRegularSS (𝕋).lie (X : (𝕋).ambient) → θ₂ X = 0 := by
  rintro ⟨θ₁, θ₂, heq, U, hU, hU0⟩
  have h0reg : IsRegularSS (𝕋).lie ((0 : ↥(𝕋).lie) : (𝕋).ambient) :=
    toyD_isRegularSS (𝕋).lie le_rfl 0
  have h1 := heq 0 h0reg
  rw [toyD_boxIndicator_zero, toyD_iterate_lieScale_sub_zero_eval c hk θ₁,
    hU0 0 (mem_of_mem_nhds hU) h0reg, zero_add] at h1
  exact one_ne_zero h1

/-- **Necessity of `|c| ≠ 1`**: when `|c| = 1`, `M_c = θ_c` has no scaling factor; if `θ₁` is
constant on `𝔤_reg` near `0`, then `(M_c − 1)^k θ₁` vanishes on `𝔤_reg` near `0` for every
`k ≥ 1`. Consequently a function constant `1` near `0` (which has `h0` vacuously whenever
`0 ∉ Nil_reg(𝔤)`, e.g. on a nonabelian anisotropic group) cannot be written as `(M_c − 1)^k θ₁ + θ₂`
with `θ₁` constant near `0` and `θ₂` vanishing near `0`. -/
theorem iterate_lieScale_sub_eq_zero_near_zero_of_absF_eq_one (d : GGPData F) {c : F}
    (hc : c ≠ 0) (habs : absF c = 1) {k : ℕ} (hk : 1 ≤ k) {θ₁ : ↥d.lie → ℂ} {a : ℂ}
    {V : Set ↥d.lie} (hV : V ∈ 𝓝 (0 : ↥d.lie))
    (hconst : ∀ X ∈ V, IsRegularSS d.lie (X : d.ambient) → θ₁ X = a) :
    ∃ W ∈ 𝓝 (0 : ↥d.lie), ∀ X ∈ W, IsRegularSS d.lie (X : d.ambient) →
      ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ₁) X = 0 := by
  haveI : IsModuleTopology F ↥d.lie := isModuleTopology_lieSubalgebra d.lie
  haveI : ContinuousSMul F ↥d.lie := IsModuleTopology.toContinuousSMul F _
  have hstep : ∀ (ψ : ↥d.lie → ℂ) (b : ℂ) (U : Set ↥d.lie), U ∈ 𝓝 (0 : ↥d.lie) →
      (∀ X ∈ U, IsRegularSS d.lie (X : d.ambient) → ψ X = b) →
      ∃ U' ∈ 𝓝 (0 : ↥d.lie), ∀ X ∈ U', IsRegularSS d.lie (X : d.ambient) →
        (GSpinGGP.lieScale c ψ - ψ) X = 0 := by
    intro ψ b U hU hψ
    have hcont : Continuous fun X : ↥d.lie => c⁻¹ • X := continuous_const_smul c⁻¹
    refine ⟨U ∩ (fun X : ↥d.lie => c⁻¹ • X) ⁻¹' U,
      inter_mem hU (hcont.continuousAt.preimage_mem_nhds (by simpa using hU)),
      fun X hX hXr => ?_⟩
    change GSpinGGP.lieScale c ψ X - ψ X = 0
    rw [lieScale_of_absF_eq_one habs, lieDilate_apply,
      hψ (c⁻¹ • X) hX.2 ((isRegularSS_smul_iff (inv_ne_zero hc) (X : d.ambient)).mpr hXr),
      hψ X hX.1 hXr, sub_self]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    simpa using hstep θ₁ a V hV hconst
  | succ m ih =>
    obtain ⟨W, hW, hW0⟩ := ih
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Function.iterate_succ_apply']
    exact hstep _ 0 W hW hW0

/-! ## 4. Junk values off `𝔤_reg(F)` cannot break the statement -/

/-- `HasCompactSupportModConj` depends only on values on `IsRegularSS`. -/
theorem hasCompactSupportModConj_congr_regularSet (d : GGPData F) {θ θ' : ↥d.lie → ℂ}
    (heq : ∀ X : ↥d.lie, IsRegularSS d.lie (X : d.ambient) → θ X = θ' X) :
    HasCompactSupportModConj d.G d.lie θ ↔ HasCompactSupportModConj d.G d.lie θ' :=
  exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun X => imp_congr_right fun hX => by rw [heq X hX]

/-- On `IsRegularSS`, `(M_c − 1)^k θ` depends only on values of `θ` on `IsRegularSS`. -/
theorem iterate_lieScale_sub_congr_regularSet (d : GGPData F) {c : F} (hc : c ≠ 0) (k : ℕ)
    {θ θ' : ↥d.lie → ℂ} (heq : ∀ X : ↥d.lie, IsRegularSS d.lie (X : d.ambient) → θ X = θ' X) :
    ∀ X : ↥d.lie, IsRegularSS d.lie (X : d.ambient) →
      ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ) X =
        ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ') X := by
  induction k with
  | zero => exact heq
  | succ k ih =>
    intro X hX
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change GSpinGGP.lieScale c _ X - _ = GSpinGGP.lieScale c _ X - _
    rw [lieScale_apply, lieScale_apply, ih X hX,
      ih (c⁻¹ • X) ((isRegularSS_smul_iff (inv_ne_zero hc) (X : d.ambient)).mpr hX)]

/-! ## 5. Consistency of `exists_decomp_lieZero` and joint check at `toyD` -/

/-- **Consistency of `exists_decomp_lieZero` on `toyD`**, proved without `bp_prop_4_6_1_i`:
since `𝔤⁰ = 0` on `toyD`, `d.germLie0 ψ θ' 0 O = θ' 0` (`toyD_germLie0`), so vanishing of regular
germs at `0` forces `θ' = 0` everywhere on `𝔤⁰`, and `θ₁ = θ₂ = 0` works. -/
theorem toyD_lieZero_decomp_check (ψ : NontrivialAddChar F) (c : F) (k : ℕ)
    {θ' : ↥(𝕋).lieZero → ℂ}
    (h0 : ∀ O ∈ NilReg (lieGrpCentralizer (𝕋).G 0) (lieCentralizer (𝕋).lieZero 0),
      (𝕋).germLie0 ψ θ' 0 O = 0) :
    ∃ θ₁ θ₂ : ↥(𝕋).lieZero → ℂ,
      (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter (𝕋).G (𝕋).lieZero (𝕋).bilin ψ' θ₁) ∧
      (𝕋).HasCompactSupportModConjLie θ₁ ∧
      (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter (𝕋).G (𝕋).lieZero (𝕋).bilin ψ' θ₂) ∧
      (𝕋).HasCompactSupportModConjLie θ₂ ∧
      (∀ X : ↥(𝕋).lieZero, IsRegularSS (𝕋).lieZero (X : (𝕋).ambient) →
        θ' X = ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ₁) X + θ₂ X) ∧
      ∃ U ∈ 𝓝 (0 : ↥(𝕋).lieZero), ∀ X ∈ U, IsRegularSS (𝕋).lieZero (X : (𝕋).ambient) →
        θ₂ X = 0 := by
  have hθ'0 : θ' 0 = 0 := by
    have h := h0 (zeroOrbit _ _) (toyD_mem_nilReg _ _ _)
    rwa [toyD_germLie0 ψ θ' rfl] at h
  refine ⟨0, 0, fun ψ' => isLieQuasiCharacter_zero (𝕋) ψ',
    ((𝕋).hasCompactSupportModConjLie_iff 0).mpr (hasCompactSupportModConj_zero (𝕋).G (𝕋).lieZero),
    fun ψ' => isLieQuasiCharacter_zero (𝕋) ψ',
    ((𝕋).hasCompactSupportModConjLie_iff 0).mpr (hasCompactSupportModConj_zero (𝕋).G (𝕋).lieZero),
    fun X _ => ?_, Set.univ, Filter.univ_mem, fun _ _ _ => rfl⟩
  have hX : X = 0 := Subtype.ext (toyD_lie0_eq_zero X.property)
  rw [hX, hθ'0, iterate_lieScale_sub_zero]
  simp

/-- Joint consistency at `toyD` of `exists_decomp_lieZero` (which invokes `bp_prop_4_6_1_i`) with
`bp_sqrt_weylDiscLie_mul_locallyBounded` (verified without either axiom on the output). -/
example (ψ : NontrivialAddChar F) {c : F} (hc : c ≠ 0) (habs : absF c ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ θ₁ θ₂ : ↥(𝕋).lieZero → ℂ,
      (∀ Y : ↥(𝕋).lieZero, ∃ U ∈ 𝓝 Y, ∃ C : ℝ, ∀ Z ∈ U,
        (Z : (𝕋).ambient) ∈ regularSetLie (𝕋).lieZero →
          Real.sqrt (weylDiscLie (𝕋).lieZero (Z : (𝕋).ambient)) * ‖θ₁ Z‖ ≤ C) ∧
      (∀ Y : ↥(𝕋).lieZero, ∃ U ∈ 𝓝 Y, ∃ C : ℝ, ∀ Z ∈ U,
        (Z : (𝕋).ambient) ∈ regularSetLie (𝕋).lieZero →
          Real.sqrt (weylDiscLie (𝕋).lieZero (Z : (𝕋).ambient)) * ‖θ₂ Z‖ ≤ C) := by
  have h0 : ∀ O ∈ NilReg (lieGrpCentralizer (𝕋).G 0) (lieCentralizer (𝕋).lieZero 0),
      (𝕋).germLie0 ψ (0 : ↥(𝕋).lieZero → ℂ) 0 O = 0 := fun O _ => by
    rw [toyD_germLie0 ψ (0 : ↥(𝕋).lieZero → ℂ) rfl]; rfl
  obtain ⟨θ₁, θ₂, hq₁, _, hq₂, _, _, _⟩ :=
    (𝕋).exists_decomp_lieZero ψ hc habs hk (isLieQuasiCharacter_zero (𝕋) ψ)
      (((𝕋).hasCompactSupportModConjLie_iff 0).mpr
        (hasCompactSupportModConj_zero (𝕋).G (𝕋).lieZero))
      h0
  exact ⟨θ₁, θ₂, fun Y => bp_sqrt_weylDiscLie_mul_locallyBounded (𝕋) ψ (hq₁ ψ) Y,
    fun Y => bp_sqrt_weylDiscLie_mul_locallyBounded (𝕋) ψ (hq₂ ψ) Y⟩

end GSpinGGP.AxiomRedTeam
