/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CayleyTransform
import GSpinGGP.Foundations.CharpolyProper
import GSpinGGP.Foundations.VanDantzig
import GSpinGGP.GGP.CentralizerBaseChange
import GSpinGGP.GGP.GSpinSemisimple
import GSpinGGP.TraceFormula.LieGermBound
import GSpinGGP.TraceFormula.LuoJHatExists
import GSpinGGP.TraceFormula.SOLieTensor

/-!
# Compact support of `θ_f` and `c_{θ_f}` on `so(W)`

For a Luo datum `L` and a function `τ` satisfying `L.IsThetaFW1W ψ μH f τ` (Waldspurger 2010 §5.3,
§6.1, pp. 1197, 1204–1205):

* `LuoDatum.fixedW_torusH`: `W''_{T_Y} = ker Y` for `Y ∈ so(W)` (using a Cayley transform in
  `SO(W)`).
* `LuoDatum.isSemisimple_of_commute_of_commute_torusH`,
  `LuoDatum.isSS_of_commute_of_commute_torusH`,
  `LuoDatum.eq_zero_of_isNilpotent_of_commute_torusH`: when `Y ∈ so(W)` is semisimple and
  `T_Y = torusH Y` is commutative, every `M ∈ so(W)` commuting with `Y` and killing `ker Y` is
  semisimple (hence `0` if nilpotent).  In particular, every element of `L.lieTorusW T.1`
  (`T : L.W1Torus`) is semisimple (`LuoDatum.isSS_of_mem_lieTorusW`).
* `LuoDatum.eq_zero_of_isThetaFW1W_of_not_mem_closure_conj`: `τ` vanishes on regular semisimple
  elements outside the closure of the `SO(W)`-conjugates of `tsupport f`.
* `LuoDatum.cThetaW_eq_zero_of_isThetaFW1W_of_not_mem_closure_conj`: for `W` and `V` not
  hyperbolic planes, `cThetaW ψ τ` (and every germ `germLie`) vanishes on semisimple elements
  outside the closure of the `SO(W)`-conjugates of `tsupport f` (compact support modulo
  conjugation).
* `LuoDatum.exists_isCompact_cThetaW_eq_zero_lieTorusW`,
  `LuoDatum.hasCompactSupport_cThetaW_lieTorusW`: on every torus `L.lieTorusW T.1`
  (`T : L.W1Torus`), `cThetaW ψ τ` has compact support.
-/

noncomputable section

open MeasureTheory Topology Filter Module
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## Semisimplicity of elements of `L.lieTorusW T` -/

section TorusSemisimple

/-- A skew-adjoint `Y ∈ so(W)` has a Cayley transform in `SO(W)` belonging to `L.torusH Y`,
with the same commutant as `Y` and fixed space `ker Y`. -/
theorem exists_cayley_mem_torusH {Y : L.EndW} (hY : Y ∈ L.soW) :
    ∃ s : L.EndWˣ, s ∈ L.torusH Y ∧
      ((s : L.EndW) : Module.End F L.W) ∈ Algebra.adjoin F {L.asW Y} ∧
      (∀ v, L.asW (s : L.EndW) v = v ↔ L.asW Y v = 0) ∧
      (∀ h : L.EndW, Commute h (s : L.EndW) ↔ Commute h Y) := by
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  have hYsk : (bform L.QW).IsSkewAdjoint (L.asW Y) := (L.mem_soW_iff_isSkewAdjoint Y).mp hY
  obtain ⟨s, hso, hdet, hadj, hfix, -, hcomm⟩ :=
    LinearMap.BilinForm.exists_cayley_det_one_commute_iff L.nondeg hYsk
  have hker : LinearMap.ker s = ⊥ := by
    by_contra hne
    have h0 := (LinearMap.det_eq_zero_iff_ker_ne_bot (f := s)).mpr hne
    rw [hdet] at h0
    exact one_ne_zero h0
  have hinj : Function.Injective s := LinearMap.ker_eq_bot.mp hker
  have hsUnit : IsUnit s :=
    (Module.End.isUnit_iff s).mpr ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨hsUnit.unit, ?_, hadj, hfix, hcomm⟩
  refine ⟨⟨fun x => ?_, hdet⟩, ?_, fun w hw => (hfix w).mpr hw⟩
  · have h1 := hso x x
    rw [bform_self, bform_self] at h1
    exact h1
  · exact ((hcomm (L.asW Y)).mpr (Commute.refl _)).eq.symm

/-- **`W''_{T_Y} = ker Y`** for every `Y ∈ so(W)`: every element of `T_Y` fixes `ker Y` by
definition, and a Cayley transform of `Y` lies in `T_Y` with fixed space `ker Y`. -/
theorem fixedW_torusH {Y : L.EndW} (hY : Y ∈ L.soW) :
    L.fixedW (L.torusH Y) = LinearMap.ker (L.asW Y) := by
  obtain ⟨s, hs, -, hfix, -⟩ := L.exists_cayley_mem_torusH hY
  apply le_antisymm
  · intro w hw
    have hsw : w ∈ LinearMap.ker (L.asW (s : L.EndW) - 1) :=
      (Submodule.mem_iInf _).mp hw ⟨s, hs⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hsw
    exact (hfix w).mp hsw
  · intro w hw
    refine (Submodule.mem_iInf _).mpr fun t => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
    exact t.property.2.2 w hw

/-- **Moved-centralizer semisimplicity at the `LuoDatum` level.**  If `Y ∈ so(W)` is semisimple and
`T_Y = torusH Y` is commutative, then every `M ∈ so(W)` commuting with `Y` and killing `ker Y` is
semisimple.  Lift a Cayley transform `s ∈ T_Y` of `Y` to `x ∈ GSpin(W)`; commutativity of `T_Y`
makes the moved Lie centralizer of `x` abelian (via Cayley transforms of elements in `so(W)`), so
`lieAbelian_specP_baseChange_of_lie_eq_zero` and
`IsomCent.isSemisimple_of_isSkewAdjoint_of_commute_of_lieAbelian` give semisimplicity over `F̄`,
which descends to `F` through `isSemisimple_mulLeft_of_isSemisimple_adV_baseChange`. -/
theorem isSemisimple_of_commute_of_commute_torusH {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (hcomm : ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b) {M : L.EndW} (hM : M ∈ L.soW)
    (hMY : Commute M Y) (hMker : ∀ w ∈ LinearMap.ker (L.asW Y), L.asW M w = 0) :
    (L.asW M).IsSemisimple := by
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  obtain ⟨s, hs, hsadj, hsfix, hscomm⟩ := L.exists_cayley_mem_torusH hY
  let sEquiv : L.W ≃ₗ[F] L.W := LinearEquiv.ofLinearMap (L.asW (s : L.EndW))
    (L.asW ((s⁻¹ : L.EndWˣ) : L.EndW))
    (LinearMap.ext fun v => by
      have := congrArg (fun f : L.EndW => L.asW f v) s.mul_inv
      exact this)
    (LinearMap.ext fun v => by
      have := congrArg (fun f : L.EndW => L.asW f v) s.inv_mul
      exact this)
  obtain ⟨x, hx⟩ := gspin_specP_surjective_SO L.QW L.nondeg sEquiv hs.1.1 hs.1.2
  have hxSpec : (specP L.QW x : L.W →ₗ[F] L.W) = L.asW (s : L.EndW) := by
    rw [hx]; rfl
  have hfixSub : fixedSub x = LinearMap.ker (L.asW Y) := by
    ext w
    simp only [fixedSub, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
      hxSpec, hsfix]
  -- Every skew `A ∈ so(W)` commuting with `Y` and killing `ker Y` has a Cayley transform in `T_Y`.
  have hSkewComm : ∀ A₁ A₂ : Module.End F L.W,
      (bform L.QW).IsSkewAdjoint A₁ → (bform L.QW).IsSkewAdjoint A₂ →
      Commute A₁ (L.asW Y) → Commute A₂ (L.asW Y) →
      (∀ w ∈ LinearMap.ker (L.asW Y), A₁ w = 0) →
      (∀ w ∈ LinearMap.ker (L.asW Y), A₂ w = 0) → Commute A₁ A₂ := by
    intro A₁ A₂ hA₁ hA₂ hc₁ hc₂ hk₁ hk₂
    obtain ⟨t₁, ht₁, hdet₁, hadj₁, hfix₁, -, hcomm₁⟩ :=
      LinearMap.BilinForm.exists_cayley_det_one_commute_iff L.nondeg hA₁
    obtain ⟨t₂, ht₂, hdet₂, hadj₂, hfix₂, -, hcomm₂⟩ :=
      LinearMap.BilinForm.exists_cayley_det_one_commute_iff L.nondeg hA₂
    have hinj₁ : Function.Injective t₁ := LinearMap.ker_eq_bot.mp (by
      by_contra hne
      exact one_ne_zero (hdet₁ ▸ (LinearMap.det_eq_zero_iff_ker_ne_bot (f := t₁)).mpr hne))
    have hinj₂ : Function.Injective t₂ := LinearMap.ker_eq_bot.mp (by
      by_contra hne
      exact one_ne_zero (hdet₂ ▸ (LinearMap.det_eq_zero_iff_ker_ne_bot (f := t₂)).mpr hne))
    have hu₁ : IsUnit t₁ :=
      (Module.End.isUnit_iff t₁).mpr ⟨hinj₁, LinearMap.injective_iff_surjective.mp hinj₁⟩
    have hu₂ : IsUnit t₂ :=
      (Module.End.isUnit_iff t₂).mpr ⟨hinj₂, LinearMap.injective_iff_surjective.mp hinj₂⟩
    have hmem₁ : hu₁.unit ∈ L.torusH Y := by
      refine ⟨⟨fun v => by have h := ht₁ v v; rwa [bform_self, bform_self] at h, hdet₁⟩,
        (Algebra.commute_of_mem_adjoin_singleton_of_commute hadj₁ hc₁.symm).eq.symm,
        fun w hw => (hfix₁ w).mpr (hk₁ w hw)⟩
    have hmem₂ : hu₂.unit ∈ L.torusH Y := by
      refine ⟨⟨fun v => by have h := ht₂ v v; rwa [bform_self, bform_self] at h, hdet₂⟩,
        (Algebra.commute_of_mem_adjoin_singleton_of_commute hadj₂ hc₂.symm).eq.symm,
        fun w hw => (hfix₂ w).mpr (hk₂ w hw)⟩
    have ht12 : Commute t₁ t₂ := by
      have h := hcomm hu₁.unit hmem₁ hu₂.unit hmem₂
      exact congrArg (fun u : L.EndWˣ => (u : L.EndW)) h.eq
    exact (hcomm₁ A₂).mp ((hcomm₂ t₁).mp ht12).symm |>.symm
  -- The moved part of `gspin(W)_x` is abelian.
  have hA : ∀ Z₁ ∈ lieCentralizer (gspin L.QW)
      ((x : (CliffordAlgebra L.QW)ˣ) : CliffordAlgebra L.QW),
      ∀ Z₂ ∈ lieCentralizer (gspin L.QW) ((x : (CliffordAlgebra L.QW)ˣ) : CliffordAlgebra L.QW),
      (∀ v ∈ fixedSub x, ⁅Z₁, CliffordAlgebra.ι L.QW v⁆ = 0) →
      (∀ v ∈ fixedSub x, ⁅Z₂, CliffordAlgebra.ι L.QW v⁆ = 0) → ⁅Z₁, Z₂⁆ = 0 := by
    intro Z₁ hZ₁ Z₂ hZ₂ hf₁ hf₂
    obtain ⟨hZ₁g, hZ₁x⟩ := mem_lieCentralizer.mp hZ₁
    obtain ⟨hZ₂g, hZ₂x⟩ := mem_lieCentralizer.mp hZ₂
    have hc₁ : Commute (adV L.QW Z₁) (L.asW Y) := by
      have h1 : Commute (adV L.QW Z₁) (L.asW (s : L.EndW)) := by
        rw [← hxSpec]
        exact ((commute_iff_adV L.nondeg x hZ₁g).mp hZ₁x).symm
      exact (hscomm _).mp h1
    have hc₂ : Commute (adV L.QW Z₂) (L.asW Y) := by
      have h2 : Commute (adV L.QW Z₂) (L.asW (s : L.EndW)) := by
        rw [← hxSpec]
        exact ((commute_iff_adV L.nondeg x hZ₂g).mp hZ₂x).symm
      exact (hscomm _).mp h2
    have hk₁ : ∀ w ∈ LinearMap.ker (L.asW Y), adV L.QW Z₁ w = 0 := fun w hw => by
      have h := hf₁ w (hfixSub.symm ▸ hw)
      apply CliffordAlgebra.ι_injective L.QW
      rw [map_zero, ι_adV hZ₁g w]
      exact h
    have hk₂ : ∀ w ∈ LinearMap.ker (L.asW Y), adV L.QW Z₂ w = 0 := fun w hw => by
      have h := hf₂ w (hfixSub.symm ▸ hw)
      apply CliffordAlgebra.ι_injective L.QW
      rw [map_zero, ι_adV hZ₂g w]
      exact h
    have h12 : adV L.QW Z₁ * adV L.QW Z₂ = adV L.QW Z₂ * adV L.QW Z₁ :=
      (hSkewComm _ _ (LinearMap.isSkewAdjoint_iff.mpr (bform_adV hZ₁g))
        (LinearMap.isSkewAdjoint_iff.mpr (bform_adV hZ₂g)) hc₁ hc₂ hk₁ hk₂).eq
    rw [Ring.lie_def, sub_eq_zero]
    exact commute_of_adV_commute L.nondeg hZ₁g hZ₂g h12
  have hLieAb := lieAbelian_specP_baseChange_of_lie_eq_zero L.nondeg x hA
  -- Base change to `F̄` and apply `isSemisimple_of_isSkewAdjoint_of_commute_of_lieAbelian`.
  have hMsk : (bform L.QW).IsSkewAdjoint (L.asW M) := (L.mem_soW_iff_isSkewAdjoint M).mp hM
  obtain ⟨ZM, hZM, hZMadV⟩ := exists_mem_soSub_adV_eq L.nondeg (L.asW M)
    (LinearMap.isSkewAdjoint_iff.mp hMsk)
  have hQbc := isNondeg_baseChange L.QW L.nondeg
  have hBbc : (bform (L.QW.baseChange (AlgebraicClosure F))).IsSymm := ⟨fun u v => bform_comm _ u v⟩
  have hbf : bform (L.QW.baseChange (AlgebraicClosure F)) =
      (bform L.QW).baseChange (AlgebraicClosure F) := QuadraticForm.associated_baseChange _
  have hYss : (L.asW Y).IsSemisimple := isSS_iff_isSemisimple.mp hss
  have hs_ss : (L.asW (s : L.EndW)).IsSemisimple := hYss.of_mem_adjoin_singleton hsadj
  have hx_ss_bc : Module.End.IsSemisimple
      ((specP L.QW x : L.W →ₗ[F] L.W).baseChange (AlgebraicClosure F)) := by
    rw [hxSpec]
    exact IsomCent.isSemisimple_baseChange_algebraicClosure hs_ss
  have hx_orth_bc : LinearMap.IsOrthogonal (bform (L.QW.baseChange (AlgebraicClosure F)))
      ((specP L.QW x : L.W →ₗ[F] L.W).baseChange (AlgebraicClosure F)) := by
    rw [← specP_bcGSpin]; exact Steinberg.isOrthogonal_specP _
  have hM_sk_bc : LinearMap.IsSkewAdjoint (bform (L.QW.baseChange (AlgebraicClosure F)))
      ((L.asW M).baseChange (AlgebraicClosure F)) := by
    rw [hbf]; exact LinearMap.IsSkewAdjoint.baseChange _ hMsk
  have hMs : Commute (L.asW (s : L.EndW)) (L.asW M) := ((hscomm M).mpr hMY).symm
  have hcomm_bc : Commute ((specP L.QW x : L.W →ₗ[F] L.W).baseChange (AlgebraicClosure F))
      ((L.asW M).baseChange (AlgebraicClosure F)) := by
    rw [hxSpec, Commute, SemiconjBy, ← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul,
      hMs.eq]
  have hM_bc_ss : Module.End.IsSemisimple ((L.asW M).baseChange (AlgebraicClosure F)) := by
    refine IsomCent.isSemisimple_of_isSkewAdjoint_of_commute_of_lieAbelian hBbc hQbc hx_orth_bc
      hx_ss_bc hLieAb hM_sk_bc hcomm_bc fun z hz => ?_
    have he : Module.End.eigenspace ((specP L.QW x : L.W →ₗ[F] L.W).baseChange
        (AlgebraicClosure F)) 1 = (fixedSub x).baseChange (AlgebraicClosure F) := by
      have h1 := Module.End.eigenspace_baseChange_of_flat (A := AlgebraicClosure F)
        (specP L.QW x : L.W →ₗ[F] L.W) 1
      rw [map_one] at h1
      rw [h1]
      congr 1
      ext v
      simp [fixedSub, sub_eq_zero]
    rw [he, Submodule.baseChange_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      simp [hMker v (hfixSub ▸ hv)]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
  have hZM_ss : IsSS F ZM :=
    isSemisimple_mulLeft_of_isSemisimple_adV_baseChange L.nondeg hZM.1 (by rwa [hZMadV])
  rw [← hZMadV]
  exact isSemisimple_adV hZM.1 hZM_ss

/-- Algebra-semisimple form of `isSemisimple_of_commute_of_commute_torusH`. -/
theorem isSS_of_commute_of_commute_torusH {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (hcomm : ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b) {M : L.EndW} (hM : M ∈ L.soW)
    (hMY : Commute M Y) (hMker : ∀ w ∈ LinearMap.ker (L.asW Y), L.asW M w = 0) : IsSS F M :=
  isSS_iff_isSemisimple.mpr
    (L.isSemisimple_of_commute_of_commute_torusH hY hss hcomm hM hMY hMker)

/-- A nilpotent skew endomorphism of `W` commuting with `Y` and killing `ker Y` is `0`, whenever
`Y ∈ so(W)` is semisimple and `T_Y = torusH Y` is commutative. -/
theorem eq_zero_of_isNilpotent_of_commute_torusH {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (hcomm : ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b) {M : L.EndW} (hM : M ∈ L.soW)
    (hMn : IsNilpotent M) (hMY : Commute M Y)
    (hMker : ∀ w ∈ LinearMap.ker (L.asW Y), L.asW M w = 0) : M = 0 :=
  Module.End.eq_zero_of_isNilpotent_isSemisimple hMn
    (L.isSemisimple_of_commute_of_commute_torusH hY hss hcomm hM hMY hMker)

/-- **Every element of `L.lieTorusW T.1` (`T : L.W1Torus`) is semisimple.** -/
theorem isSS_of_mem_lieTorusW (T : L.W1Torus) {Z : L.EndW} (hZ : Z ∈ L.lieTorusW T.val) :
    IsSS F Z := by
  obtain ⟨_, Y₀, hY₀, rfl⟩ := T
  obtain ⟨s, hs, -, -, hscomm⟩ := L.exists_cayley_mem_torusH hY₀.1
  have hZs : Commute Z (s : L.EndW) := (hZ.2.1 s hs).symm
  have hZY : Commute Z Y₀ := (hscomm Z).mp hZs
  have hZker : ∀ w ∈ LinearMap.ker (L.asW Y₀), L.asW Z w = 0 := fun w hw =>
    hZ.2.2 w (by rwa [L.fixedW_torusH hY₀.1])
  exact L.isSS_of_commute_of_commute_torusH hY₀.1 hY₀.2.1 hY₀.2.2.1 hZ.1 hZY hZker

end TorusSemisimple

/-! ## Vanishing of germs where `τ` vanishes on regular elements -/

section GermZero

variable (ψ : NontrivialAddChar F)

/-- **`germLie` on `so(W)` only sees values on `so(W)_reg`.** -/
theorem hasGermExpansionLie_soW_congr_regularSet {τ τ' : ↥L.soW → ℂ}
    (he : ∀ Z : ↥L.soW, IsRegularSS L.soW (Z : L.EndW) → τ Z = τ' Z)
    {Y : L.EndW} (hss : IsSS F Y)
    {c : NilOrbit (lieGrpCentralizer L.SOW Y) (lieCentralizer L.soW Y) → ℂ}
    (h : HasGermExpansionLie L.SOW L.soW L.bW ψ τ Y c) :
    HasGermExpansionLie L.SOW L.soW L.bW ψ τ' Y c := by
  obtain ⟨hfin, ω, hω, hexp⟩ := h
  obtain ⟨U, hU, hreg⟩ := exists_nhds_isRegularSS_add F L.soW hss
  refine ⟨hfin, ω ∩ U, inter_mem hω hU, fun X hX hXc hXr Z hZ => ?_⟩
  rw [← he Z (by rw [hZ]; exact hreg X hX.2 hXc hXr)]
  exact hexp X hX.1 hXc hXr Z hZ

/-- If `τ` and `τ'` agree on regular semisimple elements of `so(W)`, their germs agree at every
semisimple `Y ∈ so(W)`. -/
theorem germLie_soW_congr_regularSet {τ τ' : ↥L.soW → ℂ}
    (he : ∀ Z : ↥L.soW, IsRegularSS L.soW (Z : L.EndW) → τ Z = τ' Z)
    {Y : L.EndW} (hss : IsSS F Y)
    (O : NilOrbit (lieGrpCentralizer L.SOW Y) (lieCentralizer L.soW Y)) :
    germLie L.SOW L.soW L.bW ψ τ Y O = germLie L.SOW L.soW L.bW ψ τ' Y O := by
  classical
  have hP : (fun c => HasGermExpansionLie L.SOW L.soW L.bW ψ τ Y c) =
      fun c => HasGermExpansionLie L.SOW L.soW L.bW ψ τ' Y c :=
    funext fun c => propext
      ⟨L.hasGermExpansionLie_soW_congr_regularSet ψ he hss,
        L.hasGermExpansionLie_soW_congr_regularSet ψ (fun Z hZ => (he Z hZ).symm) hss⟩
  have key : ∀ {P Q : (NilOrbit (lieGrpCentralizer L.SOW Y) (lieCentralizer L.soW Y) → ℂ) →
      Prop}, P = Q → (if h : ∃ c, P c then h.choose O else 0) =
        (if h : ∃ c, Q c then h.choose O else 0) := by
    intro P Q hPQ; subst hPQ; rfl
  unfold germLie
  by_cases hO : O ∈ NilReg (lieGrpCentralizer L.SOW Y) (lieCentralizer L.soW Y)
  · simp only [hO, ↓reduceIte]
    exact key hP
  · simp only [hO, ↓reduceIte]

/-- **Vanishing of germs on `so(W)`**: if `τ = 0` on regular semisimple elements in an open
`U ∋ Y`, `Y ∈ so(W)` semisimple (neither `W` nor `V` a hyperbolic plane), then every germ
`c_{τ, O}(Y)` vanishes (in particular `L.cThetaW ψ τ Y = 0`). -/
theorem germLie_soW_eq_zero_of_eqOn_zero_of_mem (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    {U : Set ↥L.soW} (hU : IsOpen U) {τ : ↥L.soW → ℂ}
    (h0 : ∀ Z : ↥L.soW, Z ∈ U → IsRegularSS L.soW (Z : L.EndW) → τ Z = 0)
    {Y : L.EndW} (hY : Y ∈ L.soW) (hYU : (⟨Y, hY⟩ : ↥L.soW) ∈ U) (hss : IsSS F Y)
    (O : NilOrbit (lieGrpCentralizer L.SOW Y) (lieCentralizer L.soW Y)) :
    germLie L.SOW L.soW L.bW ψ τ Y O = 0 := by
  classical
  have := isTopologicalRing_of_moduleTopology F L.EndW
  let τ' : ↥L.soW → ℂ := fun Z => if Z ∈ U then 0 else τ Z
  have he : ∀ Z : ↥L.soW, IsRegularSS L.soW (Z : L.EndW) → τ Z = τ' Z := fun Z hZ => by
    by_cases hZU : Z ∈ U <;> simp [τ', hZU, h0 Z _ hZ]
  rw [L.germLie_soW_congr_regularSet ψ he hss O]
  obtain ⟨U', hU', hUU'⟩ := isOpen_induced_iff.mp hU
  have hYU' : Y ∈ U' := by
    have : (⟨Y, hY⟩ : ↥L.soW) ∈ Subtype.val ⁻¹' U' := by rwa [hUU']
    exact this
  have hexp : HasGermExpansionLie L.SOW L.soW L.bW ψ τ' Y 0 := by
    have hc : Continuous fun X : L.EndW => Y + X := continuous_const.add continuous_id
    refine ⟨by simp, (fun X => Y + X) ⁻¹' U',
      hc.continuousAt.preimage_mem_nhds (by simpa using hU'.mem_nhds hYU'),
      fun X hX _ _ Z hZ => ?_⟩
    have hZU : Z ∈ U := by
      rw [← hUU']
      change (Z : L.EndW) ∈ U'
      rw [hZ]; exact hX
    simp [τ', hZU]
  unfold germLie
  split_ifs with hO h
  · exact L.germLie_unique_SOW_of_not_isHypPlane ψ hW hV τ' hY hss _ _ h.choose_spec hexp O hO
  · rfl
  · rfl

end GermZero

/-! ## Compact support modulo conjugation of `θ_f` and `c_{θ_f}` -/

section CompactSupport

variable (ψ : NontrivialAddChar F)

/-- The `SO(W)`-conjugates of elements of `K ⊆ so(W)`. -/
def conjOrbitSetW (K : Set ↥L.soW) : Set ↥L.soW :=
  {Y : ↥L.soW | ∃ h : ↥L.SOW, ∃ Z ∈ K,
    (Y : L.EndW) = ((h : L.EndWˣ) : L.EndW) * (Z : L.EndW) * (((h⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW)}

/-- The regular semisimple set of `so(W)` is open in `so(W)`. -/
theorem isOpen_setOf_isRegularSS_soW :
    IsOpen {Y : ↥L.soW | IsRegularSS L.soW (Y : L.EndW)} := by
  have h0 : lieCentralizer L.soW (0 : L.EndW) = L.soW := by
    ext Y; simp
  have hop := L.isOpen_setOf_isRegularSS_lieCentralizer_soW (zero_mem L.soW) (isSS_zero F)
  let e : ↥L.soW ≃ₜ ↥(lieCentralizer L.soW (0 : L.EndW)) :=
    { toFun := fun Y => ⟨Y.val, by rw [h0]; exact Y.property⟩
      invFun := fun Y => ⟨Y.val, (mem_lieCentralizer.mp Y.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk (fun x => by rw [h0]; exact x.property)
      continuous_invFun := continuous_subtypeVal.subtype_mk
        (fun x => (mem_lieCentralizer.mp x.property).1) }
  have hpre : {Y : ↥L.soW | IsRegularSS L.soW (Y : L.EndW)} =
      e ⁻¹' {Z : ↥(lieCentralizer L.soW (0 : L.EndW)) |
        IsRegularSS (lieCentralizer L.soW (0 : L.EndW)) (Z : L.EndW)} := by
    ext Y
    change IsRegularSS L.soW (Y : L.EndW) ↔
      IsRegularSS (lieCentralizer L.soW (0 : L.EndW)) (Y : L.EndW)
    rw [h0]
  rw [hpre]
  exact hop.preimage e.continuous

/-- **`θ_f` vanishes on regular semisimple elements outside `closure ((tsupport f)^{SO(W)})`**
(Waldspurger 2010 §5.3 Lemme, p. 1197; §6.1, p. 1205).  For any test function `f'` supported off
that closure, the orbital pairing vanishes identically, so `∫ τ f' = 0`; continuity of `τ` on the
open regular set and positivity of the self-dual Haar measure on compact open neighbourhoods force
`τ = 0` there. -/
theorem eq_zero_of_isThetaFW1W_of_not_mem_closure_conj {μH : Measure ↥L.SOW}
    {f τ : ↥L.soW → ℂ} (hτ : L.IsThetaFW1W ψ μH f τ) {Y₀ : ↥L.soW}
    (hreg : IsRegularSS L.soW (Y₀ : L.EndW))
    (hnot : Y₀ ∉ closure (L.conjOrbitSetW (tsupport f))) : τ Y₀ = 0 := by
  classical
  by_contra hne
  have hsd := isSelfDual_selfDualHaar_of_nondegenerate L.soW L.restrictForm_bW_nondegenerate ψ
  have : (selfDualHaar L.soW L.bW ψ).IsAddHaarMeasure := hsd.1
  have := t2Space_of_moduleTopology F L.EndW
  have := locallyCompactSpace_of_moduleTopology F L.EndW
  have := totallyDisconnectedSpace_of_moduleTopology F L.EndW
  have : LocallyCompactSpace ↥L.soW :=
    (L.soW.toSubmodule.isClosed_of_finiteDimensional).isClosedEmbedding_subtypeVal
      |>.locallyCompactSpace
  set μ := selfDualHaar L.soW L.bW ψ
  set U : Set ↥L.soW :=
    (closure (L.conjOrbitSetW (tsupport f)))ᶜ ∩ {Y : ↥L.soW | IsRegularSS L.soW (Y : L.EndW)}
  have hUopen : IsOpen U := isClosed_closure.isOpen_compl.inter L.isOpen_setOf_isRegularSS_soW
  have hY₀U : Y₀ ∈ U := ⟨hnot, hreg⟩
  -- Continuity of `Y ↦ Re (conj (τ Y₀) * τ Y)` at `Y₀`, where its value is `‖τ Y₀‖² > 0`.
  have hτ_contAt : ContinuousAt τ Y₀ :=
    hτ.2.2.1.continuousAt (L.isOpen_setOf_isRegularSS_soW.mem_nhds hreg)
  set c : ℂ := starRingEnd ℂ (τ Y₀)
  set φ : ↥L.soW → ℝ := fun Y => (τ Y * c).re
  have hφ_contAt : ContinuousAt φ Y₀ :=
    Complex.continuous_re.continuousAt.comp (hτ_contAt.mul continuousAt_const)
  have hφ0 : 0 < φ Y₀ := by
    have hmul : τ Y₀ * c = ((‖τ Y₀‖ ^ 2 : ℝ) : ℂ) := by
      simp only [c, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre : φ Y₀ = ‖τ Y₀‖ ^ 2 := by
      change (τ Y₀ * c).re = ‖τ Y₀‖ ^ 2
      rw [hmul, Complex.ofReal_re]
    rw [hre]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hW_mem : U ∩ {Y | φ Y₀ / 2 < φ Y} ∈ 𝓝 Y₀ :=
    Filter.inter_mem (hUopen.mem_nhds hY₀U)
      (hφ_contAt.eventually (Ioi_mem_nhds (half_lt_self hφ0)))
  obtain ⟨W, hWU, hWopen, hY₀W⟩ := mem_nhds_iff.mp hW_mem
  obtain ⟨V, hVc, hVcl, hY₀V, hVW⟩ := exists_isCompact_isClopen_between
    (isCompact_singleton (x := Y₀)) hWopen (Set.singleton_subset_iff.mpr hY₀W)
  have hY₀V' : Y₀ ∈ V := hY₀V (Set.mem_singleton Y₀)
  have hVU : V ⊆ U := hVW.trans (fun _ h => (hWU h).1)
  have hVpos : ∀ Y ∈ V, φ Y₀ / 2 < φ Y := fun Y hY => (hWU (hVW hY)).2
  -- Test function `f' = V.indicator (fun _ => c)` supported in `V ⊆ (closure conjOrbitSetW)ᶜ`.
  let f' : ↥L.soW → ℂ := V.indicator (fun _ => c)
  have hf' : IsTestFn f' := isTestFn_indicator_const c hVcl hVc
  have hpair := hτ.2.2.2 f' hf'
  -- The RHS orbital pairing vanishes identically.
  have hrhs : ∫ h : ↥L.SOW, (∫ Y : ↥L.soW, L.extW f ((((h⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW) *
      (Y : L.EndW) * (((h : ↥L.SOW) : L.EndWˣ) : L.EndW)) * f' Y ∂μ) ∂μH = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun h => ?_)
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun Y => ?_)
    by_cases hYV : Y ∈ V
    · have hYnS : Y ∉ closure (L.conjOrbitSetW (tsupport f)) := (hVU hYV).1
      have hconj : L.extW f ((((h⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW) *
          (Y : L.EndW) * (((h : ↥L.SOW) : L.EndWˣ) : L.EndW)) = 0 := by
        unfold extW
        split_ifs with hmem
        · refine image_eq_zero_of_notMem_tsupport fun hts => hYnS (subset_closure ?_)
          refine ⟨h, ⟨_, hmem⟩, hts, ?_⟩
          have e1 : (((h : L.EndWˣ) : L.EndW) * (((h⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW)) = 1 := by
            change ((h : L.EndWˣ) * (h : L.EndWˣ)⁻¹ : L.EndWˣ).val = 1
            rw [mul_inv_cancel]; rfl
          have e2 : (((h : L.EndWˣ) : L.EndW) * (((h⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW)) = 1 := e1
          calc (Y : L.EndW) = 1 * (Y : L.EndW) * 1 := by simp
            _ = (((h : L.EndWˣ) : L.EndW) * (((h⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW)) *
                (Y : L.EndW) * (((h : L.EndWˣ) : L.EndW) *
                  (((h⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW)) := by rw [e1]
            _ = ((h : L.EndWˣ) : L.EndW) * ((((h⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW) *
                (Y : L.EndW) * ((h : L.EndWˣ) : L.EndW)) *
                  (((h⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW) := by simp [mul_assoc]
        · rfl
      dsimp only
      rw [hconj, zero_mul]
      rfl
    · simp [f', Set.indicator_of_notMem hYV]
  rw [hrhs] at hpair
  -- On the LHS, the real part of the integral is strictly positive.
  have hint : Integrable (fun Y => τ Y * f' Y) μ := by
    have hcont : ContinuousOn (fun Y => τ Y * c) V :=
      (hτ.2.2.1.mono (fun Y hY => (hVU hY).2)).mul continuousOn_const
    have heq : (fun Y => τ Y * f' Y) = V.indicator (fun Y => τ Y * c) := by
      ext Y; by_cases hYV : Y ∈ V <;> simp [f', hYV]
    rw [heq]
    exact (hcont.integrableOn_compact hVc).integrable_indicator hVcl.isClosed.measurableSet
  have hre_zero : ∫ Y, (τ Y * f' Y).re ∂μ = 0 := by
    have hre1 : ∫ Y, (τ Y * f' Y).re ∂μ = (∫ Y, τ Y * f' Y ∂μ).re :=
      integral_re hint
    rw [hre1, hpair, Complex.zero_re]
  have hre_eq : ∫ Y, (τ Y * f' Y).re ∂μ = ∫ Y in V, φ Y ∂μ := by
    have heq : (fun Y => (τ Y * f' Y).re) = V.indicator φ := by
      ext Y; by_cases hYV : Y ∈ V <;> simp [f', φ, hYV]
    rw [heq, integral_indicator hVcl.isClosed.measurableSet]
  have hconst_le : ∫ _Y in V, (φ Y₀ / 2) ∂μ ≤ ∫ Y in V, φ Y ∂μ := by
    refine setIntegral_mono_on (integrableOn_const (hs := hVc.measure_lt_top.ne))
      ((Complex.continuous_re.comp_continuousOn
        ((hτ.2.2.1.mono (fun Y hY => (hVU hY).2)).mul continuousOn_const)).integrableOn_compact
        hVc)
      hVcl.isClosed.measurableSet fun Y hY => (hVpos Y hY).le
  have hpos_int : 0 < ∫ _Y in V, (φ Y₀ / 2) ∂μ := by
    rw [setIntegral_const, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos (hVcl.isOpen.measure_pos μ ⟨Y₀, hY₀V'⟩).ne'
      hVc.measure_lt_top.ne) (half_pos hφ0)
  linarith

/-- **Compact support modulo conjugation of `cThetaW` (and every germ of `θ_f`)**
(Waldspurger 2010 §5.3 Lemme, p. 1197; §6.1, p. 1205): for `W` and `V` not hyperbolic planes, if
`τ` satisfies `L.IsThetaFW1W ψ μH f τ`, then `cThetaW ψ τ Y = 0` for every semisimple `Y ∈ so(W)`
outside `closure ((tsupport f)^{SO(W)})`. -/
theorem cThetaW_eq_zero_of_isThetaFW1W_of_not_mem_closure_conj (hW : ¬ IsHypPlane L.QW)
    (hV : ¬ IsHypPlane L.QV) {μH : Measure ↥L.SOW} {f τ : ↥L.soW → ℂ}
    (hτ : L.IsThetaFW1W ψ μH f τ) {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (hnot : (⟨Y, hY⟩ : ↥L.soW) ∉ closure (L.conjOrbitSetW (tsupport f))) :
    L.cThetaW ψ τ Y = 0 :=
  L.germLie_soW_eq_zero_of_eqOn_zero_of_mem ψ hW hV isClosed_closure.isOpen_compl
    (fun _ hZ hreg => L.eq_zero_of_isThetaFW1W_of_not_mem_closure_conj ψ hτ hreg hZ)
    hY hnot hss (L.orbitH Y)

/-- **Compact support of `cThetaW ψ τ` on `L.lieTorusW T.1`** (`T : L.W1Torus`), when
`L.IsThetaFW1W ψ μH f τ` and `IsTestFn f` (neither `W` nor `V` a hyperbolic plane).  The
conjugation-invariant continuous function `Z ↦ ∑_i ‖(charpoly L_Z).coeff i‖` is bounded on the
compact set `tsupport f` by some `R`, hence also on `closure ((tsupport f)^{SO(W)})`; off this
bound `cThetaW ψ τ` vanishes, and on `L.lieTorusW T.1` (whose elements are semisimple,
`isSS_of_mem_lieTorusW`) the sublevel set `{‖coeff_i‖ ≤ R}` is compact
(`isCompact_setOf_charpoly_coeff_le`). -/
theorem exists_isCompact_cThetaW_eq_zero_lieTorusW (hW : ¬ IsHypPlane L.QW)
    (hV : ¬ IsHypPlane L.QV) {μH : Measure ↥L.SOW} {f τ : ↥L.soW → ℂ}
    (hf : IsTestFn f) (hτ : L.IsThetaFW1W ψ μH f τ) (T : L.W1Torus) :
    ∃ K : Set ↥(L.lieTorusW T.val), IsCompact K ∧
      ∀ Y ∉ K, L.cThetaW ψ τ (Y : L.EndW) = 0 := by
  classical
  have := isTopologicalRing_of_moduleTopology F L.EndW
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  set N := Module.finrank F L.EndW
  let g : L.EndW → ℝ := fun Z =>
    ∑ i ∈ Finset.range N, ‖(LinearMap.mulLeft F Z).charpoly.coeff i‖
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    (continuous_charpoly_coeff_of_continuous (LinearMap.id : L.EndW →ₗ[F] L.EndW)
      Function.injective_id (fun Z => LinearMap.mulLeft F Z)
      (fun v => continuous_id.mul continuous_const) i).norm
  obtain ⟨R, hR⟩ := (hf.2.image (hg.comp continuous_subtypeVal)).bddAbove
  have hgle : ∀ Y ∈ closure (L.conjOrbitSetW (tsupport f)), g (Y : L.EndW) ≤ R := by
    have hsub : L.conjOrbitSetW (tsupport f) ⊆ {Y : ↥L.soW | g (Y : L.EndW) ≤ R} := by
      rintro Y ⟨h, Z, hZ, hYZ⟩
      change g (Y : L.EndW) ≤ R
      have hgY : g (Y : L.EndW) = g (Z : L.EndW) := by
        simp only [g, hYZ]
        congr 1; ext i
        exact congrArg (fun p : Polynomial F => ‖p.coeff i‖)
          (GGPData.charpoly_mulLeft_units_conj (h : L.EndWˣ) (Z : L.EndW))
      rw [hgY]
      exact hR ⟨Z, hZ, rfl⟩
    exact closure_minimal hsub (isClosed_le (hg.comp continuous_subtypeVal) continuous_const)
  have hK' := isCompact_setOf_charpoly_coeff_le (L.lieTorusW T.val)
    (LinearMap.id : L.EndW →ₗ[F] L.EndW) (fun _ _ h => h)
    (fun Y hY => L.isSS_of_mem_lieTorusW T hY) R
  refine ⟨Subtype.val ⁻¹' {Y | Y ∈ L.lieTorusW T.val ∧ ∀ i < N,
    ‖(LinearMap.mulLeft F Y).charpoly.coeff i‖ ≤ R}, ?_, fun Y hYK => ?_⟩
  · rw [Subtype.isCompact_iff, Set.image_preimage_eq_inter_range, Subtype.range_coe]
    convert hK' using 1
    ext Y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe]
    tauto
  · refine L.cThetaW_eq_zero_of_isThetaFW1W_of_not_mem_closure_conj ψ hW hV hτ Y.property.1
      (L.isSS_of_mem_lieTorusW T Y.property) fun hmem => hYK ⟨Y.property, fun i hi => ?_⟩
    exact le_trans (Finset.single_le_sum (f := fun j =>
      ‖(LinearMap.mulLeft F (Y : L.EndW)).charpoly.coeff j‖)
      (fun j _ => norm_nonneg _) (Finset.mem_range.mpr hi)) (hgle ⟨Y.val, Y.property.1⟩ hmem)

/-- **`cThetaW ψ τ` has compact support on `L.lieTorusW T.1`** (`T : L.W1Torus`). -/
theorem hasCompactSupport_cThetaW_lieTorusW (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    {μH : Measure ↥L.SOW} {f τ : ↥L.soW → ℂ} (hf : IsTestFn f)
    (hτ : L.IsThetaFW1W ψ μH f τ) (T : L.W1Torus) :
    HasCompactSupport (fun Y : ↥(L.lieTorusW T.val) => L.cThetaW ψ τ (Y : L.EndW)) := by
  obtain ⟨K, hKc, hK0⟩ := L.exists_isCompact_cThetaW_eq_zero_lieTorusW ψ hW hV hf hτ T
  exact HasCompactSupport.of_support_subset_isCompact hKc fun Y hY => by
    by_contra hnK; exact hY (hK0 Y hnK)

end CompactSupport

end LuoDatum

end GSpinGGP
