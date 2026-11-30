/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.SOVRegularNil
import GSpinGGP.TraceFormula.LieHypW
import GSpinGGP.Literature.Luo
import GSpinGGP.TraceFormula.CThetaTransport
import GSpinGGP.Foundations.OrthogonalExp
import TauCeti.LinearAlgebra.JordanChevalley.AdjointPair

/-!
# Uniqueness of regular germs on `so(V)` when `W` is a hyperbolic plane

For a Luo datum `L` with `W` a hyperbolic plane, `V = W ⊕ D ⊕ Z` has a basis of Luo's shape with
`r + 1` hyperbolic pairs, so `V` is also the space `V'` of a Luo datum `L'` with `W' = 0`
(`sovDatum`).  Then `(SO(W') × SO(V'), so(W') ⊕ so(V'), B)` is `(SO(V), so(V), ½ tr)` up to the
algebra isomorphism `End V ≃ End W' × End V'` (`End W'` is the zero ring), and the uniqueness of
regular coefficients of local expansions (Harish-Chandra, `germLie_unique_SO`, applied to `L'`) is
transported to `(SO(V), so(V), bV)` (`germLie_unique_SOV`).
-/

noncomputable section

open Module Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## The Luo datum `L'` with `W' = 0` -/

section Datum

variable {L} (hW : IsHypPlane L.QW)

include hW in
theorem finrank_V_of_isHypPlane : finrank F L.V = 2 * (L.r + 1) + 1 := by
  have h := hW.1
  rw [finrank_prod, h, finrank_fin_fun]
  ring

/-- `F^{2(r+1)+1} ≃ V` (any linear isomorphism). -/
def splitEquiv : (Fin (2 * (L.r + 1) + 1) → F) ≃ₗ[F] L.V :=
  LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun, finrank_V_of_isHypPlane hW])

/-- Luo's vectors for `V` with `r + 1` hyperbolic pairs: `z_i` for `|i| ≤ r`, and a hyperbolic pair
`(f, 2 f')` of `W` (`polar f f' = 1`) at `±(r + 1)`. -/
def hypVec (i : ℤ) : L.V :=
  if |i| ≤ L.r then L.zV i
  else if i = L.r + 1 then ((exists_hypPair_W hW).choose, 0)
  else if i = -(L.r + 1) then ((2 : F) • (exists_hypPair_W hW).choose_spec.choose, 0)
  else 0

theorem hypVec_of_abs_le {i : ℤ} (hi : |i| ≤ L.r) : hypVec hW i = L.zV i := by
  simp [hypVec, hi]

theorem hypVec_top : hypVec hW (L.r + 1) = ((exists_hypPair_W hW).choose, 0) := by
  have : ¬ |((L.r : ℤ) + 1)| ≤ L.r := by rw [abs_of_nonneg (by omega)]; omega
  simp only [hypVec, this, ↓reduceIte]

theorem hypVec_bot :
    hypVec hW (-(L.r + 1)) = ((2 : F) • (exists_hypPair_W hW).choose_spec.choose, 0) := by
  have h1 : ¬ |(-((L.r : ℤ) + 1))| ≤ L.r := by rw [abs_neg, abs_of_nonneg (by omega)]; omega
  have h2 : -((L.r : ℤ) + 1) ≠ L.r + 1 := by omega
  simp only [hypVec, h1, h2, ↓reduceIte]

theorem bform_hypVec (i j : ℤ) (hi : |i| ≤ L.r + 1) (hj : |j| ≤ L.r + 1) :
    bform L.QV (hypVec hW i) (hypVec hW j) =
      if i + j = 0 then (if i = 0 then L.QZ (L.z 0) else 1) else 0 := by
  obtain ⟨hf, hf', hp⟩ := (exists_hypPair_W hW).choose_spec.choose_spec
  set f := (exists_hypPair_W hW).choose
  set f' := (exists_hypPair_W hW).choose_spec.choose
  have hp' : QuadraticMap.polar L.QW f f' = 1 := hp
  have h12 : bform L.QW f ((2 : F) • f') = 1 := by
    rw [map_smul, smul_eq_mul, ← polar_eq_two_mul_bform, hp']
  have h21 : bform L.QW ((2 : F) • f') f = 1 := by rw [bform_comm, h12]
  have h11 : bform L.QW f f = 0 := by rw [bform_self, hf]
  have h22 : bform L.QW ((2 : F) • f') ((2 : F) • f') = 0 := by
    rw [bform_self, QuadraticMap.map_smul, hf', smul_zero]
  have hcases : ∀ k : ℤ, |k| ≤ L.r + 1 → |k| ≤ L.r ∨ k = L.r + 1 ∨ k = -(L.r + 1) := by
    intro k hk
    rw [abs_le] at hk ⊢
    omega
  have hz : ∀ k : ℤ, -L.r ≤ k → k ≤ L.r → ∀ w : L.W, bform L.QV (L.zV k) (w, 0) = 0 ∧
      bform L.QV (w, 0) (L.zV k) = 0 := fun k _ _ w => by simp [zV]
  rcases hcases i hi with hi' | rfl | rfl <;> rcases hcases j hj with hj' | rfl | rfl
  · rw [hypVec_of_abs_le hW hi', hypVec_of_abs_le hW hj', bform_zV, L.gram i j hi' hj']
  · have := abs_le.mp hi'
    rw [hypVec_of_abs_le hW hi', hypVec_top, ite_eq_right (by omega)]
    exact (hz i this.1 this.2 _).1
  · have := abs_le.mp hi'
    rw [hypVec_of_abs_le hW hi', hypVec_bot, ite_eq_right (by omega)]
    exact (hz i this.1 this.2 _).1
  · have := abs_le.mp hj'
    rw [hypVec_of_abs_le hW hj', hypVec_top, ite_eq_right (by omega)]
    exact (hz j this.1 this.2 _).2
  · rw [hypVec_top, ite_eq_right (by omega), bform_prod]
    simp only [map_zero, add_zero]
    exact h11
  · rw [hypVec_top, hypVec_bot, ite_eq_left (by omega), ite_eq_right (by omega), bform_prod]
    simp only [map_zero, add_zero]
    exact h12
  · have := abs_le.mp hj'
    rw [hypVec_of_abs_le hW hj', hypVec_bot, ite_eq_right (by omega)]
    exact (hz j this.1 this.2 _).2
  · rw [hypVec_top, hypVec_bot, ite_eq_left (by omega), ite_eq_right (by omega), bform_prod]
    simp only [map_zero, add_zero]
    exact h21
  · rw [hypVec_bot, ite_eq_right (by omega), bform_prod]
    simp only [map_zero, add_zero]
    exact h22

/-- **The Luo datum with `W' = 0` and `V' = V`** (`r' = r + 1`), for `W` a hyperbolic plane. -/
def sovDatum : LuoDatum F where
  m := 0
  QW := 0
  nondeg := by
    rw [IsNondeg]
    exact ⟨fun x _ => Subsingleton.elim _ _, fun x _ => Subsingleton.elim _ _⟩
  r := L.r + 1
  QZ := L.QV.comp (splitEquiv hW).toLinearMap
  z i := (splitEquiv hW).symm (hypVec hW i)
  gram i j hi hj := by
    have e : ∀ a b, bform (L.QV.comp (splitEquiv hW).toLinearMap) ((splitEquiv hW).symm a)
        ((splitEquiv hW).symm b) = bform L.QV a b := fun a b => by
      simp [bform, QuadraticMap.associated_comp]
    rw [e, bform_hypVec hW i j (by exact_mod_cast hi) (by exact_mod_cast hj)]
    simp [QuadraticMap.comp_apply, hypVec_of_abs_le hW (show |(0 : ℤ)| ≤ L.r by simp), zV]
  aniso := by
    simp only [QuadraticMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      hypVec_of_abs_le hW (show |(0 : ℤ)| ≤ L.r by simp), zV, QuadraticMap.prod_apply,
      map_zero, zero_add]
    exact L.aniso

end Datum

/-! ## Hypotheses on `(SO(V), so(V), ½ tr)` -/

section SOVFacts

/-- Conjugation by `SO(V)(F)` preserves `so(V)`. -/
theorem conj_mem_soV : ∀ g ∈ L.SOV, ∀ Y ∈ L.soV,
    ((g : L.EndVˣ) : L.EndV) * Y * ((g⁻¹ : L.EndVˣ) : L.EndV) ∈ L.soV := by
  intro g hg Y hY
  have h := conj_mem_skewAdjoint (u := g⁻¹) (inv_mem hg) hY
  have e : ((g⁻¹⁻¹ : L.EndVˣ) : L.EndV) = (g : L.EndV) := congrArg Units.val (inv_inv g)
  change ((g⁻¹⁻¹ : L.EndVˣ) : L.EndV) * Y * ((g⁻¹ : L.EndVˣ) : L.EndV) ∈ L.soV at h
  rwa [e] at h

/-- **`e^Y ∈ SO(V)` for `Y ∈ so(V)` near `0`.** -/
theorem eventually_exists_SOV_eq_expA :
    ∀ᶠ Y in 𝓝 (0 : L.EndV), Y ∈ L.soV → ∃ g ∈ L.SOV, (g : L.EndV) = expA F Y := by
  letI : TopologicalSpace (Module.End F L.V) := L.instTopologicalSpaceEndV
  haveI : IsModuleTopology F (Module.End F L.V) := ⟨rfl⟩
  obtain ⟨Ui, hUi, hinv⟩ := expA_mul_expA_neg F (A := L.EndV)
  have hneg : ∀ᶠ Y in 𝓝 (0 : L.EndV), -Y ∈ Ui :=
    (continuous_neg.tendsto' (0 : L.EndV) 0 neg_zero).eventually hUi
  have h1 := eventually_isOrthogonal_expA (F := F) (U := L.V) (bform L.QV)
  have h2 := eventually_det_expA_eq_one (F := F) (U := L.V) L.isNondeg_QV
  filter_upwards [h1, h2, hUi, hneg] with Y hY1 hY2 hY3 hY4 hY
  have hskew : LinearMap.IsAdjointPair (bform L.QV) (bform L.QV) ⇑(L.asV Y) ⇑(-(L.asV Y)) :=
    (LinearMap.mem_skewAdjointSubmodule (B := bform L.QV) (L.asV Y)).1 hY
  have e1 : expA F Y * expA F (-Y) = 1 := hinv Y hY3
  have e2 : expA F (-Y) * expA F Y = 1 := by
    have := hinv (-Y) hY4; rwa [neg_neg] at this
  refine ⟨⟨expA F Y, expA F (-Y), e1, e2⟩, ⟨fun w => ?_, ?_⟩, rfl⟩
  · change L.QV ((expA F Y : Module.End F L.V) w) = L.QV w
    rw [← bform_self, ← bform_self (Q := L.QV) w]
    exact hY1 hskew w w
  · exact hY2 hskew

/-- **The logarithm of `SO(V)(F)` near `1` lies in `so(V)`.** -/
theorem eventually_mem_soV_of_expA_mem :
    ∀ᶠ Y in 𝓝 (0 : L.EndV), ∀ g ∈ L.SOV, ((g : L.EndVˣ) : L.EndV) = expA F Y → Y ∈ L.soV := by
  letI : TopologicalSpace (Module.End F L.V) := L.instTopologicalSpaceEndV
  haveI : IsModuleTopology F (Module.End F L.V) := ⟨rfl⟩
  have hsk := eventually_isAdjointPair_neg_of_isOrthogonal_expA (F := F) (U := L.V) (bform L.QV)
  filter_upwards [hsk] with Y hY g hg hgY
  change L.asV Y ∈ (bform L.QV).skewAdjointSubmodule
  rw [LinearMap.mem_skewAdjointSubmodule]
  refine hY ?_
  have := isOrthogonal_of_mem_SOu hg
  change (bform L.QV).IsOrthogonal (L.asV (expA F Y))
  rw [← hgY]
  exact this

/-- **Orbit measures on centralizers in `so(V)` are unique.** -/
theorem isOrbitMeasure_unique_soV (X : L.EndV) {b : LinearMap.BilinForm F L.EndV}
    {ψ : NontrivialAddChar F}
    {O : NilOrbit (lieGrpCentralizer L.SOV X) (lieCentralizer L.soV X)}
    {μ ν : MeasureTheory.Measure ↥(lieCentralizer L.soV X)}
    (hμ : IsOrbitMeasure (lieGrpCentralizer L.SOV X) (lieCentralizer L.soV X) b ψ O μ)
    (hν : IsOrbitMeasure (lieGrpCentralizer L.SOV X) (lieCentralizer L.soV X) b ψ O ν) :
    μ = ν :=
  isOrbitMeasure_unique_lieCentralizer L.conj_mem_soV L.eventually_exists_SOV_eq_expA
    L.eventually_mem_soV_of_expA_mem X hμ hν

end SOVFacts

/-! ## The regular semisimple set of `so(V)` is open -/

section Open

theorem mem_lieCentralizer_soV_zero_iff {X : L.EndV} (hX : X = 0) (N M : L.EndV) :
    M ∈ lieCentralizer (lieCentralizer L.soV X) N ↔ L.asV M ∈ soCent L.QV (L.asV N) := by
  rw [← L.lieCentralizer_soV_zero_eq hX N, Submodule.mem_map_equiv]
  rfl

/-- **The clauses for `so(V)_Z`**, `Z ∈ so(V)` semisimple: `⌊dim V/2⌋ ≤ dim so(V)_Z`; equality iff
`so(V)_Z` is abelian; and then `0` is its only nilpotent element (`jointClauses_of_charZero` for
the pair `(1, Z)`). -/
theorem soV_clauses {X : L.EndV} (hX : X = 0) {Z : L.EndV} (hZ : Z ∈ lieCentralizer L.soV X)
    (hs : IsSS F Z) :
    finrank F L.V / 2 ≤ finrank F ↥(lieCentralizer (lieCentralizer L.soV X) Z) ∧
    (finrank F ↥(lieCentralizer (lieCentralizer L.soV X) Z) = finrank F L.V / 2 ↔
      IsLieAbelian ↥(lieCentralizer (lieCentralizer L.soV X) Z)) ∧
    (finrank F ↥(lieCentralizer (lieCentralizer L.soV X) Z) = finrank F L.V / 2 →
      ∀ N ∈ lieCentralizer (lieCentralizer L.soV X) Z, IsNilpotent N → N = 0) := by
  have hskew := (L.mem_soV_iff).mp (mem_lieCentralizer.mp hZ).1
  have hcl := jointClauses_of_charZero (Q := L.QV) (P := 1) (N := L.asV Z) L.isNondeg_QV
    (fun u w => rfl) (Module.End.isSemisimple_id) (fun u w => by
      rw [hskew u w, Pi.neg_apply, map_neg])
    ((isSS_iff_isSemisimple (X := L.asV Z)).mp hs) (Commute.one_right _) (map_one _)
  have hinf : soCent L.QV 1 ⊓ soCent L.QV (L.asV Z) = soCent L.QV (L.asV Z) :=
    inf_eq_right.mpr fun M hM => mem_soCent.mpr ⟨(mem_soCent.mp hM).1, by rw [mul_one, one_mul]⟩
  unfold JointClauses at hcl
  rw [hinf] at hcl
  obtain ⟨l, ab, nil, -⟩ := hcl
  rw [L.finrank_lieCentralizer_soV_zero hX Z]
  refine ⟨l, ⟨fun he => ?_, fun h => ab.2 fun M₁ h₁ M₂ h₂ => ?_⟩, fun he N hN hn => ?_⟩
  · rw [isLieAbelian_iff_forall_commute]
    intro M₁ h₁ M₂ h₂
    exact (ab.1 he _ ((L.mem_lieCentralizer_soV_zero_iff hX Z M₁).mp h₁) _
      ((L.mem_lieCentralizer_soV_zero_iff hX Z M₂).mp h₂)).eq
  · rw [isLieAbelian_iff_forall_commute] at h
    exact h (L.ofV M₁) ((L.mem_lieCentralizer_soV_zero_iff hX Z _).mpr h₁) (L.ofV M₂)
      ((L.mem_lieCentralizer_soV_zero_iff hX Z _).mpr h₂)
  · exact nil he _ ((L.mem_lieCentralizer_soV_zero_iff hX Z N).mp hN) hn

/-- **The regular semisimple set of `so(V)` is open.** Near a regular semisimple `Z₀`,
`dim ker (ad Z)^D ≤ dim ker (ad Z₀)^D = dim so(V)_{Z₀} = ⌊dim V/2⌋` (semicontinuity). For a
Jordan decomposition `Z = s + n` (`exists_jordan_algebra`; `s` is skew,
`LinearMap.IsSkewAdjoint.of_isSemisimple_of_add`), `so(V)_s ⊆ ker (ad Z)^D`, so
`dim so(V)_s = ⌊dim V/2⌋` (`soV_clauses`): then `so(V)_s` is abelian and its nilpotent element
`n` is `0`, so `Z = s` is regular semisimple.  (As `isOpen_setOf_isRegularSS_lieCentralizer`.) -/
theorem isOpen_setOf_isRegularSS_soV {X : L.EndV} (hX : X = 0) :
    IsOpen {Z : ↥(lieCentralizer L.soV X) |
      IsRegularSS (lieCentralizer L.soV X) (Z : L.EndV)} := by
  set 𝔩 := lieCentralizer L.soV X
  set D := finrank F L.EndV
  let ad : L.EndV → Module.End F L.EndV := fun Y => LieAlgebra.ad F L.EndV Y
  let f : ↥𝔩 → (↥𝔩.toSubmodule →ₗ[F] L.EndV) := fun Z =>
    (ad (Z : L.EndV) ^ D) ∘ₗ 𝔩.toSubmodule.subtype
  have hc : ∀ (k : ℕ) (w : L.EndV), Continuous fun Y : L.EndV => (ad Y ^ k) w := by
    intro k
    induction k with
    | zero => intro w; exact continuous_const
    | succ k ih =>
      intro w
      simp only [pow_succ', mul_apply_eq_comp, ad, LieAlgebra.ad_apply, Ring.lie_def]
      exact (continuous_id.mul (ih w)).sub ((ih w).mul continuous_id)
  have hf : ∀ v, Continuous fun Z : ↥𝔩 => f Z v := fun v =>
    (hc D v).comp continuous_subtypeVal
  have hker : ∀ Z : ↥𝔩, finrank F (LinearMap.ker (f Z)) =
      finrank F ↥(𝔩.toSubmodule ⊓ LinearMap.ker (ad (Z : L.EndV) ^ D)) := by
    intro Z
    rw [← Submodule.finrank_map_subtype_eq 𝔩.toSubmodule, LinearMap.ker_comp,
      Submodule.map_comap_subtype]
  haveI : Nontrivial L.V := Module.nontrivial_of_finrank_pos (R := F) (by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]; omega)
  haveI : Nontrivial L.EndV := inferInstanceAs (Nontrivial (Module.End F L.V))
  have hD : 0 < D := Module.finrank_pos
  have hlie : ∀ Y, finrank F (lieCentralizer 𝔩 Y) =
      finrank F ↥(𝔩.toSubmodule ⊓ LinearMap.ker (ad Y)) := fun Y => by
    rw [← lieCentralizer_toSubmodule_eq]; rfl
  rw [isOpen_iff_mem_nhds]
  intro Z₀ hZ₀
  obtain ⟨hss₀, hab₀⟩ := hZ₀
  have hcl₀ := L.soV_clauses hX Z₀.property hss₀
  have h₀ : finrank F (LinearMap.ker (f Z₀)) = finrank F L.V / 2 := by
    rw [hker, ker_pow_eq_ker_of_isSemisimple
      (LieAlgebra.ad_isSemisimple_of_isSemisimple_mulLeft hss₀) hD, ← hlie]
    exact hcl₀.2.1.mpr hab₀
  filter_upwards [eventually_finrank_ker_le f hf Z₀] with Z hZ
  rw [h₀] at hZ
  -- a skew Jordan decomposition `Z = s + n`
  have hZs : (Z : L.EndV) ∈ L.soV := (mem_lieCentralizer.mp Z.property).1
  have hZskew : LinearMap.IsAdjointPair (bform L.QV) (bform L.QV) (L.asV Z) (-(L.asV Z)) :=
    fun u w => by rw [(L.mem_soV_iff).mp hZs u w, Pi.neg_apply, map_neg]
  obtain ⟨s, hs, n₁, hn₁, hss, hnil, hZsn₁⟩ := exists_jordan_algebra (F := F) (L.asV Z)
  have hn₁s : Commute n₁ s := Algebra.commute_of_mem_adjoin_singleton_of_commute hs
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hn₁ (Commute.refl _)).symm
  have e : n₁ + s = L.asV Z := by rw [hZsn₁, add_comm s n₁]
  have hsskew : LinearMap.IsAdjointPair (bform L.QV) (bform L.QV) s (-s) :=
    LinearMap.IsSkewAdjoint.of_isSemisimple_of_add L.isNondeg_QV.2 hn₁s hnil
      (isSS_iff_isSemisimple.mp hss) (by rw [e]; exact hZskew)
  replace hnil : IsNilpotent (L.asV Z - s) := by rwa [← e, add_sub_cancel_right]
  set n : L.EndV := (Z : L.EndV) - L.ofV s with hn_def
  have hZsn : (Z : L.EndV) = L.ofV s + n := by rw [hn_def, add_sub_cancel]
  have hsZ : Commute (Z : L.EndV) (L.ofV s) :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hs (Commute.refl _)
  have hsn : Commute (L.ofV s) n := by
    rw [hn_def]; exact (hsZ.symm.sub_right (Commute.refl _))
  have hsL : L.ofV s ∈ 𝔩 := by
    refine mem_lieCentralizer.mpr ⟨(L.mem_soV_iff).mpr fun u w => ?_, by
      rw [hX, zero_mul, mul_zero]⟩
    change bform L.QV (s u) w = -bform L.QV u (s w)
    rw [hsskew u w, Pi.neg_apply, map_neg]
  have hnL : n ∈ 𝔩 := 𝔩.sub_mem Z.property hsL
  obtain ⟨k, hk⟩ := hnil
  -- `so(V)_s ⊆ ker (ad Z)^D`
  have hle : finrank F (lieCentralizer 𝔩 (L.ofV s)) ≤ finrank F L.V / 2 := by
    refine le_trans ?_ ((hker Z).symm.trans_le hZ)
    rw [hlie]
    refine Submodule.finrank_mono (inf_le_inf_left _ ?_)
    have had : ad (Z : L.EndV) = ad (L.ofV s) + ad n := by
      simp only [ad, hZsn, map_add]
    rw [had]
    exact ker_le_ker_pow_add (LieAlgebra.commute_ad_of_commute hsn)
      (LieAlgebra.ad_nilpotent_of_nilpotent ⟨k, hk⟩)
  have hcl := L.soV_clauses hX hsL hss
  have heq : finrank F (lieCentralizer 𝔩 (L.ofV s)) = finrank F L.V / 2 := le_antisymm hle hcl.1
  have hn0 : n = 0 := hcl.2.2 heq n (mem_lieCentralizer.mpr ⟨hnL, hsn.eq⟩) ⟨k, hk⟩
  change IsRegularSS 𝔩 (Z : L.EndV)
  rw [hZsn, hn0, add_zero]
  exact ⟨hss, hcl.2.1.mp heq⟩

end Open

/-! ## `(SO(V), so(V), ½ tr) ≃ (SO(W') × SO(V'), so(W') ⊕ so(V'), B)` -/

section Iso

variable {L} (hW : IsHypPlane L.QW)

instance subsingleton_W_sovDatum : Subsingleton (sovDatum hW).W :=
  ⟨fun _ _ => funext fun i => (show Fin 0 from i).elim0⟩

instance subsingleton_EndW_sovDatum : Subsingleton (Module.End F (sovDatum hW).W) :=
  ⟨fun _ _ => LinearMap.ext fun _ => Subsingleton.elim _ _⟩

/-- `V' = W' × F^{2(r+1)+1} ≃ V`, `(w, x) ↦ e x`. -/
def sovEquiv : (sovDatum hW).V ≃ₗ[F] L.V where
  toFun x := splitEquiv hW x.2
  invFun v := (0, (splitEquiv hW).symm v)
  map_add' x y := map_add (splitEquiv hW) x.2 y.2
  map_smul' c x := map_smul (splitEquiv hW) c x.2
  left_inv x := Prod.ext (Subsingleton.elim _ _) ((splitEquiv hW).symm_apply_apply x.2)
  right_inv v := (splitEquiv hW).apply_symm_apply v

theorem QV_sovEquiv (x : (sovDatum hW).V) : L.QV (sovEquiv hW x) = (sovDatum hW).QV x := by
  change L.QV (splitEquiv hW x.2) = (0 : QuadraticForm F (sovDatum hW).W) x.1 +
    L.QV ((splitEquiv hW) x.2)
  simp

theorem bform_sovEquiv (x y : (sovDatum hW).V) :
    bform L.QV (sovEquiv hW x) (sovEquiv hW y) = bform (sovDatum hW).QV x y := by
  simp only [bform, QuadraticMap.associated_apply, ← map_add, QV_sovEquiv]

/-- **The algebra isomorphism `End V ≃ End W' × End V'`**, `Y ↦ (0, e⁻¹ Y e)`. -/
def sovAlgEquiv : L.EndV ≃ₐ[F] (sovDatum hW).Amb :=
  letI : Unique (Module.End F (sovDatum hW).W) := uniqueOfSubsingleton 0
  ((sovEquiv hW).conjAlgEquiv F).symm.trans AlgEquiv.uniqueProd.symm

theorem sndA_sovAlgEquiv (Y : L.EndV) :
    (sovDatum hW).sndA (sovAlgEquiv hW Y) =
      (sovEquiv hW).symm.toLinearMap ∘ₗ L.asV Y ∘ₗ (sovEquiv hW).toLinearMap := rfl

theorem sovAlgEquiv_mem_lie_iff (Y : L.EndV) :
    sovAlgEquiv hW Y ∈ (sovDatum hW).lie ↔ Y ∈ L.soV := by
  rw [mem_lie, mem_soV_iff]
  have h1 : (sovDatum hW).fstA (sovAlgEquiv hW Y) ∈
      skewAdjointLieSubalgebra (bform (sovDatum hW).QW) := by
    change _ ∈ (bform (sovDatum hW).QW).skewAdjointSubmodule
    rw [LinearMap.mem_skewAdjointSubmodule]
    intro x y
    rw [Subsingleton.elim x 0]
    simp
  change _ ∧ _ ∈ (bform (sovDatum hW).QV).skewAdjointSubmodule ↔ _
  rw [LinearMap.mem_skewAdjointSubmodule, sndA_sovAlgEquiv]
  refine ⟨fun h u w => ?_, fun h => ⟨h1, fun x y => ?_⟩⟩
  · have := h.2 ((sovEquiv hW).symm u) ((sovEquiv hW).symm w)
    rw [← bform_sovEquiv, ← bform_sovEquiv] at this
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      Pi.neg_apply, map_neg] at this
    exact this
  · rw [← bform_sovEquiv, ← bform_sovEquiv]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      Pi.neg_apply, map_neg]
    exact h (sovEquiv hW x) (sovEquiv hW y)

theorem sovAlgEquiv_mem_Gbar_iff (u : L.EndVˣ) (v : (sovDatum hW).Ambˣ)
    (huv : (v : (sovDatum hW).Amb) = sovAlgEquiv hW u) : v ∈ (sovDatum hW).Gbar ↔ u ∈ L.SOV := by
  have hsnd : (((sovDatum hW).unitSnd v : (Module.End F (sovDatum hW).V)ˣ) :
      Module.End F (sovDatum hW).V) =
      (sovEquiv hW).symm.toLinearMap ∘ₗ L.asV (u : L.EndV) ∘ₗ (sovEquiv hW).toLinearMap := by
    change (sovDatum hW).sndA (v : (sovDatum hW).Amb) = _
    rw [huv, sndA_sovAlgEquiv]
  have hfst : ((sovDatum hW).unitFst v) ∈ SOu (sovDatum hW).QW :=
    ⟨fun x => by rw [Subsingleton.elim x 0]; simp, LinearMap.det_eq_one_of_subsingleton _⟩
  have hdet : LinearMap.det ((sovEquiv hW).symm.toLinearMap ∘ₗ L.asV (u : L.EndV) ∘ₗ
      (sovEquiv hW).toLinearMap) = LinearMap.det (L.asV (u : L.EndV)) := by
    have := LinearMap.det_conj (L.asV (u : L.EndV)) (sovEquiv hW).symm
    rwa [LinearEquiv.symm_symm] at this
  have hQ : ∀ x, (sovDatum hW).QV (((sovDatum hW).unitSnd v : Module.End F (sovDatum hW).V) x) =
      L.QV (L.asV (u : L.EndV) (sovEquiv hW x)) := fun x => by
    rw [hsnd, ← QV_sovEquiv]
    simp
  change ((sovDatum hW).unitFst v ∈ SOu _ ∧ (sovDatum hW).unitSnd v ∈ SOu _) ↔ u ∈ SOu L.QV
  refine ⟨fun ⟨_, h2, h3⟩ => ⟨fun w => ?_, ?_⟩, fun ⟨h2, h3⟩ => ⟨hfst, fun x => ?_, ?_⟩⟩
  · have := h2 ((sovEquiv hW).symm w)
    change (sovDatum hW).QV (((sovDatum hW).unitSnd v : Module.End F (sovDatum hW).V) _) = _
      at this
    rw [hQ, ← QV_sovEquiv, LinearEquiv.apply_symm_apply] at this
    exact this
  · have := h3
    change LinearMap.det (((sovDatum hW).unitSnd v : Module.End F (sovDatum hW).V)) = 1 at this
    rw [hsnd, hdet] at this
    exact this
  · change (sovDatum hW).QV (((sovDatum hW).unitSnd v : Module.End F (sovDatum hW).V) x) = _
    rw [hQ, ← QV_sovEquiv]
    exact h2 (sovEquiv hW x)
  · change LinearMap.det (((sovDatum hW).unitSnd v : Module.End F (sovDatum hW).V)) = 1
    rw [hsnd, hdet]
    exact h3

theorem traceForm_sovAlgEquiv (Y Z : L.EndV) :
    (sovDatum hW).traceForm (sovAlgEquiv hW Y) (sovAlgEquiv hW Z) = L.bV Y Z := by
  have h0 : (sovDatum hW).fstA (sovAlgEquiv hW Y) * (sovDatum hW).fstA (sovAlgEquiv hW Z) = 0 :=
    Subsingleton.elim _ _
  simp only [traceForm, LinearMap.mk₂_apply, h0, map_zero, zero_add, sndA_sovAlgEquiv]
  have e : ((sovEquiv hW).symm.toLinearMap ∘ₗ L.asV Y ∘ₗ (sovEquiv hW).toLinearMap) *
      ((sovEquiv hW).symm.toLinearMap ∘ₗ L.asV Z ∘ₗ (sovEquiv hW).toLinearMap) =
      (sovEquiv hW).symm.conj (L.asV Y * L.asV Z) := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearEquiv.conj_apply, mul_apply_eq_comp, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm]
  rw [e, LinearMap.trace_conj']
  simp only [bV, invOf_eq_inv]
  rfl

/-- **`Ψ⁻¹ : End W' × End V' → End V` is an isomorphism of descent data** at `Ψ X` and `X`
(`CentralizerIso.ofSubalgebra` for the algebra isomorphism `Ψ⁻¹`). -/
def sovCentralizerIso (X : L.EndV) :
    CentralizerIso (lieGrpCentralizer (sovDatum hW).Gbar (sovAlgEquiv hW X))
      (lieCentralizer (sovDatum hW).lie (sovAlgEquiv hW X)) (sovDatum hW).traceForm
      (lieGrpCentralizer L.SOV X) (lieCentralizer L.soV X) L.bV 1 1 :=
  CentralizerIso.ofSubalgebra ⊤ ⊤ (sovAlgEquiv hW).symm.toLinearMap (sovAlgEquiv hW).toLinearMap
    (fun _ _ => trivial) (fun _ _ => trivial) (map_one (sovAlgEquiv hW).symm)
    (fun a _ c _ => map_mul (sovAlgEquiv hW).symm a c)
    (fun a _ => (sovAlgEquiv hW).apply_symm_apply a)
    (fun a _ => (sovAlgEquiv hW).symm_apply_apply a)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun Y hY => by
      rw [mem_lieCentralizer_units_one] at hY ⊢
      obtain ⟨hY𝔤, hXY⟩ := mem_lieCentralizer.mp hY
      refine mem_lieCentralizer.mpr ⟨(sovAlgEquiv_mem_lie_iff hW _).mp ?_, ?_⟩
      · change sovAlgEquiv hW ((sovAlgEquiv hW).symm Y) ∈ _
        rwa [AlgEquiv.apply_symm_apply]
      · have h := congrArg (sovAlgEquiv hW).symm hXY
        simp only [map_mul, AlgEquiv.symm_apply_apply] at h
        exact h)
    (fun Y hY => by
      rw [mem_lieCentralizer_units_one] at hY ⊢
      obtain ⟨hY𝔤, hXY⟩ := mem_lieCentralizer.mp hY
      refine mem_lieCentralizer.mpr ⟨(sovAlgEquiv_mem_lie_iff hW _).mpr hY𝔤, ?_⟩
      change sovAlgEquiv hW X * sovAlgEquiv hW Y = sovAlgEquiv hW Y * sovAlgEquiv hW X
      rw [← map_mul, ← map_mul, hXY])
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun u hu v hv => by
      rw [grpCentralizer_one] at hu ⊢
      have huv : (u : (sovDatum hW).Amb) = sovAlgEquiv hW v := by
        rw [hv]; exact ((sovAlgEquiv hW).apply_symm_apply _).symm
      refine ⟨(sovAlgEquiv_mem_Gbar_iff hW v u huv).mp hu.1, ?_⟩
      have h := congrArg (sovAlgEquiv hW).symm hu.2
      simp only [map_mul, AlgEquiv.symm_apply_apply, huv] at h
      exact h)
    (fun v hv u hu => by
      rw [grpCentralizer_one] at hv ⊢
      refine ⟨(sovAlgEquiv_mem_Gbar_iff hW v u hu).mpr hv.1, ?_⟩
      rw [hu]
      change sovAlgEquiv hW v * sovAlgEquiv hW X = sovAlgEquiv hW X * sovAlgEquiv hW v
      rw [← map_mul, ← map_mul, hv.2])
    (fun Y _ Z _ => by
      rw [← traceForm_sovAlgEquiv hW]
      simp)

/-- `bV` is invariant: `bV([X, Y], Z) = bV(X, [Y, Z])`. -/
theorem bV_invariant (X Y Z : L.EndV) : L.bV (X * Y - Y * X) Z = L.bV X (Y * Z - Z * Y) := by
  have e : LinearMap.trace F L.V (L.asV Y * (L.asV X * L.asV Z)) =
      LinearMap.trace F L.V (L.asV X * (L.asV Z * L.asV Y)) := by
    rw [LinearMap.trace_mul_comm, mul_assoc]
  change ⅟(2 : F) • LinearMap.trace F L.V ((L.asV X * L.asV Y - L.asV Y * L.asV X) * L.asV Z) =
    ⅟(2 : F) • LinearMap.trace F L.V (L.asV X * (L.asV Y * L.asV Z - L.asV Z * L.asV Y))
  rw [sub_mul, mul_sub, map_sub, map_sub, mul_assoc, mul_assoc, e, ← mul_assoc]

theorem bV_comm (Y Z : L.EndV) : L.bV Y Z = L.bV Z Y := by
  change ⅟(2 : F) • LinearMap.trace F L.V (L.asV Y * L.asV Z) =
    ⅟(2 : F) • LinearMap.trace F L.V (L.asV Z * L.asV Y)
  rw [LinearMap.trace_mul_comm]

/-- **`bV` is nondegenerate on `so(V)`** (transported from `so(W') ⊕ so(V')`,
`restrictForm_lie_traceForm_nondegenerate`). -/
theorem restrictForm_soV_nondegenerate (hW : IsHypPlane L.QW) :
    (restrictForm L.soV L.bV).Nondegenerate := by
  have hnd' := (sovDatum hW).restrictForm_lie_traceForm_nondegenerate (sovDatum hW).isNondeg_QV
  have key : ∀ Y : ↥L.soV, (∀ Z : ↥L.soV, restrictForm L.soV L.bV Y Z = 0) → Y = 0 := by
    intro Y hY
    have hΨY : sovAlgEquiv hW Y ∈ (sovDatum hW).lie := (sovAlgEquiv_mem_lie_iff hW _).mpr Y.property
    have h0 := hnd'.1 ⟨_, hΨY⟩ fun Z' => by
      have hZ : (sovAlgEquiv hW).symm Z' ∈ L.soV := (sovAlgEquiv_mem_lie_iff hW _).mp (by
        rw [AlgEquiv.apply_symm_apply]; exact Z'.property)
      change (sovDatum hW).traceForm (sovAlgEquiv hW Y) Z' = 0
      rw [← (sovAlgEquiv hW).apply_symm_apply (Z' : (sovDatum hW).Amb), traceForm_sovAlgEquiv]
      exact hY ⟨_, hZ⟩
    have h1 : sovAlgEquiv hW (Y : L.EndV) = sovAlgEquiv hW 0 := by
      rw [map_zero]; exact congrArg Subtype.val h0
    exact Subtype.ext ((sovAlgEquiv hW).injective h1)
  refine ⟨key, fun Z hZ => key Z fun Y => ?_⟩
  change L.bV Z Y = 0
  rw [bV_comm]
  exact hZ Y

theorem restrictForm_lieCentralizer_soV_nondegenerate (hW : IsHypPlane L.QW) {X : L.EndV}
    (hX : X ∈ L.soV) (hss : IsSS F X) :
    (restrictForm (lieCentralizer L.soV X) L.bV).Nondegenerate :=
  restrictForm_lieCentralizer_nondegenerate_of_isSS (L.restrictForm_soV_nondegenerate hW)
    L.bV_invariant hX (LieAlgebra.ad_isSemisimple_of_isSemisimple_mulLeft hss)

end Iso

/-! ## Transport of uniqueness -/

section Unique

variable {L} (hW : IsHypPlane L.QW)
include hW

/-- **Uniqueness of regular coefficients on `(SO(V), so(V), bV)` at a semisimple `X ∈ so(V)`**,
given that the regular semisimple set of `so(V)_X` is open: transported from
`germLie_unique_SO` for the Luo datum `L'` with `W' = 0` (`sovDatum`) along the isomorphism of
descent data `sovCentralizerIso` (`CentralizerIso.jHat_map`). -/
theorem germLie_unique_SOV_of_isOpen (ψ : NontrivialAddChar F) (τ : ↥L.soV → ℂ) {X : L.EndV}
    (hX : X ∈ L.soV) (hss : IsSS F X)
    (hopen : IsOpen {Z : ↥(lieCentralizer L.soV X) |
      IsRegularSS (lieCentralizer L.soV X) (Z : L.EndV)})
    (c c' : NilOrbit (lieGrpCentralizer L.SOV X) (lieCentralizer L.soV X) → ℂ)
    (hc : HasGermExpansionLie L.SOV L.soV L.bV ψ τ X c)
    (hc' : HasGermExpansionLie L.SOV L.soV L.bV ψ τ X c') :
    ∀ O ∈ NilReg (lieGrpCentralizer L.SOV X) (lieCentralizer L.soV X), c O = c' O := by
  classical
  set L' := sovDatum hW
  set Ψ := sovAlgEquiv hW
  set X' : L'.Amb := Ψ X
  have hX'm : X' ∈ L'.lie := (sovAlgEquiv_mem_lie_iff hW X).mpr hX
  have hss' : IsSS F X' := isSS_algHom Ψ.toAlgHom hss
  let ι := sovCentralizerIso hW X
  have hG₀ := conj_mem_lieCentralizer_of_mem_lieGrpCentralizer L'.conj_mem_lie_of_mem_Gbar X'
  have hG₁ := conj_mem_lieCentralizer_of_mem_lieGrpCentralizer L.conj_mem_soV X
  have e𝔤₀ : lieCentralizer (lieCentralizer L'.lie X') ((1 : L'.Ambˣ) : L'.Amb) =
      lieCentralizer L'.lie X' := by rw [Units.val_one, lieCentralizer_one]
  have e𝔤₁ : lieCentralizer (lieCentralizer L.soV X) ((1 : L.EndVˣ) : L.EndV) =
      lieCentralizer L.soV X := by rw [Units.val_one, lieCentralizer_one]
  have eG₀ := grpCentralizer_one (lieGrpCentralizer L'.Gbar X')
  have eG₁ := grpCentralizer_one (lieGrpCentralizer L.SOV X)
  have hnd' : (restrictForm (lieCentralizer (lieCentralizer L.soV X) ((1 : L.EndVˣ) : L.EndV))
      L.bV).Nondegenerate := by
    rw [e𝔤₁]; exact L.restrictForm_lieCentralizer_soV_nondegenerate hW hX hss
  have hopen' : IsOpen {Z : ↥(lieCentralizer (lieCentralizer L.soV X) ((1 : L.EndVˣ) : L.EndV)) |
      IsRegularSS (lieCentralizer (lieCentralizer L.soV X) ((1 : L.EndVˣ) : L.EndV))
        (Z : L.EndV)} := by
    rw [e𝔤₁]; exact hopen
  have hu' : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer (lieGrpCentralizer L.SOV X) 1)
      (lieCentralizer (lieCentralizer L.soV X) ((1 : L.EndVˣ) : L.EndV)) L.bV ψ O' μ →
      IsOrbitMeasure (grpCentralizer (lieGrpCentralizer L.SOV X) 1)
      (lieCentralizer (lieCentralizer L.soV X) ((1 : L.EndVˣ) : L.EndV)) L.bV ψ O' ν → μ = ν := by
    rw [eG₁, e𝔤₁]
    exact fun _ _ _ h1 h2 => L.isOrbitMeasure_unique_soV X h1 h2
  -- the orbit map
  let β₀ := nilOrbitCongr eG₀.symm e𝔤₀.symm
  let ν := ι.nilOrbitEquiv hG₀
  let β₁ := nilOrbitCongr eG₁ e𝔤₁
  let E := β₀.trans (ν.trans β₁)
  have hreg : ∀ O, E O ∈ NilReg _ _ ↔ O ∈ NilReg _ _ := fun O => by
    change β₁ (ν (β₀ O)) ∈ _ ↔ _
    exact (nilOrbitCongr_mem_nilReg_iff _ _ _).trans
      ((ι.nilOrbitEquiv_mem_nilReg_iff hG₀ hG₁ _).trans (nilOrbitCongr_mem_nilReg_iff _ _ _))
  have hlin : ∀ Y, ι.lin Y = Ψ.symm Y := fun _ => rfl
  have hmem : ∀ Y ∈ lieCentralizer L'.lie X', Ψ.symm Y ∈ lieCentralizer L.soV X := by
    intro Y hY
    have := ι.bijOn.mapsTo (mem_lieCentralizer_units_one.mpr hY)
    exact mem_lieCentralizer_units_one.mp this
  have hrss : ∀ Y ∈ lieCentralizer L'.lie X', IsRegularSS (lieCentralizer L'.lie X') Y ↔
      IsRegularSS (lieCentralizer L.soV X) (Ψ.symm Y) := by
    intro Y hY
    have := ι.isRegularSS_iff Y (mem_lieCentralizer_units_one.mpr hY)
    rw [e𝔤₀, e𝔤₁] at this
    exact this.symm
  have hj : ∀ O, ∀ Y ∈ lieCentralizer L'.lie X', IsRegularSS (lieCentralizer L'.lie X') Y →
      jHat (lieGrpCentralizer L.SOV X) (lieCentralizer L.soV X) L.bV ψ (E O) (Ψ.symm Y) =
        jHat (lieGrpCentralizer L'.Gbar X') (lieCentralizer L'.lie X') L'.traceForm ψ O Y := by
    intro O Y hY hYr
    have hY' : Y ∈ lieCentralizer (lieCentralizer L'.lie X') ((1 : L'.Ambˣ) : L'.Amb) :=
      mem_lieCentralizer_units_one.mpr hY
    have hYr' : IsRegularSS (lieCentralizer (lieCentralizer L'.lie X')
        ((1 : L'.Ambˣ) : L'.Amb)) Y := by rw [e𝔤₀]; exact hYr
    change jHat _ _ L.bV ψ (β₁ (ν (β₀ O))) (Ψ.symm Y) = _
    rw [jHat_nilOrbitCongr eG₁ e𝔤₁, ← jHat_nilOrbitCongr eG₀.symm e𝔤₀.symm _ ψ O Y, ← hlin]
    exact ι.jHat_map hG₀ ψ hnd' hopen' hu' (β₀ O) Y hY' hYr'
  -- `θ' = τ ∘ Ψ⁻¹` on `so(W') ⊕ so(V')`
  let toV : ↥L'.lie → ↥L.soV := fun Z => ⟨Ψ.symm Z, (sovAlgEquiv_mem_lie_iff hW _).mp (by
    rw [AlgEquiv.apply_symm_apply]; exact Z.property)⟩
  have hcont : Continuous fun Y : L'.Amb => Ψ.symm Y :=
    IsModuleTopology.continuous_of_linearMap Ψ.symm.toLinearMap
  have htr : ∀ c₀, HasGermExpansionLie L.SOV L.soV L.bV ψ τ X c₀ →
      HasGermExpansionLie L'.Gbar L'.lie L'.traceForm ψ (τ ∘ toV) X' (c₀ ∘ E) := by
    rintro c₀ ⟨hfin, ω, hω, hexp⟩
    refine ⟨?_, (fun Y => Ψ.symm Y) ⁻¹' ω, hcont.continuousAt.preimage_mem_nhds (by
      simpa using hω), fun Y hYω hY hYr Z hZ => ?_⟩
    · rw [Function.support_comp_eq_preimage]
      exact hfin.preimage E.injective.injOn
    have hZ' : ((toV Z : ↥L.soV) : L.EndV) = X + Ψ.symm Y := by
      change Ψ.symm (Z : L'.Amb) = X + Ψ.symm Y
      rw [hZ, map_add, AlgEquiv.symm_apply_apply]
    rw [Function.comp_apply, hexp _ hYω (hmem Y hY) ((hrss Y hY).mp hYr) _ hZ',
      ← finsum_comp_equiv E]
    refine finsum_congr fun O => ?_
    simp only [Function.comp_apply]
    rw [hj O Y hY hYr]
  intro O hO
  have h := germLie_unique_SO L' L'.isNondeg_QV ψ (τ ∘ toV) X' hX'm hss' _ _ (htr c hc)
    (htr c' hc') (E.symm O) ((hreg _).mp (by rwa [Equiv.apply_symm_apply]))
  simpa using h

/-- **Uniqueness of the regular coefficients of local expansions on `(SO(V), so(V), bV)` at
`X = 0`, for `W` a hyperbolic plane**: two local expansions of `τ` at `0` agree on the regular
nilpotent orbits.  From Harish-Chandra's uniqueness on `so(W') ⊕ so(V')` for the Luo datum with
`W' = 0` and `V' = V` (`germLie_unique_SO` for `sovDatum`), transported by the algebra isomorphism
`End V ≃ End W' × End V'` (`germLie_unique_SOV_of_isOpen`, `isOpen_setOf_isRegularSS_soV`). -/
theorem germLie_unique_SOV (ψ : NontrivialAddChar F) (τ : ↥L.soV → ℂ) {X : L.EndV} (hX : X = 0)
    (c c' : NilOrbit (lieGrpCentralizer L.SOV X) (lieCentralizer L.soV X) → ℂ)
    (hc : HasGermExpansionLie L.SOV L.soV L.bV ψ τ X c)
    (hc' : HasGermExpansionLie L.SOV L.soV L.bV ψ τ X c') :
    ∀ O ∈ NilReg (lieGrpCentralizer L.SOV X) (lieCentralizer L.soV X), c O = c' O :=
  germLie_unique_SOV_of_isOpen hW ψ τ (hX ▸ L.soV.zero_mem) (hX ▸ isSS_zero F)
    (L.isOpen_setOf_isRegularSS_soV hX) c c' hc hc'

end Unique

end LuoDatum

end GSpinGGP
