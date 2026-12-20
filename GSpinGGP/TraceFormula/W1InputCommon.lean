/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.W1InputLie

/-!
# Common facts on a Luo datum for the data of Waldspurger 2010 §7.2

For a Luo datum `L` (`V = W ⊕ D ⊕ Z`, `𝔥 = so(W) ⊕ 𝔫`), facts used both for a general `W` and
for `W` a hyperbolic plane:

* `xiArg_extLie_add`: `ξ` does not see the `so(W)`-component.
* `lieHEquiv`: `𝔥 ≅ so(W) × 𝔲`, `(A, B) ↦ (A, B − (A ⊕ 0))`.
* `conjSoWLieU`: `(Y, N) ↦ g⁻¹ (Y ⊕ 0 + N) g`, `so(W) × 𝔲 → so(V)`, an injective linear map and
  a closed embedding; `extV_conjSoWLieU`, `continuous_xiArg_lieU`.
* `W1Input.μUH_eq_map_prod`, `W1Input.μUH_mul`: `d(uh) = du dh` as measures, and on products.
* `IsComprMul`, `eventually_comprLie_expA`: the compression to `W` is multiplicative on
  endomorphisms mapping `W` into `W ⊕ Z_r` and preserving `Z_r`, and commutes with `exp` there.
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {L : LuoDatum F}
  {ψ : NontrivialAddChar F}

/-! ## `ξ` and the coordinates `so(W) × 𝔲` -/

/-- `ξ` does not see the `so(W)`-component. -/
theorem _root_.GSpinGGP.LuoDatum.xiArg_extLie_add {K : Type*} [Field K] [Invertible (2 : K)]
    (L : LuoDatum K) (ξc : Fin L.r → K) (A : Module.End K L.W) (N : Module.End K L.V) :
    L.xiArg ξc (L.extLie A + N) = L.xiArg ξc N := by
  unfold LuoDatum.xiArg
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.add_apply, L.extLie_apply_of_fst_eq_zero A (L.fst_zV _), zero_add]

/-- `𝔥 = so(W) ⊕ 𝔫 ≅ so(W) × 𝔲`, `(A, B) ↦ (A, B − (A ⊕ 0))`. -/
def _root_.GSpinGGP.LuoDatum.lieHEquiv (L : LuoDatum F) : ↥L.lieH ≃ₗ[F] ↥L.soW × ↥L.lieU where
  toFun X := (⟨L.fstA X, X.2.1.1⟩, ⟨L.ofV (L.sndA X - L.extLie (L.fstA X)), X.2.2⟩)
  invFun p := ⟨L.pair (L.asW p.1) (L.extLie (L.asW p.1) + L.asV p.2),
    ⟨p.1.2, add_mem (L.extLie_mem_skewAdjoint p.1.2) p.2.2.1⟩, by
      show L.extLie (L.asW p.1) + L.asV p.2 - L.extLie (L.asW p.1) ∈ L.lieN
      rw [add_sub_cancel_left]; exact p.2.2⟩
  left_inv X := Subtype.ext <| by
    show L.pair (L.fstA X) (L.extLie (L.fstA X) + (L.sndA X - L.extLie (L.fstA X))) = X
    rw [add_sub_cancel]; rfl
  right_inv p := by
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
    show L.ofV (L.extLie (L.asW p.1) + L.asV p.2 - L.extLie (L.asW p.1)) = p.2
    rw [add_sub_cancel_left]; rfl
  map_add' X Y := by
    refine Prod.ext (Subtype.ext (map_add L.fstA _ _)) (Subtype.ext ?_)
    show L.sndA (X + Y : L.Amb) - L.extLie (L.fstA (X + Y : L.Amb)) =
      (L.sndA X - L.extLie (L.fstA X)) + (L.sndA Y - L.extLie (L.fstA Y))
    simp only [map_add]; abel
  map_smul' c X := by
    refine Prod.ext (Subtype.ext (map_smul L.fstA _ _)) (Subtype.ext ?_)
    show L.sndA (c • X : L.Amb) - L.extLie (L.fstA (c • X : L.Amb)) =
      c • (L.sndA X - L.extLie (L.fstA X))
    simp only [map_smul, smul_sub]

/-! ## `g⁻¹ (Y ⊕ 0 + N) g` -/

/-- The compression to `W` of an element of `𝔲` is `0` (`𝔲` maps `W ⊆ Z_r^⊥` into `Z_r`). -/
theorem _root_.GSpinGGP.LuoDatum.comprLie_eq_zero_of_mem_lieN {K : Type*} [Field K]
    [Invertible (2 : K)] (L : LuoDatum K) {N : Module.End K L.V} (hN : N ∈ L.lieN) :
    L.comprLie N = 0 :=
  LinearMap.ext fun w => by
    rw [comprLie_apply]
    exact L.fst_eq_zero_of_mem_flagSub (hN.2.2 _ (L.inl_mem_orthogonal_flagSub w))

/-- `(Y, N) ↦ g⁻¹ (Y ⊕ 0 + N) g`, `so(W) × 𝔲 → so(V)`, a linear map. -/
def _root_.GSpinGGP.LuoDatum.conjSoWLieU (L : LuoDatum F) (g : ↥L.SOV) :
    ↥L.soW × ↥L.lieU →ₗ[F] ↥L.soV :=
  LinearMap.codRestrict L.soV.toSubmodule
    ((LinearMap.mulLeft F (((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) ∘ₗ
      LinearMap.mulRight F (((g : ↥L.SOV) : L.EndVˣ) : L.EndV)) ∘ₗ
      (LinearMap.coprod (L.extLieV ∘ₗ L.soW.toSubmodule.subtype) L.lieU.subtype))
    (fun p => by
      have h := conj_mem_skewAdjoint (u := ((g : ↥L.SOV) : L.EndVˣ)) g.2
        (add_mem (L.extLie_mem_skewAdjoint p.1.2) p.2.2.1)
      show (((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) * ((L.extLieV (p.1 : L.EndW) + (p.2 : L.EndV)) *
        (((g : ↥L.SOV) : L.EndVˣ) : L.EndV)) ∈ skewAdjointLieSubalgebra (bform L.QV)
      rw [← mul_assoc]
      exact h)

theorem _root_.GSpinGGP.LuoDatum.coe_conjSoWLieU (L : LuoDatum F) (g : ↥L.SOV)
    (p : ↥L.soW × ↥L.lieU) :
    ((L.conjSoWLieU g p : ↥L.soV) : L.EndV) = (((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) *
      (L.ofV (L.extLie (L.asW (p.1 : L.EndW))) + (p.2 : L.EndV)) *
      (((g : ↥L.SOV) : L.EndVˣ) : L.EndV) := by
  show (((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) * ((L.extLieV (p.1 : L.EndW) + (p.2 : L.EndV)) *
    (((g : ↥L.SOV) : L.EndVˣ) : L.EndV)) = _
  rw [← mul_assoc]; rfl

/-- `(Y, N) ↦ (Y ⊕ 0) + N`, `so(W) × 𝔲 → End V`, is injective. -/
theorem _root_.GSpinGGP.LuoDatum.extLieV_add_injective (L : LuoDatum F)
    {p q : ↥L.soW × ↥L.lieU}
    (h : L.extLieV (p.1 : L.EndW) + (p.2 : L.EndV) =
      L.extLieV (q.1 : L.EndW) + (q.2 : L.EndV)) : p = q := by
  have key : ∀ r : ↥L.soW × ↥L.lieU,
      L.comprW (L.extLieV (r.1 : L.EndW) + (r.2 : L.EndV)) = r.1 := by
    intro r
    rw [map_add, L.comprW_extLieV]
    rw [show L.comprW (r.2 : L.EndV) = L.comprLie (L.asV r.2) from rfl,
      L.comprLie_eq_zero_of_mem_lieN (N := L.asV r.2) r.2.2]
    exact add_zero _
  have h1 : (p.1 : L.EndW) = q.1 := by
    have := congrArg L.comprW h; rwa [key, key] at this
  refine Prod.ext (Subtype.ext h1) (Subtype.ext ?_)
  rw [h1] at h; exact add_left_cancel h

theorem _root_.GSpinGGP.LuoDatum.conjSoWLieU_injective (L : LuoDatum F) (g : ↥L.SOV) :
    Function.Injective (L.conjSoWLieU g) := by
  intro p q hpq
  have h1 := congrArg (fun Z : ↥L.soV => (((g : ↥L.SOV) : L.EndVˣ) : L.EndV) * Z *
    (((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV)) hpq
  simp only [LuoDatum.coe_conjSoWLieU] at h1
  have e : ∀ A : L.EndV, (((g : ↥L.SOV) : L.EndVˣ) : L.EndV) *
      ((((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) * A * (((g : ↥L.SOV) : L.EndVˣ) : L.EndV)) *
      (((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) = A := fun A => by
    simp [mul_assoc]
  rw [e, e] at h1
  exact L.extLieV_add_injective h1

/-- `conjSoWLieU g` is a closed embedding (an injective linear map of finite-dimensional spaces). -/
theorem _root_.GSpinGGP.LuoDatum.isClosedEmbedding_conjSoWLieU (L : LuoDatum F) (g : ↥L.SOV) :
    IsClosedEmbedding (L.conjSoWLieU g) := by
  haveI := t2Space_of_moduleTopology F L.EndW
  haveI := t2Space_of_moduleTopology F L.EndV
  haveI := IsModuleTopology.toContinuousSMul F L.EndW
  haveI := IsModuleTopology.toContinuousSMul F L.EndV
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  exact LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 (L.conjSoWLieU_injective g))

/-- `N ↦ ψ(ξ(N))` is continuous on `𝔲(F)`. -/
theorem _root_.GSpinGGP.LuoDatum.continuous_xiArg_lieU (L : LuoDatum F) (ψ : NontrivialAddChar F)
    (ξc : Fin L.r → F) :
    Continuous fun N : ↥L.lieU => (ψ (L.xiArg ξc (L.asV (N : L.EndV))) : ℂ) := by
  have hlin : Continuous fun N : ↥L.lieU => L.xiArg ξc (L.asV (N : L.EndV)) := by
    let ℓ : L.EndV →ₗ[F] F :=
      { toFun := fun N => L.xiArg ξc (L.asV N)
        map_add' := fun N N' => by
          unfold LuoDatum.xiArg
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show L.asV (N + N') = L.asV N + L.asV N' from rfl, LinearMap.add_apply,
            map_add, LinearMap.add_apply, mul_add]
        map_smul' := fun c N => by
          unfold LuoDatum.xiArg
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show L.asV (c • N) = c • L.asV N from rfl, LinearMap.smul_apply, map_smul,
            LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
          ring }
    exact (IsModuleTopology.continuous_of_linearMap ℓ).comp continuous_subtypeVal
  exact (continuous_induced_dom.comp ψ.continuous).comp hlin |>.congr fun _ => rfl

/-- On `g⁻¹ (Y ⊕ 0 + N) g`, the extension by `0` of `f` is `f ∘ conjSoWLieU g`. -/
theorem _root_.GSpinGGP.LuoDatum.extV_conjSoWLieU (L : LuoDatum F) (f : ↥L.soV → ℂ) (g : ↥L.SOV)
    (p : ↥L.soW × ↥L.lieU) :
    L.extV f ((((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) *
      (L.ofV (L.extLie (L.asW (p.1 : L.EndW))) + (p.2 : L.EndV)) *
      (((g : ↥L.SOV) : L.EndVˣ) : L.EndV)) = f (L.conjSoWLieU g p) := by
  rw [← L.coe_conjSoWLieU g p]
  exact dite_eq_left (L.conjSoWLieU g p).2


/-! ## `d(uh) = du dh` -/

/-- **`d(uh) = du dh` as measures**: `μUH` is the push-forward of `μU ⊗ μH` under
`(u, h) ↦ u h`.  Both are Haar measures (`isHaarMeasure_map_prod`), so they differ by a scalar,
which is `1` because they integrate a continuous compactly supported function with nonzero
integral alike (`μUH_prod`). -/
theorem W1Input.μUH_eq_map_prod (I : L.W1Input ψ) (e : ↥L.Ubar × ↥L.Hbar' ≃ₜ ↥L.UHbar)
    (he : ∀ p, e p =
      Subgroup.inclusion L.Ubar_le_UHbar p.1 * Subgroup.inclusion L.Hbar'_le_UHbar p.2) :
    I.μUH = (I.μU.prod I.μH).map e := by
  haveI := I.μUH_haar
  haveI := I.μU_haar
  haveI := I.μH_haar
  set μ₁ := (I.μU.prod I.μH).map e with hμ₁
  haveI := L.isHaarMeasure_map_prod I.μU I.μH e he
  -- integrals of compactly supported continuous functions agree
  have hint : ∀ φ : ↥L.UHbar → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ x, φ x ∂I.μUH = ∫ x, φ x ∂μ₁ := by
    intro φ hφ hφc
    rw [I.μUH_prod φ hφ hφc, hμ₁, e.measurableEmbedding.integral_map,
      integral_prod (fun x => φ (e x))
        ((hφ.comp e.continuous).integrable_of_hasCompactSupport (hφc.comp_homeomorph e))]
    simp only [he]
  -- a bump function at `1`
  obtain ⟨φ, hφ1, -, hφc, hφ01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : ↥L.UHbar))) isClosed_empty (Set.disjoint_empty _)
  have hpos : 0 < ∫ x, φ x ∂μ₁ :=
    φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1) hφc
      (fun x => (hφ01 x).1) (by rw [hφ1 rfl]; exact one_ne_zero)
  have hc := Measure.haarScalarFactor_eq_integral_div I.μUH μ₁ φ.continuous hφc hpos.ne'
  rw [hint φ φ.continuous hφc, div_self hpos.ne'] at hc
  rw [Measure.isMulLeftInvariant_eq_smul I.μUH μ₁, NNReal.coe_eq_one.mp hc, one_smul]

/-- **`d(uh) = du dh` on products**: for all `SU ⊆ U(F)` and `SH ⊆ H(F)`, the set `SU · SH` has
`μUH`-measure `μU(SU) μH(SH)` (`μUH_eq_map_prod`; `(u, h) ↦ u h` is a homeomorphism). -/
theorem W1Input.μUH_mul (I : L.W1Input ψ) (SU : Set ↥L.Ubar) (SH : Set ↥L.Hbar') :
    I.μUH {s | ∃ u ∈ SU, ∃ h ∈ SH,
      s = Subgroup.inclusion L.Ubar_le_UHbar u * Subgroup.inclusion L.Hbar'_le_UHbar h} =
      I.μU SU * I.μH SH := by
  haveI := I.μU_haar
  haveI := I.μH_haar
  obtain ⟨e, he⟩ := L.exists_homeomorph_Ubar_prod_Hbar'
  have hE : {s | ∃ u ∈ SU, ∃ h ∈ SH,
      s = Subgroup.inclusion L.Ubar_le_UHbar u * Subgroup.inclusion L.Hbar'_le_UHbar h} =
      e.symm ⁻¹' (SU ×ˢ SH) := by
    ext s
    constructor
    · rintro ⟨u, hu, h, hh, rfl⟩
      rw [Set.mem_preimage, ← he (u, h), Homeomorph.symm_apply_apply]
      exact ⟨hu, hh⟩
    · intro hs
      refine ⟨(e.symm s).1, hs.1, (e.symm s).2, hs.2, ?_⟩
      rw [← he, Homeomorph.apply_symm_apply]
  rw [hE, I.μUH_eq_map_prod e he,
    show (I.μU.prod I.μH).map e = (I.μU.prod I.μH).map e.toMeasurableEquiv from rfl,
    MeasurableEquiv.map_apply]
  have hpre : ⇑e.toMeasurableEquiv ⁻¹' (⇑e.symm ⁻¹' (SU ×ˢ SH)) = SU ×ˢ SH := by
    ext p; simp
  rw [hpre, Measure.prod_prod]

/-! ### The compression to `W` on the stabilizer of `W ⊕ Z_r` modulo `Z_r` -/

section ComprMul

variable {K : Type*} [Field K] [Invertible (2 : K)]


/-- `M` maps `W` into `W ⊕ Z_r` with `W`-part `compr M` and preserves `Z_r`: the endomorphisms on
which the compression to `W` is multiplicative. -/
def IsComprMul (L : LuoDatum K) (M : Module.End K L.V) : Prop :=
  (∀ w : L.W, M (w, 0) - (L.comprLie M w, 0) ∈ L.flagSub L.r) ∧
    ∀ v ∈ L.flagSub L.r, M v ∈ L.flagSub L.r

theorem isComprMul_one (L : LuoDatum K) : L.IsComprMul 1 := by
  refine ⟨fun w => ?_, fun v hv => hv⟩
  have : L.comprLie 1 w = w := rfl
  rw [this, one_apply_eq_self, sub_self]
  exact zero_mem _

/-- On `IsComprMul`, the compression is multiplicative and `IsComprMul` is stable. -/
theorem IsComprMul.mul {L : LuoDatum K} {M M' : Module.End K L.V} (hM : L.IsComprMul M)
    (hM' : L.IsComprMul M') :
    L.IsComprMul (M * M') ∧ L.comprLie (M * M') = L.comprLie M * L.comprLie M' := by
  have key : ∀ w : L.W, (M * M') (w, 0) - (L.comprLie M (L.comprLie M' w), 0) ∈ L.flagSub L.r := by
    intro w
    have e : (M * M') (w, 0) - (L.comprLie M (L.comprLie M' w), 0) =
        M (M' (w, 0) - (L.comprLie M' w, 0)) +
          (M (L.comprLie M' w, 0) - (L.comprLie M (L.comprLie M' w), 0)) := by
      rw [map_sub, mul_apply_eq_comp]; abel
    rw [e]
    exact add_mem (hM.2 _ (hM'.1 w)) (hM.1 _)
  have hc : L.comprLie (M * M') = L.comprLie M * L.comprLie M' := by
    refine LinearMap.ext fun w => ?_
    have h0 := L.fst_eq_zero_of_mem_flagSub (key w)
    rw [Prod.fst_sub, sub_eq_zero] at h0
    exact h0
  refine ⟨⟨fun w => ?_, fun v hv => hM.2 _ (hM'.2 v hv)⟩, hc⟩
  rw [hc]
  exact key w

theorem IsComprMul.pow {L : LuoDatum K} {M : Module.End K L.V} (hM : L.IsComprMul M) (n : ℕ) :
    L.IsComprMul (M ^ n) ∧ L.comprLie (M ^ n) = L.comprLie M ^ n := by
  induction n with
  | zero => exact ⟨L.isComprMul_one, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := hM.mul ih.1
    rw [_root_.pow_succ', _root_.pow_succ', ← ih.2]
    exact ⟨h1, h2⟩

/-- `Y ⊕ 0 + N` with `N ∈ 𝔫` satisfies `IsComprMul`, with compression `Y`. -/
theorem isComprMul_extLie_add (L : LuoDatum K) (Y : Module.End K L.W) {N : Module.End K L.V}
    (hN : N ∈ L.lieN) : L.IsComprMul (L.extLie Y + N) := by
  have hc : L.comprLie (L.extLie Y + N) = Y := by
    rw [map_add, comprLie_extLie, L.comprLie_eq_zero_of_mem_lieN hN, add_zero]
  refine ⟨fun w => ?_, fun v hv => ?_⟩
  · rw [hc, LinearMap.add_apply, L.extLie_apply]
    simp only [add_sub_cancel_left]
    exact hN.2.2 _ (L.inl_mem_orthogonal_flagSub w)
  · rw [LinearMap.add_apply, L.extLie_apply_of_fst_eq_zero Y (L.fst_eq_zero_of_mem_flagSub hv),
      zero_add]
    exact hN.2.2 v (L.flagSub_le_orthogonal hv)

end ComprMul

/-- **`compr(e^Z) = e^{compr Z}`** for `Z` near `0` with `IsComprMul Z`
(`eventually_map_expA_of_pow`, `IsComprMul.pow`). -/
theorem eventually_comprLie_expA (L : LuoDatum F) :
    ∀ᶠ Z in 𝓝 (0 : L.EndV), L.IsComprMul (L.asV Z) →
      L.comprW (expA F Z) = expA F (L.comprW Z) := by
  haveI : IsModuleTopology F L.EndW := ⟨rfl⟩
  filter_upwards [eventually_map_expA_of_pow (F := F) (A := L.EndV) L.comprW] with Z hZ hP
  exact hZ fun n => (hP.pow n).2
end LuoDatum

end GSpinGGP
