/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HypPlaneKernel

/-!
# The measure `dX` on `𝔥⁰` and the measures of Waldspurger 2010 §7.2

Pieces of the identification of `ad_* dX` on `𝔥⁰ ≅ so(W) × 𝔲` with `dY dN` (`W` a hyperbolic
plane):

* `W1Input.μUH_eq_map_prod`, `W1Input.μUH_mul`: `d(uh) = du dh` as measures, and on products.
* `GGPData.eventually_toSOV_eq_expA`: `P(e^X) = e^{ad X_V}` near `0`.
* `LuoDatum.IsComprMul`, `LuoDatum.eventually_comprLie_expA`: the compression to `W` is
  multiplicative on endomorphisms mapping `W` into `W ⊕ Z_r` and preserving `Z_r`, and commutes
  with `exp` there.
* `GGPData.exists_rect_map_toSoWLieU_measH0`: on `R = A_s × B_s` (`lmulPi`-balls), the sets
  `{e^{Y ⊕ 0 + N}}` and `e^{B_s} e^{A_s}` coincide, so `ad_* dX(R) = (dY dN)(R)`.
* `GGPData.map_toSoWLieU_measH0`: **`ad_* dX = dY dN`** (Haar uniqueness).
* `GGPData.kernelLie_sliceV_eq_Ig`: the Lie side of the kernel identity.
-/

noncomputable section

open MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {L : LuoDatum F}
  {ψ : NontrivialAddChar F}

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

/-- `M` maps `W` into `W ⊕ Z_r` with `W`-part `compr M` and preserves `Z_r`: the endomorphisms on
which the compression to `W` is multiplicative. -/
def IsComprMul (L : LuoDatum F) (M : Module.End F L.V) : Prop :=
  (∀ w : L.W, M (w, 0) - (L.comprLie M w, 0) ∈ L.flagSub L.r) ∧
    ∀ v ∈ L.flagSub L.r, M v ∈ L.flagSub L.r

theorem isComprMul_one (L : LuoDatum F) : L.IsComprMul 1 := by
  refine ⟨fun w => ?_, fun v hv => hv⟩
  have : L.comprLie 1 w = w := rfl
  rw [this, one_apply_eq_self, sub_self]
  exact zero_mem _

/-- On `IsComprMul`, the compression is multiplicative and `IsComprMul` is stable. -/
theorem IsComprMul.mul {L : LuoDatum F} {M M' : Module.End F L.V} (hM : L.IsComprMul M)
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

theorem IsComprMul.pow {L : LuoDatum F} {M : Module.End F L.V} (hM : L.IsComprMul M) (n : ℕ) :
    L.IsComprMul (M ^ n) ∧ L.comprLie (M ^ n) = L.comprLie M ^ n := by
  induction n with
  | zero => exact ⟨L.isComprMul_one, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := hM.mul ih.1
    rw [_root_.pow_succ', _root_.pow_succ', ← ih.2]
    exact ⟨h1, h2⟩

/-- `Y ⊕ 0 + N` with `N ∈ 𝔫` satisfies `IsComprMul`, with compression `Y`. -/
theorem isComprMul_extLie_add (L : LuoDatum F) (Y : Module.End F L.W) {N : Module.End F L.V}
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

/-- **`compr(e^Z) = e^{compr Z}`** for `Z` near `0` with `IsComprMul Z`
(`eventually_map_expA_of_pow`, `IsComprMul.pow`). -/
theorem eventually_comprLie_expA (L : LuoDatum F) :
    ∀ᶠ Z in 𝓝 (0 : L.EndV), L.IsComprMul (L.asV Z) →
      L.comprW (expA F Z) = expA F (L.comprW Z) := by
  haveI : IsModuleTopology F L.EndW := ⟨rfl⟩
  filter_upwards [eventually_map_expA_of_pow (F := F) (A := L.EndV) L.comprW] with Z hZ hP
  exact hZ fun n => (hP.pow n).2

end LuoDatum

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **`P(e^X) = e^{ad X_V}` on `SO(V)` near `0`**: for `X ∈ 𝔤` near `0` and `g = e^X ∈ G(F)`,
`toSOV g = e^{ad X_V}` (the `V`-component of `eventually_toGbarU_eq_expA_toSOLin`). -/
theorem eventually_toSOV_eq_expA :
    ∀ᶠ X in 𝓝 (0 : d.ambient), X ∈ d.lie → ∀ g : ↥d.G,
      ((g : d.ambientˣ) : d.ambient) = expA F X →
        (((d.toSOV g : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) =
          expA F (adV d.QV X.2 : d.luoOf.EndV) := by
  haveI : IsModuleTopology F (Module.End F d.luoOf.V) := ⟨rfl⟩
  have hs := eventually_map_expA (F := F) (A := d.luoOf.Amb) d.luoOf.sndA.toLinearMap
    (fun X n => map_pow d.luoOf.sndA X n)
  have hc : Continuous d.toSOLin := IsModuleTopology.continuous_of_linearMap _
  have e0 := (hc.tendsto' 0 0 (map_zero _)).eventually hs
  filter_upwards [e0, d.eventually_toGbarU_eq_expA_toSOLin] with X h0 h1 hX g hg
  have k := congrArg d.luoOf.sndA (h1 hX g hg)
  rw [show d.luoOf.sndA (expA F (d.toSOLin X)) = _ from h0] at k
  exact k

/-- **Balls around `1` are a neighbourhood basis in a group of units**: if `f : X → Aˣ` is inducing
and `f x₀ = 1`, every neighbourhood of `x₀` contains `{x : ‖f x − 1‖ ≤ s}` for some `s > 0`. -/
theorem _root_.GSpinGGP.exists_lmulPi_sub_one_le_subset {A : Type*} [Ring A] [Algebra F A]
    [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A] {X : Type*}
    [TopologicalSpace X] {f : X → Aˣ} (hf : Topology.IsInducing f) {x₀ : X} (hx₀ : f x₀ = 1)
    {O : Set X} (hO : O ∈ 𝓝 x₀) :
    ∃ s : ℝ, 0 < s ∧ ∀ x, ‖lmulPi F (((f x : Aˣ) : A) - 1)‖ ≤ s → x ∈ O := by
  letI := isTopologicalRing_of_moduleTopology F A
  rw [hf.nhds_eq_comap, hx₀, Units.isEmbedding_embedProduct.isInducing.nhds_eq_comap] at hO
  obtain ⟨O', hO', hO'O⟩ := hO
  obtain ⟨V', hV', hV'O⟩ := hO'
  rw [map_one] at hV'
  obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := mem_nhds_prod_iff.1 hV'
  have h₂ : (fun a : A => MulOpposite.op a) ⁻¹' V₂ ∈ 𝓝 (1 : A) :=
    MulOpposite.continuous_op.continuousAt.preimage_mem_nhds (by simpa using hV₂)
  have hsh : (fun a : A => a + 1) ⁻¹' (V₁ ∩ (fun a : A => MulOpposite.op a) ⁻¹' V₂) ∈
      𝓝 (0 : A) :=
    (continuous_id.add continuous_const :
      Continuous fun a : A => a + 1).continuousAt.preimage_mem_nhds
      (by show _ ∈ 𝓝 ((0 : A) + 1); rw [zero_add]; exact inter_mem hV₁ h₂)
  obtain ⟨s, hs, hsV⟩ := exists_lmulPi_ball_subset F hsh
  refine ⟨min s (1 / 2), lt_min hs (by norm_num), fun x hx => hO'O (hV'O (hV ⟨?_, ?_⟩))⟩
  · have := (hsV _ (hx.trans (min_le_left _ _))).1
    simpa using this
  · have hx1 : ‖lmulPi F (((f x : Aˣ) : A) - 1)‖ < 1 := hx.trans_lt
      ((min_le_right _ _).trans_lt (by norm_num))
    have hinv := norm_lmulPi_inv_sub_one_le F (f x) hx1
    have := (hsV _ (hinv.trans (hx.trans (min_le_left _ _)))).2
    simpa using this

/-- The `lmulPi`-ball of `End V` is compact. -/
theorem isCompact_lmulPi_closedBall (s : ℝ) :
    IsCompact {X : d.luoOf.EndV | ‖lmulPi F X‖ ≤ s} := by
  have hc : Continuous fun X : d.luoOf.EndV => lmulPi F X := continuous_lmulPi F
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI : ProperSpace ((Fin (Module.finrank F d.luoOf.EndV) → F) →L[F]
      (Fin (Module.finrank F d.luoOf.EndV) → F)) := FiniteDimensional.proper F _
  have hK : IsCompact ((lmulPiInv F (A := d.luoOf.EndV)) '' Metric.closedBall (0 : _) s) :=
    (isCompact_closedBall _ _).image (lmulPiInv F).continuous
  refine hK.of_isClosed_subset (isClosed_le (continuous_norm.comp hc) continuous_const)
    fun X hX => ⟨lmulPi F X, by simpa using hX, lmulPiInv_lmulPi F X⟩

/-- `(Y, N) ↦ (Y ⊕ 0) + N`, `so(W) × 𝔲 → End V`, is injective. -/
theorem extLieV_add_injective {p q : ↥d.luoOf.soW × ↥d.luoOf.lieU}
    (h : d.luoOf.extLieV (p.1 : d.luoOf.EndW) + (p.2 : d.luoOf.EndV) =
      d.luoOf.extLieV (q.1 : d.luoOf.EndW) + (q.2 : d.luoOf.EndV)) : p = q := by
  have key : ∀ r : ↥d.luoOf.soW × ↥d.luoOf.lieU,
      d.luoOf.comprW (d.luoOf.extLieV (r.1 : d.luoOf.EndW) + (r.2 : d.luoOf.EndV)) = r.1 := by
    intro r
    rw [map_add, d.luoOf.comprW_extLieV]
    rw [show d.luoOf.comprW (r.2 : d.luoOf.EndV) = d.luoOf.comprLie (d.luoOf.asV r.2) from rfl,
      d.luoOf.comprLie_eq_zero_of_mem_lieN (N := d.luoOf.asV r.2) r.2.2]
    exact add_zero _
  have h1 : (p.1 : d.luoOf.EndW) = q.1 := by
    have := congrArg d.luoOf.comprW h; rwa [key, key] at this
  refine Prod.ext (Subtype.ext h1) (Subtype.ext ?_)
  rw [h1] at h; exact add_left_cancel h

/-- **One rectangle with equal measures** (the comparison of `exp` on `𝔥⁰` with `d(uh) = du dh`):
there is a measurable `R ⊆ so(W) × 𝔲` with `0 < (dY dN)(R) < ∞` and `ad_* dX (R) = (dY dN)(R)`.
`R = A_s × B_s` for `lmulPi`-balls of radius `s`; the sets `{e^{Y ⊕ 0 + N}}` and `e^{B_s} e^{A_s}`
coincide in `U(F)SO(W)(F)` (`exp` is an isometry of `End V` near `0`, `compr(e^Z) = e^{compr Z}`,
and every point of `U(F)SO(W)(F)` near `1` is `P(e^X)` for a small `X ∈ 𝔥⁰`). -/
theorem exists_rect_map_toSoWLieU_measH0 (ψ : NontrivialAddChar F) (I : d.luoOf.W1Input ψ)
    (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar)
    (hj : ∀ h : ↥d.H,
      ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G))
    (hμ : I.μUH = Measure.map j Measure.haar) :
    ∃ R : Set (↥d.luoOf.soW × ↥d.luoOf.lieU), MeasurableSet R ∧ (I.μ𝔥.prod I.μ𝔲) R ≠ 0 ∧
      (I.μ𝔥.prod I.μ𝔲) R ≠ ⊤ ∧ Measure.map d.toSoWLieU d.measH0 R = (I.μ𝔥.prod I.μ𝔲) R := by
  classical
  haveI := t2Space_of_moduleTopology F d.luoOf.EndW
  haveI := t2Space_of_moduleTopology F d.luoOf.EndV
  haveI := IsModuleTopology.toContinuousSMul F d.luoOf.EndW
  haveI := IsModuleTopology.toContinuousSMul F d.luoOf.EndV
  obtain ⟨_, _, _, _, _⟩ := submodule_topology d.luoOf.lieU
  obtain ⟨hW1, _, hW3, hW4, _⟩ := submodule_topology d.luoOf.soW.toSubmodule
  haveI : LocallyCompactSpace ↥d.luoOf.soW := hW1
  haveI : SigmaCompactSpace ↥d.luoOf.soW := hW3
  haveI : SecondCountableTopology ↥d.luoOf.soW := hW4
  haveI := I.h𝔥.1
  haveI := I.h𝔲.1
  -- the map `T(Y, N) = Y ⊕ 0 + N` and the rectangles `R_s = A_s × B_s`
  set T : ↥d.luoOf.soW × ↥d.luoOf.lieU →ₗ[F] d.luoOf.EndV :=
    LinearMap.coprod (d.luoOf.extLieV ∘ₗ d.luoOf.soW.toSubmodule.subtype) d.luoOf.lieU.subtype
    with hT
  have hTapp : ∀ p, T p = d.luoOf.extLieV (p.1 : d.luoOf.EndW) + (p.2 : d.luoOf.EndV) :=
    fun p => rfl
  have hTe : Topology.IsClosedEmbedding T :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot'.2 fun p hp =>
      d.extLieV_add_injective (q := 0) (by rw [← hTapp, hp]; simp))
  set A : ℝ → Set ↥d.luoOf.soW := fun s =>
    {Y | ‖lmulPi F (d.luoOf.extLieV (Y : d.luoOf.EndW))‖ ≤ s} with hA
  set B : ℝ → Set ↥d.luoOf.lieU := fun s => {N | ‖lmulPi F (N : d.luoOf.EndV)‖ ≤ s} with hB
  -- the rectangles are a neighbourhood basis at `0`
  have hbasis : ∀ V ∈ 𝓝 (0 : ↥d.luoOf.soW × ↥d.luoOf.lieU), ∃ s > 0, A s ×ˢ B s ⊆ V := by
    intro V hV
    rw [hTe.isInducing.nhds_eq_comap, map_zero] at hV
    obtain ⟨V', hV', hV'V⟩ := hV
    obtain ⟨s, hs, hsV⟩ := exists_lmulPi_ball_subset F hV'
    refine ⟨s, hs, fun p hp => hV'V (hsV _ ?_)⟩
    rw [hTapp]
    exact (norm_lmulPi_add_le F _ _).trans (max_le hp.1 hp.2)
  -- `ε(X) = ‖lmulPi X‖` and the isometry radius `r`
  obtain ⟨r, hr0, hr1, hrU, hiso, honto⟩ := exists_expA_isometry F (A := d.luoOf.EndV)
    (d.luoOf.eventually_comprLie_expA)
  have hε0 : ∀ X : d.luoOf.EndV, ‖lmulPi F X‖ = 0 → X = 0 := fun X hX => by
    rw [← lmulPiInv_lmulPi F X, norm_eq_zero.1 hX, map_zero]
  have hexp1 : ∀ X : d.luoOf.EndV, ‖lmulPi F X‖ ≤ r →
      ‖lmulPi F (expA F X - 1)‖ = ‖lmulPi F X‖ := fun X hX => by
    have := hiso X 0 hX (by simpa [lmulPi_zero] using hr0.le)
    rwa [expA_zero_eq_one, sub_zero] at this
  have hinj : ∀ X X' : d.luoOf.EndV, ‖lmulPi F X‖ ≤ r → ‖lmulPi F X'‖ ≤ r →
      expA F X = expA F X' → X = X' := fun X X' hX hX' he => by
    have := hiso X X' hX hX'
    rw [he, sub_self, lmulPi_zero, norm_zero] at this
    exact sub_eq_zero.1 (hε0 _ this.symm)
  -- products of elements of the ball `‖u − 1‖ ≤ s` (`s < 1`)
  have hmul : ∀ (s : ℝ), s ≤ r → ∀ a b : d.luoOf.EndV, ‖lmulPi F (a - 1)‖ ≤ s →
      ‖lmulPi F (b - 1)‖ ≤ s → ‖lmulPi F (a * b - 1)‖ ≤ s := by
    intro s hs a b ha hb
    have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by noncomm_ring
    have hs1 : s ≤ 1 := hs.trans hr1.le
    have h0 : 0 ≤ s := (norm_nonneg _).trans ha
    rw [e]
    refine (norm_lmulPi_add_le F _ _).trans (max_le ((norm_lmulPi_add_le F _ _).trans
      (max_le ?_ ha)) hb)
    calc ‖lmulPi F ((a - 1) * (b - 1))‖ ≤ ‖lmulPi F (a - 1)‖ * ‖lmulPi F (b - 1)‖ :=
          norm_lmulPi_mul_le F _ _
      _ ≤ s * s := mul_le_mul ha hb (norm_nonneg _) h0
      _ ≤ s * 1 := by gcongr
      _ = s := mul_one s
  -- `exp : 𝔲 → U(F)` and its inverse near `1`
  obtain ⟨eU, heU, -⟩ := d.luoOf.exists_homeomorph_lieU_Ubar
  letI : Algebra ℚ d.luoOf.EndV := inferInstanceAs (Algebra ℚ (Module.End F d.luoOf.V))
  have heU0 : eU 0 = 1 := d.luoOf.isEmbedding_ubarIncl.injective (Units.ext (by
    rw [heU, ZeroMemClass.coe_zero, IsNilpotent.exp_zero, map_one]; rfl))
  have hlogU : {u : ↥d.luoOf.Ubar | ‖lmulPi F ((eU.symm u : ↥d.luoOf.lieU) : d.luoOf.EndV)‖ ≤ r}
      ∈ 𝓝 (1 : ↥d.luoOf.Ubar) := by
    show eU.symm ⁻¹' {N : ↥d.luoOf.lieU | ‖lmulPi F (N : d.luoOf.EndV)‖ ≤ r} ∈ _
    refine eU.symm.continuous.continuousAt.preimage_mem_nhds ?_
    rw [← heU0, Homeomorph.symm_apply_apply]
    exact continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (x := (0 : ↥d.luoOf.lieU)) (lmulPi_ball_mem_nhds F (A := d.luoOf.EndV) hr0)
  obtain ⟨sU, hsU, hsUO⟩ := exists_lmulPi_sub_one_le_subset (F := F) (A := d.luoOf.EndV)
    (f := d.luoOf.ubarIncl) d.luoOf.isEmbedding_ubarIncl.isInducing (map_one _) hlogU
  -- the conditions on `X ∈ 𝔥⁰`
  obtain ⟨-, -, Φ, UΦ, hUΦo, hUΦ0, -, hΦn, hΦX, -⟩ := d.exists_expA_chart_H
  obtain ⟨-, UH, hUH, hUS⟩ := d.isExpCompatH_measH0
  set W1 : Set d.luoOf.EndW :=
    {Y | expA F (d.luoOf.extLieV Y) = d.luoOf.ofV (d.luoOf.extGrp (expA F Y))} with hW1def
  have hW1 : W1 ∈ 𝓝 (0 : d.luoOf.EndW) := d.luoOf.eventually_expA_extLie
  set G1 : Set d.ambient := {X | X ∈ d.lie → ∀ g : ↥d.G,
      ((g : d.ambientˣ) : d.ambient) = expA F X →
        (((d.toSOV g : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) =
          expA F (adV d.QV X.2 : d.luoOf.EndV)} with hG1def
  have hG1 : G1 ∈ 𝓝 (0 : d.ambient) := d.eventually_toSOV_eq_expA
  set G2 : Set d.ambient := {X | X ∈ d.lieH0 →
      ∃ h : ↥d.H, (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X} with hG2def
  have hG2 : G2 ∈ 𝓝 (0 : d.ambient) := d.eventually_exists_mem_H_eq_expA
  have hκc : Continuous fun X : ↥d.lieH0 => d.toSoWLieU X := d.toSoWLieU.continuous
  have hTc : Continuous T := hTe.continuous
  set WH : Set ↥d.lieH0 := UΦ ∩ UH ∩ {X | (X : d.ambient) ∈ G1 ∩ G2} ∩
    {X | ‖lmulPi F (T (d.toSoWLieU X))‖ ≤ r ∧
      ‖lmulPi F (d.luoOf.extLieV ((d.toSoWLieU X).1 : d.luoOf.EndW))‖ ≤ r ∧
      ((d.toSoWLieU X).1 : d.luoOf.EndW) ∈ W1} with hWHdef
  have hWH : WH ∈ 𝓝 (0 : ↥d.lieH0) := by
    have hb := lmulPi_ball_mem_nhds F (A := d.luoOf.EndV) hr0
    refine inter_mem (inter_mem (inter_mem (hUΦo.mem_nhds hUΦ0) hUH)
      (continuous_subtypeVal.continuousAt.preimage_mem_nhds (inter_mem hG1 hG2))) ?_
    have hb' : ∀ᶠ a in 𝓝 (0 : d.luoOf.EndV), ‖lmulPi F a‖ ≤ r := hb
    have e1 : ∀ᶠ X in 𝓝 (0 : ↥d.lieH0), ‖lmulPi F (T (d.toSoWLieU X))‖ ≤ r :=
      ((hTc.comp hκc).tendsto' 0 0 (by simp)).eventually hb'
    have hf1 : Continuous fun X : ↥d.lieH0 => ((d.toSoWLieU X).1 : d.luoOf.EndW) :=
      continuous_subtypeVal.comp (_root_.continuous_fst.comp hκc)
    have e2 : ∀ᶠ X in 𝓝 (0 : ↥d.lieH0),
        ‖lmulPi F (d.luoOf.extLieV ((d.toSoWLieU X).1 : d.luoOf.EndW))‖ ≤ r :=
      (((IsModuleTopology.continuous_of_linearMap d.luoOf.extLieV).comp hf1).tendsto' 0 0
        (by simp)).eventually hb'
    have e3 : ∀ᶠ X in 𝓝 (0 : ↥d.lieH0), ((d.toSoWLieU X).1 : d.luoOf.EndW) ∈ W1 :=
      (hf1.tendsto' 0 0 (by simp)).eventually hW1
    exact e1.and (e2.and e3)
  have hN1 : j '' (Φ '' WH) ∈ 𝓝 (1 : ↥d.luoOf.UHbar) := by
    have := j.toHomeomorph.isOpenMap.image_mem_nhds (hΦn WH hWH)
    simpa using this
  obtain ⟨sH, hsH, hsHO⟩ := exists_lmulPi_sub_one_le_subset (F := F) (A := d.luoOf.EndV)
    (f := fun x : ↥d.luoOf.UHbar => ((x : ↥d.luoOf.SOV) : d.luoOf.EndVˣ))
    (IsInducing.subtypeVal.comp IsInducing.subtypeVal) rfl hN1
  -- the conditions on `(Y, N)`
  obtain ⟨O𝔥, hO𝔥, hO𝔥S⟩ := I.h𝔥.2
  obtain ⟨O𝔲, hO𝔲, hO𝔲S⟩ := I.h𝔲.2
  have hVp : {p | d.toSoWLieU.symm p ∈ WH} ∩ O𝔥 ×ˢ O𝔲 ∈
      𝓝 (0 : ↥d.luoOf.soW × ↥d.luoOf.lieU) :=
    inter_mem (d.toSoWLieU.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hWH))
      (prod_mem_nhds hO𝔥 hO𝔲)
  obtain ⟨sR, hsR, hsRV⟩ := hbasis _ hVp
  set s := min (min r sU) (min sH sR) with hsdef
  have hs0 : 0 < s := lt_min (lt_min hr0 hsU) (lt_min hsH hsR)
  have hsr : s ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hsU' : s ≤ sU := (min_le_left _ _).trans (min_le_right _ _)
  have hsH' : s ≤ sH := (min_le_right _ _).trans (min_le_left _ _)
  have hsR' : s ≤ sR := (min_le_right _ _).trans (min_le_right _ _)
  -- the rectangle `R = A_s × B_s`
  have hextc : Continuous fun Y : ↥d.luoOf.soW => d.luoOf.extLieV (Y : d.luoOf.EndW) :=
    (IsModuleTopology.continuous_of_linearMap d.luoOf.extLieV).comp continuous_subtypeVal
  have hAm : MeasurableSet (A s) :=
    (isClosed_le (continuous_norm.comp ((continuous_lmulPi F).comp hextc))
      continuous_const).measurableSet
  have hBm : MeasurableSet (B s) :=
    (isClosed_le (continuous_norm.comp ((continuous_lmulPi F).comp continuous_subtypeVal))
      continuous_const).measurableSet
  have hRV : A s ×ˢ B s ⊆ {p | d.toSoWLieU.symm p ∈ WH} ∩ O𝔥 ×ˢ O𝔲 :=
    (Set.prod_mono (fun Y (hY : Y ∈ A s) => show Y ∈ A sR from le_trans hY hsR')
      (fun N (hN : N ∈ B s) => show N ∈ B sR from le_trans hN hsR')).trans hsRV
  have h0A : (0 : ↥d.luoOf.soW) ∈ A s := by
    show ‖lmulPi F (d.luoOf.extLieV ((0 : ↥d.luoOf.soW) : d.luoOf.EndW))‖ ≤ s
    rw [ZeroMemClass.coe_zero, map_zero, lmulPi_zero, norm_zero]; exact hs0.le
  have h0B : (0 : ↥d.luoOf.lieU) ∈ B s := by
    show ‖lmulPi F ((0 : ↥d.luoOf.lieU) : d.luoOf.EndV)‖ ≤ s
    rw [ZeroMemClass.coe_zero, lmulPi_zero, norm_zero]; exact hs0.le
  have hAO : A s ⊆ O𝔥 := fun Y hY => (hRV (Set.mk_mem_prod hY h0B)).2.1
  have hBO : B s ⊆ O𝔲 := fun N hN => (hRV (Set.mk_mem_prod h0A hN)).2.2
  have hAn : A s ∈ 𝓝 (0 : ↥d.luoOf.soW) := by
    have h := ((continuous_lmulPi F).comp hextc).tendsto' (0 : ↥d.luoOf.soW) 0
      (by simp [lmulPi_zero])
    filter_upwards [h (Metric.closedBall_mem_nhds 0 hs0)] with Y hY
    exact mem_closedBall_zero_iff.1 hY
  have hBn : B s ∈ 𝓝 (0 : ↥d.luoOf.lieU) := by
    have h := ((continuous_lmulPi F).comp continuous_subtypeVal).tendsto' (0 : ↥d.luoOf.lieU) 0
      (by simp [lmulPi_zero])
    filter_upwards [h (Metric.closedBall_mem_nhds 0 hs0)] with N hN
    exact mem_closedBall_zero_iff.1 hN
  have hAc : IsCompact (A s) := by
    have he : Topology.IsClosedEmbedding
        fun Y : ↥d.luoOf.soW => d.luoOf.extLieV (Y : d.luoOf.EndW) :=
      LinearMap.isClosedEmbedding_of_injective
        (f := d.luoOf.extLieV ∘ₗ d.luoOf.soW.toSubmodule.subtype)
        (LinearMap.ker_eq_bot'.2 fun Y hY => Subtype.ext (by
          have := congrArg d.luoOf.comprW hY
          simpa [d.luoOf.comprW_extLieV] using this))
    exact he.isCompact_preimage (d.isCompact_lmulPi_closedBall s)
  have hBc : IsCompact (B s) := by
    have he : Topology.IsClosedEmbedding fun N : ↥d.luoOf.lieU => (N : d.luoOf.EndV) :=
      LinearMap.isClosedEmbedding_of_injective (f := d.luoOf.lieU.subtype)
        (Submodule.ker_subtype _)
    exact he.isCompact_preimage (d.isCompact_lmulPi_closedBall s)
  refine ⟨A s ×ˢ B s, hAm.prod hBm, ?_, ?_, ?_⟩
  · rw [Measure.prod_prod]
    exact mul_ne_zero (Measure.measure_pos_of_mem_nhds _ hAn).ne'
      (Measure.measure_pos_of_mem_nhds _ hBn).ne'
  · rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hAc.measure_lt_top.ne hBc.measure_lt_top.ne
  -- the two images
  set Q : Set d.HmodAGH := {q | ∃ X ∈ d.toSoWLieU ⁻¹' (A s ×ˢ B s), ∃ h : ↥d.H,
    (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieH0) : d.ambient) ∧
      q = (h : d.HmodAGH)} with hQdef
  set eA : Set ↥d.luoOf.Hbar' := {h | ∃ Y ∈ A s, ((((h : ↥d.luoOf.SOV) : d.luoOf.EndVˣ)) :
    d.luoOf.EndV) = expA F (d.luoOf.ofV (d.luoOf.extLie (d.luoOf.asW (Y : d.luoOf.EndW))))}
    with heAdef
  set eB : Set ↥d.luoOf.Ubar := {u | ∃ N ∈ B s, ((((u : ↥d.luoOf.SOV) : d.luoOf.EndVˣ)) :
    d.luoOf.EndV) = expA F (N : d.luoOf.EndV)} with heBdef
  have hset : j '' Q = {x | ∃ u ∈ eB, ∃ h ∈ eA, x = Subgroup.inclusion d.luoOf.Ubar_le_UHbar u *
      Subgroup.inclusion d.luoOf.Hbar'_le_UHbar h} := by
    obtain ⟨eUH, heUH⟩ := d.luoOf.exists_homeomorph_Ubar_prod_Hbar'
    -- `T(κ X) = ad X_V`
    have hTκ : ∀ X : ↥d.lieH0, T (d.toSoWLieU X) = adV d.QV (X : d.ambient).2 := fun X => by
      rw [hTapp]
      show d.luoOf.extLie (d.luoOf.fstA (d.toSOLin X)) + (d.luoOf.sndA (d.toSOLin X) -
        d.luoOf.extLie (d.luoOf.fstA (d.toSOLin X))) = _
      exact add_sub_cancel _ _
    -- the `H(F)`-factor of an element of `U(F)SO(W)(F)` is `g ⊕ 1` with `g = compr`
    have hfac : ∀ (u : ↥d.luoOf.Ubar) (h' : ↥d.luoOf.Hbar'), ∃ g : d.luoOf.EndWˣ,
        ((((h' : ↥d.luoOf.SOV) : d.luoOf.EndVˣ)) : d.luoOf.EndV) =
          d.luoOf.ofV (d.luoOf.extGrp (g : d.luoOf.EndW)) ∧
        d.luoOf.comprW ((((u : ↥d.luoOf.SOV) : d.luoOf.EndVˣ)) * (((h' : ↥d.luoOf.SOV) :
          d.luoOf.EndVˣ)) : d.luoOf.EndV) = g := by
      intro u h'
      obtain ⟨g, -, hg⟩ := Subgroup.mem_subgroupOf.1 h'.2
      refine ⟨g, by rw [← hg]; rfl, ?_⟩
      rw [← hg]
      exact d.luoOf.comprLie_mul_extGrp (Subgroup.mem_subgroupOf.1 u.2) _
    -- small elements of `T(R)` satisfy the hypotheses of `compr ∘ exp`
    have hTR : ∀ p ∈ A s ×ˢ B s, ‖lmulPi F (T p)‖ ≤ s := fun p hp => by
      rw [hTapp]; exact (norm_lmulPi_add_le F _ _).trans (max_le hp.1 hp.2)
    have hcm : ∀ p : ↥d.luoOf.soW × ↥d.luoOf.lieU, d.luoOf.IsComprMul (d.luoOf.asV (T p)) :=
      fun p => d.luoOf.isComprMul_extLie_add _ p.2.2
    have hcomprT : ∀ p : ↥d.luoOf.soW × ↥d.luoOf.lieU, ‖lmulPi F (T p)‖ ≤ r →
        d.luoOf.comprW (expA F (T p)) = expA F (p.1 : d.luoOf.EndW) := fun p hp => by
      rw [hrU _ hp (hcm p), hTapp, map_add, d.luoOf.comprW_extLieV,
        show d.luoOf.comprW (p.2 : d.luoOf.EndV) = d.luoOf.comprLie (d.luoOf.asV p.2) from rfl,
        d.luoOf.comprLie_eq_zero_of_mem_lieN (N := d.luoOf.asV p.2) p.2.2]
      exact congrArg (expA F) (add_zero _)
    -- `‖val u − 1‖` for a unit
    have hinvU : ∀ b : d.luoOf.EndVˣ, ‖lmulPi F ((b : d.luoOf.EndV) - 1)‖ ≤ s →
        ‖lmulPi F (((b⁻¹ : d.luoOf.EndVˣ) : d.luoOf.EndV) - 1)‖ ≤ s := fun b hb =>
      (norm_lmulPi_inv_sub_one_le F b (hb.trans_lt (hsr.trans_lt hr1))).trans hb
    ext x
    constructor
    · rintro ⟨q, ⟨X, hXR, h, hh, rfl⟩, rfl⟩
      have hXW : X ∈ WH := by
        have := (hRV hXR).1
        simpa only [Set.mem_ofPred_eq, ContinuousLinearEquiv.symm_apply_apply] using this
      obtain ⟨p, hpdef⟩ : ∃ p, p = d.toSoWLieU X := ⟨_, rfl⟩
      have hXR' : p ∈ A s ×ˢ B s := hpdef ▸ hXR
      have hval : ((((j (h : d.HmodAGH) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) :
          d.luoOf.EndV) = expA F (T p) := by
        rw [hj, hpdef, hTκ]
        exact hXW.1.2.1 (d.lie0_le_lie X.2.1) h hh
      obtain ⟨x, hxdef⟩ : ∃ x, x = j (h : d.HmodAGH) := ⟨_, rfl⟩
      rw [← hxdef] at hval ⊢
      obtain ⟨uh, huh⟩ : ∃ uh, uh = eUH.symm x := ⟨_, rfl⟩
      have hx : x = Subgroup.inclusion d.luoOf.Ubar_le_UHbar uh.1 *
          Subgroup.inclusion d.luoOf.Hbar'_le_UHbar uh.2 := by
        rw [← heUH, huh, Homeomorph.apply_symm_apply]
      have hxv : ((x : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) =
          ((uh.1 : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) * ((uh.2 : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) := by
        rw [hx]; rfl
      obtain ⟨g, hg, hgc⟩ := hfac uh.1 uh.2
      have hTp := hTR p hXR'
      have hgY : (g : d.luoOf.EndW) = expA F (p.1 : d.luoOf.EndW) := by
        rw [← hgc, ← Units.val_mul, ← hxv, hval, hcomprT p (hTp.trans hsr)]
      have hh' : ((((uh.2 : ↥d.luoOf.SOV) : d.luoOf.EndVˣ)) : d.luoOf.EndV) =
          expA F (d.luoOf.extLieV (p.1 : d.luoOf.EndW)) := by
        rw [hg, hgY, show expA F (d.luoOf.extLieV (p.1 : d.luoOf.EndW)) = _ from
          (hpdef ▸ hXW.2.2.2 : (p.1 : d.luoOf.EndW) ∈ W1)]
        rfl
      refine ⟨uh.1, ?_, uh.2, ⟨p.1, hXR'.1, hh'⟩, hx⟩
      -- the `U(F)`-factor
      have hu : ((uh.1 : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) =
          ((x : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) * ((uh.2 : ↥d.luoOf.SOV) : d.luoOf.EndVˣ)⁻¹ := by
        rw [hxv, mul_inv_cancel_right]
      have ha : ‖lmulPi F (((x : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) - 1 : d.luoOf.EndV)‖ ≤ s := by
        rw [hval, hexp1 _ (hTp.trans hsr)]; exact hTp
      have hb : ‖lmulPi F ((((uh.2 : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) - 1)‖ ≤ s := by
        rw [hh', hexp1 _ (hXR'.1.trans hsr)]; exact hXR'.1
      have hu1 : ‖lmulPi F ((((uh.1 : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) - 1)‖ ≤ s := by
        rw [hu, Units.val_mul]
        exact hmul s hsr _ _ ha (hinvU _ hb)
      have hlog' := hsUO uh.1 (hu1.trans hsU')
      obtain ⟨N', hN'⟩ : ∃ N', N' = eU.symm uh.1 := ⟨_, rfl⟩
      have hlog : ‖lmulPi F (N' : d.luoOf.EndV)‖ ≤ r := by rw [hN']; exact hlog'
      have hN'v : expA F (N' : d.luoOf.EndV) =
          ((((uh.1 : ↥d.luoOf.SOV) : d.luoOf.EndVˣ)) : d.luoOf.EndV) := by
        rw [expA_eq_exp_of_isNilpotent ⟨_, d.luoOf.pow_eq_zero_of_mem_lieU N'.2⟩]
        refine (heU N').symm.trans ?_
        rw [hN', Homeomorph.apply_symm_apply]
        rfl
      refine ⟨N', ?_, hN'v.symm⟩
      show ‖lmulPi F (N' : d.luoOf.EndV)‖ ≤ s
      rw [← hexp1 _ hlog, hN'v]; exact hu1
    · rintro ⟨u, ⟨N', hN', hu⟩, h', ⟨Y, hY, hh'⟩, rfl⟩
      -- `Y` satisfies the conditions of `W1`
      have hYW1 : (Y : d.luoOf.EndW) ∈ W1 := by
        have h3 := (hRV (Set.mk_mem_prod hY h0B)).1.2.2.2
        rwa [ContinuousLinearEquiv.apply_symm_apply] at h3
      have ha : ‖lmulPi F ((((u : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) - 1)‖ ≤ s := by
        rw [hu, hexp1 _ (hN'.trans hsr)]; exact hN'
      have hb : ‖lmulPi F ((((h' : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) - 1)‖ ≤ s := by
        rw [hh', show d.luoOf.ofV (d.luoOf.extLie (d.luoOf.asW (Y : d.luoOf.EndW))) =
          d.luoOf.extLieV (Y : d.luoOf.EndW) from rfl, hexp1 _ (hY.trans hsr)]; exact hY
      have hx1 := hmul s hsr _ _ ha hb
      obtain ⟨_, ⟨X, hXW, rfl⟩, hxj⟩ := hsHO (Subgroup.inclusion d.luoOf.Ubar_le_UHbar u *
        Subgroup.inclusion d.luoOf.Hbar'_le_UHbar h') (hx1.trans hsH')
      obtain ⟨h, hh, hΦ⟩ := hΦX X hXW.1.1.1
      refine ⟨Φ X, ⟨X, ?_, h, hh, hΦ⟩, hxj⟩
      obtain ⟨p, hpdef⟩ : ∃ p, p = d.toSoWLieU X := ⟨_, rfl⟩
      have hTp : ‖lmulPi F (T p)‖ ≤ r := hpdef ▸ hXW.2.1
      have hval : (((u : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) * ((h' : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) :
          d.luoOf.EndV) = expA F (T p) := by
        have e1 := congrArg (fun x : ↥d.luoOf.UHbar =>
          (((x : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV)) hxj
        have e1' : (((u : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) * ((h' : ↥d.luoOf.SOV) :
            d.luoOf.EndVˣ) : d.luoOf.EndV) =
            ((((j (Φ X) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) :=
          e1.symm
        rw [e1', hΦ, hj, hpdef, hTκ]
        exact hXW.1.2.1 (d.lie0_le_lie X.2.1) h hh
      have hTs : ‖lmulPi F (T p)‖ ≤ s := by
        rw [← hexp1 _ hTp, ← hval]; exact hx1
      -- the `so(W)`-coordinates agree
      obtain ⟨g, hg, hgc⟩ := hfac u h'
      have hgY : d.luoOf.ofV (d.luoOf.extGrp (g : d.luoOf.EndW)) =
          d.luoOf.ofV (d.luoOf.extGrp (expA F (Y : d.luoOf.EndW))) := by
        rw [← hg, hh']; exact hYW1
      have hcE : ∀ A : Module.End F d.luoOf.W,
          d.luoOf.comprW (d.luoOf.ofV (d.luoOf.extGrp A)) = A := fun A => by
        have := d.luoOf.comprLie_mul_extGrp (n := 1) d.luoOf.UV.one_mem A
        rw [Units.val_one] at this
        exact (congrArg d.luoOf.comprLie (one_mul _)).symm.trans this
      have hgY' : (g : d.luoOf.EndW) = expA F (Y : d.luoOf.EndW) := by
        have := congrArg d.luoOf.comprW hgY
        exact (hcE (g : d.luoOf.EndW)).symm.trans (this.trans (hcE _))
      have hY'' : expA F (p.1 : d.luoOf.EndW) = expA F (Y : d.luoOf.EndW) := by
        rw [← hcomprT p hTp, ← hval, ← hgY', ← hgc]
      have hW1'' : (p.1 : d.luoOf.EndW) ∈ W1 := hpdef ▸ hXW.2.2.2
      have hext : d.luoOf.extLieV (p.1 : d.luoOf.EndW) = d.luoOf.extLieV (Y : d.luoOf.EndW) := by
        refine hinj _ _ (hpdef ▸ hXW.2.2.1) (hY.trans hsr) ?_
        rw [show expA F (d.luoOf.extLieV (p.1 : d.luoOf.EndW)) = _ from hW1'',
          show expA F (d.luoOf.extLieV (Y : d.luoOf.EndW)) = _ from hYW1]
        exact congrArg (fun A : d.luoOf.EndW => d.luoOf.ofV (d.luoOf.extGrp A)) hY''
      show d.toSoWLieU X ∈ A s ×ˢ B s
      rw [← hpdef]
      refine ⟨show _ ≤ s by rw [hext]; exact hY, ?_⟩
      show ‖lmulPi F (p.2 : d.luoOf.EndV)‖ ≤ s
      have e2 : (p.2 : d.luoOf.EndV) = T p + -d.luoOf.extLieV (p.1 : d.luoOf.EndW) := by
        rw [hTapp]; abel
      rw [e2]
      refine (norm_lmulPi_add_le F _ _).trans (max_le hTs ?_)
      rw [lmulPi_neg, norm_neg, hext]; exact hY
  have hκm : Measurable d.toSoWLieU := d.toSoWLieU.continuous.measurable
  have hpre : d.toSoWLieU ⁻¹' (A s ×ˢ B s) ⊆ UH := fun X hX => by
    have := (hRV hX).1
    simp only [Set.mem_ofPred_eq, ContinuousLinearEquiv.symm_apply_apply] at this
    exact this.1.1.2
  rw [Measure.map_apply hκm (hAm.prod hBm), hUS _ (hκm (hAm.prod hBm)) hpre, Measure.prod_prod,
    hO𝔥S _ hAm hAO, hO𝔲S _ hBm hBO]
  rw [mul_comm (I.μH _), ← I.μUH_mul, ← hset, hμ,
    show Measure.map j Measure.haar = Measure.map j.toHomeomorph.toMeasurableEquiv Measure.haar
      from rfl, MeasurableEquiv.map_apply]
  congr 1
  exact (j.injective.preimage_image Q).symm

/-- **`dX` on `𝔥⁰` is `dY dN` on `so(W) × 𝔲`** for the measures of a `W1Input` whose measure on
`U(F)SO(W)(F)` is the push-forward of the Haar measure of `H(F)/A_{G,H}(F)`: both are additive Haar
measures, and they agree on one rectangle of positive finite measure
(`exists_rect_map_toSoWLieU_measH0`). -/
theorem map_toSoWLieU_measH0 (ψ : NontrivialAddChar F) (I : d.luoOf.W1Input ψ)
    (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar)
    (hj : ∀ h : ↥d.H,
      ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G))
    (hμ : I.μUH = Measure.map j Measure.haar) :
    Measure.map d.toSoWLieU d.measH0 = I.μ𝔥.prod I.μ𝔲 := by
  haveI := t2Space_of_moduleTopology F d.luoOf.EndW
  haveI := t2Space_of_moduleTopology F d.luoOf.EndV
  obtain ⟨_, _, _, _, _⟩ := submodule_topology d.luoOf.lieU
  obtain ⟨hW1, _, hW3, hW4, _⟩ := submodule_topology d.luoOf.soW.toSubmodule
  haveI : LocallyCompactSpace ↥d.luoOf.soW := hW1
  haveI : SigmaCompactSpace ↥d.luoOf.soW := hW3
  haveI : SecondCountableTopology ↥d.luoOf.soW := hW4
  obtain ⟨_, _, _, _, _⟩ := submodule_topology d.lieH0
  haveI := I.h𝔥.1
  haveI := I.h𝔲.1
  haveI := d.isExpCompatH_measH0.1
  haveI : (Measure.map d.toSoWLieU d.measH0).IsAddHaarMeasure :=
    d.toSoWLieU.isAddHaarMeasure_map d.measH0
  obtain ⟨R, hRm, hR0, hRtop, hReq⟩ := d.exists_rect_map_toSoWLieU_measH0 ψ I j hj hμ
  have hsm := Measure.isAddLeftInvariant_eq_smul (Measure.map d.toSoWLieU d.measH0)
    (I.μ𝔥.prod I.μ𝔲)
  rw [hsm] at hReq ⊢
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul] at hReq
  have h1 : (Measure.addHaarScalarFactor (Measure.map d.toSoWLieU d.measH0) (I.μ𝔥.prod I.μ𝔲) :
      ENNReal) = 1 := by
    have := (ENNReal.mul_left_inj hR0 hRtop).1 (hReq.trans (one_mul _).symm)
    exact this
  rw [ENNReal.coe_eq_one.1 h1, one_smul]

/-- **`K^Lie(F ∘ slice, x) = I(1, F ∘ σ, P(x))`** (`σ(Z) = ad⁻¹(0, Z)`) for the data of a
`W1Input` with `ξ_i = 1` whose measure on `U(F)SO(W)(F)` is the push-forward of the Haar measure
of `H(F)/A_{G,H}(F)` (`kernelLie_sliceV_eq_Ig_of_map`, `map_toSoWLieU_measH0`). -/
theorem kernelLie_sliceV_eq_Ig (ψ : NontrivialAddChar F) (I : d.luoOf.W1Input ψ)
    (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar)
    (hj : ∀ h : ↥d.H,
      ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G))
    (hμ : I.μUH = Measure.map j Measure.haar) (hξ : I.ξc = fun _ => 1)
    (Φ : ↥d.lieZero → ℂ)
    (hΦ : IsTestFn fun Z : ↥d.luoOf.soV => Φ (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩))
    (x : ↥d.G) :
    d.kernelLie ψ (fun X => Φ (d.sliceV X)) x =
      I.Ig (fun _ => 1) (fun Z => Φ (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩)) (d.toSOV x) :=
  d.kernelLie_sliceV_eq_Ig_of_map ψ I (d.map_toSoWLieU_measH0 ψ I j hj hμ) hξ Φ hΦ x

end GGPData

end GSpinGGP
