/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ExpHaar
import GSpinGGP.Foundations.Determinant

/-!
# `e^A − 1` and `A` have the same image and the same determinant there, for small `A`

Over an ultrametric local field `F`, for an endomorphism `A` of a finite-dimensional `F`-vector
space near `0`, `e^A − 1 = A u` with `u = ∑ Aⁿ/(n+1)!` invertible, commuting with `A`, and close
to `1`.  Closeness to `1` in an ultrametric norm makes `u` an isometry, hence an isometry of every
`u`-stable subspace, and an isometry of a finite-dimensional normed space has a determinant of norm
`1` (`norm_det_eq_one_of_norm_map`).  This gives, uniformly in the subspace,
`|det(u|_P)|_F = 1` (`eventually_absF_det_restrict_eq_one`), and so:

* `eventually_range_expA_sub_one`: `Im(e^A − 1) = Im A` and
  `|det((e^A − 1)|_{Im(e^A − 1)})|_F = |det(A|_{Im A})|_F` for `A` near `0`.

This is the comparison `Δ(e^X) = Δ(X)` of the Lie algebra descent (Thesis §6.5, (6.5.9)), and the
determinant part of `D^G(e^X) = D^G(X)` (Thesis §2.1).
-/

noncomputable section

open Topology Filter

namespace GSpinGGP

section Isometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **A linear isometry of a finite-dimensional normed space over a proper field has determinant of
norm `1`**: the powers `Tⁿ` and `T⁻ⁿ` lie in the compact unit ball of `E →L[𝕜] E`, on which the
(continuous) determinant is bounded, so `‖det T‖^{±n}` is bounded. -/
theorem norm_det_eq_one_of_norm_map {T : E →ₗ[𝕜] E} (hT : ∀ v, ‖T v‖ = ‖v‖) :
    ‖LinearMap.det T‖ = 1 := by
  classical
  have : ProperSpace E := FiniteDimensional.proper 𝕜 E
  have : ProperSpace (E →L[𝕜] E) := FiniteDimensional.proper 𝕜 _
  -- the determinant is bounded on the unit ball of operators
  have hcont : Continuous fun M : E →L[𝕜] E => LinearMap.det (M : E →ₗ[𝕜] E) := by
    let b := Module.finBasis 𝕜 E
    refine continuous_det_of_continuous_repr b _ fun v i => ?_
    exact ((LinearMap.continuous_of_finiteDimensional (b.coord i)).comp
      (ContinuousLinearMap.apply 𝕜 E v).continuous)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E →L[𝕜] E) 1).exists_bound_of_continuousOn
    hcont.continuousOn
  have hb : ∀ S : E →ₗ[𝕜] E, (∀ v, ‖S v‖ = ‖v‖) → ‖LinearMap.det S‖ ≤ C := by
    intro S hS
    have hS1 : LinearMap.toContinuousLinearMap S ∈ Metric.closedBall (0 : E →L[𝕜] E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simp [LinearMap.coe_toContinuousLinearMap', hS]
    simpa using hC _ hS1
  have hpow : ∀ S : E →ₗ[𝕜] E, (∀ v, ‖S v‖ = ‖v‖) → ∀ n : ℕ, ∀ v, ‖(S ^ n) v‖ = ‖v‖ := by
    intro S hS n
    induction n with
    | zero => intro v; simp
    | succ n ih => intro v; rw [pow_succ, mul_apply_eq_comp, ih, hS]
  have hinj : Function.Injective T := by
    intro a b h
    have : ‖T (a - b)‖ = 0 := by simp [map_sub, h]
    rwa [hT, norm_eq_zero, sub_eq_zero] at this
  set e := LinearEquiv.ofInjectiveEndo T hinj
  have he : ∀ v, ‖(e.symm : E →ₗ[𝕜] E) v‖ = ‖v‖ := fun v => by
    rw [← hT]; congr 1; exact e.apply_symm_apply v
  have hdet0 : LinearMap.det T ≠ 0 := e.isUnit_det'.ne_zero
  have hdetinv : LinearMap.det (e.symm : E →ₗ[𝕜] E) = (LinearMap.det T)⁻¹ :=
    LinearEquiv.det_coe_symm e
  have h1 : ∀ n : ℕ, ‖LinearMap.det T‖ ^ n ≤ C := fun n => by
    rw [← norm_pow, ← map_pow]; exact hb _ (hpow T hT n)
  have h2 : ∀ n : ℕ, ‖LinearMap.det T‖⁻¹ ^ n ≤ C := fun n => by
    rw [← norm_inv, ← norm_pow, ← hdetinv, ← map_pow]; exact hb _ (hpow _ he n)
  have hpos : 0 < ‖LinearMap.det T‖ := norm_pos_iff.mpr hdet0
  rcases lt_trichotomy ‖LinearMap.det T‖ 1 with hlt | heq | hgt
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (one_lt_inv₀ hpos |>.mpr hlt)
    exact absurd (h2 n) (not_le.mpr hn)
  · exact heq
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hgt
    exact absurd (h1 n) (not_le.mpr hn)

omit [ProperSpace 𝕜] [FiniteDimensional 𝕜 E] in
/-- In an ultrametric normed space, `‖T v − v‖ < ‖v‖` for `v ≠ 0` makes `T` an isometry. -/
theorem norm_map_eq_of_norm_sub_lt [IsUltrametricDist E] {T : E →ₗ[𝕜] E}
    (hT : ∀ v ≠ 0, ‖T v - v‖ < ‖v‖) (v : E) : ‖T v‖ = ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hT v hv).ne'
  rw [add_sub_cancel] at h
  rw [h, max_eq_left (hT v hv).le]

end Isometry

section Uniform

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [TopologicalSpace (Module.End F V)] [IsModuleTopology F (Module.End F V)]

/-- **Endomorphisms near `1` have unit determinant on every stable subspace**, uniformly in the
subspace (`F` ultrametric): in the sup norm of a basis, `‖U − 1‖ < 1` makes `U` an isometry,
hence an isometry of every `U`-stable subspace (`norm_map_eq_of_norm_sub_lt`,
`norm_det_eq_one_of_norm_map`). -/
theorem eventually_absF_det_restrict_eq_one :
    ∀ᶠ U : Module.End F V in 𝓝 1, Function.Injective U ∧
      ∀ (P : Submodule F V) (hP : ∀ v ∈ P, U v ∈ P),
        absF (LinearMap.det (U.restrict hP)) = 1 := by
  classical
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let _ := isTopologicalRing_of_moduleTopology F (Module.End F V)
  set n := Module.finrank F V
  let e : V ≃ₗ[F] (Fin n → F) := (Module.finBasis F V).equivFun
  let φ : Module.End F V →ₗ[F] ((Fin n → F) →L[F] (Fin n → F)) :=
    (LinearMap.toContinuousLinearMap : ((Fin n → F) →ₗ[F] (Fin n → F)) ≃ₗ[F] _).toLinearMap ∘ₗ
      (e.conj).toLinearMap
  have hφ : Continuous φ := IsModuleTopology.continuous_of_linearMap φ
  have hφapp : ∀ M w, φ M w = e (M (e.symm w)) := fun M w => rfl
  have hmem : (fun M => φ (M - 1)) ⁻¹' Metric.ball 0 1 ∈ 𝓝 (1 : Module.End F V) :=
    ((hφ.comp (continuous_id.sub continuous_const)).continuousAt).preimage_mem_nhds
      (by simp [Metric.ball_mem_nhds])
  filter_upwards [hmem] with U hU
  have hU' : ‖φ (U - 1)‖ < 1 := by simpa using hU
  -- `T = e U e⁻¹` is an isometry of `Fⁿ`
  set T : (Fin n → F) →ₗ[F] (Fin n → F) := e.conj U with hTdef
  have hTapp : ∀ w, T w = e (U (e.symm w)) := fun w => rfl
  have hTsmall : ∀ w ≠ 0, ‖T w - w‖ < ‖w‖ := by
    intro w hw
    have : T w - w = φ (U - 1) w := by
      rw [hφapp, hTapp, LinearMap.sub_apply, map_sub, one_apply_eq_self,
        LinearEquiv.apply_symm_apply]
    rw [this]
    calc ‖φ (U - 1) w‖ ≤ ‖φ (U - 1)‖ * ‖w‖ := (φ (U - 1)).le_opNorm w
      _ < 1 * ‖w‖ := by gcongr
      _ = ‖w‖ := one_mul _
  have hTiso := norm_map_eq_of_norm_sub_lt hTsmall
  refine ⟨fun a b hab => ?_, fun P hP => ?_⟩
  · have hinj : Function.Injective T := by
      intro x y hxy
      have : ‖T (x - y)‖ = 0 := by simp [map_sub, hxy]
      rwa [hTiso, norm_eq_zero, sub_eq_zero] at this
    have : T (e a) = T (e b) := by simp [hTapp, hab]
    exact e.injective (hinj this)
  · set P' := P.map (e : V →ₗ[F] (Fin n → F))
    have hP' : ∀ w ∈ P', T w ∈ P' := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨U v, hP v hv, ?_⟩
      simp [hTapp]
    let es : P ≃ₗ[F] P' := e.submoduleMap P
    have hconj : T.restrict hP' =
        (es : P →ₗ[F] P') ∘ₗ U.restrict hP ∘ₗ (es.symm : P' →ₗ[F] P) := by
      refine LinearMap.ext fun w => Subtype.ext ?_
      obtain ⟨v, rfl⟩ := es.surjective w
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
      change e (U (e.symm (e (v : V)))) = e (U (v : V))
      rw [LinearEquiv.symm_apply_apply]
    have hdet : LinearMap.det (U.restrict hP) = LinearMap.det (T.restrict hP') := by
      rw [hconj, LinearMap.det_conj]
    rw [hdet]
    refine absF_eq_one_of_norm_eq_one (norm_det_eq_one_of_norm_map fun w => ?_)
    change ‖T (w : Fin n → F)‖ = ‖(w : Fin n → F)‖
    exact hTiso _

/-- **`e^A − 1` and `A` have the same image, and the same determinant on it**, for `A` near `0`
(`F` ultrametric): `e^A − 1 = A u` with `u` invertible, commuting with `A`, and of unit
determinant on the `u`-stable subspace `Im A` (`exists_expA_sub_one_eq_mul`,
`eventually_absF_det_restrict_eq_one`). -/
theorem eventually_range_expA_sub_one :
    ∀ᶠ A in 𝓝 (0 : Module.End F V),
      LinearMap.range (expA F A - 1) = LinearMap.range A ∧
      absF (LinearMap.det ((expA F A - 1).restrict (p := LinearMap.range (expA F A - 1))
        (q := LinearMap.range (expA F A - 1)) (fun v _ => LinearMap.mem_range_self _ v))) =
      absF (LinearMap.det (A.restrict (p := LinearMap.range A) (q := LinearMap.range A)
        (fun v _ => LinearMap.mem_range_self _ v))) := by
  obtain ⟨u, hu, hu0, hev⟩ := exists_expA_sub_one_eq_mul F (A := Module.End F V)
  have hu1 : ∀ᶠ A in 𝓝 (0 : Module.End F V), Function.Injective (u A) ∧
      ∀ (P : Submodule F V) (hP : ∀ v ∈ P, u A v ∈ P),
        absF (LinearMap.det ((u A).restrict hP)) = 1 :=
    hu.tendsto.eventually (hu0 ▸ eventually_absF_det_restrict_eq_one)
  filter_upwards [hev, hu1] with A ⟨hfac, hcomm⟩ ⟨hinj, hdet⟩
  have hc : Commute A (u A) := hcomm A (Commute.refl A)
  have hsurj : Function.Surjective (u A) := LinearMap.injective_iff_surjective.mp hinj
  have hrange : LinearMap.range (A * u A) = LinearMap.range A := by
    rw [Module.End.mul_eq_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr hsurj)]
  have hR : ∀ v ∈ LinearMap.range A, u A v ∈ LinearMap.range A := by
    rintro _ ⟨w, rfl⟩
    exact ⟨u A w, by rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp]⟩
  have hR' : ∀ v ∈ LinearMap.range A, (A * u A) v ∈ LinearMap.range A := fun v _ =>
    ⟨u A v, rfl⟩
  have hRA : ∀ v ∈ LinearMap.range A, A v ∈ LinearMap.range A := fun v _ =>
    LinearMap.mem_range_self _ v
  rw [hfac]
  refine ⟨hrange, ?_⟩
  have hsplit : (A * u A).restrict hR' = A.restrict hRA * (u A).restrict hR := by
    ext w; simp [LinearMap.coe_restrict_apply]
  have key : ∀ {R R' : Submodule F V}, R = R' → ∀ (h : ∀ v ∈ R, (A * u A) v ∈ R)
      (h' : ∀ v ∈ R', (A * u A) v ∈ R'),
      LinearMap.det ((A * u A).restrict h) = LinearMap.det ((A * u A).restrict h') := by
    rintro R R' rfl h h'; rfl
  rw [key hrange _ hR', hsplit, map_mul, absF_mul, hdet _ hR, mul_one]

end Uniform

end GSpinGGP
