/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.QuadraticForms
import GSpinGGP.Foundations.Determinant

/-!
# Hyperbolic pairs as eigenvectors of isometries

For a hyperbolic pair `f, f'` (`Q f = Q f' = 0`, `polar f f' = 1`) spanning a plane `U₀`:

* `exists_hypPair_of_isHypPlane`: a hyperbolic plane has a hyperbolic pair;
* `apply_smul_add_smul_hypPair`: `Q(a f + b f') = a b`, so the isotropic vectors of `U₀` lie on the
  two lines `K f` and `K f'`;
* `finite_isTotallyIsotropic_of_isHypPlane`: a hyperbolic plane has finitely many totally isotropic
  subspaces;
* `exists_smul_of_isometry_of_not_mem_span`: an isometry `R` preserving `U₀` with `R f ∉ K f'` and
  `R f' ∉ K f` scales `f` and `f'` by inverse scalars;
* `exists_smul_of_range_sub_one_le`: a semisimple isometry `M` of determinant `1`, `M ≠ 1`, with
  `im(M − 1)` inside a plane containing a hyperbolic pair, has `im(M − 1)` equal to that plane and
  scales the pair by inverse scalars.
-/

open QuadraticMap

namespace GSpinGGP

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- A hyperbolic plane has a hyperbolic pair (an isotropic line from the Witt index, then
`exists_hyperbolicPair_of_isotropic`). -/
theorem exists_hypPair_of_isHypPlane [Invertible (2 : K)] [FiniteDimensional K V]
    (hQ : IsHypPlane Q) : ∃ f f' : V, Q f = 0 ∧ Q f' = 0 ∧ polar Q f f' = 1 := by
  obtain ⟨U, hU, hdim⟩ := exists_wittIndex Q
  rw [hQ.2.2] at hdim
  obtain ⟨f, hfU, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) fun h => by
    rw [h, finrank_bot] at hdim; exact zero_ne_one hdim
  obtain ⟨f', hf', hp⟩ := exists_hyperbolicPair_of_isotropic hQ.2.1 hf0 (hU f hfU)
  exact ⟨f, f', hU f hfU, hf', hp⟩

variable {f f' : V}

/-- `Q(a f + b f') = a b` for a hyperbolic pair `f, f'`. -/
theorem apply_smul_add_smul_hypPair (hf : Q f = 0) (hf' : Q f' = 0) (hp : polar Q f f' = 1)
    (a b : K) : Q (a • f + b • f') = a * b := by
  have hpol : polar Q (a • f) (b • f') = Q (a • f + b • f') - Q (a • f) - Q (b • f') := rfl
  rw [polar_smul_left, polar_smul_right, hp, QuadraticMap.map_smul,
    QuadraticMap.map_smul, hf, hf'] at hpol
  simp only [smul_eq_mul, mul_one, mul_zero, sub_zero] at hpol
  linear_combination -hpol

/-- **A hyperbolic plane has finitely many totally isotropic subspaces**: `0` and the two lines of a
hyperbolic pair. -/
theorem finite_isTotallyIsotropic_of_isHypPlane [Invertible (2 : K)] [FiniteDimensional K V]
    (hQ : IsHypPlane Q) : {Z : Submodule K V | IsTotallyIsotropic Q Z}.Finite := by
  obtain ⟨f, f', hf, hf', hp⟩ := exists_hypPair_of_isHypPlane hQ
  have hf0 : f ≠ 0 := by rintro rfl; simp at hp
  have hf'0 : f' ≠ 0 := by rintro rfl; simp at hp
  refine (Set.toFinite {⊥, K ∙ f, K ∙ f'}).subset fun Z hZ => ?_
  suffices h : Z ≤ K ∙ f ∨ Z ≤ K ∙ f' by
    rcases h with h | h
    · rcases (nonzero_span_atom f hf0).le_iff.1 h with h | h <;> simp [h]
    · rcases (nonzero_span_atom f' hf'0).le_iff.1 h with h | h <;> simp [h]
  -- otherwise `Z` contains `v = a f + b f'` with `b ≠ 0` and `w = a' f + b' f'` with `a' ≠ 0`;
  -- `Q v = Q w = Q (v + w) = 0` forces `a = b' = 0` and `a' b = 0`
  by_contra! hne
  obtain ⟨⟨v, hvZ, hv⟩, w, hwZ, hw⟩ := hne.imp SetLike.not_le_iff_exists.1
    SetLike.not_le_iff_exists.1
  obtain ⟨a, b, rfl⟩ : ∃ a b : K, v = a • f + b • f' :=
    ⟨_, _, eq_polar_smul_add_of_hypPair hQ.1 hf hf' hp v⟩
  obtain ⟨a', b', rfl⟩ : ∃ a b : K, w = a • f + b • f' :=
    ⟨_, _, eq_polar_smul_add_of_hypPair hQ.1 hf hf' hp w⟩
  have hb : b ≠ 0 := by
    rintro rfl
    exact hv (by simpa using Submodule.smul_mem _ a (Submodule.mem_span_singleton_self f))
  have ha' : a' ≠ 0 := by
    rintro rfl
    exact hw (by simpa using Submodule.smul_mem _ b' (Submodule.mem_span_singleton_self f'))
  have h1 := hZ _ hvZ
  have h2 := hZ _ hwZ
  have h3 := hZ _ (Z.add_mem hvZ hwZ)
  rw [show a • f + b • f' + (a' • f + b' • f') = (a + a') • f + (b + b') • f' by module] at h3
  rw [apply_smul_add_smul_hypPair hf hf' hp] at h1 h2 h3
  obtain rfl := (mul_eq_zero.1 h1).resolve_right hb
  obtain rfl := (mul_eq_zero.1 h2).resolve_left ha'
  simp [hb, ha'] at h3

/-- **An isometry preserving the plane of a hyperbolic pair, and moving neither `f` onto the line
of `f'` nor `f'` onto the line of `f`, is diagonal in `f, f'`**: `R f = a f`, `R f' = a⁻¹ f'`. -/
theorem exists_smul_of_isometry_of_not_mem_span [Invertible (2 : K)] {U₀ : Submodule K V}
    (hU₀ : Module.finrank K U₀ = 2) (hfU : f ∈ U₀) (hf'U : f' ∈ U₀) (hf : Q f = 0)
    (hf' : Q f' = 0) (hp : polar Q f f' = 1) (R : V →ₗ[K] V) (hR : ∀ v, Q (R v) = Q v)
    (hRU : ∀ u ∈ U₀, R u ∈ U₀) (h1 : R f ∉ K ∙ f') (h2 : R f' ∉ K ∙ f) :
    ∃ a : Kˣ, R f = (a : K) • f ∧ R f' = ((a⁻¹ : Kˣ) : K) • f' := by
  obtain ⟨a, b, hab⟩ := exists_eq_smul_add_smul_of_hypPair hU₀ hfU hf'U hf hf' hp (hRU f hfU)
  obtain ⟨a', b', hab'⟩ := exists_eq_smul_add_smul_of_hypPair hU₀ hfU hf'U hf hf' hp (hRU f' hf'U)
  have e1 : a * b = 0 := by rw [← apply_smul_add_smul_hypPair hf hf' hp, ← hab, hR, hf]
  have e2 : a' * b' = 0 := by rw [← apply_smul_add_smul_hypPair hf hf' hp, ← hab', hR, hf']
  have ha : a ≠ 0 := by
    rintro rfl
    apply h1
    rw [hab, zero_smul, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f')
  have hb' : b' ≠ 0 := by
    rintro rfl
    apply h2
    rw [hab', zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f)
  have hb : b = 0 := (mul_eq_zero.1 e1).resolve_left ha
  have ha' : a' = 0 := (mul_eq_zero.1 e2).resolve_right hb'
  have hRf : R f = a • f := by rw [hab, hb, zero_smul, add_zero]
  have hRf' : R f' = b' • f' := by rw [hab', ha', zero_smul, zero_add]
  have hab1 : a * b' = 1 := by
    have h : polar Q (R f) (R f') = polar Q f f' := polar_isometry ⟨R, hR⟩ f f'
    rw [hRf, hRf', polar_smul_left, polar_smul_right, hp, smul_eq_mul, smul_eq_mul,
      mul_one] at h
    exact h
  refine ⟨Units.mk0 a ha, hRf, ?_⟩
  rw [hRf', Units.val_inv_eq_inv_val, Units.val_mk0, eq_inv_of_mul_eq_one_right hab1]

/-- **A semisimple isometry of determinant `1` moving only a hyperbolic plane is diagonal on it.**
Let `M ≠ 1` be a semisimple isometry with `det M = 1`, and suppose `S = im(M − 1)` lies in a plane
`P` containing a hyperbolic pair `f, f'`.  Then `S = P` and `M f = μ f`, `M f' = μ⁻¹ f'`.
`V = ker(M − 1) ⊕ S` (`M` semisimple), so `det M|_S = 1`.  `S ≠ 0` as `M ≠ 1`; if `dim S = 1`,
`M|_S` is a scalar of determinant `1`, hence `1`, so `S ⊆ ker(M − 1)`, impossible; so `S = P` and
`exists_smul_of_det_restrict_eq_one` applies. -/
theorem exists_smul_of_range_sub_one_le [Invertible (2 : K)] [FiniteDimensional K V]
    {M : Module.End K V} (hM : ∀ v, Q (M v) = Q v) (hss : M.IsSemisimple)
    (hdet : LinearMap.det M = 1) (hM1 : M ≠ 1) {P : Submodule K V}
    (hP : Module.finrank K P = 2) {f f' : V} (hfP : f ∈ P) (hf'P : f' ∈ P) (hf : Q f = 0)
    (hf' : Q f' = 0) (hp : polar Q f f' = 1) (hle : LinearMap.range (M - 1) ≤ P) :
    LinearMap.range (M - 1) = P ∧
      ∃ μ : Kˣ, M f = (μ : K) • f ∧ M f' = ((μ⁻¹ : Kˣ) : K) • f' := by
  classical
  have hT : (M - 1).IsSemisimple := by
    have := (Module.End.isSemisimple_sub_algebraMap_iff (μ := (1 : K))).mpr hss
    rwa [map_one] at this
  have hdisj := disjoint_ker_range_of_isSemisimple hT
  have hcompl := isCompl_ker_range_of_isSemisimple hT
  set S := LinearMap.range (M - 1) with hSdef
  have hMS : ∀ v ∈ S, M v ∈ S := mapsTo_range_sub_one_of_commute (Commute.refl M)
  have hMK : ∀ v ∈ LinearMap.ker (M - 1), M v ∈ LinearMap.ker (M - 1) :=
    mapsTo_ker_sub_one_of_commute (Commute.refl M)
  have hdetK : LinearMap.det (M.restrict hMK) = 1 := by
    have e : M.restrict hMK = LinearMap.id := LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by
      have : (M - 1) v = 0 := hv
      rw [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at this
      simpa [LinearMap.coe_restrict_apply] using this)
    rw [e, LinearMap.det_id]
  have hdetS : LinearMap.det (M.restrict hMS) = 1 := by
    have h := det_eq_det_restrict_mul_det_restrict hcompl hMK hMS
    rw [hdetK, one_mul] at h
    rw [← h, hdet]
  have hS0 : (∀ v ∈ S, M v = v) → S = ⊥ := fun h => by
    refine eq_bot_iff.mpr fun v hv => ?_
    have hk : v ∈ LinearMap.ker (M - 1) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, h v hv, sub_self]
    exact hdisj.le_bot ⟨hk, hv⟩
  have hSne : S ≠ ⊥ := fun hS => hM1 (sub_eq_zero.mp (LinearMap.range_eq_bot.mp hS))
  have hS2 : Module.finrank K S ≤ 2 := hP ▸ Submodule.finrank_mono hle
  have hSpos : 0 < Module.finrank K S :=
    Nat.pos_of_ne_zero fun h => hSne (Submodule.finrank_eq_zero.mp h)
  interval_cases hd : Module.finrank K S
  · obtain ⟨c, hc⟩ :=
      (LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd (M.restrict hMS)).exists
    have hc1 : c = 1 := by
      have := hdetS
      rw [hc, LinearMap.det_smul, LinearMap.det_id, hd, pow_one, mul_one] at this
      exact this
    exact absurd (hS0 fun v hv => by
      have := congrArg Subtype.val (LinearMap.congr_fun hc ⟨v, hv⟩)
      simpa [LinearMap.coe_restrict_apply, hc1] using this) hSne
  · have hSP : S = P := Submodule.eq_of_le_of_finrank_eq hle (hd.trans hP.symm)
    refine ⟨hSP, ?_⟩
    have hdetP : LinearMap.det (M.restrict (hSP ▸ hMS : ∀ v ∈ P, M v ∈ P)) = 1 := by
      rw [← hdetS]
      exact det_restrict_congr rfl hSP.symm _ _
    exact exists_smul_of_det_restrict_eq_one hM hP _ hfP hf'P hf hf' hp hdetP

end GSpinGGP
