/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.FrameFlag

/-!
# Non-degenerate additive characters of the unipotent radical of a minimal parabolic subgroup

* `IsNondegAddChar Fl φ`: `n ↦ φ(P(n) - 1)`, `φ` a linear form on `End(V)`, is additive on the
  unipotent radical `N` of the stabilizer of `Fl`, and nontrivial on the unipotent radical of every
  proper parabolic subgroup containing this stabilizer.
* `frameChar`: for a hyperbolic frame `(e, f)`, `c : Fin n → K`, `w ∈ V` and `c' ∈ K`, the form
  `A ↦ ∑_{i+1<n} cᵢ b(f_{i+1}, A eᵢ) + b(f₀, A w) + c' b(f₁, A f₀)`.
* `IsHypFrame.isNondegAddChar_frameChar`: for a maximal frame with complement `W` it is a
  non-degenerate additive character of the flag of the frame, if all `cᵢ ≠ 0` and either
  `0 ≠ w ∈ W` and `c' = 0`, or `W = 0`, `w = 0` and `c' ≠ 0`.  The terms are the simple root
  coordinates `eᵢ ↦ e_{i+1}`, `w ↦ e₀` (types `B`, `²D`) and `f₀ ↦ e₁` (type `D`).

Algebra over a field of characteristic `≠ 2` (`0` for the last statement).
-/

noncomputable section

open Module QuadraticMap

namespace GSpinGGP

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V}

/-- **Non-degenerate additive characters** of `N = flagUnip Fl`, for a full flag `Fl`: the function
`n ↦ φ(P(n) - 1)`, with `φ` a linear form on `End(V)`, is additive on `N`, and is nontrivial on the
unipotent radical of every proper parabolic subgroup `Q ⊇ P_min = flagStab Fl`.

This is non-degeneracy in the usual sense (nontrivial on every simple root space): an additive
character factors through `N / [N, N]`, the sum over the simple roots `α` of the root spaces
`N_α / N_{2α}` (for `GSpin(V)` there are no roots `2α`); the image in it of the unipotent radical
of `Q` is the sum over the simple roots that are not roots of the Levi subgroup of `Q`; this set of
roots is nonempty for `Q` proper, and consists of one arbitrary simple root for `Q` maximal.

Unified: any field with `2` invertible. -/
structure IsNondegAddChar (Fl : IsotropicFlag Q) (φ : Module.End K V →ₗ[K] K) : Prop where
  add : ∀ n ∈ flagUnip Fl, ∀ n' ∈ flagUnip Fl,
    φ ((specP Q (n * n') : V →ₗ[K] V) - 1) =
      φ ((specP Q n : V →ₗ[K] V) - 1) + φ ((specP Q n' : V →ₗ[K] V) - 1)
  ne_zero : ∀ Fl' : IsotropicFlag Q, flagStab Fl ≤ flagStab Fl' → flagStab Fl' ≠ ⊤ →
    ∃ n ∈ flagUnip Fl', φ ((specP Q n : V →ₗ[K] V) - 1) ≠ 0

variable [FiniteDimensional K V]

/-- For `u ∈ Z_len` and `v ⊥ Z_len` the transvection `E(u, v)` is `P(n)` for some `n` in the
unipotent radical of the stabilizer of the flag. -/
theorem exists_mem_flagUnip_specP_eq_transvection (hQ : IsNondeg Q) {Fl : IsotropicFlag Q} {u v : V}
    (hu : u ∈ Fl.top) (hv : v ∈ (bform Q).orthogonal Fl.top) :
    ∃ n ∈ flagUnip Fl, ∀ x, specP Q n x =
      x + (2 * bform Q u x) • v - (2 * bform Q v x) • u - (2 * Q v * bform Q u x) • u := by
  have hu0 : Q u = 0 := Fl.isotropic _ u hu
  have huv : bform Q u v = 0 := LinearMap.BilinForm.mem_orthogonal_iff.1 hv u hu
  refine ⟨_, gspinTransvection_mem_flagUnip hQ hu0 huv hu fun i x hx => ?_,
    specP_gspinTransvection hQ hu0 huv⟩
  rw [bform_comm, show bform Q x v = 0 from LinearMap.BilinForm.mem_orthogonal_iff.1 hv x
    (Fl.strictMono.monotone (Fin.le_last _) hx), zero_smul]
  exact zero_mem _

/-- `f_{i+1}`, and `0` for `i = n - 1`. -/
def succVec {n : ℕ} (f : Fin n → V) (i : Fin n) : V :=
  if h : (i : ℕ) + 1 < n then f ⟨i + 1, h⟩ else 0

omit [FiniteDimensional K V] in
/-- The linear form `A ↦ ∑_{i+1<n} cᵢ b(f_{i+1}, A eᵢ) + b(f₀, A w) + c' b(f₁, A f₀)`. -/
def frameChar (Q : QuadraticForm K V) {n : ℕ} (e f : Fin n → V) (c : Fin n → K) (w : V)
    (c' : K) : Module.End K V →ₗ[K] K :=
  ∑ i, (c i • (bform Q (succVec f i)) ∘ₗ LinearMap.applyₗ (e i) +
    if (i : ℕ) = 0 then (bform Q (f i)) ∘ₗ LinearMap.applyₗ w +
      c' • (bform Q (succVec f i)) ∘ₗ LinearMap.applyₗ (f i) else 0)

omit [FiniteDimensional K V] in
theorem frameChar_apply {n : ℕ} {e f : Fin n → V} (c : Fin n → K) (w : V) (c' : K)
    (A : Module.End K V) :
    frameChar Q e f c w c' A = ∑ i, (c i * bform Q (succVec f i) (A (e i)) +
      if (i : ℕ) = 0 then bform Q (f i) (A w) + c' * bform Q (succVec f i) (A (f i)) else 0) := by
  rw [frameChar, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

omit [FiniteDimensional K V] in
/-- The value of `frameChar` at an endomorphism that vanishes on all `eᵢ`. -/
private theorem frameChar_of_apply_e {n : ℕ} {e f : Fin n → V} (c : Fin n → K) (w : V) (c' : K)
    {A : Module.End K V} (hA : ∀ i, A (e i) = 0) (h : 0 < n) :
    frameChar Q e f c w c' A = bform Q (f ⟨0, h⟩) (A w) +
      c' * bform Q (succVec f ⟨0, h⟩) (A (f ⟨0, h⟩)) := by
  rw [frameChar_apply, Finset.sum_eq_single ⟨0, h⟩]
  · simp [hA]
  · intro j _ hj
    rw [hA, ite_eq_right fun h0 => hj (Fin.ext h0)]; simp
  · simp

namespace IsHypFrame

variable {W : Submodule K V} {n : ℕ} {e f : Fin n → V}

section Pairings

variable (hF : IsHypFrame Q W e f)

include hF

omit [FiniteDimensional K V] in
theorem bform_f_span {s : Set (Fin n)} {j : Fin n} (hj : j ∉ s) {x : V}
    (hx : x ∈ Submodule.span K (e '' s)) : bform Q (f j) x = 0 := by
  rw [bform_comm]
  refine (mem_orthogonal_span_iff.2 ?_ : f j ∈ (bform Q).orthogonal _) x hx
  rintro _ ⟨i, hi, rfl⟩
  rw [bform_comm, hF.bform_fe, ite_eq_right (by rintro rfl; exact hj hi)]

omit [FiniteDimensional K V] in
/-- `f_{i+1}` is orthogonal to `e_l`, `l ≥ i + 2`. -/
private theorem bform_succVec_span {i : Fin n} {x : V}
    (hx : x ∈ Submodule.span K (e '' {l | (i : ℕ) + 1 < l})) : bform Q (succVec f i) x = 0 := by
  rw [succVec]
  split_ifs with h
  · exact hF.bform_f_span (by simp) hx
  · simp

end Pairings

/-! ### The unipotent radical of the flag of the frame -/

section Unip

variable (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q) {u : GSpin Q} (hu : u ∈ flagUnip (hF.flag hQ))

include hu

/-- `P(u) - 1` maps `⟨e_l : l ≥ m⟩` to `⟨e_l : l ≥ m + 1⟩`. -/
private theorem specP_sub_mem_span (m : ℕ) {x : V}
    (hx : x ∈ Submodule.span K (e '' {l | m ≤ (l : ℕ)})) :
    specP Q u x - x ∈ Submodule.span K (e '' {l | m + 1 ≤ (l : ℕ)}) := by
  rcases Nat.lt_or_ge m n with hm | hm
  · have h := hu.2.1 (⟨n - (m + 1), by rw [flag_len]; omega⟩ : Fin (hF.flag hQ).len) x (by
      refine (hF.flag_sub hQ ⟨n - (m + 1) + 1, by omega⟩).symm ▸ Submodule.span_mono
        (Set.image_mono fun l hl => ?_) hx
      simp only [Set.mem_ofPred_eq] at hl ⊢; omega)
    have h' := (hF.flag_sub hQ ⟨n - (m + 1), by omega⟩) ▸ h
    refine Submodule.span_mono (Set.image_mono fun l hl => ?_) h'
    simp only [Set.mem_ofPred_eq] at hl ⊢; omega
  · have h0 : ({l | m ≤ (l : ℕ)} : Set (Fin n)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun l hl => by
        have := l.isLt; simp only [Set.mem_ofPred_eq] at hl; omega
    rw [h0, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hx
    rw [hx, map_zero, sub_zero]; exact zero_mem _

private theorem specP_e_sub_mem (i : Fin n) :
    specP Q u (e i) - e i ∈ Submodule.span K (e '' {l | (i : ℕ) + 1 ≤ l}) :=
  hF.specP_sub_mem_span hQ hu i (Submodule.subset_span ⟨i, le_refl (i : ℕ), rfl⟩)

/-- `P(u) - 1` maps `W` to `⟨e_l⟩`. -/
private theorem specP_sub_mem_of_mem {w : V} (hw : w ∈ W) :
    specP Q u w - w ∈ Submodule.span K (e '' {l | 0 ≤ (l : ℕ)}) := by
  have htop : (hF.flag hQ).top = Submodule.span K (e '' {l | 0 ≤ (l : ℕ)}) := by
    refine (hF.flag_sub hQ (Fin.last n)).trans ?_
    congr 2; ext l; simp
  rw [← htop]
  refine hu.2.2.1 w (htop ▸ mem_orthogonal_span_iff.2 ?_)
  rintro _ ⟨i, -, rfl⟩
  exact hF.bform_e_mem hw i

/-- For `W = 0`, `P(u) - 1` maps `f₀` to `⟨e_l : l ≥ 1⟩`. -/
private theorem specP_f_sub_mem (hW : W = ⊥) {i : Fin n} (hi : (i : ℕ) = 0) :
    specP Q u (f i) - f i ∈ Submodule.span K (e '' {l | 1 ≤ (l : ℕ)}) := by
  set x := specP Q u (f i) - f i
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have hxe : ∀ j, polar Q x (e j) = 0 := fun j => by
    have h1 := hF.specP_e_sub_mem hQ ((flagUnip _).inv_mem hu) j
    have h3 := hF.bform_f_span (j := i) (by simp only [Set.mem_ofPred_eq]; omega) h1
    have h4 : bform Q (specP Q u (f i)) (e j) = bform Q (f i) (specP Q u⁻¹ (e j)) := by
      rw [← bform_specP u (f i), ← specP_mul_apply, mul_inv_cancel, map_one]; rfl
    rw [map_sub, sub_eq_zero] at h3
    rw [polar_eq_two_mul_bform, map_sub, LinearMap.sub_apply, h4, h3, sub_self, mul_zero]
  have hxs : x = ∑ j, polar Q x (f j) • e j := by
    have h := hF.proj_mem x
    rw [hW, Submodule.mem_bot, sub_eq_zero, frameSum] at h
    simpa only [hxe, zero_smul, add_zero] using h
  have hQx : Q x = 0 := by
    refine hF.isTotallyIsotropic_span_e x ?_
    rw [hxs]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hxf : polar Q x (f i) = 0 := by
    rw [polar, sub_add_cancel, specP_isometry, hQx, hF.apply_f_eq_zero]; simp
  rw [hxs]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [show j = i from Fin.ext (hj.trans hi.symm), hxf, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

end Unip

/-- `n ↦ frameChar (P(n) - 1)` is additive on the unipotent radical of the flag of the frame. -/
private theorem frameChar_mul (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q) (c : Fin n → K) {w : V}
    (hw : w ∈ W) {c' : K} (hc' : W = ⊥ ∨ c' = 0) {u u' : GSpin Q}
    (hu : u ∈ flagUnip (hF.flag hQ)) (hu' : u' ∈ flagUnip (hF.flag hQ)) :
    frameChar Q e f c w c' ((specP Q (u * u') : V →ₗ[K] V) - 1) =
      frameChar Q e f c w c' ((specP Q u : V →ₗ[K] V) - 1) +
        frameChar Q e f c w c' ((specP Q u' : V →ₗ[K] V) - 1) := by
  set A : Module.End K V := (specP Q u : V →ₗ[K] V) - 1
  set A' : Module.End K V := (specP Q u' : V →ₗ[K] V) - 1
  have h : ((specP Q (u * u') : V →ₗ[K] V) - 1 : Module.End K V) = A + A' + A * A' := by
    have : (specP Q (u * u') : V →ₗ[K] V) =
      ((specP Q u : V →ₗ[K] V) * (specP Q u' : V →ₗ[K] V) : Module.End K V) := by
      rw [map_mul]; rfl
    rw [this]; simp only [A, A']; noncomm_ring
  rw [h, map_add, map_add, add_eq_left, frameChar_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hAA : ∀ x, (A * A') x = specP Q u (specP Q u' x - x) - (specP Q u' x - x) := fun _ => rfl
  have h1 : bform Q (succVec f i) ((A * A') (e i)) = 0 :=
    hF.bform_succVec_span (hF.specP_sub_mem_span hQ hu _ (hF.specP_e_sub_mem hQ hu' i))
  rw [h1, mul_zero, zero_add]
  split_ifs with hi
  · have h2 : bform Q (f i) ((A * A') w) = 0 := hF.bform_f_span (by simp [hi])
      (hF.specP_sub_mem_span hQ hu _ (hF.specP_sub_mem_of_mem hQ hu' hw))
    rcases hc' with hW | rfl
    · have h3 : bform Q (succVec f i) ((A * A') (f i)) = 0 := hF.bform_succVec_span (by
        rw [hi]; exact hF.specP_sub_mem_span hQ hu _ (hF.specP_f_sub_mem hQ hu' hW hi))
      rw [h2, h3, mul_zero, add_zero]
    · rw [h2, zero_mul, add_zero]
  · rfl

omit [FiniteDimensional K V] in
private theorem bform_succVec_e (hF : IsHypFrame Q W e f) {i k : Fin n} (hk : (k : ℕ) = i + 1)
    (j : Fin n) :
    bform Q (succVec f j) (e k) = if j = i then ⅟2 else 0 := by
  rw [succVec]
  split_ifs with h h1 h1
  · rw [hF.bform_fe, ite_eq_left (Fin.ext (by simp only; omega))]
  · rw [hF.bform_fe, ite_eq_right fun h0 => h1 (Fin.ext (by
      have := congrArg Fin.val h0; simp only at this; omega))]
  · subst h1; have := k.isLt; omega
  · simp

/-- For a hyperbolic plane the stabilizer of the flag is the whole group. -/
private theorem flagStab_flag_eq_top (hQ : IsNondeg Q) {e f : Fin 1 → V}
    (hF : IsHypFrame Q ⊥ e f) : flagStab (hF.flag hQ) = ⊤ := by
  refine eq_top_iff.2 fun g _ => (hF.mem_flagStab_flag_iff hQ).2 fun i => ?_
  have hdim : finrank K V = 2 := by have := hF.finrank_add; rw [finrank_bot] at this; omega
  obtain ⟨t, ht, -⟩ := exists_smul_of_isometry_det_one hdim (hF.apply_e_eq_zero i)
    (hF.apply_f_eq_zero i) (hF.polar_ef_self i) (specP Q g : V →ₗ[K] V) (specP_isometry g)
    (det_specP g)
  rw [LinearEquiv.coe_toLinearMap] at ht
  rw [ht]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, le_refl i, rfl⟩)

omit [FiniteDimensional K V] in
/-- The value of `frameChar` at the transvection along `e_{k+1}` and `f_k`. -/
private theorem frameChar_step (hF : IsHypFrame Q W e f) (c : Fin n → K) {w : V} (hw : w ∈ W)
    (c' : K) {i k : Fin n} (hk : (k : ℕ) = i + 1) {g : GSpin Q} (hg : ∀ x, specP Q g x =
      x + (2 * bform Q (e k) x) • f i - (2 * bform Q (f i) x) • e k -
        (2 * Q (f i) * bform Q (e k) x) • e k) :
    frameChar Q e f c w c' ((specP Q g : V →ₗ[K] V) - 1) = -(c i * ⅟2) := by
  have hA : ∀ x, ((specP Q g : V →ₗ[K] V) - 1 : Module.End K V) x =
      (2 * bform Q (e k) x) • f i - (2 * bform Q (f i) x) • e k := fun x => by
    change specP Q g x - x = _
    rw [hg, hF.apply_f_eq_zero, mul_zero, zero_mul, zero_smul, sub_zero]; abel
  rw [frameChar_apply, Finset.sum_eq_single i]
  · rw [hA, hA, hA, hF.bform_ee, hF.bform_fe, hF.bform_e_mem hw, hF.bform_f_mem hw, hF.bform_ff,
      bform_comm Q (e k), hF.bform_fe, ite_eq_right (show ¬ k = i by rintro rfl; omega)]
    simp [hF.bform_succVec_e hk]
  · intro j _ hj
    rw [hA, hA, hA, hF.bform_ee, hF.bform_fe, hF.bform_e_mem hw, hF.bform_f_mem hw, hF.bform_ff,
      bform_comm Q (e k), hF.bform_fe]
    have h0 : (j : ℕ) = 0 → k ≠ j := fun h h' => by subst h'; omega
    rcases eq_or_ne (j : ℕ) 0 with h | h
    · simp [hj, h0 h]
    · simp [hj, h]
  · simp

/-! ### Non-degeneracy

`Z = Fl'.top` is the largest member of the second flag.  In each case `frameChar` does not vanish at
a transvection in the unipotent radical of the stabilizer of `Fl'`. -/

section NeZero

variable (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q) {Fl' : IsotropicFlag Q} {c : Fin n → K} {w : V}
  {c' : K}

include hF hQ

/-- The case of `e_{i+1} ∈ Z`, `f_i ⊥ Z`. -/
private theorem exists_ne_zero_of_mem (hc : ∀ i, c i ≠ 0) (hw : w ∈ W) {i k : Fin n}
    (hk : (k : ℕ) = i + 1) (he : e k ∈ Fl'.top) (hf : f i ∈ (bform Q).orthogonal Fl'.top) :
    ∃ g ∈ flagUnip Fl', frameChar Q e f c w c' ((specP Q g : V →ₗ[K] V) - 1) ≠ 0 := by
  obtain ⟨g, hg, hgx⟩ := exists_mem_flagUnip_specP_eq_transvection hQ he hf
  refine ⟨g, hg, ?_⟩
  rw [hF.frameChar_step c hw c' hk hgx]
  exact neg_ne_zero.2 (mul_ne_zero (hc i) (isUnit_of_invertible (⅟2 : K)).ne_zero)

/-- The case `Z = ⟨e_i⟩`. -/
private theorem exists_ne_zero_of_top_eq (hW : (Q.restrict W).Anisotropic) (hw : w ∈ W)
    (h : w ≠ 0 ∧ c' = 0 ∨ W = ⊥ ∧ c' ≠ 0) (hpos : 0 < n) (hn : W = ⊥ → 1 < n)
    (hZ : Fl'.top = Submodule.span K (Set.range e)) :
    ∃ g ∈ flagUnip Fl', frameChar Q e f c w c' ((specP Q g : V →ₗ[K] V) - 1) ≠ 0 := by
  have he : ∀ i, e i ∈ Fl'.top := fun i => hZ ▸ Submodule.subset_span ⟨i, rfl⟩
  have horth : ∀ v, (∀ i, bform Q (e i) v = 0) → v ∈ (bform Q).orthogonal Fl'.top := fun v hv =>
    hZ ▸ mem_orthogonal_span_iff.2 (Set.forall_mem_range.2 hv)
  rcases h with ⟨hw0, rfl⟩ | ⟨rfl, hc'⟩
  · -- the transvection along `e₀` and `w`
    obtain ⟨g, hg, hgx⟩ := exists_mem_flagUnip_specP_eq_transvection hQ (he ⟨0, hpos⟩)
      (horth w fun i => hF.bform_e_mem hw i)
    have hQw : Q w ≠ 0 := fun h0 => hw0 (congrArg Subtype.val (hW ⟨w, hw⟩ h0))
    have hww : 2 * bform Q w w = 2 * Q w := by
      rw [← polar_eq_two_mul_bform, polar_self, two_nsmul, two_mul]
    have hAw : ((specP Q g : V →ₗ[K] V) - 1 : Module.End K V) w = -(2 * Q w) • e ⟨0, hpos⟩ := by
      change specP Q g w - w = _
      rw [hgx, hF.bform_e_mem hw, hww]; simp
    refine ⟨g, hg, ?_⟩
    rw [frameChar_of_apply_e c w 0 (fun i => ?_) hpos, hAw, map_smul, hF.bform_fe]
    · simpa [Invertible.ne_zero (2 : K)] using hQw
    · change specP Q g (e i) - e i = _
      rw [hgx, hF.bform_ee, bform_comm Q w, hF.bform_e_mem hw]; simp
  · -- the transvection along `e₁` and `e₀`
    obtain ⟨g, hg, hgx⟩ := exists_mem_flagUnip_specP_eq_transvection hQ (he ⟨1, hn rfl⟩)
      (horth (e ⟨0, hpos⟩) fun i => hF.bform_ee i _)
    have hAf : ((specP Q g : V →ₗ[K] V) - 1 : Module.End K V) (f ⟨0, hpos⟩) = -e ⟨1, hn rfl⟩ := by
      change specP Q g (f _) - f _ = _
      rw [hgx, bform_comm Q (e _), bform_comm Q (e _), hF.bform_fe, hF.bform_fe]
      simp
    rw [Submodule.mem_bot] at hw
    subst hw
    refine ⟨g, hg, ?_⟩
    rw [frameChar_of_apply_e c 0 c' (fun i => ?_) hpos, hAf, map_neg,
      hF.bform_succVec_e (i := ⟨0, hpos⟩) rfl]
    · simpa [Invertible.ne_zero (2 : K)] using hc'
    · change specP Q g (e i) - e i = _
      rw [hgx, hF.bform_ee, hF.bform_ee]; simp

/-- The case of a member `Z` of the flag of the frame. -/
private theorem exists_ne_zero_of_flag (hW : (Q.restrict W).Anisotropic) (hc : ∀ i, c i ≠ 0)
    (hw : w ∈ W) (h : w ≠ 0 ∧ c' = 0 ∨ W = ⊥ ∧ c' ≠ 0) (hpos : 0 < n) (hn : W = ⊥ → 1 < n) {k : ℕ}
    (hk0 : k ≠ 0) (hkn : k ≤ n) (hZ : Fl'.top = Submodule.span K (e '' {i | n ≤ (i : ℕ) + k})) :
    ∃ g ∈ flagUnip Fl', frameChar Q e f c w c' ((specP Q g : V →ₗ[K] V) - 1) ≠ 0 := by
  rcases hkn.lt_or_eq with hkn | rfl
  · have he : e ⟨n - k, by omega⟩ ∈ Fl'.top := by
      rw [hZ]
      exact Submodule.subset_span ⟨_, show n ≤ n - k + k by omega, rfl⟩
    refine hF.exists_ne_zero_of_mem hQ hc hw (i := ⟨n - k - 1, by omega⟩)
      (show n - k = n - k - 1 + 1 by omega) he (hZ ▸ mem_orthogonal_span_iff.2 ?_)
    rintro _ ⟨i, hi, rfl⟩
    rw [bform_comm, hF.bform_fe, ite_eq_right fun h => by
      have := congrArg Fin.val h; simp only [Set.mem_ofPred_eq] at hi this; omega]
  · refine hF.exists_ne_zero_of_top_eq hQ hW hw h hpos hn (hZ.trans ?_)
    rw [show ({i | k ≤ (i : ℕ) + k} : Set (Fin k)) = Set.univ from
      Set.eq_univ_of_forall fun i => Nat.le_add_left _ _, Set.image_univ]

end NeZero

/-- The case `W = 0`, `Z = ⟨f₀, e₁, e₂, …⟩`. -/
private theorem exists_ne_zero_of_swap (hF : IsHypFrame Q ⊥ e f) (hQ : IsNondeg Q)
    {Fl' : IsotropicFlag Q} {c : Fin n → K} (hc : ∀ i, c i ≠ 0) (c' : K) (hn : 1 < n)
    (hZ : Fl'.top = Submodule.span K (hF.frameBasis ''
      {i | 2 ≤ wt n (finrank K (⊥ : Submodule K V)) i ∨
        wt n (finrank K (⊥ : Submodule K V)) i = -1})) :
    ∃ g ∈ flagUnip Fl', frameChar Q e f c 0 c' ((specP Q g : V →ₗ[K] V) - 1) ≠ 0 := by
  refine hF.exists_ne_zero_of_mem hQ hc (zero_mem _) (i := ⟨0, by omega⟩) (k := ⟨1, hn⟩) rfl
    (hZ ▸ Submodule.subset_span ⟨.inr (.inl ⟨1, hn⟩), Or.inl (by simp [frameWts]),
      hF.frameBasis_inr _⟩) (hZ ▸ mem_orthogonal_span_iff.2 ?_)
  rintro _ ⟨i | i | i, hi, rfl⟩
  · have := i.isLt; simp at this
  · have hi0 : i ≠ ⟨0, by omega⟩ := by
      rintro rfl; simp [frameWts] at hi
    rw [hF.frameBasis_inr, Sum.elim_inl, bform_comm, hF.bform_fe, ite_eq_right hi0]
  · rw [hF.frameBasis_inr, Sum.elim_inr, hF.bform_ff]

/-- **The simple root coordinates of a maximal frame form a non-degenerate additive character.**
The proof of non-degeneracy evaluates `frameChar` at transvections in the unipotent radical of the
stabilizer of the largest member `Z` of the second flag, which is a member of the flag of the frame,
or `⟨f₀, e₁, e₂, …⟩` if `W = 0`. -/
theorem isNondegAddChar_frameChar [CharZero K] (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q)
    (hW : (Q.restrict W).Anisotropic) {c : Fin n → K} (hc : ∀ i, c i ≠ 0) {w : V} (hw : w ∈ W)
    {c' : K} (h : w ≠ 0 ∧ c' = 0 ∨ W = ⊥ ∧ c' ≠ 0) :
    IsNondegAddChar (hF.flag hQ) (frameChar Q e f c w c') := by
  refine ⟨fun u hu u' hu' => hF.frameChar_mul hQ c hw (h.symm.imp And.left And.right) hu hu',
    fun Fl' hle hne => ?_⟩
  -- a frame of a hyperbolic plane has no proper parabolic subgroup
  have hn1 : 0 < n → W = ⊥ → 1 < n := by
    rintro hn0 rfl
    by_contra hn
    obtain rfl : n = 1 := by omega
    exact hne (top_le_iff.1 (hF.flagStab_flag_eq_top hQ ▸ hle))
  rcases mem_isFull_or_swap_of_flagStab_mapsTo hQ (hF.isFull_flag hQ hW) (hF.isFlagSplitting hQ)
    two_ne_zero two_zpow_injective (Fl'.isotropic (Fin.last _))
    (fun g hg z hz => flagStab_mapsTo (hle hg) _ hz) with ⟨k, hk⟩ | ⟨h0, hn, hk⟩
  · have hkn : (k : ℕ) < n + 1 := k.isLt
    have hZ : Fl'.top = Submodule.span K (e '' {i | n ≤ (i : ℕ) + k}) := hk.trans (hF.flag_sub hQ k)
    have hk0 : (k : ℕ) ≠ 0 := fun h0 => by
      have h1 : Fl'.top = ⊥ := by
        rw [hZ, h0, show ({i | n ≤ (i : ℕ) + 0} : Set (Fin n)) = ∅ from
          Set.eq_empty_of_forall_notMem fun l hl => by
            have := l.isLt; simp only [Set.mem_ofPred_eq] at hl; omega]
        simp
      have h3 := Fl'.strictMono (show (0 : Fin (Fl'.len + 1)) < Fin.last _ from
        Fin.pos_iff_ne_zero.2 fun h =>
          hne (flagStab_eq_top_of_len_eq_zero _ (congrArg Fin.val h)))
      rw [Fl'.sub_zero] at h3
      exact h3.ne h1.symm
    have hpos : 0 < n := by omega
    exact hF.exists_ne_zero_of_flag hQ hW hc hw h hpos (hn1 hpos) hk0 (by omega) hZ
  · have hW0 : W = ⊥ := by
      by_contra hne0
      have : 0 < finrank K W := Module.finrank_pos_iff.2 ((Submodule.nontrivial_iff_ne_bot).2 hne0)
      have h1 : hF.frameBasis (.inl ⟨0, this⟩) ∈
        wtSpan hF.frameBasis (wt n (finrank K W)) 0 := Submodule.subset_span ⟨_, rfl, rfl⟩
      rw [h0, Submodule.mem_bot] at h1
      exact hF.frameBasis.ne_zero _ h1
    subst hW0
    rw [Submodule.mem_bot] at hw
    subst hw
    exact hF.exists_ne_zero_of_swap hQ hc c' (hn1 hn rfl) hk

end IsHypFrame

end GSpinGGP
