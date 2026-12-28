/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.TorusCount

/-!
# Elements commuting with two elements of a torus

Let `x, y ∈ GSpin(Q)` over a field of characteristic `0`, with `P(x)`, `P(y)` diagonal in a common
hyperbolic frame `eᵢ, fᵢ` whose orthogonal complement is `ker (P(x) − 1)`: `P(x) eᵢ = μᵢ eᵢ`,
`P(y) eᵢ = νᵢ eᵢ`.

* `Steinberg.mem_hypTorus_of_commute_pair`: if the pairs `(μᵢ, νᵢ)` are distinct up to inversion,
  then every `s ∈ GSpin(Q)` commuting with `x` and `y` and fixing `ker (P(x) − 1)` pointwise has
  `P(s)` in the split torus of the frame.
* `Steinberg.eigenvalues_ne_of_commute_diag`: the pairs `(μᵢ, νᵢ)` are distinct up to inversion if
  the skew endomorphisms commuting with `P(x)` and `P(y)` and vanishing on `ker (P(x) − 1)` commute.
-/

noncomputable section

open QuadraticMap Module CliffordAlgebra
open scoped TensorProduct

namespace GSpinGGP

namespace Steinberg

variable {K : Type*} [Field K] [CharZero K] [Invertible (2 : K)]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}

omit [CharZero K] [FiniteDimensional K V] in
/-- The reflection in `e − b f`, for a hyperbolic pair `e, f` and `b ≠ 0`, exchanges `e` with `b f`
and `f` with `b⁻¹ e`. -/
private theorem quadReflection_hypPair {e f : V} (he : polar Q e e = 0) (hf : polar Q f f = 0)
    (hef : polar Q e f = 1) {b : K} (hb : b ≠ 0) :
    Q (e - b • f) = -b ∧ quadReflection Q (e - b • f) e = b • f ∧
      quadReflection Q (e - b • f) f = b⁻¹ • e := by
  have hfe : polar Q f e = 1 := by rw [polar_comm, hef]
  have hQ : Q (e - b • f) = -b := by
    have h : (2 : K) * Q (e - b • f) = 2 * -b := by
      have h := polar_self Q (e - b • f)
      rw [two_nsmul, ← two_mul] at h
      rw [← h]
      simp only [polar_sub_left, polar_sub_right, polar_smul_left, polar_smul_right, he, hf, hef,
        hfe, smul_eq_mul]
      ring
    exact mul_left_cancel₀ (Invertible.ne_zero (2 : K)) h
  refine ⟨hQ, ?_, ?_⟩ <;>
    rw [quadReflection_apply, hQ] <;>
    simp only [polar_sub_left, polar_smul_left, he, hf, hef, hfe, smul_eq_mul, smul_sub, smul_smul]
  · match_scalars <;> field_simp <;> ring
  · match_scalars <;> field_simp <;> ring

variable {x y s : GSpin Q} {n : ℕ} {e f : Fin n → V} {μ ν : Fin n → Kˣ}

omit [CharZero K] [FiniteDimensional K V] in
/-- An isometry `P(s)` commuting with `P(x)`, `P(y)`, diagonal in the frame with distinct pairs of
eigenvalues, preserves each plane `⟨eᵢ, fᵢ⟩`, and exchanges its two lines only if
`μᵢ² = νᵢ² = 1`. -/
private theorem specP_frame_of_commute_pair
    (hF : IsHypFrame Q (Module.End.eigenspace (specP Q x : V →ₗ[K] V) 1) e f)
    (hx : ∀ i, specP Q x (e i) = (μ i : K) • e i ∧ specP Q x (f i) = (((μ i)⁻¹ : Kˣ) : K) • f i)
    (hy : ∀ i, specP Q y (e i) = (ν i : K) • e i ∧ specP Q y (f i) = (((ν i)⁻¹ : Kˣ) : K) • f i)
    (h1 : ∀ i j, μ i = μ j → ν i = ν j → i = j)
    (h2 : ∀ i j, μ i * μ j = 1 → ν i * ν j = 1 → i = j)
    (hsx : Commute s x) (hsy : Commute s y) (i : Fin n) :
    specP Q s (e i) = polar Q (specP Q s (e i)) (f i) • e i +
        polar Q (specP Q s (e i)) (e i) • f i ∧
      (polar Q (specP Q s (e i)) (e i) ≠ 0 → μ i * μ i = 1 ∧ ν i * ν i = 1) := by
  have hcomm : ∀ {z : GSpin Q}, Commute s z → ∀ {v : V} {c : K}, specP Q z v = c • v →
      specP Q z (specP Q s v) = c • specP Q s v := fun {z} hz {v c} hv => by
    rw [← specP_mul_apply, ← hz.eq, specP_mul_apply, hv, map_smul]
  have hμ1 : (μ i : K) ≠ 1 := fun h => by
    have := ((hF.mem_iff (e i)).1 (Module.End.mem_eigenspace_iff.2
      (by rw [LinearEquiv.coe_toLinearMap, (hx i).1, h])) i).2
    rw [hF.polar_ef_self] at this
    exact one_ne_zero this
  obtain ⟨hs, hsf, hse⟩ := hF.eigen_of_diag (k := (specP Q x : V →ₗ[K] V)) (c := 1)
    (fun w hw => Module.End.mem_eigenspace_iff.1 hw) (fun i => (hx i).1) (fun i => (hx i).2)
    (hcomm hsx (hx i).1) hμ1
  have hO : ∀ z : GSpin Q, (polarBilin Q).IsOrthogonal (specP Q z : V →ₗ[K] V) :=
    fun z u v => polar_specP z u v
  -- the coordinates of `P(s) eᵢ` on `eⱼ` and `fⱼ`
  have hef : ∀ j, polar Q (specP Q s (e i)) (f j) ≠ 0 → i = j := fun j hj => by
    refine h1 i j (Units.ext (hsf j hj)) (Units.ext ?_)
    by_contra hν
    refine hj (IsomCent.polar_eq_zero_of_eigen (hO y) (fun h => hν ?_) (hcomm hsy (hy i).1)
      (hy j).2)
    rwa [Units.val_inv_eq_inv_val, mul_inv_eq_one₀ (Units.ne_zero _)] at h
  have hee : ∀ j, polar Q (specP Q s (e i)) (e j) ≠ 0 → μ i * μ j = 1 ∧ ν i * ν j = 1 :=
    fun j hj => by
    refine ⟨mul_eq_one_iff_eq_inv.2 (Units.ext (hse j hj)), Units.ext ?_⟩
    by_contra hν
    exact hj (IsomCent.polar_eq_zero_of_eigen (hO y) (by simpa using hν) (hcomm hsy (hy i).1)
      (hy j).1)
  refine ⟨hs.trans ?_, hee i⟩
  unfold IsHypFrame.frameSum
  rw [Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)]
  have h1' : polar Q (specP Q s (e i)) (f j) = 0 := by_contra fun h => hji (hef j h).symm
  have h2' : polar Q (specP Q s (e i)) (e j) = 0 :=
    by_contra fun h => hji (h2 i j (hee j h).1 (hee j h).2).symm
  rw [h1', h2', zero_smul, zero_smul, add_zero]

omit [CharZero K] [FiniteDimensional K V] in
/-- `P(s)` scales the pair `eᵢ, fᵢ` or exchanges its two lines; in the second case `μᵢ = −1` and
`νᵢ² = 1`. -/
private theorem scale_or_swap_of_commute_pair
    (hF : IsHypFrame Q (Module.End.eigenspace (specP Q x : V →ₗ[K] V) 1) e f)
    (hx : ∀ i, specP Q x (e i) = (μ i : K) • e i ∧ specP Q x (f i) = (((μ i)⁻¹ : Kˣ) : K) • f i)
    (hy : ∀ i, specP Q y (e i) = (ν i : K) • e i ∧ specP Q y (f i) = (((ν i)⁻¹ : Kˣ) : K) • f i)
    (h1 : ∀ i j, μ i = μ j → ν i = ν j → i = j)
    (h2 : ∀ i j, μ i * μ j = 1 → ν i * ν j = 1 → i = j)
    (hsx : Commute s x) (hsy : Commute s y) (i : Fin n) :
    (∃ a : Kˣ, specP Q s (e i) = (a : K) • e i ∧ specP Q s (f i) = ((a⁻¹ : Kˣ) : K) • f i) ∨
      (μ i = -1 ∧ ν i * ν i = 1 ∧
        ∃ b : K, b ≠ 0 ∧ specP Q s (e i) = b • f i ∧ specP Q s (f i) = b⁻¹ • e i) := by
  obtain ⟨hSe, hμν⟩ := specP_frame_of_commute_pair hF hx hy h1 h2 hsx hsy i
  have hSf := (specP_frame_of_commute_pair (μ := μ⁻¹) (ν := ν⁻¹) hF.symm
    (fun i => ⟨(hx i).2, by simpa using (hx i).1⟩) (fun i => ⟨(hy i).2, by simpa using (hy i).1⟩)
    (fun i j h h' => h1 i j (inv_injective h) (inv_injective h'))
    (fun i j h h' => h2 i j (by simpa [← mul_inv_rev, mul_comm] using h)
      (by simpa [← mul_inv_rev, mul_comm] using h')) hsx hsy i).1
  have hee := polar_specP s (e i) (e i)
  have hff := polar_specP s (f i) (f i)
  have hef := polar_specP s (e i) (f i)
  generalize polar Q (specP Q s (e i)) (f i) = a at *
  generalize polar Q (specP Q s (e i)) (e i) = b at *
  generalize polar Q (specP Q s (f i)) (e i) = c at *
  generalize polar Q (specP Q s (f i)) (f i) = d at *
  have hfe : polar Q (f i) (e i) = 1 := by rw [polar_comm, hF.polar_ef_self]
  have h2K : (2 : K) ≠ 0 := Invertible.ne_zero _
  rw [hSe] at hee hef
  rw [hSf] at hff hef
  simp only [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right, hF.polar_ee,
    hF.polar_ff, hF.polar_ef_self, hfe, smul_eq_mul] at hee hff hef
  have hab : a * b = 0 :=
    (mul_eq_zero.1 (by linear_combination hee : (2 : K) * (a * b) = 0)).resolve_left h2K
  have hcd : c * d = 0 :=
    (mul_eq_zero.1 (by linear_combination hff : (2 : K) * (c * d) = 0)).resolve_left h2K
  have hacbd : a * c + b * d = 1 := by linear_combination hef
  by_cases hb : b = 0
  · have hac : a * c = 1 := by simpa [hb] using hacbd
    have hd : d = 0 := (mul_eq_zero.1 hcd).resolve_left (right_ne_zero_of_mul_eq_one hac)
    refine .inl ⟨Units.mk0 a (left_ne_zero_of_mul_eq_one hac), ?_, ?_⟩
    · rw [hSe, hb, zero_smul, add_zero, Units.val_mk0]
    · rw [hSf, hd, zero_smul, add_zero, Units.val_inv_eq_inv_val, Units.val_mk0,
        ← eq_inv_of_mul_eq_one_right hac]
  · have ha : a = 0 := (mul_eq_zero.1 hab).resolve_right hb
    have hbd : b * d = 1 := by simpa [ha] using hacbd
    have hc : c = 0 := (mul_eq_zero.1 hcd).resolve_right (right_ne_zero_of_mul_eq_one hbd)
    refine .inr ⟨?_, (hμν hb).2, b, hb, by rw [hSe, ha, zero_smul, zero_add],
      by rw [hSf, hc, zero_smul, zero_add, eq_inv_of_mul_eq_one_right hbd]⟩
    have hsq : (μ i : K) * μ i = 1 := by rw [← Units.val_mul, (hμν hb).1, Units.val_one]
    refine Units.ext ((mul_self_eq_one_iff.1 hsq).resolve_left fun h1 => ?_)
    have := ((hF.mem_iff (e i)).1 (Module.End.mem_eigenspace_iff.2
      (by rw [LinearEquiv.coe_toLinearMap, (hx i).1, h1])) i).2
    rw [hF.polar_ef_self] at this
    exact one_ne_zero this

variable {W : Submodule K V}

omit [CharZero K] [FiniteDimensional K V] [Invertible (2 : K)] in
/-- The reflection in `eᵢ − b fᵢ` is trivial on `W` and on the other planes of the frame. -/
private theorem quadReflection_frame (hF : IsHypFrame Q W e f) (i : Fin n) (b : K) :
    (∀ w ∈ W, quadReflection Q (e i - b • f i) w = w) ∧
      ∀ j, i ≠ j → quadReflection Q (e i - b • f i) (e j) = e j ∧
        quadReflection Q (e i - b • f i) (f j) = f j := by
  refine ⟨fun w hw => quadReflection_apply_of_polar_eq_zero Q ?_, fun j hij =>
    ⟨quadReflection_apply_of_polar_eq_zero Q ?_, quadReflection_apply_of_polar_eq_zero Q ?_⟩⟩
  · rw [polar_comm, polar_sub_right, polar_smul_right, ((hF.mem_iff w).1 hw i).1,
      ((hF.mem_iff w).1 hw i).2, smul_zero, sub_zero]
  · rw [polar_sub_left, polar_smul_left, hF.polar_ee, hF.polar_fe, ite_eq_right hij.symm, smul_zero,
      sub_zero]
  · rw [polar_sub_left, polar_smul_left, hF.polar_ff, hF.polar_ef, ite_eq_right hij, smul_zero,
      sub_zero]

omit [CharZero K] in
/-- `P(s)` cannot exchange the lines of exactly one plane and be trivial elsewhere: it would be a
reflection, of determinant `−1`. -/
private theorem false_of_one_swap (hF : IsHypFrame Q W e f) (hW : ∀ w ∈ W, specP Q s w = w)
    {i : Fin n} {b : K} (hb : b ≠ 0) (he : specP Q s (e i) = b • f i)
    (hf : specP Q s (f i) = b⁻¹ • e i)
    (h : ∀ j, j ≠ i → specP Q s (e j) = e j ∧ specP Q s (f j) = f j) : False := by
  obtain ⟨hv, hre, hrf⟩ := quadReflection_hypPair (hF.polar_ee i i) (hF.polar_ff i i)
    (hF.polar_ef_self i) hb
  obtain ⟨hrW, hrj⟩ := quadReflection_frame hF i b
  have hP : (specP Q s : V →ₗ[K] V) = quadReflection Q (e i - b • f i) := by
    refine hF.linearMap_ext (fun w hw => ?_) (fun j => ?_) (fun j => ?_) <;>
      rw [LinearEquiv.coe_toLinearMap]
    · rw [hW w hw, hrW w hw]
    · rcases eq_or_ne j i with rfl | hj
      · rw [he, hre]
      · rw [(h j hj).1, (hrj j hj.symm).1]
    · rcases eq_or_ne j i with rfl | hj
      · rw [hf, hrf]
      · rw [(h j hj).2, (hrj j hj.symm).2]
  have hdet := det_specP s
  rw [hP, det_quadReflection (by rw [hv]; exact neg_ne_zero.2 hb)] at hdet
  exact Invertible.ne_zero (2 : K) (by linear_combination -hdet)

omit [CharZero K] in
/-- If `P(s)` exchanges the lines of exactly two planes, on which `P(y)` is `1` and `−1`, and is
trivial elsewhere, then `s` is a scalar times `ι(v₀) ι(v₁)`, so it does not commute with `y`. -/
private theorem false_of_two_swaps (hQ : IsNondeg Q) (hF : IsHypFrame Q W e f)
    (hW : ∀ w ∈ W, specP Q s w = w) (hsy : Commute s y) {i j : Fin n} (hij : i ≠ j) {b b' ε : K}
    (hb : b ≠ 0) (he : specP Q s (e i) = b • f i) (hf : specP Q s (f i) = b⁻¹ • e i)
    (hb' : b' ≠ 0) (he' : specP Q s (e j) = b' • f j) (hf' : specP Q s (f j) = b'⁻¹ • e j)
    (h : ∀ k, k ≠ i → k ≠ j → specP Q s (e k) = e k ∧ specP Q s (f k) = f k)
    (hε : ε * ε = 1) (hy : specP Q y (e i) = ε • e i ∧ specP Q y (f i) = ε • f i)
    (hy' : specP Q y (e j) = (-ε) • e j ∧ specP Q y (f j) = (-ε) • f j) : False := by
  obtain ⟨hv, hre, hrf⟩ := quadReflection_hypPair (hF.polar_ee i i) (hF.polar_ff i i)
    (hF.polar_ef_self i) hb
  obtain ⟨hv', hre', hrf'⟩ := quadReflection_hypPair (hF.polar_ee j j) (hF.polar_ff j j)
    (hF.polar_ef_self j) hb'
  obtain ⟨hrW, hrj⟩ := quadReflection_frame hF i b
  obtain ⟨hrW', hrj'⟩ := quadReflection_frame hF j b'
  have hyv : specP Q y (e i - b • f i) = ε • (e i - b • f i) := by
    rw [map_sub, map_smul, hy.1, hy.2]; module
  have hyv' : specP Q y (e j - b' • f j) = (-ε) • (e j - b' • f j) := by
    rw [map_sub, map_smul, hy'.1, hy'.2]; module
  generalize e i - b • f i = v at *
  generalize e j - b' • f j = v' at *
  obtain ⟨r, hr1, hr2⟩ := exists_gspin_list_prod (Q := Q) [v, v']
    (by simp [hv, hv', hb, hb']) (by simp)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hr1 hr2
  -- `P(s)` is the product of the two reflections
  have hP : specP Q s = specP Q r := by
    refine LinearEquiv.toLinearMap_injective (hr2 ▸ hF.linearMap_ext (fun w hw => ?_)
      (fun k => ?_) (fun k => ?_)) <;>
      rw [LinearEquiv.coe_toLinearMap, mul_apply_eq_comp]
    · rw [hW w hw, hrW' w hw, hrW w hw]
    · rcases eq_or_ne k j with rfl | hkj
      · rw [he', hre', map_smul, (hrj _ hij).2]
      rcases eq_or_ne k i with rfl | hki
      · rw [he, (hrj' _ hij.symm).1, hre]
      rw [(h k hki hkj).1, (hrj' _ hkj.symm).1, (hrj _ hki.symm).1]
    · rcases eq_or_ne k j with rfl | hkj
      · rw [hf', hrf', map_smul, (hrj _ hij).1]
      rcases eq_or_ne k i with rfl | hki
      · rw [hf, (hrj' _ hij.symm).2, hrf]
      rw [(h k hki hkj).2, (hrj' _ hkj.symm).2, (hrj _ hki.symm).2]
  obtain ⟨z, hz⟩ := exists_eq_mul_scalarGSpin_of_specP_eq hQ hP
  have hry : Commute r y := by
    rw [show r = s * (scalarGSpin Q z)⁻¹ by rw [hz, mul_inv_cancel_right]]
    exact hsy.mul_left (Commute.inv_left ((scalarGSpin_mem_center Q z).comm y))
  -- `y` anticommutes with `ι(v) ι(v')`
  set Y := ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) with hY
  have hanti : Y * (ι Q v * ι Q v') = -(ι Q v * ι Q v' * Y) := by
    have e1 : Y * ι Q v = ε • ι Q v * Y := by
      rw [mul_ι_eq_ι_specP_mul, LinearEquiv.coe_toLinearMap, hyv, map_smul]
    have e2 : Y * ι Q v' = (-ε) • ι Q v' * Y := by
      rw [mul_ι_eq_ι_specP_mul, LinearEquiv.coe_toLinearMap, hyv', map_smul]
    rw [← mul_assoc, e1, mul_assoc, e2, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_neg, hε, neg_one_smul, mul_assoc]
  have hcomm : ι Q v * ι Q v' * Y = Y * (ι Q v * ι Q v') := by
    rw [← hr1]
    exact congrArg (fun k : GSpin Q => ((k : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) hry.eq
  have h2 : (2 : K) • (ι Q v * ι Q v' * Y) = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact hcomm.trans hanti
  have h0 := (smul_eq_zero.1 h2).resolve_left (Invertible.ne_zero _)
  rw [← hr1, hY, ← Units.val_mul] at h0
  exact Units.ne_zero _ h0

/-- **Elements commuting with a regular pair lie in the split torus.**  Let `P(x)`, `P(y)` be
diagonal in a hyperbolic frame with orthogonal complement `ker (P(x) − 1)`, with eigenvalues
`(μᵢ, νᵢ)` on `eᵢ` which are distinct up to inversion.  If `s ∈ GSpin(Q)` commutes with `x` and `y`
in `GSpin(Q)` and `P(s)` fixes `ker (P(x) − 1)` pointwise, then `P(s)` lies in the split torus of
the frame.

Proof.  `P(s)` preserves each plane `⟨eᵢ, fᵢ⟩`, and scales `eᵢ, fᵢ` unless it exchanges the two
lines, `P(s) eᵢ = bᵢ fᵢ`; then `(μᵢ, νᵢ) = (−1, ±1)`, so there are at most two exchanged planes.
Multiply `s` by an element of the torus so that `P(s) = 1` on the other planes; `P(s)` is then the
product of the reflections in `eᵢ − bᵢ fᵢ` over the exchanged planes.  There cannot be exactly one,
as `det P(s) = 1`.  If there are two, `s` is a scalar times `ι(v) ι(v')` with `P(y) v = ± v`,
`P(y) v' = ∓ v'`, so `y s y⁻¹ = −s`, which contradicts that `s` commutes with `y`.  For the group
`Z(x, y)` this replaces Steinberg's theorem that the centralizer of a semisimple element of a simply
connected group is connected.

Unified (any field of characteristic `0`). -/
theorem mem_hypTorus_of_commute_pair (hQ : IsNondeg Q)
    (hF : IsHypFrame Q (Module.End.eigenspace (specP Q x : V →ₗ[K] V) 1) e f)
    (hx : ∀ i, specP Q x (e i) = (μ i : K) • e i ∧ specP Q x (f i) = (((μ i)⁻¹ : Kˣ) : K) • f i)
    (hy : ∀ i, specP Q y (e i) = (ν i : K) • e i ∧ specP Q y (f i) = (((ν i)⁻¹ : Kˣ) : K) • f i)
    (h1 : ∀ i j, μ i = μ j → ν i = ν j → i = j)
    (h2 : ∀ i j, μ i * μ j = 1 → ν i * ν j = 1 → i = j)
    (hsx : Commute s x) (hsy : Commute s y)
    (hsW : ∀ w ∈ Module.End.eigenspace (specP Q x : V →ₗ[K] V) 1, specP Q s w = w) :
    specP Q s ∈ hypTorus (Module.End.eigenspace (specP Q x : V →ₗ[K] V) 1) e f := by
  classical
  have hS := scale_or_swap_of_commute_pair hF hx hy h1 h2 hsx hsy
  by_cases hall : ∀ i, ∃ a : Kˣ, specP Q s (e i) = (a : K) • e i ∧
      specP Q s (f i) = ((a⁻¹ : Kˣ) : K) • f i
  · choose a ha using hall
    exact ⟨hsW, a, ha⟩
  exfalso
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  obtain ⟨hμi, hνi, b, hb, he, hf⟩ := (hS i).resolve_left fun ⟨a, h, h'⟩ => hi a h h'
  -- `s g`, for `g` in the torus, is trivial on the planes that `P(s)` scales
  let u : Fin n → Kˣ := fun j => if h : ∃ a : Kˣ, specP Q s (e j) = (a : K) • e j ∧
    specP Q s (f j) = ((a⁻¹ : Kˣ) : K) • f j then h.choose⁻¹ else 1
  obtain ⟨g, -, hgW, hge, hgz⟩ := exists_frame_torus_elt hF hx u
  have hW : ∀ w ∈ Module.End.eigenspace (specP Q x : V →ₗ[K] V) 1, specP Q (s * g) w = w :=
    fun w hw => by rw [map_mul, mul_apply_eq_comp, hgW w hw, hsW w hw]
  have hsgy : Commute (s * g) y := hsy.mul_left (hgz y fun j => ⟨ν j, hy j⟩).symm
  have hsc : ∀ j, (∃ a : Kˣ, specP Q s (e j) = (a : K) • e j ∧
      specP Q s (f j) = ((a⁻¹ : Kˣ) : K) • f j) →
      specP Q (s * g) (e j) = e j ∧ specP Q (s * g) (f j) = f j := fun j h => by
    have hu : u j = h.choose⁻¹ := dite_eq_left h
    have ha := h.choose_spec
    generalize h.choose = a at hu ha
    rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, (hge j).1, (hge j).2, map_smul, map_smul,
      ha.1, ha.2, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, hu]
    simp
  have hsw : ∀ j {b : K}, b ≠ 0 → specP Q s (e j) = b • f j → specP Q s (f j) = b⁻¹ • e j →
      specP Q (s * g) (e j) = b • f j ∧ specP Q (s * g) (f j) = b⁻¹ • e j := fun j b hb he hf => by
    have hu : u j = 1 := dite_eq_right fun ⟨a, h, _⟩ => by
      have h' := congrArg (polar Q · (e j)) (he.symm.trans h)
      simp only [polar_smul_left, hF.polar_fe, hF.polar_ee, ite_true, smul_eq_mul, mul_one,
        mul_zero] at h'
      exact hb h'
    rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, (hge j).1, (hge j).2, hu]
    simp [he, hf]
  obtain ⟨he₁, hf₁⟩ := hsw i hb he hf
  by_cases hex : ∀ j, j ≠ i → ∃ a : Kˣ, specP Q s (e j) = (a : K) • e j ∧
      specP Q s (f j) = ((a⁻¹ : Kˣ) : K) • f j
  · exact false_of_one_swap hF hW hb he₁ hf₁ fun j hj => hsc j (hex j hj)
  push Not at hex
  obtain ⟨j, hji, hj⟩ := hex
  obtain ⟨hμj, hνj, b', hb', he', hf'⟩ := (hS j).resolve_left fun ⟨a, h, h'⟩ => hj a h h'
  obtain ⟨he₁', hf₁'⟩ := hsw j hb' he' hf'
  -- exchanged planes have `μ = −1`, `ν = ±1`, so there is no third one
  have hνne : ∀ {k l}, μ k = -1 → μ l = -1 → ν l * ν l = 1 → ν k * ν k = 1 → k ≠ l →
      ν l = -ν k := fun {k l} hk hl hl' hk' hkl => by
    have h : (ν l * (ν k)⁻¹) * (ν l * (ν k)⁻¹) = 1 := by
      rw [mul_mul_mul_comm, hl', ← mul_inv, hk', inv_one, one_mul]
    rcases Units.ext_iff.1 h |> mul_self_eq_one_iff.1 with h | h
    · exact absurd (h1 k l (hk.trans hl.symm) (mul_inv_eq_one.1 (Units.ext h)).symm) hkl
    · have := mul_inv_eq_iff_eq_mul.1 (Units.ext h : ν l * (ν k)⁻¹ = -1)
      rw [this, neg_one_mul]
  have hνij := hνne hμi hμj hνj hνi hji.symm
  have hinv : ∀ {k}, ν k * ν k = 1 → (ν k)⁻¹ = ν k := fun h => inv_eq_of_mul_eq_one_left h
  refine false_of_two_swaps hQ hF hW hsgy hji.symm (ε := (ν i : K)) hb he₁ hf₁ hb' he₁' hf₁'
    (fun k hki hkj => hsc k ?_) (by rw [← Units.val_mul, hνi, Units.val_one])
    ⟨(hy i).1, by rw [(hy i).2, hinv hνi]⟩
    ⟨by rw [(hy j).1, hνij, Units.val_neg], by rw [(hy j).2, hinv hνj, hνij, Units.val_neg]⟩
  refine (hS k).resolve_right fun ⟨hμk, hνk, _⟩ => hkj ?_
  exact h1 k j (hμk.trans hμj.symm) ((hνne hμi hμk hνk hνi hki.symm).trans hνij.symm)

/-- **Distinct eigenvalues from an abelian Lie centralizer**: if the skew endomorphisms commuting
with `P(x)` and `P(y)` and vanishing on `ker (P(x) − 1)` commute, then the pairs `(μᵢ, νᵢ)` of
eigenvalues on the frame are distinct up to inversion.  Otherwise let `a`, `b` be two frame vectors
from different planes on which `P(x)` and `P(y)` have inverse eigenvalues: the skew map
`v ↦ polar(b, v) a − polar(a, v) b` commutes with `P(x)`, `P(y)`, but not with the diagonal map
`i + 1` on `eᵢ`, `−(i + 1)` on `fᵢ`.

Unified (any field of characteristic `0`). -/
theorem eigenvalues_ne_of_commute_diag (hQ : IsNondeg Q)
    (hF : IsHypFrame Q (Module.End.eigenspace (specP Q x : V →ₗ[K] V) 1) e f)
    (hx : ∀ i, specP Q x (e i) = (μ i : K) • e i ∧ specP Q x (f i) = (((μ i)⁻¹ : Kˣ) : K) • f i)
    (hyW : ∀ w ∈ Module.End.eigenspace (specP Q x : V →ₗ[K] V) 1, specP Q y w = w)
    (hy : ∀ i, specP Q y (e i) = (ν i : K) • e i ∧ specP Q y (f i) = (((ν i)⁻¹ : Kˣ) : K) • f i)
    (hL : ∀ Y₁ Y₂ : Module.End K V, (bform Q).IsSkewAdjoint Y₁ → (bform Q).IsSkewAdjoint Y₂ →
      Commute (specP Q x : V →ₗ[K] V) Y₁ → Commute (specP Q x : V →ₗ[K] V) Y₂ →
      Commute (specP Q y : V →ₗ[K] V) Y₁ → Commute (specP Q y : V →ₗ[K] V) Y₂ →
      (∀ w ∈ Module.End.eigenspace (specP Q x : V →ₗ[K] V) 1, Y₁ w = 0) →
      (∀ w ∈ Module.End.eigenspace (specP Q x : V →ₗ[K] V) 1, Y₂ w = 0) → Commute Y₁ Y₂) :
    (∀ i j, μ i = μ j → ν i = ν j → i = j) ∧
      ∀ i j, μ i * μ j = 1 → ν i * ν j = 1 → i = j := by
  -- the regular diagonal map `D`
  obtain ⟨D, hDW, hDe, hDf, hDs⟩ := hF.exists_skew_diag fun i => (((i : ℕ) + 1 : ℕ) : K)
  have hsD : (bform Q).IsSkewAdjoint D :=
    (isSkewAdjoint_associated_iff _ _).mpr (LinearMap.isSkewAdjoint_iff.mpr fun u v => by
      simpa only [polarBilin_apply_apply] using hDs u v)
  have hcD : ∀ {z : GSpin Q} {ρ : Fin n → Kˣ},
      (∀ w ∈ Module.End.eigenspace (specP Q x : V →ₗ[K] V) 1, specP Q z w = w) →
      (∀ i, specP Q z (e i) = (ρ i : K) • e i ∧ specP Q z (f i) = (((ρ i)⁻¹ : Kˣ) : K) • f i) →
      Commute (specP Q z : V →ₗ[K] V) D := fun hW hz =>
    hF.commute_of_diag (c := 1) (fun w hw => by rw [one_smul]; exact hW w hw)
      (fun i => (hz i).1) (fun i => (hz i).2) hDW hDe hDf
  have hxW : ∀ w ∈ Module.End.eigenspace (specP Q x : V →ₗ[K] V) 1, specP Q x w = w :=
    fun w hw => (Module.End.mem_eigenspace_iff.1 hw).trans (one_smul _ _)
  -- the rank two map of `a`, `b` commutes with `D` only if `δ + δ' = 0`
  have key : ∀ {a b v : V} {α β δ δ' : K}, α * α⁻¹ = 1 → β * β⁻¹ = 1 →
      specP Q x a = α • a → specP Q x b = α⁻¹ • b → specP Q y a = β • a → specP Q y b = β⁻¹ • b →
      (∀ w ∈ Module.End.eigenspace (specP Q x : V →ₗ[K] V) 1, polar Q w a = 0 ∧ polar Q w b = 0) →
      D a = δ • a → D b = δ' • b → polar Q a v = 1 → polar Q b v = 0 → b ≠ 0 → δ + δ' = 0 := by
    intro a b v α β δ δ' hα hβ hxa hxb hya hyb hW hDa hDb hav hbv hb
    have hg := ι_mul_ι_mem_gspin Q a b
    have hc : ∀ {z : GSpin Q} {γ : K}, γ * γ⁻¹ = 1 → specP Q z a = γ • a →
        specP Q z b = γ⁻¹ • b → Commute (specP Q z : V →ₗ[K] V) (adV Q (ι Q a * ι Q b)) :=
      fun {z γ} hγ hza hzb => (commute_iff_adV hQ z hg).1 (PairBlock.commute_ι_mul_ι z hγ
        (Module.End.mem_eigenspace_iff.2 hza) (Module.End.mem_eigenspace_iff.2 hzb))
    have hcomm := hL _ D (LinearMap.isSkewAdjoint_iff.2 (bform_adV hg)) hsD (hc hα hxa hxb)
      (hcD hxW hx) (hc hβ hya hyb) (hcD hyW hy)
      (fun w hw => by
        rw [adV_ι_mul_ι, polar_comm _ b, polar_comm _ a, (hW w hw).1, (hW w hw).2, zero_smul,
          zero_smul, sub_zero])
      (fun w hw => by rw [hDW w hw, zero_smul])
    have h := LinearMap.congr_fun hcomm.eq v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, adV_ι_mul_ι, adV_ι_mul_ι, hav, hbv, map_sub, map_smul,
      map_smul, hDb, polar_comm _ b, polar_comm _ a, hDs, hDs, hDa, hDb, polar_smul_right,
      polar_smul_right, polar_comm _ v, polar_comm _ v, hav, hbv] at h
    refine (smul_eq_zero.1 (?_ : (δ + δ') • b = 0)).resolve_right hb
    simp only [smul_eq_mul, mul_zero, mul_one, neg_zero, zero_smul, zero_sub, one_smul] at h
    rw [add_smul, ← sub_eq_zero.2 h]
    module
  have hinv : ∀ u : Kˣ, (u : K) * (u : K)⁻¹ = 1 := fun u => mul_inv_cancel₀ (Units.ne_zero u)
  have he0 : ∀ i, e i ≠ 0 := fun i h => by simpa [h] using hF.polar_ef_self i
  have hf0 : ∀ i, f i ≠ 0 := fun i h => by simpa [h] using hF.polar_ef_self i
  constructor <;> intro i j hμ hν <;> by_contra hij
  · have h := key (hinv (μ i)) (hinv (ν i)) (hx i).1
      (by rw [(hx j).2, ← hμ, Units.val_inv_eq_inv_val]) (hy i).1
      (by rw [(hy j).2, ← hν, Units.val_inv_eq_inv_val])
      (fun w hw => ⟨((hF.mem_iff w).1 hw i).1, ((hF.mem_iff w).1 hw j).2⟩) (hDe i) (hDf j)
      (hF.polar_ef_self i) (hF.polar_ff j i) (hf0 j)
    rw [← sub_eq_add_neg, sub_eq_zero, Nat.cast_inj] at h
    exact hij (Fin.ext (Nat.succ_injective h))
  · have h := key (hinv (μ i)) (hinv (ν i)) (hx i).1
      (by rw [(hx j).1, eq_inv_of_mul_eq_one_right hμ, Units.val_inv_eq_inv_val]) (hy i).1
      (by rw [(hy j).1, eq_inv_of_mul_eq_one_right hν, Units.val_inv_eq_inv_val])
      (fun w hw => ⟨((hF.mem_iff w).1 hw i).1, ((hF.mem_iff w).1 hw j).1⟩) (hDe i) (hDe j)
      (hF.polar_ef_self i) (by rw [hF.polar_ef, ite_eq_right (Ne.symm hij)]) (he0 j)
    rw [← Nat.cast_add] at h
    exact absurd (Nat.cast_eq_zero.1 h) (by omega)

end Steinberg

end GSpinGGP
