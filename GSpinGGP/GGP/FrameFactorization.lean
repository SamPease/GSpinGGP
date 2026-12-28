/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.HypPairParabolic

/-!
# The open cell of `SO(w₀^⊥) \ SO(V) / B` for alternating isotropic flags

Let `w₀, w₁, …, w_L` be pairwise orthogonal vectors of a quadratic space `V` with
`q(wᵢ) = (-1)ⁱ q(w₀) ≠ 0`. The vectors `w₀ + w₁, w₂ + w₃, …` are isotropic and span a flag of `V`;
the vectors `w₁ + w₂, w₃ + w₄, …` span a flag of `w₀^⊥`. Let `B ⊆ GSpin(V)` and
`B' ⊆ GSpin(w₀^⊥)` be the stabilizers of the two flags.

`eventually_mem_frameStab_mul`: the product `B' B` contains a principal Zariski-open neighbourhood
of `1`, in the precise sense that every family `g : X → GSpin(V)`, regular at `x₀` and with
`P(g(x₀)) = 1`, takes values in `B' B` off the zero set of one polynomial which is nonzero at `x₀`.

The proof is an induction on `L`. One step divides by the single number `b(w₀ + w₁, g⁻¹ w₀)`: there
is `p ∈ B` with `p w₀ = g⁻¹ w₀` (`exists_isRegularFam_pairMove`), so `k = g p` fixes `w₀`, and the
induction hypothesis applies to `k⁻¹` in `w₀^⊥` with the frame `w₁, w₂, …`:
`k⁻¹ ∈ B'' B'` with `B'' ⊆ B` the group of the frame `w₂, w₃, …`.

This is the case `r = 0` of the good parabolic of Thesis Prop. 8.1.1(i). Everything holds over any
field with `2` invertible.
-/

noncomputable section

open Module

namespace GSpinGGP

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V}

/-- `⟨w₀ + w₁, w₂ + w₃, …, w_{2i-2} + w_{2i-1}⟩`. -/
def pairSpan (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (w : ℕ → V) (i : ℕ) :
    Submodule K V :=
  Submodule.span K ((fun j => w (2 * j) + w (2 * j + 1)) '' {j | j < i})

omit [Invertible (2 : K)] in
theorem pair_mem_pairSpan (w : ℕ → V) {i j : ℕ} (h : j < i) :
    w (2 * j) + w (2 * j + 1) ∈ pairSpan K w i :=
  Submodule.subset_span ⟨j, h, rfl⟩

omit [Invertible (2 : K)] in
theorem pairSpan_mono (w : ℕ → V) {i j : ℕ} (h : i ≤ j) : pairSpan K w i ≤ pairSpan K w j :=
  Submodule.span_mono (Set.image_mono fun _ hk => lt_of_lt_of_le hk h)

/-- The elements of `GSpin(V)` fixing the vectors of `T` and stabilizing the isotropic flag
`⟨w₀ + w₁⟩ ⊂ ⟨w₀ + w₁, w₂ + w₃⟩ ⊂ ⋯` built from the first `L` vectors of `w`. -/
def frameStab (Q : QuadraticForm K V) (T : Set V) (w : ℕ → V) (L : ℕ) : Subgroup (GSpin Q) where
  carrier := {g | (∀ t ∈ T, specP Q g t = t) ∧
    ∀ i ≤ L / 2, (pairSpan K w i).map (specP Q g : V →ₗ[K] V) = pairSpan K w i}
  one_mem' := ⟨fun t _ => by simp, fun i _ => by simp only [map_one]; exact Submodule.map_id _⟩
  mul_mem' := fun {g h} hg hh => ⟨fun t ht => by rw [specP_mul_apply, hh.1 t ht, hg.1 t ht],
    fun i hi => by
      rw [map_mul, show ((specP Q g * specP Q h : V ≃ₗ[K] V) : V →ₗ[K] V) =
        (specP Q g : V →ₗ[K] V) ∘ₗ (specP Q h : V →ₗ[K] V) from rfl, Submodule.map_comp,
        hh.2 i hi, hg.2 i hi]⟩
  inv_mem' := fun {g} hg => by
    have h1 : ∀ v, specP Q g⁻¹ (specP Q g v) = v := fun v => by
      rw [← specP_mul_apply, inv_mul_cancel, map_one]; rfl
    refine ⟨fun t ht => ?_, fun i hi => ?_⟩
    · conv_lhs => rw [← hg.1 t ht]
      exact h1 t
    · conv_lhs => rw [← hg.2 i hi]
      rw [← Submodule.map_comp, show (specP Q g⁻¹ : V →ₗ[K] V) ∘ₗ (specP Q g : V →ₗ[K] V) =
        LinearMap.id from LinearMap.ext h1, Submodule.map_id]

theorem frameStab_fix {T : Set V} {w : ℕ → V} {L : ℕ} {g : GSpin Q} (hg : g ∈ frameStab Q T w L)
    {t : V} (ht : t ∈ T) : specP Q g t = t := hg.1 t ht

theorem frameStab_apply_mem {T : Set V} {w : ℕ → V} {L : ℕ} {g : GSpin Q}
    (hg : g ∈ frameStab Q T w L) {i : ℕ} (hi : i ≤ L / 2) {v : V} (hv : v ∈ pairSpan K w i) :
    specP Q g v ∈ pairSpan K w i :=
  hg.2 i hi ▸ Submodule.mem_map_of_mem hv

variable [FiniteDimensional K V]

/-- In finite dimension it is enough that each `w_{2j} + w_{2j+1}` is mapped into the step of the
flag which it completes. -/
theorem mem_frameStab {T : Set V} {w : ℕ → V} {L : ℕ} {g : GSpin Q}
    (hT : ∀ t ∈ T, specP Q g t = t)
    (h : ∀ j < L / 2, specP Q g (w (2 * j) + w (2 * j + 1)) ∈ pairSpan K w (j + 1)) :
    g ∈ frameStab Q T w L := by
  refine ⟨hT, fun i hi => Submodule.eq_of_le_of_finrank_eq ?_
    (LinearEquiv.finrank_map_eq (specP Q g) _)⟩
  rw [pairSpan, Submodule.map_span_le]
  rintro _ ⟨j, hj, rfl⟩
  exact pairSpan_mono w hj (h j (lt_of_lt_of_le hj hi))

/-- Fixing `w₀`, `w₁` and stabilizing the flag of `w₂, w₃, …` implies stabilizing the flag of
`w₀, w₁, w₂, …`. -/
theorem frameStab_shift_two_le (T : Set V) (w : ℕ → V) (L : ℕ) :
    frameStab Q (insert (w 1) (insert (w 0) T)) (fun i => w (i + 1 + 1)) L ≤
      frameStab Q T w (L + 2) := by
  intro g hg
  refine mem_frameStab (fun t ht => hg.1 t (.inr (.inr ht))) fun j hj => ?_
  rcases j with _ | j
  · rw [map_add, show 2 * 0 + 1 = 1 from rfl, mul_zero, hg.1 _ (.inr (.inl rfl)),
      hg.1 _ (.inl rfl)]
    exact pair_mem_pairSpan w Nat.zero_lt_one
  · have h1 := frameStab_apply_mem hg (i := j + 1) (by omega)
      (pair_mem_pairSpan (K := K) (fun i => w (i + 1 + 1)) j.lt_succ_self)
    refine (Submodule.span_le.2 ?_) h1
    rintro _ ⟨k, hk, rfl⟩
    exact pair_mem_pairSpan w (Nat.succ_lt_succ hk)

variable {X : Type*} {A : Subalgebra K (X → K)} {x₀ : X}

/-- **The step of the induction.** Let `w₀ ⊥ w₁` with `q(w₁) = -q(w₀) ≠ 0`. For a regular family
`g` with `P(g(x₀)) = 1` there is a regular family `p` with `p w₀ = g⁻¹ w₀` which scales
`e = w₀ + w₁`, moves each `v` orthogonal to `w₀`, `w₁` by a multiple of `e`, and fixes such a `v` if
it is also orthogonal to `g⁻¹ w₀`. -/
theorem exists_isRegularFam_move (hQ : IsNondeg Q) {w₀ w₁ : V} (h01 : bform Q w₀ w₁ = 0)
    (h11 : bform Q w₁ w₁ = -bform Q w₀ w₀) (h0 : bform Q w₀ w₀ ≠ 0) {g : X → GSpin Q}
    (hg : IsRegularFam A x₀ g) (hg1 : specP Q (g x₀) = 1) :
    ∃ p : X → GSpin Q, IsRegularFam A x₀ p ∧ specP Q (p x₀) = 1 ∧ ∀ᶠ x in genericAt A x₀,
      specP Q (p x) w₀ = specP Q (g x)⁻¹ w₀ ∧
      (∃ c : K, specP Q (p x) (w₀ + w₁) = c • (w₀ + w₁)) ∧
      ∀ v, bform Q v w₀ = 0 → bform Q v w₁ = 0 →
        (∃ c : K, specP Q (p x) v = v + c • (w₀ + w₁)) ∧
        (bform Q v (specP Q (g x)⁻¹ w₀) = 0 → specP Q (p x) v = v) := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have h10 : bform Q w₁ w₀ = 0 := by rw [bform_comm, h01]
  set a := bform Q w₀ w₀
  set e := w₀ + w₁ with he
  set f := w₀ - w₁ with hf
  have bee : bform Q e e = 0 := by simp [he, h01, h10, h11, a]
  have hee : Q e = 0 := by rw [quad_eq_bform, bee]
  have hff : Q f = 0 := by rw [quad_eq_bform]; simp [hf, h01, h10, h11, a]
  have hef : bform Q e f = 2 * a := by simp [he, hf, h01, h10, h11, a]; ring
  have hef0 : bform Q e f ≠ 0 := hef ▸ mul_ne_zero h2 h0
  -- the image `y` of `f`, so that `P(p) w₀ = P(p) (e + f) / 2 = u = g⁻¹ w₀`
  let u : X → V := fun x => specP Q (g x)⁻¹ w₀
  let s : X → K := fun x => 2 * bform Q e (u x)
  let y : X → V := fun x => (2 : K) • u x - (2 * a * (s x)⁻¹) • e
  have hu0 : u x₀ = w₀ := by simp only [u, map_inv, hg1, inv_one]; rfl
  have hs0 : s x₀ = 2 * a := by simp [s, hu0, he, h10, a]
  have hy0 : y x₀ = f := by
    simp only [y, hu0, hs0, mul_inv_cancel₀ (mul_ne_zero h2 h0), he, hf]
    module
  have hur : IsRegularVecAt A x₀ u := hg.inv hQ w₀
  have hsr : IsRegularAt A x₀ s := (IsRegularAt.const 2).mul (hur (bform Q e))
  have hsne : s x₀ ≠ 0 := hs0 ▸ mul_ne_zero h2 h0
  have hyr : IsRegularVecAt A x₀ y :=
    (IsRegularVecAt.smul (.const 2) hur).sub
      (.smul ((IsRegularAt.const _).mul (hsr.inv hsne)) (.const e))
  have hey : ∀ x, bform Q e (y x) = s x := fun x => by
    simp only [y, map_sub, map_smul, smul_eq_mul, bee, mul_zero, sub_zero, s]
  have huu : ∀ x, bform Q (u x) (u x) = a := fun x => bform_specP _ _ _
  have hyQ : ∀ᶠ x in genericAt A x₀, Q (y x) = 0 := by
    filter_upwards [hsr.eventually_ne_zero hsne] with x hx
    have h3 : bform Q (u x) e = s x / 2 := by
      rw [bform_comm]; simp only [s]; field_simp
    have h4 : bform Q e (u x) = s x / 2 := by rw [bform_comm, h3]
    rw [quad_eq_bform]
    simp only [y, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, bee,
      h3, h4, huu]
    field_simp
    ring
  obtain ⟨p, hp, hev⟩ := exists_isRegularFam_pairMove hQ hee hff hef0 hyr hyQ
    (by rw [hey]; exact hsne)
  refine ⟨p, hp, ?_, ?_⟩
  · refine LinearEquiv.ext fun v => ?_
    rw [(mem_of_mem_genericAt hev).2 v, hy0, pairMove_self hff v hef0]
    rfl
  · filter_upwards [hev] with x hx
    obtain ⟨hx0, hx⟩ := hx
    rw [hey] at hx0
    refine ⟨?_, ⟨_, by rw [hx, pairMove_left hee hef0]⟩, fun v h h' => ?_⟩
    · have e1 : w₀ = (⅟2 : K) • (e + f) := by
        simp only [he, hf]
        rw [show w₀ + w₁ + (w₀ - w₁) = (2 : K) • w₀ by module, smul_smul, invOf_mul_self, one_smul]
      change _ = u x
      conv_lhs => rw [e1]
      rw [map_smul, map_add, hx, hx, pairMove_left hee hef0, pairMove_right hff hef0, hey, hef]
      simp only [y]
      rw [div_eq_mul_inv, add_sub_cancel, smul_smul, invOf_mul_self, one_smul]
    · have hve : bform Q v e = 0 := by simp [he, h, h']
      have hvf : bform Q v f = 0 := by simp [hf, h, h']
      refine ⟨by rw [hx]; exact exists_pairMove_eq_add_smul hve, fun h'' => ?_⟩
      change bform Q v (u x) = 0 at h''
      rw [hx, pairMove_of_orth hve hvf]
      simp [y, h'', hve]

/-- **The open cell `B' B`** (Thesis Prop. 8.1.1(i), `r = 0`). Let `w₀, …, w_L` be pairwise
orthogonal with `q(w_{i+1}) = -q(w_i) ≠ 0`, and orthogonal to `T`. A family `g` regular at `x₀`,
with `P(g(x₀)) = 1`, whose values fix `T`, takes values in `B' B` for generic `x`, where `B`
stabilizes the flag `⟨w₀ + w₁⟩ ⊂ ⟨w₀ + w₁, w₂ + w₃⟩ ⊂ ⋯`, `B'` fixes `w₀` and stabilizes the flag
`⟨w₁ + w₂⟩ ⊂ ⟨w₁ + w₂, w₃ + w₄⟩ ⊂ ⋯`, and both fix `T`. -/
theorem eventually_mem_frameStab_mul (hQ : IsNondeg Q) (L : ℕ) :
    ∀ (T : Set V) (w : ℕ → V), (∀ i ≤ L, ∀ j ≤ L, i ≠ j → bform Q (w i) (w j) = 0) →
      (∀ i < L, bform Q (w (i + 1)) (w (i + 1)) = -bform Q (w i) (w i)) →
      bform Q (w 0) (w 0) ≠ 0 → (∀ t ∈ T, ∀ i ≤ L, bform Q t (w i) = 0) →
      ∀ g : X → GSpin Q, IsRegularFam A x₀ g → specP Q (g x₀) = 1 →
      (∀ᶠ x in genericAt A x₀, ∀ t ∈ T, specP Q (g x) t = t) →
      ∀ᶠ x in genericAt A x₀, ∃ a ∈ frameStab Q (insert (w 0) T) (fun i => w (i + 1)) L,
        ∃ b ∈ frameStab Q T w (L + 1), g x = a * b := by
  induction L with
  | zero =>
    intro T w _ _ _ _ g _ _ hgT
    filter_upwards [hgT] with x hx
    exact ⟨1, one_mem _, g x, mem_frameStab hx fun j hj => by omega, (one_mul _).symm⟩
  | succ L ih =>
    intro T w horth hsq h0 hT g hg hg1 hgT
    obtain ⟨p, hp, hp1, hev⟩ := exists_isRegularFam_move hQ
      (horth 0 (by omega) 1 (by omega) (by omega)) (hsq 0 (by omega)) h0 hg hg1
    -- `k = g p` fixes `w₀` and `T`; the induction hypothesis applies to `k⁻¹`
    have hfix : ∀ᶠ x in genericAt A x₀, (∀ t ∈ T, specP Q (p x) t = t) ∧
        ∀ t ∈ insert (w 0) T, specP Q (g x * p x)⁻¹ t = t := by
      filter_upwards [hev, hgT] with x hx hxT
      have hpT : ∀ t ∈ T, specP Q (p x) t = t := fun t ht => by
        refine (hx.2.2 t (hT t ht 0 (by omega)) (hT t ht 1 (by omega))).2 ?_
        rw [← bform_specP (g x), specP_inv_apply_apply, hxT t ht]
        exact hT t ht 0 (by omega)
      refine ⟨hpT, fun t ht => ?_⟩
      have h1 : specP Q (g x * p x) t = t := by
        rw [specP_mul_apply]
        rcases ht with rfl | ht
        · rw [hx.1, specP_inv_apply_apply]
        · rw [hpT t ht, hxT t ht]
      conv_lhs => rw [← h1]
      rw [← specP_mul_apply, inv_mul_cancel, map_one]; rfl
    have hI := ih (insert (w 0) T) (fun i => w (i + 1))
      (fun i hi j hj hij => horth _ (by omega) _ (by omega) (by omega))
      (fun i hi => hsq (i + 1) (by omega))
      (by rw [hsq 0 (by omega)]; exact neg_ne_zero.2 h0)
      (by
        rintro t (rfl | ht) i hi
        · exact horth 0 (by omega) _ (by omega) (by omega)
        · exact hT t ht _ (by omega))
      (fun x => (g x * p x)⁻¹) ((hg.mul hp).inv hQ) (by rw [map_inv, map_mul, hg1, hp1]; simp)
      (hfix.mono fun x hx => hx.2)
    filter_upwards [hev, hfix, hI] with x hx hxf hxI
    obtain ⟨a, ha, b, hb, hab⟩ := hxI
    -- `p` stabilizes the flag `⟨w₀ + w₁⟩ ⊂ ⋯`
    have hpS : p x ∈ frameStab Q T w (L + 2) := by
      refine mem_frameStab hxf.1 fun j hj => ?_
      have hmem : w 0 + w 1 ∈ pairSpan K w (j + 1) :=
        pair_mem_pairSpan (K := K) w (j := 0) (Nat.succ_pos j)
      rcases j with _ | j
      · obtain ⟨c, hc⟩ := hx.2.1
        rw [show w (2 * 0) + w (2 * 0 + 1) = w 0 + w 1 from rfl, hc]
        exact Submodule.smul_mem _ _ hmem
      · obtain ⟨c, hc⟩ := (hx.2.2 (w (2 * (j + 1)) + w (2 * (j + 1) + 1))
          (by rw [map_add, LinearMap.add_apply, horth _ (by omega) _ (by omega) (by omega),
            horth _ (by omega) _ (by omega) (by omega), add_zero])
          (by rw [map_add, LinearMap.add_apply, horth _ (by omega) _ (by omega) (by omega),
            horth _ (by omega) _ (by omega) (by omega), add_zero])).1
        rw [hc]
        exact add_mem (pair_mem_pairSpan w (Nat.lt_succ_self _)) (Submodule.smul_mem _ _ hmem)
    refine ⟨b⁻¹, inv_mem hb, a⁻¹ * (p x)⁻¹,
      mul_mem (inv_mem (frameStab_shift_two_le T w L ha)) (inv_mem hpS), ?_⟩
    have : g x * p x = b⁻¹ * a⁻¹ := by rw [← mul_inv_rev, ← hab, inv_inv]
    rw [← mul_assoc, ← this, mul_inv_cancel_right]

end GSpinGGP
