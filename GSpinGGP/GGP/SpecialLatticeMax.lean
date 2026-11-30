/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.SpecialK
import TauCeti.LinearAlgebra.QuadraticForm.Isometry

/-!
# A special lattice is a maximal `ϖ^c`-integral lattice

For a special lattice `S` (Waldspurger 2010, §7.1; `SpecialLattice`), with `r = |ϖ^c|`:

* `SpecialLattice.norm_polar_le`: `‖polar Q x y‖ ≤ r` for `x, y ∈ S.R`;
* `SpecialLattice.mem_R_of_norm_le`: conversely, if `‖Q x‖ ≤ r` and `‖polar Q x y‖ ≤ r` for all
  `y ∈ S.R`, then `x ∈ S.R`;
* `SpecialLattice.exists_mem_R_norm_eq`: `‖Q x‖ = r` for some `x ∈ S.R` when `V ≠ 0`.

* `SpecialLattice.map`, `SpecialLattice.map_R`: the transport of a special lattice along an
  isometry.

So `S.R` is the set of `x` with `‖Q x‖ ≤ r` and `‖polar Q x S.R‖ ≤ r`, and `r = max_{S.R} ‖Q‖`:
both are intrinsic to the set `S.R`.
-/

noncomputable section

namespace GSpinGGP

namespace SpecialLattice

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
  {V : Type*} [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} (S : SpecialLattice Q)

omit [PAdicField F] in
/-- `q` is anisotropic on `V_an`. -/
theorem anisotropic_Van : (Q.comp S.Van.subtype).Anisotropic := fun x hx =>
  Subtype.ext (S.aniso x x.2 hx)

/-- Cauchy–Schwarz on `V_an`. -/
theorem norm_polar_Van_sq_le {y y' : V} (hy : y ∈ S.Van) (hy' : y' ∈ S.Van) :
    ‖QuadraticMap.polar Q y y'‖ ^ 2 ≤ ‖Q y‖ * ‖Q y'‖ :=
  S.anisotropic_Van.norm_polar_sq_le ⟨y, hy⟩ ⟨y', hy'⟩

omit [PAdicField F] in
/-- `polar(Σ a v + Σ b v' + y, Σ a' v + Σ b' v' + y') = Σ (a b' + b a') + polar(y, y')`. -/
theorem polar_sum_sum {y y' : V} (hy : y ∈ S.Van) (hy' : y' ∈ S.Van) (a b a' b' : Fin S.n → F) :
    QuadraticMap.polar Q (∑ i, a i • S.v i + ∑ i, b i • S.v' i + y)
      (∑ i, a' i • S.v i + ∑ i, b' i • S.v' i + y') =
      ∑ i, (a i * b' i + b i * a' i) + QuadraticMap.polar Q y y' := by
  have hyv : ∀ k, QuadraticMap.polar Q y (S.v k) = 0 := fun k => by
    rw [QuadraticMap.polar_comm]; exact ((mem_hypOrth.1 hy) k).1
  have hyv' : ∀ k, QuadraticMap.polar Q y (S.v' k) = 0 := fun k => by
    rw [QuadraticMap.polar_comm]; exact ((mem_hypOrth.1 hy) k).2
  have hvy : ∀ k, QuadraticMap.polar Q (S.v k) y' = 0 := fun k => ((mem_hypOrth.1 hy') k).1
  have hv'y : ∀ k, QuadraticMap.polar Q (S.v' k) y' = 0 := fun k => ((mem_hypOrth.1 hy') k).2
  simp only [← QuadraticMap.polarBilin_apply_apply, map_add, map_sum, map_smul,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at *
  simp only [QuadraticMap.polarBilin_apply_apply] at *
  simp only [S.polar_v_v, S.polar_v_v', S.polar_v'_v, S.polar_v'_v', hyv, hyv', hvy, hv'y,
    mul_zero, mul_ite, mul_one, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, add_zero, zero_add, Finset.sum_add_distrib]
  rw [show ∑ x, a' x * b x = ∑ x, b x * a' x from Finset.sum_congr rfl fun _ _ => mul_comm _ _,
    show ∑ x, b' x * a x = ∑ x, a x * b' x from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  ring

/-- **`ϖ^{-c} q(·,·)` is integral on a special lattice**: `‖polar Q x y‖ ≤ r` for `x, y ∈ R`. -/
theorem norm_polar_le {x y : V} (hx : x ∈ S.R) (hy : y ∈ S.R) :
    ‖QuadraticMap.polar Q x y‖ ≤ S.r := by
  obtain ⟨a, b, u, ha, hb, hu, hQu, rfl⟩ := hx
  obtain ⟨a', b', u', ha', hb', hu', hQu', rfl⟩ := hy
  rw [S.polar_sum_sum hu hu']
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg S.r_nonneg fun i _ => ?_
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans (hb' i)
    · rw [mul_comm]; exact (mul_le_of_le_one_left (norm_nonneg _) (ha' i)).trans (hb i)
  · have h := S.norm_polar_Van_sq_le hu hu'
    have h2 : ‖Q u‖ * ‖Q u'‖ ≤ S.r ^ 2 := by
      rw [pow_two]; exact mul_le_mul hQu hQu' (norm_nonneg _) S.r_nonneg
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) S.r_nonneg two_ne_zero).1 (h.trans h2)

/-- `Q(Σ a v + Σ b v' + y) = Σ a b + Q y`. -/
theorem quadForm_sum {y : V} (hy : y ∈ S.Van) (a b : Fin S.n → F) :
    Q (∑ i, a i • S.v i + ∑ i, b i • S.v' i + y) = ∑ i, a i * b i + Q y := by
  have h := S.polar_sum_sum hy hy a b a b
  rw [QuadraticMap.polar_self, QuadraticMap.polar_self] at h
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have : (2 : F) * Q (∑ i, a i • S.v i + ∑ i, b i • S.v' i + y) =
      2 * (∑ i, a i * b i + Q y) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at h
    rw [h, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  exact mul_left_cancel₀ h2 this

omit [PAdicField F] in
/-- `v_k ∈ R`. -/
theorem v_mem_R (k : Fin S.n) : S.v k ∈ S.R := by
  classical
  exact ⟨fun i => if i = k then 1 else 0, 0, 0, fun i => by by_cases h : i = k <;> simp [h],
    fun i => by simp [S.r_nonneg], zero_mem _, by simp [S.r_nonneg], by simp⟩

omit [PAdicField F] in
/-- `t v'_k ∈ R` for `‖t‖ ≤ r`. -/
theorem smul_v'_mem_R {t : F} (ht : ‖t‖ ≤ S.r) (k : Fin S.n) : t • S.v' k ∈ S.R := by
  classical
  exact ⟨0, fun i => if i = k then t else 0, 0, fun i => by simp,
    fun i => by by_cases h : i = k <;> simp [h, ht, S.r_nonneg], zero_mem _, by simp [S.r_nonneg],
    by simp [ite_smul]⟩

/-- **A special lattice is maximal among `ϖ^c`-integral lattices**: if `‖Q x‖ ≤ r` and
`‖polar Q x y‖ ≤ r` for all `y ∈ R`, then `x ∈ R`.  Write
`x = Σ α_i v_i + Σ β_i v'_i + u` (`u ∈ V_an`); `y = v_i` gives `‖β_i‖ ≤ r`, `y = s v'_i` with
`‖s‖ = r` gives `‖α_i‖ ≤ 1`, and then `‖Q u‖ = ‖Q x − Σ α_i β_i‖ ≤ r`. -/
theorem mem_R_of_norm_le {x : V} (hQ : ‖Q x‖ ≤ S.r)
    (hp : ∀ y ∈ S.R, ‖QuadraticMap.polar Q x y‖ ≤ S.r) : x ∈ S.R := by
  obtain ⟨s, hs0, hs⟩ := S.exists_norm_eq
  have hr0 : 0 < S.r := hs ▸ norm_pos_iff.2 hs0
  set α : Fin S.n → F := fun k => QuadraticMap.polar Q x (S.v' k) with hα
  set β : Fin S.n → F := fun k => QuadraticMap.polar Q x (S.v k) with hβ
  set u := x - (∑ k, α k • S.v k + ∑ k, β k • S.v' k) with hu
  have huV : u ∈ S.Van := S.sub_sum_mem_Van x
  have hx : x = ∑ k, α k • S.v k + ∑ k, β k • S.v' k + u := by rw [hu]; abel
  have hvR : ∀ k, S.v k ∈ S.R := S.v_mem_R
  have hv'R : ∀ k, s • S.v' k ∈ S.R := fun k => S.smul_v'_mem_R hs.le k
  have hβle : ∀ k, ‖β k‖ ≤ S.r := fun k => hp _ (hvR k)
  have hαle : ∀ k, ‖α k‖ ≤ 1 := fun k => by
    have h := hp _ (hv'R k)
    rw [QuadraticMap.polar_smul_right, smul_eq_mul, norm_mul, hs] at h
    have : ‖α k‖ * S.r ≤ 1 * S.r := by rw [one_mul, mul_comm]; exact h
    exact le_of_mul_le_mul_right this hr0
  have hQu : ‖Q u‖ ≤ S.r := by
    have hQx := S.quadForm_sum huV α β
    rw [← hx] at hQx
    have : Q u = Q x - ∑ i, α i * β i := by rw [hQx]; ring
    rw [this]
    refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le hQ ?_)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg S.r_nonneg fun i _ => ?_
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hαle i)).trans (hβle i)
  exact ⟨α, β, u, hαle, hβle, huV, hQu, hx⟩

theorem zero_mem_R : (0 : V) ∈ S.R :=
  S.mem_R_of_norm_le (by simp [S.r_nonneg]) fun y _ => by simp [S.r_nonneg]

/-- `R` is closed under addition (from maximality). -/
theorem add_mem_R {x y : V} (hx : x ∈ S.R) (hy : y ∈ S.R) : x + y ∈ S.R := by
  refine S.mem_R_of_norm_le ?_ fun z hz => ?_
  · rw [QuadraticMap.map_add Q]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (S.norm_quadForm_le hx)
        (S.norm_quadForm_le hy))) (S.norm_polar_le hx hy))
  · rw [QuadraticMap.polar_add_left]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (S.norm_polar_le hx hz)
      (S.norm_polar_le hy hz))

/-- `R` is closed under multiplication by `𝒪_F` (from maximality). -/
theorem smul_mem_R {t : F} (ht : ‖t‖ ≤ 1) {x : V} (hx : x ∈ S.R) : t • x ∈ S.R := by
  refine S.mem_R_of_norm_le ?_ fun z hz => ?_
  · rw [QuadraticMap.map_smul, smul_eq_mul, norm_mul, norm_mul]
    have h1 : ‖t‖ * ‖t‖ ≤ 1 := by nlinarith [norm_nonneg t]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (S.norm_quadForm_le hx)
  · rw [QuadraticMap.polar_smul_left, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (S.norm_polar_le hx hz)

/-- `R` is closed under finite sums. -/
theorem sum_mem_R {ι : Type*} (t : Finset ι) {f : ι → V} (hf : ∀ i ∈ t, f i ∈ S.R) :
    ∑ i ∈ t, f i ∈ S.R :=
  Finset.sum_induction f (· ∈ S.R) (fun _ _ => S.add_mem_R) S.zero_mem_R hf

/-- **Two special lattices with the same `r`, one inside the other, are equal** (the smaller one
is maximal). -/
theorem R_eq_of_subset (S' : SpecialLattice Q) (hr : S'.r = S.r) (h : S.R ⊆ S'.R) :
    S'.R = S.R := by
  refine Set.Subset.antisymm (fun x hx => S.mem_R_of_norm_le ?_ fun y hy => ?_) h
  · rw [← hr]; exact S'.norm_quadForm_le hx
  · rw [← hr]; exact S'.norm_polar_le hx (h hy)

/-- **`r` is attained on `R`** when `V ≠ 0`: by `v_0 + s v'_0` (`‖s‖ = r`) if `n ≥ 1`, by
`attained` otherwise. -/
theorem exists_mem_R_norm_eq (hV : ∃ x : V, x ≠ 0) : ∃ x ∈ S.R, ‖Q x‖ = S.r := by
  obtain ⟨s, hs0, hs⟩ := S.exists_norm_eq
  by_cases hn : 0 < S.n
  · set k : Fin S.n := ⟨0, hn⟩
    refine ⟨S.v k + s • S.v' k, ⟨fun i => if i = k then 1 else 0, fun i => if i = k then s else 0,
      0, fun i => by by_cases h : i = k <;> simp [h],
      fun i => by by_cases h : i = k <;> simp [h, hs, S.r_nonneg],
      zero_mem _, by simp [S.r_nonneg], by simp [ite_smul]⟩, ?_⟩
    have h := S.quadForm_sum (zero_mem _) (fun i => if i = k then 1 else 0)
      (fun i => if i = k then s else 0)
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      add_zero, map_zero, mul_ite, mul_zero, ite_mul, one_mul, zero_mul] at h
    rw [h]; simpa using hs
  · have hn0 : S.n = 0 := by omega
    have hVan : S.Van ≠ ⊥ := by
      obtain ⟨x, hx⟩ := hV
      intro h
      have := S.sub_sum_mem_Van x
      rw [h, Submodule.mem_bot] at this
      refine hx ?_
      have e1 : (∑ k, QuadraticMap.polar Q x (S.v' k) • S.v k) = 0 := by
        apply Finset.sum_eq_zero; intro k; exact absurd k.2 (by omega)
      have e2 : (∑ k, QuadraticMap.polar Q x (S.v k) • S.v' k) = 0 := by
        apply Finset.sum_eq_zero; intro k; exact absurd k.2 (by omega)
      rw [e1, e2, add_zero, sub_zero] at this
      exact this
    obtain ⟨y, hy, hQy⟩ := S.attained hVan
    refine ⟨y, ⟨0, 0, y, fun i => by simp, fun i => by simp [S.r_nonneg], hy, hQy.le, by simp⟩,
      hQy⟩

/-! ## Transport along an isometry -/

section Map

variable {U' : Type*} [AddCommGroup U'] [Module F U'] {Q' : QuadraticForm F U'}
  (e : Q.IsometryEquiv Q')

omit [PAdicField F] in
theorem mem_hypOrth_map_iff {x : U'} :
    x ∈ hypOrth Q' (fun k => e (S.v k)) (fun k => e (S.v' k)) ↔ e.symm x ∈ S.Van := by
  rw [mem_hypOrth, mem_hypOrth]
  refine forall_congr' fun k => ?_
  rw [← e.polar_apply (S.v k), ← e.polar_apply (S.v' k), e.apply_symm_apply]

/-- **The transport of a special lattice along an isometry** `e : (V, Q) ≃ (V', Q')`: the system
`(e v_i, e v'_i)`, the same `r`. -/
def map : SpecialLattice Q' where
  n := S.n
  v k := e (S.v k)
  v' k := e (S.v' k)
  polar_v_v' i j := by rw [e.polar_apply]; exact S.polar_v_v' i j
  polar_v_v i j := by rw [e.polar_apply]; exact S.polar_v_v i j
  polar_v'_v' i j := by rw [e.polar_apply]; exact S.polar_v'_v' i j
  aniso x hx hQ := by
    have h := S.aniso _ ((S.mem_hypOrth_map_iff e).1 hx) (by rw [e.symm.map_app]; exact hQ)
    rw [← e.apply_symm_apply x, h, map_zero]
  r := S.r
  exists_norm_eq := S.exists_norm_eq
  attained hne := by
    have hne' : S.Van ≠ ⊥ := fun h => hne (eq_bot_iff.2 fun x hx => by
      have h1 := (S.mem_hypOrth_map_iff e).1 hx
      rw [h, Submodule.mem_bot] at h1
      rw [Submodule.mem_bot, ← e.apply_symm_apply x, h1, map_zero])
    obtain ⟨y, hy, hQy⟩ := S.attained hne'
    exact ⟨e y, (S.mem_hypOrth_map_iff e).2 (by rwa [e.symm_apply_apply]),
      by rw [e.map_app]; exact hQy⟩

omit [PAdicField F] in
theorem map_v (k : Fin S.n) : (S.map e).v k = e (S.v k) := rfl

omit [PAdicField F] in
theorem map_n : (S.map e).n = S.n := rfl

omit [PAdicField F] in
theorem map_R : (S.map e).R = e '' S.R := by
  ext x
  constructor
  · rintro ⟨a, b, y, ha, hb, hy, hQy, rfl⟩
    refine ⟨∑ i, a i • S.v i + ∑ i, b i • S.v' i + e.symm y,
      ⟨a, b, e.symm y, ha, hb, (S.mem_hypOrth_map_iff e).1 hy, by rwa [e.symm.map_app], rfl⟩, ?_⟩
    simp only [map_add, map_sum, map_smul, e.apply_symm_apply]
    rfl
  · intro hx
    obtain ⟨_, ⟨a, b, y, ha, hb, hy, hQy, rfl⟩, rfl⟩ := hx
    refine ⟨a, b, e y, ha, hb, (S.mem_hypOrth_map_iff e).2 (by rwa [e.symm_apply_apply]),
      by rwa [e.map_app], ?_⟩
    simp only [map_add, map_sum, map_smul]
    rfl

end Map

end SpecialLattice

end GSpinGGP
