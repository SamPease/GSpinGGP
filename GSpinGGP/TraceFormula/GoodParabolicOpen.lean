/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GoodParabolic
import GSpinGGP.GGP.Descent
import GSpinGGP.GGP.FrameFactorization
import GSpinGGP.GGP.GSpinHaarNull

/-!
# `H(F) P̄_min(F)` is open with Haar-null complement (Thesis Prop. 8.1.1(i))

For the explicit flags `flagW`, `flagV` of `GSpinGGP.TraceFormula.GoodParabolic`, whose stabilizer
in `G = GSpin(W) × GSpin(V)` is the good minimal parabolic `P̄_min = P̄₀ T N̄` of Thesis
Prop. 8.1.1(i) (BP Prop. 6.4.1(i)):

* `flagStab_mul_N_mul_flagStab_mem_genericAt`: `P̄_W N P̄_V ⊆ GSpin(V)` contains
  `{x | q(P(x)) ≠ 0}` for a polynomial `q` in the matrix entries of `P(x) ∈ SO(V)` with
  `q(1) ≠ 0`. This is the statement that `H P̄_min` contains a Zariski-open neighbourhood of `1`,
  on `F`-points.
* `flagStab_mul_N_mul_flagStab_mem_nhds`, `isOpen_H_mul_whittB`: hence `H(F) P̄_min(F)` is open.
* `haar_H_mul_whittB_compl_eq_zero`: hence its complement is Haar-null.
* `isOpen_and_haar_compl_eq_zero_of_whittB_le`: the same for every parabolic subgroup containing
  `P̄_min`.

The thesis computes `H₀ ∩ P̄₀ = GSpin(W_an)` (8.1.4) and gets Zariski openness by counting
dimensions. The proof here factors a generic `x ∈ GSpin(V)` directly, which gives the statement on
`F`-points at once: the vectors `z_r, …, z_1` are treated one after the other
(`eventually_mem_of_fix`; the open cell `N M N̄` of the parabolic `P = M N`), and what remains lies
in `GSpin(V₀)` and is handled by the frame induction `eventually_mem_frameStab_mul`.

The algebra is the same over every field with `2` invertible; the statements are for `F` `p`-adic
because `flagW`, `flagV` are.  Over `ℝ` and `ℂ` the statements and proofs are the same.
-/

noncomputable section

open Module QuadraticMap MeasureTheory
open scoped Pointwise Topology

namespace GSpinGGP

/-! ## Flags -/

section Flags

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- `g` stabilizes the flag of initial segments of `v` if it sends each `v_j` into
`⟨v₀, …, v_j⟩`. -/
theorem mem_flagStab_ofFamily {k : ℕ} {v : Fin k → V} {hv : LinearIndependent K v}
    {hiso : IsTotallyIsotropic Q (Submodule.span K (Set.range v))} {g : GSpin Q}
    (h : ∀ j : Fin k, specP Q g (v j) ∈ Submodule.span K (v '' {i | i ≤ j})) :
    g ∈ flagStab (IsotropicFlag.ofFamily v hv hiso) := by
  rw [mem_flagStab_iff]
  intro i x hx
  have hle : Submodule.span K (Set.range (v ∘ Fin.castLE (Fin.is_le i))) ≤
      ((IsotropicFlag.ofFamily v hv hiso).sub i).comap (specP Q g : V →ₗ[K] V) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h1 := h (Fin.castLE (Fin.is_le i) j)
    refine (Submodule.span_le.2 ?_ :
      Submodule.span K (v '' {i' | i' ≤ Fin.castLE (Fin.is_le i) j}) ≤
      (IsotropicFlag.ofFamily v hv hiso).sub i) h1
    rintro _ ⟨j', hj', rfl⟩
    exact IsotropicFlag.mem_ofFamily_sub (lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hj') j.2)
  exact hle hx

/-- `N_F^{SO}`, the preimage in `GSpin(V)` of the unipotent radical in `SO(V)`, is `K^× · N_F`. -/
theorem exists_scalarGSpin_mul_mem_flagUnip (hQ : IsNondeg Q) {Fl : IsotropicFlag Q} {g : GSpin Q}
    (hg : g ∈ flagUnipSO Fl) : ∃ c : Kˣ, scalarGSpin Q c * g ∈ flagUnip Fl := by
  obtain ⟨c, hc⟩ := exists_smul_sub_one_isNilpotent_of_mem_flagUnipSO hQ hg
  have h1 : ∀ v, specP Q (scalarGSpin Q c * g) v = specP Q g v := fun v => by
    rw [specP_mul_apply, specP_scalarGSpin_eq_one]; rfl
  refine ⟨c, mem_flagUnip_iff_flagUnipSO.2 ⟨⟨mem_flagStab_iff.2 fun i v hv => ?_, ?_, ?_⟩, ?_⟩⟩
  · rw [h1]; exact flagStab_mapsTo hg.1 i hv
  · simpa only [h1] using hg.2.1
  · simpa only [h1] using hg.2.2
  · rwa [Algebra.smul_def] at hc

theorem scalarGSpin_mem_flagStab (Fl : IsotropicFlag Q) (c : Kˣ) :
    scalarGSpin Q c ∈ flagStab Fl :=
  mem_flagStab_iff.2 fun i v hv => by rw [specP_scalarGSpin_eq_one]; exact hv

end Flags

namespace GGPData

/-- Thesis (5.2.1) in `V`: `b(z_i, z_j) = ν δ_{i,-j}`. Over any field with `2` invertible. -/
theorem bform_zV_zV {K : Type*} [Field K] [Invertible (2 : K)] {d : GGPData K} {i j : ℤ}
    (hi : |i| ≤ d.r) (hj : |j| ≤ d.r) :
    bform d.QV (d.zV i) (d.zV j) = if i + j = 0 then (d.ν : K) else 0 := by
  rw [bform_QV_zV]; exact bform_splitOddForm_zvec _ _ hi hj

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

open WeakCartan

/-! ## The vectors `z_k` -/

/-- An element of `GSpin(V)` fixing every `z_k` comes from `GSpin(W)`. -/
theorem exists_incl_eq_of_fix_zV {s : GSpin d.QV}
    (h : ∀ k : ℤ, |k| ≤ d.r → specP d.QV s (d.zV k) = d.zV k) : ∃ q, d.incl q = s := by
  refine d.exists_incl_eq_of_fix_Z fun z => ?_
  have e : (specP d.QV s : d.V →ₗ[F] d.V) ∘ₗ LinearMap.inr F (Fin d.m → F) d.Z =
      LinearMap.inr F (Fin d.m → F) d.Z := by
    refine (Pi.basisFun F (Fin (2 * d.r + 1))).ext fun i => ?_
    have hi := i.2
    have hk : |((i : ℕ) : ℤ) - d.r| ≤ d.r := by rw [abs_le]; constructor <;> omega
    have := h _ hk
    rw [zV, zvec_eq_single _ hk] at this
    have hii : (⟨(((i : ℕ) : ℤ) - d.r + d.r).toNat, by omega⟩ : Fin (2 * d.r + 1)) = i :=
      Fin.ext (by simp)
    simpa [hii] using this
  exact LinearMap.congr_fun e z

/-- The unipotent element `n` with `n z_s = z_s` and `n z_{-s} = y` (`s ≥ 1`), fixing `z_k` for
`k > s`, lies in `F^× · N`. -/
theorem mem_flagUnipSO_flag_of_pairMove {s : ℤ} (hs : 1 ≤ s) (hsr : s ≤ d.r) {y : d.V}
    (hy : bform d.QV (d.zV s) y = d.ν)
    (hyk : ∀ k : ℤ, s < k → k ≤ d.r → bform d.QV (d.zV k) y = 0) {n : GSpin d.QV}
    (hn : ∀ v, specP d.QV n v = pairMove d.QV (d.zV s) (d.zV (-s)) y v) :
    n ∈ flagUnipSO d.flag := by
  have hν : (d.ν : F) ≠ 0 := d.ν.ne_zero
  have hsa : |s| ≤ d.r := by rw [abs_le]; constructor <;> omega
  have hsa' : |-s| ≤ d.r := by rwa [abs_neg]
  have hβ : bform d.QV (d.zV s) (d.zV (-s)) = d.ν := by
    rw [bform_zV_zV hsa hsa', ite_eq_left (by omega)]
  have hQs : d.QV (d.zV s) = 0 := by
    rw [quad_eq_bform, bform_zV_zV hsa hsa, ite_eq_right (by omega)]
  -- `n v - v ∈ ⟨z_s⟩` for `v ⊥ z_s`
  have hperp : ∀ v, bform d.QV v (d.zV s) = 0 → ∃ c : F, specP d.QV n v = v + c • d.zV s :=
    fun v hv => by rw [hn]; exact exists_pairMove_eq_add_smul hv
  -- `n z_k - z_k ∈ ⟨z_r, …, z_{k+1}⟩` for `1 ≤ k ≤ r`
  have hz : ∀ j : ℕ, j < d.r → specP d.QV n (d.zV ((d.r : ℤ) - j)) - d.zV ((d.r : ℤ) - j) ∈
      Submodule.span F (Set.range fun i : Fin j => d.zV ((d.r : ℤ) - (i : ℕ))) := by
    intro j hj
    have hja : |(d.r : ℤ) - j| ≤ d.r := by rw [abs_le]; constructor <;> omega
    rcases lt_trichotomy s ((d.r : ℤ) - j) with h | h | h
    · rw [hn, pairMove_of_orth (by rw [bform_zV_zV hja hsa, ite_eq_right (by omega)])
        (by rw [bform_zV_zV hja hsa', ite_eq_right (by omega)]), hyk _ h (by omega)]
      simp
    · rw [← h, hn, pairMove_left hQs (hβ ▸ hν), hβ, hy, div_self hν]
      simp
    · obtain ⟨c, hc⟩ := hperp (d.zV ((d.r : ℤ) - j))
        (by rw [bform_zV_zV hja hsa, ite_eq_right (by omega)])
      rw [hc, add_sub_cancel_left]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(d.r - s).toNat, by omega⟩, ?_⟩)
      simp only
      congr 1
      omega
  have hsub : ∀ (i : ℕ) (hi : i ≤ d.r),
      ∀ v ∈ Submodule.span F (Set.range fun j : Fin i => d.zV ((d.r : ℤ) - (j : ℕ))),
        specP d.QV n v - v ∈
          Submodule.span F (Set.range fun j : Fin (i - 1) => d.zV ((d.r : ℤ) - (j : ℕ))) := by
    intro i hi v hv
    have hle : Submodule.span F (Set.range fun j : Fin i => d.zV ((d.r : ℤ) - (j : ℕ))) ≤
        (Submodule.span F (Set.range fun j : Fin (i - 1) => d.zV ((d.r : ℤ) - (j : ℕ)))).comap
          ((specP d.QV n : d.V →ₗ[F] d.V) - LinearMap.id) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj := j.2
      refine Submodule.span_mono ?_ (hz j (by omega))
      rintro _ ⟨j', rfl⟩
      exact ⟨⟨j', by have := j'.2; omega⟩, rfl⟩
    exact hle hv
  refine ⟨mem_flagStab_iff.2 fun i v hv => ?_, fun i v hv => hsub (i + 1) i.2 v hv, fun v hv => ?_⟩
  · have h1 := hsub i (Nat.lt_succ_iff.1 i.2) v hv
    have h2 : specP d.QV n v - v ∈ d.flag.sub i := by
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨j', rfl⟩
      exact ⟨⟨j', by have := j'.2; omega⟩, rfl⟩
    simpa using add_mem h2 hv
  · have hs1 : d.zV s ∈ d.flag.top :=
      Submodule.subset_span ⟨⟨(d.r - s).toNat, by change _ < d.r; omega⟩, by
        simp only; congr 1; omega⟩
    obtain ⟨c, hc⟩ := hperp v (by rw [bform_comm]; exact hv _ hs1)
    rw [hc, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ hs1

section Open

variable {n l : ℕ} {b : Module.Basis (Fin n) F d.V0}
  (hb : IsOrthoBasis d.Q0 b) (hf : WeakCartan.IsFrame d.Q0 b (d.Q0 d.z00) l)
  (h0 : ∀ h, b ⟨0, h⟩ = d.z00)

/-! ## The case of `GSpin(V₀)` -/

/-- The frame of `V₀` in `V`, as a sequence. -/
private def frameV (b : Module.Basis (Fin n) F d.V0) (i : ℕ) : d.V := d.iota0 (basisNat b i)

include hf in
private theorem frameV_pair (j : ℕ) (i : Fin (numPairs l j)) :
    d.iota0 (pairE hf j i) = frameV b (j + 2 * i) + frameV b (j + 2 * i + 1) := by
  have h1 := hf.idx_lt (add_one_le_of_lt_numPairs i.2)
  rw [frameV, frameV, basisNat_of_lt (by omega), basisNat_of_lt h1, ← map_add]
  rfl

include hb hf h0 in
/-- **The case `r = 0`**: a regular family in `GSpin(V)`, generically fixing all `z_k`, `k ≠ 0`,
takes generically values in `P̄_W P̄_V`. -/
private theorem eventually_mem_of_fix_zero {X : Type*} {A : Subalgebra F (X → F)} {x₀ : X}
    {g : X → GSpin d.QV} (hg : IsRegularFam A x₀ g) (hg1 : specP d.QV (g x₀) = 1)
    (hfix : ∀ᶠ x in genericAt A x₀, ∀ k : ℤ, k ≠ 0 → |k| ≤ d.r →
      specP d.QV (g x) (d.zV k) = d.zV k) :
    ∀ᶠ x in genericAt A x₀, ∃ q ∈ flagStab (flagW hb hf h0), ∃ p ∈ flagStab (flagV hb hf h0),
      g x = d.incl q * p := by
  have hln := hf.lt
  let T : Set d.V := {v | ∃ k : ℤ, k ≠ 0 ∧ |k| ≤ d.r ∧ v = d.zV k}
  have hB : ∀ i j : Fin n, bform d.QV (d.iota0 (b i)) (d.iota0 (b j)) =
      if i = j then d.Q0 (b i) else 0 := fun i j => by
    split_ifs with h
    · rw [h, ← quad_eq_bform, d.QV_iota0]
    · have := d.polar_iota0 (b i) (b j)
      rw [hb.polar_eq_zero _ _ h, polar_eq_two_mul_bform] at this
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have hw : ∀ i, (hi : i ≤ l) → frameV b i = d.iota0 (b ⟨i, by omega⟩) := fun i hi => by
    rw [frameV, basisNat_of_lt (by omega)]
  have hw0 : frameV b 0 = d.zV 0 := by
    rw [hw 0 (by omega), h0, iota0_apply]
    simp [z00, zV, zvec]
  have key := eventually_mem_frameStab_mul d.nondeg_QV l T (frameV b)
    (fun i hi j hj hij => by
      rw [hw i hi, hw j hj, hB, ite_eq_right (fun h => hij (congrArg Fin.val h))])
    (fun i hi => by
      rw [hw i hi.le, hw (i + 1) hi, hB, hB, ite_eq_left rfl, ite_eq_left rfl,
        hf.apply_eq _ (by simpa using hi), hf.apply_eq _ (by simpa using hi.le)]
      simp [pow_succ])
    (by
      rw [hw0, bform_zV_zV (by simp) (by simp)]
      simp)
    (by
      rintro _ ⟨k, hk, hkr, rfl⟩ i hi
      rw [bform_comm, frameV]
      exact d.bform_iota0_zV hk hkr _)
    g hg hg1 (hfix.mono fun x hx => by rintro _ ⟨k, hk, hkr, rfl⟩; exact hx k hk hkr)
  filter_upwards [key] with x hx
  obtain ⟨a, ha, p, hp, hap⟩ := hx
  obtain ⟨q, rfl⟩ := exists_incl_eq_of_fix_zV (s := a) fun k hk => by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [← hw0]; exact ha.1 _ (.inl rfl)
    · exact ha.1 _ (.inr ⟨k, hk0, hk, rfl⟩)
  refine ⟨q, mem_flagStab_ofFamily fun j => ?_, p, mem_flagStab_ofFamily fun j => ?_, hap⟩
  · -- `q` stabilizes the flag of `W`
    have hj : (j : ℕ) < l / 2 := j.2
    have e : ∀ i : Fin (numPairs l 1), LinearMap.inl F (Fin d.m → F) d.Z (eW hf i) =
        frameV b (2 * i + 1) + frameV b (2 * i + 1 + 1) := fun i => by
      rw [show 2 * (i : ℕ) + 1 = 1 + 2 * i by omega, ← frameV_pair hf, ← inl_eW hb hf h0,
        iota0_apply]
      simp
    have h1 := frameStab_apply_mem ha (i := j + 1) (by omega)
      (pair_mem_pairSpan (K := F) (fun i => frameV b (i + 1)) (Nat.lt_succ_self j))
    rw [← e, LinearMap.inl_apply, specP_incl_inl] at h1
    have h2 : pairSpan F (fun i => frameV b (i + 1)) (j + 1) ≤
        (Submodule.span F (eW hf '' {i | i ≤ j})).map (LinearMap.inl F (Fin d.m → F) d.Z) := by
      rw [pairSpan, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hi' : i < numPairs l 1 := lt_of_lt_of_le hi j.2
      exact ⟨eW hf ⟨i, hi'⟩, Submodule.subset_span ⟨⟨i, hi'⟩, Nat.lt_succ_iff.1 hi, rfl⟩,
        e ⟨i, hi'⟩⟩
    obtain ⟨w, hw', hww⟩ := h2 h1
    have h3 : w = specP d.QW q (eW hf j) := congrArg Prod.fst hww
    exact h3 ▸ hw'
  · -- `p` stabilizes the flag of `V`
    refine Fin.addCases (fun k => ?_) (fun i => ?_) j
    · have : eV hf (Fin.castAdd _ k) = zb (d := d) k := by rw [eV, Fin.append_left]
      have hk := k.2
      rw [this, zb, hp.1 _ ⟨_, by omega, abs_neg_le k, rfl⟩]
      exact Submodule.subset_span ⟨_, le_refl (Fin.castAdd _ k), this⟩
    · have e : ∀ i : Fin (numPairs l 0), eV hf (Fin.natAdd d.r i) =
          frameV b (2 * i) + frameV b (2 * i + 1) := fun i => by
        rw [eV, Fin.append_right, Function.comp_apply, frameV_pair hf, Nat.zero_add]
      have hi : (i : ℕ) < (l + 1) / 2 := i.2
      have h1 := frameStab_apply_mem hp (i := i + 1) (by omega)
        (pair_mem_pairSpan (K := F) (frameV b) (Nat.lt_succ_self i))
      rw [e]
      refine Submodule.span_le.2 ?_ h1
      rintro _ ⟨i', hi', rfl⟩
      have hi'' : i' < numPairs l 0 := lt_of_lt_of_le hi' i.2
      exact Submodule.subset_span ⟨Fin.natAdd d.r ⟨i', hi''⟩,
        Fin.le_iff_val_le_val.2 (by simpa using Nat.lt_succ_iff.1 hi'), e ⟨i', hi''⟩⟩

/-! ## The open cell of `P = M N` -/

include hb hf h0 in
/-- **The factorization of a generic element**: a regular family `g` in `GSpin(V)` with
`P(g(x₀)) = 1`, generically fixing `z_k` for `|k| > i`, takes generically values in
`P̄_W N P̄_V`. Induction on `i`: with `s = i + 1`, there are `n ∈ N` with
`n z_{-s} ∈ F^× · g z_{-s}` and `p` in the stabilizer of the flag of `V` such that `k = n⁻¹ g p`
also fixes `z_{±s}`. If `k = q n' p'` then `g = q (q⁻¹ n q n') (p' p⁻¹)`, and `GSpin(W)` normalizes
`N`. -/
private theorem eventually_mem_of_fix {X : Type*} {A : Subalgebra F (X → F)} {x₀ : X} (i : ℕ)
    (hi : i ≤ d.r) : ∀ g : X → GSpin d.QV, IsRegularFam A x₀ g → specP d.QV (g x₀) = 1 →
    (∀ᶠ x in genericAt A x₀, ∀ k : ℤ, (i : ℤ) < |k| → |k| ≤ d.r →
      specP d.QV (g x) (d.zV k) = d.zV k) →
    ∀ᶠ x in genericAt A x₀, ∃ q ∈ flagStab (flagW hb hf h0), ∃ n ∈ d.N,
      ∃ p ∈ flagStab (flagV hb hf h0), g x = d.incl q * n * p := by
  induction i with
  | zero =>
    intro g hg hg1 hfix
    filter_upwards [eventually_mem_of_fix_zero hb hf h0 hg hg1 (hfix.mono fun x hx k hk hkr =>
      hx k (by simpa using hk) hkr)] with x ⟨q, hq, p, hp, h⟩
    exact ⟨q, hq, 1, one_mem _, p, hp, by rw [h, mul_one]⟩
  | succ i ih =>
    intro g hg hg1 hfix
    have hν : (d.ν : F) ≠ 0 := d.ν.ne_zero
    set s : ℤ := (i : ℤ) + 1 with hs
    have hsa : |s| ≤ d.r := by rw [abs_le]; constructor <;> omega
    have hsa' : |-s| ≤ d.r := by rwa [abs_neg]
    set f := d.zV s
    set e := d.zV (-s)
    have hfe : bform d.QV f e = d.ν := by rw [bform_zV_zV hsa hsa', ite_eq_left (by omega)]
    have hef : bform d.QV e f = d.ν := by rw [bform_comm, hfe]
    have hf0 : d.QV f = 0 := by
      rw [quad_eq_bform, bform_zV_zV hsa hsa, ite_eq_right (by omega)]
    have he0 : d.QV e = 0 := by
      rw [quad_eq_bform, bform_zV_zV hsa' hsa', ite_eq_right (by omega)]
    -- `n f = f`, `n e = y = (ν / b(f, g e)) g e`
    let c : X → F := fun x => bform d.QV f (specP d.QV (g x) e)
    have hcr : IsRegularAt A x₀ c := hg e (bform d.QV f)
    have hg1e : specP d.QV (g x₀) e = e := by rw [hg1]; rfl
    have hg1f : specP d.QV (g x₀)⁻¹ f = f := by rw [map_inv, hg1, inv_one]; rfl
    have hc0 : c x₀ = d.ν := by simp only [c, hg1e, hfe]
    have hcne : c x₀ ≠ 0 := hc0 ▸ hν
    let y : X → d.V := fun x => (d.ν * (c x)⁻¹) • specP d.QV (g x) e
    have hyr : IsRegularVecAt A x₀ y :=
      .smul ((IsRegularAt.const _).mul (hcr.inv hcne)) (hg e)
    have hyf : ∀ x, c x ≠ 0 → bform d.QV f (y x) = d.ν := fun x hx => by
      simp only [y, map_smul, smul_eq_mul]
      exact inv_mul_cancel_right₀ hx _
    have hy1 : y x₀ = e := by
      simp only [y, hc0, hg1e, mul_inv_cancel₀ hν, one_smul]
    obtain ⟨n, hnr, hn⟩ := exists_isRegularFam_pairMove d.nondeg_QV hf0 he0 (hfe ▸ hν) hyr
      (.of_forall fun x => by
        simp only [y, QuadraticMap.map_smul, specP_isometry, he0, smul_zero])
      (by rw [hyf _ hcne]; exact hν)
    -- `p e = c' e`, `p f = g⁻¹ f`
    have hpe : ∀ x, bform d.QV e (specP d.QV (g x)⁻¹ f) = c x := fun x => by
      rw [← bform_specP (g x), specP_inv_apply_apply, bform_comm]
    obtain ⟨p, hpr, hp⟩ := exists_isRegularFam_pairMove d.nondeg_QV he0 hf0 (hef ▸ hν)
      (hg.inv d.nondeg_QV f) (.of_forall fun x => by rw [specP_isometry, hf0])
      (by rw [hpe]; exact hcne)
    have hn1 : specP d.QV (n x₀) = 1 := LinearEquiv.ext fun v => by
      rw [(mem_of_mem_genericAt hn).2 v, hy1, pairMove_self he0 v (hfe ▸ hν)]; rfl
    have hp1 : specP d.QV (p x₀) = 1 := LinearEquiv.ext fun v => by
      rw [(mem_of_mem_genericAt hp).2 v, hg1f, pairMove_self hf0 v (hef ▸ hν)]; rfl
    -- `n`, `p` fix the `z_k` with `|k| > s`
    have hout : ∀ᶠ x in genericAt A x₀, ∀ k : ℤ, s < |k| → |k| ≤ d.r →
        bform d.QV (d.zV k) (y x) = 0 ∧ specP d.QV (n x) (d.zV k) = d.zV k ∧
          specP d.QV (p x) (d.zV k) = d.zV k := by
      filter_upwards [hfix, hn, hp] with x hx hnx hpx k hk hkr
      have hk' : k ≠ s ∧ k ≠ -s := by
        have := abs_of_nonneg (show 0 ≤ s by omega)
        constructor <;> rintro rfl
        · omega
        · rw [abs_neg] at hk; omega
      have hkf : bform d.QV (d.zV k) f = 0 := by
        rw [bform_zV_zV hkr hsa, ite_eq_right (by omega)]
      have hke : bform d.QV (d.zV k) e = 0 := by
        rw [bform_zV_zV hkr hsa', ite_eq_right (by omega)]
      have hgk := hx k (by push_cast; omega) hkr
      have h1 : bform d.QV (d.zV k) (y x) = 0 := by
        simp only [y, map_smul]
        conv_lhs => rw [← hgk]
        rw [bform_specP, hke, smul_zero]
      have h2 : bform d.QV (d.zV k) (specP d.QV (g x)⁻¹ f) = 0 := by
        rw [← bform_specP (g x), specP_inv_apply_apply, hgk, hkf]
      refine ⟨h1, ?_, ?_⟩
      · rw [hnx.2, pairMove_of_orth hkf hke, h1]; simp
      · rw [hpx.2, pairMove_of_orth hke hkf, h2]; simp
    -- `k = n⁻¹ g p` fixes the `z_k` with `|k| ≥ s`
    have hinv : ∀ (a : GSpin d.QV) (v w : d.V), specP d.QV a v = w → specP d.QV a⁻¹ w = v := by
      rintro a v _ rfl
      rw [← specP_mul_apply, inv_mul_cancel, map_one]; rfl
    have hI := ih (by omega) (fun x => (n x)⁻¹ * g x * p x)
      (((hnr.inv d.nondeg_QV).mul hg).mul hpr)
      (by rw [map_mul, map_mul, map_inv, hn1, hg1, hp1]; simp) (by
        filter_upwards [hfix, hn, hp, hout, hcr.eventually_ne_zero hcne]
          with x hx hnx hpx ho hcx k hk hkr
        rw [specP_mul_apply, specP_mul_apply]
        rcases lt_or_eq_of_le (show s ≤ |k| by omega) with h | h
        · rw [(ho k h hkr).2.2, hx k (by push_cast; omega) hkr]
          exact hinv _ _ _ (ho k h hkr).2.1
        · rcases eq_or_eq_neg_of_abs_eq h.symm with rfl | rfl
          · rw [hpx.2, pairMove_right hf0 (hef ▸ hν), specP_inv_apply_apply]
            refine hinv _ _ _ ?_
            rw [hnx.2, pairMove_left hf0 (hfe ▸ hν), hfe, hyf x hcx, div_self hν, one_smul]
          · rw [hpx.2, pairMove_left he0 (hef ▸ hν), hpe, hef, map_smul, map_smul]
            rw [← map_smul, div_eq_mul_inv]
            refine hinv _ _ _ ?_
            rw [hnx.2, pairMove_right he0 (hfe ▸ hν)])
    filter_upwards [hn, hp, hout, hI, hcr.eventually_ne_zero hcne]
      with x hnx hpx ho ⟨q, hq, n', hn', p', hp', hk⟩ hcx
    -- `n ∈ F^× · N`
    obtain ⟨t, ht⟩ := exists_scalarGSpin_mul_mem_flagUnip d.nondeg_QV
      (mem_flagUnipSO_flag_of_pairMove (by omega) (by omega) (hyf x hcx)
        (fun k hk hkr => (ho k (by rw [abs_of_nonneg] <;> omega)
          (by rw [abs_of_nonneg] <;> omega)).1) hnx.2)
    -- `p ∈ P̄_V`
    have hpS : p x ∈ flagStab (flagV hb hf h0) := by
      refine mem_flagStab_ofFamily fun j => ?_
      have hsj : ∀ j' : Fin (d.r + numPairs l 0), ((j' : ℕ) : ℤ) = d.r - s → eV hf j' = e :=
        fun j' hj' => by
          rw [eV_of_lt hf (by omega), zb]
          simp only [e]
          congr 1
          omega
      have hemem : (d.r : ℤ) - s ≤ (j : ℕ) → e ∈ Submodule.span F (eV hf '' {i | i ≤ j}) :=
        fun h => Submodule.subset_span ⟨⟨(d.r - s).toNat, by have := j.2; omega⟩,
          Fin.le_iff_val_le_val.2 (by simp only; omega), hsj _ (by simp only; omega)⟩
      have hself : eV hf j ∈ Submodule.span F (eV hf '' {i | i ≤ j}) :=
        Submodule.subset_span ⟨j, le_refl j, rfl⟩
      rcases lt_trichotomy ((j : ℕ) : ℤ) (d.r - s) with h | h | h
      · have : eV hf j = d.zV (-((d.r : ℤ) - (j : ℕ))) := by rw [eV_of_lt hf (by omega), zb]
        rw [this, (ho _ (by rw [abs_neg, abs_of_nonneg] <;> omega)
          (by rw [abs_neg, abs_of_nonneg] <;> omega)).2.2, ← this]
        exact hself
      · rw [hsj j h, hpx.2, pairMove_left he0 (hef ▸ hν)]
        exact Submodule.smul_mem _ _ (hemem h.ge)
      · have hperp : bform d.QV (eV hf j) e = 0 := by
          by_cases hj : (j : ℕ) < d.r
          · rw [eV_of_lt hf hj, zb, bform_zV_zV (abs_neg_le _) hsa', ite_eq_right]
            simp only
            omega
          · rw [eV_of_ge hf (by omega)]
            exact d.bform_iota0_zV (by omega) hsa' _
        obtain ⟨a, ha⟩ := exists_pairMove_eq_add_smul (Q := d.QV) (f := f)
          (y := specP d.QV (g x)⁻¹ f) hperp
        rw [hpx.2, ha]
        exact add_mem hself (Submodule.smul_mem _ _ (hemem h.le))
    -- assemble
    have hc1 := scalarGSpin_commute d.QV t (n x)
    refine ⟨q, hq, (d.incl q)⁻¹ * (scalarGSpin d.QV t * n x) * (d.incl q)⁻¹⁻¹ * n',
      d.N.mul_mem (flagUnip_conj ((flagStab _).inv_mem (d.incl_mem_flagStab q)) ht) hn',
      p' * (p x)⁻¹ * (scalarGSpin d.QV t)⁻¹,
      mul_mem (mul_mem hp' (inv_mem hpS)) (inv_mem (scalarGSpin_mem_flagStab _ t)), ?_⟩
    have h1 : g x = n x * (d.incl q * n' * p') * (p x)⁻¹ := by rw [← hk]; group
    have h2 := scalarGSpin_commute d.QV t (n x * (d.incl q * n' * p') * (p x)⁻¹)
    calc g x = scalarGSpin d.QV t * (n x * (d.incl q * n' * p') * (p x)⁻¹) *
          (scalarGSpin d.QV t)⁻¹ := by rw [h2.eq, mul_inv_cancel_right, h1]
      _ = _ := by group

/-- **`P̄_W N P̄_V ⊆ GSpin(V)` contains a principal Zariski-open neighbourhood of `1`** (on
`F`-points), for the explicit flags; equivalently `H P̄_min` does so in `G` (Thesis Prop.
8.1.1(i), (8.1.4) and (8.1.5)). -/
theorem flagStab_mul_N_mul_flagStab_mem_genericAt :
    (d.incl '' (flagStab (flagW hb hf h0) : Set (GSpin d.QW))) * (d.N : Set _) *
      (flagStab (flagV hb hf h0) : Set (GSpin d.QV)) ∈ genericAt (entryAlg d.QV) 1 := by
  have h := eventually_mem_of_fix hb hf h0 d.r le_rfl (fun x => x) (isRegularFam_id 1) (map_one _)
    (.of_forall fun x k hk hkr => absurd hk (not_lt.2 hkr))
  exact h.mono fun x ⟨q, hq, n, hn, p, hp, hx⟩ =>
    ⟨_, ⟨_, ⟨q, hq, rfl⟩, n, hn, rfl⟩, p, hp, hx.symm⟩

/-- **`P̄_W N P̄_V` is a neighbourhood of `1` in `GSpin(V)`** for the explicit flags (equivalently,
`H·P̄_min` is open in `G`; Thesis Prop. 8.1.1(i), (8.1.4) and its consequence (8.1.5) for
`P̄_min = P̄₀ T N̄`). -/
theorem flagStab_mul_N_mul_flagStab_mem_nhds :
    (d.incl '' (flagStab (flagW hb hf h0) : Set (GSpin d.QW))) * (d.N : Set _) *
      (flagStab (flagV hb hf h0) : Set (GSpin d.QV)) ∈ 𝓝 (1 : GSpin d.QV) :=
  mem_nhds_of_mem_genericAt (flagStab_mul_N_mul_flagStab_mem_genericAt hb hf h0)

/-- **`H·P̄_min` is open in `G(F)`** for the explicit good minimal parabolic (Thesis Prop.
8.1.1(i)). -/
theorem isOpen_H_mul_whittB :
    IsOpen ((d.H : Set d.G) * (d.whittB (flagW hb hf h0) (flagV hb hf h0) : Set d.G)) := by
  refine isOpen_subgroup_mul_of_mem_nhds_one _ _ ?_
  have hc : ContinuousAt d.nPart 1 := d.continuous_nPart_GSpin.continuousAt
  have h1 : d.nPart 1 = 1 := by simp [nPart]
  have hpre := hc.preimage_mem_nhds (h1 ▸ flagStab_mul_N_mul_flagStab_mem_nhds hb hf h0)
  exact Filter.mem_of_superset hpre fun g hg => d.mem_H_mul_whittB_of_nPart hg

/-- **The complement of `H(F) P̄_min(F)` is Haar-null** in `G(F)`, for the explicit good minimal
parabolic (Thesis Prop. 8.1.1(i)). -/
theorem haar_H_mul_whittB_compl_eq_zero :
    (Measure.haar : Measure ↥d.G)
      ((d.H : Set ↥d.G) * (d.whittB (flagW hb hf h0) (flagV hb hf h0) : Set ↥d.G))ᶜ = 0 := by
  refine measure_mono_null (Set.compl_subset_compl.2 fun g hg => d.mem_H_mul_whittB_of_nPart hg)
    (measure_preimage_compl_eq_zero_of_mem_genericAt d.nondeg_QV _ d.continuous_nPart_GSpin
      d.continuous_inr (fun g s => ?_) (flagStab_mul_N_mul_flagStab_mem_genericAt hb hf h0))
  have h1 : d.fst (d.inr s) = 1 := d.fst_pair _
  have h2 : d.snd (d.inr s) = s := d.snd_pair _
  rw [nPart, nPart, map_mul, map_mul d.snd, h1, h2, mul_one, mul_assoc]

/-- **Every parabolic subgroup `Q̄ ⊇ P̄_min` is good**: `H(F) Q̄(F)` is open in `G(F)`, with
Haar-null complement (Thesis Prop. 8.1.1(i), and the direction of Prop. 8.1.1(ii) that follows
from it: a parabolic subgroup containing a good minimal one is good). -/
theorem isOpen_and_haar_compl_eq_zero_of_whittB_le {FW : IsotropicFlag d.QW}
    {FV : IsotropicFlag d.QV}
    (hle : d.whittB (flagW hb hf h0) (flagV hb hf h0) ≤ d.whittB FW FV) :
    IsOpen ((d.H : Set ↥d.G) * (d.whittB FW FV : Set ↥d.G)) ∧
      (Measure.haar : Measure ↥d.G) ((d.H : Set ↥d.G) * (d.whittB FW FV : Set ↥d.G))ᶜ = 0 := by
  have hsub := Set.mul_subset_mul_left (s := (d.H : Set ↥d.G)) (SetLike.coe_subset_coe.2 hle)
  refine ⟨isOpen_subgroup_mul_of_mem_nhds_one _ _ (Filter.mem_of_superset
    ((isOpen_H_mul_whittB hb hf h0).mem_nhds ⟨1, one_mem _, 1, one_mem _, one_mul 1⟩) hsub),
    measure_mono_null (Set.compl_subset_compl.2 hsub) (haar_H_mul_whittB_compl_eq_zero hb hf h0)⟩

end Open

end GGPData

end GSpinGGP
