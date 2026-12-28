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
* `isOpen_and_haar_compl_eq_zero_of_whittB_le`: a parabolic subgroup containing a good one is
  good (Thesis Prop. 8.1.1(ii), the direction "if").

The thesis computes `H₀ ∩ P̄₀ = GSpin(W_an)` (8.1.4) and gets Zariski openness by counting
dimensions. The proof here factors a generic `x ∈ GSpin(V)` directly, which gives the statement on
`F`-points at once: the vectors `z_r, …, z_1` are treated one after the other
(`eventually_mem_of_fix`; the open cell `N M N̄` of the parabolic `P = M N`), and what remains lies
in `GSpin(V₀)` and is handled by the frame induction `eventually_mem_frameStab_mul`.

The algebra is the same over every field with `2` invertible; the statements about the explicit
flags are for `F` `p`-adic because `flagW`, `flagV` are.  Over `ℝ` and `ℂ` the statements and proofs
are the same.
-/

noncomputable section

open Module QuadraticMap MeasureTheory
open scoped Pointwise Topology

namespace GSpinGGP

namespace GGPData

/-! ## Transvections in `N` -/

section Transvection

variable {K : Type*} [Field K] [Invertible (2 : K)] (d : GGPData K)

/-- `E(z_{i+1}, v) ∈ N` if `v` is orthogonal to `z_k` for `i < k ≤ r`. Over any field with `2`
invertible. -/
theorem gspinTransvection_mem_N {i : ℕ} (hi : i < d.r) {v : d.V}
    (hv : ∀ k : ℕ, i < k → k ≤ d.r → bform d.QV v (d.zV k) = 0)
    (hu : d.QV (d.zV ((i : ℤ) + 1)) = 0)
    (huv : bform d.QV (d.zV ((i : ℤ) + 1)) v = 0) :
    gspinTransvection d.nondeg_QV hu huv ∈ d.N := by
  have hmem : ∀ m : ℕ, d.r - i ≤ m → d.zV ((i : ℤ) + 1) ∈
      Submodule.span K (Set.range fun j : Fin m => d.zV ((d.r : ℤ) - (j : ℕ))) := fun m hm =>
    Submodule.subset_span ⟨⟨d.r - (i + 1), by omega⟩, congrArg d.zV (by simp only; omega)⟩
  refine gspinTransvection_mem_flagUnip (F := d.flag) d.nondeg_QV hu huv
    (hmem d.r (by omega)) fun k x hx => ?_
  have hk : (k : ℕ) < d.r := k.2
  have hle : Submodule.span K (Set.range fun j : Fin (k + 1) => d.zV ((d.r : ℤ) - (j : ℕ))) ≤
      (Submodule.span K (Set.range fun j : Fin k => d.zV ((d.r : ℤ) - (j : ℕ)))).comap
        ((bform d.QV v).smulRight (d.zV ((i : ℤ) + 1))) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hj := j.2
    show bform d.QV v (d.zV ((d.r : ℤ) - (j : ℕ))) • d.zV ((i : ℤ) + 1) ∈
      Submodule.span K (Set.range fun j : Fin k => d.zV ((d.r : ℤ) - (j : ℕ)))
    rw [show ((d.r : ℤ) - (j : ℕ)) = ((d.r - j : ℕ) : ℤ) by omega]
    by_cases hki : d.r - (j : ℕ) ≤ i
    · exact Submodule.smul_mem _ _ (hmem _ (by omega))
    · rw [hv _ (by omega) (by omega), zero_smul]
      exact zero_mem _
  exact hle hx

/-- **An element acting by `pairMove` along `z_{i+1}`, `z_{-i-1}` is in `N · K^×`**, for `y`
isotropic with `b(z_{i+1}, y) = ν` and `y ⊥ z_k` for `k > i + 1`: it is an Eichler transvection up
to a scalar. Over any field with `2` invertible. -/
theorem exists_mul_scalarGSpin_mem_N_of_pairMove {i : ℕ} (hi : i < d.r) {y : d.V}
    (hQy : d.QV y = 0) (hy : bform d.QV (d.zV ((i : ℤ) + 1)) y = d.ν)
    (hyk : ∀ k : ℕ, i + 1 < k → k ≤ d.r → bform d.QV (d.zV k) y = 0) {n : GSpin d.QV}
    (hn : ∀ v, specP d.QV n v = pairMove d.QV (d.zV ((i : ℤ) + 1)) (d.zV (-((i : ℤ) + 1))) y v) :
    ∃ c : Kˣ, n * scalarGSpin d.QV c ∈ d.N := by
  have ha : |(i : ℤ) + 1| ≤ d.r := by rw [abs_le]; constructor <;> omega
  have ha' : |-((i : ℤ) + 1)| ≤ d.r := by rwa [abs_neg]
  have hν : (d.ν : K) ≠ 0 := d.ν.ne_zero
  have hβ : bform d.QV (d.zV ((i : ℤ) + 1)) (d.zV (-((i : ℤ) + 1))) = d.ν := by
    rw [bform_zV_zV ha ha', ite_eq_left (by omega)]
  obtain ⟨z, hz, hz', hE⟩ := exists_specP_gspinTransvection_eq_pairMove d.nondeg_QV
    (d.QV_zV_of_ne_zero (by omega) ha) (f := d.zV (-((i : ℤ) + 1)))
    (d.QV_zV_of_ne_zero (by omega) ha') (hβ ▸ hν) hQy
    (hy.trans hβ.symm)
  obtain ⟨c, hc⟩ := exists_eq_mul_scalarGSpin_of_specP_eq d.nondeg_QV
    (LinearEquiv.ext fun v => (hE v).trans (hn v).symm)
  refine ⟨c, hc ▸ d.gspinTransvection_mem_N hi (fun k hk hkr => ?_) _ hz⟩
  have hka : |(k : ℤ)| ≤ d.r := by rw [abs_le]; constructor <;> omega
  rw [bform_comm, hz', map_smul, map_sub, map_sub, map_smul, bform_zV_zV hka ha,
    ite_eq_right (by omega), smul_zero, sub_zero, bform_zV_zV hka ha']
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk
  · rw [ite_eq_left (by push_cast; omega)]
    push_cast
    rw [hy, sub_self, smul_zero]
  · rw [hyk k hk hkr, ite_eq_right (by omega), sub_zero, smul_zero]

end Transvection

section LocalFields

variable {F : Type} [NontriviallyNormedField F] [LocalField F] {d : GGPData F}

/-! ## The vectors `z_k` -/

/-- An element of `GSpin(V)` fixing every `z_k` comes from `GSpin(W)`. Unified: `F` is any
local field. -/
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

/-! ## Larger parabolic subgroups -/

/-- **A parabolic subgroup containing a good one is good** (Thesis Prop. 8.1.1(ii), the direction
"if"): if `H(F) P̄(F)` is open in `G(F)` with Haar-null complement and `P̄ ⊆ Q̄`, the same holds for
`Q̄`. Here `P̄`, `Q̄` are given by isotropic flags of `W` and `V`. Unified: `F` is any
local field. -/
theorem isOpen_and_haar_compl_eq_zero_of_whittB_le {FW FW' : IsotropicFlag d.QW}
    {FV FV' : IsotropicFlag d.QV} (hle : d.whittB FW FV ≤ d.whittB FW' FV')
    (ho : IsOpen ((d.H : Set ↥d.G) * (d.whittB FW FV : Set ↥d.G)))
    (hn : (Measure.haar : Measure ↥d.G) ((d.H : Set ↥d.G) * (d.whittB FW FV : Set ↥d.G))ᶜ = 0) :
    IsOpen ((d.H : Set ↥d.G) * (d.whittB FW' FV' : Set ↥d.G)) ∧
      (Measure.haar : Measure ↥d.G) ((d.H : Set ↥d.G) * (d.whittB FW' FV' : Set ↥d.G))ᶜ = 0 := by
  have hsub := Set.mul_subset_mul_left (s := (d.H : Set ↥d.G)) (SetLike.coe_subset_coe.2 hle)
  exact ⟨isOpen_subgroup_mul_of_mem_nhds_one _ _ (Filter.mem_of_superset
    (ho.mem_nhds ⟨1, one_mem _, 1, one_mem _, one_mul 1⟩) hsub),
    measure_mono_null (Set.compl_subset_compl.2 hsub) hn⟩

end LocalFields

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

open WeakCartan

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
takes generically values in `P̄_W P̄_V`. `F` is `p`-adic because `flagW`,
`flagV` are; same statement and proof over `ℝ` and `ℂ`. -/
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
  have hw0 : frameV b 0 = d.zV 0 := by rw [hw 0 (by omega), h0, iota0_z00]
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

include hb hf h0 in
/-- `p` acting by `pairMove` along `z_{-s}`, `z_s` and fixing `z_k` for `|k| > s` stabilizes the
flag of `V`. `F` is `p`-adic because `flagV` is; same statement and proof over `ℝ` and `ℂ`. -/
private theorem mem_flagStab_flagV_of_pairMove {s : ℤ} (hs : 1 ≤ s) (hsr : s ≤ d.r) {y : d.V}
    {p : GSpin d.QV} (hp : ∀ v, specP d.QV p v = pairMove d.QV (d.zV (-s)) (d.zV s) y v)
    (hfix : ∀ k : ℤ, s < |k| → |k| ≤ d.r → specP d.QV p (d.zV k) = d.zV k) :
    p ∈ flagStab (flagV hb hf h0) := by
  have hsa' : |-s| ≤ d.r := by rw [abs_neg, abs_of_nonneg] <;> omega
  refine mem_flagStab_ofFamily fun j => ?_
  have hself : eV hf j ∈ Submodule.span F (eV hf '' {i | i ≤ j}) :=
    Submodule.subset_span ⟨j, le_refl j, rfl⟩
  by_cases h : ((j : ℕ) : ℤ) < d.r - s
  · have : eV hf j = d.zV (-((d.r : ℤ) - (j : ℕ))) := by rw [eV_of_lt hf (by omega), zb]
    rw [this, hfix _ (by rw [abs_neg, abs_of_nonneg] <;> omega)
      (by rw [abs_neg, abs_of_nonneg] <;> omega), ← this]
    exact hself
  -- `z_{-s}` is in the span, and `p` moves `eV j ⊥ z_{-s}` by a multiple of it
  have hemem : d.zV (-s) ∈ Submodule.span F (eV hf '' {i | i ≤ j}) := by
    refine Submodule.subset_span ⟨⟨(d.r - s).toNat, by have := j.2; omega⟩,
      Fin.le_iff_val_le_val.2 (by simp only; omega), ?_⟩
    rw [eV_of_lt hf (by simp only; omega), zb]
    congr 1
    simp only
    omega
  have hperp : bform d.QV (eV hf j) (d.zV (-s)) = 0 := by
    by_cases hj : (j : ℕ) < d.r
    · rw [eV_of_lt hf hj, zb, bform_zV_zV (abs_neg_le _) hsa', ite_eq_right]
      simp only
      omega
    · rw [eV_of_ge hf (by omega)]
      exact d.bform_iota0_zV (by omega) hsa' _
  obtain ⟨a, ha⟩ := exists_pairMove_eq_add_smul (Q := d.QV) (f := d.zV s) (y := y) hperp
  rw [hp, ha]
  exact add_mem hself (Submodule.smul_mem _ _ hemem)

/-! ## The open cell of `P = M N` -/

include hb hf h0 in
/-- **The factorization of a generic element**: a regular family `g` in `GSpin(V)` with
`P(g(x₀)) = 1`, generically fixing `z_k` for `|k| > i`, takes generically values in
`P̄_W N P̄_V`. Induction on `i`: with `s = i + 1`, there are `n ∈ N` with
`n z_{-s} ∈ F^× · g z_{-s}` and `p` in the stabilizer of the flag of `V` such that `k = n⁻¹ g p`
also fixes `z_{±s}`. If `k = q n' p'` then `g = q (q⁻¹ n q n') (p' p⁻¹)`, and `GSpin(W)` normalizes
`N`. `F` is `p`-adic because `flagW`, `flagV` are; same statement and proof over `ℝ` and `ℂ`. -/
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
    have hf0 : d.QV f = 0 := d.QV_zV_of_ne_zero (by omega) hsa
    have he0 : d.QV e = 0 := d.QV_zV_of_ne_zero (by omega) hsa'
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
      exact specP_inv_apply_self a v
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
    obtain ⟨t, ht⟩ := d.exists_mul_scalarGSpin_mem_N_of_pairMove (i := i) (by omega)
      (by simp only [y, QuadraticMap.map_smul, specP_isometry, he0, smul_zero]) (hyf x hcx)
      (fun k hk hkr => (ho k (by rw [Nat.abs_cast]; omega) (by rw [Nat.abs_cast]; omega)).1) hnx.2
    rw [← (scalarGSpin_commute d.QV t (n x)).eq] at ht
    have hpS := mem_flagStab_flagV_of_pairMove hb hf h0 (s := s) (by omega) (by omega) hpx.2
      fun k hk hkr => (ho k hk hkr).2.2
    -- assemble
    refine ⟨q, hq, (d.incl q)⁻¹ * (scalarGSpin d.QV t * n x) * (d.incl q)⁻¹⁻¹ * n',
      d.N.mul_mem (flagUnip_conj ((flagStab _).inv_mem (d.incl_mem_flagStab q)) ht) hn',
      p' * (p x)⁻¹ * (scalarGSpin d.QV t)⁻¹,
      mul_mem (mul_mem hp' (inv_mem hpS)) (inv_mem (scalarGSpin_mem_flagUnipSO _ t).1), ?_⟩
    have h1 : g x = n x * (d.incl q * n' * p') * (p x)⁻¹ := by rw [← hk]; group
    have h2 := scalarGSpin_commute d.QV t (n x * (d.incl q * n' * p') * (p x)⁻¹)
    calc g x = scalarGSpin d.QV t * (n x * (d.incl q * n' * p') * (p x)⁻¹) *
          (scalarGSpin d.QV t)⁻¹ := by rw [h2.eq, mul_inv_cancel_right, h1]
      _ = _ := by group

/-- **`P̄_W N P̄_V ⊆ GSpin(V)` contains a principal Zariski-open neighbourhood of `1`** (on
`F`-points), for the explicit flags; equivalently `H P̄_min` does so in `G` (Thesis Prop.
8.1.1(i), (8.1.4) and (8.1.5)).  `F` is `p`-adic because `flagW`, `flagV` are; the statement and
the proof are the same over `ℝ` and `ℂ`. -/
theorem flagStab_mul_N_mul_flagStab_mem_genericAt :
    (d.incl '' (flagStab (flagW hb hf h0) : Set (GSpin d.QW))) * (d.N : Set _) *
      (flagStab (flagV hb hf h0) : Set (GSpin d.QV)) ∈ genericAt (entryAlg d.QV) 1 := by
  have h := eventually_mem_of_fix hb hf h0 d.r le_rfl (fun x => x) (isRegularFam_id 1) (map_one _)
    (.of_forall fun x k hk hkr => absurd hk (not_lt.2 hkr))
  exact h.mono fun x ⟨q, hq, n, hn, p, hp, hx⟩ =>
    ⟨_, ⟨_, ⟨q, hq, rfl⟩, n, hn, rfl⟩, p, hp, hx.symm⟩

/-- **`P̄_W N P̄_V` is a neighbourhood of `1` in `GSpin(V)`** for the explicit flags (equivalently,
`H·P̄_min` is open in `G`; Thesis Prop. 8.1.1(i), (8.1.4) and its consequence (8.1.5) for
`P̄_min = P̄₀ T N̄`).  `F` is `p`-adic because `flagW`, `flagV` are; the statement and the
proof are the same over `ℝ` and `ℂ`. -/
theorem flagStab_mul_N_mul_flagStab_mem_nhds :
    (d.incl '' (flagStab (flagW hb hf h0) : Set (GSpin d.QW))) * (d.N : Set _) *
      (flagStab (flagV hb hf h0) : Set (GSpin d.QV)) ∈ 𝓝 (1 : GSpin d.QV) :=
  mem_nhds_of_mem_genericAt (flagStab_mul_N_mul_flagStab_mem_genericAt hb hf h0)

/-- **`H·P̄_min` is open in `G(F)`** for the explicit good minimal parabolic (Thesis Prop.
8.1.1(i)).  `F` is `p`-adic because `flagW`, `flagV` are; the statement and the
proof are the same over `ℝ` and `ℂ`. -/
theorem isOpen_H_mul_whittB :
    IsOpen ((d.H : Set d.G) * (d.whittB (flagW hb hf h0) (flagV hb hf h0) : Set d.G)) := by
  refine isOpen_subgroup_mul_of_mem_nhds_one _ _ ?_
  have hc : ContinuousAt d.nPart 1 := d.continuous_nPart_GSpin.continuousAt
  have h1 : d.nPart 1 = 1 := by simp [nPart]
  have hpre := hc.preimage_mem_nhds (h1 ▸ flagStab_mul_N_mul_flagStab_mem_nhds hb hf h0)
  exact Filter.mem_of_superset hpre fun g hg => d.mem_H_mul_whittB_of_nPart hg

/-- **The complement of `H(F) P̄_min(F)` is Haar-null** in `G(F)`, for the explicit good minimal
parabolic (Thesis Prop. 8.1.1(i)).
`F` is `p`-adic because `flagW`, `flagV` are; the statement and the proof are the same over `ℝ` and
`ℂ`. -/
theorem haar_H_mul_whittB_compl_eq_zero :
    (Measure.haar : Measure ↥d.G)
      ((d.H : Set ↥d.G) * (d.whittB (flagW hb hf h0) (flagV hb hf h0) : Set ↥d.G))ᶜ = 0 := by
  refine measure_mono_null (Set.compl_subset_compl.2 fun g hg => d.mem_H_mul_whittB_of_nPart hg)
    (measure_preimage_compl_eq_zero_of_mem_genericAt d.nondeg_QV _ d.continuous_nPart_GSpin
      d.continuous_inr (fun g s => ?_) (flagStab_mul_N_mul_flagStab_mem_genericAt hb hf h0))
  have h1 : d.fst (d.inr s) = 1 := d.fst_pair _
  have h2 : d.snd (d.inr s) = s := d.snd_pair _
  rw [nPart, nPart, map_mul, map_mul d.snd, h1, h2, mul_one, mul_assoc]

end Open

end GGPData

end GSpinGGP
