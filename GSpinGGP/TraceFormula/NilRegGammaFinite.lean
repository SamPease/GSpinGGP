/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.OrbitSpecUnique
import GSpinGGP.GGP.Steinberg
import GSpinGGP.Foundations.PAdicSquareClass

/-!
# Finitely many regular nilpotent orbits of `𝔤_x` for `x ∈ Γ(G,H)`

For `x ∈ Γ(G,H)` let `A_W = W'_x` (fixed space of `P(x)` on `W`) and `A_V = V'_x` (on `V`).

* `adV_fst_eq_zero_of_isNilpotent_diag`, `adV_snd_eq_zero_of_isNilpotent_diag`: a nilpotent element
  of `𝔤_x` kills `A_W^⊥`, `A_V^⊥` (its part there lies in the torus `G''_x`, whose elements are
  semisimple, `isSS_of_commute_of_isGammaElt`).
* `finrank_soCent_fixed_fst_eq`, `finrank_soCent_fixed_snd_eq`: a regular nilpotent element of
  `𝔤_x` has minimal centralizer on `A_W` and on `A_V`.
* `exists_conj_of_isRegularNil_diag`: two regular nilpotent elements of `𝔤_x` lying in the same
  `O_ν` on the even factor (when it has dimension `≥ 4`) are `G_x(F)`-conjugate: the factors are
  `SO`-conjugate by isometries fixing `A^⊥` (`exists_isometry_conj_of_finrank_soCent_eq`), and their
  lifts to `GSpin` commute with `x` (`Steinberg.commute_iff`).
* `exists_isInOrbitNu_of_isRegularNil_diag`: on an even factor of dimension `≥ 4` a regular
  nilpotent element lies in some `O_ν`.
* `finite_nilReg_diag_of_isGammaElt`: `Nil_reg(𝔤_x)` is finite (the square classes of `ν` on the
  two factors separate the orbits, and `F^×/F^{×2}` is finite).
-/

noncomputable section

open Module CliffordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## The part of a skew endomorphism on `U^⊥` -/

section KillPart

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- For `V = U ⊥ U^⊥`, an endomorphism `X` preserving `U` and `U^⊥`, and a skew `N` preserving `U`
and commuting with `X`, the endomorphism `M = 0 ⊕ N|_{U^⊥}` is skew, commutes with `X`, kills `U`,
agrees with `N` on `U^⊥`, and is nilpotent if `N` is (`exists_killPart` for `U = ker E`). -/
theorem exists_killPart_of_mapsTo {Q : QuadraticForm K V} {U : Submodule K V}
    (hc : IsCompl U ((bform Q).orthogonal U)) {X N : Module.End K V} (hXU : Set.MapsTo X U U)
    (hXB : Set.MapsTo X ((bform Q).orthogonal U) ((bform Q).orthogonal U))
    (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w)) (hNX : N * X = X * N)
    (hNU : Set.MapsTo N U U) :
    ∃ M : Module.End K V, (∀ u w, bform Q (M u) w = -bform Q u (M w)) ∧ M * X = X * M ∧
      (IsNilpotent N → IsNilpotent M) ∧ (∀ a ∈ U, M a = 0) ∧
      ∀ b ∈ (bform Q).orthogonal U, M b = N b := by
  have horth : ∀ u ∈ U, ∀ w ∈ (bform Q).orthogonal U, bform Q u w = 0 := fun u hu w hw => hw u hu
  have hNB := mapsTo_orthogonal_of_skew hN hNU
  have hNmem : N ∈ soCent Q X := mem_soCent.2 ⟨hN, hNX⟩
  have h0 : (0 : Module.End K U) ∈ soCent (Q.comp U.subtype) (X.restrict hXU) :=
    mem_soCent.2 ⟨fun _ _ => by simp, by simp⟩
  have hM := sumEnd_mem_soCent horth hc hXU hXB h0 (restrict_mem_soCent hXB hNmem hNB)
  refine ⟨_, (mem_soCent.1 hM).1, (mem_soCent.1 hM).2,
    fun hNn => isNilpotent_sumEnd_zero hc (Module.End.isNilpotent.restrict hNB hNn),
    fun a ha => ?_, fun b hb => ?_⟩
  · simpa using sumEnd_left hc 0 (N.restrict hNB) ⟨a, ha⟩
  · exact sumEnd_right hc 0 (N.restrict hNB) ⟨b, hb⟩

omit [Invertible (2 : K)] in
/-- A nilpotent element of `gspin(V)` has Clifford trace `0`, so lies in `so_Cliff(V)`. -/
theorem mem_soSub_of_isNilpotent [Module.Finite K V] {Q : QuadraticForm K V} {X : CliffordAlgebra Q} (hX : X ∈ gspin Q) (hn : IsNilpotent X) :
    X ∈ soSub Q :=
  ⟨hX, (LinearMap.isNilpotent_trace_of_isNilpotent
    (hn.map (Algebra.lmul K (CliffordAlgebra Q)))).eq_zero⟩

end KillPart

/-! ## `O_ν` only depends on the square class of `ν` -/

section OrbitNu

variable {F : Type*} [NontriviallyNormedField F] [LocalField F]

/-- `IsInOrbitNu Q U ν N` implies `IsInOrbitNu Q U (c² ν) N` for `c ≠ 0` (replace `e` by `c e`). -/
theorem isInOrbitNu_mul_sq {V : Type*} [AddCommGroup V] [Module F V] {Q : QuadraticForm F V}
    {U : Submodule F V} {ν c : F} (hc : c ≠ 0) {N : V →ₗ[F] V} (h : IsInOrbitNu Q U ν N) :
    IsInOrbitNu Q U (c ^ 2 * ν) N := by
  obtain ⟨d₀, U₁, h1, h2, h3, h4, h5, h6, h7, h8, e, he, hQe, hs⟩ := h
  refine ⟨d₀, U₁, h1, h2, h3, h4, h5, h6, h7, h8, c • e, U₁.smul_mem c he, ?_, ?_⟩
  · rw [QuadraticMap.map_smul, hQe, smul_eq_mul, sq]
  · rwa [Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]

end OrbitNu

/-! ## A regular nilpotent of an even space lies in some `O_ν` -/

section EvenRegular

open SingleBlock

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- A nilpotent skew `M` on a nondegenerate space of dimension `2k + 2` has `M^{2k+1} = 0`: a Jordan
chain of length `2k + 2` would be a basis whose last vector `M^{2k+1} w` is orthogonal to all of it
(`bform_pow_pow`, `bform_pow_odd`). -/
theorem pow_two_mul_add_one_eq_zero {Q : QuadraticForm K E} (hQ : IsNondeg Q)
    {M : Module.End K E} (hM : ∀ u w, bform Q (M u) w = -bform Q u (M w)) (hMn : IsNilpotent M)
    {k : ℕ} (hdim : finrank K E = 2 * k + 2) : M ^ (2 * k + 1) = 0 := by
  by_contra hne
  obtain ⟨w, hw⟩ : ∃ w, (M ^ (2 * k + 1)) w ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (LinearMap.ext h)
  obtain ⟨j, hj, hjw, hjw'⟩ := exists_pow_apply_ne_zero_of_isNilpotent hMn hw
  have hli := linearIndependent_pow_apply hjw hjw'
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, hdim] at hcard
  obtain rfl : j = 2 * k + 1 := by omega
  have hspan : Submodule.span K (Set.range fun i : Fin (2 * k + 2) => (M ^ (i : ℕ)) w) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hdim])
  refine hjw ((isNondeg_iff Q).1 hQ _ fun u => ?_)
  have hu : u ∈ Submodule.span K (Set.range fun i : Fin (2 * k + 2) => (M ^ (i : ℕ)) w) :=
    hspan ▸ Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    rw [bform_pow_pow hM]
    by_cases hi : (i : ℕ) = 0
    · rw [hi, add_zero, bform_pow_odd hM w ⟨k, rfl⟩, mul_zero]
    · rw [show (M ^ (2 * k + 1 + (i : ℕ))) w = 0 by
        rw [show 2 * k + 1 + (i : ℕ) = (i - 1) + (2 * k + 1 + 1) by omega, pow_add,
          mul_apply_eq_comp, hjw', map_zero], map_zero, mul_zero]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]

omit [FiniteDimensional K E] in
/-- For skew `M` with `M^n ≠ 0`, `n` even, some `v` has `b(v, M^n v) ≠ 0` (the form
`(u, w) ↦ b(u, M^n w)` is symmetric and nonzero). -/
theorem exists_bform_pow_ne_zero {Q : QuadraticForm K E} (hQ : IsNondeg Q)
    {M : Module.End K E} (hM : ∀ u w, bform Q (M u) w = -bform Q u (M w)) {n : ℕ}
    (hn : M ^ n ≠ 0) (he : Even n) : ∃ v, bform Q v ((M ^ n) v) ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w, (M ^ n) w ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (LinearMap.ext h)
  obtain ⟨u, hu⟩ : ∃ u, bform Q u ((M ^ n) w) ≠ 0 := by
    by_contra h
    push Not at h
    exact hw ((isNondeg_iff Q).1 hQ _ fun y => by rw [bform_comm]; exact h y)
  have hsym : ∀ a b, bform Q a ((M ^ n) b) = bform Q b ((M ^ n) a) := fun a b => by
    rw [bform_pow_skew hM, he.neg_one_pow, one_mul, bform_comm]
  by_cases h1 : bform Q u ((M ^ n) u) ≠ 0
  · exact ⟨u, h1⟩
  by_cases h2 : bform Q w ((M ^ n) w) ≠ 0
  · exact ⟨w, h2⟩
  push Not at h1 h2
  refine ⟨u + w, ?_⟩
  simp only [map_add, LinearMap.add_apply]
  rw [h1, h2, hsym w u]
  intro h
  have h2' : (2 : K) * bform Q u ((M ^ n) w) = 0 := by linear_combination h
  exact hu ((mul_eq_zero.mp h2').resolve_left two_ne_zero)

/-- **The data of `O_ν` for a nilpotent skew `M` with `M^{2k} ≠ 0` on a nondegenerate space of
dimension `2k + 2`**: for `v` with `b(v, M^{2k} v) ≠ 0`, `U₁ = span(M^i v)_{i ≤ 2k}` is
nondegenerate, `F d₀ = U₁^⊥` is an anisotropic line killed by `M`, `e = M^k v` is anisotropic, and
`L = span(M^{k+1+i} v)_{i < k}` is a totally isotropic `k`-dimensional subspace of `U₁ ∩ e^⊥`. -/
theorem exists_orbitNu_data {Q : QuadraticForm K E} (hQ : IsNondeg Q)
    {M : Module.End K E} (hM : ∀ u w, bform Q (M u) w = -bform Q u (M w)) (hMn : IsNilpotent M)
    {k : ℕ} (hdim : finrank K E = 2 * k + 2) (hp : M ^ (2 * k) ≠ 0) :
    ∃ (d₀ : E) (U₁ : Submodule K E) (e : E) (L : Submodule K E),
      Q d₀ ≠ 0 ∧ (∀ u ∈ U₁, bform Q d₀ u = 0) ∧ Submodule.span K {d₀} ⊔ U₁ = ⊤ ∧ M d₀ = 0 ∧
      (∀ u ∈ U₁, M u ∈ U₁) ∧ (∃ u ∈ U₁, (M ^ (2 * k)) u ≠ 0) ∧ finrank K U₁ = 2 * k + 1 ∧
      e ∈ U₁ ∧ Q e ≠ 0 ∧ (∀ l ∈ L, l ∈ U₁ ∧ bform Q e l = 0) ∧ IsTotallyIsotropic Q L ∧
      finrank K L = k := by
  have hz := pow_two_mul_add_one_eq_zero hQ hM hMn hdim
  obtain ⟨v, hv⟩ := exists_bform_pow_ne_zero hQ hM hp (even_two_mul k)
  have hv0 : (M ^ (2 * k)) v ≠ 0 := fun h => hv (by rw [h, map_zero])
  have hv1 : (M ^ (2 * k + 1)) v = 0 := by rw [hz, LinearMap.zero_apply]
  have hzero : ∀ l, 2 * k + 1 ≤ l → (M ^ l) v = 0 := fun l hl => by
    rw [show l = (l - (2 * k + 1)) + (2 * k + 1) by omega, pow_add, mul_apply_eq_comp, hv1,
      map_zero]
  set f : Fin (2 * k + 1) → E := fun i => (M ^ (i : ℕ)) v with hf
  have hli : LinearIndependent K f := linearIndependent_pow_apply hv0 hv1
  set U₁ := Submodule.span K (Set.range f) with hU₁
  have hfU : ∀ i, i ≤ 2 * k → (M ^ i) v ∈ U₁ := fun i hi =>
    Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
  have hdimU : finrank K U₁ = 2 * k + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hMU : ∀ u ∈ U₁, M u ∈ U₁ := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      change M ((M ^ (i : ℕ)) v) ∈ U₁
      rw [← mul_apply_eq_comp, ← pow_succ']
      by_cases hi : (i : ℕ) + 1 ≤ 2 * k
      · exact hfU _ hi
      · rw [hzero _ (by omega)]; exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact U₁.smul_mem c ha
  set β := bform Q v ((M ^ (2 * k)) v)
  -- `U₁` is nondegenerate
  have hnd : ∀ y ∈ U₁, (∀ u ∈ U₁, bform Q y u = 0) → y = 0 := by
    intro y hy hyo
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hy
    have hc : ∀ n (hn : n < 2 * k + 1), c ⟨n, hn⟩ = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        have h0 := hyo _ (hfU (2 * k - n) (by omega))
        rw [LinearMap.BilinForm.sum_left, Finset.sum_eq_single (⟨n, hn⟩ : Fin (2 * k + 1))]
          at h0
        · simp only [f, map_smul, LinearMap.smul_apply, smul_eq_mul, bform_pow_pow hM,
            show n + (2 * k - n) = 2 * k by omega] at h0
          rcases mul_eq_zero.mp h0 with h | h
          · exact h
          · exfalso
            rcases mul_eq_zero.mp h with h' | h'
            · exact absurd h' (pow_ne_zero _ (by norm_num))
            · exact hv h'
        · intro i _ hi
          by_cases hlt : (i : ℕ) < n
          · rw [ih i hlt i.2, zero_smul, map_zero, LinearMap.zero_apply]
          · simp only [f, map_smul, LinearMap.smul_apply, smul_eq_mul, bform_pow_pow hM]
            rw [hzero _ (by have : (i : ℕ) ≠ n := fun h => hi (Fin.ext h); omega), map_zero,
              mul_zero, mul_zero]
        · simp
    rw [Finset.sum_eq_zero fun i _ => by rw [hc i i.2, zero_smul]]
  -- `U₁^⊥` is a line
  set B := (bform Q).orthogonal U₁
  have hdimB : finrank K B = 1 := by
    rw [LinearMap.BilinForm.finrank_orthogonal hQ, hdim, hdimU]; omega
  have hdisj : U₁ ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy
    exact (Submodule.mem_bot K).2 (hnd y hy1 fun u hu => by rw [bform_comm]; exact hy2 u hu)
  obtain ⟨d₀, hd₀B, hd₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := B)
    (fun h => by rw [h, finrank_bot] at hdimB; exact zero_ne_one hdimB)
  have hBspan : Submodule.span K {d₀} = B :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hd₀B)
      (by rw [finrank_span_singleton hd₀, hdimB])
  have hsup : Submodule.span K {d₀} ⊔ U₁ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_sup_add_finrank_inf_eq U₁ B
    rw [hdisj, finrank_bot, hdimU, hdimB] at this
    rw [hBspan, sup_comm, hdim]; omega
  have hd₀o : ∀ u ∈ U₁, bform Q d₀ u = 0 := fun u hu => by rw [bform_comm]; exact hd₀B u hu
  -- `M d₀ = 0`
  have hMB := mapsTo_orthogonal_of_skew hM (U := U₁) hMU
  have hMd : M d₀ = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hBspan ▸ hMB hd₀B : M d₀ ∈ Submodule.span K {d₀})
    obtain ⟨n, hn⟩ := hMn
    have hpow : ∀ j : ℕ, (M ^ j) d₀ = c ^ j • d₀ := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, ← hc, smul_smul, pow_succ', mul_comm]
    have h0 := hpow n
    rw [hn, LinearMap.zero_apply] at h0
    have hc0 : c ^ n = 0 := by
      by_contra h
      exact hd₀ ((smul_eq_zero.mp h0.symm).resolve_left h)
    rw [← hc, eq_zero_of_pow_eq_zero hc0, zero_smul]
  -- `Q d₀ ≠ 0`
  have hQd : Q d₀ ≠ 0 := by
    intro h0
    apply hd₀
    refine (isNondeg_iff Q).1 hQ _ fun y => ?_
    have hy : y ∈ Submodule.span K {d₀} ⊔ U₁ := hsup ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rw [map_add, map_smul, hd₀o b hb, QuadraticMap.associated_eq_self_apply, h0, smul_zero,
      add_zero]
  -- `e = M^k v` and `L`
  have hQe : Q ((M ^ k) v) ≠ 0 := by
    rw [← QuadraticMap.associated_eq_self_apply K Q ((M ^ k) v)]
    change bform Q ((M ^ k) v) ((M ^ k) v) ≠ 0
    rw [bform_pow_pow hM, ← two_mul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hv
  set g : Fin k → E := fun i => (M ^ (k + 1 + (i : ℕ))) v
  have hgli : LinearIndependent K g := by
    have := hli.comp (fun i : Fin k => (⟨k + 1 + (i : ℕ), by omega⟩ : Fin (2 * k + 1)))
      fun i j hij => Fin.ext (by have := congrArg Fin.val hij; simp only at this; omega)
    exact this
  refine ⟨d₀, U₁, (M ^ k) v, Submodule.span K (Set.range g), hQd, hd₀o, hsup, hMd, hMU,
    ⟨v, by simpa using hfU 0 (by omega), hv0⟩, hdimU, hfU k (by omega), hQe,
    fun l hl => ?_, isTotallyIsotropic_span_pow hM hv1 (by omega) k, ?_⟩
  · induction hl using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      refine ⟨hfU _ (by omega), ?_⟩
      change bform Q ((M ^ k) v) ((M ^ (k + 1 + (i : ℕ))) v) = 0
      rw [bform_pow_pow hM, hzero _ (by omega), map_zero, mul_zero]
    | zero => exact ⟨zero_mem _, map_zero _⟩
    | add a b _ _ ha hb => exact ⟨add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
    | smul c a _ ha => exact ⟨U₁.smul_mem c ha.1, by rw [map_smul, ha.2, smul_zero]⟩
  · rw [finrank_span_eq_card hgli, Fintype.card_fin]

end EvenRegular

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **A regular nilpotent of an even factor lies in some `O_ν`**: for `W = U ⊥ U^⊥` with
`dim U ≥ 4` even and a nilpotent skew `N` preserving `U` with minimal centralizer on `U`,
`IsInOrbitNu Q U ν N` for `ν = q(e)`, `e` from `exists_orbitNu_data` (applied on `U`; `N|_U` has
`N^{dim U − 2} ≠ 0` by `pow_ne_zero_of_finrank_soCent_eq`). -/
theorem exists_isInOrbitNu_of_finrank_soCent_eq {W : Type*} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {Q : QuadraticForm F W} {U : Submodule F W}
    (hc : IsCompl U ((bform Q).orthogonal U)) {N : Module.End F W}
    (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w)) (hn : IsNilpotent N)
    (hNU : ∀ u ∈ U, N u ∈ U)
    (hd : finrank F ↥(soCent (Q.comp U.subtype) (N.restrict hNU)) = finrank F U / 2)
    (he : Even (finrank F U)) (h4 : 4 ≤ finrank F U) :
    ∃ ν : F, ν ≠ 0 ∧ IsInOrbitNu Q U ν N := by
  classical
  have hQU := isNondeg_comp_subtype_of_isCompl hc
  set M := N.restrict hNU
  have hMs := skew_restrict hN hNU
  have hMn : IsNilpotent M := Module.End.isNilpotent.restrict hNU hn
  obtain ⟨k, hk⟩ : ∃ k, finrank F U = 2 * k + 2 := by
    obtain ⟨j, hj⟩ := he; exact ⟨j - 1, by omega⟩
  have hp : M ^ (2 * k) ≠ 0 := by
    have := (pow_ne_zero_of_finrank_soCent_eq hQU hMs hMn hd (by omega)).2 he
    rwa [hk, show 2 * k + 2 - 2 = 2 * k by omega] at this
  obtain ⟨d₀, U₁, e, L, hQd, hd₀o, hsup, hMd, hMU, ⟨u, hu, hpu⟩, hdimU, heU, hQe, hL, hLiso,
    hdimL⟩ := exists_orbitNu_data hQU hMs hMn hk hp
  have hpow : ∀ (j : ℕ) (y : U), (N ^ j) (y : W) = ((M ^ j) y : W) := fun j y => by
    rw [Module.End.pow_restrict, LinearMap.restrict_apply]
  set U₁' := U₁.map U.subtype
  have hdimU' : finrank F U₁' = 2 * k + 1 := by
    rw [Submodule.finrank_map_subtype_eq, hdimU]
  set S := U₁' ⊓ (bform Q).orthogonal (Submodule.span F {(e : W)})
  have hLS : L.map U.subtype ≤ S := by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨⟨l, (hL l hl).1, rfl⟩, fun n hn' => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hn'
    change bform Q (c • (e : W)) (l : W) = 0
    rw [map_smul, LinearMap.smul_apply, ← bform_comp_subtype, (hL l hl).2, smul_zero]
  have hwitt : k ≤ wittIndex (Q.comp S.subtype) := by
    have hiso : IsTotallyIsotropic (Q.comp S.subtype) ((L.map U.subtype).comap S.subtype) := by
      intro y hy
      obtain ⟨l, hl, hly⟩ := hy
      change Q (y : W) = 0
      rw [show (y : W) = l from hly.symm]
      exact hLiso l hl
    have h := QuadClassify.le_wittIndex hiso
    rwa [(Submodule.comapSubtypeEquivOfLe hLS).finrank_eq, Submodule.finrank_map_subtype_eq,
      hdimL] at h
  refine ⟨Q e, hQe, d₀, U₁', d₀.2, hQd, Submodule.map_subtype_le _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    change bform Q (d₀ : W) (y : W) = 0
    rw [← bform_comp_subtype]; exact hd₀o y hy
  · have := congrArg (Submodule.map U.subtype) hsup
    rwa [Submodule.map_sup, Submodule.map_span, Set.image_singleton, Submodule.map_subtype_top]
      at this
  · rw [show N (d₀ : W) = (M d₀ : W) from rfl, hMd, ZeroMemClass.coe_zero]
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨M y, hMU y hy, rfl⟩
  · refine ⟨u, ⟨u, hu, rfl⟩, ?_⟩
    rw [hdimU', show 2 * k + 1 - 1 = 2 * k by omega, hpow]
    exact fun h => hpu (Subtype.ext h)
  · refine ⟨e, ⟨e, heU, rfl⟩, rfl, ?_⟩
    show finrank F S ≤ 2 * wittIndex (Q.comp S.subtype) + 1
    calc finrank F S ≤ finrank F U₁' := Submodule.finrank_mono inf_le_left
      _ ≤ 2 * wittIndex (Q.comp S.subtype) + 1 := by omega

/-! ## Nilpotent elements of `𝔤_x` vanish on the moved part -/

/-- **A nilpotent skew endomorphism of `W` commuting with `P(x)` and killing `W'_x` is `0`**, for
`x ∈ Γ(G,H)`: its lift to `so_Cliff(W)` commutes with `x` and kills `W'_x`, so it is semisimple
(`isSS_of_commute_of_isGammaElt`). -/
theorem eq_zero_of_isNilpotent_of_commute_specP {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {M : Module.End F (Fin d.m → F)} (hMs : ∀ u w, bform d.QW (M u) w = -bform d.QW u (M w))
    (hMn : IsNilpotent M)
    (hMX : (specP d.QW x : Module.End F (Fin d.m → F)) * M =
      M * (specP d.QW x : Module.End F (Fin d.m → F)))
    (hMA : ∀ a ∈ fixedSub x, M a = 0) : M = 0 := by
  obtain ⟨Z, hZ, rfl⟩ := exists_mem_soSub_adV_eq d.nondeg M hMs
  have hxZ := (commute_iff_adV d.nondeg x hZ.1).mpr hMX
  have hss : IsSS F Z := d.isSS_of_commute_of_isGammaElt hx hZ.1 hxZ hMA
  exact Module.End.eq_zero_of_isNilpotent_isSemisimple hMn (isSemisimple_adV hZ.1 hss)

theorem isCompl_fixedSub_W {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    IsCompl (fixedSub x) ((bform d.QW).orthogonal (fixedSub x)) :=
  isCompl_fixedSub_orthogonal d.nondeg x (fixedSub_inf_movedSub_of_isSS x hx.1)

theorem isCompl_fixedSub_V {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    IsCompl (fixedSub (d.incl x)) ((bform d.QV).orthogonal (fixedSub (d.incl x))) :=
  isCompl_fixedSub_orthogonal d.nondeg_QV (d.incl x)
    (fixedSub_inf_movedSub_incl d x (fixedSub_inf_movedSub_of_isSS x hx.1))

/-- `P(y)` preserves its fixed space and the orthogonal of it. -/
theorem mapsTo_specP_fixedSub {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Q : QuadraticForm F V} (hQ : IsNondeg Q) (y : GSpin Q) :
    Set.MapsTo (specP Q y : Module.End F V) (fixedSub y) (fixedSub y) ∧
      Set.MapsTo (specP Q y : Module.End F V) ((bform Q).orthogonal (fixedSub y))
        ((bform Q).orthogonal (fixedSub y)) := by
  have h1 : Set.MapsTo (specP Q y : Module.End F V) (fixedSub y) (fixedSub y) := fun v hv => by
    have hv' : specP Q y v = v := by
      simpa [fixedSub, sub_eq_zero] using hv
    change specP Q y v ∈ fixedSub y
    rwa [hv']
  exact ⟨h1, mapsTo_orthogonal_of_isometry hQ (Steinberg.isOrthogonal_specP y) h1⟩

/-- A nilpotent `Y ∈ gspin(W)_x` kills `W''_x = (W'_x)^⊥`, `x ∈ Γ(G,H)`. -/
theorem adV_fst_eq_zero_of_isNilpotent_diag {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {Y : CliffordAlgebra d.QW}
    (hY : Y ∈ lieCentralizer (gspin d.QW) ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hYn : IsNilpotent Y) :
    ∀ b ∈ (bform d.QW).orthogonal (fixedSub x), adV d.QW Y b = 0 := by
  have hc := d.isCompl_fixedSub_W hx
  obtain ⟨hYg, hYc⟩ := mem_lieCentralizer.mp hY
  obtain ⟨hA, -⟩ := finrank_lieCentralizer_fixed d.nondeg x hc hY
  obtain ⟨hPA, hPB⟩ := mapsTo_specP_fixedSub d.nondeg x
  obtain ⟨M, hMs, hMX, hMn, hMA, hMB⟩ := exists_killPart_of_mapsTo hc hPA hPB (bform_adV hYg)
    ((commute_iff_adV d.nondeg x hYg).mp hYc).symm hA
  have h0 := d.eq_zero_of_isNilpotent_of_commute_specP hx hMs (hMn (isNilpotent_adV hYg hYn))
    hMX.symm hMA
  intro b hb
  rw [← hMB b hb, h0, LinearMap.zero_apply]

/-- A nilpotent `Y ∈ gspin(V)_x` kills `(V'_x)^⊥ = W''_x`, `x ∈ Γ(G,H)` (through the `W`-part). -/
theorem adV_snd_eq_zero_of_isNilpotent_diag {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {Y : CliffordAlgebra d.QV}
    (hY : Y ∈ lieCentralizer (gspin d.QV) ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV))
    (hYn : IsNilpotent Y) :
    ∀ b ∈ (bform d.QV).orthogonal (fixedSub (d.incl x)), adV d.QV Y b = 0 := by
  have hc := d.isCompl_fixedSub_V hx
  obtain ⟨hYg, hYc⟩ := mem_lieCentralizer.mp hY
  obtain ⟨hA, -⟩ := finrank_lieCentralizer_fixed d.nondeg_QV (d.incl x) hc hY
  obtain ⟨hPA, hPB⟩ := mapsTo_specP_fixedSub d.nondeg_QV (d.incl x)
  obtain ⟨M, hMs, hMX, hMn, hMA, hMB⟩ := exists_killPart_of_mapsTo hc hPA hPB (bform_adV hYg)
    ((commute_iff_adV d.nondeg_QV (d.incl x) hYg).mp hYc).symm hA
  have hMz : ∀ z : d.Z, M (0, z) = 0 := fun z =>
    hMA _ ((d.mem_fixedSub_incl_iff x 0 z).mpr (zero_mem _))
  have hcomm : (specP d.QW x : Module.End F (Fin d.m → F)) * d.wPart M =
      d.wPart M * (specP d.QW x : Module.End F (Fin d.m → F)) := by
    refine LinearMap.ext fun w => ?_
    have := congrArg (fun T : Module.End F d.V => (T (w, 0)).1) hMX
    simp only [mul_apply_eq_comp, d.specP_incl_eq_prodMap, LinearMap.prodMap_apply,
      LinearMap.id_apply] at this
    have e : (M (w, 0)) = ((M (w, 0)).1, 0) := d.apply_eq_of_skew hMs hMz (w, 0)
    rw [e] at this
    exact this.symm
  have hw := d.eq_zero_of_isNilpotent_of_commute_specP hx (d.wPart_skew hMs hMz)
    (d.isNilpotent_wPart hMs hMz (hMn (isNilpotent_adV hYg hYn))) hcomm fun a ha => by
      change (M (a, 0)).1 = 0
      rw [hMA (a, 0) ((d.mem_fixedSub_incl_iff x a 0).mpr ha), Prod.fst_zero]
  have h0 := d.eq_zero_of_wPart_eq_zero hMs hMz hw
  intro b hb
  rw [← hMB b hb, h0, LinearMap.zero_apply]

/-! ## Regular nilpotent elements of `𝔤_x` are regular on each fixed space -/

/-- **A minimizer of `dim gspin(V)_{y,·}` has minimal centralizer on the fixed space**: the step
of `isQuasiSplitQF_fixedSub_of_forall_finrank_le` before quasi-splitness. -/
theorem finrank_soCent_fixed_eq_of_forall_le {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} (hQ : IsNondeg Q) (y : GSpin Q)
    (hc : IsCompl (fixedSub y) ((bform Q).orthogonal (fixedSub y))) {X : CliffordAlgebra Q}
    (hXm : X ∈ lieCentralizer (gspin Q) ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
    (hmin : ∀ Y ∈ lieCentralizer (gspin Q) ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q),
      finrank F (lieCentralizer (lieCentralizer (gspin Q) ((y : (CliffordAlgebra Q)ˣ) :
        CliffordAlgebra Q)) X) ≤
      finrank F (lieCentralizer (lieCentralizer (gspin Q) ((y : (CliffordAlgebra Q)ˣ) :
        CliffordAlgebra Q)) Y))
    (h : ∀ a ∈ fixedSub y, adV Q X a ∈ fixedSub y) :
    finrank F (soCent (Q.comp (fixedSub y).subtype) ((adV Q X).restrict h)) =
      finrank F (fixedSub y) / 2 := by
  obtain ⟨h', e0⟩ := finrank_lieCentralizer_fixed hQ y hc hXm
  have hXg := (mem_lieCentralizer.mp hXm).1
  have hQA := isNondeg_comp_subtype_of_isCompl hc
  have hskew : ∀ u w, bform (Q.comp (fixedSub y).subtype) ((adV Q X).restrict h u) w =
      -bform (Q.comp (fixedSub y).subtype) u ((adV Q X).restrict h w) := fun u w => by
    simp only [bform_comp_subtype, LinearMap.coe_restrict_apply]
    exact bform_adV hXg _ _
  have hle : ∀ M : Module.End F (fixedSub y), (∀ u w, bform (Q.comp (fixedSub y).subtype) (M u) w =
      -bform (Q.comp (fixedSub y).subtype) u (M w)) →
      finrank F (soCent (Q.comp (fixedSub y).subtype) ((adV Q X).restrict h)) ≤
        finrank F (soCent (Q.comp (fixedSub y).subtype) M) := fun M hM => by
    obtain ⟨Y, hYm, e⟩ := exists_lieCentralizer_fixed_swap hQ y hc hXm h hM
    have := hmin Y hYm
    omega
  obtain ⟨M, hM, hMle⟩ := exists_skew_finrank_soCent_le _ (Q.comp (fixedSub y).subtype) rfl hQA
  have h1 := hle M (mem_soCent.1 hM).1
  have h2 := le_finrank_soCent hQA hskew
  omega

/-- The components of a regular nilpotent element of `𝔤_x`: nilpotent, in `gspin(W)_x` and
`gspin(V)_x`, each minimizing the centralizer dimension of its factor. -/
theorem isRegularNil_diag_factors (x : ↥(GSpin d.QW)) {Y : d.ambient}
    (hY : IsRegularNil (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)) Y) :
    Y.1 ∈ lieCentralizer (gspin d.QW) ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
    Y.2 ∈ lieCentralizer (gspin d.QV)
      ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) ∧
    IsNilpotent Y.1 ∧ IsNilpotent Y.2 ∧
    (∀ Z ∈ lieCentralizer (gspin d.QW) ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
      finrank F (lieCentralizer (lieCentralizer (gspin d.QW)
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) Y.1) ≤
      finrank F (lieCentralizer (lieCentralizer (gspin d.QW)
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) Z)) ∧
    (∀ Z ∈ lieCentralizer (gspin d.QV)
        ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV),
      finrank F (lieCentralizer (lieCentralizer (gspin d.QV)
        ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) Y.2) ≤
      finrank F (lieCentralizer (lieCentralizer (gspin d.QV)
        ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) Z)) := by
  set dx : d.ambient := (((d.diag x : d.G) : d.ambientˣ) : d.ambient)
  obtain ⟨hXm, hXn, hXr⟩ := hY
  have hdx : dx = (((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
      ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) := rfl
  have hmin : ∀ Z ∈ lieCentralizer d.lie dx, finrank F (lieCentralizer (lieCentralizer d.lie dx) Y) ≤
      finrank F (lieCentralizer (lieCentralizer d.lie dx) Z) := fun Z hZ => by
    rw [hXr]
    exact ciInf_le (OrderBot.bddBelow _) (⟨Z, hZ⟩ : lieCentralizer d.lie dx)
  have hmem : ∀ Z : d.ambient, Z ∈ lieCentralizer d.lie dx ↔
      Z.1 ∈ lieCentralizer (gspin d.QW) ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
      Z.2 ∈ lieCentralizer (gspin d.QV)
        ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) := by
    intro Z
    simp only [mem_lieCentralizer, hdx]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc⟩
      exact ⟨⟨h1, congrArg Prod.fst hc⟩, ⟨h2, congrArg Prod.snd hc⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      exact ⟨⟨h1, h2⟩, Prod.ext h3 h4⟩
  obtain ⟨hX1, hX2⟩ := (hmem Y).1 hXm
  refine ⟨hX1, hX2, hXn.map (RingHom.fst _ _), hXn.map (RingHom.snd _ _), fun Z hZ => ?_,
    fun Z hZ => ?_⟩
  · have := hmin (Z, Y.2) ((hmem _).2 ⟨hZ, hX2⟩)
    rw [finrank_lieCentralizer_lieCentralizer_lie, finrank_lieCentralizer_lieCentralizer_lie] at this
    exact Nat.le_of_add_le_add_right this
  · have := hmin (Y.1, Z) ((hmem _).2 ⟨hX1, hZ⟩)
    rw [finrank_lieCentralizer_lieCentralizer_lie, finrank_lieCentralizer_lieCentralizer_lie] at this
    exact Nat.le_of_add_le_add_left this

/-! ## Conjugating regular nilpotent elements in `G_x(F)` -/

/-- **A lift of an isometry of determinant `1` fixing `(W'_y)^⊥` pointwise commutes with `y`**, `y`
semisimple: `P(γ)` commutes with `P(y)`, and its determinants on `W'_y` and on the `(−1)`-eigenspace
(which lies in `(W'_y)^⊥`) are `1` (`Steinberg.commute_iff`). -/
theorem commute_of_specP_fix_orthogonal {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} (hQ : IsNondeg Q) (y : GSpin Q)
    (hy : IsSS F ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
    (hc : IsCompl (fixedSub y) ((bform Q).orthogonal (fixedSub y))) (g : Q.IsometryEquiv Q)
    (hg1 : LinearMap.det (g.toLinearEquiv : V →ₗ[F] V) = 1)
    (hgB : ∀ b ∈ (bform Q).orthogonal (fixedSub y), g b = b) (γ : GSpin Q)
    (hγ : specP Q γ = g.toLinearEquiv) :
    Commute ((γ : (CliffordAlgebra Q)ˣ)) ((y : (CliffordAlgebra Q)ˣ)) := by
  have hγv : ∀ v, specP Q γ v = g v := fun v => by rw [hγ]; rfl
  have hfix : ∀ v ∈ fixedSub y, specP Q y v = v := fun v hv => by
    simpa [fixedSub, sub_eq_zero] using hv
  have hgA : ∀ v ∈ fixedSub y, (specP Q γ : V →ₗ[F] V) v ∈ fixedSub y := fun v hv => by
    rw [hγ]; exact isometry_mem_of_fix_orthogonal hQ hc g hgB hv
  have hPB := (mapsTo_specP_fixedSub hQ y).2
  have hnegB : ∀ v ∈ negFixedSub y, v ∈ (bform Q).orthogonal (fixedSub y) := fun v hv u hu => by
    have h := Steinberg.polar_eq_zero_of_mem_eigenspace (x := y)
      (by rw [← Steinberg.fixedSub_eq_eigenspace]; exact hu)
      (by rw [← Steinberg.negFixedSub_eq_eigenspace]; exact hv)
    rw [polar_eq_two_mul_bform] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have hcomm : Commute (specP Q γ) (specP Q y) := by
    refine LinearEquiv.ext fun v => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := v))
    change specP Q γ (specP Q y (a + b)) = specP Q y (specP Q γ (a + b))
    rw [map_add, map_add, map_add, map_add, hfix a ha]
    have hga : g a ∈ fixedSub y := by have := hgA a ha; rwa [LinearEquiv.coe_coe, hγv] at this
    simp only [hγv]
    rw [hgB (specP Q y b) (hPB hb), hgB b hb, hfix (g a) hga]
  have hNeg : ∀ v ∈ negFixedSub y, (specP Q γ : V →ₗ[F] V) v ∈ negFixedSub y := fun v hv => by
    rw [hγ]; change g v ∈ _; rwa [hgB v (hnegB v hv)]
  refine (Steinberg.commute_iff hQ y hy γ).2 ⟨hcomm, ⟨hgA, ?_⟩, ⟨hNeg, ?_⟩⟩
  · have hBm : ∀ v ∈ (bform Q).orthogonal (fixedSub y),
        (specP Q γ : V →ₗ[F] V) v ∈ (bform Q).orthogonal (fixedSub y) := fun v hv => by
      rw [hγ]; change g v ∈ _; rwa [hgB v hv]
    have hd := det_eq_det_restrict_mul_det_restrict hc hgA hBm
    have hid : (specP Q γ : V →ₗ[F] V).restrict hBm = LinearMap.id :=
      LinearMap.ext fun v => Subtype.ext (by
        change specP Q γ (v : V) = v; rw [hγv]; exact hgB v v.2)
    rw [hid, LinearMap.det_id, mul_one] at hd
    rw [← hd, congrArg (fun e : V ≃ₗ[F] V => (e : V →ₗ[F] V)) hγ]
    exact hg1
  · have hid : (specP Q γ : V →ₗ[F] V).restrict hNeg = LinearMap.id :=
      LinearMap.ext fun v => Subtype.ext (by
        change specP Q γ (v : V) = v; rw [hγv]; exact hgB v (hnegB v v.2))
    rw [hid, LinearMap.det_id]

/-- **Two regular nilpotent elements of `𝔤_x` in the same `O_ν` on the even factors are
`G_x(F)`-conjugate**, `x ∈ Γ(G,H)`. On each of `W'_x`, `V'_x` the restrictions are conjugate by an
isometry of determinant `1` fixing the orthogonal complement
(`exists_isometry_conj_of_finrank_soCent_eq`: one Jordan block on an odd factor, `O_ν` on an even
factor of dimension `≥ 4`, `0` on an even factor of dimension `≤ 2`); off `W'_x`, `V'_x` both
elements vanish (`adV_fst_eq_zero_of_isNilpotent_diag`, `adV_snd_eq_zero_of_isNilpotent_diag`). The
isometries lift to `GSpin` (`gspin_specP_surjective_SO`) commuting with `x`
(`commute_of_specP_fix_orthogonal`). -/
theorem exists_conj_of_isRegularNil_diag {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {Y Y' : d.ambient}
    (hY : IsRegularNil (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)) Y)
    (hY' : IsRegularNil (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)) Y')
    {νW νV : F} (hνW : νW ≠ 0) (hνV : νV ≠ 0)
    (hW : Even (finrank F (fixedSub x)) → 4 ≤ finrank F (fixedSub x) →
      IsInOrbitNu d.QW (fixedSub x) νW (adV d.QW Y.1) ∧
        IsInOrbitNu d.QW (fixedSub x) νW (adV d.QW Y'.1))
    (hV : Even (finrank F (fixedSub (d.incl x))) → 4 ≤ finrank F (fixedSub (d.incl x)) →
      IsInOrbitNu d.QV (fixedSub (d.incl x)) νV (adV d.QV Y.2) ∧
        IsInOrbitNu d.QV (fixedSub (d.incl x)) νV (adV d.QV Y'.2)) :
    ∃ γ ∈ grpCentralizer d.G ((d.diag x : d.G) : d.ambientˣ),
      ((γ : d.ambientˣ) : d.ambient) * Y * ((γ⁻¹ : d.ambientˣ) : d.ambient) = Y' := by
  obtain ⟨hY1, hY2, hn1, hn2, hm1, hm2⟩ := d.isRegularNil_diag_factors x hY
  obtain ⟨hY1', hY2', hn1', hn2', hm1', hm2'⟩ := d.isRegularNil_diag_factors x hY'
  have hcW := d.isCompl_fixedSub_W hx
  have hcV := d.isCompl_fixedSub_V hx
  have hg1 := (mem_lieCentralizer.mp hY1).1
  have hg2 := (mem_lieCentralizer.mp hY2).1
  have hg1' := (mem_lieCentralizer.mp hY1').1
  have hg2' := (mem_lieCentralizer.mp hY2').1
  obtain ⟨hA, -⟩ := finrank_lieCentralizer_fixed d.nondeg x hcW hY1
  obtain ⟨hA', -⟩ := finrank_lieCentralizer_fixed d.nondeg x hcW hY1'
  obtain ⟨hAV, -⟩ := finrank_lieCentralizer_fixed d.nondeg_QV (d.incl x) hcV hY2
  obtain ⟨hAV', -⟩ := finrank_lieCentralizer_fixed d.nondeg_QV (d.incl x) hcV hY2'
  obtain ⟨gW, hgW1, hgWB, hgWU⟩ := exists_isometry_conj_of_finrank_soCent_eq d.nondeg hcW hνW
    (bform_adV hg1) (bform_adV hg1') (isNilpotent_adV hg1 hn1) (isNilpotent_adV hg1' hn1') hA hA'
    (finrank_soCent_fixed_eq_of_forall_le d.nondeg x hcW hY1 hm1 hA)
    (finrank_soCent_fixed_eq_of_forall_le d.nondeg x hcW hY1' hm1' hA') hW
  obtain ⟨gV, hgV1, hgVB, hgVU⟩ := exists_isometry_conj_of_finrank_soCent_eq d.nondeg_QV hcV hνV
    (bform_adV hg2) (bform_adV hg2') (isNilpotent_adV hg2 hn2) (isNilpotent_adV hg2' hn2') hAV
    hAV' (finrank_soCent_fixed_eq_of_forall_le d.nondeg_QV (d.incl x) hcV hY2 hm2 hAV)
    (finrank_soCent_fixed_eq_of_forall_le d.nondeg_QV (d.incl x) hcV hY2' hm2' hAV') hV
  obtain ⟨γ₁, h₁⟩ := gspin_specP_surjective_SO d.QW d.nondeg gW.toLinearEquiv
    (fun v => gW.map_app v) hgW1
  obtain ⟨γ₂, h₂⟩ := gspin_specP_surjective_SO d.QV d.nondeg_QV gV.toLinearEquiv
    (fun v => gV.map_app v) hgV1
  have hc₁ := commute_of_specP_fix_orthogonal d.nondeg x hx.1 hcW gW hgW1 hgWB γ₁ h₁
  have hc₂ := commute_of_specP_fix_orthogonal d.nondeg_QV (d.incl x) (d.isSS_incl hx.1) hcV gV
    hgV1 hgVB γ₂ h₂
  set γ : d.G := d.pair (γ₁, γ₂)
  have hconj : ∀ Z : d.ambient, ((γ : d.ambientˣ) : d.ambient) * Z *
      (((γ : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
      (((γ₁ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Z.1 *
          (((γ₁ : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
        ((γ₂ : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * Z.2 *
          (((γ₂ : (CliffordAlgebra d.QV)ˣ)⁻¹ : (CliffordAlgebra d.QV)ˣ) :
            CliffordAlgebra d.QV)) := by
    intro Z
    have hi : (γ : d.ambientˣ)⁻¹ = ((d.pair (γ₁⁻¹, γ₂⁻¹) : d.G) : d.ambientˣ) := by
      rw [← Subgroup.coe_inv, ← map_inv]; rfl
    rw [hi]; rfl
  refine ⟨γ, ⟨γ.2, ?_⟩, ?_⟩
  · refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
    refine Units.ext (Prod.ext ?_ ?_)
    · exact congrArg Units.val hc₁.eq
    · exact congrArg Units.val hc₂.eq
  · rw [hconj]
    refine Prod.ext (conj_eq_of_specP_conj d.nondeg γ₁ (mem_soSub_of_isNilpotent hg1 hn1)
      (mem_soSub_of_isNilpotent hg1' hn1') fun v => ?_)
      (conj_eq_of_specP_conj d.nondeg_QV γ₂ (mem_soSub_of_isNilpotent hg2 hn2)
      (mem_soSub_of_isNilpotent hg2' hn2') fun v => ?_)
    · rw [h₁]
      exact isometry_conj_of_fix_orthogonal hcW gW hgWB hgWU (fun b hb => by
        rw [d.adV_fst_eq_zero_of_isNilpotent_diag hx hY1 hn1 b hb,
          d.adV_fst_eq_zero_of_isNilpotent_diag hx hY1' hn1' b hb]
        exact ⟨zero_mem _, rfl⟩) v
    · rw [h₂]
      exact isometry_conj_of_fix_orthogonal hcV gV hgVB hgVU (fun b hb => by
        rw [d.adV_snd_eq_zero_of_isNilpotent_diag hx hY2 hn2 b hb,
          d.adV_snd_eq_zero_of_isNilpotent_diag hx hY2' hn2' b hb]
        exact ⟨zero_mem _, rfl⟩) v

/-- **Regular nilpotent elements of `𝔤_x` lie in some `O_ν` on an even factor of dimension `≥ 4`**,
`x ∈ Γ(G,H)` (`exists_isInOrbitNu_of_finrank_soCent_eq` on `W'_x` and on `V'_x`). -/
theorem exists_isInOrbitNu_of_isRegularNil_diag {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {Y : d.ambient}
    (hY : IsRegularNil (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)) Y) :
    (Even (finrank F (fixedSub x)) → 4 ≤ finrank F (fixedSub x) →
      ∃ ν : F, ν ≠ 0 ∧ IsInOrbitNu d.QW (fixedSub x) ν (adV d.QW Y.1)) ∧
    (Even (finrank F (fixedSub (d.incl x))) → 4 ≤ finrank F (fixedSub (d.incl x)) →
      ∃ ν : F, ν ≠ 0 ∧ IsInOrbitNu d.QV (fixedSub (d.incl x)) ν (adV d.QV Y.2)) := by
  obtain ⟨hY1, hY2, hn1, hn2, hm1, hm2⟩ := d.isRegularNil_diag_factors x hY
  have hcW := d.isCompl_fixedSub_W hx
  have hcV := d.isCompl_fixedSub_V hx
  have hg1 := (mem_lieCentralizer.mp hY1).1
  have hg2 := (mem_lieCentralizer.mp hY2).1
  obtain ⟨hA, -⟩ := finrank_lieCentralizer_fixed d.nondeg x hcW hY1
  obtain ⟨hAV, -⟩ := finrank_lieCentralizer_fixed d.nondeg_QV (d.incl x) hcV hY2
  exact ⟨exists_isInOrbitNu_of_finrank_soCent_eq hcW (bform_adV hg1) (isNilpotent_adV hg1 hn1) hA
      (finrank_soCent_fixed_eq_of_forall_le d.nondeg x hcW hY1 hm1 hA),
    exists_isInOrbitNu_of_finrank_soCent_eq hcV (bform_adV hg2) (isNilpotent_adV hg2 hn2) hAV
      (finrank_soCent_fixed_eq_of_forall_le d.nondeg_QV (d.incl x) hcV hY2 hm2 hAV)⟩

/-- **Finitely many regular nilpotent orbits at `x ∈ Γ(G,H)`**: `Nil_reg(𝔤_x)` is finite for the
`G_x(F)`-action, `G = GSpin(W) × GSpin(V)`. The map sending an orbit to the square classes of a `ν`
with the orbit in `O_ν` on `W'_x` and on `V'_x` (when the factor is even of dimension `≥ 4`;
`exists_isInOrbitNu_of_isRegularNil_diag`) is injective (`exists_conj_of_isRegularNil_diag`,
`isInOrbitNu_mul_sq`), and `F^×/F^{×2}` is finite. -/
theorem finite_nilReg_diag_of_isGammaElt {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    (NilReg (grpCentralizer d.G ((d.diag x : d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient))).Finite := by
  classical
  set G' := grpCentralizer d.G ((d.diag x : d.G) : d.ambientˣ)
  set 𝔤' := lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)
  -- the square class of `ν`, `0` for `ν = 0`
  let cl : F → TauCeti.SquareClassGroup F := fun ν =>
    if h : ν ≠ 0 then TauCeti.squareClass (Units.mk0 ν h) else 0
  -- a choice of `ν` for each factor
  let νW : NilOrbit G' 𝔤' → F := fun O =>
    if h : ∃ ν : F, ν ≠ 0 ∧ IsInOrbitNu d.QW (fixedSub x) ν (adV d.QW (Quotient.out O).1.1)
    then h.choose else 1
  let νV : NilOrbit G' 𝔤' → F := fun O =>
    if h : ∃ ν : F, ν ≠ 0 ∧ IsInOrbitNu d.QV (fixedSub (d.incl x)) ν
      (adV d.QV (Quotient.out O).1.2) then h.choose else 1
  have hνW0 : ∀ O, νW O ≠ 0 := fun O => by
    simp only [νW]; split_ifs with h
    · exact h.choose_spec.1
    · exact one_ne_zero
  have hνV0 : ∀ O, νV O ≠ 0 := fun O => by
    simp only [νV]; split_ifs with h
    · exact h.choose_spec.1
    · exact one_ne_zero
  -- equal square classes: transfer `IsInOrbitNu` from `ν'` to `ν`
  have htrans : ∀ {V : Type} [AddCommGroup V] [Module F V] {Q : QuadraticForm F V}
      {U : Submodule F V} {N : V →ₗ[F] V} {ν ν' : F} (hν : ν ≠ 0) (hν' : ν' ≠ 0),
      cl ν = cl ν' → IsInOrbitNu Q U ν' N → IsInOrbitNu Q U ν N := by
    intro V _ _ Q U N ν ν' hν hν' hcl h
    simp only [cl, ne_eq, hν, hν', not_false_eq_true, dite_true] at hcl
    obtain ⟨t, ht⟩ := (TauCeti.squareClass_eq_iff_isSquare_mul _ _).1 hcl
    have ht' : ν * ν' = (t : F) * t := by
      have := congrArg (fun u : Fˣ => (u : F)) ht
      simpa using this
    have hc : (ν / t) ≠ 0 := div_ne_zero hν (Units.ne_zero t)
    have := isInOrbitNu_mul_sq hc h
    convert this using 1
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 (Units.ne_zero t))]
    linear_combination (-ν) * ht'
  have hmem : ∀ O ∈ NilReg G' 𝔤', IsRegularNil 𝔤' (Quotient.out O).1 := fun O hO => hO
  refine Set.Finite.of_finite_image (f := fun O => (cl (νW O), cl (νV O)))
    (Set.toFinite _) fun O hO O' hO' heq => ?_
  simp only [Prod.mk.injEq] at heq
  have hY := hmem O hO
  have hY' := hmem O' hO'
  obtain ⟨hgW, hgV⟩ := d.exists_isInOrbitNu_of_isRegularNil_diag hx hY
  obtain ⟨hgW', hgV'⟩ := d.exists_isInOrbitNu_of_isRegularNil_diag hx hY'
  obtain ⟨γ, hγ, hγY⟩ := d.exists_conj_of_isRegularNil_diag hx hY hY' (hνW0 O) (hνV0 O)
    (fun he h4 => by
      have h1 := hgW he h4
      have h2 := hgW' he h4
      have e1 : IsInOrbitNu d.QW (fixedSub x) (νW O) (adV d.QW (Quotient.out O).1.1) := by
        rw [show νW O = h1.choose from dite_eq_left_of_eq_true (eq_true h1)]; exact h1.choose_spec.2
      have e2 : IsInOrbitNu d.QW (fixedSub x) (νW O') (adV d.QW (Quotient.out O').1.1) := by
        rw [show νW O' = h2.choose from dite_eq_left_of_eq_true (eq_true h2)]; exact h2.choose_spec.2
      exact ⟨e1, htrans (hνW0 O) (hνW0 O') heq.1 e2⟩)
    (fun he h4 => by
      have h1 := hgV he h4
      have h2 := hgV' he h4
      have e1 : IsInOrbitNu d.QV (fixedSub (d.incl x)) (νV O) (adV d.QV (Quotient.out O).1.2) := by
        rw [show νV O = h1.choose from dite_eq_left_of_eq_true (eq_true h1)]; exact h1.choose_spec.2
      have e2 : IsInOrbitNu d.QV (fixedSub (d.incl x)) (νV O')
          (adV d.QV (Quotient.out O').1.2) := by
        rw [show νV O' = h2.choose from dite_eq_left_of_eq_true (eq_true h2)]; exact h2.choose_spec.2
      exact ⟨e1, htrans (hνV0 O) (hνV0 O') heq.2 e2⟩)
  rw [← Quotient.out_eq O, ← Quotient.out_eq O']
  exact Quotient.sound ⟨γ, hγ, hγY⟩

end GGPData

end GSpinGGP
