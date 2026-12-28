/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.FlagRefinement
import GSpinGGP.GGP.LieRegular

/-!
# Unipotent elements of a minimal parabolic subgroup

For a full isotropic flag `F₀` the quotients of consecutive members are lines and `Z_lenᗮ / Z_len`
is anisotropic. Hence a unipotent element of the minimal parabolic subgroup `P_{F₀}` lies in its
unipotent radical `N_{F₀}` (`mem_flagUnip_of_isFull`), and `N_F ⊆ N_{F₀}` whenever
`P_{F₀} ⊆ P_F` (`flagUnip_le_flagUnip_of_isFull`): the standard inclusion of unipotent radicals.
-/

open Module

namespace GSpinGGP

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V}

/-- For a full isotropic flag, every isotropic vector of `Z_lenᗮ` lies in `Z_len`. -/
theorem IsotropicFlag.IsFull.mem_top {F₀ : IsotropicFlag Q} (h₀ : F₀.IsFull) {x : V}
    (hx : x ∈ (bform Q).orthogonal F₀.top) (hQx : Q x = 0) : x ∈ F₀.top := by
  have hiso : IsTotallyIsotropic Q (F₀.top ⊔ Submodule.span K {x}) := by
    intro u hu
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hzx : bform Q z x = 0 := hx z hz
    rw [QuadraticMap.map_add (⇑Q), F₀.isotropic _ z hz, QuadraticMap.map_smul, hQx, smul_zero,
      zero_add, zero_add, QuadraticMap.polar_smul_right, polar_eq_two_mul_bform, hzx, mul_zero,
      smul_zero]
  have hdim : finrank K F₀.top = wittIndex Q := by
    rw [IsotropicFlag.top, h₀.2, Fin.val_last, h₀.1]
  have heq := Submodule.eq_of_le_of_finrank_le (le_sup_left : F₀.top ≤ _)
    ((le_csSup (wittIndex_bdd Q) ⟨_, hiso, rfl⟩).trans_eq hdim.symm)
  rw [heq]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

omit [Invertible (2 : K)] in
/-- A nilpotent endomorphism that preserves `A ≤ B` with `dim B = dim A + 1` maps `B` into `A`. -/
private theorem apply_mem_of_isNilpotent {N : Module.End K V} (hN : IsNilpotent N)
    {A B : Submodule K V} (hAB : A ≤ B) (hdim : finrank K B = finrank K A + 1)
    (hA : ∀ v ∈ A, N v ∈ A) (hB : ∀ v ∈ B, N v ∈ B) {v : V} (hv : v ∈ B) : N v ∈ A := by
  by_contra hNv
  have hvA : v ∉ A := fun h => hNv (hA v h)
  -- `B = A + K v`
  have hsup : A ⊔ Submodule.span K {v} = B := by
    refine Submodule.eq_of_le_of_finrank_le
      (sup_le hAB ((Submodule.span_singleton_le_iff_mem _ _).2 hv)) ?_
    rw [hdim]
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun h => hvA (by
      rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  obtain ⟨a, ha, y, hy, hay⟩ := Submodule.mem_sup.1 (hsup.symm ▸ hB v hv)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hc : c ≠ 0 := fun h => hNv (by rw [← hay, h, zero_smul, add_zero]; exact ha)
  -- `N^k v ≡ c^k v` modulo `A`
  have hpow : ∀ k : ℕ, (N ^ k) v - c ^ k • v ∈ A := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (N ^ (k + 1)) v - c ^ (k + 1) • v =
          N ((N ^ k) v - c ^ k • v) + c ^ k • a := by
        rw [pow_succ', mul_apply_eq_comp, map_sub, map_smul, ← hay, smul_add, smul_smul,
          ← pow_succ]
        abel
      rw [e]
      exact A.add_mem (hA _ ih) (A.smul_mem _ ha)
  obtain ⟨k, hk⟩ := hN
  have h := hpow k
  rw [hk, LinearMap.zero_apply, zero_sub, neg_mem_iff] at h
  exact hvA ((A.smul_mem_iff (pow_ne_zero k hc)).1 h)

/-- A unipotent element of a minimal parabolic subgroup acts trivially on `Z_lenᗮ / Z_len`, which
is anisotropic. -/
private theorem specP_sub_mem_top {F₀ : IsotropicFlag Q} (h₀ : F₀.IsFull) {g : GSpin Q}
    (hg : g ∈ flagStab F₀) (hN : IsNilpotent ((specP Q g : Module.End K V) - 1)) {v : V}
    (hv : v ∈ (bform Q).orthogonal F₀.top) : specP Q g v - v ∈ F₀.top := by
  classical
  set N : Module.End K V := (specP Q g : Module.End K V) - 1
  have hNa : ∀ x, N x = specP Q g x - x := fun x => rfl
  have hO : ∀ k : ℕ, (N ^ k) v ∈ (bform Q).orthogonal F₀.top := by
    intro k
    induction k with
    | zero => exact hv
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, hNa]
      exact Submodule.sub_mem _ (flagStab_mapsTo_orthogonal hg ih) ih
  -- descending induction: `N^{k+2} v ∈ Z_len` implies `N^{k+1} v ∈ Z_len`
  have hstep : ∀ k : ℕ, (N ^ (k + 2)) v ∈ F₀.top → (N ^ (k + 1)) v ∈ F₀.top := by
    intro k hk
    refine h₀.mem_top (hO _) ?_
    set y := (N ^ k) v
    set w := (N ^ (k + 1)) v
    have hw : specP Q g y = y + w := by
      change _ = y + (N ^ (k + 1)) v
      rw [pow_succ', mul_apply_eq_comp, hNa]
      abel
    have hz : specP Q g w = w + (N ^ (k + 2)) v := by
      rw [pow_succ' N (k + 1), mul_apply_eq_comp, hNa]
      abel
    have h1 := bform_specP (Q := Q) g y w
    have hyz : bform Q y ((N ^ (k + 2)) v) = 0 := by
      rw [bform_comm]; exact hO k _ hk
    have hwz : bform Q w ((N ^ (k + 2)) v) = 0 := by
      rw [bform_comm]; exact hO (k + 1) _ hk
    rw [hw, hz] at h1
    simp only [map_add, LinearMap.add_apply, hyz, hwz, add_zero] at h1
    have h2 : bform Q w w = 0 := by simpa using h1
    rwa [bform, QuadraticMap.associated_eq_self_apply] at h2
  obtain ⟨n, hn⟩ := hN
  have hdesc : ∀ j k : ℕ, (N ^ (k + 1 + j)) v ∈ F₀.top → (N ^ (k + 1)) v ∈ F₀.top := by
    intro j
    induction j with
    | zero => exact fun k h => h
    | succ j ih => exact fun k h => ih k (by
        have := hstep (k + j) (by rwa [show k + j + 2 = k + 1 + (j + 1) by omega])
        rwa [show k + 1 + j = k + j + 1 by omega])
  have := hdesc n 0 (by rw [pow_add, hn, mul_zero]; exact F₀.top.zero_mem)
  simpa [hNa] using this

/-- **A unipotent element of a minimal parabolic subgroup lies in the unipotent radical**: for a
full isotropic flag `F₀`, an element `g` of `P_{F₀}` with `g - 1` nilpotent lies in `N_{F₀}`. -/
theorem mem_flagUnip_of_isFull {F₀ : IsotropicFlag Q} (h₀ : F₀.IsFull) {g : GSpin Q}
    (hg : g ∈ flagStab F₀)
    (hn : IsNilpotent (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1)) :
    g ∈ flagUnip F₀ := by
  have hN := isNilpotent_specP_sub_one g hn
  refine ⟨hg, fun i v hv => ?_, fun v hv => specP_sub_mem_top h₀ hg hN hv, hn⟩
  exact apply_mem_of_isNilpotent hN (F₀.strictMono.monotone i.castSucc_lt_succ.le)
    (by rw [h₀.2, h₀.2]; simp)
    (fun v hv => Submodule.sub_mem _ (flagStab_mapsTo hg _ hv) hv)
    (fun v hv => Submodule.sub_mem _ (flagStab_mapsTo hg _ hv) hv) hv

/-- **Inclusion of unipotent radicals**: if `P_{F₀} ⊆ P_F` with `F₀` full, then `N_F ⊆ N_{F₀}`. -/
theorem flagUnip_le_flagUnip_of_isFull (hQ : IsNondeg Q) {F₀ F : IsotropicFlag Q}
    (h₀ : F₀.IsFull) (hsub : flagStab F₀ ≤ flagStab F) {τ : K} (hτ : τ ≠ 0)
    (hτ_inj : Function.Injective fun a : ℤ => τ ^ a) : flagUnip F ≤ flagUnip F₀ := by
  obtain ⟨F₀', -, hstab, href⟩ := exists_isFull_flagStab_eq_sub_mem hQ h₀ hsub hτ hτ_inj
  exact fun u hu => mem_flagUnip_of_isFull h₀
    (hstab ▸ flagUnip_le_flagStab_of_sub_mem href hu) hu.2.2.2

end GSpinGGP
