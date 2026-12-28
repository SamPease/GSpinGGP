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

omit [Invertible (2 : K)] in
/-- A nilpotent endomorphism that preserves `A ≤ B` with `dim B = dim A + 1` maps `B` into `A`. -/
private theorem apply_mem_of_isNilpotent {N : Module.End K V} (hN : IsNilpotent N)
    {A B : Submodule K V} (hAB : A ≤ B) (hdim : finrank K B = finrank K A + 1)
    (hA : ∀ v ∈ A, N v ∈ A) (hB : ∀ v ∈ B, N v ∈ B) {v : V} (hv : v ∈ B) : N v ∈ A := by
  -- `N` acts on the line `B / A` by a nilpotent endomorphism with characteristic polynomial `X`
  have hA' : A.submoduleOf B ≤ (A.submoduleOf B).comap (N.restrict hB) := fun x hx => hA _ hx
  have hq := Module.End.IsNilpotent.mapQ hA' (Module.End.isNilpotent.restrict hB hN)
  have h1 : finrank K (↥B ⧸ A.submoduleOf B) = 1 := by
    have := (A.submoduleOf B).finrank_quotient_add_finrank
    rw [(Submodule.submoduleOfEquivOfLe hAB).finrank_eq] at this
    omega
  have h2 := LinearMap.aeval_self_charpoly ((A.submoduleOf B).mapQ _ (N.restrict hB) hA')
  rw [IsNilpotent.charpoly_eq_X_pow_finrank hq, h1, pow_one, Polynomial.aeval_X] at h2
  have h3 : (A.submoduleOf B).mkQ (N.restrict hB ⟨v, hv⟩) = 0 :=
    LinearMap.congr_fun h2 ((A.submoduleOf B).mkQ ⟨v, hv⟩)
  exact (Submodule.Quotient.mk_eq_zero (A.submoduleOf B)).1 h3

/-- A unipotent element of a minimal parabolic subgroup acts trivially on `Z_lenᗮ / Z_len`, which
is anisotropic. -/
private theorem specP_sub_mem_top {F₀ : IsotropicFlag Q} (h₀ : F₀.IsFull) {g : GSpin Q}
    (hg : g ∈ flagStab F₀) (hN : IsNilpotent ((specP Q g : Module.End K V) - 1)) {v : V}
    (hv : v ∈ (bform Q).orthogonal F₀.top) : specP Q g v - v ∈ F₀.top := by
  set N : Module.End K V := (specP Q g : Module.End K V) - 1
  have hNO : ∀ x ∈ (bform Q).orthogonal F₀.top, N x ∈ (bform Q).orthogonal F₀.top := fun x hx =>
    Submodule.sub_mem _ (flagStab_mapsTo_orthogonal hg hx) hx
  -- `N w ∈ Z_len` for `w = N y` implies `w ∈ Z_len`
  have key : ∀ y ∈ (bform Q).orthogonal F₀.top, N (N y) ∈ F₀.top → N y ∈ F₀.top := fun y hy hk => by
    refine h₀.mem_top (hNO y hy) ?_
    have h1 := bform_specP (Q := Q) g y (N y)
    rw [show specP Q g y = y + N y from (add_sub_cancel _ _).symm,
      show specP Q g (N y) = N y + N (N y) from (add_sub_cancel _ _).symm] at h1
    have hyz : bform Q y (N (N y)) = 0 := by rw [bform_comm]; exact hy _ hk
    have hwz : bform Q (N y) (N (N y)) = 0 := by rw [bform_comm]; exact hNO y hy _ hk
    simp only [map_add, LinearMap.add_apply, hyz, hwz, add_zero] at h1
    have h2 : bform Q (N y) (N y) = 0 := by simpa using h1
    rwa [bform, QuadraticMap.associated_eq_self_apply] at h2
  have descend : ∀ n : ℕ, ∀ y ∈ (bform Q).orthogonal F₀.top, (N ^ (n + 1)) y ∈ F₀.top →
      N y ∈ F₀.top := fun n => by
    induction n with
    | zero => exact fun y _ h => by simpa using h
    | succ n ih => exact fun y hy h => key y hy (ih _ (hNO y hy) (by
        rwa [pow_succ, mul_apply_eq_comp] at h))
  obtain ⟨n, hn⟩ := hN
  exact descend n v hv (by rw [pow_succ, hn, zero_mul]; exact F₀.top.zero_mem)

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
