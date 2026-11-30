/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.W1KappaLattice
import GSpinGGP.TraceFormula.WeakCartan
import GSpinGGP.TraceFormula.LuoJLie
import GSpinGGP.GGP.SpecialStabSO

/-!
# The decomposition `G(F) = U(F) A(F) G₀(F) K` of Waldspurger 2010, §7.2

W1 §7.2 (Compositio p. 1212–1213): "Le groupe `K` est en bonne position relativement à `M`" and
"On peut écrire `g = u a g₀ k`".  Here `K` is the stabilizer of the special lattice
`R = R₀ ⊕ R_Z` and `P = M U`, `M = A G₀`, the parabolic subgroup of the flag
`F z_r ⊂ ⋯ ⊂ F z_r ⊕ ⋯ ⊕ F z_1`.

* `GGPData.exists_decomp_of_adapted`: for a special lattice `S` of `V` whose first `r` isotropic
  vectors are proportional to `z_r, …, z_1`, every `y ∈ SO(V)` is `P(n) a(τ) (m ⊕ 1) P(k)` with
  `n ∈ N`, `m ∈ SO(V₀)` and `P(k)` stabilizing `S.R`: `S.flag` begins with the flag of the `z_i`,
  so `GGPData.exists_flagStab_latticeStab_SO` (from `tits_iwasawa_specialStab`) and the Levi
  decomposition `GGPData.exists_levi_SO` apply with the same `K`.
-/

noncomputable section

open Module

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **The flag of an adapted special lattice begins with `⟨z_r⟩ ⊂ ⋯ ⊂ ⟨z_r, …, z_1⟩`**, so its
stabilizer lies in that of `d.flag`. -/
theorem flagStab_le_of_adapted (S : SpecialLattice d.QV) (hn : d.r ≤ S.n)
    (hv : ∀ k : Fin S.n, (k : ℕ) < d.r → ∃ c : F, c ≠ 0 ∧ S.v k = c • d.zV ((d.r : ℤ) - k)) :
    flagStab (S.flag d.nondeg_QV) ≤ flagStab d.flag := by
  intro p hp i
  have hir : (i : ℕ) ≤ d.r := Nat.lt_succ_iff.1 i.2
  have hi : (i : ℕ) < (S.flag d.nondeg_QV).len + 1 := by
    change (i : ℕ) < S.n + 1; omega
  have e : d.flag.sub i = (S.flag d.nondeg_QV).sub ⟨i, hi⟩ := by
    rw [SpecialLattice.flag_sub]
    change Submodule.span F (Set.range fun j : Fin (i : ℕ) => d.zV ((d.r : ℤ) - (j : ℕ))) = _
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩
      have hj : (j : ℕ) < S.n := by omega
      obtain ⟨c, hc, hvc⟩ := hv ⟨j, hj⟩ (by simp; omega)
      have : d.zV ((d.r : ℤ) - (j : ℕ)) = c⁻¹ • S.basis (Sum.inl (Sum.inl ⟨j, hj⟩)) := by
        rw [SpecialLattice.basis_apply]
        change _ = c⁻¹ • S.v ⟨j, hj⟩
        rw [hvc, smul_smul, inv_mul_cancel₀ hc, one_smul]
      simp only [SetLike.mem_coe]
      rw [this]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
      change (S.n : ℤ) + 1 - (i : ℕ) ≤ (S.n : ℤ) - (j : ℕ)
      omega
    · rintro _ ⟨j, hj, rfl⟩
      change (S.n : ℤ) + 1 - (i : ℕ) ≤ S.wt j at hj
      rcases j with (k | k) | l
      · change (S.n : ℤ) + 1 - (i : ℕ) ≤ (S.n : ℤ) - (k : ℕ) at hj
        obtain ⟨c, -, hvc⟩ := hv k (by omega)
        rw [SpecialLattice.basis_apply]
        change S.v k ∈ _
        rw [hvc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩)
      · change (S.n : ℤ) + 1 - (i : ℕ) ≤ -((S.n : ℤ) - (k : ℕ)) at hj
        omega
      · change (S.n : ℤ) + 1 - (i : ℕ) ≤ 0 at hj
        omega
  rw [e]
  exact hp _

/-- **`G(F) = U(F) A(F) G₀(F) K` in `SO(V)`** for `K` the stabilizer of an adapted special
lattice. -/
theorem exists_decomp_of_adapted (S : SpecialLattice d.QV) (hn : d.r ≤ S.n)
    (hv : ∀ k : Fin S.n, (k : ℕ) < d.r → ∃ c : F, c ≠ 0 ∧ S.v k = c • d.zV ((d.r : ℤ) - k))
    (y : d.V ≃ₗ[F] d.V) (hy : y ∈ SOGrp d.QV) :
    ∃ nn ∈ d.N, ∃ (τ : Fin d.r → Fˣ) (m : d.V0 ≃ₗ[F] d.V0), m ∈ SOGrp d.Q0 ∧
      ∃ k ∈ latticeStab d.QV S.R,
        y = specP d.QV nn * (d.torusZ τ * d.extV0 m) * specP d.QV k := by
  obtain ⟨p, hp, k, hk, rfl⟩ := d.exists_flagStab_latticeStab_SO S y hy
  obtain ⟨nn, hnn, τ, m, hm, he⟩ := d.exists_levi_SO (d.flagStab_le_of_adapted S hn hv hp)
  exact ⟨nn, hnn, τ, m, hm, k, hk, by rw [he]⟩

end GGPData

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## A general spin datum with the same orthogonal data -/

/-- The datum `(W, r, ν = q(z₀))` as a `GGPData`: its `V` is isometric to `L.V` with `z_i ↦ z_i`
(`LuoDatum.toGGPIso`). -/
def toGGP : GGPData F := ⟨L.m, L.QW, L.nondeg, L.r, Units.mk0 L.nu0 L.aniso⟩

/-- The basis `(z_{−r}, …, z_r)` of `D ⊕ Z`. -/
def zBasis : Basis (Fin (2 * L.r + 1)) F L.Zs :=
  basisOfLinearIndependentOfCardEqFinrank L.linearIndependent_z (by simp)

theorem zBasis_apply (k : Fin (2 * L.r + 1)) : L.zBasis k = L.z (L.zIdx k) := by
  simp [zBasis]

/-- `D ⊕ Z → D' ⊕ Z'`, `z_i ↦ z'_i`, for the Luo datum of `L.toGGP`. -/
def zEquiv : L.Zs ≃ₗ[F] L.toGGP.luoOf.Zs := L.zBasis.equiv L.toGGP.luoOf.zBasis (Equiv.refl _)

theorem zEquiv_z {i : ℤ} (hi : |i| ≤ L.r) : L.zEquiv (L.z i) = L.toGGP.luoOf.z i := by
  have hk : (((i + L.r).toNat : ℕ) : ℤ) - L.r = i := by
    have := abs_le.1 hi; omega
  have hkl : (i + L.r).toNat < 2 * L.r + 1 := by have := abs_le.1 hi; omega
  set k : Fin (2 * L.r + 1) := ⟨(i + L.r).toNat, hkl⟩
  have hz : L.z i = L.zBasis k := by rw [zBasis_apply]; congr 1; exact hk.symm
  have hz' : L.toGGP.luoOf.z i = L.toGGP.luoOf.zBasis k := by
    refine Eq.trans ?_ (zBasis_apply L.toGGP.luoOf k).symm
    congr 1; exact hk.symm
  rw [hz, hz', zEquiv]
  exact L.zBasis.equiv_apply k L.toGGP.luoOf.zBasis (Equiv.refl _)

theorem luoOf_nu0_toGGP : L.toGGP.luoOf.nu0 = L.nu0 := by
  rw [GGPData.luoOf_nu0]; rfl

theorem zEquiv_zBasis (k : Fin (2 * L.r + 1)) :
    L.zEquiv (L.zBasis k) = L.toGGP.luoOf.zBasis k :=
  L.zBasis.equiv_apply k L.toGGP.luoOf.zBasis (Equiv.refl _)

theorem QZ_zEquiv (x : L.Zs) : L.toGGP.luoOf.QZ (L.zEquiv x) = L.QZ x := by
  rw [← L.zBasis.sum_repr x, map_sum]
  simp only [map_smul, zEquiv_zBasis]
  refine (quadForm_sum_eq_of_polar_eq (fun a b => ?_) _).symm
  have ha : L.toGGP.luoOf.zBasis a = L.toGGP.luoOf.z (L.zIdx a) := zBasis_apply L.toGGP.luoOf a
  have hb : L.toGGP.luoOf.zBasis b = L.toGGP.luoOf.z (L.zIdx b) := zBasis_apply L.toGGP.luoOf b
  rw [ha, hb, zBasis_apply, zBasis_apply, polar_eq_two_mul_bform, polar_eq_two_mul_bform,
    L.gram _ _ (L.abs_zIdx_le a) (L.abs_zIdx_le b),
    L.toGGP.luoOf.gram _ _ (L.abs_zIdx_le a) (L.abs_zIdx_le b)]
  have h0 : L.toGGP.luoOf.QZ (L.toGGP.luoOf.z 0) = L.QZ (L.z 0) := L.luoOf_nu0_toGGP
  rw [h0]

/-- **The isometry `L.V ≃ V'`**: the identity on `W` and `z_i ↦ z'_i`. -/
def toGGPIso : L.QV.IsometryEquiv L.toGGP.QV where
  toLinearEquiv := (LinearEquiv.refl F L.W).prodCongr L.zEquiv
  map_app' v := by
    change L.QW v.1 + L.toGGP.luoOf.QZ (L.zEquiv v.2) = L.QW v.1 + L.QZ v.2
    rw [QZ_zEquiv]

theorem toGGPIso_apply (v : L.V) : L.toGGPIso v = (v.1, L.zEquiv v.2) := rfl

theorem toGGPIso_zV {i : ℤ} (hi : |i| ≤ L.r) :
    L.toGGPIso (L.zV i) = L.toGGP.luoOf.zV i := by
  rw [toGGPIso_apply]
  exact Prod.ext rfl (L.zEquiv_z hi)

end LuoDatum

end GSpinGGP
