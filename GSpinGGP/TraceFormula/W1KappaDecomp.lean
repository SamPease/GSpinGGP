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

/-! ## Pulling back from `L.toGGP` -/

/-- `φ⁻¹ e φ` as a unit of `End(L.V)`, `φ = L.toGGPIso`. -/
def pullU (e : L.toGGP.V ≃ₗ[F] L.toGGP.V) : L.EndVˣ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    (L.toGGPIso.toLinearEquiv.trans (e.trans L.toGGPIso.toLinearEquiv.symm))

theorem pullU_apply (e : L.toGGP.V ≃ₗ[F] L.toGGP.V) (v : L.V) :
    L.asV (L.pullU e : L.EndV) v = L.toGGPIso.symm (e (L.toGGPIso v)) := rfl

theorem pullU_mul (e₁ e₂ : L.toGGP.V ≃ₗ[F] L.toGGP.V) :
    L.pullU (e₁ * e₂) = L.pullU e₁ * L.pullU e₂ :=
  Units.ext (LinearMap.ext fun v => by
    change L.toGGPIso.symm (e₁ (e₂ (L.toGGPIso v))) =
      L.toGGPIso.symm (e₁ (L.toGGPIso (L.toGGPIso.symm (e₂ (L.toGGPIso v)))))
    rw [QuadraticMap.IsometryEquiv.apply_symm_apply])

/-- `φ g φ⁻¹` for `g ∈ GL(L.V)`. -/
def pushE (g : L.EndVˣ) : L.toGGP.V ≃ₗ[F] L.toGGP.V :=
  L.toGGPIso.toLinearEquiv.symm.trans
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv F L.V g).trans L.toGGPIso.toLinearEquiv)

theorem pullU_pushE (g : L.EndVˣ) : L.pullU (L.pushE g) = g :=
  Units.ext (LinearMap.ext fun v => by
    change L.toGGPIso.symm (L.toGGPIso (L.asV (g : L.EndV) (L.toGGPIso.symm (L.toGGPIso v)))) = _
    rw [QuadraticMap.IsometryEquiv.symm_apply_apply, QuadraticMap.IsometryEquiv.symm_apply_apply]
    rfl)

theorem pushE_mem_SOGrp {g : L.EndVˣ} (hg : g ∈ L.SOV) : L.pushE g ∈ SOGrp L.toGGP.QV := by
  refine ⟨fun v => ?_, ?_⟩
  · change L.toGGP.QV (L.toGGPIso (L.asV (g : L.EndV) (L.toGGPIso.symm v))) = _
    rw [L.toGGPIso.map_app]
    exact (hg.1 _).trans (L.toGGPIso.symm.map_app v)
  · have := LinearMap.det_conj (g : L.EndV) L.toGGPIso.toLinearEquiv
    exact this.trans hg.2

theorem pullU_mem_SOV {e : L.toGGP.V ≃ₗ[F] L.toGGP.V} (he : e ∈ SOGrp L.toGGP.QV) :
    L.pullU e ∈ L.SOV := by
  refine ⟨fun v => ?_, ?_⟩
  · change L.QV (L.toGGPIso.symm (e (L.toGGPIso v))) = L.QV v
    rw [L.toGGPIso.symm.map_app, he.1, L.toGGPIso.map_app]
  · have := LinearMap.det_conj (e : L.toGGP.V →ₗ[F] L.toGGP.V) L.toGGPIso.toLinearEquiv.symm
    exact this.trans he.2

theorem pullU_eq_self_of {e : L.toGGP.V ≃ₗ[F] L.toGGP.V} {v : L.V}
    (h : e (L.toGGPIso v) = L.toGGPIso v) : L.asV (L.pullU e : L.EndV) v = v := by
  rw [pullU_apply, h, QuadraticMap.IsometryEquiv.symm_apply_apply]

/-- `φ` carries Luo's flag of `L` to that of `L.toGGP`. -/
theorem map_flagSub {k : ℕ} (hk : k ≤ L.r) :
    (L.flagSub k).map (L.toGGPIso.toLinearEquiv : L.V →ₗ[F] L.toGGP.V) =
      L.toGGP.luoOf.flagSub k := by
  rw [flagSub, flagSub, Submodule.map_span, ← Set.range_comp]
  have : ((L.toGGPIso.toLinearEquiv : L.V →ₗ[F] L.toGGP.V) ∘
      fun j : Fin k => L.zV ((L.r : ℤ) - (j : ℕ))) =
      fun j : Fin k => L.toGGP.luoOf.zV ((L.toGGP.luoOf.r : ℤ) - (j : ℕ)) := by
    funext j
    exact L.toGGPIso_zV (by rw [abs_of_nonneg (by omega)]; omega)
  rw [this]
  rfl

theorem mem_flagSub_iff {k : ℕ} (hk : k ≤ L.r) (v : L.V) :
    L.toGGPIso v ∈ L.toGGP.luoOf.flagSub k ↔ v ∈ L.flagSub k := by
  rw [← L.map_flagSub hk]
  constructor
  · intro h
    obtain ⟨y, hy, hyv⟩ := Submodule.mem_map.1 h
    have : y = v := L.toGGPIso.toLinearEquiv.injective hyv
    rwa [← this]
  · intro h
    exact Submodule.mem_map_of_mem h

theorem bform_toGGPIso (x y : L.V) :
    bform L.toGGP.QV (L.toGGPIso x) (L.toGGPIso y) = bform L.QV x y :=
  bform_isometry L.toGGPIso.toIsometry x y

theorem mem_orthogonal_iff (v : L.V) :
    L.toGGPIso v ∈ (bform L.toGGP.QV).orthogonal (L.toGGP.luoOf.flagSub L.r) ↔
      v ∈ (bform L.QV).orthogonal (L.flagSub L.r) := by
  simp only [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h y hy
    rw [← bform_toGGPIso]
    exact h _ ((L.mem_flagSub_iff le_rfl y).2 hy)
  · intro h y hy
    have := h (L.toGGPIso.symm y) ((L.mem_flagSub_iff le_rfl _).1
      (by rwa [QuadraticMap.IsometryEquiv.apply_symm_apply]))
    rwa [← bform_toGGPIso, QuadraticMap.IsometryEquiv.apply_symm_apply] at this

/-- **`N` pulls back to `N`.** -/
theorem pullU_mem_Nset {e : L.toGGP.V ≃ₗ[F] L.toGGP.V} (he : e ∈ SOGrp L.toGGP.QV)
    (h1 : ∀ k : ℕ, k < L.r → ∀ v : L.toGGP.V, v ∈ L.toGGP.luoOf.flagSub (k + 1) →
      e v - v ∈ L.toGGP.luoOf.flagSub k)
    (h2 : ∀ v : L.toGGP.V, v ∈ (bform L.toGGP.QV).orthogonal (L.toGGP.luoOf.flagSub L.r) →
      e v - v ∈ L.toGGP.luoOf.flagSub L.r) :
    L.pullU e ∈ L.Nset := by
  refine ⟨L.pullU_mem_SOV he, fun k hk v hv => ?_, fun v hv => ?_⟩
  · have := h1 k hk _ ((L.mem_flagSub_iff hk v).2 hv)
    rw [← L.mem_flagSub_iff hk.le]
    change L.toGGPIso (L.toGGPIso.symm (e (L.toGGPIso v)) - v) ∈ _
    rwa [map_sub, QuadraticMap.IsometryEquiv.apply_symm_apply]
  · have := h2 _ ((L.mem_orthogonal_iff v).2 hv)
    rw [← L.mem_flagSub_iff le_rfl]
    change L.toGGPIso (L.toGGPIso.symm (e (L.toGGPIso v)) - v) ∈ _
    rwa [map_sub, QuadraticMap.IsometryEquiv.apply_symm_apply]

theorem toGGPIso_symm_smul (c : F) (x : L.V) :
    L.toGGPIso.symm (c • L.toGGPIso x) = c • x := by
  rw [← map_smul, QuadraticMap.IsometryEquiv.symm_apply_apply]

/-- **`A(F)` pulls back to `A(F)`: `a(τ)` fixes `V₀`.** -/
theorem pullU_torusZ_V0 (τ : Fin L.toGGP.r → Fˣ) {v : L.V} (hv : v ∈ L.V0sub) :
    L.asV (L.pullU (L.toGGP.torusZ τ) : L.EndV) v = v := by
  refine L.pullU_eq_self_of ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (Submodule.mem_prod.1 hv).2
  have e : L.toGGPIso v = L.toGGP.iota0 (v.1, fun _ => c * L.toGGP.luoScale 0) := by
    rw [toGGPIso_apply, GGPData.iota0_apply, ← hc, map_smul]
    refine Prod.ext rfl ?_
    have h0 : L.zEquiv (L.z 0) = L.toGGP.luoOf.z 0 := L.zEquiv_z (by simp)
    rw [h0]
    change c • L.toGGP.luoZ 0 = _
    rw [GGPData.luoZ, smul_smul]
  rw [e]
  exact L.toGGP.torusZ_iota0 τ _

/-- **`A(F)` pulls back to `A(F)`: `a(τ)` has eigenvectors the `z_i`.** -/
theorem pullU_torusZ_zV (τ : Fin L.toGGP.r → Fˣ) {i : ℤ} (hi : |i| ≤ L.r) :
    ∃ t : F, L.asV (L.pullU (L.toGGP.torusZ τ) : L.EndV) (L.zV i) = t • L.zV i := by
  obtain ⟨c, hc⟩ : ∃ c : F, L.toGGP.torusZ τ (L.toGGP.zV i) = c • L.toGGP.zV i :=
    ⟨_, L.toGGP.torusZ_zV τ hi⟩
  refine ⟨c, ?_⟩
  rw [pullU_apply, L.toGGPIso_zV hi, GGPData.luoOf_zV, map_smul, hc, smul_comm,
    ← GGPData.luoOf_zV, ← L.toGGPIso_zV hi, toGGPIso_symm_smul]

/-- **`G₀(F)` pulls back to `G₀(F)`: `m ⊕ 1` fixes `Z`.** -/
theorem pullU_extV0_Zsub (m : L.toGGP.V0 ≃ₗ[F] L.toGGP.V0) {v : L.V} (hv : v ∈ L.Zsub) :
    L.asV (L.pullU (L.toGGP.extV0 m) : L.EndV) v = v := by
  refine L.pullU_eq_self_of ?_
  have h1 : v.1 = 0 := fst_eq_zero_of_mem_Zsub hv
  have h2 : v.2 ∈ Submodule.span F (L.z '' {i : ℤ | 1 ≤ |i| ∧ |i| ≤ L.r}) :=
    (Submodule.mem_prod.1 hv).2
  have hlt : L.r < 2 * L.toGGP.luoOf.r + 1 := by change L.r < 2 * L.r + 1; omega
  have hr : ∀ x ∈ Submodule.span F (L.z '' {i : ℤ | 1 ≤ |i| ∧ |i| ≤ L.r}),
      L.zEquiv x ⟨L.r, hlt⟩ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hx
      have hi0 : i ≠ 0 := abs_pos.1 (by omega)
      rw [L.zEquiv_z hi2]
      change L.toGGP.luoScale i * (if (((L.r : ℕ) : ℤ) - (L.r : ℤ)) = i then 1 else 0) = 0
      simp [Ne.symm hi0]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, Pi.add_apply, hx, hy, add_zero]
    | smul a x _ hx =>
      rw [map_smul, Pi.smul_apply, hx, smul_zero]
  have hpi : L.toGGP.pi0 (L.toGGPIso v) = 0 := by
    refine Prod.ext h1 ?_
    change L.zEquiv v.2 ⟨L.r, hlt⟩ • zvec 0 0 = (0 : Fin (2 * 0 + 1) → F)
    rw [hr _ h2, zero_smul]
  rw [GGPData.extV0_apply, hpi, map_zero, sub_zero, map_zero, add_zero]

/-- **`K` pulls back to `K`.** -/
theorem pullU_specP_mem_stabK {k : GSpin L.toGGP.QV} {R : Set L.V}
    (hk : k ∈ latticeStab L.toGGP.QV (L.toGGPIso '' R)) :
    L.pullU (specP L.toGGP.QV k) ∈ L.stabK R := by
  have hSO : specP L.toGGP.QV k ∈ SOGrp L.toGGP.QV := by
    rw [← range_specP_eq_SOGrp L.toGGP.nondeg_QV]; exact ⟨k, rfl⟩
  have hmaps : ∀ k' : GSpin L.toGGP.QV, Set.MapsTo (specP L.toGGP.QV k') (L.toGGPIso '' R)
      (L.toGGPIso '' R) → ∀ v ∈ R, L.toGGPIso.symm (specP L.toGGP.QV k' (L.toGGPIso v)) ∈ R := by
    intro k' hk' v hv
    obtain ⟨w, hw, hwv⟩ := hk' ⟨v, hv, rfl⟩
    rw [← hwv, QuadraticMap.IsometryEquiv.symm_apply_apply]
    exact hw
  refine ⟨L.pullU_mem_SOV hSO, Set.Subset.antisymm ?_ fun x hx => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hmaps k hk.1 v hv
  · refine ⟨_, hmaps k⁻¹ hk.2 x hx, ?_⟩
    change L.toGGPIso.symm (specP L.toGGP.QV k (L.toGGPIso (L.toGGPIso.symm
      (specP L.toGGP.QV k⁻¹ (L.toGGPIso x))))) = x
    rw [QuadraticMap.IsometryEquiv.apply_symm_apply, ← specP_mul_apply, mul_inv_cancel,
      map_one]
    exact QuadraticMap.IsometryEquiv.symm_apply_apply _ x

/-- **B1: `G(F) = U(F) A(F) G₀(F) K`** (W1 §7.2, Compositio p. 1213, "On peut écrire
`g = u a g₀ k`") for `K` the stabilizer of `R = R₀ ⊕ R_Z`: transport to `L.toGGP` along
`L.toGGPIso`, the adapted special structure of `R` (`exists_specialLattice_latR`), and
`GGPData.exists_decomp_of_adapted`. -/
theorem exists_decomp {ψ : NontrivialAddChar F} (I : L.W1Input ψ) (g : ↥L.SOV) :
    ∃ u : L.EndVˣ, u ∈ L.Nset ∧ ∃ a : L.EndVˣ, a ∈ L.SOV ∧
      (∀ v ∈ L.V0sub, L.asV (a : L.EndV) v = v) ∧
      (∀ i : ℤ, 1 ≤ |i| → |i| ≤ L.r → ∃ t : F, L.asV (a : L.EndV) (L.zV i) = t • L.zV i) ∧
      ∃ g₀ : L.EndVˣ, g₀ ∈ L.SOV ∧ (∀ v ∈ L.Zsub, L.asV (g₀ : L.EndV) v = v) ∧
      ∃ k ∈ L.stabK (L.latR I.R0 I.cZ), (g : L.EndVˣ) = u * a * g₀ * k := by
  obtain ⟨S, hSR, hn, hv⟩ := L.exists_specialLattice_latR I
  have hv' : ∀ k : Fin (S.map L.toGGPIso).n, (k : ℕ) < L.toGGP.r → ∃ c : F, c ≠ 0 ∧
      (S.map L.toGGPIso).v k = c • L.toGGP.zV ((L.toGGP.r : ℤ) - k) := by
    intro k hk
    obtain ⟨h1, -⟩ := hv k hk
    have hkr : |(L.r : ℤ) - (k : ℕ)| ≤ L.r := by
      change (k : ℕ) < L.r at hk
      rw [abs_of_pos (by omega)]; omega
    refine ⟨I.cZ (L.r - k) * L.toGGP.luoScale (L.r - k),
      mul_ne_zero (I.cZ_ne _) (L.toGGP.luoScale_ne_zero _), ?_⟩
    change L.toGGPIso (S.v k) = _
    rw [h1, map_smul, L.toGGPIso_zV hkr, GGPData.luoOf_zV, smul_smul]
    rfl
  obtain ⟨nn, hnn, τ, m, hm, k, hk, hy⟩ := L.toGGP.exists_decomp_of_adapted (S.map L.toGGPIso)
    hn hv' (L.pushE g) (L.pushE_mem_SOGrp g.2)
  have hg : (g : L.EndVˣ) = L.pullU (specP L.toGGP.QV nn) * L.pullU (L.toGGP.torusZ τ) *
      L.pullU (L.toGGP.extV0 m) * L.pullU (specP L.toGGP.QV k) := by
    rw [← L.pullU_pushE g, hy, pullU_mul, pullU_mul, pullU_mul]
    group
  have hSO : ∀ b : GSpin L.toGGP.QV, specP L.toGGP.QV b ∈ SOGrp L.toGGP.QV := fun b => by
    rw [← range_specP_eq_SOGrp L.toGGP.nondeg_QV]; exact ⟨b, rfl⟩
  -- `P(n)` for `n ∈ N` is Luo's `N` of `L.toGGP`
  have hN : LinearMap.GeneralLinearGroup.ofLinearEquiv (specP L.toGGP.QV nn) ∈
      L.toGGP.luoOf.Nset :=
    (L.toGGP.mem_Nset_iff_mem_flagUnipSO rfl).2 (flagUnip_le_flagUnipSO _ hnn)
  refine ⟨_, L.pullU_mem_Nset (hSO nn) (fun j hj v hv => hN.2.1 j hj v hv)
      (fun v hv => hN.2.2 v hv), _, L.pullU_mem_SOV (L.toGGP.torusZ_mem_SOGrp τ),
    fun v hv => L.pullU_torusZ_V0 τ hv, fun i _ hi => L.pullU_torusZ_zV τ hi, _,
    L.pullU_mem_SOV (L.toGGP.extV0_mem_SOGrp hm), fun v hv => L.pullU_extV0_Zsub m hv, _,
    L.pullU_specP_mem_stabK ?_, hg⟩
  rw [← hSR, ← SpecialLattice.map_R]
  exact hk

end LuoDatum

end GSpinGGP
