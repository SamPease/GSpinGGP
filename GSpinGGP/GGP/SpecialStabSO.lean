/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.SpecialK
import GSpinGGP.Literature.SpecialKIwasawa

/-!
# The Iwasawa decomposition for the stabilizer of a special lattice in `SO(V)`

For a special lattice `S` of `V` (`SpecialLattice`, Waldspurger 2010, §7.1) with hyperbolic system
`(v_i, v'_i)`, `i < n`, every `y ∈ SO(V)` is `P(p) P(k)` with `p ∈ GSpin(V)` stabilizing the flag
`⟨v_0⟩ ⊂ ⟨v_0, v_1⟩ ⊂ ⋯ ⊂ ⟨v_0, …, v_{n−1}⟩` and `k ∈ GSpin(V)` stabilizing `S.R`
(`GGPData.exists_flagStab_latticeStab_SO`).  This is the literature axiom
`tits_iwasawa_specialStab` for the flag Levi datum of the weight grading `v_i ↦ n − i`,
`v'_i ↦ −(n − i)`, `V_an ↦ 0` (to which `S` is adapted), pushed down to `SO(V)` through
`Pbar_surjective`.

* `SpecialLattice.basis`, `SpecialLattice.wt`: the basis `(v_i, v'_i, f_j)` (`f` a basis of
  `V_an`) and its weights; `SpecialLattice.isWtGrading`, `SpecialLattice.isAdapted_basis`.
* `SpecialLattice.flag`: the flag above; `SpecialLattice.flag_sub`.
-/

noncomputable section

open Module

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F]

namespace SpecialLattice

variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V] {Q : QuadraticForm F V}
  (S : SpecialLattice Q)

/-- The index type of the basis `(v_i, v'_i, f_j)`. -/
abbrev Idx : Type := (Fin S.n ⊕ Fin S.n) ⊕ Fin (finrank F S.Van)

/-- The family `(v_i, v'_i, f_j)`, `f` the standard basis of `V_an`. -/
def fam : S.Idx → V
  | Sum.inl (Sum.inl k) => S.v k
  | Sum.inl (Sum.inr k) => S.v' k
  | Sum.inr j => (Module.finBasis F S.Van j : V)

theorem linearIndependent_fam : LinearIndependent F S.fam := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set f := Module.finBasis F S.Van
  have hsplit : ∑ i, c i • S.fam i = ∑ k, c (Sum.inl (Sum.inl k)) • S.v k +
      ∑ k, c (Sum.inl (Sum.inr k)) • S.v' k + ((∑ j, c (Sum.inr j) • f j : S.Van) : V) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [fam, f]
  have hy : ((∑ j, c (Sum.inr j) • f j : S.Van) : V) ∈ S.Van := Subtype.mem _
  have ha : ∀ k, c (Sum.inl (Sum.inl k)) = 0 := fun k => by
    have := S.polar_sum_v' (fun k => c (Sum.inl (Sum.inl k))) (fun k => c (Sum.inl (Sum.inr k))) hy k
    rw [← hsplit, hc] at this
    simpa using this.symm
  have hb : ∀ k, c (Sum.inl (Sum.inr k)) = 0 := fun k => by
    have := S.polar_sum_v (fun k => c (Sum.inl (Sum.inl k))) (fun k => c (Sum.inl (Sum.inr k))) hy k
    rw [← hsplit, hc] at this
    simpa using this.symm
  have hf : (∑ j, c (Sum.inr j) • f j : S.Van) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_zero, ← hc, hsplit]
    simp [ha, hb]
  have hcj := (Fintype.linearIndependent_iff.1 f.linearIndependent) _ hf
  rintro ((k | k) | j)
  · exact ha k
  · exact hb k
  · exact hcj j

theorem span_fam : ⊤ ≤ Submodule.span F (Set.range S.fam) := by
  classical
  intro x _
  have hx := S.sub_sum_mem_Van x
  set y : S.Van := ⟨_, hx⟩
  have hy : (y : V) ∈ Submodule.span F (Set.range S.fam) := by
    rw [← (Module.finBasis F S.Van).sum_repr y, Submodule.coe_sum]
    exact sum_mem fun j _ => by
      rw [Submodule.coe_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
  have e : x = ∑ k, QuadraticMap.polar Q x (S.v' k) • S.v k +
      ∑ k, QuadraticMap.polar Q x (S.v k) • S.v' k + (y : V) := by
    simp only [y]; abel
  rw [e]
  refine add_mem (add_mem (sum_mem fun k _ => Submodule.smul_mem _ _ ?_)
    (sum_mem fun k _ => Submodule.smul_mem _ _ ?_)) hy
  · exact Submodule.subset_span ⟨Sum.inl (Sum.inl k), rfl⟩
  · exact Submodule.subset_span ⟨Sum.inl (Sum.inr k), rfl⟩

/-- **The basis `(v_i, v'_i, f_j)`** of `V` (`V = Z ⊕ V_an`). -/
def basis : Basis S.Idx F V := Basis.mk S.linearIndependent_fam S.span_fam

theorem basis_apply (i : S.Idx) : S.basis i = S.fam i := Basis.mk_apply _ _ _

/-- The weights `v_i ↦ n − i`, `v'_i ↦ −(n − i)`, `f_j ↦ 0`. -/
def wt : S.Idx → ℤ
  | Sum.inl (Sum.inl k) => (S.n : ℤ) - k
  | Sum.inl (Sum.inr k) => -((S.n : ℤ) - k)
  | Sum.inr _ => 0

theorem polar_basis_eq_zero {i j : S.Idx} (h : S.wt i + S.wt j ≠ 0) :
    QuadraticMap.polar Q (S.basis i) (S.basis j) = 0 := by
  have hf : ∀ l, (Module.finBasis F S.Van l : V) ∈ S.Van := fun l => Subtype.mem _
  rcases i with (k | k) | l <;> rcases j with (k' | k') | l' <;>
    simp only [basis_apply, fam, wt] at h ⊢
  · exact S.polar_v_v k k'
  · rw [S.polar_v_v', ite_eq_right]; rintro rfl; exact h (by ring)
  · exact ((mem_hypOrth.1 (hf l')) k).1
  · rw [S.polar_v'_v, ite_eq_right]; rintro rfl; exact h (by ring)
  · exact S.polar_v'_v' k k'
  · exact ((mem_hypOrth.1 (hf l')) k).2
  · rw [QuadraticMap.polar_comm]; exact ((mem_hypOrth.1 (hf l)) k').1
  · rw [QuadraticMap.polar_comm]; exact ((mem_hypOrth.1 (hf l)) k').2
  · exact absurd (by ring) h

variable [PAdicField F]

/-- **The weights `v_i ↦ n − i`, `v'_i ↦ −(n − i)`, `V_an ↦ 0` form a grading of length `n`.** -/
theorem isWtGrading : IsWtGrading Q S.basis S.wt S.n where
  orth i j h := by
    have := polar_eq_two_mul_bform Q (S.basis i) (S.basis j)
    rw [S.polar_basis_eq_zero h] at this
    exact (mul_eq_zero.1 this.symm).resolve_left two_ne_zero
  sum_wt := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [wt]
  wt_le i := by
    rcases i with (k | k) | l <;> simp only [wt] <;> omega
  exists_wt_eq w h1 h2 := ⟨Sum.inl (Sum.inl ⟨(S.n - w).toNat, by omega⟩), by simp [wt]; omega⟩

omit [PAdicField F] in
/-- `S` is adapted to its own basis and weights. -/
theorem isAdapted_basis : S.IsAdapted S.basis S.wt := by
  refine ⟨fun k => ⟨_, Submodule.subset_span ⟨Sum.inl (Sum.inl k), rfl, by rw [basis_apply]; rfl⟩⟩,
    fun k => ⟨_, Submodule.subset_span ⟨Sum.inl (Sum.inr k), rfl, by rw [basis_apply]; rfl⟩⟩,
    fun x hx => ?_⟩
  set y : S.Van := ⟨x, hx⟩
  have : x = ((∑ j, (Module.finBasis F S.Van).repr y j • Module.finBasis F S.Van j : S.Van) : V) := by
    rw [(Module.finBasis F S.Van).sum_repr y]
  rw [this, Submodule.coe_sum]
  exact sum_mem fun j _ => by
    rw [Submodule.coe_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl, by rw [basis_apply]; rfl⟩)

/-- **The flag `⟨v_0⟩ ⊂ ⋯ ⊂ ⟨v_0, …, v_{n−1}⟩`** of the grading. -/
def flag (hQ : IsNondeg Q) : IsotropicFlag Q := S.isWtGrading.flag hQ

/-- The members of `S.flag`: `Z_i` is spanned by the basis vectors of weight `≥ n + 1 − i`, i.e.
by `v_0, …, v_{i−1}`. -/
theorem flag_sub (hQ : IsNondeg Q) (i : Fin ((S.flag hQ).len + 1)) :
    (S.flag hQ).sub i = Submodule.span F (S.basis '' {j | (S.n : ℤ) + 1 - i ≤ S.wt j}) := rfl

end SpecialLattice

namespace GGPData

variable [PAdicField F] (d : GGPData F)

/-- **The Iwasawa decomposition for the stabilizer of a special lattice, in `SO(V)`**: for a
special lattice `S` of `V`, every `y ∈ SO(V)` is `P(p) P(k)` with `p ∈ GSpin(V)` stabilizing
`S.flag` and `k ∈ GSpin(V)` stabilizing `S.R`.  From the literature axiom
`tits_iwasawa_specialStab` for the flag Levi datum given by the grading of `W` with all weights
`0` (and a special lattice of `W` adapted to it, `SpecialLattice.exists_isAdapted`) and the
grading `S.wt` of `V` (to which `S` is adapted), applied to a lift of `(1, y) ∈ SO(W) × SO(V)`
(`Pbar_surjective`). -/
theorem exists_flagStab_latticeStab_SO (S : SpecialLattice d.QV) (y : d.V ≃ₗ[F] d.V)
    (hy : y ∈ SOGrp d.QV) :
    ∃ p ∈ flagStab (S.flag d.nondeg_QV), ∃ k ∈ latticeStab d.QV S.R,
      y = specP d.QV p * specP d.QV k := by
  let bW := Module.finBasis F (Fin d.m → F)
  have hgW : IsWtGrading d.QW bW (0 : Fin (finrank F (Fin d.m → F)) → ℤ) 0 := IsWtGrading.zero d.QW bW
  obtain ⟨SW, hSW⟩ := SpecialLattice.exists_isAdapted d.nondeg bW 0
    (fun i j h => (h (by simp)).elim)
  let L : d.FlagLeviDatum :=
    ⟨hgW.flag d.nondeg, S.flag d.nondeg_QV, Fin (finrank F (Fin d.m → F)), S.Idx, bW, 0,
      S.basis, S.wt, hgW.isFlagSplitting_flag d.nondeg,
      S.isWtGrading.isFlagSplitting_flag d.nondeg_QV⟩
  obtain ⟨g, hg⟩ := d.Pbar_surjective (1, ⟨y, hy⟩)
  obtain ⟨p, hp, k, hk, hpk⟩ :=
    tits_iwasawa_specialStab d L SW S hSW S.isAdapted_basis L.P L.mem_parabolics g
  refine ⟨d.snd p, (Subgroup.mem_inf.1 hp).2, d.snd k, ((d.mem_specialStab).1 hk).2.2, ?_⟩
  have h2 := congrArg (fun z : d.GbarGrp => ((z.2 : ↥(SOGrp d.QV)) : d.V ≃ₗ[F] d.V)) hg
  simp only at h2
  rw [hpk, Pbar_snd, map_mul, map_mul] at h2
  exact h2.symm

end GGPData

end GSpinGGP
