/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.EmptyFlag
import GSpinGGP.GGP.MirabolicTriple
import GSpinGGP.TraceFormula.GoodParabolicOpen

/-!
# `H Q̄` is open for the stabilizer of `Z'`

Let `d.auxData` be the pair `(Ṽ, V₁)` of codimension one attached to a GGP datum `d` and
`Z' = ⟨z_r, …, z₁, z₀ + z₀'⟩`.  Let `Q̄` be the stabilizer of `Z'` in `GSpin(Ṽ) × GSpin(V₁)`.

* `GGPData.isOpen_auxData_H_mul_whittB`: `H Q̄` is open.

In the sources this is the description of the orbits of `H` on the isotropic subspaces of the
dimension of `Z'`: the open orbit consists of those which meet `Ṽ` in a hyperplane, as `Z'` does
(Beuzart-Plessis, Astérisque 418, p. 174; Thesis, after (9.3.13)).
Here a generic element of `GSpin(V₁)` is written as a product of an element fixing `z₀'` and one
stabilizing `Z'` (`eventually_mem_frameStab_mul`).
Unified: every local field.
-/

noncomputable section

open QuadraticMap Topology
open scoped Pointwise

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

/-- The index in `auxE` of the `j`-th vector of `z₀ + z₀', z₁, …, z_r`. -/
private def revIdx (j : ℕ) : Fin (d.r + 1) := ⟨d.r - j, by omega⟩

/-- `∓2ν`. -/
private def altSign (n : ℕ) : F := if n % 2 = 0 then -(2 * (d.ν : F)) else 2 * d.ν

/-- An orthogonal sequence `w₀ = z₀', w₁ = z₀, …` with `q(w_{n+1}) = -q(w_n)`, for which
`w₀ + w₁, w₂ + w₃, …` are the vectors `z₀ + z₀', z₁, …, z_r`. -/
private def altSeq (n : ℕ) : d.auxData.V :=
  (⅟2 : F) • d.auxE (d.revIdx (n / 2)) + d.altSign n • d.auxF (d.revIdx (n / 2))

private theorem altSeq_zero : d.altSeq 0 = d.auxVec := by
  have hν : (d.ν : F) ≠ 0 := d.ν.ne_zero
  have h2 : (2 : F) ≠ 0 := Invertible.ne_zero 2
  have hl : d.revIdx 0 = Fin.last d.r := Fin.ext (Nat.sub_zero _)
  have e : -(2 * (d.ν : F)) * (4 * (d.ν : F))⁻¹ = -⅟2 := by
    rw [invOf_eq_inv, show (4 : F) = 2 * 2 by norm_num]
    field_simp
  rw [altSeq, altSign, ite_eq_left rfl, Nat.zero_div, hl, auxE_last, auxF_last, smul_smul, e]
  conv_rhs => rw [← one_smul F d.auxVec, ← invOf_mul_self (2 : F)]
  module

private theorem altSeq_add (j : ℕ) :
    d.altSeq (2 * j) + d.altSeq (2 * j + 1) = d.auxE (d.revIdx j) := by
  have h1 : 2 * j / 2 = j := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [altSeq, altSeq, altSign, altSign, h1, h2, ite_eq_left (by omega), ite_eq_right (by omega)]
  conv_rhs => rw [← one_smul F (d.auxE _), ← invOf_mul_self (2 : F)]
  module

private theorem bform_altSeq {m n : ℕ} (hm : m ≤ 2 * d.r + 1) (hn : n ≤ 2 * d.r + 1) :
    bform d.auxData.QV (d.altSeq m) (d.altSeq n) =
      if m / 2 = n / 2 then ⅟2 * (⅟2 * (d.altSign m + d.altSign n)) else 0 := by
  have hF := d.isHypFrame_aux
  have h : 2 * bform d.auxData.QV (d.altSeq m) (d.altSeq n) =
      if m / 2 = n / 2 then ⅟2 * (d.altSign m + d.altSign n) else 0 := by
    have hi : d.revIdx (m / 2) = d.revIdx (n / 2) ↔ m / 2 = n / 2 := by
      simp only [revIdx, Fin.mk.injEq]; omega
    have hi' : d.revIdx (n / 2) = d.revIdx (m / 2) ↔ m / 2 = n / 2 := eq_comm.trans hi
    rw [← polar_eq_two_mul_bform, altSeq, altSeq]
    simp only [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right, hF.polar_ee,
      hF.polar_ff, hF.polar_ef, hF.polar_fe, hi, hi', smul_eq_mul]
    split_ifs <;> ring
  rw [← invOf_mul_cancel_left (2 : F) (bform _ _ _), h, mul_ite, mul_zero]

/-- **A neighbourhood of `1` in `GSpin(V₁)` lies in `GSpin(Ṽ) Stab(Z')`**, as `H` is the diagonal:
this is the openness of the orbit of `Z'` under `GSpin(Ṽ)`. -/
private theorem incl_mul_flagStab_mem_nhds {FV : IsotropicFlag d.auxData.QV} (hlen : FV.len ≤ 1)
    (hV : FV.top = Submodule.span F (Set.range d.auxE)) :
    {x | ∃ q, ∃ p ∈ flagStab FV, x = d.auxData.incl q * p} ∈ 𝓝 (1 : GSpin d.auxData.QV) := by
  have hs : ∀ n, d.altSign (n + 1) = -d.altSign n := fun n => by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : ¬ (n + 1) % 2 = 0 := by omega
      rw [altSign, altSign, ite_eq_left h, ite_eq_right h', neg_neg]
    · have h' : (n + 1) % 2 = 0 := by omega
      rw [altSign, altSign, ite_eq_left h', ite_eq_right (by omega)]
  have h0 : d.altSign 0 ≠ 0 := by
    rw [altSign, ite_eq_left rfl]
    exact neg_ne_zero.2 (mul_ne_zero (Invertible.ne_zero 2) d.ν.ne_zero)
  have h2 : (⅟2 : F) ≠ 0 := Invertible.ne_zero _
  refine mem_nhds_of_mem_genericAt ((eventually_mem_frameStab_mul d.auxData.nondeg_QV (2 * d.r + 1)
    ∅ d.altSeq (fun i hi j hj hij => ?_) (fun i hi => ?_) ?_ (fun _ h => h.elim) (fun x => x)
    (isRegularFam_id 1) (map_one _) (.of_forall fun _ _ h => h.elim)).mono ?_)
  · -- `w_i ⊥ w_j`
    rw [d.bform_altSeq hi hj]
    split_ifs with h
    · rcases lt_or_gt_of_ne hij with h' | h'
      · obtain rfl : j = i + 1 := by omega
        rw [hs, add_neg_cancel, mul_zero, mul_zero]
      · obtain rfl : i = j + 1 := by omega
        rw [hs, neg_add_cancel, mul_zero, mul_zero]
    · rfl
  · rw [d.bform_altSeq hi hi, d.bform_altSeq hi.le hi.le, ite_eq_left rfl, ite_eq_left rfl, hs]
    ring
  · rw [d.bform_altSeq (Nat.zero_le _) (Nat.zero_le _), ite_eq_left rfl, ← two_mul]
    exact mul_ne_zero h2 (mul_ne_zero h2 (mul_ne_zero (Invertible.ne_zero 2) h0))
  rintro x ⟨a, ha, p, hp, rfl⟩
  -- `a` fixes `z₀'`, and `p` stabilizes `Z'`
  obtain ⟨q, rfl⟩ := exists_incl_eq_of_fix_zV (s := a) fun k hk => by
    obtain rfl : k = 0 := abs_nonpos_iff.1 hk
    exact (congrArg _ d.altSeq_zero.symm).trans ((ha.1 _ (.inl rfl)).trans d.altSeq_zero)
  refine ⟨q, p, (mem_flagStab_iff_of_len_le_one hlen hV).2 fun k => ?_, rfl⟩
  have hk := k.isLt
  have e : d.auxE k = d.altSeq (2 * (d.r - k)) + d.altSeq (2 * (d.r - k) + 1) := by
    rw [altSeq_add]
    exact congrArg _ (Fin.ext (by simp only [revIdx]; omega))
  rw [e]
  refine Submodule.span_le.2 ?_ (frameStab_apply_mem hp (i := d.r + 1) (by omega)
    (pair_mem_pairSpan (K := F) d.altSeq (by omega)))
  rintro _ ⟨j, -, rfl⟩
  exact Submodule.subset_span ⟨d.revIdx j, (d.altSeq_add j).symm⟩

/-- **`H Q̄` is open** in `GSpin(Ṽ) × GSpin(V₁)` for the stabilizer `Q̄` of `Z'` (Thesis, after
(9.3.13); Beuzart-Plessis, Astérisque 418, p. 174).  Unified: every local field. -/
theorem isOpen_auxData_H_mul_whittB {FW : IsotropicFlag d.auxData.QW}
    {FV : IsotropicFlag d.auxData.QV} (hW : FW.top = ⊥) (hlen : FV.len ≤ 1)
    (hV : FV.top = Submodule.span F (Set.range d.auxE)) :
    IsOpen ((d.auxData.H : Set ↥d.auxData.G) * (d.auxData.whittB FW FV : Set ↥d.auxData.G)) := by
  refine isOpen_subgroup_mul_of_mem_nhds_one _ _ ?_
  have h1 : d.auxData.nPart 1 = 1 := by simp [nPart]
  have hc : Continuous d.auxData.nPart :=
    ((GSpin.continuous_map _ d.auxData.nondeg).comp d.auxData.continuous_fst).inv.mul
      d.auxData.continuous_snd
  have h := hc.continuousAt.preimage_mem_nhds (x := 1)
    (h1.symm ▸ d.incl_mul_flagStab_mem_nhds hlen hV)
  refine Filter.mem_of_superset h fun g ⟨q, p, hp, hx⟩ => ?_
  -- `g = (a, a) (q⁻¹, p)` with `a = g_W q`
  have hq : q ∈ flagStab FW := by
    rw [flagStab_eq_top_of_len_eq_zero FW (FW.len_eq_zero_iff.2 hW)]
    trivial
  refine ⟨d.auxData.diag (d.auxData.fst g * q), d.auxData.diag_mem_H _, d.auxData.pair (q⁻¹, p),
    ⟨(flagStab FW).inv_mem hq, hp⟩, d.auxData.G_ext ?_ ?_⟩
  · exact mul_inv_cancel_right (d.auxData.fst g) q
  · change d.auxData.incl (d.auxData.fst g * q) * p = d.auxData.snd g
    rw [map_mul, mul_assoc, ← hx, nPart, mul_inv_cancel_left]

end GGPData

end GSpinGGP
