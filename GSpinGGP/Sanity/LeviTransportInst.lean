/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.OrbitChoiceLeviTransport
import GSpinGGP.TraceFormula.LeviGammaCount

/-!
# The orbit-choice induction at the datum of a Levi embedding

A type-checking test: for a Levi embedding `ι` (`IsLeviEmbedding`), the flag Levi datum `L`, the
embeddings `j_W`, `j_V` and the element `v ∈ GSpin(V)` produced by
`IsLeviEmbedding.exists_flagLeviDatum_ncard_relConjClasses` satisfy the hypotheses of
`orbitChoice_isInducedFrom_iff_of_conj` (non-swapped case) and
`orbitChoice_isInducedFrom_iff_of_conj_swap` (swapped case) other than `hreg`, `hE`, `hU`, with
`y` the representative `p ∈ M` of `ι(diag' t)`, `m = 1` and `g = (1, v)⁻¹`.  The representative
`p` given with the conjugacy `(1, v) p (1, v)⁻¹ = diag(C(j) t)` is the explicit pair
`(C(j_W), C(j_V)) (diag' t)`: both lie in `M` and have the same image in `P / U`, and
`M ∩ U = 1`.
-/

open Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d d' : GGPData F}

/-- The hypotheses `hm`, `hg`, `hmy`, `hgy` of the two theorems hold at the produced datum. -/
example {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV} {ι : ↥d'.G →* d.LeviQuot FW FV}
    (h : d.IsLeviEmbedding FW FV d' ι) (t : ↥(GSpin d'.QW)) (ht : d'.IsGammaElt t) : True := by
  obtain ⟨L, j, v, rfl, rfl, hcase, -, hdiagc, -, -⟩ :=
    h.exists_flagLeviDatum_ncard_relConjClasses
  obtain ⟨p, hpM, hιp, hpc⟩ := hdiagc t
  rcases hcase with ⟨jW, jV, hj, hW0, hV0, hι⟩ | ⟨jW, jV, hj, hW0, hV0, hι⟩
  · obtain ⟨q, hq, hιq⟩ := hι (d'.diag t)
    have hqM : (q : ↥d.G) ∈ L.M := by
      rw [hq]
      exact ⟨GSpin.map_mem_flagLevi jW d'.nondeg L.bW L.wtW L.hsW.orth hW0 _,
        GSpin.map_mem_flagLevi jV d'.nondeg_QV L.bV L.wtV L.hsV.orth hV0 _⟩
    have hpq : (p : ↥d.G) = q := by
      have hmk : (QuotientGroup.mk p : d.LeviQuot L.FW L.FV) = QuotientGroup.mk q := by
        rw [← hιp, ← hιq]
      have hU := QuotientGroup.eq.1 hmk
      have hmem : ((p⁻¹ * q : ↥(d.whittB L.FW L.FV)) : ↥d.G) ∈ L.M ⊓ L.U :=
        ⟨by simpa using L.M.mul_mem (L.M.inv_mem hpM) hqM, hU⟩
      rw [L.isLevi.inf_eq_bot, Subgroup.mem_bot] at hmem
      have : p⁻¹ * q = 1 := Subtype.ext hmem
      rw [inv_mul_eq_one] at this
      rw [this]
    rw [hj] at hpc
    have hgG : (d.inr v)⁻¹ * d.diag (GSpin.map jW d'.nondeg t) * ((d.inr v)⁻¹)⁻¹ = p := by
      rw [← hpc]; group
    have hgy : (((d.inr v)⁻¹ : ↥d.G) : d.ambientˣ) *
        ((d.diag (GSpin.map jW d'.nondeg t) : ↥d.G) : d.ambientˣ) *
        (((d.inr v)⁻¹ : ↥d.G) : d.ambientˣ)⁻¹ = ((p : ↥d.G) : d.ambientˣ) := by
      rw [← hgG]; simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    have hmy : (1 : d.ambientˣ) * ((d.pair (GSpin.map jW d'.nondeg t,
        GSpin.map jV d'.nondeg_QV (d'.incl t)) : ↥d.G) : d.ambientˣ) * 1⁻¹ =
        ((p : ↥d.G) : d.ambientˣ) := by
      rw [hpq, hq]; simp only [one_mul, inv_one, mul_one]; rfl
    have key := fun hreg hE hU => orbitChoice_isInducedFrom_iff_of_conj L jW jV hW0 hV0 t ht hreg
      (Subgroup.one_mem _) ((d.inr v)⁻¹).property hmy hgy hE hU
    trivial
  · obtain ⟨q, hq, hιq⟩ := hι (d'.diag t)
    have hqM : (q : ↥d.G) ∈ L.M := by
      rw [hq]
      exact ⟨GSpin.map_mem_flagLevi jW d'.nondeg_QV L.bW L.wtW L.hsW.orth hW0 _,
        GSpin.map_mem_flagLevi jV d'.nondeg L.bV L.wtV L.hsV.orth hV0 _⟩
    have hpq : (p : ↥d.G) = q := by
      have hmk : (QuotientGroup.mk p : d.LeviQuot L.FW L.FV) = QuotientGroup.mk q := by
        rw [← hιp, ← hιq]
      have hU := QuotientGroup.eq.1 hmk
      have hmem : ((p⁻¹ * q : ↥(d.whittB L.FW L.FV)) : ↥d.G) ∈ L.M ⊓ L.U :=
        ⟨by simpa using L.M.mul_mem (L.M.inv_mem hpM) hqM, hU⟩
      rw [L.isLevi.inf_eq_bot, Subgroup.mem_bot] at hmem
      have : p⁻¹ * q = 1 := Subtype.ext hmem
      rw [inv_mul_eq_one] at this
      rw [this]
    rw [hj] at hpc
    have hgG : (d.inr v)⁻¹ * d.diag (GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ))
        d'.nondeg t) * ((d.inr v)⁻¹)⁻¹ = p := by
      rw [← hpc]; group
    have hgy : (((d.inr v)⁻¹ : ↥d.G) : d.ambientˣ) *
        ((d.diag (GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) :
          ↥d.G) : d.ambientˣ) *
        (((d.inr v)⁻¹ : ↥d.G) : d.ambientˣ)⁻¹ = ((p : ↥d.G) : d.ambientˣ) := by
      rw [← hgG]; simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    have hmy : (1 : d.ambientˣ) * ((d.pair (GSpin.map jW d'.nondeg_QV (d'.incl t),
        GSpin.map jV d'.nondeg t) : ↥d.G) : d.ambientˣ) * 1⁻¹ =
        ((p : ↥d.G) : d.ambientˣ) := by
      rw [hpq, hq]; simp only [one_mul, inv_one, mul_one]; rfl
    have key := fun hreg hE hU => orbitChoice_isInducedFrom_iff_of_conj_swap L jW jV hW0 hV0 t
      ht hreg (Subgroup.one_mem _) ((d.inr v)⁻¹).property hmy hgy hE hU
    trivial

end GGPData

end GSpinGGP
