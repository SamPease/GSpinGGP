/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.OrbitChoiceLeviTransport
import GSpinGGP.TraceFormula.LeviGammaCount
import GSpinGGP.TraceFormula.OrbitChoiceConj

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

A second test checks the form of `hE`, `hU`: they follow from a statement about every regular
orbit of `𝔤_y` (the shape of Waldspurger, arXiv 0904.0314, §2.3, p. 17, at `G_y`), for the
conjugate `g₁ O_{t₁} g₁⁻¹` of the orbit choice at an element `t₁ = k (μ t) k⁻¹` of a torus of
`Γ(G,H)` (`conjAd_image_nilOrbitSet_of_forall_nilReg`, `conjAd_image_orbitChoice_conj`).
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

/-- `hE`, `hU` at `y` for `g₁ O_{t₁} g₁⁻¹`, `t₁ = k (μ t) k⁻¹`, `g₁ · diag(t₁) · g₁⁻¹ = y`, from a
statement about every regular orbit of `𝔤_y`; the conclusion is then about `g₁ O_{t₁} g₁⁻¹`. -/
example (L : d.FlagLeviDatum) (jW : d'.QW →qᵢ d.QW) (jV : d'.QV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap)
    (t : ↥(GSpin d'.QW)) (ht : d'.IsGammaElt t) (hreg : orbitChoice d' t ∈ NilReg _ _)
    (hregμ : orbitChoice d (GSpin.map jW d'.nondeg t) ∈ NilReg _ _)
    (k : ↥(GSpin d.QW)) {t₁ : ↥(GSpin d.QW)} (hk : k * GSpin.map jW d'.nondeg t * k⁻¹ = t₁)
    {y m g₁ : d.ambientˣ} (hm : m ∈ L.Mamb) (hg₁ : g₁ ∈ d.G)
    (hmy : m * ((d.pair (GSpin.map jW d'.nondeg t, GSpin.map jV d'.nondeg_QV (d'.incl t)) :
      d.G) : d.ambientˣ) * m⁻¹ = y)
    (hgy : g₁ * ((d.diag t₁ : d.G) : d.ambientˣ) * g₁⁻¹ = y)
    (hWald : ∀ O ∈ NilReg (grpCentralizer d.G y) (lieCentralizer d.lie (y : d.ambient)),
      (∃ O₁ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
        IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
          (Subtype.val '' nilOrbitSet O) (Subtype.val '' nilOrbitSet O₁)) ∧
      ∀ Y ∈ lieCentralizer L.lie (y : d.ambient), ∀ Y' ∈ lieCentralizer L.lie (y : d.ambient),
        ∀ N ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
        ∀ N' ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
        Y + N ∈ Subtype.val '' nilOrbitSet O → Y' + N' ∈ Subtype.val '' nilOrbitSet O →
        ∃ m' ∈ grpCentralizer L.Mamb y,
          (m' : d.ambient) * Y * ((m'⁻¹ : d.ambientˣ) : d.ambient) = Y') :
    ∃ O₀ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
      ∀ O', IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
        (conjAd F g₁ '' (Subtype.val '' nilOrbitSet (orbitChoice d t₁)))
        (Subtype.val '' nilOrbitSet O') ↔ O' = O₀ := by
  have hμ : d.IsGammaElt (GSpin.map jW d'.nondeg t) := (isGammaElt_map_iff jW t).2 ht
  have hg : g₁ * ((d.diag k : d.G) : d.ambientˣ) ∈ d.G := d.G.mul_mem hg₁ (d.diag k).property
  have hgy' : (g₁ * ((d.diag k : d.G) : d.ambientˣ)) *
      ((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) *
      (g₁ * ((d.diag k : d.G) : d.ambientˣ))⁻¹ = y := by
    rw [← hgy, ← hk, map_mul, map_mul, map_inv]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have hEU := conjAd_image_nilOrbitSet_of_forall_nilReg d.conj_mem_lie_of_mem hg hgy' hregμ
    (P := fun S => (∃ O₁ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
        IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
          S (Subtype.val '' nilOrbitSet O₁)) ∧
      ∀ Y ∈ lieCentralizer L.lie (y : d.ambient), ∀ Y' ∈ lieCentralizer L.lie (y : d.ambient),
        ∀ N ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
        ∀ N' ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
        Y + N ∈ S → Y' + N' ∈ S → ∃ m' ∈ grpCentralizer L.Mamb y,
          (m' : d.ambient) * Y * ((m'⁻¹ : d.ambientˣ) : d.ambient) = Y') hWald
  obtain ⟨O₀, hreg₀, -, hiff⟩ := orbitChoice_isInducedFrom_iff_of_conj L jW jV hW0 hV0 t ht hreg
    hm hg hmy hgy' hEU.1 hEU.2
  refine ⟨O₀, hreg₀, fun O' => ?_⟩
  rw [d.conjAd_image_orbitChoice_conj hμ k hk g₁]
  exact hiff O'

end GGPData

end GSpinGGP
