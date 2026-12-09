/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DiagNbhdScalar

/-!
# Product good domains at `diag x` and the subgroup `H`

For `x ∈ GSpin(W)(F)` semisimple, `s = diag x ∈ H(F)`, and a product good domain
`Ω_x = centProdSet Ω' Ω''` at `s`:

* `IsDiagScalarDomain.centProdSet_inter_H`: `Ω_x ∩ H(F) = ι(Ω' ∩ H'_x(F)) · diag(Ω'')`, the
  decomposition `Ω_x ∩ H_x(F) = (Ω'_x ∩ H'_x(F)) × Ω''_x` of Beuzart-Plessis, Astérisque 418,
  proof of Prop 11.6.1, p. 251 (for `GSpin` it needs the scalar clauses `IsDiagScalarDomain`,
  since `centProd` has a kernel of scalars);
* `IsDiagProductDomain.mem_centralizerModAG_inf_H`: `h y h⁻¹ = c z` with `h ∈ H(F)`,
  `y, z ∈ Ω_x ∩ H(F)`, `c ∈ A_{G,H}(F)` forces `h ∈ Z̃_G(s) ∩ H(F)`;
* `sign_eq_of_mem_H`: the sign `(ε₁, ε₂)` of `w ∈ Z̃_G(s) ∩ H(F)` is diagonal, and
  `IsDiagSignStable.inter_H`: twisted stability passes to `Ω_x ∩ H(F)` for such `w`;
* `conj_mul_mem_AG_mul_conjSat_inter_H`: `(A_{G,H}(F) · (Ω_x ∩ H(F)))^{H(F)} ⊆ Ω ∩ H(F)` for
  `Ω = A_G(F) · Ω_x^{G(F)}`.  The reverse inclusion is Beuzart-Plessis's (11.1.2) for `GSpin`
  (`Γ(H) → Γ(G)` is a closed embedding and the square with `Γ(H_x) ∩ Ω_x` is Cartesian) and is
  not proved here.
-/

noncomputable section

open Filter Topology Pointwise Set

namespace GSpinGGP

section Unipotent

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- A scalar in the unipotent radical of a flag is `1` (traces: `tr(L_n) = dim C(Q)` for
unipotent `n`, `tr(L_c) = c dim C(Q)`). -/
theorem eq_one_of_scalarGSpin_mem_flagUnip {Q : QuadraticForm F V} {Fl : IsotropicFlag Q}
    {c : Fˣ} (h : scalarGSpin Q c ∈ flagUnip Fl) : c = 1 := by
  have e1 := gspinTrace_scalarGSpin_mul Q c 1
  rw [mul_one] at e1
  have e2 : gspinTrace Q (scalarGSpin Q c) = gspinTrace Q 1 := by
    unfold gspinTrace
    rw [show (((scalarGSpin Q c : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
        1 + ((((scalarGSpin Q c : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1) by
          abel,
      cliffTrace_add, cliffTrace_eq_zero_of_isNilpotent Q h.2.2.2, add_zero]
    rfl
  rw [e2] at e1
  exact Units.ext ((mul_eq_right₀ (gspinTrace_one_ne_zero Q)).mp e1.symm)

end Unipotent

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Inter

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

variable (d) in
/-- `diag a ∈ H(F)`: `n(a, a) = 1`. -/
private theorem diag_mem_H_aux (a : ↥(GSpin d.QW)) : d.diag a ∈ d.H := by
  change (d.incl a)⁻¹ * d.incl a ∈ d.N
  rw [inv_mul_cancel]
  exact d.N.one_mem

/-- **`Ω_x ∩ H(F) = ι(Ω' ∩ H'_x(F)) · diag(Ω'')`** (Beuzart-Plessis, Astérisque 418, proof of
Prop 11.6.1, p. 251: `Ω_x ∩ H_x(F) = (Ω'_x ∩ H'_x(F)) × Ω''_x`).  An element
`ι(g') (t₁, incl t₂)` of `H` has `t₂ = c t₁` and equals `ι(g' (1, c)) diag t₁`
(`exists_centProd_eq_fixEmbed_mul_diag`); rigidity of `Ω''` gives `c ∈ C`, and stability of
`Ω'` gives `g' (1, c) ∈ Ω'`. -/
theorem IsDiagScalarDomain.centProdSet_inter_H {C : Subgroup Fˣ}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') :
    d.centProdSet hx Ω' Ω'' ∩ (d.H : Set ↥d.G) =
      (fun p : ↥(d.restrictFix x hx).G × ↥(d.torusOf x) =>
        d.fixEmbed hx p.1 * d.diag (p.2 : ↥(GSpin d.QW))) ''
        ((Ω' ∩ ((d.restrictFix x hx).H : Set ↥(d.restrictFix x hx).G)) ×ˢ Ω'') := by
  ext y
  constructor
  · rintro ⟨⟨⟨g', t₁, t₂⟩, ⟨hg', ht₁, ht₂⟩, rfl⟩, hH⟩
    obtain ⟨c, hc2, hh', e⟩ := d.exists_centProd_eq_fixEmbed_mul_diag hx g' (t₁, t₂) hH
    have ht : t₂ = d.txScalar x c * t₁ := Subtype.ext (by
      rw [Subgroup.coe_mul, coe_txScalar, hc2]
      exact (Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QW c) _))
    have hcC : c ∈ C := hc.mem_of_txScalar_mul_mem_right c t₁ ht₁ (ht ▸ ht₂)
    have hΩ : g' * (d.restrictFix x hx).scalarPair 1 c ∈ Ω' := by
      rw [Subgroup.mem_center_iff.mp ((d.restrictFix x hx).AG_le_center
        ((d.restrictFix x hx).scalarPair_mem_AG 1 c)) g']
      exact hc.scalarPair_mul_mem_left 1 C.one_mem c hcC g' hg'
    exact ⟨(_, t₁), ⟨⟨hΩ, hh'⟩, ht₁⟩, e.symm⟩
  · rintro ⟨⟨h', t⟩, ⟨⟨hh'Ω, hh'H⟩, ht⟩, rfl⟩
    refine ⟨⟨(h', (t, t)), ⟨hh'Ω, ht, ht⟩, ?_⟩, ?_⟩
    · rw [centProd_apply]; rfl
    · exact d.H.mul_mem (d.fixEmbed_H hx hh'H) (diag_mem_H_aux d _)

/-- **The fibres of `Ω_x ∩ H(F)` modulo `A_{G,H}(F)`**: if `h ∈ H(F)` conjugates `y ∈ Ω_x` to
`c z` with `z ∈ Ω_x` and `c ∈ A_{G,H}(F)`, then `h ∈ Z̃_G(diag x) ∩ H(F)`. -/
theorem IsDiagProductDomain.mem_centralizerModAG_inf_H [IsUltrametricDist F] {N : Set ↥d.G}
    {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') {g c y z : ↥d.G} (hg : g ∈ d.H)
    (hc : c ∈ d.AGH) (hy : y ∈ d.centProdSet hx Ω' Ω'') (hz : z ∈ d.centProdSet hx Ω' Ω'')
    (e : g * y * g⁻¹ = c * z) : g ∈ d.centralizerModAG (d.diag x) ⊓ d.H :=
  ⟨h.mem_centralizerModAG g c (d.AGH_le_AG hc) y hy z hz e, hg⟩

variable (x) in
/-- **The sign of an element of `Z̃_G(diag x) ∩ H(F)` is diagonal**: `w (diag x) w⁻¹ =
(ε₁, ε₂) diag x` with `w ∈ H(F)` forces `ε₁ = ε₂` (the pair `(ε₁, ε₂)` lies in `H`, so
`ε₁⁻¹ ε₂ ∈ N` is a unipotent scalar). -/
theorem sign_eq_of_mem_H {w : ↥d.G} (hw : w ∈ d.H) {ε₁ ε₂ : Fˣ}
    (hε : w * d.diag x * w⁻¹ = d.scalarPair ε₁ ε₂ * d.diag x) : ε₁ = ε₂ := by
  have hs : d.scalarPair ε₁ ε₂ ∈ d.H := by
    have e : d.scalarPair ε₁ ε₂ = w * d.diag x * w⁻¹ * (d.diag x)⁻¹ := by rw [hε]; group
    rw [e]
    exact d.H.mul_mem (d.H.mul_mem (d.H.mul_mem hw (diag_mem_H_aux d x)) (d.H.inv_mem hw))
      (d.H.inv_mem (diag_mem_H_aux d x))
  have hN : d.nPart (d.scalarPair ε₁ ε₂) ∈ d.N := hs
  have e : d.nPart (d.scalarPair ε₁ ε₂) = scalarGSpin d.QV (ε₁⁻¹ * ε₂) := by
    change (d.incl (scalarGSpin d.QW ε₁))⁻¹ * scalarGSpin d.QV ε₂ = _
    rw [incl_scalarGSpin, ← map_inv, ← map_mul]
  rw [e] at hN
  exact inv_mul_eq_one.mp (eq_one_of_scalarGSpin_mem_flagUnip hN)

/-- **Twisted stability passes to `S ∩ H(F)`** for `w ∈ Z̃_G(diag x) ∩ H(F)`: then
`a = w (diag x) w⁻¹ (diag x)⁻¹ ∈ H(F)`. -/
theorem IsDiagSignStable.inter_H {S : Set ↥d.G} (h : d.IsDiagSignStable x S) {w : ↥d.G}
    (hw : w ∈ d.centralizerModAG (d.diag x)) (hwH : w ∈ d.H) {a : ↥d.G}
    (ha : w * d.diag x * w⁻¹ = a * d.diag x) {y : ↥d.G} (hy : y ∈ S ∩ (d.H : Set ↥d.G)) :
    a⁻¹ * (w * y * w⁻¹) ∈ S ∩ (d.H : Set ↥d.G) := by
  refine ⟨h w hw a ha y hy.1, ?_⟩
  have haH : a ∈ d.H := by
    have e : a = w * d.diag x * w⁻¹ * (d.diag x)⁻¹ := by rw [ha]; group
    rw [e]
    exact d.H.mul_mem (d.H.mul_mem (d.H.mul_mem hwH (diag_mem_H_aux d x)) (d.H.inv_mem hwH))
      (d.H.inv_mem (diag_mem_H_aux d x))
  exact d.H.mul_mem (d.H.inv_mem haH) (d.H.mul_mem (d.H.mul_mem hwH hy.2) (d.H.inv_mem hwH))

/-- **`(A_{G,H}(F) · (Ω_x ∩ H(F)))^{H(F)} ⊆ Ω ∩ H(F)`** for `Ω = A_G(F) · Ω_x^{G(F)}`: the
inclusion of Beuzart-Plessis, Astérisque 418, p. 251, `Ω ∩ H(F) = (Ω_x ∩ H_x(F))^H`, that holds
for every `Ω_x`. -/
theorem conj_mul_mem_AG_mul_conjSat_inter_H {Ωx : Set ↥d.G} {h c y : ↥d.G} (hh : h ∈ d.H)
    (hc : c ∈ d.AGH) (hy : y ∈ Ωx ∩ (d.H : Set ↥d.G)) :
    h * (c * y) * h⁻¹ ∈ ((d.AG : Set ↥d.G) * d.conjSat Ωx) ∩ (d.H : Set ↥d.G) := by
  have e : h * (c * y) * h⁻¹ = c * (h * y * h⁻¹) := by
    rw [← mul_assoc h, (Subgroup.mem_center_iff.mp (d.AG_le_center (d.AGH_le_AG hc)) h)]
    group
  refine ⟨?_, ?_⟩
  · rw [e]; exact Set.mul_mem_mul (d.AGH_le_AG hc) ⟨h, y, hy.1, rfl⟩
  · have hcH : c ∈ d.H := by obtain ⟨c', rfl⟩ := hc; exact diag_mem_H_aux d _
    exact d.H.mul_mem (d.H.mul_mem hh (d.H.mul_mem hcH hy.2)) (d.H.inv_mem hh)

end Inter

end GGPData

end GSpinGGP
