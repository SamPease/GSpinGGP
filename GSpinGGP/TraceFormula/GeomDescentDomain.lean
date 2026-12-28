/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DiagNbhdH
import GSpinGGP.TraceFormula.TxSlices

/-!
# Saturated geometric descent domains at `diag x`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate and `W` not a hyperbolic plane.
For the semisimple descent of `m_{geom}` at `diag x` (Thesis Prop. 12.3.1; Beuzart-Plessis,
Astérisque 418, §11.2 and Prop. 11.6.1, pp. 243 and 250–252), the geometric descent theorem
`mGeomS_descent_of_exists_descentDomain` (`TraceFormula/DescentMGeom.lean`) applies to any triple
`(ω', U, Ω)` satisfying its hypotheses — weaker than `IsDescentDomain`
(`IsDescentDomain.isGeomDescentDomain`): `U` only needs to be open in `T_x(F)` rather than in the
full centralizer `Z(x) ⊆ GSpin(W)(F)`, and the clauses `x ∈ U`, `diag x ∈ Ω`, `U` closed, `Ω` open
and invariant, and smallness are dropped.

For a product `G`-good domain `Ω_x = centProdSet Ω' Ω''` (`IsDiagProductDomain`) that is
sign-stable (`IsDiagSignDomain`), scalar-rigid (`IsDiagScalarDomain`), and diagonally stable on
`Ω'`, the saturated triple
```
(A_{G'_x}(F) · Ω', F^× · Ω'', A_G(F) · Ω_x^G)
```
satisfies these hypotheses (`IsGeomDescentDomain`) whenever `Ω'`, `Ω''` lie in sufficiently small
neighbourhoods of `1` in `G'_x(F)` and `x` in `T_x(F)` up to conjugation.  The set `F^× · Ω''` is
open in `T_x(F)` but in general not in `Z(x)` (for `x = 1` and `W = F⁴` it is not:
`Sanity/GeomDescentDomainAudit.lean`), so this triple need not be an `IsDescentDomain`.

* `GGPData.txSat`: `F^× · Ω''` inside `GSpin(W)(F)` (unified across all local fields).
* `GGPData.IsGeomDescentDomain`: the eleven hypotheses on `(ω', U, Ω)` of
  `mGeomS_descent_of_exists_descentDomain` (non-archimedean by nature: `ω'` is open and closed,
  and `Ω` is closed).
* `GGPData.IsDescentDomain.isGeomDescentDomain`: every `IsDescentDomain` is an
  `IsGeomDescentDomain`.
* `GGPData.IsGeomDescentDomain.mGeomS_descent`: feeds `IsGeomDescentDomain` into
  `mGeomS_descent_of_exists_descentDomain`.
* `GGPData.exists_nhds_isGeomDescentDomain_sat`: for small enough product good domains with sign,
  scalar, and diagonal stability, `(A_{G'_x}(F) · Ω', F^× · Ω'', A_G(F) · Ω_x^G)` satisfies
  `IsGeomDescentDomain`.
-/

noncomputable section

open CliffordAlgebra Filter Topology MeasureTheory
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

/-! ## 1. The `F^×`-saturation `txSat` in `GSpin(W)(F)` -/

section TxSat

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) (x : ↥(GSpin d.QW))

/-- The `F^×`-saturation `U = F^× · Ω''` of a subset `Ω'' ⊆ T_x(F)`, viewed as a subset of
`GSpin(W)(F)`.

Unified across all local fields `F`; in the non-archimedean descent domain below it is applied to
an invariant clopen subset `Ω'' ⊆ T_x(F)`. -/
def txSat (Ω'' : Set ↥(d.torusOf x)) : Set ↥(GSpin d.QW) :=
  {u | ∃ c : Fˣ, ∃ t ∈ Ω'', u = scalarGSpin d.QW c * (t : ↥(GSpin d.QW))}

variable {d x}

/-- Membership in `txSat` (unified). -/
theorem mem_txSat {Ω'' : Set ↥(d.torusOf x)} {u : ↥(GSpin d.QW)} :
    u ∈ d.txSat x Ω'' ↔ ∃ c : Fˣ, ∃ t ∈ Ω'', u = scalarGSpin d.QW c * (t : ↥(GSpin d.QW)) :=
  Iff.rfl

/-- Every element of `F^× · Ω''` lies in `T_x(F)` (unified). -/
theorem mem_torusOf_of_mem_txSat {Ω'' : Set ↥(d.torusOf x)} {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.txSat x Ω'') : u ∈ d.torusOf x := by
  obtain ⟨c, t, -, rfl⟩ := hu
  exact (d.torusOf x).mul_mem (d.txScalar x c).property t.property

/-- `Ω'' ⊆ F^× · Ω''` (unified). -/
theorem coe_mem_txSat {Ω'' : Set ↥(d.torusOf x)} {t : ↥(d.torusOf x)} (ht : t ∈ Ω'') :
    (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'' :=
  ⟨1, t, ht, by simp⟩

/-- `F^× · Ω''` is stable under multiplication by central scalars (unified). -/
theorem txSat_mul_scalarGSpin {Ω'' : Set ↥(d.torusOf x)} {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.txSat x Ω'') (c : Fˣ) : u * scalarGSpin d.QW c ∈ d.txSat x Ω'' := by
  obtain ⟨c₀, t, ht, rfl⟩ := hu
  refine ⟨c₀ * c, t, ht, ?_⟩
  rw [map_mul, mul_assoc, (scalarGSpin_commute d.QW c (t : ↥(GSpin d.QW))).symm.eq, mul_assoc]

/-- If `Ω''` is open in `T_x(F)`, then `F^× · Ω''` is open in `T_x(F)` (unified). -/
theorem isOpen_preimage_txSat {Ω'' : Set ↥(d.torusOf x)} (hΩ'' : IsOpen Ω'') :
    IsOpen (Subtype.val ⁻¹' d.txSat x Ω'' : Set ↥(d.torusOf x)) := by
  have heq : (Subtype.val ⁻¹' d.txSat x Ω'' : Set ↥(d.torusOf x)) =
      ⋃ c : Fˣ, (fun t : ↥(d.torusOf x) => d.txScalar x c⁻¹ * t) ⁻¹' Ω'' := by
    ext t
    simp only [Set.mem_preimage, Set.mem_iUnion, mem_txSat]
    constructor
    · rintro ⟨c, t₀, ht₀, ht⟩
      refine ⟨c, ?_⟩
      have hsub : t = d.txScalar x c * t₀ := Subtype.ext ht
      simpa [hsub, ← mul_assoc, ← map_mul] using ht₀
    · rintro ⟨c, hc⟩
      refine ⟨c, d.txScalar x c⁻¹ * t, hc, ?_⟩
      change (t : ↥(GSpin d.QW)) = scalarGSpin d.QW c * (scalarGSpin d.QW c⁻¹ * t)
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  rw [heq]
  exact isOpen_iUnion fun c => hΩ''.preimage (continuous_const.mul continuous_id)

/-- If `(Ω', Ω'')` is sign-stable (`IsDiagSignDomain`), then `F^× · Ω''` is stable under the maps
induced on `T_x(F)` by conjugation by `v ∈ GSpin(V)(F)` with
`v incl(x) v⁻¹ = ε incl(x)`.  Unified. -/
theorem mem_txSat_of_incl_eq_conj {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hs : d.IsDiagSignDomain hx Ω' Ω'') {v : ↥(GSpin d.QV)} {ε : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV ε * d.incl x) {u u' : ↥(GSpin d.QW)}
    (hu : u ∈ d.txSat x Ω'') (h : d.incl u' = v * d.incl u * v⁻¹) : u' ∈ d.txSat x Ω'' := by
  obtain ⟨c, t, ht, rfl⟩ := hu
  obtain ⟨t', ht', heq⟩ := hs.right v ε hv t ht
  have heq' : d.incl (t' : ↥(GSpin d.QW)) =
      scalarGSpin d.QV ε * (v * d.incl (t : ↥(GSpin d.QW)) * v⁻¹) := heq
  refine ⟨c * ε⁻¹, t', ht', d.incl_injective ?_⟩
  rw [h, map_mul, map_mul, incl_scalarGSpin, incl_scalarGSpin, heq', map_mul,
    mul_assoc (scalarGSpin d.QV c), ← mul_assoc (scalarGSpin d.QV ε⁻¹), ← map_mul,
    inv_mul_cancel, map_one, one_mul, ← mul_assoc v, ← (scalarGSpin_commute d.QV c v).eq]
  simp only [mul_assoc]

/-- If `(Ω', Ω'')` is sign-stable (`IsDiagSignDomain`), then `F^× · Ω''` is stable under
conjugation by `N^±(x) = {g ∈ GSpin(W)(F) : g x g⁻¹ = ±x}` (unified). -/
theorem txSat_conj_mem_of_isDiagSignDomain {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hs : d.IsDiagSignDomain hx Ω' Ω'') {g : ↥(GSpin d.QW)}
    (hg : g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1))
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.txSat x Ω'') : g * u * g⁻¹ ∈ d.txSat x Ω'' := by
  obtain ⟨ε, hε⟩ : ∃ ε : Fˣ, d.incl g * d.incl x * (d.incl g)⁻¹ =
      scalarGSpin d.QV ε * d.incl x := by
    rcases hg with h | h
    · exact ⟨1, by rw [map_one, one_mul, ← map_inv, ← map_mul, ← map_mul, h]⟩
    · refine ⟨-1, ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul, h, map_mul, incl_scalarGSpin,
        (scalarGSpin_commute d.QV (-1) (d.incl x)).symm.eq]
  exact mem_txSat_of_incl_eq_conj hs hε hu (by rw [map_mul, map_mul, map_inv])

end TxSat

/-! ## 2. `IsGeomDescentDomain` and the descent theorem -/

section GeomDescentDomain

/-- The hypotheses on `(ω', U, Ω)` of `mGeomS_descent_of_exists_descentDomain`
(`TraceFormula/DescentMGeom.lean`; Thesis Prop. 12.1.1(i), (12.1.7); Beuzart-Plessis, Astérisque
418, §11.2, (11.2.11), p. 243).  Weaker than `IsDescentDomain`
(`IsDescentDomain.isGeomDescentDomain`): `U` is required to be open in `T_x(F)` only, not in the
full centralizer `Z(x) ⊆ GSpin(W)(F)`, which can fail for `F^× · Ω''`; and the clauses `x ∈ U`,
`diag x ∈ Ω`, `U` closed, `Ω` open and invariant, and smallness are dropped.  Together with
semisimplicity of `x`, its algebraic clauses supply `DescentDomainProps`
(`TraceFormula/DescentClassMatch.lean`).

Non-archimedean by nature (`isInvariantClopen_left` requires `ω'` to be open and closed so that
its indicator cuts quasi-characters, and `isClosed` requires `Ω` to be closed); over `ℝ` and `ℂ`
the counterpart uses completely invariant open sets paired with smooth cutoff functions instead of
indicator functions. -/
structure IsGeomDescentDomain {F : Type} [NontriviallyNormedField F] [LocalField F]
    [IsUltrametricDist F] (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (ω' : Set ↥(d.restrictFix x hx).G) (U : Set ↥(GSpin d.QW)) (Ω : Set ↥d.G) : Prop where
  isInvariantClopen_left : IsInvariantClopen (d.restrictFix x hx) ω'
  one_mem : (1 : ↥(d.restrictFix x hx).G) ∈ ω'
  isOpen_right : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x))
  scalar_mem : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U
  conj_mem : ∀ g : ↥(GSpin d.QW),
    (g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)) →
    ∀ u ∈ U, g * u * g⁻¹ ∈ U
  isClosed : IsClosed Ω
  fix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x ∧ deltaGGP d u = deltaGGP d x
  cover : ∀ t : ↥(GSpin d.QW), d.diag t ∈ Ω →
    ∃ (g : ↥(GSpin d.QW)) (c : Fˣ) (y' : ↥(GSpin (d.restrictFix x hx).QW))
      (u : ↥(GSpin d.QW)), u ∈ U ∧ u ∈ d.torusOf x ∧ (d.restrictFix x hx).diag y' ∈ ω' ∧
      g * t * g⁻¹ = GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u *
        scalarGSpin d.QW c
  rigid : ∀ (y'₁ y'₂ : ↥(GSpin (d.restrictFix x hx).QW)) (u₁ u₂ : ↥(GSpin d.QW)),
    u₁ ∈ U → u₁ ∈ d.torusOf x → (d.restrictFix x hx).diag y'₁ ∈ ω' →
    u₂ ∈ U → u₂ ∈ d.torusOf x → (d.restrictFix x hx).diag y'₂ ∈ ω' →
    ∀ (g : ↥(GSpin d.QW)) (c : Fˣ),
      g * (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₁ * u₁) * g⁻¹ =
        GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₂ * u₂ * scalarGSpin d.QW c →
      g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)
  twist : ∀ g : ↥(GSpin d.QW),
    (g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)) →
    ∀ y'₁ y'₂ : ↥(GSpin (d.restrictFix x hx).QW),
      g * GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₁ * g⁻¹ =
        GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₂ →
      (d.restrictFix x hx).diag y'₁ ∈ ω' → (d.restrictFix x hx).diag y'₂ ∈ ω'
  transport : ∀ (y' : ↥(GSpin (d.restrictFix x hx).QW)) (u : ↥(GSpin d.QW)),
    u ∈ U → u ∈ d.torusOf x → (d.restrictFix x hx).diag y' ∈ ω' →
    (∀ g : ↥d.G,
      g * d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
        d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) * g →
      g * d.diag x = d.diag x * g) ∧
    weylDisc d.lie ((d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) :
        ↥d.G) : d.ambientˣ) =
      weylDisc (d.restrictFix x hx).lie (((d.restrictFix x hx).diag y' :
          ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) *
        weylDisc d.lie ((d.diag u : ↥d.G) : d.ambientˣ)

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- Every `IsDescentDomain` satisfies `IsGeomDescentDomain` (non-archimedean). -/
theorem IsDescentDomain.isGeomDescentDomain {N : Set ↥(GSpin d.QW)}
    {N' ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)} {Ω : Set ↥d.G}
    (h : d.IsDescentDomain hx N N' ω' U Ω) : d.IsGeomDescentDomain hx ω' U Ω := by
  obtain ⟨h1, h2, -, -, -, h6, h7, h8, h9, -, h11, h12, h13, h14, h15, -⟩ := h
  exact ⟨h1, h2, h6, h7, h8, h9.2.1, h11, h12, h13, h14, h15⟩

open Classical in
/-- **`IsGeomDescentDomain` feeds `mGeomS_descent_of_exists_descentDomain`**: for any
`(ω', U, Ω)` satisfying `IsGeomDescentDomain`, every `θ ∈ QC(G, χ⁻¹)` vanishing on regular
elements off `Ω` obeys the semisimple descent identity for `m_{geom,s}` at every `s > 0`
(Thesis Prop. 12.1.1(i), (12.1.7); Beuzart-Plessis, Astérisque 418, §11.2, (11.2.11)).

Non-archimedean (real/complex counterpart: the same descent identity with smooth cutoffs on
completely invariant open sets in place of `ω'.indicator`). -/
theorem IsGeomDescentDomain.mGeomS_descent
    {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)} {Ω : Set ↥d.G}
    (h : d.IsGeomDescentDomain hx ω' U Ω)
    (ψ : NontrivialAddChar F)
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    (hθ0 : ∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0)
    {s : ℝ} (hs : 0 < s) :
    mGeomS ψ d θ s =
      ((Nat.card (d.pmQuot x) : ℂ))⁻¹ * ((deltaGGP d x ^ (s - 1 / 2) : ℝ) : ℂ) *
        ∑' cl : d.TxGammaClass x U, ((d.txWeylCard x U cl : ℂ))⁻¹ *
          letI : MeasurableSpace (d.TorusQuot (Quot.out cl).val) := borel _
          haveI : BorelSpace (d.TorusQuot (Quot.out cl).val) := ⟨rfl⟩
          ∫ q : d.TorusQuot (Quot.out cl).val,
            (if ((Quotient.out q : ↥(Quot.out cl).val) : ↥(GSpin d.QW)) ∈ U ∧
                d.IsGammaElt (Quotient.out q : ↥(Quot.out cl).val) ∧
                d.torusOf (Quotient.out q : ↥(Quot.out cl).val) = (Quot.out cl).val then
              (Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥(Quot.out cl).val) : ↥d.G) :
                d.ambientˣ)) : ℂ)
            else 0) *
              mGeomS ψ (d.restrictFix x hx)
                (ω'.indicator fun g' =>
                  θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥(Quot.out cl).val))) s
            ∂(probHaar (d.TorusQuot (Quot.out cl).val)) :=
  d.mGeomS_descent_of_exists_descentDomain hx ψ hxss hθ h.isInvariantClopen_left h.one_mem
    h.isOpen_right h.scalar_mem h.conj_mem h.isClosed hθ0 h.fix h.cover h.rigid h.twist
    h.transport hs

/-! ## 3. Saturated product good domains satisfy `IsGeomDescentDomain` -/

omit [IsUltrametricDist F] in
/-- `diag g ∈ Z̃_G(diag x)` and `P(g)` commutes with `P(x)` whenever `g x g⁻¹ = ±x`. -/
private theorem diag_mem_centralizerModAG_and_commute_specP {g : ↥(GSpin d.QW)}
    (hg : g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)) :
    d.diag g ∈ d.centralizerModAG (d.diag x) ∧ Commute (specP d.QW g) (specP d.QW x) := by
  have h1 : ∃ ε : Fˣ, g * x * g⁻¹ = scalarGSpin d.QW ε * x := by
    rcases hg with h | h
    · exact ⟨1, by rw [h, map_one, one_mul]⟩
    · exact ⟨-1, h.trans (scalarGSpin_commute d.QW (-1) x).symm.eq⟩
  obtain ⟨ε, hε⟩ := h1
  refine ⟨?_, ?_⟩
  · rw [mem_centralizerModAG_iff]
    refine ⟨d.scalarPair ε ε, d.scalarPair_mem_AG ε ε, ?_⟩
    rw [← d.diag_scalarGSpin, ← map_mul, ← map_inv, ← map_mul, ← map_mul, hε]
  · have hP := specP_conj_eq_of_eq_scalarGSpin_mul hε
    rw [map_mul, map_mul, map_inv] at hP
    exact mul_inv_eq_iff_eq_mul.mp hP

omit [IsUltrametricDist F] in
/-- Twist stability of `A_{G'_x}(F) · Ω'` under `N^±(x)` from `IsDiagSignDomain`. -/
private theorem twist_AG_mul_of_isDiagSignDomain
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hs : d.IsDiagSignDomain hx Ω' Ω'') {g : ↥(GSpin d.QW)}
    (hg : g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1))
    {y'₁ y'₂ : ↥(GSpin (d.restrictFix x hx).QW)}
    (heq : g * GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₁ * g⁻¹ =
      GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₂)
    (h1 : (d.restrictFix x hx).diag y'₁ ∈ ((d.restrictFix x hx).AG : Set _) * Ω') :
    (d.restrictFix x hx).diag y'₂ ∈ ((d.restrictFix x hx).AG : Set _) * Ω' := by
  obtain ⟨hdg, hcomm⟩ := diag_mem_centralizerModAG_and_commute_specP (d := d) hg
  obtain ⟨α, -, hα⟩ := d.exists_twist_fixEmbed hx hcomm
  have hy₂ : (d.restrictFix x hx).diag y'₂ = α ((d.restrictFix x hx).diag y'₁) := by
    apply d.fixEmbed_injective hx
    rw [hα, fixEmbed_diag_eq, fixEmbed_diag_eq, ← map_inv, ← map_mul, ← map_mul, heq]
  obtain ⟨a', ha', g', hg', hda⟩ := h1
  rw [hy₂, ← hda, map_mul]
  refine Set.mul_mem_mul (d.twist_mem_AG hx hα ha') ?_
  obtain ⟨g'', hg'', hgg''⟩ := hs.left (d.diag g) hdg g' hg'
  have hαg : α g' = g'' := d.fixEmbed_injective hx ((hα g').trans hgg''.symm)
  rwa [hαg]

omit [IsUltrametricDist F] in
/-- Covering clause for `(A_{G'_x}(F) · Ω', F^× · Ω'', A_G(F) · Ω_x^G)`. -/
private theorem cover_sat_of_isDiagScalarDomain (hW : ¬ IsHypPlane d.QW)
    {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'')
    (hdiag : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω')
    {t : ↥(GSpin d.QW)}
    (ht : d.diag t ∈ (d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω'')) :
    ∃ (g : ↥(GSpin d.QW)) (c : Fˣ) (y' : ↥(GSpin (d.restrictFix x hx).QW))
      (u : ↥(GSpin d.QW)), u ∈ d.txSat x Ω'' ∧ u ∈ d.torusOf x ∧
      (d.restrictFix x hx).diag y' ∈ ((d.restrictFix x hx).AG : Set _) * Ω' ∧
      g * t * g⁻¹ = GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u *
        scalarGSpin d.QW c := by
  obtain ⟨h, -, a, ⟨c, rfl⟩, y, hy, heq⟩ :=
    diag_mem_AG_mul_conjSat hW (fun _ hy => diag_fst_mem_centProdSet hdiag hy) ht
  rw [hc.centProdSet_inter_H] at hy
  obtain ⟨⟨h', u₀⟩, ⟨⟨hh'Ω, -⟩, hu₀⟩, rfl⟩ := hy
  refine ⟨(d.fst h)⁻¹, c, (d.restrictFix x hx).fst h', (u₀ : ↥(GSpin d.QW)),
    coe_mem_txSat hu₀, u₀.property,
    ⟨1, (d.restrictFix x hx).AG.one_mem, _, hdiag h' hh'Ω, one_mul _⟩, ?_⟩
  have hfst := congrArg d.fst heq
  simp only [map_mul, map_inv, MonoidHom.comp_apply, fst_diag, fst_fixEmbed] at hfst
  have hcomm := (scalarGSpin_commute d.QW c
    (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg ((d.restrictFix x hx).fst h') *
      (u₀ : ↥(GSpin d.QW)))).eq
  rw [hfst, ← hcomm]
  group

variable (d)

/-- **Saturated product good domains are geometric descent domains** (Thesis Prop. 12.3.1;
Beuzart-Plessis, Astérisque 418, proof of Prop. 11.6.1, pp. 250–252).  For `x` semisimple with
`W'_x` nondegenerate and `W` not a hyperbolic plane, there are neighbourhoods `M' ∋ 1` in `G'_x(F)`
and `M'' ∋ x` in `T_x(F)` such that for every product `G`-good domain `(Ω', Ω'')` inside
`(M, M', M'')` (for any `M`) that is sign-stable, scalar-rigid, and diagonally stable on `Ω'`,
the saturated triple `(A_{G'_x}(F) · Ω', F^× · Ω'', A_G(F) · Ω_x^G)` satisfies
`IsGeomDescentDomain` and therefore feeds `mGeomS_descent_of_exists_descentDomain`.

Proof: take a descent domain `(ω'₀, U₀, Ω₀)` from `exists_descentDomain` and set `M' = ω'₀`,
`M'' = Subtype.val ⁻¹' U₀`.  Conjugation- and scalar-invariance of `(ω'₀, U₀)` give
`A_{G'_x}(F) · Ω' ⊆ ω'₀` and `F^× · Ω'' ⊆ U₀`, so `fix`, `rigid` and `transport` pass directly to
the smaller sets; clopenness comes from `isInvariantClopen_AG_mul_left`, covering from
`diag_mem_AG_mul_conjSat` and `centProdSet_inter_H`, and `conj_mem`/`twist` from
`IsDiagSignDomain`.

Non-archimedean (real/complex counterpart: small product completely invariant open neighbourhoods
at `diag x` satisfying the hypotheses of Beuzart-Plessis, Prop. 11.2.1(ii)). -/
theorem exists_nhds_isGeomDescentDomain_sat (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW : ¬ IsHypPlane d.QW) :
    ∃ M' ∈ 𝓝 (1 : ↥(d.restrictFix x hx).G),
      ∃ M'' ∈ 𝓝 (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)),
      ∀ {M : Set ↥d.G} {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G}
        {Ω'' : Set ↥(d.torusOf x)},
        d.IsDiagProductDomain hx M M' M'' Ω' Ω'' → d.IsDiagSignDomain hx Ω' Ω'' →
        d.IsDiagScalarDomain hx C Ω' Ω'' →
        (∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω') →
        d.IsGeomDescentDomain hx (((d.restrictFix x hx).AG : Set _) * Ω')
          (d.txSat x Ω'') ((d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω'')) := by
  obtain ⟨ω'₀, U₀, Ω₀, hD⟩ := d.exists_isDescentDomain hx hxss hW univ_mem univ_mem
  have hG₀ := hD.isGeomDescentDomain
  have hxU₀ : x ∈ U₀ := hD.2.2.1
  refine ⟨ω'₀, hG₀.isInvariantClopen_left.1.mem_nhds hG₀.one_mem, Subtype.val ⁻¹' U₀,
    hG₀.isOpen_right.mem_nhds hxU₀, fun {M C Ω' Ω''} hP hs hc hdiag => ?_⟩
  -- `A_{G'_x}(F) · Ω' ⊆ ω'₀` via `IsDiagProductDomain.left_subset` and `A_{G'_x}`-stability
  have hsub' : ((d.restrictFix x hx).AG : Set _) * Ω' ⊆ ω'₀ := by
    rintro _ ⟨a', ha', g', hg', rfl⟩
    exact hG₀.isInvariantClopen_left.2.2.2 ⟨a', ha'⟩ g'
      (hP.left_subset subset_rfl hG₀.isInvariantClopen_left.2.2.1 hg')
  -- `F^× · Ω'' ⊆ U₀` via `IsDiagProductDomain.right_subset` and `F^×`-stability
  have hsubU : d.txSat x Ω'' ⊆ U₀ := by
    rintro _ ⟨c, t, ht, rfl⟩
    have ht₀ : (t : ↥(GSpin d.QW)) ∈ U₀ :=
      hP.right_subset subset_rfl (fun s _ h =>
        hG₀.conj_mem s (Or.inl (mul_inv_eq_iff_eq_mul.mpr
          (Subgroup.mem_centralizer_singleton_iff.mp s.2.1))) _ h) ht
    rw [(scalarGSpin_commute d.QW c (t : ↥(GSpin d.QW))).eq]
    exact hG₀.scalar_mem _ ht₀ c
  exact
    { isInvariantClopen_left := d.isInvariantClopen_AG_mul_left hx hP
      one_mem := ⟨1, (d.restrictFix x hx).AG.one_mem, 1, hP.one_mem_left, one_mul 1⟩
      isOpen_right := isOpen_preimage_txSat hP.isOpen_right
      scalar_mem := fun _ hu c => txSat_mul_scalarGSpin hu c
      conj_mem := fun _ hg _ hu => txSat_conj_mem_of_isDiagSignDomain hs hg hu
      isClosed := hP.isInvariantClopen.2.1
      fix := fun u hu huT => hG₀.fix u (hsubU hu) huT
      cover := fun _ ht => cover_sat_of_isDiagScalarDomain hW hc hdiag ht
      rigid := fun y'₁ y'₂ u₁ u₂ hu₁ hu₁T hy'₁ hu₂ hu₂T hy'₂ g c heq =>
        hG₀.rigid y'₁ y'₂ u₁ u₂ (hsubU hu₁) hu₁T (hsub' hy'₁) (hsubU hu₂) hu₂T (hsub' hy'₂)
          g c heq
      twist := fun _ hg _ _ heq h1 => twist_AG_mul_of_isDiagSignDomain hs hg heq h1
      transport := fun y' u hu huT hy' => hG₀.transport y' u (hsubU hu) huT (hsub' hy') }

end GeomDescentDomain

end GGPData

end GSpinGGP
