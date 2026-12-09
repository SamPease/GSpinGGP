/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DiagNbhdSignCore
import GSpinGGP.Foundations.UnitsBall

/-!
# Product good domains at `diag x` and the central scalars

`G_x = G'_x × T_x × T_x / {((c₁, c₂), c₁⁻¹, c₂⁻¹)}` (`centProd`): unlike the direct product
`G_x = G'_x × G''_x` of Beuzart-Plessis (Astérisque 418, proof of Prop 11.6.1, p. 250), the
central scalars `(c₁, c₂)` move between the factors.  This file fixes a compact open subgroup
`C ≤ F^×` with `-1 ∉ C` and asks the factors to be stable under it and rigid for it
(`IsDiagScalarDomain`, auxiliary).  Then:

* `IsDiagScalarDomain.scalarPair_mul_mem`, `IsDiagScalarDomain.mem_of_scalarPair_mul_mem`:
  `Ω_x = centProdSet Ω' Ω''` is stable under `(c₁, c₂)`, `cᵢ ∈ C`, and `(a₁, a₂) Ω_x ∩ Ω_x ≠ ∅`
  forces `aᵢ ∈ C`;
* `mul_mem_conjSat_iff`: for `y ∈ Ω_x` and `a ∈ A_G(F)` (no hyperbolic planes), `a y` lies in
  the `G(F)`-saturation of `Ω_x` iff `a ∈ (ε₁, ε₂)(C × C)` for the sign `(ε₁, ε₂)` of some
  `w ∈ Z̃_G(diag x)`; the sign cosets are disjoint (`sign_eq_of_scalarPair_mul_eq`);
* `exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain`: such domains exist inside
  any neighbourhoods (`F` non-archimedean).  Rigidity comes from the traces `tr(L_g)` of left
  multiplication on the Clifford algebras (`gspinTrace`), which scale by `c` under `g ↦ c g`,
  are conjugation invariant and equal `dim C(W) ≠ 0` at `1`.
-/

noncomputable section

open Filter Topology Pointwise Set

namespace GSpinGGP

section Trace

variable {F : Type} [NontriviallyNormedField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- `tr(L_g)`, the trace of left multiplication by `g ∈ GSpin(Q)(F)` on `C(Q)`. -/
def gspinTrace (Q : QuadraticForm F V) (g : GSpin Q) : F :=
  cliffTrace Q ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)

/-- `tr(L_{c g}) = c tr(L_g)` for a scalar `c`. -/
theorem gspinTrace_scalarGSpin_mul (Q : QuadraticForm F V) (c : Fˣ) (g : GSpin Q) :
    gspinTrace Q (scalarGSpin Q c * g) = c * gspinTrace Q g := by
  rw [gspinTrace, coe_scalarGSpin_mul, cliffTrace_smul]
  rfl

/-- `tr(L_{h g h⁻¹}) = tr(L_g)`. -/
theorem gspinTrace_conj (Q : QuadraticForm F V) (h g : GSpin Q) :
    gspinTrace Q (h * g * h⁻¹) = gspinTrace Q g :=
  cliffTrace_mul_mul_of_mul_eq_one Q _ (by
    rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl)

/-- `tr(L_1) = dim C(Q)`. -/
theorem gspinTrace_one [LocalField F] (Q : QuadraticForm F V) :
    gspinTrace Q 1 = (Module.finrank F (CliffordAlgebra Q) : F) :=
  cliffTrace_one Q

/-- `tr(L_1) ≠ 0`. -/
theorem gspinTrace_one_ne_zero [LocalField F] (Q : QuadraticForm F V) : gspinTrace Q 1 ≠ 0 := by
  rw [gspinTrace_one]; exact cast_finrank_cliffordAlgebra_ne_zero Q

/-- `g ↦ tr(L_g)` is continuous. -/
theorem continuous_gspinTrace (Q : QuadraticForm F V) : Continuous (gspinTrace Q) :=
  (IsModuleTopology.continuous_of_linearMap
    ((LinearMap.trace F (CliffordAlgebra Q)) ∘ₗ (LinearMap.mul F (CliffordAlgebra Q)))).comp
    (Units.continuous_val.comp continuous_subtypeVal)

/-- The scalars `c ↦ c` of `GSpin(Q)(F)` are injective (compare traces). -/
theorem scalarGSpin_injective [LocalField F] (Q : QuadraticForm F V) :
    Function.Injective (scalarGSpin Q) := by
  intro a b h
  have e := congrArg (gspinTrace Q) (congrArg (· * (1 : GSpin Q)) h)
  simp only [gspinTrace_scalarGSpin_mul] at e
  exact Units.ext (mul_right_cancel₀ (gspinTrace_one_ne_zero Q) e)

/-- **The trace ball** `{g : ‖tr(L_{a g}) - tr(L_1)‖ < r ‖tr(L_1)‖}` in `GSpin(Q)(F)`. -/
def gspinTraceBall (Q : QuadraticForm F V) (a : GSpin Q) (r : ℝ) : Set (GSpin Q) :=
  {g | ‖gspinTrace Q (a * g) - gspinTrace Q 1‖ < r * ‖gspinTrace Q 1‖}

/-- `a⁻¹` lies in the trace ball of `a`. -/
theorem inv_mem_gspinTraceBall [LocalField F] (Q : QuadraticForm F V) (a : GSpin Q) {r : ℝ}
    (h0 : 0 < r) :
    a⁻¹ ∈ gspinTraceBall Q a r := by
  change ‖gspinTrace Q (a * a⁻¹) - gspinTrace Q 1‖ < r * ‖gspinTrace Q 1‖
  rw [mul_inv_cancel, sub_self, norm_zero]
  exact mul_pos h0 (norm_pos_iff.2 (gspinTrace_one_ne_zero Q))

/-- The trace ball of `a` is stable under conjugation by elements commuting with `a`. -/
theorem conj_mem_gspinTraceBall (Q : QuadraticForm F V) {a h g : GSpin Q} (hh : Commute h a)
    {r : ℝ} (hg : g ∈ gspinTraceBall Q a r) : h * g * h⁻¹ ∈ gspinTraceBall Q a r := by
  have e : a * (h * g * h⁻¹) = h * (a * g) * h⁻¹ := by
    rw [← mul_assoc a, ← mul_assoc a, hh.symm.eq]; group
  change ‖gspinTrace Q (a * (h * g * h⁻¹)) - _‖ < _
  rw [e, gspinTrace_conj]
  exact hg

/-- The trace ball of `a` is open. -/
theorem isOpen_gspinTraceBall (Q : QuadraticForm F V) (a : GSpin Q) (r : ℝ) :
    IsOpen (gspinTraceBall Q a r) :=
  isOpen_lt (((continuous_gspinTrace Q).comp (continuous_const.mul continuous_id)).sub
    continuous_const).norm continuous_const

variable [IsUltrametricDist F]

/-- The trace ball of `a` is closed (`F` non-archimedean). -/
theorem isClosed_gspinTraceBall (Q : QuadraticForm F V) (a : GSpin Q) (r : ℝ) :
    IsClosed (gspinTraceBall Q a r) := by
  have e : gspinTraceBall Q a r = (fun g => gspinTrace Q (a * g)) ⁻¹'
      Metric.ball (gspinTrace Q 1) (r * ‖gspinTrace Q 1‖) := by
    ext g; simp [gspinTraceBall, dist_eq_norm]
  rw [e]
  exact (IsUltrametricDist.isClosed_ball _ _).preimage
    ((continuous_gspinTrace Q).comp (continuous_const.mul continuous_id))

/-- Multiplying by a scalar `c` with `‖c - 1‖ < r ≤ 1` preserves the trace ball. -/
theorem scalarGSpin_mul_mem_gspinTraceBall (Q : QuadraticForm F V) {a g : GSpin Q} {r : ℝ}
    (hr : r ≤ 1) {c : Fˣ} (hc : ‖(c : F) - 1‖ < r) (hg : g ∈ gspinTraceBall Q a r) :
    scalarGSpin Q c * g ∈ gspinTraceBall Q a r := by
  change ‖gspinTrace Q (a * (scalarGSpin Q c * g)) - _‖ < _
  rw [← mul_assoc, (Subgroup.mem_center_iff.mp (scalarGSpin_mem_center Q c) a), mul_assoc,
    gspinTrace_scalarGSpin_mul]
  exact norm_mul_sub_lt_of_mem_ball hr hc hg

/-- **Rigidity**: if `g` and `c g` lie in the trace ball, `r ≤ 1`, then `‖c - 1‖ < r`. -/
theorem norm_sub_one_lt_of_mem_gspinTraceBall (Q : QuadraticForm F V) {a g : GSpin Q}
    {r : ℝ} (hr : r ≤ 1) {c : Fˣ} (hg : g ∈ gspinTraceBall Q a r)
    (hcg : scalarGSpin Q c * g ∈ gspinTraceBall Q a r) : ‖(c : F) - 1‖ < r := by
  change ‖gspinTrace Q (a * (scalarGSpin Q c * g)) - _‖ < _ at hcg
  rw [← mul_assoc, (Subgroup.mem_center_iff.mp (scalarGSpin_mem_center Q c) a), mul_assoc,
    gspinTrace_scalarGSpin_mul] at hcg
  exact norm_sub_one_lt_of_mem_ball hr hg hcg

end Trace

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Defs

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

variable (d) in
/-- **Scalar stability and rigidity of the factors** for a subgroup `C ≤ F^×`: `C` is compact
and open with `-1 ∉ C`; `Ω'` is stable under the scalar pairs `(c₁, c₂)` of `G'_x(F)`,
`cᵢ ∈ C`, and `Ω''` under `C`; and conversely `(c₁, c₂) Ω' ∩ Ω' ≠ ∅` forces `cᵢ ∈ C`, and
`c Ω'' ∩ Ω'' ≠ ∅` forces `c ∈ C`.  Auxiliary: in Beuzart-Plessis, Astérisque 418, p. 250–251,
`G_x = G'_x × G''_x` is a direct product and `Ω_x ∩ H_x(F) = (Ω'_x ∩ H'_x(F)) × Ω''_x` holds as
printed; for `GSpin` the central scalars move between the factors of `centProd`, and these
clauses restore that identity and give the compact part of `A_G(F)` acting on `Ω_x`. -/
structure IsDiagScalarDomain (C : Subgroup Fˣ) (Ω' : Set ↥(d.restrictFix x hx).G)
    (Ω'' : Set ↥(d.torusOf x)) : Prop where
  isOpen_scalars : IsOpen (C : Set Fˣ)
  isCompact_scalars : IsCompact (C : Set Fˣ)
  neg_one_notMem : (-1 : Fˣ) ∉ C
  scalarPair_mul_mem_left : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ g' ∈ Ω',
    (d.restrictFix x hx).scalarPair c₁ c₂ * g' ∈ Ω'
  txScalar_mul_mem_right : ∀ c ∈ C, ∀ t ∈ Ω'', d.txScalar x c * t ∈ Ω''
  mem_of_scalarPair_mul_mem_left : ∀ c₁ c₂ : Fˣ, ∀ g' ∈ Ω',
    (d.restrictFix x hx).scalarPair c₁ c₂ * g' ∈ Ω' → c₁ ∈ C ∧ c₂ ∈ C
  mem_of_txScalar_mul_mem_right : ∀ c : Fˣ, ∀ t ∈ Ω'', d.txScalar x c * t ∈ Ω'' → c ∈ C

/-- `(c₁, c₂) · centProd(g', t₁, t₂) = centProd(g', c₁ t₁, c₂ t₂)`. -/
theorem scalarPair_mul_centProd (c₁ c₂ : Fˣ) (g' : ↥(d.restrictFix x hx).G)
    (t₁ t₂ : ↥(d.torusOf x)) :
    d.scalarPair c₁ c₂ * d.centProd hx (g', (t₁, t₂)) =
      d.centProd hx (g', (d.txScalar x c₁ * t₁, d.txScalar x c₂ * t₂)) := by
  rw [centProd_apply, centProd_apply, ← mul_assoc,
    ← (Subgroup.mem_center_iff.mp (d.AG_le_center (d.scalarPair_mem_AG c₁ c₂)) _), mul_assoc]
  congr 1
  rw [scalarPair, ← map_mul, Prod.mk_mul_mk, Subgroup.coe_mul, Subgroup.coe_mul, coe_txScalar,
    coe_txScalar, map_mul, incl_scalarGSpin]

/-- `(a₁, a₂) (c₁, c₂) = (a₁ c₁, a₂ c₂)`. -/
theorem scalarPair_mul_scalarPair (a₁ a₂ c₁ c₂ : Fˣ) :
    d.scalarPair a₁ a₂ * d.scalarPair c₁ c₂ = d.scalarPair (a₁ * c₁) (a₂ * c₂) := by
  rw [scalarPair, scalarPair, scalarPair, ← map_mul, Prod.mk_mul_mk, map_mul, map_mul]

/-- `(c₁, c₂) ↦ (c₁, c₂) ∈ G(F)` is injective. -/
theorem scalarPair_injective {a₁ a₂ c₁ c₂ : Fˣ} (h : d.scalarPair a₁ a₂ = d.scalarPair c₁ c₂) :
    a₁ = c₁ ∧ a₂ = c₂ :=
  ⟨scalarGSpin_injective d.QW (congrArg d.fst h), scalarGSpin_injective d.QV (congrArg d.snd h)⟩

omit [LocalField F] in
/-- **Disjointness of the sign cosets**: for a subgroup `C ∌ -1`, `ε c = ε' c'` with signs
`ε, ε' = ±1` and `c, c' ∈ C` forces `ε = ε'`. -/
theorem sign_eq_of_mul_eq {C : Subgroup Fˣ} (hC : (-1 : Fˣ) ∉ C) {ε ε' c c' : Fˣ}
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) (hc : c ∈ C) (hc' : c' ∈ C)
    (h : ε * c = ε' * c') : ε = ε' := by
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
  · rfl
  · exfalso; apply hC
    have : (-1 : Fˣ) = c * c'⁻¹ := by rw [one_mul] at h; rw [h]; group
    rw [this]; exact C.mul_mem hc (C.inv_mem hc')
  · exfalso; apply hC
    have : (-1 : Fˣ) = c' * c⁻¹ := by rw [one_mul] at h; rw [← h]; group
    rw [this]; exact C.mul_mem hc' (C.inv_mem hc)
  · rfl

/-- **Disjointness of the sign cosets in `A_G(F)`**: `(ε₁, ε₂)(c₁, c₂) = (ε'₁, ε'₂)(c'₁, c'₂)` with
signs `±1` and `cᵢ, c'ᵢ ∈ C ∌ -1` forces `(ε₁, ε₂) = (ε'₁, ε'₂)`. -/
theorem sign_eq_of_scalarPair_mul_eq {C : Subgroup Fˣ} (hC : (-1 : Fˣ) ∉ C)
    {ε₁ ε₂ ε'₁ ε'₂ c₁ c₂ c'₁ c'₂ : Fˣ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hε'₁ : ε'₁ = 1 ∨ ε'₁ = -1) (hε'₂ : ε'₂ = 1 ∨ ε'₂ = -1) (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hc'₁ : c'₁ ∈ C) (hc'₂ : c'₂ ∈ C)
    (h : d.scalarPair ε₁ ε₂ * d.scalarPair c₁ c₂ = d.scalarPair ε'₁ ε'₂ * d.scalarPair c'₁ c'₂) :
    ε₁ = ε'₁ ∧ ε₂ = ε'₂ := by
  rw [scalarPair_mul_scalarPair, scalarPair_mul_scalarPair] at h
  obtain ⟨h₁, h₂⟩ := scalarPair_injective h
  exact ⟨sign_eq_of_mul_eq hC hε₁ hε'₁ hc₁ hc'₁ h₁, sign_eq_of_mul_eq hC hε₂ hε'₂ hc₂ hc'₂ h₂⟩

variable {hx}

/-- `Ω_x` is stable under the scalar pairs `(c₁, c₂)`, `cᵢ ∈ C`. -/
theorem IsDiagScalarDomain.scalarPair_mul_mem {C : Subgroup Fˣ}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (h : d.IsDiagScalarDomain hx C Ω' Ω'') {c₁ c₂ : Fˣ} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    {y : ↥d.G} (hy : y ∈ d.centProdSet hx Ω' Ω'') :
    d.scalarPair c₁ c₂ * y ∈ d.centProdSet hx Ω' Ω'' := by
  obtain ⟨⟨g', t₁, t₂⟩, ⟨hg', ht₁, ht₂⟩, rfl⟩ := hy
  exact ⟨(g', (d.txScalar x c₁ * t₁, d.txScalar x c₂ * t₂)),
    ⟨hg', h.txScalar_mul_mem_right c₁ hc₁ t₁ ht₁, h.txScalar_mul_mem_right c₂ hc₂ t₂ ht₂⟩,
    (scalarPair_mul_centProd hx c₁ c₂ g' t₁ t₂).symm⟩

/-- **Rigidity of `Ω_x` for the scalar pairs**: `(a₁, a₂) y ∈ Ω_x` with `y ∈ Ω_x` forces
`aᵢ ∈ C` (through the kernel of `centProd`). -/
theorem IsDiagScalarDomain.mem_of_scalarPair_mul_mem {C : Subgroup Fˣ}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (h : d.IsDiagScalarDomain hx C Ω' Ω'') {a₁ a₂ : Fˣ} {y : ↥d.G}
    (hy : y ∈ d.centProdSet hx Ω' Ω'') (hay : d.scalarPair a₁ a₂ * y ∈ d.centProdSet hx Ω' Ω'') :
    a₁ ∈ C ∧ a₂ ∈ C := by
  obtain ⟨⟨g', t₁, t₂⟩, ⟨hg', ht₁, ht₂⟩, rfl⟩ := hy
  obtain ⟨q, ⟨hq₁, hq₂, hq₃⟩, e⟩ := hay
  rw [scalarPair_mul_centProd] at e
  set p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)) :=
    (g', (d.txScalar x a₁ * t₁, d.txScalar x a₂ * t₂)) with hp
  have hk : d.centProd hx (p⁻¹ * q) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
  obtain ⟨⟨c₁, c₂⟩, hc⟩ := exists_eq_centProdKer hx hk
  have hq : q = p * d.centProdKer hx (c₁, c₂) := by rw [← hc]; group
  rw [hq] at hq₁ hq₂ hq₃
  simp only [hp, centProdKer, Prod.mk_mul_mk] at hq₁ hq₂ hq₃
  have hcomm : ∀ (c : Fˣ) (t : ↥(d.torusOf x)), t * d.txScalar x c = d.txScalar x c * t :=
    fun c t => Subtype.ext (by
      simp only [Subgroup.coe_mul, coe_txScalar]
      exact Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QW c) _)
  have hcomm' := Subgroup.mem_center_iff.mp ((d.restrictFix x hx).AG_le_center
    ((d.restrictFix x hx).scalarPair_mem_AG c₁ c₂)) g'
  rw [hcomm'] at hq₁
  obtain ⟨hC₁, hC₂⟩ := h.mem_of_scalarPair_mul_mem_left c₁ c₂ g' hg' hq₁
  have hr : ∀ (a c : Fˣ) (t : ↥(d.torusOf x)),
      d.txScalar x a * t * d.txScalar x c⁻¹ = d.txScalar x (a * c⁻¹) * t := by
    intro a c t
    rw [mul_assoc, hcomm, ← mul_assoc, ← map_mul]
  rw [hr] at hq₂ hq₃
  have h₁ := h.mem_of_txScalar_mul_mem_right _ t₁ ht₁ hq₂
  have h₂ := h.mem_of_txScalar_mul_mem_right _ t₂ ht₂ hq₃
  refine ⟨?_, ?_⟩
  · simpa using C.mul_mem h₁ hC₁
  · simpa using C.mul_mem h₂ hC₂

/-- **The `A_G(F)`-translates of `Ω_x` meeting its saturation** (no hyperbolic planes): for
`y ∈ Ω_x` and `a ∈ A_G(F)`, `a y` is `G(F)`-conjugate into `Ω_x` iff
`a = (ε₁, ε₂)(c₁, c₂)` with `cᵢ ∈ C` and `(ε₁, ε₂)` the sign of some `w ∈ Z̃_G(diag x)`
(`w diag x w⁻¹ = (ε₁, ε₂) diag x`).  The cosets for different signs are disjoint
(`sign_eq_of_scalarPair_mul_eq`). -/
theorem mul_mem_conjSat_iff [IsUltrametricDist F] (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G}
    {N'' : Set ↥(d.torusOf x)} {C : Subgroup Fˣ}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') {a y : ↥d.G} (ha : a ∈ d.AG)
    (hy : y ∈ d.centProdSet hx Ω' Ω'') :
    a * y ∈ d.conjSat (d.centProdSet hx Ω' Ω'') ↔
      ∃ ε₁ ε₂ c₁ c₂ : Fˣ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ c₁ ∈ C ∧ c₂ ∈ C ∧
        a = d.scalarPair ε₁ ε₂ * d.scalarPair c₁ c₂ ∧
        ∃ w ∈ d.centralizerModAG (d.diag x),
          w * d.diag x * w⁻¹ = d.scalarPair ε₁ ε₂ * d.diag x := by
  have hstab := hs.isDiagSignStable
  constructor
  · rintro ⟨g, z, hz, e⟩
    have hg := h.mem_centralizerModAG g a ha z hz y hy e.symm
    obtain ⟨ε₁, ε₂, h₁, h₂, hε⟩ := d.exists_sign_of_mem_centralizerModAG_diag hg
    have hz' := hstab g hg _ hε z hz
    rw [← e, scalarPair_inv_of_sign h₁ h₂] at hz'
    obtain ⟨a₁, a₂, rfl⟩ := d.exists_eq_scalarPair_of_mem_AG hW hV ha
    rw [← mul_assoc, scalarPair_mul_scalarPair] at hz'
    obtain ⟨hc₁, hc₂⟩ := hc.mem_of_scalarPair_mul_mem hy hz'
    refine ⟨ε₁, ε₂, ε₁ * a₁, ε₂ * a₂, h₁, h₂, hc₁, hc₂, ?_, g, hg, hε⟩
    have hsq : ∀ ε : Fˣ, (ε = 1 ∨ ε = -1) → ε * ε = 1 := by rintro _ (rfl | rfl) <;> simp
    rw [scalarPair_mul_scalarPair, ← mul_assoc, ← mul_assoc, hsq ε₁ h₁, hsq ε₂ h₂, one_mul,
      one_mul]
  · rintro ⟨ε₁, ε₂, c₁, c₂, h₁, h₂, hc₁, hc₂, rfl, w, hw, hε⟩
    set σ := d.scalarPair ε₁ ε₂
    have hσ : σ⁻¹ = σ := scalarPair_inv_of_sign h₁ h₂
    have hzσ : ∀ g : ↥d.G, g * σ = σ * g :=
      Subgroup.mem_center_iff.mp (d.AG_le_center (d.scalarPair_mem_AG ε₁ ε₂))
    have hwi : w⁻¹ * d.diag x * w⁻¹⁻¹ = σ * d.diag x := by
      have e1 : d.diag x = σ * (w⁻¹ * d.diag x * w) := by
        calc d.diag x = w⁻¹ * (w * d.diag x * w⁻¹) * w := by group
          _ = w⁻¹ * (σ * d.diag x) * w := by rw [hε]
          _ = σ * (w⁻¹ * d.diag x * w) := by rw [← mul_assoc w⁻¹ σ, hzσ]; group
      rw [inv_inv]
      calc w⁻¹ * d.diag x * w = σ⁻¹ * (σ * (w⁻¹ * d.diag x * w)) := by group
        _ = σ * d.diag x := by rw [← e1, hσ]
    have hz := hstab w⁻¹ (inv_mem hw) σ hwi _ (hc.scalarPair_mul_mem hc₁ hc₂ hy)
    refine ⟨w, _, hz, ?_⟩
    rw [hσ, inv_inv, ← mul_assoc w σ, hzσ w]
    group

end Defs

section Exists

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **Product good domains stable under `Z̃_G(diag x)` and under a compact open `C ≤ F^×`**
(`F` non-archimedean): inside any neighbourhoods `N ∋ diag x`, `N' ∋ 1`, `N'' ∋ x` there are
`C` and `(Ω', Ω'')` with `IsDiagProductDomain`, `IsDiagSignDomain` and `IsDiagScalarDomain`.
Proof: take a product good domain `(Ω'₀, Ω''₀)` (`exists_isDiagProductDomain`) and a ball
`C = {‖c - 1‖ < r}` with `r ≤ ‖2‖` whose orbits of `1`, `x` lie in `Ω'₀`, `Ω''₀`; keep the
points `g'` with `(c₁, c₂) g' ∈ Ω'₀` for all `cᵢ ∈ C` and with traces `tr(L_{g'_W})`,
`tr(L_{g'_V})` in the `r`-balls around their values at `1` (and the points `t` with `c t ∈ Ω''₀`
for `c ∈ C` and `tr(L_{x⁻¹ t})` in the `r`-ball around `dim C(W)`); then take sign cores. -/
theorem exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {N : Set ↥d.G} (hN : N ∈ 𝓝 (d.diag x))
    {N' : Set ↥(d.restrictFix x hx).G} (hN' : N' ∈ 𝓝 1)
    {N'' : Set ↥(d.torusOf x)} (hN'' : N'' ∈ 𝓝 ⟨x, d.self_mem_torusOf x⟩) :
    ∃ C : Subgroup Fˣ, ∃ Ω' Ω'', d.IsDiagProductDomain hx N N' N'' Ω' Ω'' ∧
      d.IsDiagSignDomain hx Ω' Ω'' ∧ d.IsDiagScalarDomain hx C Ω' Ω'' := by
  classical
  set xT : ↥(d.torusOf x) := ⟨x, d.self_mem_torusOf x⟩ with hxT
  obtain ⟨Ω'₀, Ω''₀, h₀⟩ := d.exists_isDiagProductDomain hx hss hN hN' hN''
  -- scalars of the two factors
  have hsp1 : (d.restrictFix x hx).scalarPair 1 1 = 1 := by
    simp only [scalarPair, map_one, Prod.mk_one_one]
  have hspm : ∀ a₁ a₂ c₁ c₂ : Fˣ, (d.restrictFix x hx).scalarPair a₁ a₂ *
      (d.restrictFix x hx).scalarPair c₁ c₂ = (d.restrictFix x hx).scalarPair (a₁ * c₁) (a₂ * c₂) :=
    fun a₁ a₂ c₁ c₂ => (d.restrictFix x hx).scalarPair_mul_scalarPair a₁ a₂ c₁ c₂
  have hspz : ∀ (c₁ c₂ : Fˣ) (g : ↥(d.restrictFix x hx).G),
      g * (d.restrictFix x hx).scalarPair c₁ c₂ = (d.restrictFix x hx).scalarPair c₁ c₂ * g :=
    fun c₁ c₂ => Subgroup.mem_center_iff.mp ((d.restrictFix x hx).AG_le_center
      ((d.restrictFix x hx).scalarPair_mem_AG c₁ c₂))
  have htxz : ∀ (c : Fˣ) (t : ↥(d.torusOf x)), t * d.txScalar x c = d.txScalar x c * t :=
    fun c t => Subtype.ext (by
      simp only [Subgroup.coe_mul, coe_txScalar]
      exact Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QW c) _)
  have hctx : Continuous (d.txScalar x) :=
    (continuous_scalarGSpin d.QW).subtype_mk (d.scalar_mem_torusOf x)
  -- the radius
  have hU' : {c : Fˣ × Fˣ | (d.restrictFix x hx).scalarPair c.1 c.2 ∈ Ω'₀} ∈
      𝓝 ((1 : Fˣ), (1 : Fˣ)) :=
    (d.restrictFix x hx).continuous_scalarPair.continuousAt.preimage_mem_nhds
      (h₀.isOpen_left.mem_nhds (by
        change (d.restrictFix x hx).scalarPair 1 1 ∈ Ω'₀
        rw [hsp1]; exact h₀.one_mem_left))
  obtain ⟨U₁, hU₁, U₂, hU₂, hUU⟩ := mem_nhds_prod_iff.mp hU'
  obtain ⟨r₁, hr₁, hr₁U⟩ := exists_unitsBall_subset (inter_mem hU₁ hU₂)
  have hU'' : {c : Fˣ | d.txScalar x c * xT ∈ Ω''₀} ∈ 𝓝 (1 : Fˣ) :=
    (hctx.mul continuous_const).continuousAt.preimage_mem_nhds
      (h₀.isOpen_right.mem_nhds (by
        change d.txScalar x 1 * xT ∈ Ω''₀
        rw [map_one, one_mul]; exact h₀.self_mem_right))
  obtain ⟨r₂, hr₂, hr₂U⟩ := exists_unitsBall_subset hU''
  have h2 : 0 < ‖(2 : F)‖ := norm_pos_iff.2 (Invertible.ne_zero (2 : F))
  have h21 : ‖(2 : F)‖ ≤ 1 := by
    calc ‖(2 : F)‖ = ‖(1 : F) + 1‖ := by norm_num
      _ ≤ max ‖(1 : F)‖ ‖(1 : F)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = 1 := by simp
  set r := min (min r₁ r₂) ‖(2 : F)‖ with hr
  have hr0 : 0 < r := lt_min (lt_min hr₁ hr₂) h2
  have hr1 : r ≤ 1 := (min_le_right _ _).trans h21
  set C := TauCeti.unitsBallSubgroup F hr0 hr1 with hC
  have hCr₁ : ∀ c ∈ C, c ∈ U₁ ∩ U₂ := fun c hc =>
    hr₁U c (lt_of_lt_of_le hc ((min_le_left _ _).trans (min_le_left _ _)))
  have hCr₂ : ∀ c ∈ C, d.txScalar x c * xT ∈ Ω''₀ := fun c hc =>
    hr₂U c (lt_of_lt_of_le hc ((min_le_left _ _).trans (min_le_right _ _)))
  have hCsp : ∀ c ∈ (C : Set Fˣ) ×ˢ (C : Set Fˣ), (d.restrictFix x hx).scalarPair c.1 c.2 ∈ Ω'₀ :=
    fun c hc => hUU ⟨(hCr₁ c.1 hc.1).1, (hCr₁ c.2 hc.2).2⟩
  have hCK : IsCompact (C : Set Fˣ) :=
    (isCompact_unitSphere (F := F)).of_isClosed_subset isClosed_unitsBallSubgroup fun c hc =>
      TauCeti.norm_eq_one_of_norm_one_sub_lt_one
        (norm_sub_rev (c : F) 1 ▸ lt_of_lt_of_le hc hr1)
  -- the factors
  set R' : Set ↥(d.restrictFix x hx).G :=
    {g' | (d.restrictFix x hx).fst g' ∈ gspinTraceBall (d.restrictFix x hx).QW 1 r ∧
      (d.restrictFix x hx).snd g' ∈ gspinTraceBall (d.restrictFix x hx).QV 1 r} with hR'
  set S' : Set ↥(d.restrictFix x hx).G :=
    {g' | ∀ c ∈ (C : Set Fˣ) ×ˢ (C : Set Fˣ), (d.restrictFix x hx).scalarPair c.1 c.2 * g' ∈ Ω'₀}
    with hS'
  set R'' : Set ↥(d.torusOf x) := {t | (t : ↥(GSpin d.QW)) ∈ gspinTraceBall d.QW x⁻¹ r}
    with hR''
  set S'' : Set ↥(d.torusOf x) := {t | ∀ c ∈ (C : Set Fˣ), d.txScalar x c * t ∈ Ω''₀}
    with hS''
  have hfst : ∀ (c₁ c₂ : Fˣ) (g' : ↥(d.restrictFix x hx).G),
      (d.restrictFix x hx).fst ((d.restrictFix x hx).scalarPair c₁ c₂ * g') =
        scalarGSpin _ c₁ * (d.restrictFix x hx).fst g' := fun _ _ _ => by rw [map_mul]; rfl
  have hsnd : ∀ (c₁ c₂ : Fˣ) (g' : ↥(d.restrictFix x hx).G),
      (d.restrictFix x hx).snd ((d.restrictFix x hx).scalarPair c₁ c₂ * g') =
        scalarGSpin _ c₂ * (d.restrictFix x hx).snd g' := fun _ _ _ => by rw [map_mul]; rfl
  have htx : ∀ (c : Fˣ) (t : ↥(d.torusOf x)),
      ((d.txScalar x c * t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) = scalarGSpin d.QW c * t :=
    fun _ _ => rfl
  -- scalar stability and rigidity of the trace balls
  have hR'sc : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ g' ∈ R', (d.restrictFix x hx).scalarPair c₁ c₂ * g' ∈ R' :=
    fun c₁ h₁ c₂ h₂ g' hg' => ⟨by
      rw [hfst]; exact scalarGSpin_mul_mem_gspinTraceBall _ hr1 h₁ hg'.1, by
      rw [hsnd]; exact scalarGSpin_mul_mem_gspinTraceBall _ hr1 h₂ hg'.2⟩
  have hR'rig : ∀ (c₁ c₂ : Fˣ), ∀ g' ∈ R', (d.restrictFix x hx).scalarPair c₁ c₂ * g' ∈ R' →
      c₁ ∈ C ∧ c₂ ∈ C := by
    intro c₁ c₂ g' hg' hcg'
    have e₁ := hcg'.1
    have e₂ := hcg'.2
    rw [hfst] at e₁
    rw [hsnd] at e₂
    exact ⟨norm_sub_one_lt_of_mem_gspinTraceBall _ hr1 hg'.1 e₁,
      norm_sub_one_lt_of_mem_gspinTraceBall _ hr1 hg'.2 e₂⟩
  have hR''sc : ∀ c ∈ C, ∀ t ∈ R'', d.txScalar x c * t ∈ R'' := fun c hc t ht => by
    change ((d.txScalar x c * t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) ∈ gspinTraceBall d.QW x⁻¹ r
    rw [htx]; exact scalarGSpin_mul_mem_gspinTraceBall _ hr1 hc ht
  have hR''rig : ∀ c : Fˣ, ∀ t ∈ R'', d.txScalar x c * t ∈ R'' → c ∈ C := by
    intro c t ht hct
    change ((d.txScalar x c * t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) ∈ gspinTraceBall d.QW x⁻¹ r
      at hct
    rw [htx] at hct
    exact norm_sub_one_lt_of_mem_gspinTraceBall _ hr1 ht hct
  have hS'sc : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ g' ∈ S', (d.restrictFix x hx).scalarPair c₁ c₂ * g' ∈ S' :=
    fun c₁ h₁ c₂ h₂ g' hg' c hc => by
      rw [← mul_assoc, hspm]
      exact hg' (c.1 * c₁, c.2 * c₂) ⟨C.mul_mem hc.1 h₁, C.mul_mem hc.2 h₂⟩
  have hS''sc : ∀ c ∈ C, ∀ t ∈ S'', d.txScalar x c * t ∈ S'' := fun c hc t ht c' hc' => by
    rw [← mul_assoc, ← map_mul]
    exact ht _ (C.mul_mem hc' hc)
  -- the shrunk factors form a product good domain
  have h1' : (1 : ↥(d.restrictFix x hx).G) ∈ R' ∩ S' := by
    refine ⟨⟨?_, ?_⟩, fun c hc => by rw [mul_one]; exact hCsp c hc⟩
    · rw [map_one, ← inv_one]; exact inv_mem_gspinTraceBall _ _ hr0
    · rw [map_one, ← inv_one]; exact inv_mem_gspinTraceBall _ _ hr0
  have hxm : xT ∈ R'' ∩ S'' := by
    refine ⟨?_, hCr₂⟩
    change x ∈ gspinTraceBall d.QW x⁻¹ r
    rw [← inv_inv x]; exact inv_mem_gspinTraceBall _ _ hr0
  have hsub' : R' ∩ S' ⊆ Ω'₀ := fun g' hg' => by
    have := hg'.2 (1, 1) ⟨C.one_mem, C.one_mem⟩
    rwa [hsp1, one_mul] at this
  have hsub'' : R'' ∩ S'' ⊆ Ω''₀ := fun t ht => by
    have := ht.2 1 C.one_mem
    rwa [map_one, one_mul] at this
  have hcsp : Continuous fun p : ↥(d.restrictFix x hx).G × (Fˣ × Fˣ) =>
      (d.restrictFix x hx).scalarPair p.2.1 p.2.2 * p.1 :=
    ((d.restrictFix x hx).continuous_scalarPair.comp _root_.continuous_snd).mul
      _root_.continuous_fst
  have ho' : IsOpen (R' ∩ S') :=
    (((isOpen_gspinTraceBall _ 1 r).preimage (d.restrictFix x hx).continuous_fst).inter
      ((isOpen_gspinTraceBall _ 1 r).preimage (d.restrictFix x hx).continuous_snd)).inter
      (isOpen_setOf_forall_mem_of_isCompact (hCK.prod hCK) hcsp h₀.isOpen_left)
  have hc' : IsClosed (R' ∩ S') :=
    (((isClosed_gspinTraceBall _ 1 r).preimage (d.restrictFix x hx).continuous_fst).inter
      ((isClosed_gspinTraceBall _ 1 r).preimage (d.restrictFix x hx).continuous_snd)).inter
      (isClosed_setOf_forall_mem (fun _ => continuous_const.mul continuous_id) h₀.isClosed_left)
  have ho'' : IsOpen (R'' ∩ S'') :=
    ((isOpen_gspinTraceBall _ _ r).preimage continuous_subtypeVal).inter
      (isOpen_setOf_forall_mem_of_isCompact hCK
        ((hctx.comp _root_.continuous_snd).mul _root_.continuous_fst) h₀.isOpen_right)
  have hc'' : IsClosed (R'' ∩ S'') :=
    ((isClosed_gspinTraceBall _ _ r).preimage continuous_subtypeVal).inter
      (isClosed_setOf_forall_mem (fun _ => continuous_const.mul continuous_id) h₀.isClosed_right)
  have hinv' : ∀ g z : ↥(d.restrictFix x hx).G, z ∈ R' ∩ S' → g * z * g⁻¹ ∈ R' ∩ S' := by
    intro g z hz
    refine ⟨⟨?_, ?_⟩, fun c hc => ?_⟩
    · rw [map_mul, map_mul, map_inv]
      exact conj_mem_gspinTraceBall _ (Commute.one_right _) hz.1.1
    · rw [map_mul, map_mul, map_inv]
      exact conj_mem_gspinTraceBall _ (Commute.one_right _) hz.1.2
    · have := h₀.conj_mem_left g _ (hz.2 c hc)
      rwa [show g * ((d.restrictFix x hx).scalarPair c.1 c.2 * z) * g⁻¹ =
        (d.restrictFix x hx).scalarPair c.1 c.2 * (g * z * g⁻¹) by
          rw [← mul_assoc g, hspz]; group] at this
  have hinv'' : ∀ s t : ↥(d.torusOf x), t ∈ R'' ∩ S'' → s * t * s⁻¹ ∈ R'' ∩ S'' := by
    intro s t ht
    refine ⟨?_, fun c hc => ?_⟩
    · have hs : Commute (s : ↥(GSpin d.QW)) x⁻¹ :=
        (Commute.inv_right (Subgroup.mem_centralizer_singleton_iff.mp s.property.1))
      exact conj_mem_gspinTraceBall _ hs ht.1
    · have := h₀.conj_mem_right s _ (ht.2 c hc)
      rwa [show s * (d.txScalar x c * t) * s⁻¹ = d.txScalar x c * (s * t * s⁻¹) by
          rw [← mul_assoc s, htxz]; group] at this
  have h₁ := h₀.of_subset hss h1' hsub' ho' hc' hinv' hxm hsub'' ho'' hc'' hinv''
  -- sign cores
  have hsc' : ∀ c₁ ∈ (C : Set Fˣ), ∀ c₂ ∈ (C : Set Fˣ), ∀ g' ∈ R' ∩ S',
      (d.restrictFix x hx).scalarPair c₁ c₂ * g' ∈ R' ∩ S' := fun c₁ h₁ c₂ h₂ g' hg' =>
    ⟨hR'sc c₁ h₁ c₂ h₂ g' hg'.1, hS'sc c₁ h₁ c₂ h₂ g' hg'.2⟩
  have hsc'' : ∀ c ∈ (C : Set Fˣ), ∀ t ∈ R'' ∩ S'', d.txScalar x c * t ∈ R'' ∩ S'' :=
    fun c hc t ht => ⟨hR''sc c hc t ht.1, hS''sc c hc t ht.2⟩
  refine ⟨C, _, _, h₁.signCore hx hss, isDiagSignDomain_signCore hx _ _,
    ⟨isOpen_unitsBallSubgroup, hCK, neg_one_notMem_unitsBallSubgroup (min_le_right _ _),
      fun c₁ h₁ c₂ h₂ g' hg' => scalarPair_mul_mem_signCoreLeft hx hsc' h₁ h₂ hg',
      fun c hc t ht => txScalar_mul_mem_signCoreRight hsc'' hc ht,
      fun c₁ c₂ g' hg' hcg' => hR'rig c₁ c₂ g' (signCoreLeft_subset hx _ hg').1
        (signCoreLeft_subset hx _ hcg').1,
      fun c t ht hct => hR''rig c t (signCoreRight_subset _ ht).1
        (signCoreRight_subset _ hct).1⟩⟩

end Exists

end GGPData

end GSpinGGP
