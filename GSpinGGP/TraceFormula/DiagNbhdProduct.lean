/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GoodDomainSat
import GSpinGGP.TraceFormula.CentProdFn
import GSpinGGP.TraceFormula.TxMeasure
import GSpinGGP.TraceFormula.DescentLimit
import GSpinGGP.Foundations.ClosedMulLocal

/-!
# Product good neighbourhoods of `diag x`

Let `x ∈ GSpin(W)(F)` be semisimple, `G'_x = G(W'_x, V'_x)` the group of the fixed space
(`restrictFix`) and `T_x = H''_x` (`torusOf`), so that `G_x = Z_G(diag x)` is the image of
`centProd : G'_x × T_x × T_x → G_x` (`range_centProd`).  Beuzart-Plessis, Astérisque 418, proof
of Prop 11.6.1, p. 251: "Shrinking `Ω_x` if necessary, we may assume that `Ω_x` decomposes as a
product `Ω_x = Ω'_x × (Ω''_x × Ω''_x)` where `Ω'_x` (resp. `Ω''_x`) is an open and completely
`G'_x(F)`- (resp. `H''_x(F)`-) invariant subset".  This file constructs such product `G`-good
domains (BP §3.2, p. 63) and fits them into the descent domains of `exists_descentDomain`.

* `centProdSet Ω' Ω''`: the image `centProd(Ω' × Ω'' × Ω'') ⊆ G(F)`.
* `isClosed_centProd_preimage_image`: `centProd⁻¹(centProd(P))` is closed for `P` closed on which
  `‖N(t₁)‖`, `‖N(t₂)‖` are constant (`N = detChar`).  The fibres of `centProd` are the translates
  by `ker centProd = {((c₁, c₂), c₁⁻¹, c₂⁻¹)}` (`centProd_eq_one_iff`), and `‖N(c t)‖ = ‖c‖ⁿ ‖N(t)‖`
  separates them up to the compact part `‖c₁‖ = ‖c₂‖ = 1`.
* `IsDiagProductDomain`, `exists_isDiagProductDomain`: `Ω'`, `Ω''` open, closed, invariant and
  compact modulo conjugation in `G'_x(F)`, `T_x(F)`, inside given neighbourhoods of `1`, `x`
  up to conjugation, with `Ω_x = centProdSet Ω' Ω''` a `G`-good domain at `diag x`
  (`IsGoodDomain`), rigid modulo `A_G(F)`, with `Ω_x^G` open and closed and `A_G(F) Ω_x^G`
  invariant open and closed.
* `IsDescentDomain.anti_domain`, `exists_isDescentDomain_isDiagProductDomain`: the descent domains
  `(ω', U, Ω)` of `exists_descentDomain` stay descent domains when `Ω` is replaced by a smaller
  invariant open and closed set containing `diag x`; with `Ω = A_G(F) Ω_x^G` and
  `Ω' ⊆ ω'`, `Ω'' ⊆ U`.
-/

noncomputable section

open Filter Topology Pointwise

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Defs

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **The product set** `centProd(Ω' × Ω'' × Ω'') ⊆ G_x(F)`, `(g', t₁, t₂) ↦ ι(g') (t₁, incl t₂)`:
the decomposition `Ω_x = Ω'_x × (Ω''_x × Ω''_x)` of Beuzart-Plessis, Astérisque 418, proof of
Prop 11.6.1, p. 251, through `G_x = G'_x × G''_x` (`centProd`). -/
def centProdSet (Ω' : Set ↥(d.restrictFix x hx).G) (Ω'' : Set ↥(d.torusOf x)) : Set ↥d.G :=
  d.centProd hx '' (Ω' ×ˢ (Ω'' ×ˢ Ω''))

/-- The kernel of `centProd`, parametrized: `(c₁, c₂) ↦ ((c₁, c₂), c₁⁻¹, c₂⁻¹)`. -/
def centProdKer (c : Fˣ × Fˣ) :
    ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)) :=
  ((d.restrictFix x hx).scalarPair c.1 c.2, d.txScalar x c.1⁻¹, d.txScalar x c.2⁻¹)

variable {d}

theorem centProd_centProdKer (c : Fˣ × Fˣ) : d.centProd hx (d.centProdKer hx c) = 1 :=
  (d.centProd_eq_one_iff hx _ _).2 ⟨c.1, c.2, rfl, rfl, rfl⟩

theorem exists_eq_centProdKer
    {k : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))}
    (hk : d.centProd hx k = 1) : ∃ c : Fˣ × Fˣ, k = d.centProdKer hx c := by
  obtain ⟨c₁, c₂, h1, h2, h3⟩ := (d.centProd_eq_one_iff hx k.1 k.2).1 hk
  exact ⟨(c₁, c₂), Prod.ext h1 (Prod.ext (Subtype.ext h2) (Subtype.ext h3))⟩

end Defs

section Closed

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

theorem continuous_centProdKer : Continuous (d.centProdKer hx) :=
  (d.restrictFix x hx).continuous_scalarPair.prodMk
    ((((continuous_scalarGSpin d.QW).comp (continuous_inv.comp _root_.continuous_fst)).subtype_mk
        _).prodMk
      (((continuous_scalarGSpin d.QW).comp (continuous_inv.comp _root_.continuous_snd)).subtype_mk
        _))

/-- `‖N(t)‖` for `t ∈ T_x(F)`, with `N = detChar` the norm of `C(W)` over `F`. -/
def txNormAbs (t : ↥(d.torusOf x)) : ℝ := ‖((detChar d.QW (t : ↥(GSpin d.QW)) : Fˣ) : F)‖

omit [IsUltrametricDist F] in
theorem txNormAbs_pos (t : ↥(d.torusOf x)) : 0 < txNormAbs t :=
  norm_pos_iff.2 (Units.ne_zero _)

theorem txNormAbs_mul_txScalar (t : ↥(d.torusOf x)) (c : Fˣ) :
    txNormAbs (t * d.txScalar x c) =
      txNormAbs t * ‖(c : F)‖ ^ Module.finrank F (CliffordAlgebra d.QW) := by
  unfold txNormAbs
  rw [Subgroup.coe_mul, map_mul, Units.val_mul, norm_mul, coe_txScalar, detChar_scalarGSpin,
    norm_pow]

omit [IsUltrametricDist F] in
theorem txNormAbs_conj (s t : ↥(d.torusOf x)) : txNormAbs (s * t * s⁻¹) = txNormAbs t := by
  unfold txNormAbs
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv,
    mul_comm (detChar d.QW _), mul_inv_cancel_right]

theorem continuous_txNormAbs : Continuous (txNormAbs : ↥(d.torusOf x) → ℝ) :=
  ((continuous_detChar d.QW).comp continuous_subtypeVal).norm

/-- The level sets of `‖N(t)‖` on `T_x(F)` are open (`F` is non-archimedean). -/
theorem isOpen_txNormAbs_eq (t₀ : ↥(d.torusOf x)) :
    IsOpen {t : ↥(d.torusOf x) | txNormAbs t = txNormAbs t₀} := by
  have e : {t : ↥(d.torusOf x) | txNormAbs t = txNormAbs t₀} =
      (fun t : ↥(d.torusOf x) => ((detChar d.QW (t : ↥(GSpin d.QW)) : Fˣ) : F)) ⁻¹'
        Metric.sphere (0 : F) (txNormAbs t₀) := by
    ext t
    simp [txNormAbs]
  rw [e]
  exact (IsUltrametricDist.isOpen_sphere (0 : F) (txNormAbs_pos t₀).ne').preimage
    ((continuous_detChar d.QW).comp continuous_subtypeVal)

/-- Two kernel translates with the same `‖N‖` differ by a unit: if `‖N(t)‖ = ‖N(t₀)‖` and
`‖N(t c⁻¹)‖ = ‖N(t₀ c₀⁻¹)‖`, then `‖c₀⁻¹ c‖ = 1`. -/
theorem norm_inv_mul_eq_one_of_txNormAbs {t t₀ : ↥(d.torusOf x)} {c c₀ : Fˣ}
    (h₁ : txNormAbs t = txNormAbs t₀)
    (h₂ : txNormAbs (t * d.txScalar x c⁻¹) = txNormAbs (t₀ * d.txScalar x c₀⁻¹)) :
    ‖((c₀⁻¹ * c : Fˣ) : F)‖ = 1 := by
  have hn : Module.finrank F (CliffordAlgebra d.QW) ≠ 0 := d.finrank_cliffordAlgebra_ne_zero
  rw [txNormAbs_mul_txScalar, txNormAbs_mul_txScalar, h₁] at h₂
  have h₃ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn).1
    (mul_left_cancel₀ (txNormAbs_pos t₀).ne' h₂)
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, norm_inv, norm_inv, inv_inj] at h₃
  rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, h₃,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (Units.ne_zero c₀))]

/-- **Saturations by `ker centProd` of sets of constant `‖N‖` are closed**: if `P` is closed and
`‖N(t₁)‖ = r₁`, `‖N(t₂)‖ = r₂` on `P`, then `centProd⁻¹(centProd(P)) = P · ker centProd` is closed.
Near a point `q`, the level set of `(‖N(t₁)‖, ‖N(t₂)‖)` through `q` is open and meets
`P · ker` only in `P · k₀ · {((u₁, u₂), u₁⁻¹, u₂⁻¹) : ‖u₁‖ = ‖u₂‖ = 1}`, `P` times a compact set. -/
theorem isClosed_centProd_preimage_image
    {P : Set (↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)))} (hP : IsClosed P)
    {r₁ r₂ : ℝ} (hν : ∀ p ∈ P, txNormAbs p.2.1 = r₁ ∧ txNormAbs p.2.2 = r₂) :
    IsClosed (d.centProd hx ⁻¹' (d.centProd hx '' P)) := by
  have heq : d.centProd hx ⁻¹' (d.centProd hx '' P) = P * ((d.centProd hx).ker : Set _) := by
    ext q
    constructor
    · rintro ⟨p, hp, hpq⟩
      refine ⟨p, hp, p⁻¹ * q, ?_, by group⟩
      change d.centProd hx (p⁻¹ * q) = 1
      rw [map_mul, map_inv, hpq, inv_mul_cancel]
    · rintro ⟨p, hp, k, hk, rfl⟩
      exact ⟨p, hp, by rw [map_mul, (MonoidHom.mem_ker).1 hk, mul_one]⟩
  rw [heq]
  refine isClosed_mul_of_locally_subset_mul_isCompact hP fun q => ?_
  set V := {r : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)) |
    txNormAbs r.2.1 = txNormAbs q.2.1 ∧ txNormAbs r.2.2 = txNormAbs q.2.2} with hVdef
  have hV : V ∈ 𝓝 q := by
    refine IsOpen.mem_nhds ?_ ⟨rfl, rfl⟩
    exact ((isOpen_txNormAbs_eq q.2.1).preimage
        (_root_.continuous_fst.comp _root_.continuous_snd)).inter
      ((isOpen_txNormAbs_eq q.2.2).preimage (_root_.continuous_snd.comp _root_.continuous_snd))
  by_cases hne : (V ∩ (P * ((d.centProd hx).ker : Set _))).Nonempty
  swap
  · refine ⟨V, hV, ∅, isCompact_empty, Set.empty_subset _, ?_⟩
    rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact Set.empty_subset _
  obtain ⟨_, hr₀V, p₀, hp₀, k₀, hk₀, rfl⟩ := hne
  obtain ⟨c₀, rfl⟩ := exists_eq_centProdKer hx hk₀
  refine ⟨V, hV, (fun u : Fˣ × Fˣ => d.centProdKer hx (c₀ * u)) ''
      ({c : Fˣ | ‖(c : F)‖ = 1} ×ˢ {c : Fˣ | ‖(c : F)‖ = 1}), ?_, ?_, ?_⟩
  · exact (isCompact_unitSphere.prod isCompact_unitSphere).image
      ((continuous_centProdKer hx).comp (continuous_const.mul continuous_id))
  · rintro _ ⟨u, -, rfl⟩
    exact centProd_centProdKer hx _
  · rintro _ ⟨hrV, p, hp, k, hk, rfl⟩
    obtain ⟨c, rfl⟩ := exists_eq_centProdKer hx hk
    obtain ⟨h₁, h₂⟩ := hν p hp
    obtain ⟨h₁₀, h₂₀⟩ := hν p₀ hp₀
    refine ⟨p, hp, d.centProdKer hx c, ⟨c₀⁻¹ * c, ⟨?_, ?_⟩, by
      show d.centProdKer hx (c₀ * (c₀⁻¹ * c)) = _; rw [mul_inv_cancel_left]⟩, rfl⟩
    · exact norm_inv_mul_eq_one_of_txNormAbs (t := p.2.1) (t₀ := p₀.2.1)
        (h₁.trans h₁₀.symm) (hrV.1.trans hr₀V.1.symm)
    · exact norm_inv_mul_eq_one_of_txNormAbs (t := p.2.2) (t₀ := p₀.2.2)
        (h₂.trans h₂₀.symm) (hrV.2.trans hr₀V.2.symm)

end Closed

end GGPData

end GSpinGGP
