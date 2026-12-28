/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GoodDomainSat
import GSpinGGP.TraceFormula.DiagGoodNbhd
import GSpinGGP.TraceFormula.CentProdFn
import GSpinGGP.TraceFormula.TxMeasure
import GSpinGGP.TraceFormula.DescentLimit
import GSpinGGP.Foundations.ClosedMulLocal

/-!
# Product good neighbourhoods of `diag x`

Let `x ∈ GSpin(W)(F)` be semisimple, `G'_x = G(W'_x, V'_x)` the group of the fixed space
(`restrictFix`) and `T_x = H''_x` (`torusOf`), so that `G_x = Z_G(diag x)` is the image of
`centProd : G'_x × T_x × T_x → G_x` (`range_centProd`).  Beuzart-Plessis, Astérisque 418, proof
of Prop 11.6.1, p. 250: "Shrinking `Ω_x` if necessary, we may assume that `Ω_x` decomposes as a
product `Ω = Ω'_x × (Ω''_x × Ω''_x)`, where `Ω'_x ⊆ G'_x(F)` (resp. `Ω''_x ⊆ H''_x(F)`) is open and
completely `G'_x(F)`-invariant (resp. completely `H''_x(F)`-invariant)".  This file constructs
such product `G`-good domains (BP §3.2, p. 63), with `Ω'_x`, `Ω''_x` also closed, and fits them
into the descent domains of `exists_descentDomain`.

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
Prop 11.6.1, p. 250, through `G_x = G'_x × G''_x` (`centProd`). -/
def centProdSet (Ω' : Set ↥(d.restrictFix x hx).G) (Ω'' : Set ↥(d.torusOf x)) : Set ↥d.G :=
  d.centProd hx '' (Ω' ×ˢ (Ω'' ×ˢ Ω''))

/-- The kernel of `centProd`, parametrized: `(c₁, c₂) ↦ ((c₁, c₂), c₁⁻¹, c₂⁻¹)`. -/
def centProdKer (c : Fˣ × Fˣ) :
    ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)) :=
  ((d.restrictFix x hx).scalarPair c.1 c.2, d.txScalar x c.1⁻¹, d.txScalar x c.2⁻¹)

variable {d}

/-- `centProdKer c` lies in the kernel of `centProd`. -/
theorem centProd_centProdKer (c : Fˣ × Fˣ) : d.centProd hx (d.centProdKer hx c) = 1 :=
  (d.centProd_eq_one_iff hx _ _).2 ⟨c.1, c.2, rfl, rfl, rfl⟩

/-- Every element of the kernel of `centProd` is some `centProdKer c`. -/
theorem exists_eq_centProdKer
    {k : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))}
    (hk : d.centProd hx k = 1) : ∃ c : Fˣ × Fˣ, k = d.centProdKer hx c := by
  obtain ⟨c₁, c₂, h1, h2, h3⟩ := (d.centProd_eq_one_iff hx k.1 k.2).1 hk
  exact ⟨(c₁, c₂), Prod.ext h1 (Prod.ext (Subtype.ext h2) (Subtype.ext h3))⟩

/-- Two elements have the same `centProd` image iff they differ by `centProdKer c`. -/
theorem centProd_eq_centProd_iff
    {p q : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))} :
    d.centProd hx p = d.centProd hx q ↔ ∃ c : Fˣ × Fˣ, p = q * d.centProdKer hx c := by
  constructor
  · intro hpq
    have hk : d.centProd hx (q⁻¹ * p) = 1 := by rw [map_mul, map_inv, hpq, inv_mul_cancel]
    obtain ⟨c, hc⟩ := d.exists_eq_centProdKer hx hk
    exact ⟨c, by rw [← hc]; group⟩
  · rintro ⟨c, rfl⟩
    rw [map_mul, d.centProd_centProdKer hx c, mul_one]

/-- `txScalar x c` is central in `T_x(F)`. -/
theorem txScalar_commute (c : Fˣ) (t : ↥(d.torusOf x)) : Commute (d.txScalar x c) t :=
  Subtype.ext (scalarGSpin_commute d.QW c (t : ↥(GSpin d.QW)))

/-- `centProdKer` is continuous. -/
theorem continuous_centProdKer : Continuous (d.centProdKer hx) :=
  (d.restrictFix x hx).continuous_scalarPair.prodMk
    ((((continuous_scalarGSpin d.QW).comp (continuous_inv.comp _root_.continuous_fst)).subtype_mk
        _).prodMk
      (((continuous_scalarGSpin d.QW).comp (continuous_inv.comp _root_.continuous_snd)).subtype_mk
        _))

/-- `centProd(1, t, x) = (t, incl x)`. -/
theorem centProd_one_torus (t : ↥(d.torusOf x)) :
    d.centProd hx (1, (t, ⟨x, d.self_mem_torusOf x⟩)) =
      d.pair ((t : ↥(GSpin d.QW)), d.incl x) := by
  rw [centProd_apply, map_one, one_mul]

/-- Conjugating `(t, incl x) = centProd(1, t, x)` by `centProd(g', s₁, s₂)` gives
`(s₁ t s₁⁻¹, incl x)`. -/
theorem centProd_conj_centProd_one_torus
    (q : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) (t : ↥(d.torusOf x)) :
    d.centProd hx q * d.centProd hx (1, (t, ⟨x, d.self_mem_torusOf x⟩)) * (d.centProd hx q)⁻¹ =
      d.centProd hx (1, (q.2.1 * t * q.2.1⁻¹, ⟨x, d.self_mem_torusOf x⟩)) := by
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  refine Prod.ext (by simp) (Prod.ext rfl (Subtype.ext ?_))
  have hc : (q.2.2 : ↥(GSpin d.QW)) * x = x * q.2.2 :=
    Subgroup.mem_centralizer_singleton_iff.mp q.2.2.property.1
  change (q.2.2 : ↥(GSpin d.QW)) * x * (q.2.2 : ↥(GSpin d.QW))⁻¹ = x
  rw [hc, mul_inv_cancel_right]

end Defs

section Closed

/-! On `txNormAbs_mul_txScalar`, `continuous_txNormAbs` and `norm_inv_mul_eq_one_of_txNormAbs`,
`[IsUltrametricDist F]` is only inherited from `detChar` (defined over a non-archimedean field);
the identities do not use it.  `isOpen_txNormAbs_eq` and `isClosed_centProd_preimage_image` use it
(spheres are open). -/

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- `‖N(t)‖` for `t ∈ T_x(F)`, with `N = detChar` the norm of `C(W)` over `F`. -/
def txNormAbs (t : ↥(d.torusOf x)) : ℝ := ‖((detChar d.QW (t : ↥(GSpin d.QW)) : Fˣ) : F)‖

omit [IsUltrametricDist F] in
/-- `‖N(t)‖ > 0`. -/
theorem txNormAbs_pos (t : ↥(d.torusOf x)) : 0 < txNormAbs t :=
  norm_pos_iff.2 (Units.ne_zero _)

/-- `‖N(t c)‖ = ‖N(t)‖ ‖c‖ⁿ`, `n = dim C(W)`. -/
theorem txNormAbs_mul_txScalar (t : ↥(d.torusOf x)) (c : Fˣ) :
    txNormAbs (t * d.txScalar x c) =
      txNormAbs t * ‖(c : F)‖ ^ Module.finrank F (CliffordAlgebra d.QW) := by
  unfold txNormAbs
  rw [Subgroup.coe_mul, map_mul, Units.val_mul, norm_mul, coe_txScalar, detChar_scalarGSpin,
    norm_pow]

omit [IsUltrametricDist F] in
/-- `‖N‖` is invariant under conjugation in `T_x(F)`. -/
theorem txNormAbs_conj (s t : ↥(d.torusOf x)) : txNormAbs (s * t * s⁻¹) = txNormAbs t := by
  unfold txNormAbs
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv,
    mul_comm (detChar d.QW _), mul_inv_cancel_right]

/-- `‖N‖` is continuous on `T_x(F)`. -/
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
  have hn : Module.finrank F (CliffordAlgebra d.QW) ≠ 0 := finrank_cliffordAlgebra_ne_zero d.QW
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
      change d.centProdKer hx (c₀ * (c₀⁻¹ * c)) = _; rw [mul_inv_cancel_left]⟩, rfl⟩
    · exact norm_inv_mul_eq_one_of_txNormAbs (t := p.2.1) (t₀ := p₀.2.1)
        (h₁.trans h₁₀.symm) (hrV.1.trans hr₀V.1.symm)
    · exact norm_inv_mul_eq_one_of_txNormAbs (t := p.2.2) (t₀ := p₀.2.2)
        (h₂.trans h₂₀.symm) (hrV.2.trans hr₀V.2.symm)

end Closed

section Product

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **Product `G`-good domains at `diag x`** (Beuzart-Plessis, Astérisque 418, §3.2, p. 63, and
proof of Prop 11.6.1, p. 250, `Ω_x = Ω'_x × (Ω''_x × Ω''_x)`), inside neighbourhoods `N` of
`diag x` in `G(F)`, `N'` of `1` in `G'_x(F)` and `N''` of `x` in `T_x(F)`, all up to conjugation:

* `Ω' ⊆ G'_x(F)` contains `1`, is open, closed, `G'_x(F)`-invariant and compact modulo
  conjugation, and each of its points is conjugate into `N'`;
* `Ω'' ⊆ T_x(F)` contains `x`, is open, closed, `T_x(F)`-invariant and compact modulo
  conjugation, each of its points is conjugate into `N''`, and `‖N(t)‖ = ‖N(x)‖` on `Ω''`
  (`N = detChar`; an auxiliary condition, used for closedness of `Ω_x`);
* `Ω_x = centProdSet Ω' Ω''` is a `G`-good domain at `diag x` (`IsGoodDomain`) containing
  `diag x`, each of its points is `G_x(F)`-conjugate into `N`, and it is rigid modulo `A_G(F)`:
  `g y g⁻¹ = a z` with `y, z ∈ Ω_x`, `a ∈ A_G(F)` forces `g ∈ Z̃_G(diag x)`;
* `Ω_x^G` is open and closed in `G(F)`, and `A_G(F) Ω_x^G` is invariant, open and closed
  (`IsInvariantClopen`).

Printed in BP: openness and complete invariance of `Ω'`, `Ω''` (p. 250), and `G`-goodness of
`Ω_x` (p. 63).  Closedness (`isClosed_left`, `isClosed_right`, the closedness in `IsGoodDomain`,
`isClosed_conjSat`) is auxiliary: it is available because `F` is non-archimedean (closed invariant
sets are completely invariant, BP §1.7, p. 31), which is why the structure needs
`[IsUltrametricDist F]`.  `mem_centralizerModAG` and `isInvariantClopen`
are auxiliary `A_G(F)`-equivariant clauses for `GSpin`, whose centre is not compact.  Smallness
and relative compactness modulo conjugation of `Ω_x` are printed (p. 250); their factorwise forms
(`small_left`, `small_right`, `exists_isCompact_left`, `exists_isCompact_right`, with a compact
set of representatives) and `txNormAbs_right` are auxiliary;
`diag_mem` and `isOpen_conjSat` follow from the other fields. -/
structure IsDiagProductDomain (N : Set ↥d.G) (N' : Set ↥(d.restrictFix x hx).G)
    (N'' : Set ↥(d.torusOf x)) (Ω' : Set ↥(d.restrictFix x hx).G) (Ω'' : Set ↥(d.torusOf x)) :
    Prop where
  one_mem_left : (1 : ↥(d.restrictFix x hx).G) ∈ Ω'
  isOpen_left : IsOpen Ω'
  isClosed_left : IsClosed Ω'
  conj_mem_left : ∀ g z : ↥(d.restrictFix x hx).G, z ∈ Ω' → g * z * g⁻¹ ∈ Ω'
  exists_isCompact_left : ∃ K ⊆ Ω', IsCompact K ∧
    ∀ z ∈ Ω', ∃ g : ↥(d.restrictFix x hx).G, ∃ k ∈ K, z = g * k * g⁻¹
  small_left : ∀ z ∈ Ω', ∃ g : ↥(d.restrictFix x hx).G, g * z * g⁻¹ ∈ N'
  self_mem_right : (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)) ∈ Ω''
  isOpen_right : IsOpen Ω''
  isClosed_right : IsClosed Ω''
  conj_mem_right : ∀ s t : ↥(d.torusOf x), t ∈ Ω'' → s * t * s⁻¹ ∈ Ω''
  exists_isCompact_right : ∃ K ⊆ Ω'', IsCompact K ∧
    ∀ t ∈ Ω'', ∃ s : ↥(d.torusOf x), ∃ k ∈ K, t = s * k * s⁻¹
  small_right : ∀ t ∈ Ω'', ∃ s : ↥(d.torusOf x), s * t * s⁻¹ ∈ N''
  txNormAbs_right : ∀ t ∈ Ω'', txNormAbs t = txNormAbs (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x))
  isGoodDomain : IsGoodDomain d.G d.lie (d.diag x) (d.centProdSet hx Ω' Ω'')
  diag_mem : d.diag x ∈ d.centProdSet hx Ω' Ω''
  small : ∀ y ∈ d.centProdSet hx Ω' Ω'', ∃ g : ↥d.G, g * d.diag x = d.diag x * g ∧ g * y * g⁻¹ ∈ N
  mem_centralizerModAG : ∀ g : ↥d.G, ∀ a ∈ d.AG, ∀ y ∈ d.centProdSet hx Ω' Ω'',
    ∀ z ∈ d.centProdSet hx Ω' Ω'', g * y * g⁻¹ = a * z → g ∈ d.centralizerModAG (d.diag x)
  isOpen_conjSat : IsOpen (d.conjSat (d.centProdSet hx Ω' Ω''))
  isClosed_conjSat : IsClosed (d.conjSat (d.centProdSet hx Ω' Ω''))
  isInvariantClopen :
    IsInvariantClopen d ((d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω''))

/-- **Product `G`-good domains at `diag x` exist** inside any neighbourhoods `N`, `N'`, `N''`
(Beuzart-Plessis, Astérisque 418, proof of Prop 11.6.1, p. 250: "Shrinking `Ω_x` if necessary,
we may assume that `Ω_x` decomposes as a product").

`Ω_x` is cut out of a `G`-good domain `Ω₀ ∋ diag x` (`exists_isGoodDomain_diag_modAG`): a box
`A' × A₁ × A₂` around `(1, x, x)` maps into `Ω₀`; `Ω'` is a domain at `1 ∈ G'_x(F)` whose points
are conjugate into `A' ∩ N'` (`exists_domain_conj_small`), and `Ω''` is the slice
`{t : (t, incl x) ∈ Ω₁}` of a domain `Ω₁` at `diag x` whose points are `G_x(F)`-conjugate into
`(A₁ ∩ A₂ ∩ N'') × C(V)` with `‖N(t)‖ = ‖N(x)‖`; conjugation by `centProd(g', s₁, s₂)` moves
`(t, incl x)` to `(s₁ t s₁⁻¹, incl x)`.  `Ω_x ⊆ Ω₀` is open in `G_x(F)` as `centProd` is open onto
`G_x(F)`, closed by `isClosed_centProd_preimage_image`, hence `G`-good (`IsGoodDomain.mono`);
`Ω_x^G` is open (`isOpen_conjSat_of_descentJac_ne_zero`) and closed
(`isClosed_conjSat_of_subset`).  Non-archimedean `F` only; the domains come from the
good-neighbourhood axiom `waldspurger_goodNbhd`. -/
theorem exists_isDiagProductDomain
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {N : Set ↥d.G} (hN : N ∈ 𝓝 (d.diag x))
    {N' : Set ↥(d.restrictFix x hx).G} (hN' : N' ∈ 𝓝 1)
    {N'' : Set ↥(d.torusOf x)} (hN'' : N'' ∈ 𝓝 ⟨x, d.self_mem_torusOf x⟩) :
    ∃ Ω' Ω'', d.IsDiagProductDomain hx N N' N'' Ω' Ω'' := by
  classical
  set xT : ↥(d.torusOf x) := ⟨x, d.self_mem_torusOf x⟩ with hxT
  have hcent : ∀ q, d.centProd hx q * d.diag x = d.diag x * d.centProd hx q := fun q =>
    Subgroup.mem_centralizer_singleton_iff.mp (by rw [← d.range_centProd hx hss]; exact ⟨q, rfl⟩)
  have hsurj : ∀ g : ↥d.G, g * d.diag x = d.diag x * g → ∃ q, d.centProd hx q = g :=
    fun g hg => by
      have : g ∈ (d.centProd hx).range := by
        rw [d.range_centProd hx hss]; exact Subgroup.mem_centralizer_singleton_iff.mpr hg
      exact this
  have hjx : d.centProd hx (1, (xT, xT)) = d.diag x := d.centProd_one_torus hx xT
  have hcc : Continuous fun q => (⟨d.centProd hx q,
      Subgroup.mem_centralizer_singleton_iff.mpr (hcent q)⟩ : ↥(Subgroup.centralizer {d.diag x})) :=
    (d.continuous_centProd hx).subtype_mk _
  -- a `G`-good domain `Ω₀` and a box around `(1, x, x)` mapping into it
  obtain ⟨Ω₀, hgood₀, hs₀, ⟨K₀, -, hK₀, hK₀conj⟩, hsmall₀, hrig₀, -, hGc₀⟩ :=
    d.exists_isGoodDomain_diag_modAG hss hN
  have hP₀ : d.centProd hx ⁻¹' Ω₀ ∈ 𝓝 ((1 : ↥(d.restrictFix x hx).G), (xT, xT)) :=
    (hgood₀.isOpen.preimage hcc).mem_nhds (by
      change d.centProd hx (1, (xT, xT)) ∈ Ω₀; rw [hjx]; exact hs₀)
  obtain ⟨A', hA', B, hB, hAB⟩ := mem_nhds_prod_iff.1 hP₀
  obtain ⟨A₁, hA₁, A₂, hA₂, hA₁₂⟩ := mem_nhds_prod_iff.1 hB
  -- the factor `Ω'`
  obtain ⟨Ω', h1Ω', -, hΩ'o, hΩ'c, hΩ'inv, ⟨K', hK'sub, hK', hK'conj⟩, hΩ'small, -, -⟩ :=
    (d.restrictFix x hx).exists_domain_conj_small 1 (isSS_one F) (inter_mem hA' hN')
  have hι : Continuous fun g : ↥(d.restrictFix x hx).G =>
      (⟨g, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.one_right g)⟩ :
        ↥(Subgroup.centralizer {(1 : ↥(d.restrictFix x hx).G)})) :=
    continuous_id.subtype_mk _
  have hΩ'inv' : ∀ g z : ↥(d.restrictFix x hx).G, z ∈ Ω' → g * z * g⁻¹ ∈ Ω' :=
    fun g z hz => hΩ'inv g (by rw [one_mul, mul_one]) z hz
  -- the factor `Ω''`
  have hO : A₁ ∩ A₂ ∩ N'' ∩ {t | txNormAbs t = txNormAbs xT} ∈ 𝓝 xT :=
    inter_mem (inter_mem (inter_mem hA₁ hA₂) hN'') ((isOpen_txNormAbs_eq xT).mem_nhds rfl)
  obtain ⟨u, hu, huO⟩ := (mem_nhds_subtype (d.torusOf x : Set ↥(GSpin d.QW)) xT _).1 hO
  have hM₁ : d.fst ⁻¹' u ∈ 𝓝 (d.diag x) := d.continuous_fst.continuousAt.preimage_mem_nhds hu
  obtain ⟨Ω₁, hsΩ₁, -, hΩ₁o, hΩ₁c, hΩ₁inv, ⟨K₁, hK₁sub, hK₁, hK₁conj⟩, hΩ₁small, -, -⟩ :=
    d.exists_domain_conj_small (d.diag x) (isSS_diag_of_isSS d hss) hM₁
  set Ω'' : Set ↥(d.torusOf x) := {t | d.centProd hx (1, (t, xT)) ∈ Ω₁} with hΩ''def
  have hjc : Continuous fun t : ↥(d.torusOf x) => (⟨d.centProd hx (1, (t, xT)),
      Subgroup.mem_centralizer_singleton_iff.mpr (hcent _)⟩ :
        ↥(Subgroup.centralizer {d.diag x})) :=
    hcc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hxΩ'' : xT ∈ Ω'' := by
    change d.centProd hx (1, (xT, xT)) ∈ Ω₁
    rw [hjx]; exact hsΩ₁
  have hΩ''inv : ∀ s t : ↥(d.torusOf x), t ∈ Ω'' → s * t * s⁻¹ ∈ Ω'' := by
    intro s t ht
    have e := d.centProd_conj_centProd_one_torus hx (1, (s, 1)) t
    change d.centProd hx (1, (s * t * s⁻¹, xT)) ∈ Ω₁
    rw [← e]
    exact hΩ₁inv _ (hcent _) _ ht
  have hsmall'' : ∀ t ∈ Ω'', ∃ s : ↥(d.torusOf x),
      s * t * s⁻¹ ∈ A₁ ∩ A₂ ∩ N'' ∩ {t | txNormAbs t = txNormAbs xT} := by
    intro t ht
    obtain ⟨g, hg, hgM⟩ := hΩ₁small _ ht
    obtain ⟨q, rfl⟩ := hsurj g hg
    rw [d.centProd_conj_centProd_one_torus hx, Set.mem_preimage, d.centProd_one_torus hx] at hgM
    exact ⟨q.2.1, huO hgM⟩
  have hν : ∀ t ∈ Ω'', txNormAbs t = txNormAbs xT := by
    intro t ht
    obtain ⟨s, hs⟩ := hsmall'' t ht
    rw [← txNormAbs_conj s t]
    exact hs.2
  have hK'' : ∃ K ⊆ Ω'', IsCompact K ∧ ∀ t ∈ Ω'', ∃ s : ↥(d.torusOf x), ∃ k ∈ K,
      t = s * k * s⁻¹ := by
    have hpX : Topology.IsClosedEmbedding fun y : ↥(GSpin d.QW) => d.pair (y, d.incl x) :=
      Function.LeftInverse.isClosedEmbedding (f := d.fst) (fun _ => rfl) d.continuous_fst
        (d.continuous_pair.comp (continuous_id.prodMk continuous_const))
    refine ⟨{t | d.centProd hx (1, (t, xT)) ∈ K₁}, fun t ht => hK₁sub ht, ?_, ?_⟩
    · have e : {t : ↥(d.torusOf x) | d.centProd hx (1, (t, xT)) ∈ K₁} = Subtype.val ⁻¹'
          ((fun y : ↥(GSpin d.QW) => d.pair (y, d.incl x)) ⁻¹' K₁) := by
        ext t
        exact iff_of_eq (congrArg (· ∈ K₁) (d.centProd_one_torus hx t))
      rw [e]
      exact (d.isClosed_torusOf x).isClosedEmbedding_subtypeVal.isCompact_preimage
        (hpX.isCompact_preimage hK₁)
    · intro t ht
      obtain ⟨g, hg, k, hk, hjt⟩ := hK₁conj _ ht
      obtain ⟨q, rfl⟩ := hsurj g hg
      refine ⟨q.2.1, q.2.1⁻¹ * t * q.2.1⁻¹⁻¹, ?_, by group⟩
      change d.centProd hx (1, ((q⁻¹).2.1 * t * (q⁻¹).2.1⁻¹, xT)) ∈ K₁
      rw [← d.centProd_conj_centProd_one_torus hx, map_inv, hjt]
      convert hk using 1
      group
  -- the product `Ω_x`
  set P := Ω' ×ˢ (Ω'' ×ˢ Ω'') with hPdef
  have hPinv : ∀ q, ∀ p ∈ P, q * p * q⁻¹ ∈ P := fun q p hp =>
    ⟨hΩ'inv' _ _ hp.1, hΩ''inv _ _ hp.2.1, hΩ''inv _ _ hp.2.2⟩
  have hPsub : d.centProdSet hx Ω' Ω'' ⊆ Ω₀ := by
    rintro _ ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
    obtain ⟨h', -, hh'⟩ := hΩ'small _ hp1
    obtain ⟨s₁, hs₁⟩ := hsmall'' _ hp2
    obtain ⟨s₂, hs₂⟩ := hsmall'' _ hp3
    have hin : d.centProd hx ((h', (s₁, s₂)) * p * (h', (s₁, s₂))⁻¹) ∈ Ω₀ :=
      hAB ⟨hh'.1, hA₁₂ ⟨hs₁.1.1.1, hs₂.1.1.2⟩⟩
    have e : d.centProd hx p = d.centProd hx (h', (s₁, s₂))⁻¹ *
        d.centProd hx ((h', (s₁, s₂)) * p * (h', (s₁, s₂))⁻¹) *
          (d.centProd hx (h', (s₁, s₂))⁻¹)⁻¹ := by
      simp only [map_mul, map_inv]; group
    rw [e]
    exact hgood₀.conj_mem _ (hcent _) _ hin
  have hPo : IsOpen P := (hΩ'o.preimage hι).prod ((hΩ₁o.preimage hjc).prod (hΩ₁o.preimage hjc))
  have hPc : IsClosed P :=
    (hΩ'c.preimage hι).prod ((hΩ₁c.preimage hjc).prod (hΩ₁c.preimage hjc))
  have himg : (Subtype.val ⁻¹' d.centProdSet hx Ω' Ω'' :
      Set ↥(Subgroup.centralizer {d.diag x})) = d.centProdCent hx hss '' P := by
    ext z
    constructor
    · rintro ⟨p, hp, hpz⟩
      exact ⟨p, hp, Subtype.ext hpz⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  have hopen : IsOpen (Subtype.val ⁻¹' d.centProdSet hx Ω' Ω'' :
      Set ↥(Subgroup.centralizer {d.diag x})) := by
    rw [himg]; exact d.isOpenMap_centProdCent hx hss P hPo
  have hclosed : IsClosed (Subtype.val ⁻¹' d.centProdSet hx Ω' Ω'' :
      Set ↥(Subgroup.centralizer {d.diag x})) := by
    have hq := (d.isOpenMap_centProdCent hx hss).isQuotientMap hcc
      (d.surjective_centProdCent hx hss)
    rw [← hq.isClosed_preimage]
    exact isClosed_centProd_preimage_image hx hPc fun p hp => ⟨hν _ hp.2.1, hν _ hp.2.2⟩
  have hinvx : ∀ g : ↥d.G, g * d.diag x = d.diag x * g → ∀ y ∈ d.centProdSet hx Ω' Ω'',
      g * y * g⁻¹ ∈ d.centProdSet hx Ω' Ω'' := by
    intro g hg _ ⟨p, hp, hpy⟩
    obtain ⟨q, rfl⟩ := hsurj g hg
    exact ⟨q * p * q⁻¹, hPinv q p hp, by rw [map_mul, map_mul, map_inv, hpy]⟩
  have hgood := hgood₀.mono hPsub hopen hclosed hinvx
  have hsatO : IsOpen (d.conjSat (d.centProdSet hx Ω' Ω'')) :=
    isOpen_conjSat_of_descentJac_ne_zero hgood.commute hgood.isOpen hgood.descentJac_ne_zero
  have hsatC : IsClosed (d.conjSat (d.centProdSet hx Ω' Ω'')) :=
    isClosed_conjSat_of_subset hgood₀ hGc₀ hPsub hgood.isClosed hgood.conj_mem
  refine ⟨Ω', Ω'', h1Ω', hΩ'o.preimage hι, hΩ'c.preimage hι, hΩ'inv',
    ⟨K', hK'sub, hK', fun z hz => ?_⟩, fun z hz => ?_, hxΩ'', hΩ₁o.preimage hjc,
    hΩ₁c.preimage hjc, hΩ''inv, hK'', fun t ht => ?_, hν, hgood,
    ⟨(1, (xT, xT)), ⟨h1Ω', hxΩ'', hxΩ''⟩, hjx⟩, fun y hy => hsmall₀ y (hPsub hy),
    fun g a ha y hy z hz h => hrig₀ g a ha y (hPsub hy) z (hPsub hz) h, hsatO, hsatC, ?_⟩
  · obtain ⟨g, -, k, hk, e⟩ := hK'conj z hz
    exact ⟨g, k, hk, e⟩
  · obtain ⟨g, -, hg⟩ := hΩ'small z hz
    exact ⟨g, hg.2⟩
  · obtain ⟨s, hs⟩ := hsmall'' t ht
    exact ⟨s, hs.1.2⟩
  · refine d.isInvariantClopen_AG_mul hsatO hsatC (fun g y hy => conj_mem_conjSat hy g) hK₀
      fun g hg => ?_
    obtain ⟨h, y, hy, rfl⟩ := hg
    obtain ⟨z, -, k, hk, rfl⟩ := hK₀conj y (hPsub hy)
    exact ⟨h * z, k, hk, by group⟩


variable {d hx} in
/-- `IsDiagProductDomain` is monotone in the neighbourhoods `N`, `N'`, `N''` (they enter only
through the smallness clauses). -/
theorem IsDiagProductDomain.mono {N N₂ : Set ↥d.G} {N' N'₂ : Set ↥(d.restrictFix x hx).G}
    {N'' N''₂ : Set ↥(d.torusOf x)} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hN : N ⊆ N₂) (hN' : N' ⊆ N'₂)
    (hN'' : N'' ⊆ N''₂) : d.IsDiagProductDomain hx N₂ N'₂ N''₂ Ω' Ω'' where
  __ := h
  small_left z hz := let ⟨g, hg⟩ := h.small_left z hz; ⟨g, hN' hg⟩
  small_right t ht := let ⟨s, hs⟩ := h.small_right t ht; ⟨s, hN'' hs⟩
  small y hy := let ⟨g, hg, hgy⟩ := h.small y hy; ⟨g, hg, hN hgy⟩

variable {d hx} in
/-- `Ω'` lies in every `G'_x(F)`-conjugation-invariant set containing `M'`. -/
theorem IsDiagProductDomain.left_subset {M : Set ↥d.G} {M' Ω' S' : Set ↥(d.restrictFix x hx).G}
    {M'' Ω'' : Set ↥(d.torusOf x)} (hP : d.IsDiagProductDomain hx M M' M'' Ω' Ω'')
    (hM : M' ⊆ S') (hS : ∀ g z, z ∈ S' → g * z * g⁻¹ ∈ S') : Ω' ⊆ S' := fun z hz => by
  obtain ⟨g, hg⟩ := hP.small_left z hz
  simpa [mul_assoc] using hS g⁻¹ _ (hM hg)

variable {d hx} in
/-- `Ω''` lies in every `T_x(F)`-conjugation-invariant set containing `M''`. -/
theorem IsDiagProductDomain.right_subset {M : Set ↥d.G} {M' Ω' : Set ↥(d.restrictFix x hx).G}
    {M'' Ω'' S'' : Set ↥(d.torusOf x)} (hP : d.IsDiagProductDomain hx M M' M'' Ω' Ω'')
    (hM : M'' ⊆ S'') (hS : ∀ s t, t ∈ S'' → s * t * s⁻¹ ∈ S'') : Ω'' ⊆ S'' := fun t ht => by
  obtain ⟨s, hs⟩ := hP.small_right t ht
  simpa [mul_assoc] using hS s⁻¹ _ (hM hs)

variable {d hx} in
/-- **Descent domains survive shrinking `Ω`**: in `IsDescentDomain` the set `Ω` enters only
through `IsInvariantClopen d Ω`, `diag x ∈ Ω` and the hypothesis `diag t ∈ Ω` of the covering
clause, so a smaller invariant open and closed `Ω₂ ∋ diag x` gives a descent domain with the same
`ω'`, `U`. -/
theorem IsDescentDomain.anti_domain {N : Set ↥(GSpin d.QW)} {N' : Set ↥(d.restrictFix x hx).G}
    {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)} {Ω Ω₂ : Set ↥d.G}
    (h : d.IsDescentDomain hx N N' ω' U Ω) (hΩ₂ : IsInvariantClopen d Ω₂)
    (hx₂ : d.diag x ∈ Ω₂) (hsub : Ω₂ ⊆ Ω) : d.IsDescentDomain hx N N' ω' U Ω₂ := by
  unfold IsDescentDomain at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hΩ₂, hx₂, h11, fun t ht => h12 t (hsub ht), h13, h14,
    h15, h16, h17, h18⟩

/-- **Product good domains inside descent domains** (Thesis Prop 12.3.1; the product
decomposition of BP Astérisque 418, proof of Prop 11.6.1, p. 250).  For `x` semisimple and
`W` not a hyperbolic plane there are a descent domain `(ω', U, Ω)` at `x` inside `(N, N')`
(`IsDescentDomain`, from `exists_descentDomain`) with `Ω = A_G(F) Ω_x^G`, and a product good
domain `Ω_x = centProdSet Ω' Ω''` (`IsDiagProductDomain`) inside `(M, M', M'')` with `Ω' ⊆ ω'` and
`Ω'' ⊆ U`.  Non-archimedean `F` only; it rests on `waldspurger_goodNbhd` (through
`exists_isDiagProductDomain` and `exists_isDescentDomain`). -/
theorem exists_isDescentDomain_isDiagProductDomain
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW : ¬ IsHypPlane d.QW)
    {N : Set ↥(GSpin d.QW)} (hN : N ∈ 𝓝 x) {N' : Set ↥(d.restrictFix x hx).G}
    (hN' : N' ∈ 𝓝 (1 : ↥(d.restrictFix x hx).G))
    {M : Set ↥d.G} (hM : M ∈ 𝓝 (d.diag x)) {M' : Set ↥(d.restrictFix x hx).G}
    (hM' : M' ∈ 𝓝 1) {M'' : Set ↥(d.torusOf x)} (hM'' : M'' ∈ 𝓝 ⟨x, d.self_mem_torusOf x⟩) :
    ∃ (ω' : Set ↥(d.restrictFix x hx).G) (U : Set ↥(GSpin d.QW))
      (Ω' : Set ↥(d.restrictFix x hx).G) (Ω'' : Set ↥(d.torusOf x)),
      d.IsDiagProductDomain hx M M' M'' Ω' Ω'' ∧
      d.IsDescentDomain hx N N' ω' U ((d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω'')) ∧
      Ω' ⊆ ω' ∧ ∀ t ∈ Ω'', (t : ↥(GSpin d.QW)) ∈ U := by
  obtain ⟨ω', U, Ω, hD⟩ := d.exists_isDescentDomain hx hss hW hN hN'
  have hD' := hD
  obtain ⟨hω', h1ω', hxU, -, -, hUoT, -, hUpm, hΩ, hxΩ, -⟩ := hD'
  obtain ⟨Ω', Ω'', hP⟩ := d.exists_isDiagProductDomain hx hss (inter_mem hM (hΩ.1.mem_nhds hxΩ))
    (inter_mem hM' (hω'.1.mem_nhds h1ω')) (inter_mem hM'' (hUoT.mem_nhds hxU))
  have hsub : (d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω'') ⊆ Ω := by
    rintro _ ⟨a, ha, _, ⟨h, y, hy, rfl⟩, rfl⟩
    obtain ⟨g, -, hgy⟩ := hP.small y hy
    have hyΩ : y ∈ Ω := by
      have := hΩ.2.2.1 g⁻¹ _ hgy.2
      rwa [show g⁻¹ * (g * y * g⁻¹) * g⁻¹⁻¹ = y by group] at this
    exact hΩ.2.2.2 ⟨a, ha⟩ _ (hΩ.2.2.1 h y hyΩ)
  refine ⟨ω', U, Ω', Ω'', hP.mono Set.inter_subset_left Set.inter_subset_left
    Set.inter_subset_left, hD.anti_domain hP.isInvariantClopen
      ⟨1, d.AG.one_mem, d.diag x, subset_conjSat _ hP.diag_mem, one_mul _⟩ hsub,
    hP.left_subset Set.inter_subset_right hω'.2.2.1,
    hP.right_subset Set.inter_subset_right fun s _ ht =>
      hUpm s (Or.inl (mul_inv_eq_iff_eq_mul.mpr
        (Subgroup.mem_centralizer_singleton_iff.mp s.2.1))) _ ht⟩

end Product

end GGPData

end GSpinGGP
