/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DiagNbhdProduct

/-!
# Compact support of functions of product type on a product good domain

Let `Ω_x = centProdSet Ω' Ω''` be a product good domain at `diag x` (`IsDiagProductDomain`) and
`f' ⊗ f₁ ⊗ f₂` a tensor of functions on `G'_x(F)`, `T_x(F)`, `T_x(F)` compactly supported
modulo their central scalars (`A_{G'_x}(F)`, `F^×`, `F^×`), as the test functions `ScuspTestFn`,
`TxScuspTestFn` are.  Then `1_{Ω_x} · prodFn f' f₁ f₂` is compactly supported on `G(F)`
(`IsDiagProductDomain.hasCompactSupport_indicator_prodFn`): in Beuzart-Plessis, Astérisque 418,
proof of Prop 11.6.1, p. 250, `f_x = f'_x ⊗ (f''_{x,1} ⊗ f''_{x,2})` with `f'_x ∈ S_scusp(Ω'_x)`,
`f''_{x,i} ∈ S_scusp(Ω''_x)`, compactly supported in `Ω_x`; here the factors are only compactly
supported modulo scalars and the compactness comes from intersecting with `Ω_x`.

Proof: a point of the support is `centProd(c', e₁ k₁, e₂ k₂)` with `c'`, `k₁`, `k₂` in compact
sets and scalars `e₁`, `e₂ ∈ F^×` (the scalars of `A_{G'_x}(F)`, which off hyperbolic planes are
the scalar pairs, move into the torus factors through the kernel of `centProd`).  The norms
`‖N_W(g_W)‖`, `‖N_V(g_V)‖` of the two components (`N = detChar`) are characters, so they are
bounded above and below on `Ω_x` (each factor is compact modulo conjugation) and on the compact
sets; they scale by `‖eᵢ‖^{dim C}`, which confines `eᵢ` to a compact set of `F^×`.
-/

noncomputable section

open Filter Topology Pointwise Set

namespace GSpinGGP

namespace GGPData

/-- `‖ψ‖` and `‖ψ‖⁻¹` are bounded on every set whose points are conjugate into a compact set,
for a continuous character `ψ : M →* F^×`. -/
private theorem exists_norm_char_bound {F : Type} [NormedField F] {M : Type*} [Group M]
    [TopologicalSpace M] [IsTopologicalGroup M] (ψ : M →* Fˣ)
    (hψ : Continuous fun m => ((ψ m : Fˣ) : F)) {K S : Set M} (hK : IsCompact K)
    (hS : ∀ s ∈ S, ∃ g : M, ∃ k ∈ K, s = g * k * g⁻¹) :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ S, ‖((ψ s : Fˣ) : F)‖ ≤ B ∧ ‖((ψ s : Fˣ) : F)‖⁻¹ ≤ B := by
  obtain ⟨B₁, hB₁⟩ := hK.bddAbove_image hψ.norm.continuousOn
  obtain ⟨B₂, hB₂⟩ := hK.bddAbove_image (hψ.comp continuous_inv).norm.continuousOn
  refine ⟨max (max B₁ B₂) 1, by positivity, fun s hs => ?_⟩
  obtain ⟨g, k, hk, rfl⟩ := hS s hs
  have e : ψ (g * k * g⁻¹) = ψ k := by
    rw [map_mul, map_mul, map_inv, mul_comm (ψ g), mul_inv_cancel_right]
  have hinv : ‖((ψ k⁻¹ : Fˣ) : F)‖ = ‖((ψ k : Fˣ) : F)‖⁻¹ := by
    rw [map_inv, Units.val_inv_eq_inv_val, norm_inv]
  rw [e]
  refine ⟨(hB₁ ⟨k, hk, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  rw [← hinv]
  exact (hB₂ ⟨k, hk, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- The bounded case of `exists_norm_char_bound` (a compact set, no conjugation). -/
private theorem exists_norm_char_bound_of_isCompact {F : Type} [NormedField F] {M : Type*}
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M] (ψ : M →* Fˣ)
    (hψ : Continuous fun m => ((ψ m : Fˣ) : F)) {K : Set M} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ K, ‖((ψ s : Fˣ) : F)‖ ≤ B ∧ ‖((ψ s : Fˣ) : F)‖⁻¹ ≤ B :=
  exists_norm_char_bound ψ hψ hK fun s hs => ⟨1, s, hs, by group⟩

/-- `u v = w X z` with `u, v, w, z` and their inverses at most `B` gives `X ≤ B⁴ ≤ B⁸ X`. -/
private theorem bound_of_mul_eq {u v w z X B : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hz : 0 < z) (h : u * v = w * X * z) (hu₁ : u ≤ B) (hv₁ : v ≤ B) (hw₁ : w⁻¹ ≤ B)
    (hz₁ : z⁻¹ ≤ B) (hu₂ : u⁻¹ ≤ B) (hv₂ : v⁻¹ ≤ B) (hw₂ : w ≤ B) (hz₂ : z ≤ B) :
    X ≤ B ^ 4 ∧ 1 ≤ B ^ 4 * X := by
  have hX : X = u * v * w⁻¹ * z⁻¹ := by
    field_simp
    linarith
  have hXp : 0 < X := by rw [hX]; positivity
  have hXi : X⁻¹ = u⁻¹ * v⁻¹ * w * z := by rw [hX]; field_simp
  have hB : 0 ≤ B := hu.le.trans hu₁
  have h3 : 0 ≤ B * B * B := by positivity
  have h2 : 0 ≤ B * B := by positivity
  constructor
  · rw [hX, pow_succ, pow_succ, pow_succ, pow_one]
    gcongr
  · have : X⁻¹ ≤ B ^ 4 := by
      rw [hXi, pow_succ, pow_succ, pow_succ, pow_one]
      gcongr
    calc (1 : ℝ) = X⁻¹ * X := (inv_mul_cancel₀ hXp.ne').symm
      _ ≤ B ^ 4 * X := by gcongr

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- `centProd(c', s₁ k₁, s₂ k₂)` from a preimage `((a₁, a₂) c', b₁ k₁, b₂ k₂)`: the scalar pair
moves into the torus factors through the kernel of `centProd`. -/
private theorem centProd_scalarPair_mul (a₁ a₂ b₁ b₂ : Fˣ) (c' : ↥(d.restrictFix x hx).G)
    (k₁ k₂ : ↥(d.torusOf x)) :
    d.centProd hx ((d.restrictFix x hx).scalarPair a₁ a₂ * c',
        (d.txScalar x b₁ * k₁, d.txScalar x b₂ * k₂)) =
      d.centProd hx (c', (d.txScalar x (a₁ * b₁) * k₁, d.txScalar x (a₂ * b₂) * k₂)) := by
  have e : (((d.restrictFix x hx).scalarPair a₁ a₂ * c',
      (d.txScalar x b₁ * k₁, d.txScalar x b₂ * k₂)) :
        ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) =
      d.centProdKer hx (a₁, a₂) *
        (c', (d.txScalar x (a₁ * b₁) * k₁, d.txScalar x (a₂ * b₂) * k₂)) := by
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
    · simp only [centProdKer, Prod.snd_mul, Prod.fst_mul, map_mul, map_inv]
      group
  rw [e, map_mul, centProd_centProdKer, one_mul]

/-- The first component of `centProd(g', t₁, t₂)` is `ι(g')_W t₁`. -/
private theorem fst_centProd (g' : ↥(d.restrictFix x hx).G) (t₁ t₂ : ↥(d.torusOf x)) :
    d.fst (d.centProd hx (g', (t₁, t₂))) = d.fst (d.fixEmbed hx g') * t₁ := by
  rw [centProd_apply, map_mul, fst_pair]

/-- The second component of `centProd(g', t₁, t₂)` is `ι(g')_V incl(t₂)`. -/
private theorem snd_centProd (g' : ↥(d.restrictFix x hx).G) (t₁ t₂ : ↥(d.torusOf x)) :
    d.snd (d.centProd hx (g', (t₁, t₂))) = d.snd (d.fixEmbed hx g') * d.incl t₂ := by
  rw [centProd_apply, map_mul, snd_pair]

section Support

variable [IsUltrametricDist F] {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G}
  {N'' : Set ↥(d.torusOf x)} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}

/-- `‖N_W(c k)‖ = ‖c‖^{dim C(W)} ‖N_W(k)‖` on `T_x(F)`. -/
private theorem norm_detChar_txScalar_mul (e : Fˣ) (k : ↥(d.torusOf x)) :
    ‖((detChar d.QW ((d.txScalar x e * k : ↥(d.torusOf x)) : ↥(GSpin d.QW)) : Fˣ) : F)‖ =
      ‖(e : F)‖ ^ Module.finrank F (CliffordAlgebra d.QW) *
        ‖((detChar d.QW (k : ↥(GSpin d.QW)) : Fˣ) : F)‖ := by
  rw [Subgroup.coe_mul, map_mul, Units.val_mul, norm_mul, coe_txScalar, detChar_scalarGSpin,
    norm_pow]

/-- `‖N_V(incl(c k))‖ = ‖c‖^{dim C(V)} ‖N_V(incl k)‖` on `T_x(F)`. -/
private theorem norm_detChar_incl_txScalar_mul (e : Fˣ) (k : ↥(d.torusOf x)) :
    ‖((detChar d.QV (d.incl ((d.txScalar x e * k : ↥(d.torusOf x)) : ↥(GSpin d.QW))) : Fˣ) :
        F)‖ =
      ‖(e : F)‖ ^ Module.finrank F (CliffordAlgebra d.QV) *
        ‖((detChar d.QV (d.incl (k : ↥(GSpin d.QW))) : Fˣ) : F)‖ := by
  rw [Subgroup.coe_mul, map_mul d.incl, coe_txScalar, incl_scalarGSpin, map_mul, Units.val_mul,
    norm_mul, detChar_scalarGSpin, norm_pow]

/-- **Functions of product type are compactly supported on a product good domain**: for
`f'` compactly supported modulo `A_{G'_x}(F)` and `f₁`, `f₂` compactly supported modulo the
scalars `F^×` of `T_x(F)`, `1_{Ω_x} · prodFn f' f₁ f₂` has compact support on `G(F)`, where
`Ω_x = centProdSet Ω' Ω''` is a product good domain (`IsDiagProductDomain`; only the relative
compactness modulo conjugation of `Ω'` and `Ω''` is used).  `W'_x`, `V'_x` are not hyperbolic
planes, so that `A_{G'_x}(F)` consists of scalar pairs.

Beuzart-Plessis, Astérisque 418, proof of Prop 11.6.1, p. 250, takes `f_x = f'_x ⊗ (f''_{x,1} ⊗
f''_{x,2})` with factors in `S_scusp(Ω'_x)`, `S_scusp(Ω''_x)`, compactly supported in the
factors; for `GSpin`, where `A_{G'_x}(F)` and the scalars of `T_x(F)` are not compact, the
factors are compactly supported modulo these scalars (`ScuspTestFn`, `TxScuspTestFn`), and the
compact support of the product on `Ω_x` is this lemma (auxiliary). -/
theorem IsDiagProductDomain.hasCompactSupport_indicator_prodFn
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'')
    {f' : ↥(d.restrictFix x hx).G → ℂ} (hf' : HasCompactSupportModAG (d.restrictFix x hx) f')
    {f₁ f₂ : ↥(d.torusOf x) → ℂ} (h₁ : d.HasCompactSupportModTxScalars x f₁)
    (h₂ : d.HasCompactSupportModTxScalars x f₂) :
    HasCompactSupport ((d.centProdSet hx Ω' Ω'').indicator (d.prodFn hx f' f₁ f₂)) := by
  classical
  obtain ⟨C', hC', hs'⟩ := hf'
  obtain ⟨C₁, hC₁, hs₁⟩ := h₁
  obtain ⟨C₂, hC₂, hs₂⟩ := h₂
  obtain ⟨K', -, hK', hK'c⟩ := h.exists_isCompact_left
  obtain ⟨K'', -, hK'', hK''c⟩ := h.exists_isCompact_right
  -- the norms of the two components, as characters of the factors
  set ψW' : ↥(d.restrictFix x hx).G →* Fˣ := (detChar d.QW).comp (d.fst.comp (d.fixEmbed hx))
  set ψV' : ↥(d.restrictFix x hx).G →* Fˣ := (detChar d.QV).comp (d.snd.comp (d.fixEmbed hx))
  set ψW'' : ↥(d.torusOf x) →* Fˣ := (detChar d.QW).comp (d.torusOf x).subtype
  set ψV'' : ↥(d.torusOf x) →* Fˣ := (detChar d.QV).comp (d.incl.comp (d.torusOf x).subtype)
  have cW' : Continuous fun m => ((ψW' m : Fˣ) : F) :=
    (continuous_detChar d.QW).comp (d.continuous_fst.comp (d.continuous_fixEmbed hx))
  have cV' : Continuous fun m => ((ψV' m : Fˣ) : F) :=
    (continuous_detChar d.QV).comp (d.continuous_snd.comp (d.continuous_fixEmbed hx))
  have cW'' : Continuous fun m => ((ψW'' m : Fˣ) : F) :=
    (continuous_detChar d.QW).comp continuous_subtypeVal
  have cV'' : Continuous fun m => ((ψV'' m : Fˣ) : F) :=
    (continuous_detChar d.QV).comp (d.continuous_incl.comp continuous_subtypeVal)
  obtain ⟨B₁, -, hb₁⟩ := exists_norm_char_bound ψW' cW' hK' hK'c
  obtain ⟨B₂, -, hb₂⟩ := exists_norm_char_bound ψV' cV' hK' hK'c
  obtain ⟨B₃, -, hb₃⟩ := exists_norm_char_bound ψW'' cW'' hK'' hK''c
  obtain ⟨B₄, -, hb₄⟩ := exists_norm_char_bound ψV'' cV'' hK'' hK''c
  obtain ⟨B₅, -, hb₅⟩ := exists_norm_char_bound_of_isCompact ψW' cW' hC'
  obtain ⟨B₆, -, hb₆⟩ := exists_norm_char_bound_of_isCompact ψV' cV' hC'
  obtain ⟨B₇, -, hb₇⟩ := exists_norm_char_bound_of_isCompact ψW'' cW'' hC₁
  obtain ⟨B₈, -, hb₈⟩ := exists_norm_char_bound_of_isCompact ψV'' cV'' hC₂
  set B := max (max (max B₁ B₂) (max B₃ B₄)) (max (max B₅ B₆) (max B₇ B₈)) with hB
  have le : ∀ {r : ℝ} {B' : ℝ}, B' ≤ B → r ≤ B' → r ≤ B := fun h1 h2 => h2.trans h1
  have l1 : B₁ ≤ B := by simp only [hB, le_max_iff, le_refl, true_or]
  have l2 : B₂ ≤ B := by simp only [hB, le_max_iff, le_refl, true_or, or_true]
  have l3 : B₃ ≤ B := by simp only [hB, le_max_iff, le_refl, true_or, or_true]
  have l4 : B₄ ≤ B := by simp only [hB, le_max_iff, le_refl, true_or, or_true]
  have l5 : B₅ ≤ B := by simp only [hB, le_max_iff, le_refl, true_or, or_true]
  have l6 : B₆ ≤ B := by simp only [hB, le_max_iff, le_refl, true_or, or_true]
  have l7 : B₇ ≤ B := by simp only [hB, le_max_iff, le_refl, true_or, or_true]
  have l8 : B₈ ≤ B := by simp only [hB, le_max_iff, le_refl, or_true]
  -- the compact set
  set nW := Module.finrank F (CliffordAlgebra d.QW)
  set nV := Module.finrank F (CliffordAlgebra d.QV)
  set EW : Set Fˣ := {c | ‖(c : F)‖ ^ nW ≤ B ^ 4 ∧ 1 ≤ B ^ 4 * ‖(c : F)‖ ^ nW}
  set EV : Set Fˣ := {c | ‖(c : F)‖ ^ nV ≤ B ^ 4 ∧ 1 ≤ B ^ 4 * ‖(c : F)‖ ^ nV}
  have hEW : IsCompact EW := isCompact_units_norm_pow Module.finrank_pos _ _
  have hEV : IsCompact EV := isCompact_units_norm_pow Module.finrank_pos _ _
  have cT : Continuous (d.txScalar x) := (continuous_scalarGSpin d.QW).subtype_mk _
  set Φ : ↥(d.restrictFix x hx).G × ((Fˣ × ↥(d.torusOf x)) × (Fˣ × ↥(d.torusOf x))) → ↥d.G :=
    fun r => d.centProd hx (r.1, (d.txScalar x r.2.1.1 * r.2.1.2, d.txScalar x r.2.2.1 * r.2.2.2))
  have cΦ : Continuous Φ :=
    (d.continuous_centProd hx).comp (_root_.continuous_fst.prodMk
      (((cT.comp (_root_.continuous_fst.comp
            (_root_.continuous_fst.comp _root_.continuous_snd))).mul
          (_root_.continuous_snd.comp (_root_.continuous_fst.comp _root_.continuous_snd))).prodMk
        ((cT.comp (_root_.continuous_fst.comp
            (_root_.continuous_snd.comp _root_.continuous_snd))).mul
          (_root_.continuous_snd.comp (_root_.continuous_snd.comp _root_.continuous_snd)))))
  refine HasCompactSupport.intro
    ((hC'.prod ((hEW.prod hC₁).prod (hEV.prod hC₂))).image cΦ) fun g hg => ?_
  by_contra hne
  obtain ⟨hgΩ, hgs⟩ := Set.indicator_apply_ne_zero.1 hne
  obtain ⟨⟨g', t₁, t₂⟩, ⟨hp1, hp2, hp3⟩, rfl⟩ := support_prodFn_subset f' f₁ f₂ hgs
  obtain ⟨a, ha, c', hc', rfl⟩ := hs' hp1
  obtain ⟨a₁, a₂, rfl⟩ := (d.restrictFix x hx).exists_eq_scalarPair_of_mem_AG hW' hV' ha
  obtain ⟨_, ⟨b₁, rfl⟩, k₁, hk₁, rfl⟩ := hs₁ hp2
  obtain ⟨_, ⟨b₂, rfl⟩, k₂, hk₂, rfl⟩ := hs₂ hp3
  rw [centProd_scalarPair_mul] at hgΩ hg
  obtain ⟨⟨q', u₁, u₂⟩, ⟨hq', hu₁, hu₂⟩, eq⟩ := hgΩ
  apply hg
  refine ⟨(c', ((a₁ * b₁, k₁), (a₂ * b₂, k₂))), ⟨hc', ⟨?_, hk₁⟩, ⟨?_, hk₂⟩⟩, rfl⟩
  · have eW := congrArg (fun g => ‖((detChar d.QW (d.fst g) : Fˣ) : F)‖) eq
    simp only [fst_centProd] at eW
    rw [map_mul (detChar d.QW), map_mul (detChar d.QW), Units.val_mul, Units.val_mul, norm_mul,
      norm_mul, norm_detChar_txScalar_mul] at eW
    obtain ⟨u1, u2⟩ := hb₁ q' hq'
    obtain ⟨v1, v2⟩ := hb₃ u₁ hu₁
    obtain ⟨w1, w2⟩ := hb₅ c' hc'
    obtain ⟨z1, z2⟩ := hb₇ k₁ hk₁
    have npos : ∀ c : Fˣ, 0 < ‖(c : F)‖ := fun c => norm_pos_iff.2 c.ne_zero
    have e : ‖((ψW' q' : Fˣ) : F)‖ * ‖((ψW'' u₁ : Fˣ) : F)‖ =
        ‖((ψW' c' : Fˣ) : F)‖ * ‖((a₁ * b₁ : Fˣ) : F)‖ ^ nW * ‖((ψW'' k₁ : Fˣ) : F)‖ := by
      refine eW.trans ?_
      simp only [ψW', ψW'', MonoidHom.comp_apply, Subgroup.coe_subtype]
      ring
    exact bound_of_mul_eq (npos _) (npos _) (npos _) (npos _) e
      (le l1 u1) (le l3 v1) (le l5 w2) (le l7 z2) (le l1 u2) (le l3 v2) (le l5 w1) (le l7 z1)
  · have eV := congrArg (fun g => ‖((detChar d.QV (d.snd g) : Fˣ) : F)‖) eq
    simp only [snd_centProd] at eV
    rw [map_mul (detChar d.QV), map_mul (detChar d.QV), Units.val_mul, Units.val_mul, norm_mul,
      norm_mul, norm_detChar_incl_txScalar_mul] at eV
    obtain ⟨u1, u2⟩ := hb₂ q' hq'
    obtain ⟨v1, v2⟩ := hb₄ u₂ hu₂
    obtain ⟨w1, w2⟩ := hb₆ c' hc'
    obtain ⟨z1, z2⟩ := hb₈ k₂ hk₂
    have npos : ∀ c : Fˣ, 0 < ‖(c : F)‖ := fun c => norm_pos_iff.2 c.ne_zero
    have e : ‖((ψV' q' : Fˣ) : F)‖ * ‖((ψV'' u₂ : Fˣ) : F)‖ =
        ‖((ψV' c' : Fˣ) : F)‖ * ‖((a₂ * b₂ : Fˣ) : F)‖ ^ nV * ‖((ψV'' k₂ : Fˣ) : F)‖ := by
      refine eV.trans ?_
      simp only [ψV', ψV'', MonoidHom.comp_apply, Subgroup.coe_subtype]
      ring
    exact bound_of_mul_eq (npos _) (npos _) (npos _) (npos _) e
      (le l2 u1) (le l4 v1) (le l6 w2) (le l8 z2) (le l2 u2) (le l4 v2) (le l6 w1) (le l8 z1)

/-- **The support clause for test functions**: for `f' ∈ ScuspTestFn` on `G'_x(F)` and
`f₁, f₂ ∈ TxScuspTestFn` on `T_x(F)`, `1_{Ω_x} · prodFn f' f₁ f₂` is compactly supported
(`IsDiagProductDomain.hasCompactSupport_indicator_prodFn`). -/
theorem IsDiagProductDomain.hasCompactSupport_indicator_prodFn_of_mem
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') {χ' : CentralCharOn (d.restrictFix x hx)}
    {χW χV : Fˣ →* Circle} {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) χ') (h₁ : f₁ ∈ d.TxScuspTestFn x χW)
    (h₂ : f₂ ∈ d.TxScuspTestFn x χV) :
    HasCompactSupport ((d.centProdSet hx Ω' Ω'').indicator (d.prodFn hx f' f₁ f₂)) :=
  h.hasCompactSupport_indicator_prodFn hW' hV' hf'.2.2.1 h₁.2.2.1 h₂.2.2.1

end Support

end GGPData

end GSpinGGP
