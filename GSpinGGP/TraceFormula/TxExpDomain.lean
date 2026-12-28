/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DiagNbhdLevi
import GSpinGGP.TraceFormula.LieTransfer
import GSpinGGP.TraceFormula.TxSlices

/-!
# The exponential presentation of a domain in `T_x(F)`

Let `x ∈ GSpin(W)(F)` be semisimple, `T_x = H''_x` (`torusOf`) and `𝔱_x = lieTx x`.  The local
study of a quasi-character near `diag x` uses a product good domain
`Ω_x = Ω'_x × (Ω''_x × Ω''_x)` (`IsDiagProductDomain`) and, for the last two factors, functions on
the Lie algebra `𝔱_x`.  This file presents `Ω''_x` as `x exp(ω'')` with `ω'' ⊆ 𝔱_x` open, closed
and invariant (Beuzart-Plessis, Astérisque 418, §3.3, pp. 66–67, and proof of Prop. 11.6.1,
p. 250; Waldspurger 2010, §3.1).

* `IsTxExpDomain`: the presentation, a homeomorphism `Y ↦ x e^Y` from `ω''` to `Ω''`, together with
  the action of the scalars: `C = exp(U_C)` acts on `Ω''` by multiplication
  (`IsTxExpDomain.txScalar_mul_mem`) and `U_C` on `ω''` by `Y ↦ Y + r · 1`.
* `exists_txExpHomeo`: `Y ↦ x e^Y` is a homeomorphism between arbitrarily small invariant open and
  closed neighbourhoods of `0` in `𝔱_x` and of `x` in `T_x(F)`.
* `exists_isDiagProductDomain_isTxExpDomain`: small product good domains with such a presentation.
* `IsTxExpDomain.preimage_tx`: the presentation restricts to the invariant, `C`-stable, open and
  closed subsets of `Ω''`.
* `exists_nhds_isRegularSS_of_isTxExp`: `Y` is regular in `𝔱_x` when `x e^Y` is regular in `T_x`.
-/

noncomputable section

open CliffordAlgebra Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)}

/-- **Exponential presentation of a domain `Ω'' ⊆ T_x(F)`** by `ω'' ⊆ 𝔱_x`, with the scalars:

* `ω''` is open and closed in `𝔱_x`, `T_x(F)`-invariant, and contained in the `T_x(F)`-conjugates
  of `ω₀`; `Y ↦ x e^Y` is a homeomorphism from `ω''` to `Ω''`, and `Ω''` is compact modulo
  conjugation by `T_x(F)` (hence so is `ω''`, `IsTxExpDomain.exists_isCompact_lie`);
* `U_C` is a neighbourhood of `0` in `F` with `exp(U_C) = C`; adding `r · 1`, `r ∈ U_C`, preserves
  `ω''`, and `e^{Y + r · 1} = e^Y e^r` there.

The first item is conditions (1) and (2) of Waldspurger 2010, §3.1, for the group `T_x`, with
`exp(ω'')` translated by the central element `x`, except that `0 ∈ ω''` is not required and that
`Ω''` is not asserted to be open and closed in `T_x(F)` (this is part of `IsDiagProductDomain`).
The domains of `exists_isDiagProductDomain_isTxExpDomain` contain `0`, but the pieces into which
`IsTxExpDomain.preimage_tx` cuts them need not, and may be empty.

Non-archimedean, whence `[IsUltrametricDist F]`: over `ℝ` and `ℂ` a small `ω''` is not closed, and
`F^×` has no small open subgroup `C`.  Real counterpart: `Ω'' = x exp(ω'')` for a `T_x`-excellent
open set `ω''` (Beuzart-Plessis, Astérisque 418, §3.3, pp. 66–67), without the clauses on `C` and
`U_C`. -/
structure IsTxExpDomain {F : Type} [NontriviallyNormedField F] [LocalField F]
    [IsUltrametricDist F] (d : GGPData F) (x : ↥(GSpin d.QW)) (ω₀ : Set (CliffordAlgebra d.QW))
    (C : Subgroup Fˣ) (Ω'' : Set ↥(d.torusOf x)) (ω'' : Set (CliffordAlgebra d.QW))
    (U_C : Set F) : Prop where
  isTxNbhd : d.IsTxNbhd x ω₀ ω''
  subset_lieTx : ω'' ⊆ d.lieTx x
  exists_homeo : ∃ e : ↥ω'' ≃ₜ ↥Ω'', ∀ Y, d.IsTxExp x (e Y).val Y.val
  exists_isCompact : ∃ K ⊆ Ω'', IsCompact K ∧
    ∀ t ∈ Ω'', ∃ s : ↥(d.torusOf x), ∃ k ∈ K, t = s * k * s⁻¹
  mem_nhds_scalars : U_C ∈ 𝓝 (0 : F)
  scalars_exp : ∀ c ∈ C, ∃ r ∈ U_C, (c : F) = expA F r
  exp_mem_scalars : ∀ r ∈ U_C, ∃ c ∈ C, (c : F) = expA F r
  add_mem_iff : ∀ r ∈ U_C, ∀ Y : CliffordAlgebra d.QW,
    Y + algebraMap F (CliffordAlgebra d.QW) r ∈ ω'' ↔ Y ∈ ω''
  exp_add : ∀ r ∈ U_C, ∀ Y ∈ ω'', expA F (Y + algebraMap F (CliffordAlgebra d.QW) r) =
    expA F Y * algebraMap F (CliffordAlgebra d.QW) (expA F r)

/-! ## Elementary properties of `t = x e^Y` -/

section IsTxExp

variable {d}

/-- `t = x e^Y` is determined by `Y`. -/
theorem IsTxExp.eq {t t' : ↥(d.torusOf x)} {Y : CliffordAlgebra d.QW} (h : d.IsTxExp x t Y)
    (h' : d.IsTxExp x t' Y) : t = t' :=
  Subtype.ext (Subtype.ext (Units.ext (h.trans h'.symm)))

/-- `s (x e^Y) s⁻¹ = x e^{s Y s⁻¹}` for `s ∈ T_x(F)`. -/
theorem IsTxExp.conj {t : ↥(d.torusOf x)} {Y : CliffordAlgebra d.QW} (h : d.IsTxExp x t Y)
    (s : ↥(d.torusOf x)) : d.IsTxExp x (s * t * s⁻¹) (d.torusConj x s Y) := by
  have hsx : (d.txU s : CliffordAlgebra d.QW) * ((x : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW) = _ * _ :=
    congrArg (fun k : ↥(GSpin d.QW) => ((k : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (Subgroup.mem_centralizer_singleton_iff.mp s.property.1)
  have he : expA F (d.torusConj x s Y) = (d.txU s : CliffordAlgebra d.QW) * expA F Y *
      (((d.txU s)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    expA_units_conj F (d.txU s) Y
  change (d.txU s : CliffordAlgebra d.QW) * (d.txU t : CliffordAlgebra d.QW) *
    (((d.txU s)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = _
  rw [he, show (d.txU t : CliffordAlgebra d.QW) = _ from h, ← mul_assoc, hsx]
  simp only [mul_assoc]

omit [IsUltrametricDist F] in
theorem torusConj_inv_torusConj (s : ↥(d.torusOf x)) (Y : CliffordAlgebra d.QW) :
    d.torusConj x s⁻¹ (d.torusConj x s Y) = Y := by
  simp [torusConj, mul_assoc]

end IsTxExp

/-! ## Consequences of an exponential presentation -/

namespace IsTxExpDomain

variable {d} {ω₀ ω'' : Set (CliffordAlgebra d.QW)} {C : Subgroup Fˣ} {Ω'' : Set ↥(d.torusOf x)}
  {U_C : Set F}

/-- `IsTxExpDomain` is monotone in `ω₀` (which enters only through `IsTxNbhd.small`). -/
theorem mono {ω₀' : Set (CliffordAlgebra d.QW)} (hE : d.IsTxExpDomain x ω₀ C Ω'' ω'' U_C)
    (hω : ω₀ ⊆ ω₀') : d.IsTxExpDomain x ω₀' C Ω'' ω'' U_C where
  __ := hE
  isTxNbhd :=
    { hE.isTxNbhd with
      small := fun Y hY =>
        let ⟨s, Z, hZ, e⟩ := hE.isTxNbhd.small Y hY
        ⟨s, Z, hω hZ, e⟩ }

/-- `x e^Y ∈ Ω''` for `Y ∈ ω''`. -/
theorem exp_mem (hE : d.IsTxExpDomain x ω₀ C Ω'' ω'' U_C) (Y : CliffordAlgebra d.QW)
    (hY : Y ∈ ω'') : ∃ t ∈ Ω'', d.IsTxExp x t Y :=
  let ⟨e, he⟩ := hE.exists_homeo
  ⟨_, (e ⟨Y, hY⟩).property, he ⟨Y, hY⟩⟩

/-- Every `t ∈ Ω''` is `x e^Y` with `Y ∈ ω''`. -/
theorem exists_exp (hE : d.IsTxExpDomain x ω₀ C Ω'' ω'' U_C) (t : ↥(d.torusOf x)) (ht : t ∈ Ω'') :
    ∃ Y ∈ ω'', d.IsTxExp x t Y := by
  obtain ⟨e, he⟩ := hE.exists_homeo
  refine ⟨_, (e.symm ⟨t, ht⟩).property, ?_⟩
  simpa only [e.apply_symm_apply] using he (e.symm ⟨t, ht⟩)

/-- `Y ↦ x e^Y` is injective on `ω''`. -/
theorem exp_inj (hE : d.IsTxExpDomain x ω₀ C Ω'' ω'' U_C) {Y₁ Y₂ : CliffordAlgebra d.QW}
    (h₁ : Y₁ ∈ ω'') (h₂ : Y₂ ∈ ω'') {t : ↥(d.torusOf x)} (ht₁ : d.IsTxExp x t Y₁)
    (ht₂ : d.IsTxExp x t Y₂) : Y₁ = Y₂ := by
  obtain ⟨e, he⟩ := hE.exists_homeo
  exact congrArg Subtype.val (e.injective (a₁ := ⟨Y₁, h₁⟩) (a₂ := ⟨Y₂, h₂⟩)
    (Subtype.ext (((he ⟨Y₁, h₁⟩).eq ht₁).trans ((he ⟨Y₂, h₂⟩).eq ht₂).symm)))

/-- `exp` is continuous on `ω''`, as `e^Y = x⁻¹ (x e^Y)`. -/
theorem continuousOn_expA (hE : d.IsTxExpDomain x ω₀ C Ω'' ω'' U_C) :
    ContinuousOn (expA F) ω'' := by
  have := isTopologicalRing_of_moduleTopology F (CliffordAlgebra d.QW)
  obtain ⟨e, he⟩ := hE.exists_homeo
  refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr
    ((continuous_const (y := (((x : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW))).mul (Units.continuous_val.comp (continuous_subtypeVal.comp
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp e.continuous))))) fun Y => ?_)
  exact (Units.inv_mul_eq_iff_eq_mul _).2 (he Y)

/-- `ω''` is compact modulo conjugation by `T_x(F)`. -/
theorem exists_isCompact_lie (hE : d.IsTxExpDomain x ω₀ C Ω'' ω'' U_C) :
    ∃ K : Set ↥(d.lieTx x), IsCompact K ∧ (∀ Y ∈ K, (Y : CliffordAlgebra d.QW) ∈ ω'') ∧
      ∀ Y : ↥(d.lieTx x), (Y : CliffordAlgebra d.QW) ∈ ω'' →
        ∃ s : ↥(d.torusOf x), ∃ k ∈ K, (Y : CliffordAlgebra d.QW) = d.torusConj x s k := by
  obtain ⟨e, he⟩ := hE.exists_homeo
  obtain ⟨K, hKΩ, hK, hKc⟩ := hE.exists_isCompact
  let ψ : ↥Ω'' → ↥(d.lieTx x) := fun t => ⟨(e.symm t).val, hE.subset_lieTx (e.symm t).property⟩
  have hψ : Continuous ψ := (continuous_subtypeVal.comp e.symm.continuous).subtype_mk _
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set ↥Ω'') := by
    rwa [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 hKΩ]
  refine ⟨ψ '' (Subtype.val ⁻¹' K), hK'.image hψ, ?_, fun Y hY => ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    exact (e.symm t).property
  · obtain ⟨s, k, hk, hYk⟩ := hKc _ (e ⟨Y, hY⟩).property
    have hZ := he (e.symm ⟨k, hKΩ hk⟩)
    rw [e.apply_symm_apply] at hZ
    refine ⟨s, _, ⟨⟨k, hKΩ hk⟩, hk, rfl⟩, hE.exp_inj hY
      (hE.isTxNbhd.conj_mem s _ (e.symm ⟨k, hKΩ hk⟩).property) (he ⟨Y, hY⟩) ?_⟩
    rw [hYk]
    exact hZ.conj s

/-- `Ω''` is stable under multiplication by `C`. -/
theorem txScalar_mul_mem (hE : d.IsTxExpDomain x ω₀ C Ω'' ω'' U_C) {c : Fˣ} (hc : c ∈ C)
    {t : ↥(d.torusOf x)} (ht : t ∈ Ω'') : d.txScalar x c * t ∈ Ω'' := by
  obtain ⟨Y, hY, hYt⟩ := hE.exists_exp t ht
  obtain ⟨r, hr, hcr⟩ := hE.scalars_exp c hc
  obtain ⟨t', ht', hYt'⟩ := hE.exp_mem _ ((hE.add_mem_iff r hr Y).2 hY)
  rwa [(hYt.txScalar_mul hcr (hE.exp_add r hr Y hY)).eq hYt']

/-- `Ω''` is stable under conjugation by `T_x(F)`. -/
theorem conj_mem_right (hE : d.IsTxExpDomain x ω₀ C Ω'' ω'' U_C) (s : ↥(d.torusOf x))
    {t : ↥(d.torusOf x)} (ht : t ∈ Ω'') : s * t * s⁻¹ ∈ Ω'' := by
  obtain ⟨Y, hY, hYt⟩ := hE.exists_exp t ht
  obtain ⟨t', ht', hYt'⟩ := hE.exp_mem _ (hE.isTxNbhd.conj_mem s Y hY)
  rwa [(hYt.conj s).eq hYt']

end IsTxExpDomain

/-! ## Cutting `ω` by a subset of `T_x(F)` -/

section Cut

variable {d} {ω₀ ω : Set (CliffordAlgebra d.QW)} {B : Set ↥(d.torusOf x)}

/-- If `Y ↦ x e^Y` is continuous from `ω` to `T_x(F)`, the `Y ∈ ω` with `x e^Y ∈ B` form a set of
the same kind as `ω`, for `B` open, closed and invariant. -/
private theorem isTxNbhd_cut (hω : d.IsTxNbhd x ω₀ ω)
    (hc : ContinuousOn (expA F) ω) (hexp : ∀ Y ∈ ω, ∃ t : ↥(d.torusOf x), d.IsTxExp x t Y)
    (hBo : IsOpen B) (hBc : IsClosed B) (hBinv : ∀ s t, t ∈ B → s * t * s⁻¹ ∈ B) :
    d.IsTxNbhd x ω₀ {Y | Y ∈ ω ∧ ∃ t ∈ B, d.IsTxExp x t Y} := by
  have := isTopologicalRing_of_moduleTopology F (CliffordAlgebra d.QW)
  let S : Set ↥(d.lieTx x) := Subtype.val ⁻¹' ω
  choose φ hφ using fun Y : ↥S => hexp (Y : ↥(d.lieTx x)) Y.property
  have hemb : IsEmbedding fun t : ↥(d.torusOf x) => (d.txU t : CliffordAlgebra d.QW) :=
    (isEmbedding_units_val F).comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hφc : Continuous φ := hemb.continuous_iff.2 <|
    ((continuous_const (y := ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))).mul
      (hc.comp_continuous (continuous_subtypeVal.comp continuous_subtypeVal)
        fun Y : ↥S => Y.property)).congr fun Y => (hφ Y).symm
  have hset : (Subtype.val ⁻¹' {Y | Y ∈ ω ∧ ∃ t ∈ B, d.IsTxExp x t Y} : Set ↥(d.lieTx x)) =
      Subtype.val '' (φ ⁻¹' B) := by
    ext Y
    constructor
    · rintro ⟨hY, t, ht, hte⟩
      exact ⟨⟨Y, hY⟩, by rwa [Set.mem_preimage, (hφ ⟨Y, hY⟩).eq hte], rfl⟩
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨Y.property, _, hY, hφ Y⟩
  refine ⟨hset ▸ (hBo.preimage hφc).trans hω.isOpen, hset ▸ (hBc.preimage hφc).trans hω.isClosed,
    ?_, fun Y hY => hω.small Y hY.1⟩
  rintro s Y ⟨hY, t, ht, hte⟩
  exact ⟨hω.conj_mem s Y hY, _, hBinv s t ht, hte.conj s⟩

/-- The cut set is stable under `Y ↦ Y + r · 1` when `ω` is, and `B` is stable under `C ∋ e^r`. -/
private theorem add_mem_cut_iff (hexp : ∀ Y ∈ ω, ∃ t : ↥(d.torusOf x), d.IsTxExp x t Y)
    {C : Subgroup Fˣ} (hBC : ∀ c ∈ C, ∀ t ∈ B, d.txScalar x c * t ∈ B)
    {r : F} {c : Fˣ} (hcC : c ∈ C) (hc : (c : F) = expA F r) {Y : CliffordAlgebra d.QW}
    (hadd : Y + algebraMap F (CliffordAlgebra d.QW) r ∈ ω ↔ Y ∈ ω)
    (hexpadd : Y ∈ ω → expA F (Y + algebraMap F (CliffordAlgebra d.QW) r) =
      expA F Y * algebraMap F (CliffordAlgebra d.QW) (expA F r)) :
    Y + algebraMap F (CliffordAlgebra d.QW) r ∈ {Y | Y ∈ ω ∧ ∃ t ∈ B, d.IsTxExp x t Y} ↔
      Y ∈ {Y | Y ∈ ω ∧ ∃ t ∈ B, d.IsTxExp x t Y} := by
  constructor
  · rintro ⟨hY', t', ht', hte'⟩
    have hY := hadd.1 hY'
    obtain ⟨t, hte⟩ := hexp Y hY
    refine ⟨hY, t, ?_, hte⟩
    have h := hBC c⁻¹ (C.inv_mem hcC) t' ht'
    rwa [← (hte.txScalar_mul hc (hexpadd hY)).eq hte', ← mul_assoc, ← map_mul, inv_mul_cancel,
      map_one, one_mul] at h
  · rintro ⟨hY, t, ht, hte⟩
    exact ⟨hadd.2 hY, _, hBC c hcC t ht, hte.txScalar_mul hc (hexpadd hY)⟩

/-- A homeomorphism `Y ↦ x e^Y` from `ω` to `Ω` restricts to one from the cut set to `B ⊆ Ω`. -/
private theorem exists_homeo_cut {Ω : Set ↥(d.torusOf x)} (e : ↥ω ≃ₜ ↥Ω)
    (he : ∀ Y, d.IsTxExp x (e Y).val Y.val) (hB : B ⊆ Ω) :
    ∃ e' : ↥{Y | Y ∈ ω ∧ ∃ t ∈ B, d.IsTxExp x t Y} ≃ₜ ↥B,
      ∀ Y, d.IsTxExp x (e' Y).val Y.val := by
  have hmem : ∀ Y : ↥{Y | Y ∈ ω ∧ ∃ t ∈ B, d.IsTxExp x t Y},
      (e ⟨Y.val, Y.property.1⟩).val ∈ B := fun Y => by
    obtain ⟨t, ht, hte⟩ := Y.property.2
    rwa [(he ⟨Y.val, Y.property.1⟩).eq hte]
  have hsymm : ∀ t : ↥B, d.IsTxExp x t.val (e.symm ⟨t.val, hB t.property⟩).val := fun t => by
    simpa only [e.apply_symm_apply] using he (e.symm ⟨t.val, hB t.property⟩)
  exact ⟨{
    toFun := fun Y => ⟨_, hmem Y⟩
    invFun := fun t => ⟨_, (e.symm ⟨t.val, hB t.property⟩).property, t.val, t.property, hsymm t⟩
    left_inv := fun Y => Subtype.ext
      (congrArg (fun u : ↥ω => u.val) (e.symm_apply_apply ⟨Y.val, Y.property.1⟩))
    right_inv := fun t => Subtype.ext
      (congrArg (fun u : ↥Ω => u.val) (e.apply_symm_apply ⟨t.val, hB t.property⟩))
    continuous_toFun := (continuous_subtypeVal.comp
      (e.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _
    continuous_invFun := (continuous_subtypeVal.comp
      (e.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _ },
    fun Y => he ⟨Y.val, Y.property.1⟩⟩

end Cut

variable {d} in
/-- **Restriction of an exponential presentation**: if `B ⊆ Ω''` is open, closed,
`T_x(F)`-invariant and `C`-stable, then `ω_B = {Y ∈ ω'' : x e^Y ∈ B}` presents `B`, with the same
`U_C`; and for `t = x e^Y`, `Y ∈ ω''`, one has `Y ∈ ω_B` iff `t ∈ B`.  If `Ω''` is the union of the
conjugates of the compact set `K`, then `B` is that of `K ∩ B`.

Non-archimedean.  Real counterpart: the same statement for open invariant sets, with smooth
invariant functions in place of characteristic functions of open and closed sets. -/
theorem IsTxExpDomain.preimage_tx {ω₀ : Set (CliffordAlgebra d.QW)} {C : Subgroup Fˣ}
    {Ω'' : Set ↥(d.torusOf x)} {ω'' : Set (CliffordAlgebra d.QW)} {U_C : Set F}
    (hE : d.IsTxExpDomain x ω₀ C Ω'' ω'' U_C)
    {B : Set ↥(d.torusOf x)} (hBsub : B ⊆ Ω'') (hBo : IsOpen B) (hBc : IsClosed B)
    (hBinv : ∀ s t : ↥(d.torusOf x), t ∈ B → s * t * s⁻¹ ∈ B)
    (hBC : ∀ c ∈ C, ∀ t ∈ B, d.txScalar x c * t ∈ B) :
    d.IsTxExpDomain x ω₀ C B {Y | Y ∈ ω'' ∧ ∃ t ∈ B, d.IsTxExp x t Y} U_C ∧
      ∀ Y ∈ ω'', ∀ t : ↥(d.torusOf x), d.IsTxExp x t Y →
        (Y ∈ {Y | Y ∈ ω'' ∧ ∃ t ∈ B, d.IsTxExp x t Y} ↔ t ∈ B) := by
  have hexp : ∀ Y ∈ ω'', ∃ t : ↥(d.torusOf x), d.IsTxExp x t Y := fun Y hY =>
    let ⟨t, _, h⟩ := hE.exp_mem Y hY; ⟨t, h⟩
  obtain ⟨e, he⟩ := hE.exists_homeo
  obtain ⟨K, hKΩ, hK, hKc⟩ := hE.exists_isCompact
  refine ⟨⟨isTxNbhd_cut hE.isTxNbhd hE.continuousOn_expA hexp hBo hBc hBinv,
    fun Y hY => hE.subset_lieTx hY.1, exists_homeo_cut e he hBsub,
    ⟨K ∩ B, Set.inter_subset_right, hK.inter_right hBc, fun t ht => ?_⟩,
    hE.mem_nhds_scalars, hE.scalars_exp,
    hE.exp_mem_scalars, fun r hr Y => ?_, fun r hr Y hY => hE.exp_add r hr Y hY.1⟩,
    fun Y hY t ht => ⟨fun ⟨_, t', ht', h⟩ => ht.eq h ▸ ht', fun h => ⟨hY, t, h, ht⟩⟩⟩
  · obtain ⟨s, k, hk, rfl⟩ := hKc t (hBsub ht)
    refine ⟨s, k, ⟨hk, ?_⟩, rfl⟩
    have h := hBinv s⁻¹ _ ht
    rwa [show s⁻¹ * (s * k * s⁻¹) * s⁻¹⁻¹ = k by group] at h
  · obtain ⟨c, hcC, hc⟩ := hE.exp_mem_scalars r hr
    exact add_mem_cut_iff hexp hBC hcC hc (hE.add_mem_iff r hr Y) (hE.exp_add r hr Y)

/-! ## The exponential homeomorphism -/

omit [IsUltrametricDist F] in
/-- An element of `𝔱_x` conjugate in `C(W) × C(V)`, as `(Y, 0)`, to `Z` under the centralizer of
`diag x` is conjugate to `Z_W ∈ 𝔱_x` under `T_x(F)`: the centralizer is the image of `centProd`,
whose first factor acts trivially on `𝔱_x`. -/
private theorem exists_eq_torusConj_of_conj
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g : ↥d.G} (hg : g * d.diag x = d.diag x * g) {Y : CliffordAlgebra d.QW} (hY : Y ∈ d.lieTx x)
    {Z : d.ambient} (hYZ : ((Y, 0) : d.ambient) =
      ((g : d.ambientˣ) : d.ambient) * Z * ((g⁻¹ : d.ambientˣ) : d.ambient)) :
    Z = (Z.1, 0) ∧ Z.1 ∈ d.lieTx x ∧ ∃ s : ↥(d.torusOf x), Y = d.torusConj x s Z.1 := by
  have hx := isNondeg_fixedSub_of_isSS d.nondeg x hxss
  have hgi : g⁻¹ ∈ (d.centProd hx).range := by
    rw [d.range_centProd hx hxss]
    exact inv_mem (Subgroup.mem_centralizer_singleton_iff.mpr hg)
  obtain ⟨⟨a', s₁, s₂⟩, hq⟩ := hgi
  have hZ : Z = (((g⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) * (Y, 0) *
      ((((g⁻¹ : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) := by
    rw [hYZ]; simp [mul_assoc]
  have h := d.centProd_conj_txPair hx a' s₁ s₂ hY (zero_mem (d.lieTx x))
  rw [map_zero, mul_zero, zero_mul, map_zero, hq, ← hZ] at h
  have h1 : Z.1 = d.torusConj x s₁ Y := congrArg Prod.fst h
  refine ⟨Prod.ext rfl (show Z.2 = 0 from congrArg Prod.snd h), h1 ▸ conj_mem_lieTx s₁ hY, s₁⁻¹, ?_⟩
  rw [h1, torusConj_inv_torusConj]

/-- The facts on `X ∈ 𝔤_{diag x}` near `0` used for `exists_txExpHomeo`; all of them are stable
under conjugation by the centralizer of `diag x`. -/
private theorem exists_nhds_expA_pair :
    ∃ ω ∈ 𝓝 (0 : d.ambient), ∀ Z ∈ ω, ∀ g : ↥d.G, g * d.diag x = d.diag x * g →
      ∀ X : d.ambient,
        X = ((g : d.ambientˣ) : d.ambient) * Z * ((g⁻¹ : d.ambientˣ) : d.ambient) →
        expA F X = (expA F X.1, expA F X.2) ∧ (expA F X.2 = 1 → X.2 = 0) ∧
        (X.1 ∈ d.lieTx x → ∃ t : ↥(d.torusOf x), (d.txU t : CliffordAlgebra d.QW) = expA F X.1) ∧
        ∀ t : ↥(d.torusOf x), (d.txU t : CliffordAlgebra d.QW) = expA F X.1 → X.1 ∈ d.lieTx x := by
  have hc1 : Tendsto (fun X : d.ambient => X.1) (𝓝 0) (𝓝 0) := _root_.continuous_fst.tendsto _
  have hc2 : Tendsto (fun X : d.ambient => X.2) (𝓝 0) (𝓝 0) := _root_.continuous_snd.tendsto _
  have hev : ∀ᶠ Z in 𝓝 (0 : d.ambient), (expA F Z).1 = expA F Z.1 ∧ (expA F Z).2 = expA F Z.2 ∧
      (expA F Z.2 = 1 → Z.2 = 0) ∧
      (Z.1 ∈ d.lieTx x → ∃ t : ↥(d.torusOf x), (d.txU t : CliffordAlgebra d.QW) = expA F Z.1) ∧
      ∀ t ∈ d.txAmb x, (t : CliffordAlgebra d.QW) = expA F Z.1 → Z.1 ∈ d.lieTx x :=
    (eventually_map_expA (F := F) (LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
      (fun X n => Prod.pow_fst X n)).and
    ((eventually_map_expA (F := F) (LinearMap.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
      (fun X n => Prod.pow_snd X n)).and
    ((hc2.eventually (eventually_eq_zero_of_expA_eq_one F)).and
    ((hc1.eventually d.eventually_expA_mem_torusOf).and
      (hc1.eventually d.eventually_mem_lieTx_of_expA_mem))))
  refine ⟨_, hev, fun Z ⟨h1, h2, h3, h4, h5⟩ g hg X hX => ?_⟩
  let u : (CliffordAlgebra d.QW)ˣ := (d.fst g : ↥(GSpin d.QW))
  let v : (CliffordAlgebra d.QV)ˣ := (d.snd g : ↥(GSpin d.QV))
  have hX1 : X.1 = (u : CliffordAlgebra d.QW) * Z.1 * ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) :
    CliffordAlgebra d.QW) := congrArg Prod.fst hX
  have hX2 : X.2 = (v : CliffordAlgebra d.QV) * Z.2 * ((v⁻¹ : (CliffordAlgebra d.QV)ˣ) :
    CliffordAlgebra d.QV) := congrArg Prod.snd hX
  have hgx : d.fst g * x = x * d.fst g := congrArg d.fst hg
  -- `d.fst g` normalizes `T_x` and `𝔱_x`
  have hpm : d.fst g ∈ d.pmNormalizer x := Or.inl (by rw [hgx, mul_inv_cancel_right])
  have hZ1 : Z.1 = ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X.1 *
      (((u⁻¹)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    rw [hX1]; simp [mul_assoc]
  have hl : X.1 ∈ d.lieTx x ↔ Z.1 ∈ d.lieTx x :=
    ⟨fun h => hZ1 ▸ conj_mem_lieTx_of_mem_pmNormalizer (inv_mem hpm) h,
      fun h => hX1 ▸ conj_mem_lieTx_of_mem_pmNormalizer hpm h⟩
  have hT : ∀ k : ↥(GSpin d.QW), k ∈ d.pmNormalizer x → ∀ t ∈ d.torusOf x,
      k * t * k⁻¹ ∈ d.torusOf x := fun k hk t ht => (d.txConj ⟨k, hk⟩ ⟨t, ht⟩).property
  refine ⟨?_, fun h => ?_, fun h => ?_, fun t ht => ?_⟩
  · rw [hX, expA_conj_G]
    refine Prod.ext ?_ ?_
    · change (u : CliffordAlgebra d.QW) * (expA F Z).1 * _ = expA F ((u : CliffordAlgebra d.QW) *
        Z.1 * _)
      rw [h1]; exact (expA_units_conj F u Z.1).symm
    · change (v : CliffordAlgebra d.QV) * (expA F Z).2 * _ = expA F ((v : CliffordAlgebra d.QV) *
        Z.2 * _)
      rw [h2]; exact (expA_units_conj F v Z.2).symm
  · have h' : expA F Z.2 = 1 := by
      rw [hX2, expA_units_conj] at h
      calc expA F Z.2 = ((v⁻¹ : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) *
            ((v : CliffordAlgebra d.QV) * expA F Z.2 * ((v⁻¹ : (CliffordAlgebra d.QV)ˣ) :
              CliffordAlgebra d.QV)) * v := by simp [mul_assoc]
        _ = 1 := by rw [h]; simp
    rw [hX2, h3 h', mul_zero, zero_mul]
  · obtain ⟨t, ht⟩ := h4 (hl.1 h)
    refine ⟨⟨_, hT _ hpm t t.property⟩, ?_⟩
    rw [hX1, expA_units_conj, ← ht]; rfl
  · refine hl.2 (h5 _ (d.txAmbEquiv x ⟨_, hT _ (inv_mem hpm) t t.property⟩).property ?_)
    rw [hZ1, expA_units_conj, ← ht]; rfl

/-- **The exponential homeomorphism at `x ∈ T_x(F)`** (Waldspurger 2010, §3.1, conditions (1) and
(2), for the group `T_x`): inside the conjugates of any neighbourhood `ω₀` of `0` in `C(W)` there is
an open, closed, `T_x(F)`-invariant neighbourhood `ω_E` of `0` in `𝔱_x`, compact modulo conjugation,
which `Y ↦ x e^Y` maps homeomorphically onto an open, closed, invariant neighbourhood `Ω_E` of `x`
in `T_x(F)`.

`ω_E = {Y ∈ 𝔱_x : (Y, 0) ∈ ω}` and `Ω_E = {t : (x⁻¹ t, 1) ∈ exp(ω)}` for a good neighbourhood `ω`
of `0` in `𝔤_{diag x}` (`waldspurger_goodNbhd`).  If `(x⁻¹ t, 1) = e^X` with `X ∈ ω`, then
`X_V = 0`, as `exp` is injective near `0` (`eventually_eq_zero_of_expA_eq_one`), and `X_W ∈ 𝔱_x`
(`eventually_mem_lieTx_of_expA_mem`), both after conjugating `X` near `0`.

Non-archimedean, as the sets are open and closed.  Real counterpart: `exp` on a `T_x`-excellent open
set (Beuzart-Plessis, Astérisque 418, §3.3, pp. 66–67). -/
theorem exists_txExpHomeo
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {ω₀ : Set (CliffordAlgebra d.QW)} (hω₀ : ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW)) :
    ∃ (ω_E : Set (CliffordAlgebra d.QW)) (Ω_E : Set ↥(d.torusOf x)),
      d.IsTxNbhd x ω₀ ω_E ∧ ω_E ⊆ d.lieTx x ∧ (0 : CliffordAlgebra d.QW) ∈ ω_E ∧
      IsOpen Ω_E ∧ IsClosed Ω_E ∧
      (∀ s t : ↥(d.torusOf x), t ∈ Ω_E → s * t * s⁻¹ ∈ Ω_E) ∧
      (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)) ∈ Ω_E ∧
      (∃ K : Set ↥(d.lieTx x), IsCompact K ∧ (∀ Y ∈ K, (Y : CliffordAlgebra d.QW) ∈ ω_E) ∧
        ∀ Y : ↥(d.lieTx x), (Y : CliffordAlgebra d.QW) ∈ ω_E →
          ∃ s : ↥(d.torusOf x), ∃ k ∈ K, (Y : CliffordAlgebra d.QW) = d.torusConj x s k) ∧
      ContinuousOn (expA F) ω_E ∧
      ∃ e : ↥ω_E ≃ₜ ↥Ω_E, ∀ Y, d.IsTxExp x (e Y).val Y.val := by
  have := isTopologicalRing_of_moduleTopology F (CliffordAlgebra d.QW)
  have := t2Space_of_moduleTopology F (CliffordAlgebra d.QW)
  have : ContinuousSMul F (CliffordAlgebra d.QW) := IsModuleTopology.toContinuousSMul F _
  obtain ⟨Uc, hUc, hUco, hUcc⟩ := exists_nhds_continuousOn_expA F (A := CliffordAlgebra d.QW)
  obtain ⟨ω₁, hω₁, hpair⟩ := d.exists_nhds_expA_pair (x := x)
  have hfst0 : (Prod.fst ⁻¹' (ω₀ ∩ Uc) : Set d.ambient) ∈ 𝓝 0 :=
    _root_.continuous_fst.continuousAt.preimage_mem_nhds (inter_mem hω₀ hUc)
  obtain ⟨ω, E, -, hωlie, h0, hωo, hωc, hωinv, ⟨Γ, -, hΓ, hωΓ⟩, hEx, hEo, hEc, ⟨e, he⟩, -, -, -, -,
    -, hsmall⟩ := waldspurger_goodNbhd d (d.diag x) (isSS_diag_of_isSS d hxss)
      (inter_mem hfst0 hω₁)
  have hωcl : IsClosed ω := isClosed_of_subset_lieSubalgebra d _ hωlie hωc
  have hX : ∀ X ∈ ω, expA F X = (expA F X.1, expA F X.2) ∧ (expA F X.2 = 1 → X.2 = 0) ∧
      (X.1 ∈ d.lieTx x → ∃ t : ↥(d.torusOf x), (d.txU t : CliffordAlgebra d.QW) = expA F X.1) ∧
      ∀ t : ↥(d.torusOf x), (d.txU t : CliffordAlgebra d.QW) = expA F X.1 → X.1 ∈ d.lieTx x :=
    fun X hX => by
    obtain ⟨g, hg, Z, hZ, hXZ⟩ := hsmall X hX
    exact hpair Z hZ.2 g hg X hXZ
  -- the embedding `s ↦ (s, 1)` of `T_x` into the centralizer of `diag x`
  let i : ↥(d.torusOf x) →* ↥d.G := d.pair.comp ((MonoidHom.inl _ _).comp (d.torusOf x).subtype)
  have hic : Continuous i := d.continuous_pair.comp (continuous_subtypeVal.prodMk continuous_const)
  have hix : ∀ s, i s * d.diag x = d.diag x * i s := fun s => d.G_ext
    (Subgroup.mem_centralizer_singleton_iff.mp s.property.1)
    ((one_mul (d.incl x)).trans (mul_one (d.incl x)).symm)
  have hiv : ∀ s, (((i s : ↥d.G) : d.ambientˣ) : d.ambient) =
      ((d.txU s : CliffordAlgebra d.QW), 1) := fun _ => rfl
  let xT : ↥(d.torusOf x) := ⟨x, d.self_mem_torusOf x⟩
  have hxT : ∀ s : ↥(d.torusOf x), s * xT = xT * s := fun s =>
    Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp s.property.1)
  let ω_E : Set (CliffordAlgebra d.QW) := {Y | Y ∈ d.lieTx x ∧ ((Y, 0) : d.ambient) ∈ ω}
  let Ω_E : Set ↥(d.torusOf x) := {t | i (xT⁻¹ * t) ∈ E}
  have hg' : ∀ g : ↥d.G, g * d.diag x = d.diag x * g → g⁻¹ * d.diag x = d.diag x * g⁻¹ :=
    fun g hg => (show Commute g (d.diag x) from hg).inv_left.eq
  -- conjugating `(Y, 0)` into a subset of the ambient algebra
  have hconj : ∀ Y ∈ ω_E, ∀ (g : ↥d.G) (Z : d.ambient), g * d.diag x = d.diag x * g →
      ((Y, 0) : d.ambient) =
        ((g : d.ambientˣ) : d.ambient) * Z * ((g⁻¹ : d.ambientˣ) : d.ambient) →
      Z = (Z.1, 0) ∧ Z.1 ∈ ω_E ∧ ∃ s : ↥(d.torusOf x), Y = d.torusConj x s Z.1 := by
    intro Y hY g Z hg hYZ
    obtain ⟨hZ, hZl, hs⟩ := d.exists_eq_torusConj_of_conj hxss hg hY.1 hYZ
    refine ⟨hZ, ⟨hZl, ?_⟩, hs⟩
    rw [← hZ]
    convert hωinv g⁻¹ (hg' g hg) _
      hY.2 using 1
    rw [hYZ]; simp [mul_assoc]
  -- the exponential `ω_E → Ω_E`
  have hexp : ∀ (Y : CliffordAlgebra d.QW) (hY : Y ∈ ω_E), ∃ s : ↥(d.torusOf x),
      (d.txU s : CliffordAlgebra d.QW) = expA F Y ∧ i s = e ⟨(Y, 0), hY.2⟩ := fun Y hY => by
    obtain ⟨h1, -, h3, -⟩ := hX _ hY.2
    obtain ⟨s, hs⟩ := h3 hY.1
    refine ⟨s, hs, Subtype.ext (Units.ext ?_)⟩
    rw [he, hiv, h1, hs]
    exact Prod.ext rfl (expA_zero_eq_one F).symm
  have hlog : ∀ (t : ↥(d.torusOf x)) (ht : t ∈ Ω_E),
      ((e.symm ⟨_, ht⟩ : ↥ω) : d.ambient) = ((e.symm ⟨_, ht⟩ : ↥ω).val.1, 0) ∧
        (e.symm ⟨_, ht⟩ : ↥ω).val.1 ∈ ω_E := fun t ht => by
    let X : ↥ω := e.symm ⟨_, ht⟩
    obtain ⟨h1, h2, -, h4⟩ := hX X X.property
    have hXe : ((d.txU (xT⁻¹ * t) : CliffordAlgebra d.QW), (1 : CliffordAlgebra d.QV)) =
        (expA F X.val.1, expA F X.val.2) := by
      rw [← h1, ← he X, ← hiv, e.apply_symm_apply]
    have hX0 : X.val = (X.val.1, 0) := Prod.ext rfl (h2 (congrArg Prod.snd hXe).symm)
    exact ⟨hX0, h4 (xT⁻¹ * t) (congrArg Prod.fst hXe), hX0 ▸ X.property⟩
  have hmem : ∀ (s : ↥(d.torusOf x)), xT * s ∈ Ω_E ↔ i s ∈ E := fun s => by
    change i (xT⁻¹ * (xT * s)) ∈ E ↔ _
    rw [inv_mul_cancel_left]
  have hcont : ContinuousOn (expA F) ω_E :=
    continuousOn_expA_of_conj_mem F hUco hUcc fun Y hY => by
      obtain ⟨g, hg, Z, hZ, hYZ⟩ := hsmall _ hY.2
      obtain ⟨-, -, s, hs⟩ := hconj Y hY g Z hg hYZ
      exact ⟨d.txU s, Z.1, hZ.1.2, hs⟩
  choose σ hσ hσi using hexp
  have hσc : Continuous fun Y : ↥ω_E => σ Y Y.property := by
    have h1 : ∀ Y : ↥ω_E, (σ Y Y.property : ↥(GSpin d.QW)) =
        d.fst (e ⟨((Y : CliffordAlgebra d.QW), 0), Y.property.2⟩ : ↥d.G) := fun Y => by
      rw [← hσi]; rfl
    refine continuous_induced_rng.2 (Continuous.congr ?_ fun Y => (h1 Y).symm)
    exact d.continuous_fst.comp (continuous_subtypeVal.comp (e.continuous.comp
      ((continuous_subtypeVal.prodMk continuous_const).subtype_mk _)))
  let eT : ↥ω_E ≃ₜ ↥Ω_E :=
    { toFun := fun Y => ⟨xT * σ Y Y.property, (hmem _).2 (by rw [hσi]; exact (e _).property)⟩
      invFun := fun t => ⟨(e.symm ⟨_, t.property⟩ : ↥ω).val.1, (hlog t t.property).2⟩
      left_inv := fun Y => Subtype.ext (by
        have h1 : (⟨i (xT⁻¹ * (xT * σ Y Y.property)), (hmem _).2 (by
            rw [hσi]; exact (e _).property)⟩ : ↥E) =
            e ⟨((Y : CliffordAlgebra d.QW), 0), Y.property.2⟩ :=
          Subtype.ext ((congrArg i (inv_mul_cancel_left _ _)).trans
            (hσi Y Y.property))
        change (e.symm ⟨i (xT⁻¹ * (xT * σ Y Y.property)), _⟩ : ↥ω).val.1 = Y
        rw [h1, e.symm_apply_apply])
      right_inv := fun t => Subtype.ext (by
        obtain ⟨h1, h2⟩ := hlog t t.property
        have h3 : i (σ _ h2) = i (xT⁻¹ * t) := by
          rw [hσi]
          have : (⟨((e.symm ⟨_, t.property⟩ : ↥ω).val.1, 0), h2.2⟩ : ↥ω) = e.symm ⟨_, t.property⟩ :=
            Subtype.ext h1.symm
          rw [this, e.apply_symm_apply]
        have h4 : σ _ h2 = xT⁻¹ * t := Subtype.ext (congrArg d.fst h3)
        change xT * σ _ h2 = t
        rw [h4, mul_inv_cancel_left])
      continuous_toFun := (continuous_const.mul hσc).subtype_mk _
      continuous_invFun := (_root_.continuous_fst.comp (continuous_subtypeVal.comp
        (e.symm.continuous.comp ((hic.comp (continuous_const.mul continuous_subtypeVal)).subtype_mk
          _)))).subtype_mk _ }
  -- continuous maps through which `ω_E` and `Ω_E` are preimages of `ω` and `E`
  let ℓ : ↥(d.lieTx x) → ↥(lieCentralizer d.lie (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient)) :=
    fun Y => ⟨((Y : CliffordAlgebra d.QW), 0), mem_lieCentralizer.mpr
      ⟨⟨(mem_lieTx.mp Y.property).1, zero_mem _⟩,
        Prod.ext (mem_lieTx.mp Y.property).2.1.symm (by simp)⟩⟩
  have hℓ : Continuous ℓ := (continuous_subtypeVal.prodMk continuous_const).subtype_mk _
  have hℓω : (Subtype.val ⁻¹' ω_E : Set ↥(d.lieTx x)) = ℓ ⁻¹' (Subtype.val ⁻¹' ω) :=
    Set.ext fun Y => ⟨fun h => h.2, fun h => ⟨Y.property, h⟩⟩
  let κ : ↥(d.torusOf x) → ↥{g : ↥d.G | g * d.diag x = d.diag x * g} := fun t =>
    ⟨i (xT⁻¹ * t), hix _⟩
  have hκ : Continuous κ := (hic.comp (continuous_const.mul continuous_id)).subtype_mk _
  have hlcl : IsClosed (d.lieTx x : Set (CliffordAlgebra d.QW)) :=
    Submodule.isClosed_of_finiteDimensional (LieSubalgebra.toSubmodule (d.lieTx x))
  refine ⟨ω_E, Ω_E, ⟨hℓω ▸ hωo.preimage hℓ, hℓω ▸ hωc.preimage hℓ, fun s Y hY => ⟨?_, ?_⟩,
      fun Y hY => ?_⟩, fun Y hY => hY.1, ⟨zero_mem _, h0⟩, hEo.preimage hκ, hEc.preimage hκ,
      fun s t ht => ?_, ?_, ?_, hcont, eT, fun Y => ?_⟩
  · exact conj_mem_lieTx s hY.1
  · convert hωinv (i s) (hix s) _ hY.2 using 1
    exact Prod.ext rfl (by simp)
  · obtain ⟨g, hg, Z, hZ, hYZ⟩ := hsmall _ hY.2
    obtain ⟨-, -, s, hs⟩ := hconj Y hY g Z hg hYZ
    exact ⟨s, Z.1, hZ.1.1, hs⟩
  · have h1 : i (xT⁻¹ * (s * t * s⁻¹)) = i s * i (xT⁻¹ * t) * (i s)⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1
      have h2 : xT⁻¹ * s = s * xT⁻¹ := (show Commute s xT from hxT s).inv_right.symm.eq
      rw [← mul_assoc, ← mul_assoc, h2]; group
    change i (xT⁻¹ * (s * t * s⁻¹)) ∈ E
    rw [h1]
    exact conj_mem_of_expHomeo d e he hωinv (hix s) ht
  · change i (xT⁻¹ * xT) ∈ E
    rw [inv_mul_cancel, map_one]
    exact one_mem_of_expHomeo e he h0
  · -- compactness modulo conjugation
    have hcle : IsClosedEmbedding fun Y : ↥(d.lieTx x) => (((Y : CliffordAlgebra d.QW), 0) :
        CliffordAlgebra d.QW × CliffordAlgebra d.QV) :=
      ⟨(isEmbedding_prodMkLeft (0 : CliffordAlgebra d.QV)).comp IsEmbedding.subtypeVal, by
        have : Set.range (fun Y : ↥(d.lieTx x) => (((Y : CliffordAlgebra d.QW), 0) :
            CliffordAlgebra d.QW × CliffordAlgebra d.QV)) =
            (d.lieTx x : Set (CliffordAlgebra d.QW)) ×ˢ {0} := by
          ext ⟨a, b⟩
          simp
        have := t2Space_of_moduleTopology F (CliffordAlgebra d.QV)
        rw [‹Set.range _ = _›]
        exact hlcl.prod isClosed_singleton⟩
    refine ⟨_, hcle.isCompact_preimage (hΓ.inter_right hωcl), fun Y hY => ⟨Y.property, hY.2⟩,
      fun Y hY => ?_⟩
    obtain ⟨g, hg, Z, hZ, hYZ⟩ := hωΓ _ hY.2
    obtain ⟨hZ0, hZω, s, hs⟩ := hconj Y hY g Z hg hYZ
    refine ⟨s, ⟨Z.1, hZω.1⟩, ⟨?_, hZω.2⟩, hs⟩
    change ((Z.1, 0) : d.ambient) ∈ Γ
    rwa [← hZ0]
  · change (x : CliffordAlgebra d.QW) * (d.txU (σ Y Y.property) : CliffordAlgebra d.QW) = _
    rw [hσ]

/-! ## Existence together with a product good domain -/

/-- **Small product good domains with an exponential presentation** (Beuzart-Plessis,
Astérisque 418, proof of Prop. 11.6.1, p. 250, with §3.3, pp. 66–67): inside given neighbourhoods
of `diag x`, `1`, `x` there are `C` and `(Ω', Ω'')` as in
`exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag` for which `Ω'' = x exp(ω'')`
as in `IsTxExpDomain`, with `0 ∈ ω''`, `ω'' ⊆ ω₀^{T_x(F)}`, and `ω''` inside a given
`T_x(F)`-invariant neighbourhood `ω_t` of `0` in `𝔱_x`.

Take `ω_E ≃ Ω_E` from `exists_txExpHomeo` and `U_E ∋ 0` in `F` whose translations preserve `ω_E`
(`exists_nhds_add_algebraMap_mem_iff`).  Require of `Ω''` that it lies in `x exp(ω_E ∩ ω_t)` and in
the trace ball `tr(x⁻¹ t) ∈ B(tr 1, r₀ |tr 1|)`; for `c ∈ C` both `x` and `c x` lie in `Ω''`, so
`|c - 1| < r₀`, and `log c ∈ U_E` for `r₀` small.  Then `ω''` is the preimage of `Ω''` in `ω_E`.

Non-archimedean.  Real counterpart: product good neighbourhoods whose second factor is
`x exp(ω'')`, `ω''` a `T_x`-excellent open set, without `C`. -/
theorem exists_isDiagProductDomain_isTxExpDomain
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {N : Set ↥d.G} (hN : N ∈ 𝓝 (d.diag x))
    {N' : Set ↥(d.restrictFix x hx).G} (hN' : N' ∈ 𝓝 1)
    {N'' : Set ↥(d.torusOf x)} (hN'' : N'' ∈ 𝓝 ⟨x, d.self_mem_torusOf x⟩)
    {ω₀ : Set (CliffordAlgebra d.QW)} (hω₀ : ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW))
    {ω_t : Set (CliffordAlgebra d.QW)}
    (hωt : (Subtype.val ⁻¹' ω_t : Set ↥(d.lieTx x)) ∈ 𝓝 (0 : ↥(d.lieTx x)))
    (hωt_inv : ∀ s : ↥(d.torusOf x), ∀ Y ∈ ω_t, d.torusConj x s Y ∈ ω_t) :
    ∃ (C : Subgroup Fˣ) (Ω' : Set ↥(d.restrictFix x hx).G) (Ω'' : Set ↥(d.torusOf x))
      (ω'' : Set (CliffordAlgebra d.QW)) (U_C : Set F),
      d.IsDiagProductDomain hx N N' N'' Ω' Ω'' ∧
      d.IsDiagSignDomain hx Ω' Ω'' ∧
      d.IsDiagScalarDomain hx C Ω' Ω'' ∧
      (∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω') ∧
      d.IsTxExpDomain x ω₀ C Ω'' ω'' U_C ∧ (0 : CliffordAlgebra d.QW) ∈ ω'' ∧ ω'' ⊆ ω_t := by
  obtain ⟨ω₁, hω₁, U₀, hU₀, hshift⟩ := d.exists_nhds_expA_add_algebraMap_conj_tx (x := x)
  obtain ⟨ω_E, Ω_E, hE, hEl, h0E, hΩo, hΩc, hΩinv, hxE, hK, hcont, e, he⟩ :=
    d.exists_txExpHomeo hxss (inter_mem hω₀ hω₁)
  obtain ⟨U_E, hU_E, haddE⟩ := d.exists_nhds_add_algebraMap_mem_iff hE.isOpen hE.conj_mem hK
  let xT : ↥(d.torusOf x) := ⟨x, d.self_mem_torusOf x⟩
  have hexp : ∀ Y ∈ ω_E, ∃ t : ↥(d.torusOf x), d.IsTxExp x t Y := fun Y hY => ⟨_, he ⟨Y, hY⟩⟩
  have hinj : ∀ Y ∈ ω_E, ∀ Y' ∈ ω_E, ∀ t : ↥(d.torusOf x), d.IsTxExp x t Y →
      d.IsTxExp x t Y' → Y = Y' := fun Y hY Y' hY' t ht ht' =>
    congrArg Subtype.val (e.injective (a₁ := ⟨Y, hY⟩) (a₂ := ⟨Y', hY'⟩)
      (Subtype.ext (((he ⟨Y, hY⟩).eq ht).trans ((he ⟨Y', hY'⟩).eq ht').symm)))
  have hx0 : d.IsTxExp x xT 0 := by
    change _ = _ * expA F 0
    rw [expA_zero_eq_one, mul_one]
  have hexpadd : ∀ r ∈ U₀, ∀ Y ∈ ω_E, expA F (Y + algebraMap F (CliffordAlgebra d.QW) r) =
      expA F Y * algebraMap F (CliffordAlgebra d.QW) (expA F r) := fun r hr Y hY => by
    obtain ⟨s, Z, hZ, rfl⟩ := hE.small Y hY
    exact hshift s Z hZ.2 r hr
  -- `x exp(ω_E ∩ ω_t)` is an invariant neighbourhood of `x`
  let A : Set ↥(d.torusOf x) := {t | ∃ Y ∈ ω_E, Y ∈ ω_t ∧ d.IsTxExp x t Y}
  have hA : A ∈ 𝓝 xT := by
    have he0 : e.symm ⟨xT, hxE⟩ = ⟨0, h0E⟩ := by
      rw [e.symm_apply_eq]
      exact Subtype.ext (hx0.eq (he ⟨0, h0E⟩))
    have hc : ContinuousAt (fun t : ↥Ω_E =>
        (⟨(e.symm t : CliffordAlgebra d.QW), hEl (e.symm t).property⟩ : ↥(d.lieTx x)))
        ⟨xT, hxE⟩ :=
      ((continuous_subtypeVal.comp e.symm.continuous).subtype_mk _).continuousAt
    have h1 := hc.preimage_mem_nhds (by
      convert hωt using 2
      exact Subtype.ext (congrArg (fun Y : ↥ω_E => (Y : CliffordAlgebra d.QW)) he0))
    refine mem_of_superset (hΩo.isOpenMap_subtypeVal.image_mem_nhds h1) ?_
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨_, (e.symm t).property, ht, ?_⟩
    have := he (e.symm t)
    rwa [e.apply_symm_apply] at this
  -- a logarithm on a ball around `1` in `F`
  obtain ⟨log, hlogc, hlog1, hlog⟩ := exists_logA F (A := F)
  have hlogU : log ⁻¹' (U_E ∩ U₀) ∈ 𝓝 (1 : F) :=
    hlogc.preimage_mem_nhds (by rw [hlog1]; exact inter_mem hU_E hU₀)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hlogU hlog)
  let r₀ : ℝ := min r₁ 1
  let R : Set ↥(d.torusOf x) := {t | (t : ↥(GSpin d.QW)) ∈ gspinTraceBall d.QW x⁻¹ r₀}
  have hR : R ∈ 𝓝 xT := ((isOpen_gspinTraceBall d.QW x⁻¹ r₀).preimage
    continuous_subtypeVal).mem_nhds (by
      change x ∈ gspinTraceBall d.QW x⁻¹ r₀
      simpa using inv_mem_gspinTraceBall d.QW x⁻¹ (lt_min hr₁ one_pos))
  obtain ⟨C, Ω', Ω'', hP, hS, hC, hdiag⟩ :=
    exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag (hx := hx) hxss hN hN'
      (inter_mem hN'' (inter_mem hA hR))
  -- `Ω''` lies in both invariant neighbourhoods
  have hΩA : ∀ t ∈ Ω'', t ∈ A ∧ t ∈ R := fun t ht => by
    obtain ⟨s, -, ⟨Y, hYE, hYt, hY⟩, hsR⟩ := hP.small_right t ht
    have hts : s⁻¹ * (s * t * s⁻¹) * s⁻¹⁻¹ = t := by group
    refine ⟨⟨_, hE.conj_mem s⁻¹ Y hYE, hωt_inv s⁻¹ Y hYt, hts ▸ hY.conj s⁻¹⟩, ?_⟩
    have hsx : Commute ((s⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) x⁻¹ :=
      (show Commute _ x from
        Subgroup.mem_centralizer_singleton_iff.mp (s⁻¹).property.1).inv_right
    have h := conj_mem_gspinTraceBall d.QW hsx hsR
    change (t : ↥(GSpin d.QW)) ∈ gspinTraceBall d.QW x⁻¹ r₀
    rw [← hts]; exact h
  have hΩE : Ω'' ⊆ Ω_E := fun t ht => by
    obtain ⟨Y, hYE, -, hY⟩ := (hΩA t ht).1
    exact hY.eq (he ⟨Y, hYE⟩) ▸ (e ⟨Y, hYE⟩).property
  have hlogC : ∀ c ∈ C, log c ∈ U_E ∩ U₀ ∧ expA F (log c) = c := fun c hc => by
    have h1 := norm_sub_one_lt_of_mem_gspinTraceBall d.QW (min_le_right _ _)
      (hΩA _ hP.self_mem_right).2 (hΩA _ (hC.txScalar_mul_mem_right c hc _ hP.self_mem_right)).2
    exact hball (mem_ball_iff_norm.2 (h1.trans_le (min_le_left _ _)))
  refine ⟨C, Ω', Ω'', {Y | Y ∈ ω_E ∧ ∃ t ∈ Ω'', d.IsTxExp x t Y},
    {r | r ∈ U_E ∩ U₀ ∧ ∃ c ∈ C, (c : F) = expA F r},
    hP.mono subset_rfl subset_rfl Set.inter_subset_left, hS, hC, hdiag,
    ⟨?_, fun Y hY => hEl hY.1, exists_homeo_cut e he hΩE, hP.exists_isCompact_right, ?_,
      fun c hc => ⟨log c, ⟨(hlogC c hc).1, c, hc, (hlogC c hc).2.symm⟩, (hlogC c hc).2.symm⟩,
      fun r hr => hr.2, ?_, fun r hr Y hY => hexpadd r hr.1.2 Y hY.1⟩,
    ⟨h0E, xT, hP.self_mem_right, hx0⟩, ?_⟩
  · have h := isTxNbhd_cut hE hcont hexp hP.isOpen_right hP.isClosed_right hP.conj_mem_right
    exact ⟨h.isOpen, h.isClosed, h.conj_mem, fun Y hY =>
      let ⟨s, Z, hZ, hYZ⟩ := h.small Y hY; ⟨s, Z, hZ.1, hYZ⟩⟩
  · -- `U_C` is a neighbourhood of `0`: `C` is open and `exp` is continuous at `0`
    refine Filter.Eventually.and (inter_mem hU_E hU₀) ?_
    have hCn : Units.val '' (C : Set Fˣ) ∈ 𝓝 (1 : F) :=
      Units.isOpenEmbedding_val.isOpenMap.image_mem_nhds
        (hC.isOpen_scalars.mem_nhds C.one_mem)
    have h1 : ContinuousAt (expA F : F → F) 0 := continuousAt_expA_at_zero F
    filter_upwards [h1.preimage_mem_nhds (by rwa [expA_zero_eq_one])] with r ⟨c, hc, hcr⟩
    exact ⟨c, hc, hcr⟩
  · rintro r ⟨hr, c, hc, hcr⟩ Y
    have hadd : Y + algebraMap F (CliffordAlgebra d.QW) r ∈ ω_E ↔ Y ∈ ω_E := by
      refine ⟨fun h => ?_, fun h => (haddE r hr.1 ⟨Y, hEl h⟩).2 h⟩
      have hY : Y ∈ d.lieTx x := by
        simpa using sub_mem (hEl h) (d.algebraMap_mem_lieTx (x := x) r)
      exact (haddE r hr.1 ⟨Y, hY⟩).1 h
    exact add_mem_cut_iff hexp hC.txScalar_mul_mem_right hc hcr hadd (hexpadd r hr.2 Y)
  · rintro Y ⟨hYE, t, ht, hY⟩
    obtain ⟨Y', hYE', hYt', hY'⟩ := (hΩA t ht).1
    exact hinj Y hYE Y' hYE' t hY hY' ▸ hYt'

/-! ## Regularity -/

/-- **Regularity of `x e^Y` in `T_x(F)` gives regularity of `Y` in `𝔱_x`**, for `Y ∈ 𝔱_x` conjugate
under `T_x(F)` to an element near `0`: `e^Y = x⁻¹ (x e^Y)` is semisimple, hence so is `Y`, and
`(𝔱_x)_Y = 𝔱_{x, x e^Y}`.

Proved here for non-archimedean `F`; real counterpart: the same statement. -/
theorem exists_nhds_isRegularSS_of_isTxExp
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ Y ∈ d.lieTx x,
      (∃ s : ↥(d.torusOf x), ∃ Z ∈ ω₀, Y = d.torusConj x s Z) →
      ∀ t : ↥(d.torusOf x), d.IsTxExp x t Y →
        d.txAmbEquiv x t ∈ regularSet (d.txAmb x) (d.lieTx x) →
        IsRegularSS (d.lieTx x) Y := by
  obtain ⟨ω₁, hω₁, hloc⟩ := d.exists_nhds_mul_expA_conj_tx hxss
  obtain ⟨ω₂, hω₂, hss⟩ := exists_nhds_isSS_of_isSS_expA_conj F (A := CliffordAlgebra d.QW)
  refine ⟨ω₁ ∩ ω₂, inter_mem hω₁ hω₂, fun Y hY ⟨s, Z, hZ, hYZ⟩ t ht hreg => ⟨?_, ?_⟩⟩
  · have hxY : Commute ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) (expA F Y) :=
      commute_expA_of_commute (mem_lieTx.mp hY).2.1.symm
    have h := isSS_mul_of_commute (((Commute.refl _).mul_right hxY).units_inv_left)
      (isSS_coe_inv hxss) (show IsSS F (_ * expA F Y) from ht ▸ hreg.1)
    rw [← mul_assoc, Units.inv_mul, one_mul] at h
    rw [hYZ] at h ⊢
    exact hss (d.txU s) Z hZ.2 h
  · obtain ⟨t', ht', hcomm, -⟩ := hloc Y hY ⟨s, Z, hZ.1, hYZ⟩
    obtain rfl : t = t' := ht.eq ht'
    rw [d.lieCentralizer_lieTx_eq_txT hcomm]
    exact hreg.2

end GGPData

end GSpinGGP
