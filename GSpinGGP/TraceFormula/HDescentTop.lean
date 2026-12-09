/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HDescent
import GSpinGGP.Foundations.ClosedMulLocal

/-!
# The descent domain in `H(F)` is open and closed in `H_x(F)`

For a `G`-good domain `Ω_x` at `diag x` (`IsGoodDomain`), the descent domain
`Ω = A_{G,H}(F) · (Ω_x ∩ H(F))` (`descentDomainH`) is open in `H_x(F)`
(`isOpen_descentDomainH`); for a product good domain (`IsDiagProductDomain`) it is also closed
(`isClosed_descentDomainH`).  Both come from the same statement in `G_x(F) = Z_G(diag x)(F)`:
`Ω_x · A_{G,H}(F)` is open and closed there.  Openness is that of the translates of `Ω_x`.
For closedness, `ν(g) = ‖N(g_W)‖` (`N` the norm of `C(W)`, `detChar`) is a continuous
character, bounded above and below on `Ω_x` (`Ω'` is compact modulo conjugation and `‖N‖` is
constant on `Ω''`) and equal to `‖c‖ⁿ` on the scalar `(c, c)`; its level sets are open
(`F` non-archimedean), and on each level set `Ω_x · A_{G,H}(F)` is `Ω_x` times a compact set of
scalars (`isClosed_mul_of_locally_subset_mul_isCompact`).

Closedness in `H_x(F)` is the form in which complete invariance enters the semisimple descent
of Beuzart-Plessis, Astérisque 418, §3.2 (p. 63; closed invariant subsets are completely
invariant, §1.7, p. 31).
-/

noncomputable section

open Filter Topology Pointwise Set

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- `ν(g) = ‖N(g_W)‖`, `N` the norm of `C(W)` over `F`. -/
private def nuW (g : ↥d.G) : ℝ := ‖((detChar d.QW (d.fst g) : Fˣ) : F)‖

omit [IsUltrametricDist F] in
private theorem nuW_mul (g h : ↥d.G) : nuW (g * h) = nuW g * nuW h := by
  simp only [nuW, map_mul, Units.val_mul, norm_mul]

omit [IsUltrametricDist F] in
private theorem nuW_pos (g : ↥d.G) : 0 < nuW g := norm_pos_iff.2 (Units.ne_zero _)

private theorem continuous_nuW : Continuous (nuW : ↥d.G → ℝ) :=
  continuous_norm.comp ((continuous_detChar d.QW).comp d.continuous_fst)

private theorem nuW_diag_scalar (c : Fˣ) :
    nuW (d.diag (scalarGSpin d.QW c)) = ‖(c : F)‖ ^ Module.finrank F (CliffordAlgebra d.QW) := by
  simp only [nuW, fst_diag, detChar_scalarGSpin, norm_pow]

/-- **`ν` is bounded above and below on a product good domain.** -/
private theorem exists_bounds_nuW {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') :
    ∃ m M : ℝ, 0 < m ∧ ∀ y ∈ d.centProdSet hx Ω' Ω'', m ≤ nuW y ∧ nuW y ≤ M := by
  obtain ⟨K, -, hK, hKc⟩ := h.exists_isCompact_left
  set f : ↥(d.restrictFix x hx).G → ℝ := fun g' => nuW (d.fixEmbed hx g')
  have hf : Continuous f := continuous_nuW.comp (d.continuous_fixEmbed hx)
  obtain ⟨g₀, k₀, hk₀, -⟩ := hKc 1 h.one_mem_left
  obtain ⟨a, -, ha⟩ := hK.exists_isMinOn ⟨k₀, hk₀⟩ hf.continuousOn
  obtain ⟨b, -, hb⟩ := hK.exists_isMaxOn ⟨k₀, hk₀⟩ hf.continuousOn
  have hconj : ∀ g k : ↥(d.restrictFix x hx).G, f (g * k * g⁻¹) = f k := by
    intro g k
    simp only [f, map_mul, map_inv, nuW_mul]
    have := nuW_mul (d.fixEmbed hx g) (d.fixEmbed hx g)⁻¹
    rw [mul_inv_cancel] at this
    have h1 : nuW (1 : ↥d.G) = 1 := by simp [nuW]
    rw [h1] at this
    calc nuW (d.fixEmbed hx g) * nuW (d.fixEmbed hx k) * nuW (d.fixEmbed hx g)⁻¹
        = (nuW (d.fixEmbed hx g) * nuW (d.fixEmbed hx g)⁻¹) * nuW (d.fixEmbed hx k) := by ring
      _ = _ := by rw [← this, one_mul]
  set r := txNormAbs (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x))
  have hr : 0 < r := txNormAbs_pos _
  refine ⟨f a * r, f b * r, mul_pos (nuW_pos _) hr, ?_⟩
  rintro _ ⟨⟨g', t₁, t₂⟩, ⟨hg', ht₁, -⟩, rfl⟩
  obtain ⟨g, k, hk, rfl⟩ := hKc g' hg'
  have e : nuW (d.centProd hx (g * k * g⁻¹, (t₁, t₂))) = f k * r := by
    rw [centProd_apply, nuW_mul]
    change f (g * k * g⁻¹) * txNormAbs t₁ = _
    rw [hconj, h.txNormAbs_right t₁ ht₁]
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right (ha hk) hr.le, mul_le_mul_of_nonneg_right (hb hk) hr.le⟩

/-- The inclusion `H_x(F) → G_x(F)`. -/
private def HxToGx (y : ↥(d.HxSub x)) : ↥(Subgroup.centralizer {d.diag x}) :=
  ⟨((y : ↥d.H) : ↥d.G), Subgroup.mem_centralizer_singleton_iff.mpr
    (mem_HxSub_iff.mp y.2)⟩

omit [IsUltrametricDist F] in
private theorem continuous_HxToGx : Continuous (HxToGx (d := d) (x := x)) :=
  (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

omit [IsUltrametricDist F] in
/-- `Ω` is the preimage of `Ω_x · A_{G,H}(F)` under `H_x(F) → G_x(F)`. -/
private theorem preimage_eq {Ωx : Set ↥d.G}
    (hcomm : ∀ z ∈ Ωx, z * d.diag x = d.diag x * z) :
    (Subtype.val ⁻¹' d.descentDomainH Ωx : Set ↥(d.HxSub x)) =
      HxToGx ⁻¹' ((Subtype.val ⁻¹' Ωx : Set ↥(Subgroup.centralizer {d.diag x})) *
        (Subtype.val ⁻¹' (d.AGH : Set ↥d.G))) := by
  ext y
  simp only [Set.mem_preimage]
  constructor
  · rintro ⟨c, hc, z, ⟨hz, -⟩, e⟩
    refine ⟨⟨z, Subgroup.mem_centralizer_singleton_iff.mpr (hcomm z hz)⟩, hz,
      ⟨c, Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_center_iff.mp (d.AG_le_center (d.AGH_le_AG hc)) (d.diag x)).symm⟩, hc, ?_⟩
    apply Subtype.ext
    change z * c = _
    rw [(Subgroup.mem_center_iff.mp (d.AG_le_center (d.AGH_le_AG hc)) z)]
    exact e.symm
  · rintro ⟨s, hs, l, hl, e⟩
    have e' : ((y : ↥d.H) : ↥d.G) = (l : ↥d.G) * s := by
      rw [← (Subgroup.mem_center_iff.mp (d.AG_le_center (d.AGH_le_AG hl)) (s : ↥d.G))]
      exact (congrArg Subtype.val e).symm
    have hlH : (l : ↥d.G) ∈ d.H := by obtain ⟨t, ht⟩ := hl; rw [← ht]; exact d.diag_mem_H _
    have hsH : (s : ↥d.G) ∈ d.H := by
      have : (s : ↥d.G) = (l : ↥d.G)⁻¹ * ((y : ↥d.H) : ↥d.G) := by rw [e']; group
      rw [this]; exact d.H.mul_mem (d.H.inv_mem hlH) (y : ↥d.H).2
    exact ⟨l, hl, s, ⟨hs, hsH⟩, e'⟩

/-- **`Ω` is open in `H_x(F)`** for a `G`-good `Ω_x`. -/
theorem isOpen_descentDomainH {Ωx : Set ↥d.G} (hg : IsGoodDomain d.G d.lie (d.diag x) Ωx) :
    IsOpen (Subtype.val ⁻¹' d.descentDomainH Ωx : Set ↥(d.HxSub x)) := by
  rw [preimage_eq hg.commute]
  exact (hg.isOpen.mul_right).preimage continuous_HxToGx

/-- **`Ω` is closed in `H_x(F)`** for a product good domain `Ω_x = centProdSet Ω' Ω''`. -/
theorem isClosed_descentDomainH {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') :
    IsClosed (Subtype.val ⁻¹' d.descentDomainH (d.centProdSet hx Ω' Ω'') :
      Set ↥(d.HxSub x)) := by
  have hg := h.isGoodDomain
  rw [preimage_eq hg.commute]
  refine IsClosed.preimage continuous_HxToGx ?_
  obtain ⟨m, M, hm, hmM⟩ := exists_bounds_nuW h
  set n := Module.finrank F (CliffordAlgebra d.QW)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (finrank_cliffordAlgebra_ne_zero d.QW)
  set ι : Fˣ → ↥(Subgroup.centralizer {d.diag x}) := fun c =>
    ⟨d.diag (scalarGSpin d.QW c), Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_center_iff.mp (d.AG_le_center (d.AGH_le_AG ⟨c, rfl⟩)) (d.diag x)).symm⟩
  have hι : Continuous ι :=
    ((continuous_diag d).comp (continuous_scalarGSpin d.QW)).subtype_mk _
  refine isClosed_mul_of_locally_subset_mul_isCompact hg.isClosed fun q => ?_
  set ν : ↥(Subgroup.centralizer {d.diag x}) → ℝ := fun g => nuW (g : ↥d.G)
  have hν : Continuous ν := continuous_nuW.comp continuous_subtypeVal
  refine ⟨{g | ν g = ν q}, ?_, ι '' {c : Fˣ | ‖(c : F)‖ ^ n ≤ ν q / m ∧
      1 ≤ (M / ν q) * ‖(c : F)‖ ^ n}, (isCompact_units_norm_pow hn _ _).image hι, ?_, ?_⟩
  · refine IsOpen.mem_nhds ?_ rfl
    have : IsOpen {g : ↥(Subgroup.centralizer {d.diag x}) | ν g = ν q} := by
      have hs : IsOpen {g : ↥d.G | nuW g = nuW (q : ↥d.G)} := by
        have e2 : {g : ↥d.G | nuW g = nuW (q : ↥d.G)} =
            (fun g : ↥d.G => ((detChar d.QW (d.fst g) : Fˣ) : F)) ⁻¹'
              Metric.sphere (0 : F) (nuW (q : ↥d.G)) := by
          ext g; simp [nuW]
        rw [e2]
        exact (IsUltrametricDist.isOpen_sphere (0 : F) (nuW_pos _).ne').preimage
          ((continuous_detChar d.QW).comp d.continuous_fst)
      exact hs.preimage continuous_subtypeVal
    exact this
  · rintro _ ⟨c, -, rfl⟩
    exact ⟨c, rfl⟩
  · rintro g ⟨hgq, s, hs, l, ⟨c, hc⟩, rfl⟩
    have hl : l = ι c := Subtype.ext hc.symm
    subst hl
    refine ⟨s, hs, ι c, ⟨c, ⟨?_, ?_⟩, rfl⟩, rfl⟩ <;>
    · have hνg : ν (s * ι c) = ν s * ‖(c : F)‖ ^ n := by
        change nuW ((s : ↥d.G) * d.diag (scalarGSpin d.QW c)) = _
        rw [nuW_mul, nuW_diag_scalar]
      have hgq' : ν s * ‖(c : F)‖ ^ n = ν q := hνg ▸ hgq
      obtain ⟨hs1, hs2⟩ := hmM _ hs
      have hs0 : 0 < ν s := nuW_pos _
      have hq0 : 0 < ν q := nuW_pos _
      have hcn : 0 ≤ ‖(c : F)‖ ^ n := by positivity
      first
      | (rw [le_div_iff₀ hm]
         calc ‖(c : F)‖ ^ n * m ≤ ‖(c : F)‖ ^ n * ν s := mul_le_mul_of_nonneg_left hs1 hcn
           _ = ν q := by rw [mul_comm]; exact hgq')
      | (rw [div_mul_eq_mul_div, le_div_iff₀ hq0, one_mul, ← hgq']
         exact mul_le_mul_of_nonneg_right hs2 hcn)

end GGPData

end GSpinGGP
