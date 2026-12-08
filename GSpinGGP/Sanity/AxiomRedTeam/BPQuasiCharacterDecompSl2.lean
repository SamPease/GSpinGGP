/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.NilpotentOrbit
import GSpinGGP.TraceFormula.LieQCScale

/-!
# Check of the normalization of `M_c` in `bp_prop_4_6_1_i` on the `𝔰𝔩₂` model

`bp_prop_4_6_1_i` uses `M_c θ = |c|^{−δ/2} θ(c⁻¹ ·)` (`lieScale`) with `δ = dim 𝔤 − rank 𝔤`
(`lieDelta`). By BP (1.8.5), `ĵ(O, λX) = |λ|^{−dim O/2} ĵ(λO, X)`, so `M_c` fixes the germ of
`ĵ(O, ·)` exactly when `dim O = δ` (and `cO = O`), i.e. for regular orbits; the statement of
Prop 4.6.1(i) is false if the exponent `δ` is replaced by the dimension of a non-regular orbit
(e.g. `0` on a nonabelian `𝔤`, where the constant germ could no longer be reached).

On the model `𝔤 = 𝔰𝔩₂(F)`, `G = GL₂(F)`, with the explicit values of
`ĵ(O_reg, ·)` from `Sanity/NilpotentOrbit.lean` (proved there without
`hc_exists_isOrbitMeasure_isJHat`):
* `finrank 𝔰𝔩₂ = 3` (`finrank_sl2`) and `lieDelta 𝔰𝔩₂ = 2` (`lieDelta_sl2`);
* `|c|^{−2/2} ĵ(O_reg, c⁻¹ · xH) = ĵ(O_reg, xH)` on the split torus (`scale_fixes_jHat_reg`), and
  the same with `lieScale` itself (`lieScale_jHat_regOrbit_split`), so `M_c` with the exponent
  `lieDelta` fixes `ĵ(O_reg, ·)` on the split torus, for every `c ≠ 0`.
-/

open GSpinGGP GSpinGGP.Sanity.NilpotentOrbit

noncomputable section

namespace GSpinGGP.AxiomRedTeam

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- With `δ = 2` (`dim 𝔰𝔩₂ − rank = 3 − 1`), `M_c` fixes `ĵ(O_reg, ·)` on the split torus:
`|c|^{−δ/2} ĵ(O_reg, c⁻¹ · xH) = ĵ(O_reg, xH)`. -/
theorem scale_fixes_jHat_reg (ψ : NontrivialAddChar F) {c x : F} (hc : c ≠ 0) (hx : x ≠ 0) :
    ((absF c ^ (-(2 : ℝ) / 2) : ℝ) : ℂ) * jHat (GL2 F) sl2 trForm ψ regOrbit (c⁻¹ • (x • H)) =
      jHat (GL2 F) sl2 trForm ψ regOrbit (x • H) := by
  rw [smul_smul, jHat_regOrbit_split ψ (mul_ne_zero (inv_ne_zero hc) hx),
    jHat_regOrbit_split ψ hx]
  have hc' : 0 < absF c := absF_pos hc
  have h2x : absF ((2 : F) * x) ≠ 0 := (absF_pos (mul_ne_zero two_ne_zero hx)).ne'
  rw [show ((2 : F) * (c⁻¹ * x)) = c⁻¹ * (2 * x) by ring, absF_mul, absF_inv]
  rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  push_cast
  have hc'' : ((absF c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc'.ne'
  have h2x' : ((absF ((2 : F) * x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2x
  field_simp

/-- `dim 𝔰𝔩₂ = 3`: the kernel of the (surjective) trace on `M₂(F)`, of dimension `4`. -/
theorem finrank_sl2 : Module.finrank F ↥(sl2 : LieSubalgebra F (M2 F)) = 3 := by
  have hker : (sl2 : LieSubalgebra F (M2 F)).toSubmodule =
      LinearMap.ker (Matrix.traceLinearMap (Fin 2) F F) := by
    ext X; simp [mem_sl2]
  have hrange : LinearMap.range (Matrix.traceLinearMap (Fin 2) F F) = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun a => ⟨Matrix.diagonal ![a, 0], ?_⟩
    simp
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 2) F F)
  rw [hrange, finrank_top, Module.finrank_matrix, Fintype.card_fin] at h
  simp only [Module.finrank_self] at h
  change Module.finrank F ↥(sl2 : LieSubalgebra F (M2 F)).toSubmodule = 3
  rw [hker]
  exact Nat.add_left_cancel (h.trans (by norm_num : 2 * 2 * 1 = 1 + 3))

/-- `δ(𝔰𝔩₂) = dim 𝔰𝔩₂ − rank 𝔰𝔩₂ = 3 − 1 = 2` (`lieRank_sl2`). -/
theorem lieDelta_sl2 : lieDelta (sl2 : LieSubalgebra F (M2 F)) = 2 := by
  rw [lieDelta, finrank_sl2, lieRank_sl2]

/-- **`M_c` (`lieScale`, exponent `lieDelta 𝔰𝔩₂ = 2`) fixes `ĵ(O_reg, ·)` on the split torus**:
`(M_c ĵ(O_reg, ·))(xH) = ĵ(O_reg, xH)` for `c, x ≠ 0`. This pins the exponent of `lieScale`: with
any exponent other than `2 = dim O_reg` the two sides differ by a power of `|c|`. -/
theorem lieScale_jHat_regOrbit_split (ψ : NontrivialAddChar F) {c x : F} (hc : c ≠ 0)
    (hx : x ≠ 0) :
    lieScale c (fun X : ↥(sl2 : LieSubalgebra F (M2 F)) =>
        jHat (GL2 F) sl2 trForm ψ regOrbit (X : M2 F)) ⟨x • H, sl2.smul_mem x H_mem⟩ =
      jHat (GL2 F) sl2 trForm ψ regOrbit (x • H) := by
  rw [lieScale_apply, lieDelta_sl2]
  exact scale_fixes_jHat_reg ψ hc hx

end GSpinGGP.AxiomRedTeam
