/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LuoTransfer

/-!
# The centre `𝔷` of `𝔤` and centralizers: `𝔤_y = 𝔷 ⊕ 𝔤⁰_y`

`𝔤 = gspin(W) × gspin(V)` is `𝔷 ⊕ 𝔤⁰` with `𝔷 = F(1,0) ⊕ F(0,1)` central and orthogonal to `𝔤⁰` for
the trace form (`bilin_lie0_lieCenter`).  This file records the consequences for centralizers that
are used to compare `ĵ` on `𝔤_y` with `ĵ` on `𝔤⁰_y` (Thesis §4.1.1, §12.4; Waldspurger 2010 §3.1,
`𝔤 = 𝔷 ⊕ 𝔤⁰`):

* `bilin_lieCenter_basis`: on the basis `(1,0), (0,1)` of `𝔷` the trace form is diagonal with
  entries `dim C(W) = 2^{dim W}` and `dim C(V) = 2^{dim V}`;
* `eq_zero_of_mem_lieCenter_of_bilin_eq_zero`: the trace form is nondegenerate on `𝔷`;
* `lieCentralizer_lie_eq_lieCenter_sup`: for every `y`, `𝔤_y = 𝔷 ⊕ 𝔤⁰_y` (direct, `𝔷` central),
  and `disjoint_lieCenter_lieCentralizer_lieZero`;
* `bilin_lieCentralizer_lieZero_lieCenter`: `𝔷 ⊥ 𝔤⁰_y`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- `b((1,0), (1,0)) = dim C(W)`. -/
theorem bilin_one_zero_one_zero :
    d.bilin ((1 : CliffordAlgebra d.QW), (0 : CliffordAlgebra d.QV)) (1, 0) =
      (Module.finrank F (CliffordAlgebra d.QW) : F) := by
  rw [bilin_apply, trace_mulLeft_prod]
  simp [LinearMap.mulLeft_one]

/-- `b((0,1), (0,1)) = dim C(V)`. -/
theorem bilin_zero_one_zero_one :
    d.bilin ((0 : CliffordAlgebra d.QW), (1 : CliffordAlgebra d.QV)) (0, 1) =
      (Module.finrank F (CliffordAlgebra d.QV) : F) := by
  rw [bilin_apply, trace_mulLeft_prod]
  simp [LinearMap.mulLeft_one]

/-- `b((1,0), (0,1)) = 0`. -/
theorem bilin_one_zero_zero_one :
    d.bilin ((1 : CliffordAlgebra d.QW), (0 : CliffordAlgebra d.QV)) (0, 1) = 0 := by
  rw [bilin_apply, trace_mulLeft_prod]
  simp

/-- **The trace form is nondegenerate on `𝔷`**: if `Z ∈ 𝔷` is orthogonal to `𝔷` then `Z = 0`
(the Gram matrix on `(1,0), (0,1)` is `diag(2^{dim W}, 2^{dim V})`, invertible as `2 ≠ 0`). -/
theorem eq_zero_of_mem_lieCenter_of_bilin_eq_zero {Z : d.ambient} (hZ : Z ∈ d.lieCenter)
    (h : ∀ Z' ∈ d.lieCenter, d.bilin Z Z' = 0) : Z = 0 := by
  rw [lieCenter, Submodule.mem_span_pair] at hZ
  obtain ⟨a, b, rfl⟩ := hZ
  have h1 := h ((1 : CliffordAlgebra d.QW), (0 : CliffordAlgebra d.QV))
    (Submodule.subset_span (by simp))
  have h2 := h ((0 : CliffordAlgebra d.QW), (1 : CliffordAlgebra d.QV))
    (Submodule.subset_span (by simp))
  have hsym : d.bilin ((0 : CliffordAlgebra d.QW), (1 : CliffordAlgebra d.QV)) (1, 0) = 0 := by
    rw [bilin_apply, trace_mulLeft_prod]; simp
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    bilin_one_zero_one_zero, bilin_zero_one_zero_one, bilin_one_zero_zero_one, hsym, mul_zero,
    add_zero, zero_add] at h1 h2
  have ha : a = 0 := (mul_eq_zero.mp h1).resolve_right (cast_finrank_cliffordAlgebra_ne_zero _)
  have hb : b = 0 := (mul_eq_zero.mp h2).resolve_right (cast_finrank_cliffordAlgebra_ne_zero _)
  simp [ha, hb]

/-- `𝔷 ⊆ 𝔤_y` for every `y` (`𝔷` is central). -/
theorem lieCenter_le_lieCentralizer (y : d.ambient) :
    d.lieCenter ≤ (lieCentralizer d.lie y).toSubmodule := fun Z hZ =>
  mem_lieCentralizer.mpr ⟨d.lieCenter_le_lie hZ, (d.commute_of_mem_lieCenter hZ y).symm⟩

/-- **`𝔤_y = 𝔷 + 𝔤⁰_y`** for every `y` in the ambient algebra: write `Y ∈ 𝔤_y` as `Z + Y₀` with
`Z ∈ 𝔷`, `Y₀ ∈ 𝔤⁰`; `Z` is central, so `Y₀` commutes with `y`. -/
theorem lieCentralizer_lie_eq_lieCenter_sup (y : d.ambient) :
    (lieCentralizer d.lie y).toSubmodule =
      d.lieCenter ⊔ (lieCentralizer d.lieZero y).toSubmodule := by
  apply le_antisymm
  · intro Y hY
    have hY' := mem_lieCentralizer.mp hY
    have hd : Y ∈ d.lieCenter ⊔ d.lie0 := by rw [← lie_eq_center_sup_lie0]; exact hY'.1
    obtain ⟨Z, hZ, Y₀, hY₀, rfl⟩ := Submodule.mem_sup.mp hd
    refine Submodule.mem_sup.mpr ⟨Z, hZ, Y₀, mem_lieCentralizer.mpr ⟨hY₀, ?_⟩, rfl⟩
    have := hY'.2
    rw [mul_add, add_mul, d.commute_of_mem_lieCenter hZ y] at this
    exact add_left_cancel this
  · refine sup_le (d.lieCenter_le_lieCentralizer y) fun Y hY => ?_
    have hY' := mem_lieCentralizer.mp hY
    exact mem_lieCentralizer.mpr ⟨d.lieZero_le_lie hY'.1, hY'.2⟩

/-- The sum `𝔤_y = 𝔷 ⊕ 𝔤⁰_y` is direct. -/
theorem disjoint_lieCenter_lieCentralizer_lieZero (y : d.ambient) :
    Disjoint d.lieCenter (lieCentralizer d.lieZero y).toSubmodule :=
  d.disjoint_lieCenter_lie0.mono_right fun _ hY => (mem_lieCentralizer.mp hY).1

/-- **`𝔷 ⊥ 𝔤⁰_y`** for the trace form. -/
theorem bilin_lieCentralizer_lieZero_lieCenter {y X Z : d.ambient}
    (hX : X ∈ lieCentralizer d.lieZero y) (hZ : Z ∈ d.lieCenter) : d.bilin X Z = 0 :=
  d.bilin_lie0_lieCenter (mem_lieCentralizer.mp hX).1 hZ

end GGPData

end GSpinGGP
