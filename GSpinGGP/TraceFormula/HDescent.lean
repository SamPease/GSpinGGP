/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DiagNbhdLevi
import GSpinGGP.TraceFormula.DiagNbhdHContract

/-!
# The descent domain in `H(F)` at `diag x`

For `x ∈ GSpin(W)(F)` and a subset `Ω_x ⊆ G(F)` (in practice a product good domain at
`diag x`, `IsDiagProductDomain`), the set

  `Ω = A_{G,H}(F) · (Ω_x ∩ H(F)) ⊆ H(F)` (`descentDomainH`)

is the open subset of `H_x(F)` whose image in `H(F)/A_{G,H}(F)` is the domain of the
semisimple descent of Beuzart-Plessis, Astérisque 418, (3.2.5) (p. 63), at the group
`H/A_{G,H}` and the image of `diag x` (BP proof of Prop 11.6.1, p. 251: "The intersection
`Ω_x ∩ H_x(F) ⊆ H_x(F)` is a `H`-good open neighborhood of `x`").  This file proves the
following properties of `Ω`:

* `descentDomainH_subset_HxSub`, `mul_mem_descentDomainH`: `Ω ⊆ H_x(F)` and
  `A_{G,H}(F) · Ω = Ω`;
* `exists_mem_descentDomainH_fst_eq`: the image of `Ω` in `GSpin(W)(F)` (the reductive quotient
  `GSpin(W)` of `H`, modulo the scalars) is stable under conjugation by every `g` with
  `g x g⁻¹ ∈ F^× x`, up to a scalar;
* `exists_conj_eq_scalar_mul_of_mem_descentDomainH`: rigidity of that image: if
  `g y_W g⁻¹ ∈ F^× y'_W` with `y, y' ∈ Ω`, then `g x g⁻¹ ∈ F^× x`.

For the product domains `Ω_x = centProdSet Ω' Ω''`, `Ω` is invariant under right translation by
`Z_N(x)(F)`, the unipotent radical of `H_x`, the remaining condition of the Remark of BP p. 66
(`mul_mem_descentDomainH_centProdSet`).  The unimodularity of `H̄_x̄(F)` and the existence of the
quotient measure on `H̄_x̄(F)\H̄(F)` for every semisimple `x` are proved in
`TraceFormula/HDescentUnimod.lean` (`isMulRightInvariant_haar_HxbSub`,
`exists_isWeilMeasure_HxbSub_haar`) from the cited unimodularity of `T_x(F)`
(`renard_isMulRightInvariant_haar_torusOf`).
-/

noncomputable section

open Filter Topology Pointwise Set

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Defs

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

/-- `diag x` as an element of `H(F)`. -/
abbrev diagH (x : ↥(GSpin d.QW)) : ↥d.H := ⟨d.diag x, d.diag_mem_H x⟩

/-- `H_x(F) = Z_H(diag x)(F)`, the centralizer of `diag x` in `H(F)`.  For `x` semisimple this
is BP's `H_x = Z_H(diag x)^0` (Astérisque 418, p. 13): `Z_H(diag x) = Z_{GSpin(W)}(x) ⋉ Z_N(x)`
is connected, the first factor because the derived group `Spin(W)` of `GSpin(W)` is simply
connected (Steinberg, *Endomorphisms of linear algebraic groups* (1968), Thm. 8.1;
`steinberg_centralizer_connected`), the second because it is unipotent. -/
abbrev HxSub (x : ↥(GSpin d.QW)) : Subgroup ↥d.H :=
  Subgroup.centralizer {d.diagH x}

/-- An element of `H(F)` as a unit of the ambient algebra `C(W) × C(V)`. -/
abbrev hUnit (h : ↥d.H) : d.ambientˣ := ((h : ↥d.G) : d.ambientˣ)

/-- **The descent domain in `H(F)`**: `Ω = A_{G,H}(F) · (Ω_x ∩ H(F))`, as a subset of `H(F)`. -/
def descentDomainH (Ωx : Set ↥d.G) : Set ↥d.H :=
  {y | ∃ c ∈ d.AGH, ∃ z ∈ Ωx ∩ (d.H : Set ↥d.G), (y : ↥d.G) = c * z}

end Defs

section Props

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

theorem mem_HxSub_iff {y : ↥d.H} :
    y ∈ d.HxSub x ↔ (y : ↥d.G) * d.diag x = d.diag x * y := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

variable (d) in
/-- `H_x(F) ⊆ G_x(F) = Z_G(diag x)(F)`. -/
theorem coe_mem_centralizer {h : ↥d.H} (hh : h ∈ d.HxSub x) :
    (h : ↥d.G) ∈ Subgroup.centralizer {d.diag x} :=
  Subgroup.mem_centralizer_singleton_iff.2 (mem_HxSub_iff.1 hh)

private theorem mul_comm_of_mem_AGH {c : ↥d.G} (hc : c ∈ d.AGH) (g : ↥d.G) : g * c = c * g :=
  (Subgroup.mem_center_iff.mp (d.AG_le_center (d.AGH_le_AG hc)) g)

private theorem mul_scalar_comm (s : Fˣ) (k : ↥(GSpin d.QW)) :
    k * scalarGSpin d.QW s = scalarGSpin d.QW s * k :=
  Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QW s) k

private theorem diag_scalar_mem_AG (s : Fˣ) : d.diag (scalarGSpin d.QW s) ∈ d.AG :=
  d.AGH_le_AG ⟨s, rfl⟩

/-- `H_x(F) = (Z_G(diag x)(F) ∩ H(F))` as a subgroup of `H(F)`. -/
theorem HxSub_eq_subgroupOf :
    d.HxSub x = (Subgroup.centralizer {d.diag x} ⊓ d.H).subgroupOf d.H := by
  ext h
  rw [mem_HxSub_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
    Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun e => ⟨e, h.2⟩, fun e => e.1⟩

/-- An element of `A_{G,H}(F)` is `diag` of a scalar of `GSpin(W)`. -/
theorem exists_eq_diag_scalar_of_mem_AGH {c : ↥d.G} (hc : c ∈ d.AGH) :
    ∃ t : Fˣ, c = d.diag (scalarGSpin d.QW t) := by
  obtain ⟨t, rfl⟩ := hc; exact ⟨t, rfl⟩

/-- **`Ω ⊆ H_x(F)`** when `Ω_x` commutes with `diag x` (`IsGoodDomain.commute`). -/
theorem descentDomainH_subset_HxSub {Ωx : Set ↥d.G}
    (hcomm : ∀ z ∈ Ωx, z * d.diag x = d.diag x * z) :
    d.descentDomainH Ωx ⊆ (d.HxSub x : Set ↥d.H) := by
  rintro y ⟨c, hc, z, ⟨hz, -⟩, e⟩
  rw [SetLike.mem_coe, mem_HxSub_iff, e]
  calc c * z * d.diag x = c * (d.diag x * z) := by rw [mul_assoc, hcomm z hz]
    _ = d.diag x * (c * z) := by
      rw [← mul_assoc, ← mul_assoc, mul_comm_of_mem_AGH hc (d.diag x)]

/-- **`A_{G,H}(F) · Ω = Ω`**. -/
theorem mul_mem_descentDomainH {Ωx : Set ↥d.G} {a y : ↥d.H} (ha : (a : ↥d.G) ∈ d.AGH)
    (hy : y ∈ d.descentDomainH Ωx) : a * y ∈ d.descentDomainH Ωx := by
  obtain ⟨c, hc, z, hz, e⟩ := hy
  exact ⟨(a : ↥d.G) * c, d.AGH.mul_mem ha hc, z, hz, by
    rw [Subgroup.coe_mul, e, mul_assoc]⟩

/-- `Ω_x ∩ H(F) ⊆ Ω`. -/
theorem mem_descentDomainH_of_mem {Ωx : Set ↥d.G} {y : ↥d.H} (hy : (y : ↥d.G) ∈ Ωx) :
    y ∈ d.descentDomainH Ωx :=
  ⟨1, d.AGH.one_mem, y, ⟨hy, y.2⟩, (one_mul _).symm⟩

/-- **Invariance of the image of `Ω` in `GSpin(W)(F)` modulo scalars** under the elements `g`
with `g x g⁻¹ ∈ F^× x` (the elements of `GSpin(W)(F)` whose image in `SO(W)(F)` centralizes the
image of `x`): for such `g` and `y ∈ Ω` some `y' ∈ Ω` has `y'_W = c · g y_W g⁻¹`, `c ∈ F^×`.
`diag g` lies in `Z̃_G(diag x) ∩ H(F)`, and `IsDiagSignStable.inter_H` moves `Ω_x ∩ H(F)` into
itself. -/
theorem exists_mem_descentDomainH_fst_eq {Ωx : Set ↥d.G} (hst : d.IsDiagSignStable x Ωx)
    (g : ↥(GSpin d.QW)) (hg : ∃ c : Fˣ, g * x * g⁻¹ = scalarGSpin d.QW c * x)
    {y : ↥d.H} (hy : y ∈ d.descentDomainH Ωx) :
    ∃ y' ∈ d.descentDomainH Ωx, ∃ c : Fˣ,
      d.fst (y' : ↥d.G) = scalarGSpin d.QW c * (g * d.fst (y : ↥d.G) * g⁻¹) := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨c₁, hc₁, z, hz, e⟩ := hy
  set a := d.diag (scalarGSpin d.QW c) with ha_def
  have ha : d.diag g * d.diag x * (d.diag g)⁻¹ = a * d.diag x := by
    rw [← map_inv, ← map_mul, ← map_mul, hc, map_mul]
  have hw : d.diag g ∈ d.centralizerModAG (d.diag x) := by
    rw [mem_centralizerModAG_iff]; exact ⟨a, diag_scalar_mem_AG c, ha⟩
  have hz' := hst.inter_H hw (d.diag_mem_H g) ha hz
  refine ⟨⟨c₁ * (a⁻¹ * (d.diag g * z * (d.diag g)⁻¹)),
    d.H.mul_mem (by obtain ⟨t, rfl⟩ := hc₁; exact d.diag_mem_H _) hz'.2⟩,
    ⟨c₁, hc₁, _, hz', rfl⟩, c⁻¹, ?_⟩
  obtain ⟨t, rfl⟩ := exists_eq_diag_scalar_of_mem_AGH hc₁
  simp only [e, map_mul, map_inv, fst_diag, ha_def]
  rw [← map_inv, ← mul_assoc g, mul_scalar_comm t g, ← mul_assoc,
    ← mul_scalar_comm t (scalarGSpin d.QW c⁻¹)]
  simp only [mul_assoc]

/-- **Rigidity of the image of `Ω` in `GSpin(W)(F)` modulo scalars**: if `Ω_x` is stable under
`y ↦ diag(y_W)` and `g y_W g⁻¹ = c y'_W` with `y, y' ∈ Ω`, `g ∈ GSpin(W)(F)`, `c ∈ F^×`, then
`g x g⁻¹ ∈ F^× x`.  `diag g` conjugates `diag(z_W) ∈ Ω_x` into `A_G(F) · diag(z'_W)`, so the
rigidity clause of `Ω_x` (`IsDiagProductDomain.mem_centralizerModAG`) puts `diag g` in
`Z̃_G(diag x)`. -/
theorem exists_conj_eq_scalar_mul_of_mem_descentDomainH {Ωx : Set ↥d.G}
    (hP : ∀ y ∈ Ωx, d.diag (d.fst y) ∈ Ωx)
    (hrig : ∀ g : ↥d.G, ∀ a ∈ d.AG, ∀ y ∈ Ωx, ∀ z ∈ Ωx, g * y * g⁻¹ = a * z →
      g ∈ d.centralizerModAG (d.diag x))
    (g : ↥(GSpin d.QW)) {y y' : ↥d.H} (hy : y ∈ d.descentDomainH Ωx)
    (hy' : y' ∈ d.descentDomainH Ωx) (c : Fˣ)
    (e : g * d.fst (y : ↥d.G) * g⁻¹ = scalarGSpin d.QW c * d.fst (y' : ↥d.G)) :
    ∃ c' : Fˣ, g * x * g⁻¹ = scalarGSpin d.QW c' * x := by
  obtain ⟨c₁, hc₁, z, ⟨hz, -⟩, e₁⟩ := hy
  obtain ⟨c₂, hc₂, z', ⟨hz', -⟩, e₂⟩ := hy'
  obtain ⟨t₁, rfl⟩ := exists_eq_diag_scalar_of_mem_AGH hc₁
  obtain ⟨t₂, rfl⟩ := exists_eq_diag_scalar_of_mem_AGH hc₂
  rw [e₁, e₂, map_mul, map_mul, fst_diag, fst_diag] at e
  have e' : g * d.fst z * g⁻¹ = scalarGSpin d.QW (c * t₂ * t₁⁻¹) * d.fst z' := by
    have h1 : g * (scalarGSpin d.QW t₁ * d.fst z) * g⁻¹ =
        scalarGSpin d.QW t₁ * (g * d.fst z * g⁻¹) := by
      rw [← mul_assoc g, mul_scalar_comm t₁ g]; simp only [mul_assoc]
    rw [h1] at e
    have h2 : g * d.fst z * g⁻¹ = (scalarGSpin d.QW t₁)⁻¹ *
        (scalarGSpin d.QW c * (scalarGSpin d.QW t₂ * d.fst z')) := by
      rw [← e, inv_mul_cancel_left]
    rw [h2, ← mul_assoc, ← mul_assoc, ← map_inv, ← map_mul, ← map_mul,
      mul_comm t₁⁻¹ c, mul_assoc c, mul_comm t₁⁻¹ t₂, mul_assoc]
  have hd : d.diag g * d.diag (d.fst z) * (d.diag g)⁻¹ =
      d.diag (scalarGSpin d.QW (c * t₂ * t₁⁻¹)) * d.diag (d.fst z') := by
    rw [← map_inv, ← map_mul, ← map_mul, e', map_mul]
  have hw := hrig _ _ (diag_scalar_mem_AG _) _ (hP z hz) _ (hP z' hz') hd
  obtain ⟨ε₁, ε₂, -, -, hε⟩ := d.exists_sign_of_mem_centralizerModAG_diag hw
  refine ⟨ε₁, ?_⟩
  have := congrArg d.fst hε
  simp only [map_mul, map_inv, fst_diag] at this
  exact this

end Props

section ProductDomain

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- **`Ω` is invariant under right translation by `Z_N(x)(F)`**, for the product domains
`Ω_x = centProdSet Ω' Ω''`: for `y ∈ Ω` and `n ∈ H_x(F)` with `n_W = 1`, `y n ∈ Ω`
(`mul_mem_centProdSet_of_fst_eq_one`; the factor in `A_{G,H}(F)` is untouched). -/
theorem mul_mem_descentDomainH_centProdSet {N : Set ↥d.G}
    {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'')
    (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω')
    {y n : ↥d.H} (hy : y ∈ d.descentDomainH (d.centProdSet hx Ω' Ω'')) (hn : n ∈ d.HxSub x)
    (hn1 : d.fst (n : ↥d.G) = 1) : y * n ∈ d.descentDomainH (d.centProdSet hx Ω' Ω'') := by
  obtain ⟨c, hc, z, hz, e⟩ := hy
  have hnx : (n : ↥d.G) * d.diag x = d.diag x * n :=
    congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp hn)
  refine ⟨c, hc, z * n, ⟨mul_mem_centProdSet_of_fst_eq_one h hP hz n.property hnx hn1,
    d.H.mul_mem hz.right n.property⟩, ?_⟩
  rw [Subgroup.coe_mul, e, mul_assoc]

end ProductDomain

end GGPData

end GSpinGGP
