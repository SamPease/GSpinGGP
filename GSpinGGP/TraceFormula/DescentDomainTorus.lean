/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentDomain
import GSpinGGP.GGP.SemisimpleNbhd
import GSpinGGP.GGP.TorusCount

/-!
# The descent domain on `T_x`

Properties of the domain `U` of `exists_isClosed_centralizerDomain` on `U ∩ T_x`, for the
semisimple descent of Thesis Prop 12.1.1(i) (BP Astérisque 418, §11.2, pp. 240–243).

* `fixedSub_conj_eq_of_fixedSub_eq`: `W'_a = W'_b ⇒ W'_{g a g⁻¹} = W'_{g b g⁻¹}`.
* `exists_isClosed_centralizerDomain_torusOf`: the domain can be chosen so that moreover
  `W'_u = W'_x` and `Δ(u) = Δ(x)` for every `u ∈ U ∩ T_x`, and `U ∩ T_x` is open in `T_x`.
-/

noncomputable section

open Filter Topology

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F)

/-- `W'_a = W'_b ⇒ W'_{g a g⁻¹} = W'_{g b g⁻¹}`: `v ∈ W'_{g a g⁻¹} ↔ P(g)⁻¹ v ∈ W'_a`. -/
theorem fixedSub_conj_eq_of_fixedSub_eq {a b : ↥(GSpin d.QW)} (g : ↥(GSpin d.QW))
    (h : fixedSub a = fixedSub b) : fixedSub (g * a * g⁻¹) = fixedSub (g * b * g⁻¹) := by
  have hP : ∀ (p q : ↥(GSpin d.QW)) v, specP d.QW (p * q) v = specP d.QW p (specP d.QW q v) :=
    fun p q v => by rw [map_mul]; rfl
  have hgg : ∀ v, specP d.QW g (specP d.QW g⁻¹ v) = v := fun v => by
    rw [← hP, mul_inv_cancel, map_one]; rfl
  have hgg' : ∀ v, specP d.QW g⁻¹ (specP d.QW g v) = v := fun v => by
    rw [← hP, inv_mul_cancel, map_one]; rfl
  have key : ∀ c : ↥(GSpin d.QW), ∀ v,
      v ∈ fixedSub (g * c * g⁻¹) ↔ specP d.QW g⁻¹ v ∈ fixedSub c := fun c v => by
    rw [_root_.GSpinGGP.mem_fixedSub_iff, _root_.GSpinGGP.mem_fixedSub_iff]
    change specP d.QW (g * c * g⁻¹) v = v ↔
      specP d.QW c (specP d.QW g⁻¹ v) = specP d.QW g⁻¹ v
    rw [hP, hP]
    constructor
    · intro hv
      calc specP d.QW c (specP d.QW g⁻¹ v)
          = specP d.QW g⁻¹ (specP d.QW g (specP d.QW c (specP d.QW g⁻¹ v))) := (hgg' _).symm
        _ = specP d.QW g⁻¹ v := by rw [hv]
    · intro hv
      rw [hv, hgg]
  ext v
  rw [key, key, h]

variable [IsUltrametricDist F]

/-- **The descent domain on `T_x`.** For `x` semisimple and `W` not a hyperbolic plane, the domain
of `exists_isClosed_centralizerDomain` can be chosen so that in addition `W'_u = W'_x` and
`Δ(u) = Δ(x)` for all `u ∈ U ∩ T_x`, and `U ∩ T_x` is open in `T_x`.  Write `u = h k h⁻¹ c` with
`h, k ∈ Z(x)`, `k` near `x`, `c` a scalar; then `k = h⁻¹ (u c⁻¹) h ∈ h⁻¹ T_x h = T_x`
(`conj_mem_torusOf_conj`), so `W'_k = W'_x` and `Δ(k) = Δ(x)` (`exists_nhds_fixedSub_eq`,
`exists_nhds_deltaGGP_eq`), and both are invariant under conjugation and scalars.  `T_x ⊆ Z(x)`,
so openness in `Z(x)` restricts to `T_x`. -/
theorem exists_isClosed_centralizerDomain_torusOf {x : ↥(GSpin d.QW)}
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hW : ¬ IsHypPlane d.QW) {N : Set ↥(GSpin d.QW)} (hN : N ∈ 𝓝 x) :
    ∃ U : Set ↥(GSpin d.QW), x ∈ U ∧ IsClosed U ∧
      IsOpen (Subtype.val ⁻¹' U : Set ↥(Subgroup.centralizer {x})) ∧
      IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)) ∧
      (∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U) ∧
      (∀ g : ↥(GSpin d.QW), (g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)) →
        ∀ u ∈ U, g * u * g⁻¹ ∈ U) ∧
      (∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x ∧ deltaGGP d u = deltaGGP d x) ∧
      ∀ u ∈ U, ∃ (h k : ↥(GSpin d.QW)) (c : Fˣ), h * x = x * h ∧ k ∈ N ∧ k * x = x * k ∧
        (u ∈ d.torusOf x → k ∈ d.torusOf x) ∧ u = h * k * h⁻¹ * scalarGSpin d.QW c := by
  obtain ⟨N₁, hN₁, hfix⟩ := d.exists_nhds_fixedSub_eq hss
  obtain ⟨N₂, hN₂, hdel⟩ := d.exists_nhds_deltaGGP_eq hss
  obtain ⟨U, hxU, hcl, hop, hsc, hW1, hred⟩ :=
    d.exists_isClosed_centralizerDomain hss hW (inter_mem hN (inter_mem hN₁ hN₂))
  -- `k ∈ T_x` when `u ∈ T_x`
  have hkT : ∀ (u h k : ↥(GSpin d.QW)) (c : Fˣ), h * x = x * h → u ∈ d.torusOf x →
      u = h * k * h⁻¹ * scalarGSpin d.QW c → k ∈ d.torusOf x := by
    intro u h k c hh hu hu'
    have hhx : h⁻¹ * x * h⁻¹⁻¹ = x := by
      rw [inv_inv, mul_assoc, ← hh, ← mul_assoc, inv_mul_cancel, one_mul]
    have h1 : h⁻¹ * u * h⁻¹⁻¹ ∈ d.torusOf x := hhx ▸ d.conj_mem_torusOf_conj h⁻¹ hu
    have hk : k = h⁻¹ * u * h⁻¹⁻¹ * (scalarGSpin d.QW c)⁻¹ := by
      rw [hu', inv_inv]
      have := (scalarGSpin_commute d.QW c h).eq
      calc k = h⁻¹ * (h * k * h⁻¹ * scalarGSpin d.QW c) * h * (scalarGSpin d.QW c)⁻¹ := by
            rw [show h⁻¹ * (h * k * h⁻¹ * scalarGSpin d.QW c) * h =
              k * (h⁻¹ * (scalarGSpin d.QW c * h)) by group, this]
            group
        _ = _ := rfl
    rw [hk]
    exact mul_mem h1 (inv_mem (d.scalar_mem_torusOf' x c))
  refine ⟨U, hxU, hcl, hop, ?_, hsc, hW1, ?_, ?_⟩
  · exact hop.preimage (Continuous.subtype_mk continuous_subtypeVal fun t => t.2.1)
  · intro u hu huT
    obtain ⟨h, k, c, hh, hkN, -, hu'⟩ := hred u hu
    have hk := hkT u h k c hh huT hu'
    have hhx : h * x * h⁻¹ = x := by rw [hh, mul_assoc, mul_inv_cancel, mul_one]
    have hsw : u = scalarGSpin d.QW c * (h * k * h⁻¹) := by
      rw [hu']; exact ((scalarGSpin_commute d.QW c _).eq).symm
    constructor
    · rw [hsw, fixedSub_scalar_mul,
        d.fixedSub_conj_eq_of_fixedSub_eq h (hfix k hkN.2.1 hk), hhx]
    · rw [hsw, deltaGGP_scalar_mul, deltaGGP_conj, hdel k hkN.2.2 hk]
  · intro u hu
    obtain ⟨h, k, c, hh, hkN, hkx, hu'⟩ := hred u hu
    exact ⟨h, k, c, hh, hkN.1, hkx, fun huT => hkT u h k c hh huT hu', hu'⟩

end GGPData

end GSpinGGP
