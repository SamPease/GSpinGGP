/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndSmooth

/-!
# Checks of the continuous induced space

The space `ParIndData.contSpace` of continuous induced functions (BP, Astérisque 418, §2.3, p. 45)
is in general strictly larger than the space `ParIndData.smoothSpace` of smooth ones, also over a
`p`-adic field, and right translation is not a smooth action on it.

* `ParIndData.strict_of_top`: for `P = G`, a non-smooth vector of `σ` gives a continuous induced
  function that is not smooth.
* `ParIndData.le_of_smooth`: smoothness of the translation action of an open subgroup on
  `contSpace` would force `contSpace ≤ smoothSpace`.
-/

open MeasureTheory Topology

namespace GSpinGGP.GGPData.ParIndData
variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F} (D : d.ParIndData)

/-- For `P = G`, a vector `v` of `σ` that is not smooth gives the continuous induced function
`g ↦ δ(g)^{1/2} σ(g) v`, which is not smooth: `contSpace` is strictly larger than `smoothSpace`. -/
theorem strict_of_top (hP : D.P = ⊤) {v : D.σ.H} (hv : v ∉ smoothVectors D.σ) :
    ∃ f ∈ D.contSpace, f ∉ D.smoothSpace := by
  have hmem : ∀ g : ↥d.G, g ∈ D.P := fun g => hP ▸ Subgroup.mem_top g
  let q : ↥d.G → ↥D.P := fun g => ⟨g, hmem g⟩
  have hq : Continuous q := continuous_id.subtype_mk _
  let f : ↥d.G → D.σ.H := fun g =>
    ((Real.sqrt (D.toIwasawaDecomp.delta (q g)) : ℝ) : ℂ) • D.σ.ρ (QuotientGroup.mk (q g)) v
  have hδc : Continuous fun g => D.toIwasawaDecomp.delta (q g) :=
    D.toIwasawaDecomp.continuous_delta.comp hq
  have hσ : Continuous fun g => D.σ.ρ (QuotientGroup.mk (q g)) v :=
    (D.σ.strongCont v).comp (continuous_quotient_mk'.comp hq)
  refine ⟨f, ⟨fun p g => ?_, (Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp hδc)).smul hσ⟩, fun hs => hv ?_⟩
  · let p' : ↥D.P := p
    have hpq : q ((p : ↥d.G) * g) = p' * q g := rfl
    have hδ := D.toIwasawaDecomp.delta_mul p' (q g)
    have hδ0 : 0 ≤ D.toIwasawaDecomp.delta p' := (D.toIwasawaDecomp.delta_pos p').le
    have hs := (congrArg Real.sqrt hδ).trans (Real.sqrt_mul hδ0 _)
    have hr : D.σ.ρ (QuotientGroup.mk (p' * q g)) v =
        D.σ.ρ (QuotientGroup.mk p') (D.σ.ρ (QuotientGroup.mk (q g)) v) := by
      rw [QuotientGroup.mk_mul, map_mul]; rfl
    refine (congrArg₂ (fun (a : ℝ) w => (a : ℂ) • w) hs hr).trans ?_
    change _ = _ • D.σ.ρ (QuotientGroup.mk p') (_ • _)
    rw [map_smul, smul_smul, Complex.ofReal_mul]
  · obtain ⟨-, K', hK', i⟩ := hs
    obtain ⟨K₁, h1, h1o, h1c⟩ : ∃ K₁ : Subgroup ↥D.P, K₁ ≤ K'.subgroupOf D.P ∧
        IsOpen (K₁ : Set ↥D.P) ∧ IsCompact (K₁ : Set ↥D.P) := by
      have : T2Space ↥d.G := subgroup_t2Space F d.ambient d.G
      have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
      obtain ⟨K, ho, hc, hs⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥(d.whittB D.FW D.FV))
        (K'.subgroupOf D.P : Set ↥D.P)
        ((hK'.preimage continuous_subtypeVal).mem_nhds (Subgroup.one_mem (K'.subgroupOf D.P)))
      exact ⟨K, hs, ho, hc⟩
    refine (mem_smoothVectors_iff D.σ).2 ⟨K₁.map (QuotientGroup.mk' _), ?_, ?_⟩
    · rw [Subgroup.coe_map]; exact QuotientGroup.isOpenMap_coe _ h1o
    · rintro _ ⟨k, hk, rfl⟩
      have hd : ∀ x ∈ K₁, D.toIwasawaDecomp.delta x = 1 := fun x hx => by
        have := TauCeti.modularCharacter_eq_one_of_mem_of_isCompact h1c hx
        unfold IwasawaDecomp.delta
        exact (congrArg (fun x : NNReal => (x : ℝ)) this).trans NNReal.coe_one
      have e := i 1 (k : ↥d.G) (h1 hk)
      have a1 : q (1 * (k : ↥d.G)) = k := Subtype.ext (one_mul _)
      have a2 : q 1 = 1 := rfl
      simp only [f, a1, a2, hd k hk, hd 1 (Subgroup.one_mem _), Real.sqrt_one, Complex.ofReal_one,
        one_smul] at e
      have e1 : D.σ.ρ (QuotientGroup.mk (1 : ↥D.P)) v = v := by
        rw [QuotientGroup.mk_one, map_one]; rfl
      exact e.trans e1

/-- If right translation by an open `K₀` were a smooth action on `contSpace`, every continuous
induced function would be smooth.  So that action is not smooth whenever `strict_of_top` applies,
and `smoothTransRep` is stated on `smoothSubmodule`. -/
theorem le_of_smooth {K₀ : Subgroup ↥d.G} (hK₀ : IsOpen (K₀ : Set ↥d.G))
    (h : ∀ f : D.Pre, IsOpen {k : ↥K₀ | D.rightTransLin k f = f}) :
    D.contSpace ≤ D.smoothSpace := by
  intro f hf
  let fP : D.Pre := (⟨f, hf⟩ : ↥D.contSpace)
  refine ⟨hf.1, Subgroup.closure (Subtype.val '' {k : ↥K₀ | D.rightTransLin k fP = fP}), ?_, ?_⟩
  · refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      ((hK₀.isOpenMap_subtypeVal _ (h fP)).mem_nhds ⟨1, D.rightTransLin_one fP, rfl⟩)
      Subgroup.subset_closure)
  · intro g k hk
    induction hk using Subgroup.closure_induction generalizing g with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact congrFun (congrArg D.toFun hy) g
    | one => rw [mul_one]
    | mul x y _ _ hx hy => rw [← mul_assoc, hy, hx]
    | inv x _ hx => have := hx (g * x⁻¹); rw [inv_mul_cancel_right] at this; exact this.symm
end GSpinGGP.GGPData.ParIndData
