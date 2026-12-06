/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FixGerm
import GSpinGGP.GGP.FixMulTorus
import GSpinGGP.TraceFormula.Geometric

/-!
# The integrand of `m_{geom,s}` on a torus `μ(T') · S` near a semisimple `x`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `d' = d.restrictFix x hx`,
`μ = GSpin.map (fixIsoW x)`, `T'` a subgroup of `GSpin(W'_x)(F)` containing the scalars and
`S ≤ T_x`. For `b ∈ S` with `b ∈ Γ(G,H)`, `T_b = S`, `W'_b = W'_x`, and `a ∈ GSpin(W'_x)(F)`,
the torus of `μ(a) b` is `μ(T'_a) ⊔ S` (`torusOf_fixMap_mul_gen`), so the integrand of
`m_{geom,s}(θ)` on `μ(T') ⊔ S` at `μ(a) b` is `D^G(b)^{1/2} Δ(b)^{s−1/2}` times the integrand of
`m_{geom,s}(θ'_b)` on `T'` at `a`, `θ'_b = 1_{ω'} · θ(fixEmbed(·) · diag b)` (Thesis §6.5,
Lemma 6.5.4 and Prop 12.1.1; BP Astérisque 418, Lemma 11.1.1 and (11.2.11)).

* `eq_of_map_fixMap_sup_eq`: `μ(A) ⊔ S = μ(B) ⊔ S ⇒ A = B` for `A`, `B` containing the scalars.
* `gammaIntegrand_fixMap_mul_sup`: the pointwise identity of integrands, cut off by `diag' a ∈ ω'`.
* `integral_prod_gammaIntegrand_fixMap_mul_sup`: the same identity integrated over
  `T'(F)/A'(F) × S(F)/A(F)` with the product of the probability Haar measures, which is the
  probability Haar measure of `(μ(T') ⊔ S)(F)/A(F)` (`integral_torusQuot_fixMap_sup`).
* `integral_prod_eq_integral_torusIntegral`: for an integrable integrand, the iterated form
  `∫_{S/A} D^G(b)^{1/2} Δ(b)^{s−1/2} · torusIntegral ψ d' θ'_b T' s db`.
-/

noncomputable section

open CliffordAlgebra Filter Topology MeasureTheory

namespace GSpinGGP
namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Inj
variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **`μ(A) ⊔ S` determines `A`**, for `S ≤ T_x` and subgroups `A`, `B` of `GSpin(W'_x)(F)`
containing the scalars: `μ(a) = μ(b) s` with `b ∈ B`, `s ∈ S` puts `μ(b⁻¹ a)` in `T_x`, so `b⁻¹ a`
is a scalar (`exists_eq_scalarGSpin_of_fixMap_mem_torusOf`). -/
theorem eq_of_map_fixMap_sup_eq {A B : Subgroup ↥(GSpin (d.restrictFix x hx).QW)}
    (hA : ∀ c : Fˣ, scalarGSpin (d.restrictFix x hx).QW c ∈ A)
    (hB : ∀ c : Fˣ, scalarGSpin (d.restrictFix x hx).QW c ∈ B)
    {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x)
    (h : A.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S =
      B.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S) : A = B := by
  have key : ∀ {A B : Subgroup ↥(GSpin (d.restrictFix x hx).QW)},
      (∀ c : Fˣ, scalarGSpin (d.restrictFix x hx).QW c ∈ B) →
      A.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S =
        B.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S → A ≤ B := by
    intro A B hB h a ha
    have hmem : GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a ∈
        B.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S :=
      h ▸ Subgroup.mem_sup_left ⟨a, ha, rfl⟩
    obtain ⟨b, hb, s, hs, he⟩ := d.exists_fixMap_mul_eq_of_mem_sup hx B hS hmem
    have hs' : GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg (b⁻¹ * a) ∈ d.torusOf x := by
      rw [map_mul, map_inv, ← he, inv_mul_cancel_left]
      exact hS hs
    obtain ⟨c, hc⟩ := d.exists_eq_scalarGSpin_of_fixMap_mem_torusOf hx _ hs'
    have : a = b * scalarGSpin (d.restrictFix x hx).QW c := by rw [← hc, mul_inv_cancel_left]
    rw [this]
    exact B.mul_mem hb (hB c)
  exact le_antisymm (key hB h) (key hA h.symm)

end Inj

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

set_option quotPrecheck false in
local notation "μ" => GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg

open Classical in
/-- **The integrand on `μ(T') ⊔ S` at `μ(a) b`** (Thesis (6.5.9), (6.5.12), (6.5.13) and
Prop 12.1.1; BP Astérisque 418, Lemma 11.1.1 and (11.2.11)): for `T'` containing the scalars,
`S ≤ T_x`, `b ∈ S ∩ Γ(G,H)` with `T_b = S` and `W'_b = W'_x`, `ω'` clopen, and, when
`diag' a ∈ ω'`, `G_{diag(μ(a) b)} ⊆ G_x` and `D^G(diag(μ(a) b)) = D^{G'_x}(diag' a) D^G(diag b)`:
`1_{ω'}(diag' a) · I_{θ, μ(T') ⊔ S, s}(μ(a) b) = D^G(b)^{1/2} Δ(b)^{s−1/2} · I_{θ'_b, T', s}(a)`.
On `ω'`: `T_{μ(a) b} = μ(T'_a) ⊔ S` (`torusOf_fixMap_mul_gen`), `μ(a) b ∈ Γ(G,H) ↔ a ∈ Γ(G'_x,H'_x)`
(`isGammaElt_fixMap_mul_iff`) and `eq_of_map_fixMap_sup_eq` match the cut-offs of the two
integrands, and `gammaIntegrand_fixMap_mul` gives the values.  Off `ω'`, `θ'_b` vanishes near
`diag' a`, so its germs there vanish (`germ_eq_zero_of_eqOn_zero_of_mem`). -/
theorem gammaIntegrand_fixMap_mul_sup (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {θ : ↥d.G → ℂ} (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ)
    (ω' : Set ↥(d').G) (hω'o : IsOpen ω') (hω'c : IsClosed ω')
    {T' : Subgroup ↥(GSpin (d').QW)} (hT' : ∀ c : Fˣ, scalarGSpin (d').QW c ∈ T')
    {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x)
    (a : ↥(GSpin (d').QW)) {b : ↥(GSpin d.QW)} (hb : b ∈ S) (hfb : fixedSub b = fixedSub x)
    (hbΓ : d.IsGammaElt b) (hTb : d.torusOf b = S)
    (hdom : (d').diag a ∈ ω' →
      (∀ g : ↥d.G, g * d.diag (μ a * b) = d.diag (μ a * b) * g → g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.diag (μ a * b) : ↥d.G) : d.ambientˣ) =
        weylDisc (d').lie ((((d').diag a : ↥(d').G)) : (d').ambientˣ) *
          weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ))
    (s : ℝ) :
    (if (d').diag a ∈ ω' then gammaIntegrand ψ d θ (T'.map μ ⊔ S) s (μ a * b) else 0) =
      ((Real.sqrt (weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ)) *
          deltaGGP d b ^ (s - 1 / 2) : ℝ) : ℂ) *
        gammaIntegrand ψ (d') (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag b)) T' s a := by
  by_cases ha : (d').diag a ∈ ω'
  · rw [ite_eq_left ha]
    obtain ⟨hcent, hD⟩ := hdom ha
    have hcentW := d.commute_of_commute_diag hcent
    have hTy := d.torusOf_fixMap_mul_gen hx hxss a (hS hb) hfb hbΓ.1 hbΓ.2.1 hcentW
    have hΓ := d.isGammaElt_fixMap_mul_iff hx hxss a (hS hb) hfb hbΓ hcentW
    by_cases hc : (d').IsGammaElt a ∧ (d').torusOf a = T'
    · have hT : d.torusOf (μ a * b) = T'.map μ ⊔ S := by rw [hTy, hc.2, hTb]
      rw [← hT, ← hc.2]
      exact d.gammaIntegrand_fixMap_mul hx ψ hxss hθ ω' hω'o a ha hc.1 (hS hb) hfb hbΓ
        (hΓ.2 hc.1) hcent hD s
    · have h0 : gammaIntegrand ψ (d') (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag b))
          T' s a = 0 := by
        unfold gammaIntegrand; rw [ite_eq_right hc]
      rw [h0, mul_zero]
      unfold gammaIntegrand
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      refine hc ⟨hΓ.1 h1, d.eq_of_map_fixMap_sup_eq hx (fun c => (d').scalar_mem_torusOf a c) hT'
        hS ?_⟩
      rw [← hTb, ← hTy, h2, hTb]
  · rw [ite_eq_right ha]
    unfold gammaIntegrand
    split_ifs with hc
    · rw [germ_eq_zero_of_eqOn_zero_of_mem ψ (d') hω'c.isOpen_compl
        (fun g hg => Set.indicator_of_notMem hg.1 _) ha (isSS_diag_of_isSS (d') hc.1.1)]
      simp
    · simp

open Classical in
/-- **The integral over `T'(F)/A'(F) × S(F)/A(F)`** of the integrand of `m_{geom,s}(θ)` on
`μ(T') ⊔ S`, cut off by `diag' a ∈ ω'` and by `b ∈ U ∩ Γ(G,H)`, `T_b = S`: it equals the integral
of `D^G(b)^{1/2} Δ(b)^{s−1/2} · I_{θ'_b, T', s}(a)` (pointwise, `gammaIntegrand_fixMap_mul_sup`).
`U` is a set on whose part in `T_x` one has `W'_b = W'_x`, and the centralizer condition and the
factorization of `D^G` hold on `ω' × (U ∩ T_x)`.  The product measure is the probability Haar
measure of `(μ(T') ⊔ S)(F)/A(F)` (`integral_torusQuot_fixMap_sup`). -/
theorem integral_prod_gammaIntegrand_fixMap_mul_sup (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {θ : ↥d.G → ℂ} (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ)
    (ω' : Set ↥(d').G) (hω'o : IsOpen ω') (hω'c : IsClosed ω')
    (T' : Subgroup ↥(GSpin (d').QW)) (hT' : ∀ c : Fˣ, scalarGSpin (d').QW c ∈ T')
    (S : Subgroup ↥(GSpin d.QW)) (hS : S ≤ d.torusOf x)
    [CompactSpace ((d').TorusQuot T')] [CompactSpace (d.TorusQuot S)]
    (U : Set ↥(GSpin d.QW)) (hfU : ∀ b ∈ U, b ∈ d.torusOf x → fixedSub b = fixedSub x)
    (hdom : ∀ (a : ↥(GSpin (d').QW)) (b : ↥(GSpin d.QW)), b ∈ U → b ∈ d.torusOf x →
      (d').diag a ∈ ω' →
      (∀ g : ↥d.G, g * d.diag (μ a * b) = d.diag (μ a * b) * g → g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.diag (μ a * b) : ↥d.G) : d.ambientˣ) =
        weylDisc (d').lie ((((d').diag a : ↥(d').G)) : (d').ambientˣ) *
          weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ))
    (s : ℝ) :
    letI : MeasurableSpace ((d').TorusQuot T') := borel _
    letI : MeasurableSpace (d.TorusQuot S) := borel _
    haveI : BorelSpace ((d').TorusQuot T') := ⟨rfl⟩
    haveI : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
    ∫ pq : (d').TorusQuot T' × d.TorusQuot S,
      (if (d').diag (Quotient.out pq.fst : ↥T') ∈ ω' ∧
          ((Quotient.out pq.snd : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (Quotient.out pq.snd : ↥S) ∧ d.torusOf (Quotient.out pq.snd : ↥S) = S then
        gammaIntegrand ψ d θ (T'.map μ ⊔ S) s
          (μ (Quotient.out pq.fst : ↥T') * (Quotient.out pq.snd : ↥S))
        else 0)
      ∂((probHaar ((d').TorusQuot T')).prod (probHaar (d.TorusQuot S))) =
    ∫ pq : (d').TorusQuot T' × d.TorusQuot S,
      (if ((Quotient.out pq.snd : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (Quotient.out pq.snd : ↥S) ∧
          d.torusOf (Quotient.out pq.snd : ↥S) = S then
        ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out pq.snd : ↥S) : ↥d.G) : d.ambientˣ)) *
          deltaGGP d (Quotient.out pq.snd : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ) else 0) *
        gammaIntegrand ψ (d') (ω'.indicator fun g' =>
          θ (d.fixEmbed hx g' * d.diag (Quotient.out pq.snd : ↥S))) T' s (Quotient.out pq.fst : ↥T')
      ∂((probHaar ((d').TorusQuot T')).prod (probHaar (d.TorusQuot S))) := by
  have key : ∀ (a : ↥(GSpin (d').QW)) (b : ↥S),
      (if (d').diag a ∈ ω' ∧ (b : ↥(GSpin d.QW)) ∈ U ∧ d.IsGammaElt (b : ↥(GSpin d.QW)) ∧
          d.torusOf (b : ↥(GSpin d.QW)) = S then
        gammaIntegrand ψ d θ (T'.map μ ⊔ S) s (μ a * b) else 0) =
      (if (b : ↥(GSpin d.QW)) ∈ U ∧ d.IsGammaElt (b : ↥(GSpin d.QW)) ∧
          d.torusOf (b : ↥(GSpin d.QW)) = S then
        ((Real.sqrt (weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ)) *
          deltaGGP d b ^ (s - 1 / 2) : ℝ) : ℂ) else 0) *
        gammaIntegrand ψ (d') (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag b)) T' s a := by
    intro a b
    by_cases hb : (b : ↥(GSpin d.QW)) ∈ U ∧ d.IsGammaElt (b : ↥(GSpin d.QW)) ∧
        d.torusOf (b : ↥(GSpin d.QW)) = S
    · have hbT := hS b.prop
      have h := d.gammaIntegrand_fixMap_mul_sup hx ψ hxss hθ ω' hω'o hω'c hT' hS a b.prop
        (hfU _ hb.1 hbT) hb.2.1 hb.2.2 (hdom a b hb.1 hbT) s
      simp only [hb, and_true, ite_true]
      exact h
    · simp only [hb, and_false, ite_false, zero_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun pq => key _ _)

open Classical in
/-- **Iterated form** (Fubini): if the right-hand integrand of
`integral_prod_gammaIntegrand_fixMap_mul_sup` is integrable on `T'(F)/A'(F) × S(F)/A(F)`, its
integral is
`∫_{S/A} 1_{U, Γ, T_b = S}(b) D^G(b)^{1/2} Δ(b)^{s−1/2} · torusIntegral ψ d' θ'_b T' s db`. -/
theorem integral_prod_eq_integral_torusIntegral (ψ : NontrivialAddChar F) {θ : ↥d.G → ℂ}
    (ω' : Set ↥(d').G) (T' : Subgroup ↥(GSpin (d').QW)) (S : Subgroup ↥(GSpin d.QW))
    [CompactSpace ((d').TorusQuot T')] [CompactSpace (d.TorusQuot S)]
    (U : Set ↥(GSpin d.QW)) (s : ℝ) :
    letI : MeasurableSpace ((d').TorusQuot T') := borel _
    letI : MeasurableSpace (d.TorusQuot S) := borel _
    haveI : BorelSpace ((d').TorusQuot T') := ⟨rfl⟩
    haveI : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
    Integrable (fun pq : (d').TorusQuot T' × d.TorusQuot S =>
        (if ((Quotient.out pq.snd : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (Quotient.out pq.snd : ↥S) ∧
          d.torusOf (Quotient.out pq.snd : ↥S) = S then
        ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out pq.snd : ↥S) : ↥d.G) : d.ambientˣ)) *
          deltaGGP d (Quotient.out pq.snd : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ) else 0) *
        gammaIntegrand ψ (d') (ω'.indicator fun g' =>
          θ (d.fixEmbed hx g' * d.diag (Quotient.out pq.snd : ↥S)))
          T' s (Quotient.out pq.fst : ↥T'))
      ((probHaar ((d').TorusQuot T')).prod (probHaar (d.TorusQuot S))) →
    ∫ pq : (d').TorusQuot T' × d.TorusQuot S, (if ((Quotient.out pq.snd : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (Quotient.out pq.snd : ↥S) ∧ d.torusOf (Quotient.out pq.snd : ↥S) = S then
        ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out pq.snd : ↥S) : ↥d.G) : d.ambientˣ)) *
          deltaGGP d (Quotient.out pq.snd : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ) else 0) *
        gammaIntegrand ψ (d') (ω'.indicator fun g' =>
          θ (d.fixEmbed hx g' * d.diag (Quotient.out pq.snd : ↥S))) T' s (Quotient.out pq.fst : ↥T')
      ∂((probHaar ((d').TorusQuot T')).prod (probHaar (d.TorusQuot S))) =
    ∫ q : d.TorusQuot S, (if ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (Quotient.out q : ↥S) ∧ d.torusOf (Quotient.out q : ↥S) = S then
        ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S) : ↥d.G) : d.ambientˣ)) *
          deltaGGP d (Quotient.out q : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ) else 0) *
        torusIntegral ψ (d') (ω'.indicator fun g' =>
          θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S))) T' s
      ∂(probHaar (d.TorusQuot S)) := by
  let _ : MeasurableSpace ((d').TorusQuot T') := borel _
  have _ : BorelSpace ((d').TorusQuot T') := ⟨rfl⟩
  let _ : MeasurableSpace (d.TorusQuot S) := borel _
  have _ : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
  intro hint
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only
  rw [integral_const_mul]
  rfl

end GGPData
end GSpinGGP
