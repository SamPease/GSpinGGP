/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FixGerm
import GSpinGGP.GGP.FixMulTorus
import GSpinGGP.TraceFormula.Geometric
import GSpinGGP.TraceFormula.MGeom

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
* `cutoff_of_fixMap_mul_eq`, `integral_torusQuot_gammaIntegrand_fixMap_mul_sup`,
  `integral_torusQuot_gammaIntegrand_fixMap_mul_sup_eq`: the integral over `(μ(T') ⊔ S)(F)/A(F)`
  of the integrand cut off to the descent domain, for `θ ∈ QC(G, χ)`.
* `integrable_prod_gammaIntegrand_fixMap_mul_sup`,
  `integral_torusQuot_gammaIntegrand_fixMap_mul_sup_eq_torusIntegral`: for `s > 0`, the product-side
  integrand is integrable (by transporting `isTorusIntegrable_of_mem_QC` along the quotient
  isomorphism and cutting off to an open product set), giving the iterated integral identity without
  an `Integrable` hypothesis.
* `isGammaElt_and_torusOf_eq_of_isGammaElt_fixMap_mul_sup`,
  `gammaIntegrand_fixMap_mul_sup_eq_zero_of_not`, `ite_cutoff_gammaIntegrand_fixMap_mul_sup_eq`,
  `integral_torusQuot_domain_gammaIntegrand_fixMap_mul_sup_eq_torusIntegral`,
  `integral_torusQuot_descentDomain_gammaIntegrand_fixMap_mul_sup_eq_torusIntegral`: the `d`-side
  integrand on `μ(T') ⊔ S` vanishes off `{b ∈ Γ(G,H), T_b = S}`, removing that condition from the
  `d`-side cut-off.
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

/-- **The descent domain in `μ(T') · S` is well defined modulo the scalars**: if
`μ(a) b = μ(a₁) b₁` with `a₁ ∈ T'`, `b, b₁ ∈ S ≤ T_x`, `diag' a₁ ∈ ω'`, `b₁ ∈ U ∩ Γ(G,H)`,
`T_{b₁} = S`, then the same holds for `(a, b)`, provided `ω'` and `U` are stable under the scalars:
`(a, b) = (a₁ c, c⁻¹ b₁)` for a scalar `c` (`exists_eq_scalarGSpin_of_fixMap_mem_torusOf`). -/
theorem cutoff_of_fixMap_mul_eq (ω' : Set ↥(d').G)
    (hω' : ∀ (c : Fˣ) (g : ↥(d').G), g ∈ ω' → g * (d').diag (scalarGSpin (d').QW c) ∈ ω')
    {T' : Subgroup ↥(GSpin (d').QW)} {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x)
    (U : Set ↥(GSpin d.QW)) (hU : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    {a : ↥(GSpin (d').QW)} {b : ↥(GSpin d.QW)} :
    (∃ a₁ ∈ T', ∃ b₁ ∈ S, μ a₁ * b₁ = μ a * b ∧ (d').diag a₁ ∈ ω' ∧ b₁ ∈ U ∧
        d.IsGammaElt b₁ ∧ d.torusOf b₁ = S) → b ∈ S →
      (d').diag a ∈ ω' ∧ b ∈ U ∧ d.IsGammaElt b ∧ d.torusOf b = S := by
  rintro ⟨a₁, -, b₁, hb₁, he, ha₁, hb₁U, hb₁Γ, hb₁T⟩ hb
  have hmem : μ (a₁⁻¹ * a) ∈ d.torusOf x := by
    have : μ (a₁⁻¹ * a) = b₁ * b⁻¹ := by
      rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, he, mul_inv_cancel_right]
    rw [this]
    exact hS (S.mul_mem hb₁ (S.inv_mem hb))
  obtain ⟨c, hc⟩ := d.exists_eq_scalarGSpin_of_fixMap_mem_torusOf hx _ hmem
  have ha : a = a₁ * scalarGSpin (d').QW c := by rw [← hc, mul_inv_cancel_left]
  have hbb : b = scalarGSpin d.QW c⁻¹ * b₁ := by
    have h2 : μ a = μ a₁ * scalarGSpin d.QW c := by rw [ha, map_mul, map_scalarGSpin]
    rw [h2, mul_assoc] at he
    have := mul_left_cancel he
    rw [this, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hbb' : b = b₁ * scalarGSpin d.QW c⁻¹ := by
    rw [hbb]; exact (scalarGSpin_commute d.QW c⁻¹ b₁).eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ha, map_mul]; exact hω' c _ ha₁
  · rw [hbb']; exact hU _ hb₁U _
  · rw [hbb, isGammaElt_scalar_mul_iff]; exact hb₁Γ
  · rw [hbb, torusOf_scalar_mul]; exact hb₁T

open Classical in
/-- **The integral over `(μ(T') ⊔ S)(F)/A(F)` of the integrand of `m_{geom,s}(θ)` cut off to the
descent domain** `{μ(a) b : a ∈ T', diag' a ∈ ω', b ∈ S ∩ U ∩ Γ(G,H), T_b = S}` is the integral
over `T'(F)/A'(F) × S(F)/A(F)` of the cut-off integrand at `μ(a) b`, for `θ ∈ QC(G, χ)`, `S`
containing the scalars and `ω'`, `U` stable under them (`integral_torusQuot_fixMap_sup`;
the cut-off is well defined by `cutoff_of_fixMap_mul_eq`, the integrand is scalar-invariant by
`gammaIntegrand_scalar_mul_of_mem_QC`). -/
theorem integral_torusQuot_gammaIntegrand_fixMap_mul_sup (ψ : NontrivialAddChar F)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) (ω' : Set ↥(d').G)
    (hω' : ∀ (c : Fˣ) (g : ↥(d').G), g ∈ ω' → g * (d').diag (scalarGSpin (d').QW c) ∈ ω')
    (T' : Subgroup ↥(GSpin (d').QW)) (S : Subgroup ↥(GSpin d.QW)) (hS : S ≤ d.torusOf x)
    (hSsc : ∀ c : Fˣ, scalarGSpin d.QW c ∈ S)
    [CompactSpace ((d').TorusQuot T')] [CompactSpace (d.TorusQuot S)]
    (U : Set ↥(GSpin d.QW)) (hU : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U) (s : ℝ) :
    letI : MeasurableSpace ((d').TorusQuot T') := borel _
    letI : MeasurableSpace (d.TorusQuot S) := borel _
    letI : MeasurableSpace (d.TorusQuot (T'.map μ ⊔ S)) := borel _
    haveI : BorelSpace ((d').TorusQuot T') := ⟨rfl⟩
    haveI : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
    haveI : BorelSpace (d.TorusQuot (T'.map μ ⊔ S)) := ⟨rfl⟩
    ∫ q : d.TorusQuot (T'.map μ ⊔ S),
      (if ∃ a ∈ T', ∃ b ∈ S, μ a * b = ((Quotient.out q : ↥(T'.map μ ⊔ S)) : ↥(GSpin d.QW)) ∧
          (d').diag a ∈ ω' ∧ b ∈ U ∧ d.IsGammaElt b ∧ d.torusOf b = S then
        gammaIntegrand ψ d θ (T'.map μ ⊔ S) s (Quotient.out q : ↥(T'.map μ ⊔ S)) else 0)
      ∂(probHaar (d.TorusQuot (T'.map μ ⊔ S))) =
    ∫ pq : (d').TorusQuot T' × d.TorusQuot S,
      (if (d').diag (Quotient.out pq.fst : ↥T') ∈ ω' ∧
          ((Quotient.out pq.snd : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (Quotient.out pq.snd : ↥S) ∧ d.torusOf (Quotient.out pq.snd : ↥S) = S then
        gammaIntegrand ψ d θ (T'.map μ ⊔ S) s
          (μ (Quotient.out pq.fst : ↥T') * (Quotient.out pq.snd : ↥S))
        else 0)
      ∂((probHaar ((d').TorusQuot T')).prod (probHaar (d.TorusQuot S))) := by
  set f : ↥(GSpin d.QW) → ℂ := fun y =>
    if ∃ a ∈ T', ∃ b ∈ S, μ a * b = y ∧ (d').diag a ∈ ω' ∧ b ∈ U ∧ d.IsGammaElt b ∧
      d.torusOf b = S then gammaIntegrand ψ d θ (T'.map μ ⊔ S) s y else 0 with hf
  have hdom : ∀ (y : ↥(GSpin d.QW)) (c : Fˣ),
      (∃ a ∈ T', ∃ b ∈ S, μ a * b = y * scalarGSpin d.QW c ∧ (d').diag a ∈ ω' ∧ b ∈ U ∧
        d.IsGammaElt b ∧ d.torusOf b = S) →
      (∃ a ∈ T', ∃ b ∈ S, μ a * b = y ∧ (d').diag a ∈ ω' ∧ b ∈ U ∧
        d.IsGammaElt b ∧ d.torusOf b = S) := by
    rintro y c ⟨a, ha, b, hb, he, haω, hbU, hbΓ, hbT⟩
    refine ⟨a, ha, b * scalarGSpin d.QW c⁻¹, S.mul_mem hb (hSsc _), ?_, haω, hU _ hbU _, ?_, ?_⟩
    · rw [← mul_assoc, he, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    · rw [← (scalarGSpin_commute d.QW c⁻¹ b).eq, isGammaElt_scalar_mul_iff]; exact hbΓ
    · rw [← (scalarGSpin_commute d.QW c⁻¹ b).eq, torusOf_scalar_mul]; exact hbT
  have hinv : ∀ (g : ↥(GSpin d.QW)) (c : Fˣ), f (g * scalarGSpin d.QW c) = f g := by
    intro g c
    have hiff : (∃ a ∈ T', ∃ b ∈ S, μ a * b = g * scalarGSpin d.QW c ∧ (d').diag a ∈ ω' ∧
        b ∈ U ∧ d.IsGammaElt b ∧ d.torusOf b = S) ↔
        (∃ a ∈ T', ∃ b ∈ S, μ a * b = g ∧ (d').diag a ∈ ω' ∧ b ∈ U ∧
          d.IsGammaElt b ∧ d.torusOf b = S) := by
      refine ⟨hdom g c, fun h => hdom _ c⁻¹ ?_⟩
      rwa [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    simp only [hf, hiff]
    rw [← (scalarGSpin_commute d.QW c g).eq,
      gammaIntegrand_scalar_mul_of_mem_QC ψ d hθ]
  rw [d.integral_torusQuot_fixMap_sup hx T' hS f hinv]
  have key : ∀ (a : ↥T') (b : ↥S), f (μ a * b) =
      (if (d').diag (a : ↥(GSpin (d').QW)) ∈ ω' ∧ (b : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (b : ↥(GSpin d.QW)) ∧ d.torusOf (b : ↥(GSpin d.QW)) = S then
        gammaIntegrand ψ d θ (T'.map μ ⊔ S) s (μ a * b) else 0) := by
    intro a b
    simp only [hf]
    congr 1
    exact propext ⟨fun h => d.cutoff_of_fixMap_mul_eq hx ω' hω' hS U hU h b.prop,
      fun h => ⟨a, a.prop, b, b.prop, rfl, h⟩⟩
  exact integral_congr_ae (Filter.Eventually.of_forall fun pq => key _ _)

open Classical in
/-- **The torus integral near `x` as an integral of descended integrands** (Thesis §6.5,
Lemma 6.5.4, and Prop 12.1.1; BP Astérisque 418, Lemma 11.1.1 and (11.2.11)):
`∫_{(μ(T') ⊔ S)/A} 1_{dom} I_{θ, μ(T') ⊔ S, s} =
  ∫_{T'/A' × S/A} 1_{U, Γ, T_b = S}(b) D^G(b)^{1/2} Δ(b)^{s−1/2} I_{θ'_b, T', s}(a)`,
`θ'_b = 1_{ω'} θ(fixEmbed(·) · diag b)`, under the hypotheses of
`integral_torusQuot_gammaIntegrand_fixMap_mul_sup` and
`integral_prod_gammaIntegrand_fixMap_mul_sup`. With integrability,
`integral_prod_eq_integral_torusIntegral` gives the iterated form. -/
theorem integral_torusQuot_gammaIntegrand_fixMap_mul_sup_eq (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) (ω' : Set ↥(d').G)
    (hω'o : IsOpen ω') (hω'c : IsClosed ω')
    (hω' : ∀ (c : Fˣ) (g : ↥(d').G), g ∈ ω' → g * (d').diag (scalarGSpin (d').QW c) ∈ ω')
    (T' : Subgroup ↥(GSpin (d').QW)) (hT' : ∀ c : Fˣ, scalarGSpin (d').QW c ∈ T')
    (S : Subgroup ↥(GSpin d.QW)) (hS : S ≤ d.torusOf x)
    (hSsc : ∀ c : Fˣ, scalarGSpin d.QW c ∈ S)
    [CompactSpace ((d').TorusQuot T')] [CompactSpace (d.TorusQuot S)]
    (U : Set ↥(GSpin d.QW)) (hU : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    (hfU : ∀ b ∈ U, b ∈ d.torusOf x → fixedSub b = fixedSub x)
    (hdomU : ∀ (a : ↥(GSpin (d').QW)) (b : ↥(GSpin d.QW)), b ∈ U → b ∈ d.torusOf x →
      (d').diag a ∈ ω' →
      (∀ g : ↥d.G, g * d.diag (μ a * b) = d.diag (μ a * b) * g → g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.diag (μ a * b) : ↥d.G) : d.ambientˣ) =
        weylDisc (d').lie ((((d').diag a : ↥(d').G)) : (d').ambientˣ) *
          weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ))
    (s : ℝ) :
    letI : MeasurableSpace ((d').TorusQuot T') := borel _
    letI : MeasurableSpace (d.TorusQuot S) := borel _
    letI : MeasurableSpace (d.TorusQuot (T'.map μ ⊔ S)) := borel _
    haveI : BorelSpace ((d').TorusQuot T') := ⟨rfl⟩
    haveI : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
    haveI : BorelSpace (d.TorusQuot (T'.map μ ⊔ S)) := ⟨rfl⟩
    ∫ q : d.TorusQuot (T'.map μ ⊔ S),
      (if ∃ a ∈ T', ∃ b ∈ S, μ a * b = ((Quotient.out q : ↥(T'.map μ ⊔ S)) : ↥(GSpin d.QW)) ∧
          (d').diag a ∈ ω' ∧ b ∈ U ∧ d.IsGammaElt b ∧ d.torusOf b = S then
        gammaIntegrand ψ d θ (T'.map μ ⊔ S) s (Quotient.out q : ↥(T'.map μ ⊔ S)) else 0)
      ∂(probHaar (d.TorusQuot (T'.map μ ⊔ S))) =
    ∫ pq : (d').TorusQuot T' × d.TorusQuot S,
      (if ((Quotient.out pq.snd : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (Quotient.out pq.snd : ↥S) ∧ d.torusOf (Quotient.out pq.snd : ↥S) = S then
        ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out pq.snd : ↥S) : ↥d.G) : d.ambientˣ)) *
          deltaGGP d (Quotient.out pq.snd : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ) else 0) *
        gammaIntegrand ψ (d') (ω'.indicator fun g' =>
          θ (d.fixEmbed hx g' * d.diag (Quotient.out pq.snd : ↥S)))
          T' s (Quotient.out pq.fst : ↥T')
      ∂((probHaar ((d').TorusQuot T')).prod (probHaar (d.TorusQuot S))) := by
  rw [d.integral_torusQuot_gammaIntegrand_fixMap_mul_sup hx ψ hθ ω' hω' T' S hS hSsc U hU s]
  exact d.integral_prod_gammaIntegrand_fixMap_mul_sup hx ψ hxss (hθ.1 ψ) ω' hω'o hω'c T' hT' S hS
    U hfU hdomU s

open Classical in
/-- **Integrability of the product-side integrand** for `s > 0` (Thesis Prop 12.1.1(i), (12.1.2)
and §6.5): the right-hand integrand of `integral_prod_gammaIntegrand_fixMap_mul_sup` is integrable
on `T'(F)/A'(F) × S(F)/A(F)` with the product of the probability Haar measures.  Pointwise it
equals the cut-off `d`-side integrand on `μ(T') ⊔ S`, which is the indicator of an open product
set (`ω'` open and scalar-stable; `U ∩ S` open in `S` from `hUoT`; `S_♮` open in `S` by
`isOpen_torusNat`) times the transport of the integrable integrand on `(μ(T') ⊔ S)(F)/A(F)`
(`isTorusIntegrable_of_mem_QC`, `integrable_torusQuot_fixMap_sup_iff`). -/
theorem integrable_prod_gammaIntegrand_fixMap_mul_sup (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) (ω' : Set ↥(d').G)
    (hω'o : IsOpen ω') (hω'c : IsClosed ω')
    (hω' : ∀ (c : Fˣ) (g : ↥(d').G), g ∈ ω' → g * (d').diag (scalarGSpin (d').QW c) ∈ ω')
    (T' : Subgroup ↥(GSpin (d').QW)) (hT' : ∀ c : Fˣ, scalarGSpin (d').QW c ∈ T')
    (S : Subgroup ↥(GSpin d.QW)) (hS : S ≤ d.torusOf x)
    [CompactSpace ((d').TorusQuot T')] [CompactSpace (d.TorusQuot S)]
    (U : Set ↥(GSpin d.QW)) (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    (hU : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    (hfU : ∀ b ∈ U, b ∈ d.torusOf x → fixedSub b = fixedSub x)
    (hdomU : ∀ (a : ↥(GSpin (d').QW)) (b : ↥(GSpin d.QW)), b ∈ U → b ∈ d.torusOf x →
      (d').diag a ∈ ω' →
      (∀ g : ↥d.G, g * d.diag (μ a * b) = d.diag (μ a * b) * g → g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.diag (μ a * b) : ↥d.G) : d.ambientˣ) =
        weylDisc (d').lie ((((d').diag a : ↥(d').G)) : (d').ambientˣ) *
          weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ))
    {s : ℝ} (hs : 0 < s) :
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
      ((probHaar ((d').TorusQuot T')).prod (probHaar (d.TorusQuot S))) := by
  let _ : MeasurableSpace ((d').TorusQuot T') := borel _
  have _ : BorelSpace ((d').TorusQuot T') := ⟨rfl⟩
  let _ : MeasurableSpace (d.TorusQuot S) := borel _
  have _ : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
  let _ : MeasurableSpace (d.TorusQuot (T'.map μ ⊔ S)) := borel _
  have _ : BorelSpace (d.TorusQuot (T'.map μ ⊔ S)) := ⟨rfl⟩
  have hintT : Integrable (fun q : d.TorusQuot (T'.map μ ⊔ S) =>
      gammaIntegrand ψ d θ (T'.map μ ⊔ S) s (Quotient.out q : ↥(T'.map μ ⊔ S)))
      (probHaar (d.TorusQuot (T'.map μ ⊔ S))) :=
    isTorusIntegrable_of_mem_QC ψ d hθ (T'.map μ ⊔ S) hs
  have hinv : ∀ (g : ↥(GSpin d.QW)) (c : Fˣ),
      gammaIntegrand ψ d θ (T'.map μ ⊔ S) s (g * scalarGSpin d.QW c) =
        gammaIntegrand ψ d θ (T'.map μ ⊔ S) s g := fun g c => by
    rw [← (scalarGSpin_commute d.QW c g).eq, gammaIntegrand_scalar_mul_of_mem_QC ψ d hθ]
  have hintP := (d.integrable_torusQuot_fixMap_sup_iff hx T' hS
    (gammaIntegrand ψ d θ (T'.map μ ⊔ S) s) hinv).mp hintT
  set D₁ : Set ((d').TorusQuot T') := {p | (d').diag (Quotient.out p : ↥T') ∈ ω'}
  set D₂ : Set (d.TorusQuot S) := {q | ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
    d.IsGammaElt (Quotient.out q : ↥S) ∧ d.torusOf (Quotient.out q : ↥S) = S}
  have hD₁ : IsOpen D₁ := by
    rw [← (QuotientGroup.isQuotientMap_mk ((d').scalarsIn T')).isOpen_preimage]
    have hpre : (QuotientGroup.mk : ↥T' → (d').TorusQuot T') ⁻¹' D₁ =
        {a : ↥T' | (d').diag (a : ↥(GSpin (d').QW)) ∈ ω'} := by
      ext a
      obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((d').scalarsIn T') a
      obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp n.property
      change (d').diag (Quotient.out (QuotientGroup.mk a : (d').TorusQuot T') : ↥T') ∈ ω' ↔ _
      rw [hn, Subgroup.coe_mul, ← hc, map_mul]
      refine ⟨fun h => ?_, fun h => hω' c _ h⟩
      have h' := hω' c⁻¹ _ h
      rwa [mul_assoc, ← map_mul ((d').diag), ← map_mul (scalarGSpin _), mul_inv_cancel,
        map_one, map_one, mul_one] at h'
    rw [hpre]
    exact hω'o.preimage ((continuous_diag (d')).comp continuous_subtypeVal)
  have hD₂ : IsOpen D₂ := by
    rw [← (QuotientGroup.isQuotientMap_mk (d.scalarsIn S)).isOpen_preimage]
    have hpre : (QuotientGroup.mk : ↥S → d.TorusQuot S) ⁻¹' D₂ =
        (Subtype.val ⁻¹' U : Set ↥S) ∩
          {b : ↥S | d.IsGammaElt (b : ↥(GSpin d.QW)) ∧
            d.torusOf (b : ↥(GSpin d.QW)) = S} := by
      ext b
      obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (d.scalarsIn S) b
      obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp n.property
      change ((Quotient.out (QuotientGroup.mk b : d.TorusQuot S) : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
        d.IsGammaElt (Quotient.out (QuotientGroup.mk b : d.TorusQuot S) : ↥S) ∧
        d.torusOf (Quotient.out (QuotientGroup.mk b : d.TorusQuot S) : ↥S) = S ↔ _
      rw [hn, Subgroup.coe_mul, ← hc]
      have hUiff : (b : ↥(GSpin d.QW)) * scalarGSpin d.QW c ∈ U ↔ (b : ↥(GSpin d.QW)) ∈ U := by
        refine ⟨fun h => ?_, fun h => hU _ h c⟩
        have h' := hU _ h c⁻¹
        rwa [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at h'
      rw [hUiff, ← (scalarGSpin_commute d.QW c b).eq, isGammaElt_scalar_mul_iff,
        torusOf_scalar_mul]
      rfl
    rw [hpre]
    exact (hUoT.preimage (continuous_subtypeVal.subtype_mk fun b => hS b.property)).inter
      (isOpen_torusNat d S)
  have hind := hintP.indicator (hD₁.measurableSet.prod hD₂.measurableSet)
  refine hind.congr (Filter.Eventually.of_forall fun pq => ?_)
  have hmem : pq ∈ D₁ ×ˢ D₂ ↔ (d').diag (Quotient.out pq.fst : ↥T') ∈ ω' ∧
      ((Quotient.out pq.snd : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
      d.IsGammaElt (Quotient.out pq.snd : ↥S) ∧ d.torusOf (Quotient.out pq.snd : ↥S) = S :=
    Iff.rfl
  rw [Set.indicator_apply, if_congr hmem rfl rfl]
  by_cases hb : ((Quotient.out pq.snd : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
      d.IsGammaElt (Quotient.out pq.snd : ↥S) ∧ d.torusOf (Quotient.out pq.snd : ↥S) = S
  · have hbT := hS (Quotient.out pq.snd).property
    have h := d.gammaIntegrand_fixMap_mul_sup hx ψ hxss (hθ.1 ψ) ω' hω'o hω'c hT' hS
      (Quotient.out pq.fst : ↥T') (Quotient.out pq.snd).property (hfU _ hb.1 hbT) hb.2.1 hb.2.2
      (hdomU _ _ hb.1 hbT) s
    simp only [hb, and_true, ite_true]
    exact h
  · simp only [hb, and_false, ite_false, zero_mul]

open Classical in
/-- **Iterated form of the torus integral near `x`** for `s > 0` (Thesis §6.5, Lemma 6.5.4, and
Prop 12.1.1; BP Astérisque 418, Lemma 11.1.1 and (11.2.11)):
`∫_{(μ(T') ⊔ S)/A} 1_{dom} I_{θ, μ(T') ⊔ S, s} =
  ∫_{S/A} 1_{U, Γ, T_b = S}(b) D^G(b)^{1/2} Δ(b)^{s−1/2} · torusIntegral ψ d' θ'_b T' s db`,
without an explicit `Integrable` hypothesis (`integral_torusQuot_gammaIntegrand_fixMap_mul_sup_eq`,
`integral_prod_eq_integral_torusIntegral`, `integrable_prod_gammaIntegrand_fixMap_mul_sup`). -/
theorem integral_torusQuot_gammaIntegrand_fixMap_mul_sup_eq_torusIntegral
    (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) (ω' : Set ↥(d').G)
    (hω'o : IsOpen ω') (hω'c : IsClosed ω')
    (hω' : ∀ (c : Fˣ) (g : ↥(d').G), g ∈ ω' → g * (d').diag (scalarGSpin (d').QW c) ∈ ω')
    (T' : Subgroup ↥(GSpin (d').QW)) (hT' : ∀ c : Fˣ, scalarGSpin (d').QW c ∈ T')
    (S : Subgroup ↥(GSpin d.QW)) (hS : S ≤ d.torusOf x)
    (hSsc : ∀ c : Fˣ, scalarGSpin d.QW c ∈ S)
    [CompactSpace ((d').TorusQuot T')] [CompactSpace (d.TorusQuot S)]
    (U : Set ↥(GSpin d.QW)) (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    (hU : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    (hfU : ∀ b ∈ U, b ∈ d.torusOf x → fixedSub b = fixedSub x)
    (hdomU : ∀ (a : ↥(GSpin (d').QW)) (b : ↥(GSpin d.QW)), b ∈ U → b ∈ d.torusOf x →
      (d').diag a ∈ ω' →
      (∀ g : ↥d.G, g * d.diag (μ a * b) = d.diag (μ a * b) * g → g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.diag (μ a * b) : ↥d.G) : d.ambientˣ) =
        weylDisc (d').lie ((((d').diag a : ↥(d').G)) : (d').ambientˣ) *
          weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ))
    {s : ℝ} (hs : 0 < s) :
    letI : MeasurableSpace (d.TorusQuot S) := borel _
    letI : MeasurableSpace (d.TorusQuot (T'.map μ ⊔ S)) := borel _
    haveI : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
    haveI : BorelSpace (d.TorusQuot (T'.map μ ⊔ S)) := ⟨rfl⟩
    ∫ q : d.TorusQuot (T'.map μ ⊔ S),
      (if ∃ a ∈ T', ∃ b ∈ S, μ a * b = ((Quotient.out q : ↥(T'.map μ ⊔ S)) : ↥(GSpin d.QW)) ∧
          (d').diag a ∈ ω' ∧ b ∈ U ∧ d.IsGammaElt b ∧ d.torusOf b = S then
        gammaIntegrand ψ d θ (T'.map μ ⊔ S) s (Quotient.out q : ↥(T'.map μ ⊔ S)) else 0)
      ∂(probHaar (d.TorusQuot (T'.map μ ⊔ S))) =
    ∫ q : d.TorusQuot S, (if ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (Quotient.out q : ↥S) ∧ d.torusOf (Quotient.out q : ↥S) = S then
        ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S) : ↥d.G) : d.ambientˣ)) *
          deltaGGP d (Quotient.out q : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ) else 0) *
        torusIntegral ψ (d') (ω'.indicator fun g' =>
          θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S))) T' s
      ∂(probHaar (d.TorusQuot S)) := by
  rw [d.integral_torusQuot_gammaIntegrand_fixMap_mul_sup_eq hx ψ hxss hθ ω' hω'o hω'c hω'
    T' hT' S hS hSsc U hU hfU hdomU s]
  exact d.integral_prod_eq_integral_torusIntegral hx ψ ω' T' S U s
    (d.integrable_prod_gammaIntegrand_fixMap_mul_sup hx ψ hxss hθ ω' hω'o hω'c hω' T' hT' S hS
      U hUoT hU hfU hdomU hs)

/-- **`b ∈ Γ(G,H)` and `T_b = S` whenever `μ(a) b ∈ Γ(G,H)` with `T_{μ(a) b} = μ(T') ⊔ S`**,
for `S ≤ T_x` containing the scalars and `b ∈ S` with `W'_b = W'_x` (Thesis §6.5, proof of
Lemma 6.5.4; BP Astérisque 418, Lemma 11.1.1, pp. 236–237): `T_b = S`
(`torusOf_eq_of_torusOf_fixMap_mul_eq`), `b` is semisimple (`isSS_of_mem_torusOf`),
`T_b ≤ T_{μ(a) b}` is commutative, and `T_b(F)/A(F)` is compact
(`compactSpace_torusQuot_of_le`). -/
theorem isGammaElt_and_torusOf_eq_of_isGammaElt_fixMap_mul_sup
    (T' : Subgroup ↥(GSpin (d').QW)) {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x)
    (hSsc : ∀ c : Fˣ, scalarGSpin d.QW c ∈ S) (a : ↥(GSpin (d').QW))
    {b : ↥(GSpin d.QW)} (hb : b ∈ S) (hfb : fixedSub b = fixedSub x)
    (hyΓ : d.IsGammaElt (μ a * b)) (hTy : d.torusOf (μ a * b) = T'.map μ ⊔ S) :
    d.IsGammaElt b ∧ d.torusOf b = S := by
  have hTb : d.torusOf b = S :=
    d.torusOf_eq_of_torusOf_fixMap_mul_eq hx T' hS hSsc a hb hfb hyΓ.2.1 hTy
  have hle : d.torusOf b ≤ d.torusOf (μ a * b) :=
    d.torusOf_le_torusOf_fixMap_mul hx a (hS hb) hfb
  have : CompactSpace (d.TorusQuot (d.torusOf (μ a * b))) := hyΓ.2.2
  refine ⟨⟨isSS_of_mem_torusOf d hyΓ (hTy ▸ Subgroup.mem_sup_right hb),
    fun g hg h hh => hyΓ.2.1 g (hle hg) h (hle hh),
    d.compactSpace_torusQuot_of_le hle (d.isClosed_torusOf b) (d.scalar_mem_torusOf b)⟩, hTb⟩

/-- **Vanishing of the `d`-side integrand off `{b ∈ Γ(G,H), T_b = S}`**: for `S ≤ T_x` containing
the scalars and `b ∈ S` with `W'_b = W'_x`, if `¬ (b ∈ Γ(G,H) ∧ T_b = S)` then
`gammaIntegrand ψ d θ (μ(T') ⊔ S) s (μ(a) b) = 0`
(`isGammaElt_and_torusOf_eq_of_isGammaElt_fixMap_mul_sup`). -/
theorem gammaIntegrand_fixMap_mul_sup_eq_zero_of_not (ψ : NontrivialAddChar F) (θ : ↥d.G → ℂ)
    (T' : Subgroup ↥(GSpin (d').QW)) {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x)
    (hSsc : ∀ c : Fˣ, scalarGSpin d.QW c ∈ S) (a : ↥(GSpin (d').QW))
    {b : ↥(GSpin d.QW)} (hb : b ∈ S) (hfb : fixedSub b = fixedSub x)
    (hnot : ¬ (d.IsGammaElt b ∧ d.torusOf b = S)) (s : ℝ) :
    gammaIntegrand ψ d θ (T'.map μ ⊔ S) s (μ a * b) = 0 := by
  unfold gammaIntegrand
  rw [ite_eq_right]
  rintro ⟨hyΓ, hTy⟩
  exact hnot
    (d.isGammaElt_and_torusOf_eq_of_isGammaElt_fixMap_mul_sup hx T' hS hSsc a hb hfb hyΓ hTy)

open Classical in
/-- **Dropping `b ∈ Γ(G,H) ∧ T_b = S` from the `d`-side cut-off** on `μ(T') ⊔ S`: pointwise in `y`,
`gammaIntegrand ψ d θ (μ(T') ⊔ S) s y` vanishes unless `y ∈ Γ(G,H)` and `T_y = μ(T') ⊔ S`, which
forces `b ∈ Γ(G,H)` and `T_b = S` for any `b ∈ S ∩ U` with `μ(a) b = y`
(`isGammaElt_and_torusOf_eq_of_isGammaElt_fixMap_mul_sup`). -/
theorem ite_cutoff_gammaIntegrand_fixMap_mul_sup_eq (ψ : NontrivialAddChar F) (θ : ↥d.G → ℂ)
    (ω' : Set ↥(d').G) (T' : Subgroup ↥(GSpin (d').QW))
    {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x)
    (hSsc : ∀ c : Fˣ, scalarGSpin d.QW c ∈ S) (U : Set ↥(GSpin d.QW))
    (hfU : ∀ b ∈ U, b ∈ d.torusOf x → fixedSub b = fixedSub x) (s : ℝ) (y : ↥(GSpin d.QW)) :
    (if ∃ a ∈ T', ∃ b ∈ S, μ a * b = y ∧ (d').diag a ∈ ω' ∧ b ∈ U then
      gammaIntegrand ψ d θ (T'.map μ ⊔ S) s y else 0) =
    (if ∃ a ∈ T', ∃ b ∈ S, μ a * b = y ∧ (d').diag a ∈ ω' ∧ b ∈ U ∧
        d.IsGammaElt b ∧ d.torusOf b = S then
      gammaIntegrand ψ d θ (T'.map μ ⊔ S) s y else 0) := by
  by_cases hy : d.IsGammaElt y ∧ d.torusOf y = T'.map μ ⊔ S
  · congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, rfl, haω, hbU⟩
      exact ⟨a, ha, b, hb, rfl, haω, hbU,
        d.isGammaElt_and_torusOf_eq_of_isGammaElt_fixMap_mul_sup hx T' hS hSsc a hb
          (hfU _ hbU (hS hb)) hy.1 hy.2⟩
    · rintro ⟨a, ha, b, hb, rfl, haω, hbU, -, -⟩
      exact ⟨a, ha, b, hb, rfl, haω, hbU⟩
  · have h0 : gammaIntegrand ψ d θ (T'.map μ ⊔ S) s y = 0 := by
      unfold gammaIntegrand; rw [ite_eq_right hy]
    simp [h0]

open Classical in
/-- **Iterated torus integral cut off to `μ(T' ∩ ω') · (S ∩ U)`** for `s > 0` (Thesis §6.5,
Lemma 6.5.4, and Prop 12.1.1; BP Astérisque 418, Lemma 11.1.1 and (11.2.11)): drops the
`b ∈ Γ(G,H) ∧ T_b = S` clause from the left-hand side of
`integral_torusQuot_gammaIntegrand_fixMap_mul_sup_eq_torusIntegral` using
`ite_cutoff_gammaIntegrand_fixMap_mul_sup_eq`. -/
theorem integral_torusQuot_domain_gammaIntegrand_fixMap_mul_sup_eq_torusIntegral
    (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) (ω' : Set ↥(d').G)
    (hω'o : IsOpen ω') (hω'c : IsClosed ω')
    (hω' : ∀ (c : Fˣ) (g : ↥(d').G), g ∈ ω' → g * (d').diag (scalarGSpin (d').QW c) ∈ ω')
    (T' : Subgroup ↥(GSpin (d').QW)) (hT' : ∀ c : Fˣ, scalarGSpin (d').QW c ∈ T')
    (S : Subgroup ↥(GSpin d.QW)) (hS : S ≤ d.torusOf x)
    (hSsc : ∀ c : Fˣ, scalarGSpin d.QW c ∈ S)
    [CompactSpace ((d').TorusQuot T')] [CompactSpace (d.TorusQuot S)]
    (U : Set ↥(GSpin d.QW)) (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    (hU : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    (hfU : ∀ b ∈ U, b ∈ d.torusOf x → fixedSub b = fixedSub x)
    (hdomU : ∀ (a : ↥(GSpin (d').QW)) (b : ↥(GSpin d.QW)), b ∈ U → b ∈ d.torusOf x →
      (d').diag a ∈ ω' →
      (∀ g : ↥d.G, g * d.diag (μ a * b) = d.diag (μ a * b) * g → g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.diag (μ a * b) : ↥d.G) : d.ambientˣ) =
        weylDisc (d').lie ((((d').diag a : ↥(d').G)) : (d').ambientˣ) *
          weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ))
    {s : ℝ} (hs : 0 < s) :
    letI : MeasurableSpace (d.TorusQuot S) := borel _
    letI : MeasurableSpace (d.TorusQuot (T'.map μ ⊔ S)) := borel _
    haveI : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
    haveI : BorelSpace (d.TorusQuot (T'.map μ ⊔ S)) := ⟨rfl⟩
    ∫ q : d.TorusQuot (T'.map μ ⊔ S),
      (if ∃ a ∈ T', ∃ b ∈ S, μ a * b = ((Quotient.out q : ↥(T'.map μ ⊔ S)) : ↥(GSpin d.QW)) ∧
          (d').diag a ∈ ω' ∧ b ∈ U then
        gammaIntegrand ψ d θ (T'.map μ ⊔ S) s (Quotient.out q : ↥(T'.map μ ⊔ S)) else 0)
      ∂(probHaar (d.TorusQuot (T'.map μ ⊔ S))) =
    ∫ q : d.TorusQuot S, (if ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (Quotient.out q : ↥S) ∧ d.torusOf (Quotient.out q : ↥S) = S then
        ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S) : ↥d.G) : d.ambientˣ)) *
          deltaGGP d (Quotient.out q : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ) else 0) *
        torusIntegral ψ (d') (ω'.indicator fun g' =>
          θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S))) T' s
      ∂(probHaar (d.TorusQuot S)) := by
  rw [← d.integral_torusQuot_gammaIntegrand_fixMap_mul_sup_eq_torusIntegral hx ψ hxss hθ ω'
    hω'o hω'c hω' T' hT' S hS hSsc U hUoT hU hfU hdomU hs]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q =>
    d.ite_cutoff_gammaIntegrand_fixMap_mul_sup_eq hx ψ θ ω' T' hS hSsc U hfU s _)

open Classical in
/-- **Iterated torus integral cut off to the descent domain `μ(ω') · (T_x ∩ U)`** for `s > 0`
(Thesis §6.5, Lemma 6.5.4, and Prop 12.1.1; BP Astérisque 418, Lemma 11.1.1 and (11.2.11)):
for `y ∈ μ(T') ⊔ S`, a factorization `y = μ(a) b` with `b ∈ T_x` automatically has `a ∈ T'` and
`b ∈ S` (`mem_of_fixMap_mul_mem_sup`). -/
theorem integral_torusQuot_descentDomain_gammaIntegrand_fixMap_mul_sup_eq_torusIntegral
    (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) (ω' : Set ↥(d').G)
    (hω'o : IsOpen ω') (hω'c : IsClosed ω')
    (hω' : ∀ (c : Fˣ) (g : ↥(d').G), g ∈ ω' → g * (d').diag (scalarGSpin (d').QW c) ∈ ω')
    (T' : Subgroup ↥(GSpin (d').QW)) (hT' : ∀ c : Fˣ, scalarGSpin (d').QW c ∈ T')
    (S : Subgroup ↥(GSpin d.QW)) (hS : S ≤ d.torusOf x)
    (hSsc : ∀ c : Fˣ, scalarGSpin d.QW c ∈ S)
    [CompactSpace ((d').TorusQuot T')] [CompactSpace (d.TorusQuot S)]
    (U : Set ↥(GSpin d.QW)) (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    (hU : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    (hfU : ∀ b ∈ U, b ∈ d.torusOf x → fixedSub b = fixedSub x)
    (hdomU : ∀ (a : ↥(GSpin (d').QW)) (b : ↥(GSpin d.QW)), b ∈ U → b ∈ d.torusOf x →
      (d').diag a ∈ ω' →
      (∀ g : ↥d.G, g * d.diag (μ a * b) = d.diag (μ a * b) * g → g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.diag (μ a * b) : ↥d.G) : d.ambientˣ) =
        weylDisc (d').lie ((((d').diag a : ↥(d').G)) : (d').ambientˣ) *
          weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ))
    {s : ℝ} (hs : 0 < s) :
    letI : MeasurableSpace (d.TorusQuot S) := borel _
    letI : MeasurableSpace (d.TorusQuot (T'.map μ ⊔ S)) := borel _
    haveI : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
    haveI : BorelSpace (d.TorusQuot (T'.map μ ⊔ S)) := ⟨rfl⟩
    ∫ q : d.TorusQuot (T'.map μ ⊔ S),
      (if ∃ (a : ↥(GSpin (d').QW)) (b : ↥(GSpin d.QW)), b ∈ d.torusOf x ∧
          μ a * b = ((Quotient.out q : ↥(T'.map μ ⊔ S)) : ↥(GSpin d.QW)) ∧
          (d').diag a ∈ ω' ∧ b ∈ U then
        gammaIntegrand ψ d θ (T'.map μ ⊔ S) s (Quotient.out q : ↥(T'.map μ ⊔ S)) else 0)
      ∂(probHaar (d.TorusQuot (T'.map μ ⊔ S))) =
    ∫ q : d.TorusQuot S, (if ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (Quotient.out q : ↥S) ∧ d.torusOf (Quotient.out q : ↥S) = S then
        ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S) : ↥d.G) : d.ambientˣ)) *
          deltaGGP d (Quotient.out q : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ) else 0) *
        torusIntegral ψ (d') (ω'.indicator fun g' =>
          θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S))) T' s
      ∂(probHaar (d.TorusQuot S)) := by
  rw [← d.integral_torusQuot_domain_gammaIntegrand_fixMap_mul_sup_eq_torusIntegral hx ψ hxss hθ ω'
    hω'o hω'c hω' T' hT' S hS hSsc U hUoT hU hfU hdomU hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  dsimp only
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨a, b, hb, he, haω, hbU⟩
    have hmem := d.mem_of_fixMap_mul_mem_sup hx hT' hS hSsc hb (he ▸ (Quotient.out q).property)
    exact ⟨a, hmem.1, b, hmem.2, he, haω, hbU⟩
  · rintro ⟨a, -, b, hb, he, haω, hbU⟩
    exact ⟨a, b, hS hb, he, haω, hbU⟩

end GGPData
end GSpinGGP
