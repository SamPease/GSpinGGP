/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ParIndClass
import GSpinGGP.GGP.LeviGammaClasses

/-!
# Counting a factor of `X^M((t, t))` by the class map

For an isometric embedding `j : W̃ → W` of the first spaces of two GGP data, the number of
`GSpin(W̃)`-classes of elements `a` with `C(j) a` conjugate to `C(j) t₀` (`t₀ ∈ Γ(G̃,H̃)`) is the
orbit count `Σ_{c ∈ φ⁻¹(φ[T_{t₀}])} |W(φ c)| / |W(c)|` of `card_conjOn_eq_sum_fibre`, with
`φ = gammaClassMap j`: such an `a` is automatically in `Γ(G̃,H̃)` (`isGammaElt_map_iff`).  This is
the count of the factor of `X^M((t, t))` on the weight-zero space `W̃` (used in the proof of Thesis
Lemma 7.3.1; for special orthogonal groups, Waldspurger, arXiv 0904.0314, §7.2, (8)–(9),
pp. 121–123).

## Main results

* `GGPData.ncard_conjClasses_map_eq_sum_fibre`.
-/

noncomputable section

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d d' : GGPData F} (j : d'.QW →qᵢ d.QW)

/-- **The classes over `C(j) t₀`, counted by the class map** (used in the proof of Thesis
Lemma 7.3.1): the number of `GSpin(W̃)`-classes of `a` with `C(j) a ~ C(j) t₀` in `GSpin(W)` is
`Σ_{c ∈ φ⁻¹(φ[T_{t₀}])} |W(φ c)| / |W(c)|` (`card_conjOn_eq_sum_fibre`; every such `a` lies in
`Γ(G̃,H̃)` by `isGammaElt_map_iff` and `isGammaElt_conj`, so the classes are those counted
there). -/
theorem ncard_conjClasses_map_eq_sum_fibre {t₀ : ↥(GSpin d'.QW)} (ht₀ : d'.IsGammaElt t₀) :
    (({α : ConjClasses (GSpin d'.QW) | ∃ a, ConjClasses.mk a = α ∧
        ∃ g, GSpin.map j d'.nondeg a = g * GSpin.map j d'.nondeg t₀ * g⁻¹}.ncard : ℕ) : ℚ) =
      ∑' c : {c : GammaClass d' // gammaClassMap j c = gammaClassMap j
          (Quot.mk _ ⟨d'.torusOf t₀, t₀, ht₀, rfl⟩)},
        (weylCard d (gammaClassMap j c.val) : ℚ) / weylCard d' c.val := by
  rw [← card_conjOn_eq_sum_fibre j ht₀]
  congr 1
  set μ := GSpin.map j d'.nondeg
  set Y : Set ↥(GSpin d'.QW) :=
    {y | d'.IsGammaElt y ∧ ∃ g : ↥(GSpin d.QW), μ y = g * μ t₀ * g⁻¹}
  set A := {α : ConjClasses (GSpin d'.QW) | ∃ a, ConjClasses.mk a = α ∧
    ∃ g, μ a = g * μ t₀ * g⁻¹}
  let f : Quot (ConjOn (d := d') Y) → A :=
    Quot.lift (fun y => ⟨ConjClasses.mk y.val, y.val, rfl, y.property.right⟩) fun a b ⟨g, hg⟩ =>
      Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g, hg.symm⟩))
  have hf : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun ⟨α, a, hα, g, hg⟩ => ?_⟩
    · induction p using Quot.ind with | mk a => ?_
      induction q using Quot.ind with | mk b => ?_
      obtain ⟨k, hk⟩ :=
        isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (congrArg Subtype.val hpq))
      exact Quot.sound ⟨k, hk.symm⟩
    · have hΓ : d'.IsGammaElt a := by
        rw [← isGammaElt_map_iff j, hg]
        exact isGammaElt_conj d ((isGammaElt_map_iff j t₀).2 ht₀) g
      exact ⟨Quot.mk _ ⟨a, hΓ, g, hg⟩, Subtype.ext hα⟩
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

end GGPData

end GSpinGGP
