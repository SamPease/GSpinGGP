/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.TorusEmbed
import GSpinGGP.GGP.TorusCount
import GSpinGGP.TraceFormula.LuoTorusConj

/-!
# The map of torus classes for `m_geom` of an induced character

For an isometric embedding `j : W̃ → W` (the first space of a Levi datum, Thesis §5.1.2, §9.3) and
`μ = GSpin.map j`, the map `gammaClassMap j : Γ(G̃,H̃)/conj → Γ(G,H)/conj` (`GGP/TorusEmbed.lean`)
regroups the class sum of `m_{geom,s}` (Thesis Lemma 7.3.1; for special orthogonal groups
Waldspurger, *Une formule intégrale reliée à la conjecture locale de Gross–Prasad, 2e partie*,
arXiv 0904.0314, §7.2, Lemme, (5)–(8)).

* `exists_conj_out_gammaClassMap`: the representative torus of `φ[T]` is conjugate to `μ(T)`.
* `mem_range_gammaClassMap_iff`: a class of `Γ(G,H)` is in the image iff its torus is conjugate into
  `μ(GSpin(W̃))`.
* `torusIntegral_map_eq_integral`: the integral over `μ(T)(F)/A(F)` is an integral over `T(F)/A(F)`
  (probability Haar measures correspond).
-/

open MeasureTheory

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d d' : GGPData F} (j : d'.QW →qᵢ d.QW)

/-- The chosen representative torus of `φ[T]` is `GSpin(W)(F)`-conjugate to `μ(T_c)`. -/
theorem exists_conj_out_gammaClassMap (c : GammaClass d') :
    ∃ g : ↥(GSpin d.QW), (Quot.out (gammaClassMap j c)).1 =
      ((Quot.out c).1.map (GSpin.map j d'.nondeg)).map (MulAut.conj g).toMonoidHom := by
  have h1 : gammaClassMap j c = Quot.mk _ (gammaTorusMap j (Quot.out c)) := by
    conv_lhs => rw [← Quot.out_eq (c : Quot d'.TorusConj)]
    rfl
  have h : Quot.mk d.TorusConj (gammaTorusMap j (Quot.out c)) =
      Quot.mk _ (Quot.out (gammaClassMap j c)) := by
    rw [← h1]; exact (Quot.out_eq (gammaClassMap j c : Quot d.TorusConj)).symm
  exact torusConj_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- **Classes in the image of `φ`**: a class `c` of `Γ(G,H)` is `φ` of a class of `Γ(G̃,H̃)` iff a
conjugate of its torus lies in `μ(GSpin(W̃))`. -/
theorem mem_range_gammaClassMap_iff (c : GammaClass d) :
    c ∈ Set.range (gammaClassMap j) ↔
      ∃ g : ↥(GSpin d.QW), (Quot.out c).1.map (MulAut.conj g).toMonoidHom ≤
        (GSpin.map j d'.nondeg).range := by
  constructor
  · rintro ⟨c', rfl⟩
    obtain ⟨g, hg⟩ := exists_conj_out_gammaClassMap j c'
    refine ⟨g⁻¹, ?_⟩
    rw [hg, Subgroup.map_map]
    rintro _ ⟨t, ⟨t', -, rfl⟩, rfl⟩
    exact ⟨t', by simp [MulAut.conj_apply]; group⟩
  · rintro ⟨g, hg⟩
    obtain ⟨x, hx, hxT⟩ := (Quot.out c).2
    have hy : g * x * g⁻¹ ∈ (GSpin.map j d'.nondeg).range :=
      hg ⟨x, hxT ▸ d.self_mem_torusOf x, rfl⟩
    obtain ⟨y, hy⟩ := hy
    have hyΓ : d'.IsGammaElt y := by
      rw [← isGammaElt_map_iff j, hy]; exact d.isGammaElt_conj hx g
    refine ⟨Quot.mk d'.TorusConj (⟨d'.torusOf y, y, hyΓ, rfl⟩ : d'.GammaTorus), ?_⟩
    change Quot.mk d.TorusConj (gammaTorusMap j _) = c
    conv_rhs => rw [← Quot.out_eq (c : Quot d.TorusConj)]
    refine (Quot.sound ⟨g, ?_⟩).symm
    change (d'.torusOf y).map (GSpin.map j d'.nondeg) = _
    rw [← torusOf_map, hy, torusOf_conj, hxT]

/-- **The integral over `μ(T)(F)/A(F)` as an integral over `T(F)/A(F)`**: `torusMapEquiv` induces an
isomorphism `T(F)/A(F) ≃ μ(T)(F)/A(F)` of topological groups, which carries probability Haar measure
to probability Haar measure (`map_probHaar`; if the quotients are not compact both measures are `0`).
The representative of an image coset differs from the image of a representative by a scalar, hence
the hypothesis `hinv`. -/
theorem torusIntegral_map_eq_integral (ψ : NontrivialAddChar F) (θ : ↥d.G → ℂ) (s : ℝ)
    (T : Subgroup ↥(GSpin d'.QW))
    (hinv : ∀ t ∈ T.map (GSpin.map j d'.nondeg), ∀ c : Fˣ,
      gammaIntegrand ψ d θ (T.map (GSpin.map j d'.nondeg)) s (t * scalarGSpin d.QW c) =
        gammaIntegrand ψ d θ (T.map (GSpin.map j d'.nondeg)) s t) :
    letI : MeasurableSpace (d'.TorusQuot T) := borel _
    haveI : BorelSpace (d'.TorusQuot T) := ⟨rfl⟩
    torusIntegral ψ d θ (T.map (GSpin.map j d'.nondeg)) s =
      ∫ q, gammaIntegrand ψ d θ (T.map (GSpin.map j d'.nondeg)) s
        (GSpin.map j d'.nondeg (Quotient.out q : ↥T)) ∂(probHaar (d'.TorusQuot T)) := by
  let _ : MeasurableSpace (d'.TorusQuot T) := borel _
  have _ : BorelSpace (d'.TorusQuot T) := ⟨rfl⟩
  set T₂ := T.map (GSpin.map j d'.nondeg) with hT₂
  let _ : MeasurableSpace (d.TorusQuot T₂) := borel _
  have _ : BorelSpace (d.TorusQuot T₂) := ⟨rfl⟩
  set f : ↥(GSpin d.QW) → ℂ := gammaIntegrand ψ d θ T₂ s with hf
  change (∫ q, f ((Quotient.out q : ↥T₂) : ↥(GSpin d.QW)) ∂(probHaar (d.TorusQuot T₂))) = _
  by_cases hcpt : CompactSpace (d'.TorusQuot T)
  · have := hcpt
    have : CompactSpace (d.TorusQuot T₂) := (compactSpace_torusQuot_map_iff j T).2 hcpt
    let E := (torusMapEquiv j T).quotientCongr _ _ (scalarsIn_map_torusMapEquiv j T)
    have hval : ∀ q : d'.TorusQuot T,
        f ((Quotient.out (E q) : ↥T₂) : ↥(GSpin d.QW)) =
          f (GSpin.map j d'.nondeg (Quotient.out q : ↥T)) := by
      intro q
      have hq : ((torusMapEquiv j T (Quotient.out q) : ↥T₂) : d.TorusQuot T₂) = E q := by
        conv_rhs => rw [← QuotientGroup.out_eq' q]
        exact ((torusMapEquiv j T).quotientCongr_mk _ _ (scalarsIn_map_torusMapEquiv j T) _).symm
      have h := QuotientGroup.leftRel_apply.mp
        (Quotient.exact (hq.trans (QuotientGroup.out_eq' _).symm))
      obtain ⟨c, hc⟩ := (Subgroup.mem_subgroupOf).mp h
      have hout : ((Quotient.out (E q) : ↥T₂) : ↥(GSpin d.QW)) =
          GSpin.map j d'.nondeg (Quotient.out q : ↥T) * scalarGSpin d.QW c := by
        rw [hc]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_torusMapEquiv, mul_inv_cancel_left]
      rw [hout, hinv _ ⟨_, (Quotient.out q).2, rfl⟩]
    rw [← map_probHaar E]
    exact ((E.toHomeomorph.measurableEmbedding).integral_map _).trans
      (integral_congr_ae (Filter.Eventually.of_forall hval))
  · have h1 : probHaar (d'.TorusQuot T) = 0 := by simp [probHaar, hcpt]
    have h2 : probHaar (d.TorusQuot T₂) = 0 := by
      have : ¬ CompactSpace (d.TorusQuot T₂) := fun h =>
        hcpt ((compactSpace_torusQuot_map_iff j T).1 h)
      simp [probHaar, this]
    rw [h1, h2, integral_zero_measure, integral_zero_measure]

end GGPData

end GSpinGGP
