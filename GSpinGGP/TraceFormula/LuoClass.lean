/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LuoWeyl
import GSpinGGP.TraceFormula.LuoJLieExp
import GSpinGGP.TraceFormula.CThetaTransport
import GSpinGGP.TraceFormula.LuoTorusHyps
import GSpinGGP.TraceFormula.SOLieThetaF

/-!
# The classes of tori of `Γ(G,H)` and of Luo's `Γ^Lie(Ḡ, H̄)`; existence of `θ_F` on `𝔤⁰`

* `GGPData.gammaClass_equiv` (L8): `t ↦ (P(t), P(t) ⊕ 1)` induces a bijection between the
  `GSpin(W)(F)`-conjugacy classes of tori `T_x`, `x ∈ Γ(G,H)`, and the `H̄(F)`-conjugacy classes of
  Luo's tori `H''_X`, `X ∈ Γ^Lie(Ḡ, H̄)` (Luo, arXiv:2009.13947v1, §7.1), preserving `|W(T)|`.
  The image of `T_x` is a Luo torus (`exists_luo_isGammaElt_torusOf_eq`) and every Luo torus is one
  (`exists_isGammaElt_torusOf_eq_of_luo`); `GSpin(W)`-conjugate tori have `H̄`-conjugate images,
  since `(P(g), P(g) ⊕ 1) ∈ H̄`; conversely, if the images are conjugate by
  `h = (g, (g ⊕ 1) n) ∈ H̄` (`mem_HbarU_iff`), then `P(T_y) = g P(T_x) g⁻¹`, `g = P(g̃)` with
  `g̃ ∈ GSpin(W)`, and `T_y = g̃ T_x g̃⁻¹` since both contain `ker P = F^×`.  The Weyl groups are
  matched by `weylCardOf_eq_of_isNaturalTorusCorr`.
* `GGPData.exists_isThetaFLie`: every `F ∈ S_scusp(𝔤⁰(F))` has a function `θ_F` representing its
  orbital pairing (from `LuoDatum.exists_isThetaF_lie_SO`).
-/

noncomputable section

open MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-! ## (L8) The classes of tori -/

/-- `(P(g), P(g) ⊕ 1) ∈ H̄(F)` for `g ∈ GSpin(W)(F)`. -/
theorem toGbarU_comp_diag_mem_HbarU (g : ↥(GSpin d.QW)) :
    d.toGbarU.comp d.diag g ∈ d.luoOf.HbarU := by
  rw [toGbarU_comp_diag, MonoidHom.comp_apply]
  exact Subgroup.subset_closure (Or.inl ⟨_, d.specPU_mem_SOu g, rfl⟩)

/-- **`GSpin(W)(F)`-conjugate tori have `H̄(F)`-conjugate images** under
`t ↦ (P(t), P(t) ⊕ 1)`. -/
theorem exists_conj_map_of_torusConj {T T' : d.GammaTorus} (h : d.TorusConj T T') :
    ∃ h' ∈ d.luoOf.HbarU, T'.1.map (d.toGbarU.comp d.diag) =
      (T.1.map (d.toGbarU.comp d.diag)).map (MulAut.conj h').toMonoidHom := by
  obtain ⟨g, hg⟩ := h
  exact ⟨_, d.toGbarU_comp_diag_mem_HbarU g, by rw [hg, Subgroup.map_map_conj]⟩

/-- **Tori of `Γ(G,H)` with `H̄(F)`-conjugate images are `GSpin(W)(F)`-conjugate.**  Write
`h = (g, (g ⊕ 1) n)` (`mem_HbarU_iff`); the `GL(W)`-components give `P(T') = g P(T) g⁻¹`; lift
`g = P(g̃)` (`exists_specP_eq_of_mem_SOu`); then `T' = g̃ T g̃⁻¹`, since both contain
`ker P = F^×` (`ker_specPU`, `scalar_mem_torusOf`). -/
theorem torusConj_of_conj_map {T T' : d.GammaTorus} {h : d.luoOf.Ambˣ} (hh : h ∈ d.luoOf.HbarU)
    (heq : T'.1.map (d.toGbarU.comp d.diag) =
      (T.1.map (d.toGbarU.comp d.diag)).map (MulAut.conj h).toMonoidHom) :
    d.TorusConj T T' := by
  obtain ⟨g', hg''⟩ := d.exists_specPU_eq_unitFst hh
  have h1 : T'.1.map d.specPU = (T.1.map (MulAut.conj g').toMonoidHom).map d.specPU := by
    rw [← d.map_unitFst_conj_map hg'', ← heq, Subgroup.map_map, unitFst_comp_toGbarU_comp_diag]
  have hsc : ∀ T : d.GammaTorus, (scalarGSpin d.QW).range ≤ T.1 := by
    intro T
    obtain ⟨x, -, hx⟩ := T.2
    rw [← hx]
    rintro _ ⟨c, rfl⟩
    exact d.scalar_mem_torusOf x c
  refine ⟨g', Subgroup.map_injective_of_ker_le (f := d.specPU) ?_ ?_ h1⟩
  · rw [ker_specPU]
    exact hsc T'
  · rw [ker_specPU]
    rintro _ ⟨c, rfl⟩
    refine ⟨scalarGSpin d.QW c, hsc T ⟨c, rfl⟩, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [(scalarGSpin_commute d.QW c g').eq.symm, mul_inv_cancel_right]

set_option linter.unusedVariables false in
/-- **(L8) The index sets of `Γ^Lie` agree**: `P` maps the tori `T_x` of `GammaClass d` onto the
tori `H''_X` of Luo's `𝒯` (`T_x(F)/A_{G,H}(F) ≅ H''_X(F)`), compatibly with conjugacy (by
`GSpin(W)(F)`, resp. `H̄(F)`; `N ⊆ H̄` does not normalize a torus of `SO(W)` nontrivially), and
`|N_{GSpin(W)}(T)/Z_{GSpin(W)}(T)| = |N_{H̄}(T)/Z_{H̄}(T)|`: there is a bijection of classes
matching each torus with the conjugacy class of its image (`IsNaturalTorusCorr`).
The class map is `T ↦ [T.map (t ↦ (P(t), P(t) ⊕ 1))]`: well defined by
`exists_conj_map_of_torusConj`, injective by `torusConj_of_conj_map`, onto by
`exists_isGammaElt_torusOf_eq_of_luo`; `|W|` by `weylCardOf_eq_of_isNaturalTorusCorr`.  The
hypotheses `hW`, `hV` are not used. -/
theorem gammaClass_equiv (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV) :
    ∃ e : GammaClass d ≃ d.luoOf.GammaClass,
      (∀ c, d.IsNaturalTorusCorr (Quot.out c).1 (Quot.out (e c)).1) ∧
      ∀ c, weylCard d c = d.luoOf.weylCardOf (Quot.out (e c)).1 := by
  have hL := d.luoOf.torusConj_equivalence
  let Φ : d.GammaTorus → d.luoOf.GammaTorus := fun T =>
    ⟨T.1.map (d.toGbarU.comp d.diag), by
      obtain ⟨x, hx, hxT⟩ := T.2
      rw [← hxT]
      exact d.exists_luo_isGammaElt_torusOf_eq hx⟩
  let f : GammaClass d → d.luoOf.GammaClass := Quot.map Φ fun _ _ h =>
    d.exists_conj_map_of_torusConj h
  have hf : Function.Bijective f := by
    refine ⟨fun c₁ c₂ h => ?_, fun c => ?_⟩
    · induction c₁ using Quot.ind with | mk T₁ => ?_
      induction c₂ using Quot.ind with | mk T₂ => ?_
      obtain ⟨h', hh', heq⟩ := hL.eqvGen_iff.1 (Quot.eqvGen_exact h)
      exact Quot.sound (d.torusConj_of_conj_map hh' heq)
    · induction c using Quot.ind with | mk T' => ?_
      obtain ⟨X, hX, hXT⟩ := T'.2
      obtain ⟨x, hx, hxX⟩ := d.exists_isGammaElt_torusOf_eq_of_luo hX
      exact ⟨Quot.mk _ ⟨d.torusOf x, x, hx, rfl⟩,
        congrArg (Quot.mk _) (Subtype.ext (hXT ▸ hxX).symm)⟩
  let e := Equiv.ofBijective f hf
  have hcorr : ∀ c, d.IsNaturalTorusCorr (Quot.out c).1 (Quot.out (e c)).1 := by
    intro c
    have h1 : Quot.mk d.luoOf.TorusConj (Φ (Quot.out c)) = Quot.mk _ (Quot.out (e c)) :=
      (congrArg e (Quot.out_eq c)).trans (Quot.out_eq (e c)).symm
    exact hL.eqvGen_iff.1 (Quot.eqvGen_exact h1)
  exact ⟨e, hcorr, fun c => d.weylCardOf_eq_of_isNaturalTorusCorr (Quot.out c) (hcorr c)⟩

/-! ## `θ_F` on `𝔤⁰` -/

variable (ψ : NontrivialAddChar F)

/-- **`θ_F` exists on `𝔤⁰`**: every `F ∈ S_scusp(𝔤⁰(F))` has a function `θ_F` representing its
orbital pairing (`IsThetaFLie`), when neither `W` nor `V` is a hyperbolic plane.  From
`LuoDatum.exists_isThetaF_lie_SO` on `so(W) ⊕ so(V)`, transported to `𝔤⁰` (`isThetaFLie_of_SO`);
BP §5.5–5.6, Lie-algebra case. -/
theorem exists_isThetaFLie (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {f : ↥d.lieZero → ℂ} (hf : d.IsLieScusp f) : ∃ θ, d.IsThetaFLie ψ f θ := by
  have := d.muG_isHaarMeasure hW hV
  obtain ⟨θ, ⟨h1, h2, h3⟩, -⟩ :=
    d.luoOf.exists_isThetaF_lie_SO hW hV ψ d.muG (f ∘ d.toSO.symm) (d.isScusp_toSO hf)
  exact ⟨_, d.isThetaFLie_of_SO ψ hW hV hf h1 h2 h3⟩

end GGPData

end GSpinGGP
