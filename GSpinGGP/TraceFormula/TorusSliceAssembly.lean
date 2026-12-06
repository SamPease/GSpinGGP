/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.TorusSliceGerm
import GSpinGGP.TraceFormula.TorusSliceDelta
import GSpinGGP.TraceFormula.Geometric
import GSpinGGP.TraceFormula.ThetaExp

/-!
# The integrands of the torus slice of the descent to `𝔤⁰`

Pointwise statements behind `torusIntegral_eq_torusIntegralLie_liftLie` (Thesis Prop 12.1.1(iv),
with `j_G^H = 1` near `1`), for `f ∈ 𝒞_scusp` supported in `A_G(F)·Ω₀` and `F = f_ω`:

* `gammaIntegrand_eq_zero_of_diag_notMem`, `exists_nhds_gammaIntegrand_eq_gammaIntegrandLie_of_eqOn`:
  the same two statements for any `θ ∈ QC(G(F), χ)` vanishing on the regular set off `Ω`, and any
  `θ'` on `𝔤⁰(F)` with `θ' = θ ∘ exp` on the regular points of `ω` and local expansions on `ω`
  (Thesis (12.1.13));
* `gammaIntegrand_thetaF_eq_zero_of_diag_notMem`: the integrand
  `D^G(t)^{1/2} c_{θ_f,O_t}(t) Δ(t)^{s−1/2}` vanishes at `t` with `(t, t)` outside an invariant
  clopen set containing `supp f` (`θ_f` vanishes on its regular complement,
  `thetaF_eq_zero_of_support_subset`, so the germ vanishes, `germ_eq_zero_of_eqOn_zero_of_mem`);
* `gammaIntegrandLie_eq_zero_of_notMem`: the Lie integrand vanishes at `X ∈ so(W)` with `(X, X)`
  outside a closed `ω` off which `θ` vanishes on `𝔤⁰_reg(F)`;
* `exists_nhds_gammaIntegrand_eq_gammaIntegrandLie`: for `X ∈ 𝔱⁰(F)` with `(X, X) ∈ ω` and
  `t = e^X`, the two integrands agree: `t ∈ T_♮ ⟺ X ∈ 𝔱⁰_♮`, `D^G(t) = D^G(X)`, `Δ(t) = Δ(X)`,
  and `c_{θ_f,O_t}(t) = c_{θ_F,O_X}(X)` (`exists_nhds_germ_eq_germLie0_of_regular`, with the local
  expansion of `θ_F` from `exists_hasGermExpansionLie_thetaFLie` and the orbits matched by
  `exists_nhds_image_orbitChoice_eq_orbitChoiceLie`).
-/

noncomputable section

open MeasureTheory Filter Topology

open scoped Pointwise

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F) (ψ : NontrivialAddChar F)

/-- **The group integrand vanishes off an invariant clopen set** outside of which `θ` vanishes on
the regular set: if `θ = 0` on `G_reg(F) ∖ Ω`, `Ω` invariant clopen, and `(t, t) ∉ Ω`, then
`D^G(t)^{1/2} c_{θ,O_t}(t) Δ(t)^{s−1/2} = 0` (`germ_eq_zero_of_eqOn_zero_of_mem`). -/
theorem gammaIntegrand_eq_zero_of_diag_notMem {θ : ↥d.G → ℂ} {Ω : Set ↥d.G}
    (hΩ : IsInvariantClopen d Ω) (h0 : ∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0)
    (T : Subgroup ↥(GSpin d.QW)) (s : ℝ) (t : ↥(GSpin d.QW)) (ht : d.diag t ∉ Ω) :
    gammaIntegrand ψ d θ T s t = 0 := by
  unfold gammaIntegrand
  split_ifs with hγ
  · have h0' : Set.EqOn θ 0 (Ωᶜ ∩ regularSet d.G d.lie) := fun g hg => h0 g hg.2 hg.1
    rw [germ_eq_zero_of_eqOn_zero_of_mem ψ d hΩ.2.1.isOpen_compl h0' ht
      (isSS_diag_of_isSS d hγ.1.1)]
    simp
  · rfl

/-- **The group integrand vanishes off the support**: for `f ∈ 𝒞_scusp` supported in an invariant
clopen `Ω` and `t` with `(t, t) ∉ Ω`, `D^G(t)^{1/2} c_{θ_f,O_t}(t) Δ(t)^{s−1/2} = 0`. -/
theorem gammaIntegrand_thetaF_eq_zero_of_diag_notMem (χ : CentralCharOn d) {f : ↥d.G → ℂ}
    (hf : f ∈ ScuspTestFn d χ) {Ω : Set ↥d.G} (hΩ : IsInvariantClopen d Ω)
    (hsupp : Function.support f ⊆ Ω) (T : Subgroup ↥(GSpin d.QW)) (s : ℝ) (t : ↥(GSpin d.QW))
    (ht : d.diag t ∉ Ω) :
    gammaIntegrand ψ d (thetaF d f) T s t = 0 :=
  d.gammaIntegrand_eq_zero_of_diag_notMem ψ hΩ
    (thetaF_eq_zero_of_support_subset d χ hf hΩ hsupp) T s t ht

/-- **The Lie integrand vanishes off `ω`**: if `θ = 0` on the regular elements of `𝔤⁰` outside a
closed `ω`, then `D^G(X)^{1/2} c_{θ,O_X}(X) Δ(X)^{s−1/2} = 0` for `X ∈ so(W)` with `(X, X) ∉ ω`
(`germLie0_eq_zero_of_eqOn_zero_of_mem`). -/
theorem gammaIntegrandLie_eq_zero_of_notMem (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {ω : Set ↥d.lieZero} (hω : IsClosed ω) {θ : ↥d.lieZero → ℂ}
    (h0 : ∀ Z : ↥d.lieZero, Z ∉ ω → IsRegularSS d.lieZero (Z : d.ambient) → θ Z = 0)
    (T : d.GammaTorus) (s : ℝ) {X : CliffordAlgebra d.QW} (hX : X ∈ soSub d.QW)
    (hXω : (⟨d.diagLie X, d.diagLie_mem_lieZero hX⟩ : ↥d.lieZero) ∉ ω) :
    d.gammaIntegrandLie ψ θ T.1 s X = 0 := by
  unfold gammaIntegrandLie
  split_ifs with hγ
  · obtain ⟨V, hVo, hVω⟩ := isOpen_induced_iff.mp hω.isOpen_compl
    have hDV : d.diagLie X ∈ V := by
      have : (⟨d.diagLie X, d.diagLie_mem_lieZero hX⟩ : ↥d.lieZero) ∈ Subtype.val ⁻¹' V := by
        rw [hVω]; exact hXω
      exact this
    have h0' : ∀ Z : ↥d.lieZero, (Z : d.ambient) ∈ V →
        IsRegularSS d.lieZero (Z : d.ambient) → θ Z = 0 := by
      intro Z hZ hZr
      have hZω : Z ∈ Subtype.val ⁻¹' V := hZ
      rw [hVω] at hZω
      exact h0 Z hZω hZr
    rw [d.germLie0_eq_zero_of_eqOn_zero_of_mem ψ hW hV hVo h0' (d.diagLie_mem_lieZero hX) hDV
      (d.isSS_diagLie (d.isSS_of_isGammaEltLie T hγ))]
    simp
  · rfl

/-- **The integrands agree at `t = e^X`**, for any `θ ∈ QC(G(F), χ)` and any `θ'` on `𝔤⁰(F)` with
`θ(e^{X'}) = θ'(X')` for `X' ∈ ω` regular and with a local expansion at every semisimple point of
`ω` (Thesis (12.1.13), with `j_G^H = 1` near `1`): for an open `ω` conjugation-small for `ω₀`,
`X ∈ 𝔱⁰(F)` with `(X, X) ∈ ω` and `t = e^X`,
`D^G(t)^{1/2} c_{θ,O_t}(t) Δ(t)^{s−1/2} = D^G(X)^{1/2} c_{θ',O_X}(X) Δ(X)^{s−1/2}`.
`t ∈ T_♮` iff `X ∈ 𝔱⁰_♮` (`exists_nhds_isGammaElt_expA_iff_of_diagLie_conj`); `D^G` and `Δ` agree
(`exists_nhds_weylDisc_eq_weylDiscLie_of_diagLie_conj`,
`exists_nhds_deltaGGP_eq_deltaLie_of_diagLie_conj`); the orbits `O_t` and `O_X` have the same
elements (`exists_nhds_image_orbitChoice_eq_orbitChoiceLie`); `e^{X'}` is regular for `X' ∈ ω`
regular (`exists_nhds_expA_mem_regularSet_of_conj`), where `θ` is `χ`-equivariant; so the germs
agree (`exists_nhds_germ_eq_germLie0_of_regular`). -/
theorem exists_nhds_gammaIntegrand_eq_gammaIntegrandLie_of_eqOn (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ ω : Set ↥d.lieZero, IsOpen ω → d.IsConjSmall ω₀ ω →
      ∀ θ ∈ QC d χ, ∀ θ' : ↥d.lieZero → ℂ,
        (∀ X ∈ ω, IsRegularSS d.lieZero (X : d.ambient) → ∀ g : ↥d.G,
          ((g : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) → θ g = θ' X) →
        (∀ X ∈ ω, IsSS F ((X : ↥d.lieZero) : d.ambient) →
          ∃ c, HasGermExpansionLie d.G d.lieZero d.bilin ψ θ' (X : d.ambient) c) →
        ∀ (T : d.GammaTorus) (s : ℝ) (X : CliffordAlgebra d.QW) (hX : X ∈ d.lieTorus T.1),
          (⟨d.diagLie X, d.diagLie_mem_lieZero hX.1⟩ : ↥d.lieZero) ∈ ω →
          ∀ t : ↥(GSpin d.QW), ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X →
            gammaIntegrand ψ d θ T.1 s t = d.gammaIntegrandLie ψ θ' T.1 s X := by
  classical
  obtain ⟨ωg, hωg, hgam⟩ := d.exists_nhds_isGammaElt_expA_iff_of_diagLie_conj
  obtain ⟨ωd, hωd, hdelta⟩ := d.exists_nhds_deltaGGP_eq_deltaLie_of_diagLie_conj
  obtain ⟨ωw, hωw, hweyl⟩ := d.exists_nhds_weylDisc_eq_weylDiscLie_of_diagLie_conj
  obtain ⟨ωo, hωo, horb⟩ := d.exists_nhds_image_orbitChoice_eq_orbitChoiceLie
  obtain ⟨ωe, hωe, hgerm⟩ := d.exists_nhds_germ_eq_germLie0_of_regular ψ hW hV χ
  obtain ⟨ωr, hωr, hR⟩ := d.exists_nhds_expA_mem_regularSet_of_conj
  refine ⟨ωg ∩ ωd ∩ ωw ∩ ωo ∩ ωe ∩ ωr,
    inter_mem (inter_mem (inter_mem (inter_mem (inter_mem hωg hωd) hωw) hωo) hωe) hωr,
    fun ω hωo' hsmall θ hθ θ' hθθ' hexp T s X hX hXω t ht => ?_⟩
  have hsub : ∀ {U : Set d.ambient},
      ωg ∩ ωd ∩ ωw ∩ ωo ∩ ωe ∩ ωr ⊆ U → d.IsConjSmall U ω := fun hU =>
    hsmall.mono d hU
  have hc : ∀ {U : Set d.ambient}, ωg ∩ ωd ∩ ωw ∩ ωo ∩ ωe ∩ ωr ⊆ U →
      ∃ g : ↥d.G, ∃ Y ∈ U,
        d.diagLie X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) :=
    fun hU => hsub hU _ hXω
  have hγiff := hgam T X hX (hc fun _ h => h.1.1.1.1.1) t ht
  unfold gammaIntegrand gammaIntegrandLie
  by_cases hγ : d.IsGammaEltLie T.1 X
  · rw [ite_eq_left (hγiff.mpr hγ), ite_eq_left hγ,
      hweyl T X hX (hc fun _ h => h.1.1.1.2) t ht,
      hdelta T X hX (hc fun _ h => h.1.1.1.1.2) t ht]
    congr 2
    have hssX := d.isSS_diagLie (d.isSS_of_isGammaEltLie T hγ)
    have hy : (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient) =
        expA F (((⟨d.diagLie X, d.diagLie_mem_lieZero hX.1⟩ : ↥d.lieZero)) : d.ambient) := by
      rw [coe_diag_eq_diagLie, ht, d.expA_diagLie (ht ▸ Units.ne_zero _)]
    refine hgerm ω hωo' (hsub fun _ h => h.1.2) θ θ' ?_ hθθ' _ hXω hssX (hexp _ hXω hssX)
      (d.diag t) hy (orbitChoice d t) (d.orbitChoiceLie X)
      (horb T X hγ (hc fun _ h => h.1.1.2) t ht)
    intro Z hZ hZr a g hg
    obtain ⟨g₀, Y, hY, hZY⟩ := hsmall Z hZ
    exact hθ.2 a g (hR _ (d.lieZero_le_lie Z.property) (d.isRegularSS_lieZero_iff.1 hZr)
      ⟨g₀, Y, hY.2, hZY⟩ g hg)
  · rw [ite_eq_right (fun h => hγ (hγiff.mp h)), ite_eq_right hγ]

/-- **The integrands agree at `t = e^X`** for `X ∈ 𝔱⁰(F)` with `(X, X) ∈ ω`, `ω` a small descent
neighbourhood, `f ∈ 𝒞_scusp` supported in `A_G(F)·Ω₀` and `F = f_ω`:
`D^G(t)^{1/2} c_{θ_f,O_t}(t) Δ(t)^{s−1/2} = D^G(X)^{1/2} c_{θ_F,O_X}(X) Δ(X)^{s−1/2}`.
The case `θ = θ_f`, `θ' = θ_F` of `exists_nhds_gammaIntegrand_eq_gammaIntegrandLie_of_eqOn`:
`θ_F = θ_f ∘ exp` on the regular points of `ω` (`thetaFLie_liftLie_eq`), and `θ_F` has a local
expansion at every semisimple point (`exists_hasGermExpansionLie_thetaFLie`, `F` being strongly
cuspidal by `isLieScusp_liftLie`). -/
theorem exists_nhds_gammaIntegrand_eq_gammaIntegrandLie (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ (d.AG : Set ↥d.G) * Ω₀ →
        d.IsLieScusp (d.liftLie ω f) →
        ∀ (T : d.GammaTorus) (s : ℝ) (X : CliffordAlgebra d.QW) (hX : X ∈ d.lieTorus T.1),
          (⟨d.diagLie X, d.diagLie_mem_lieZero hX.1⟩ : ↥d.lieZero) ∈ ω →
          ∀ t : ↥(GSpin d.QW), ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X →
            gammaIntegrand ψ d (thetaF d f) T.1 s t =
              d.gammaIntegrandLie ψ (d.thetaFLie ψ (d.liftLie ω f)) T.1 s X := by
  obtain ⟨ωp, hωp, hpt⟩ := d.exists_nhds_gammaIntegrand_eq_gammaIntegrandLie_of_eqOn ψ hW hV χ
  obtain ⟨ωt, hωt, htheta⟩ := d.thetaFLie_liftLie_eq ψ χ
  refine ⟨ωp ∩ ωt, inter_mem hωp hωt, fun ω Ω₀ hω hsmall f hf _ hFs => ?_⟩
  have hθ'eq := htheta ω Ω₀ hω (hsmall.mono d fun _ h => h.2) f hf
  exact hpt ω hω.isOpen (hsmall.mono d fun _ h => h.1) (thetaF d f) (thetaF_mem_QC d χ hf) _
    (fun Z hZ hZr g hg => by rw [hθ'eq Z hZr, d.liftLie_eq _ hZ hg])
    (fun Z _ hZss => d.exists_hasGermExpansionLie_thetaFLie ψ hW hV hFs Z.2 hZss)

end GGPData

end GSpinGGP
