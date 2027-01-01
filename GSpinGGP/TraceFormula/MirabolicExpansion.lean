/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.EquivariantExtension
import GSpinGGP.TraceFormula.MirabolicUnfolding

/-!
# The Whittaker expansion over the mirabolic group (Thesis, proof of Prop. 9.3.7)

Notation of `GSpinGGP.TraceFormula.MirabolicLift`, `GSpinGGP.TraceFormula.MirabolicConvergence` and
`GSpinGGP.TraceFormula.MirabolicUnfolding`: `𝒫²` is `GGPData.mirabolicIntegral` and `𝒫¹` is
`GGPData.whittakerExpansion`.

* `GGPData.exists_mirabolicIntegral_eq`: `𝒫² = c 𝒫¹` with `c > 0` on the functions of `𝒞^w` for
  which `𝒫²` converges, by approximation with functions of compact support modulo `A_G̃`.
* `GGPData.exists_mirabolicIntegral_ne_zero_iff`: if `𝒫²` converges on the coefficients of a
  tempered representation `π` of `G̃`, then it is not identically `0` on them if and only if
  `𝓛_π ≠ 0`.

The argument is that of Beuzart-Plessis, Astérisque 418, (7.4.12)-(7.4.18), pp. 174-180, for
unitary groups; the facts on `GL_{r+1}` are those of `Literature/GLWhittaker.lean`.  There the
convergence of `𝒫²` on the coefficients is proved ((7.4.15), p. 176); here it is a hypothesis.

The functions `f` on `G̃` are equivariant under the full split centre `A_G̃ = d.AG`, as the
coefficients of a representation with a central character are.

`mirabLift`, `mirabWeight` and `mirabolicIntegral` are stated over every local field;
`whittakerExpansion` is bound to non-archimedean `F` only because `xiIntegral` is, and its formula
is the same over `ℝ` and `ℂ`.  The estimates are the non-archimedean half of Beuzart-Plessis's
argument.  Over `ℝ` (pp. 176-180):

* his Lemma B.2.1 replaces Waldspurger's Lemme 3.7(i), the Schwartz space `𝒞` replaces the functions
  of compact support, and the Kirillov statement is the one named in the docstring of
  `waldspurger2010_kirillov`;
* the inner product formula `waldspurger2010_lemme_3_7_ii_top` is replaced by the one on p. 178,
  which comes from Baruch, Corollary 10.4;
* `GGPData.exists_whittakerExpansion_bound` is one continuous seminorm on `𝒞^w` instead of a bound
  for each open subgroup `K'`;
* in `GGPData.exists_mirabolicIntegral_ne_zero_iff` the vectors of `μ` are in `smoothVectors μ`, the
  non-archimedean notion, and those of `π` in `localSmoothVectors F π`, which depends on the field.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix
open scoped ComplexConjugate InnerProductSpace ENNReal Pointwise

namespace GSpinGGP

namespace GGPData

open WeakCartan

variable {F : Type} [NontriviallyNormedField F]

/-! ## 1. The identity on `𝒞^w` -/

open Filter

section Expansion

variable [PAdicField F] {d : GGPData F} {μ : UnitaryRep (GL (Fin (d.r + 1)) F)}
  {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
  {ℓ : Module.Dual ℂ ↥(smoothVectors μ)} (w w' : ↥(smoothVectors μ)) {f : ↥d.G → ℂ}

/-- The integrand of `𝒫¹_{w,w'}(f)` on `GL_r × GL_r`. -/
private def expansionFn (χ : CentralCharOn d) (ℓ : Module.Dual ℂ ↥(smoothVectors μ))
    (f : ↥d.G → ℂ) (γ γ' : GL (Fin d.r) F) : ℂ :=
  whittakerFn ℓ w (leftCornerGL γ 0) * conj (whittakerFn ℓ w' (leftCornerGL γ' 0)) *
    d.xiIntegral χ ψ IW (fun g => f ((d.mirabLift γ)⁻¹ * g * d.mirabLift γ')) *
      ((d.mirabWeight γ * d.mirabWeight γ' : ℝ) : ℂ)

/-- The integrand of `𝒫¹` is invariant under `N_r × N_r` on the left. -/
private theorem expansionFn_mul (hℓ : ℓ ∈ whittakerForms (ψ.scale (-d.ν)) μ)
    (hf : f ∈ d.WeakSchwartzChi χ IW) {u u' : GL (Fin d.r) F}
    (hu : u ∈ upperUnitriangularGroup (Fin d.r) F)
    (hu' : u' ∈ upperUnitriangularGroup (Fin d.r) F) (γ γ' : GL (Fin d.r) F) :
    expansionFn ψ IW w w' χ ℓ f (u * γ) (u' * γ') = expansionFn ψ IW w w' χ ℓ f γ γ' := by
  have h := xiIntegral_translate (ψ := ψ)
    (translate_mem_weakSchwartzChi hf (d.mirabLift γ) (d.mirabLift γ'))
    ⟨d.mirabLift u, d.mirabLift_mem_H hu⟩ ⟨d.mirabLift u', d.mirabLift_mem_H hu'⟩
  have e : (fun g => f ((d.mirabLift (u * γ))⁻¹ * g * d.mirabLift (u' * γ'))) = fun g =>
      f ((d.mirabLift γ)⁻¹ * ((d.mirabLift u)⁻¹ * g * d.mirabLift u') * d.mirabLift γ') := by
    funext g
    rw [map_mul, map_mul]
    congr 1
    group
  have h0 : ∀ h : ↥d.H, d.xi ψ.toAddChar h ≠ 0 := fun _ => Circle.coe_ne_zero _
  have hW := whittakerFn_mirabLift_mul ψ hℓ w hu γ
  have hW' := whittakerFn_mirabLift_mul ψ hℓ w' hu' γ'
  simp only [expansionFn, d.mirabWeight_mul_left hu, d.mirabWeight_mul_left hu']
  rw [e, h, hW, hW']
  rw [map_mul, Complex.conj_conj, d.conj_xi]
  field_simp [h0 _]

/-- The integrand of `𝒫¹` is continuous. -/
private theorem continuous_expansionFn (hf : f ∈ d.WeakSchwartzChi χ IW) :
    Continuous fun p : GL (Fin d.r) F × GL (Fin d.r) F =>
      expansionFn ψ IW w w' χ ℓ f p.1 p.2 := by
  obtain ⟨⟨K', hK'o, -, hfK⟩, -, -⟩ := mem_weakSchwartzChi_iff.1 hf
  let K := K'.comap d.mirabLift
  have hK : IsOpen ((K.prod K : Subgroup _) : Set (GL (Fin d.r) F × GL (Fin d.r) F)) :=
    (hK'o.preimage d.continuous_mirabLift).prod (hK'o.preimage d.continuous_mirabLift)
  have h1 : IsLocallyConstant fun p : GL (Fin d.r) F × GL (Fin d.r) F =>
      d.xiIntegral χ ψ IW fun g => f ((d.mirabLift p.1)⁻¹ * g * d.mirabLift p.2) :=
    isLocallyConstant_of_mul_right_invariant hK fun p k hk => by
      congr 1
      funext g
      rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, _root_.mul_inv_rev,
        ← isBiInvariant_iff_mul_mul.1 hfK _ (inv_mem hk.1) _ hk.2
          ((d.mirabLift p.1)⁻¹ * g * d.mirabLift p.2)]
      congr 1
      group
  have hW := fun w => continuous_whittakerFn_leftCornerGL ℓ w
  exact (((hW w).comp _root_.continuous_fst).mul (Complex.continuous_conj.comp
    ((hW w').comp _root_.continuous_snd))).mul h1.continuous |>.mul (Complex.continuous_ofReal.comp
      ((d.continuous_mirabWeight.comp _root_.continuous_fst).mul
        (d.continuous_mirabWeight.comp _root_.continuous_snd)))

/-- The integrand of `𝒫¹` is measurable on `(N_r\GL_r)²`. -/
private theorem measurable_expansionFn (hℓ : ℓ ∈ whittakerForms (ψ.scale (-d.ν)) μ)
    (hf : f ∈ d.WeakSchwartzChi χ IW) :
    Measurable fun p : CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype ×
      CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype =>
        expansionFn ψ IW w w' χ ℓ f (CosetSpace.out _ p.1) (CosetSpace.out _ p.2) := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let ι := (upperUnitriangularGroup (Fin d.r) F).subtype
  have hq := (CosetSpace.isOpenQuotientMap_mk ι).prodMap (CosetSpace.isOpenQuotientMap_mk ι)
  refine (hq.isQuotientMap.continuous_iff.2
    ((continuous_expansionFn (ℓ := ℓ) ψ IW w w' hf).congr fun p => ?_)).measurable
  obtain ⟨u, hu⟩ := CosetSpace.exists_out_mk ι p.1
  obtain ⟨u', hu'⟩ := CosetSpace.exists_out_mk ι p.2
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
  exact (congrArg₂ (expansionFn ψ IW w w' χ ℓ f) hu hu').trans
    (expansionFn_mul ψ IW w w' hℓ hf u.property u'.property _ _)

end Expansion

section Whittaker

variable [PAdicField F] {d : GGPData F} [MeasurableSpace (GL (Fin d.r) F)]
  [BorelSpace (GL (Fin d.r) F)] [MeasurableSpace (GL (Fin (d.r + 1)) F)]
  [BorelSpace (GL (Fin (d.r + 1)) F)]
  {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} (hμ : IsTempered μ) (ψ : NontrivialAddChar F)
  {ℓ : Module.Dual ℂ ↥(smoothVectors μ)} (hℓ : ℓ ∈ whittakerForms (ψ.scale (-d.ν)) μ)
  (μU : Measure ↥(upperUnitriangularGroup (Fin d.r) F)) [μU.IsHaarMeasure]
  {m : Measure (CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype)}
  (hm : IsWeilMeasure (upperUnitriangularGroup (Fin d.r) F).subtype haar μU m)
include hμ hℓ hm

/-- **`𝒫¹_{w,w'}` is continuous on `𝒞^w`**: if `f_j → f` for a seminorm of `𝒞^w`, with one group
`K'` of invariance, then `𝒫¹(f_j) → 𝒫¹(f)`. -/
private theorem tendsto_whittakerExpansion {χ : CentralCharOn d} (IW : d.IwasawaDatum)
    (w w' : ↥(smoothVectors μ)) {n : ℕ} {K' : Subgroup ↥d.G} (hK' : IsOpen (K' : Set ↥d.G))
    {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) (hfK : IsBiInvariant K' f)
    (hn : d.HasWeakGrowth IW n f) {F' : ℕ → ↥d.G → ℂ}
    (hF : ∀ j, F' j ∈ d.WeakSchwartzChi χ IW) (hFK : ∀ j, IsBiInvariant K' (F' j))
    (hFn : ∀ j, d.HasWeakGrowth IW n (F' j))
    (hlim : Tendsto (fun j => d.weakSeminorm IW n (f - F' j)) atTop (𝓝 0)) :
    Tendsto (fun j => d.whittakerExpansion χ ψ IW m (fun γ => whittakerFn ℓ w (leftCornerGL γ 0))
      (fun γ => whittakerFn ℓ w' (leftCornerGL γ 0)) (F' j)) atTop
      (𝓝 (d.whittakerExpansion χ ψ IW m (fun γ => whittakerFn ℓ w (leftCornerGL γ 0))
        (fun γ => whittakerFn ℓ w' (leftCornerGL γ 0)) f)) := by
  have := isMulRightInvariant_unitriangular μU
  have := secondCountableTopology_GL F (Fin d.r)
  have := hm.sigmaFinite (isClosed_upperUnitriangularGroup _ _).isClosedEmbedding_subtypeVal
  obtain ⟨B, hB, hle⟩ := exists_whittakerExpansion_bound hμ ψ hℓ μU hm χ IW w w' n hK'
  -- the integrand on `(N_r\GL_r)²`
  let L : (↥d.G → ℂ) → _ × _ → ℂ := fun f p =>
    expansionFn ψ IW w w' χ ℓ f (CosetSpace.out (upperUnitriangularGroup (Fin d.r) F).subtype p.1)
      (CosetSpace.out (upperUnitriangularGroup (Fin d.r) F).subtype p.2)
  have hi : ∀ {f}, f ∈ d.WeakSchwartzChi χ IW → IsBiInvariant K' f → d.HasWeakGrowth IW n f →
      Integrable (L f) (m.prod m) := fun {f} hf hfK hn =>
    (hB.const_mul (d.weakSeminorm IW n f)).mono'
      (measurable_expansionFn ψ IW w w' hℓ hf).aestronglyMeasurable
      (.of_forall fun p => hle f hf hfK hn p.1 p.2)
  have he : ∀ {f}, f ∈ d.WeakSchwartzChi χ IW → IsBiInvariant K' f → d.HasWeakGrowth IW n f →
      d.whittakerExpansion χ ψ IW m (fun γ => whittakerFn ℓ w (leftCornerGL γ 0))
        (fun γ => whittakerFn ℓ w' (leftCornerGL γ 0)) f = ∫ p, L f p ∂m.prod m :=
    fun hf hfK hn => (integral_prod _ (hi hf hfK hn)).symm
  have hsub : ∀ j p, L f p - L (F' j) p = L (f - F' j) p := fun j p => by
    have h := xiIntegral_sub (ψ := ψ) (translate_mem_weakSchwartzChi hf
        (d.mirabLift (CosetSpace.out _ p.1)) (d.mirabLift (CosetSpace.out _ p.2)))
      (translate_mem_weakSchwartzChi (hF j)
        (d.mirabLift (CosetSpace.out _ p.1)) (d.mirabLift (CosetSpace.out _ p.2)))
    simp only [L, expansionFn]
    rw [show (fun g => (f - F' j) ((d.mirabLift (CosetSpace.out _ p.1))⁻¹ * g *
      d.mirabLift (CosetSpace.out _ p.2))) = _ - _ from rfl, h]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
    (by simpa using hlim.mul_const (∫ p, B p ∂m.prod m))
  have hKj : IsBiInvariant K' (f - F' j) := fun k hk g =>
    ⟨congrArg₂ (· - ·) (hfK k hk g).1 (hFK j k hk g).1,
      congrArg₂ (· - ·) (hfK k hk g).2 (hFK j k hk g).2⟩
  rw [norm_sub_rev, he hf hfK hn, he (hF j) (hFK j) (hFn j),
    ← integral_sub (hi hf hfK hn) (hi (hF j) (hFK j) (hFn j)), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hB.const_mul _) (.of_forall fun p => ?_)
  rw [hsub]
  exact hle _ (sub_mem hf (hF j)) hKj (hn.sub (hFn j)) p.1 p.2

/-- **`𝒫² = c 𝒫¹` on `𝒞^w`, where `𝒫²` converges** (Beuzart-Plessis, Astérisque 418,
(7.4.16), pp. 176-178; Thesis, (9.3.17)).  The convergence of `𝒫²` at `f` is a hypothesis here; in
the sources it is part of the statement, for the coefficients of a tempered representation. -/
theorem exists_mirabolicIntegral_eq (hℓ0 : ℓ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (χ : CentralCharOn d) (IW : d.IwasawaDatum) (w w' : ↥(smoothVectors μ)),
      ∀ f ∈ d.WeakSchwartzChi χ IW,
        Integrable (fun q : d.auxBar => f (d.auxToG (Quotient.out q)) *
          ⟪μ.ρ (d.auxProj (Quotient.out q)).1 (w' : μ.H), (w : μ.H)⟫_ℂ *
          ((√(modularCharacter q : ℝ) : ℝ) : ℂ)) haar →
        d.mirabolicIntegral μ w w' f = c * d.whittakerExpansion χ ψ IW m
          (fun γ => whittakerFn ℓ w (leftCornerGL γ 0))
          (fun γ => whittakerFn ℓ w' (leftCornerGL γ 0)) f := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨c, hc, h⟩ := exists_mirabolicIntegral_eq_of_hasCompactSupportModAG hμ ψ hℓ μU hm hℓ0
  refine ⟨c, hc, fun χ IW w w' f hf hi => ?_⟩
  obtain ⟨⟨K', hK'o, hK'c, hfK⟩, hχ, n, hn⟩ := mem_weakSchwartzChi_iff.1 hf
  -- approximate `f` by `F' j` of compact support modulo `A_G̃`; `𝒫¹(F' j) → 𝒫¹(f)`
  obtain ⟨F', hF, hev, hlim⟩ := exists_compactSupport_approx hf hK'o hK'c hfK hn
  have h1 := tendsto_whittakerExpansion hμ ψ hℓ μU hm IW w w' hK'o hf hfK (hn.mono n.le_succ)
    (fun j => (hF j).1) (fun j => (hF j).2.1)
    (fun j => (hn.mono n.le_succ).of_norm_le (hF j).2.2.2) hlim
  -- `𝒫²(F' j) → 𝒫²(f)` by dominated convergence
  refine tendsto_nhds_unique ?_ ((h1.const_mul (c : ℂ)).congr fun j =>
    (h χ IW w w' _ (hF j).1 (hF j).2.2.1).symm)
  refine tendsto_integral_of_dominated_convergence _ (fun j => ?_) hi.norm (fun j =>
    .of_forall fun q => ?_) (.of_forall fun q => ?_)
  · -- measurability
    obtain ⟨⟨K'', hK'', -, hK⟩, hχj, -⟩ := mem_weakSchwartzChi_iff.1 (hF j).1
    have hfl : IsLocallyConstant (F' j) :=
      isLocallyConstant_of_mul_right_invariant hK'' fun g k hk => (hK k hk g).2
    have hc : Continuous fun q : d.auxBar =>
        ⟪μ.ρ (d.auxBarMirabolic q : GL (Fin (d.r + 1)) F) (w' : μ.H), (w : μ.H)⟫_ℂ :=
      (QuotientGroup.isOpenQuotientMap_mk (N := d.auxCent)).isQuotientMap.continuous_iff.2
        (((μ.strongCont (w' : μ.H)).comp d.continuous_auxProj.fst).inner continuous_const)
    simp only [d.auxProj_out_fst]
    exact (((measurable_apply_auxToG_out hχj hfl).mul hc.measurable).mul
      (Complex.measurable_ofReal.comp (NNReal.continuous_coe.comp
        TauCeti.continuous_modularCharacter).measurable.sqrt)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((hF j).2.2.2 _)
      (norm_nonneg _)) (norm_nonneg _)
  · exact tendsto_const_nhds.congr' ((hev (d.auxToG (Quotient.out q))).mono
      fun j hj => by simp only [hj])

end Whittaker

/-! ## 2. Nonvanishing -/

section Kirillov

variable [PAdicField F] {n : ℕ} [MeasurableSpace (GL (Fin (n + 1)) F)]
  [BorelSpace (GL (Fin (n + 1)) F)] {μ : UnitaryRep (GL (Fin (n + 1)) F)}

/-- The Kirillov model of `μ` contains the function `uk ↦ ξ(u)` on `N_n K₁`, extended by `0`, for
`K₁ ⊂ GL_n` compact open with `ξ = 1` on `N_n ∩ K₁`. -/
private theorem exists_whittakerFn_eq_one (hμ : IsTempered μ) {ψ : NontrivialAddChar F}
    {ℓ : Module.Dual ℂ ↥(smoothVectors μ)} (hℓ : ℓ ∈ whittakerForms ψ μ) (hℓ0 : ℓ ≠ 0)
    {K₁ : Subgroup (GL (Fin n) F)} (hKo : IsOpen (K₁ : Set (GL (Fin n) F)))
    (hKc : IsCompact (K₁ : Set (GL (Fin n) F)))
    (hξ : ∀ u ∈ K₁, ∀ hu : leftCornerGL u 0 ∈ upperUnitriangularGroup (Fin (n + 1)) F,
      (glWhittakerChar ψ n ⟨_, hu⟩ : ℂ) = 1) :
    ∃ w : ↥(smoothVectors μ),
      (∀ k ∈ K₁, whittakerFn ℓ w (leftCornerGL k 0) = 1) ∧
      ∀ g, whittakerFn ℓ w (leftCornerGL g 0) ≠ 0 →
        ∃ u ∈ upperUnitriangularGroup (Fin n) F, ∃ k ∈ K₁, g = u * k := by
  let N := upperUnitriangularGroup (Fin n) F
  have hN : ∀ u : ↥N, leftCornerGL (u : GL (Fin n) F) 0 ∈ _ := fun u =>
    leftCornerGL_mem_upperUnitriangularGroup_iff.2 u.property
  -- `φ(uk) = ξ(u)` on `N_n K₁`, and `φ = 0` elsewhere
  obtain ⟨φ, hφU, hφK, hφ1, hφ0⟩ := exists_equivariant_extension N K₁
    (fun u => (glWhittakerChar ψ n ⟨_, hN u⟩ : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (fun p q e => by
      have h : (⟨_, hN (p * q)⟩ : ↥(upperUnitriangularGroup (Fin (n + 1)) F)) =
          ⟨_, hN p⟩ * ⟨_, hN q⟩ := Subtype.ext (by simp)
      change (glWhittakerChar ψ n ⟨_, hN (p * q)⟩ : ℂ) * e = _ * (_ * e)
      rw [h, map_mul, Circle.coe_mul, mul_assoc]) (v := 1) fun u hu => by simp [hξ _ hu (hN u)]
  have hφs : ∀ g, φ g ≠ 0 → ∃ u ∈ N, ∃ k ∈ K₁, g = u * k := fun g hg => by
    obtain ⟨u, k, hk, h⟩ := not_not.1 (mt (hφ0 g) hg)
    exact ⟨u, u.property, k, hk, h⟩
  obtain ⟨w, hw⟩ := waldspurger2010_kirillov ψ hμ hℓ hℓ0
    (isLocallyConstant_of_mul_right_invariant hKo hφK)
    (fun u hu g => by
      simpa using hφU ⟨u, leftCornerGL_mem_upperUnitriangularGroup_iff.1 hu⟩ g) ⟨K₁, hKc, hφs⟩
  refine ⟨w, fun k hk => ?_, fun g hg => hφs g (hw g ▸ hg)⟩
  rw [hw, ← one_mul k]
  exact (hφ1 1 k hk).trans (by
    change (glWhittakerChar ψ n ⟨_, hN 1⟩ : ℂ) * 1 = 1
    exact (mul_one _).trans (hξ 1 K₁.one_mem (hN 1)))

end Kirillov

section Nonvanishing

variable [PAdicField F] {d : GGPData F} [MeasurableSpace (GL (Fin (d.r + 1)) F)]
  [BorelSpace (GL (Fin (d.r + 1)) F)] {μ : UnitaryRep (GL (Fin (d.r + 1)) F)}
  (hμ : IsTempered μ) (ψ : NontrivialAddChar F)
include hμ

omit [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)] hμ in
/-- A compact open subgroup of `GL_r` whose lift fixes two smooth vectors and on which `ξ̃ = 1`
and `δ = 1`. -/
private theorem exists_compactOpen_mirabLift (ψ : NontrivialAddChar F) {π : UnitaryRep ↥d.G}
    {v v' : π.H} (hv : v ∈ localSmoothVectors F π)
    (hv' : v' ∈ localSmoothVectors F π) :
    ∃ K₁ : Subgroup (GL (Fin d.r) F), IsOpen (K₁ : Set (GL (Fin d.r) F)) ∧
      IsCompact (K₁ : Set (GL (Fin d.r) F)) ∧
      (∀ k ∈ K₁, π.ρ (d.mirabLift k) v = v ∧ π.ρ (d.mirabLift k) v' = v' ∧
        d.mirabWeight k = 1) ∧
      ∀ (u : GL (Fin d.r) F) (hu : u ∈ upperUnitriangularGroup (Fin d.r) F), u ∈ K₁ →
        d.xi ψ.toAddChar ⟨d.mirabLift u, d.mirabLift_mem_H hu⟩ = 1 := by
  rw [localSmoothVectors_of_isUltrametricDist] at hv hv'
  obtain ⟨U, hU, hUv⟩ := (mem_smoothVectors_iff π).1 hv
  obtain ⟨U', hU', hUv'⟩ := (mem_smoothVectors_iff π).1 hv'
  obtain ⟨O, hO, hOξ⟩ := (mem_nhds_subtype _ _ _).1 (d.eventually_xi_eq_one ψ)
  have h1 : d.mirabLift ⁻¹' ((U : Set ↥d.G) ∩ U' ∩ O) ∈ 𝓝 (1 : GL (Fin d.r) F) :=
    d.continuous_mirabLift.continuousAt.preimage_mem_nhds (by
      rw [map_one]
      exact inter_mem (inter_mem (hU.mem_nhds U.one_mem) (hU'.mem_nhds U'.one_mem)) hO)
  have : TotallyDisconnectedSpace (GL (Fin d.r) F) :=
    units_totallyDisconnectedSpace F (Matrix (Fin d.r) (Fin d.r) F)
  obtain ⟨K₁, ho, hc, hK⟩ := exists_compactOpenSubgroup_subset _ h1
  refine ⟨K₁, ho, hc, fun k hk => ⟨hUv _ (hK hk).1.1, hUv' _ (hK hk).1.2,
    d.mirabWeight_eq_one_of_mem_isCompact hc hk⟩,
    fun u hu huK => hOξ (hK huK).2⟩

omit [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)] hμ in
/-- **The integrand of `𝒫¹_{w,w}` for a coefficient of `π`** is `|W(γ)|² |W(γ')|² 𝓛_π(v, v')`, if
`W` is supported on `N_r K₁` and `W = 1` on `K₁`. -/
private theorem expansionFn_matCoeff {χ : CentralCharOn d} (IW : d.IwasawaDatum)
    {π : UnitaryRep ↥d.G} {v v' : π.H} (hf : d.matCoeff π v v' ∈ d.WeakSchwartzChi χ IW)
    {ℓ : Module.Dual ℂ ↥(smoothVectors μ)} (hℓ : ℓ ∈ whittakerForms (ψ.scale (-d.ν)) μ)
    {K₁ : Subgroup (GL (Fin d.r) F)} (hK : ∀ k ∈ K₁, π.ρ (d.mirabLift k) v = v ∧
      π.ρ (d.mirabLift k) v' = v' ∧ d.mirabWeight k = 1) {w : ↥(smoothVectors μ)}
    (hw : ∀ k ∈ K₁, whittakerFn ℓ w (leftCornerGL k 0) = 1)
    (hw0 : ∀ g, whittakerFn ℓ w (leftCornerGL g 0) ≠ 0 →
      ∃ u ∈ upperUnitriangularGroup (Fin d.r) F, ∃ k ∈ K₁, g = u * k) (γ γ' : GL (Fin d.r) F) :
    expansionFn ψ IW w w χ ℓ (d.matCoeff π v v') γ γ' =
      whittakerFn ℓ w (leftCornerGL γ 0) * conj (whittakerFn ℓ w (leftCornerGL γ 0)) *
        (whittakerFn ℓ w (leftCornerGL γ' 0) * conj (whittakerFn ℓ w (leftCornerGL γ' 0)) *
          d.Lpi χ ψ IW π v v') := by
  by_cases h : whittakerFn ℓ w (leftCornerGL γ 0) = 0
  · simp [expansionFn, h]
  by_cases h' : whittakerFn ℓ w (leftCornerGL γ' 0) = 0
  · simp [expansionFn, h']
  have h1 : ∀ u ∈ upperUnitriangularGroup (Fin d.r) F, ∀ k ∈ K₁,
      whittakerFn ℓ w (leftCornerGL (u * k) 0) *
        conj (whittakerFn ℓ w (leftCornerGL (u * k) 0)) = 1 := fun u hu k hk => by
    rw [whittakerFn_mirabLift_mul ψ hℓ w hu, hw k hk, mul_one, Complex.conj_conj]
    exact Circle.coe_conj_mul_self _
  obtain ⟨u, hu, k, hk, rfl⟩ := hw0 γ h
  obtain ⟨u', hu', k', hk', rfl⟩ := hw0 γ' h'
  have h2 : (fun g => d.matCoeff π v v' ((d.mirabLift k)⁻¹ * g * d.mirabLift k')) =
      d.matCoeff π v v' := funext fun g => by
    rw [← matCoeff_rho_rho, (hK k hk).1, (hK k' hk').2.1]
  rw [expansionFn_mul ψ IW w w hℓ hf hu hu', h1 u hu k hk, h1 u' hu' k' hk']
  simp [expansionFn, h2, hw k hk, hw k' hk', (hK k hk).2.2, (hK k' hk').2.2, Lpi]

omit [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)] hμ in
/-- `𝒫¹_{w,w}` of a coefficient of `π` is `C² 𝓛_π(v, v')`, `C = ∫_{N_r\GL_r} |W_w|²`, for `W_w` as
in `expansionFn_matCoeff`. -/
private theorem whittakerExpansion_matCoeff {χ : CentralCharOn d} (IW : d.IwasawaDatum)
    {π : UnitaryRep ↥d.G} {v v' : π.H} (hf : d.matCoeff π v v' ∈ d.WeakSchwartzChi χ IW)
    {ℓ : Module.Dual ℂ ↥(smoothVectors μ)} (hℓ : ℓ ∈ whittakerForms (ψ.scale (-d.ν)) μ)
    {K₁ : Subgroup (GL (Fin d.r) F)} (hK : ∀ k ∈ K₁, π.ρ (d.mirabLift k) v = v ∧
      π.ρ (d.mirabLift k) v' = v' ∧ d.mirabWeight k = 1) {w : ↥(smoothVectors μ)}
    (hw : ∀ k ∈ K₁, whittakerFn ℓ w (leftCornerGL k 0) = 1)
    (hw0 : ∀ g, whittakerFn ℓ w (leftCornerGL g 0) ≠ 0 →
      ∃ u ∈ upperUnitriangularGroup (Fin d.r) F, ∃ k ∈ K₁, g = u * k)
    {m : Measure (CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype)} {C : ℂ}
    (hC : ∫ q, whittakerFn ℓ w (leftCornerGL (CosetSpace.out _ q) 0) *
      conj (whittakerFn ℓ w (leftCornerGL (CosetSpace.out _ q) 0)) ∂m = C) :
    d.whittakerExpansion χ ψ IW m (fun γ => whittakerFn ℓ w (leftCornerGL γ 0))
      (fun γ => whittakerFn ℓ w (leftCornerGL γ 0)) (d.matCoeff π v v') =
        C * (C * d.Lpi χ ψ IW π v v') := by
  refine (integral_congr_ae (.of_forall fun q => integral_congr_ae (.of_forall fun q' =>
    expansionFn_matCoeff ψ IW hf hℓ hK hw hw0 _ _))).trans ?_
  simp only [integral_const_mul, integral_mul_const, hC]

/-- **`𝒫²` of the coefficients of `π` vanishes identically if and only if `𝓛_π` does**
(Beuzart-Plessis, Astérisque 418, the deduction of (7.4.12) from (7.4.14), p. 176; Thesis, (9.3.13)
and (9.3.15)), if `𝒫²` converges on these coefficients.

`hint` is the absolute convergence of `𝒫²` on the coefficients of `π`.  In the sources it is proved:
Beuzart-Plessis (7.4.15), p. 176 (Thesis, (9.3.16)); it follows from Thesis Prop. 8.5.1(iii) for the
pair `(Ṽ, V₁)`.  It is a hypothesis here, and is proved in
`GSpinGGP/TraceFormula/MirabolicInduction.lean` if `H Q̄` is open for the stabilizer `Q̄` of `Z'`
(`integrable_mirabolicIntegral_matCoeff`).  `exists_mirabolicIntegral_ne_zero_iff_of_isOpen` is the
statement with this openness in place of `hint`, and
`exists_mirabolicIntegral_matCoeff_ne_zero_iff` the statement without either.

The vectors `w`, `w'` are smooth in the non-archimedean sense, as in `whittakerForms`; `v`, `v'` are
smooth in the sense of the field. -/
theorem exists_mirabolicIntegral_ne_zero_iff {χ : CentralCharOn d} (IW : d.IwasawaDatum)
    {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π)
    (hint : ∀ w ∈ smoothVectors μ, ∀ w' ∈ smoothVectors μ, ∀ v ∈ localSmoothVectors F π,
      ∀ v' ∈ localSmoothVectors F π, Integrable (fun q : d.auxBar =>
        d.matCoeff π v v' (d.auxToG (Quotient.out q)) *
          ⟪μ.ρ (d.auxProj (Quotient.out q)).1 w', w⟫_ℂ *
          ((√(modularCharacter q : ℝ) : ℝ) : ℂ)) haar) :
    (∃ w ∈ smoothVectors μ, ∃ w' ∈ smoothVectors μ, ∃ v ∈ localSmoothVectors F π,
      ∃ v' ∈ localSmoothVectors F π, d.mirabolicIntegral μ w w' (d.matCoeff π v v') ≠ 0) ↔
      ∃ v ∈ localSmoothVectors F π, ∃ v' ∈ localSmoothVectors F π,
        d.Lpi χ ψ IW π v v' ≠ 0 := by
  borelize (GL (Fin d.r) F)
  have : LocallyCompactSpace ↥(upperUnitriangularGroup (Fin d.r) F) :=
    (isClosed_upperUnitriangularGroup _ _).locallyCompactSpace
  let μU : Measure ↥(upperUnitriangularGroup (Fin d.r) F) := haar
  obtain ⟨m, hm⟩ := exists_isWeilMeasure_unitriangular μU
  have := isMulRightInvariant_unitriangular μU
  -- a Whittaker functional
  obtain ⟨ℓ, hℓ, hℓ0⟩ : ∃ ℓ ∈ whittakerForms (ψ.scale (-d.ν)) μ, ℓ ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((hasModel_iff_multiplicity_ne_zero _ _ _).2 (by
      rw [waldspurger2010_whittaker_line (ψ.scale (-d.ν)) hμ]; exact one_ne_zero))
  obtain ⟨c, hc, h⟩ := exists_mirabolicIntegral_eq hμ ψ hℓ μU hm hℓ0
  have hmem := fun {v v'} hv hv' => d.matCoeff_mem_weakSchwartzChi (e := v) (e' := v') IW hπ hv hv'
  constructor
  · -- if `𝓛_π = 0` the integrand of `𝒫¹` vanishes
    rintro ⟨w, hw, w', hw', v, hv, v', hv', hne⟩
    by_contra! h0
    refine hne ((h χ IW ⟨w, hw⟩ ⟨w', hw'⟩ _ (hmem hv hv') (hint w hw w' hw' v hv v' hv')).trans ?_)
    have h1 : ∀ x y : ↥d.G, d.xiIntegral χ ψ IW
        (fun g => d.matCoeff π v v' (x⁻¹ * g * y)) = 0 := fun x y => by
      simp only [← matCoeff_rho_rho]
      exact h0 _ (rho_mem_localSmoothVectors π hv x) _ (rho_mem_localSmoothVectors π hv' y)
    simp [whittakerExpansion, h1]
  · -- a Whittaker function with small support
    rintro ⟨v, hv, v', hv', hL⟩
    obtain ⟨K₁, hKo, hKc, hK, hξ⟩ := exists_compactOpen_mirabLift ψ hv hv'
    obtain ⟨w, hw, hw0⟩ := exists_whittakerFn_eq_one hμ hℓ hℓ0 hKo hKc fun u hu hu' => by
      have hu0 := leftCornerGL_mem_upperUnitriangularGroup_iff.1 hu'
      rw [← Complex.conj_conj (glWhittakerChar _ _ _ : ℂ), ← d.xi_mirabLift ψ hu0, hξ u hu0 hu,
        map_one]
    refine ⟨w, w.property, w, w.property, v, hv, v', hv', ?_⟩
    obtain ⟨C, hC, hW⟩ := waldspurger2010_lemme_3_7_ii_top (ψ.scale (-d.ν)) hμ hℓ hℓ0 μU hm
    have hw1 : (w : μ.H) ≠ 0 := fun h0 => by
      have h1 := hw 1 K₁.one_mem
      rw [show w = 0 from Subtype.ext h0, whittakerFn, map_zero, map_zero] at h1
      exact zero_ne_one h1
    rw [h χ IW w w _ (hmem hv hv') (hint w w.property w w.property v hv v' hv'),
      whittakerExpansion_matCoeff ψ IW (hmem hv hv') hℓ hK hw hw0 (hW w w).2]
    have h3 : (C * ⟪(w : μ.H), (w : μ.H)⟫_ℂ : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hC.ne') (inner_self_ne_zero.2 hw1)
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (mul_ne_zero h3 (mul_ne_zero h3 hL))

end Nonvanishing

end GGPData

end GSpinGGP
