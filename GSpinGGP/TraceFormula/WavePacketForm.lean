/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.AverageTranslate
import GSpinGGP.Foundations.InvariantForm
import GSpinGGP.Foundations.OrthDecomp
import GSpinGGP.Foundations.SmoothAverageIntegral
import GSpinGGP.TraceFormula.ConeTorus
import GSpinGGP.TraceFormula.InducedRankOne
import GSpinGGP.TraceFormula.KernelBound
import GSpinGGP.TraceFormula.TemperedAsymptotics

/-!
# Pairing an equivariant form with Schwartz functions and wave packets (Thesis §9.4)

Let `π` be an admissible representation weakly contained in `L²(G)` with central character `χ` on
`A_G(F)`, `ℓ ∈ Hom_H(π^∞, ξ)`, `e ∈ π^∞` and `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)`.

* `integrable_form_mul_schwartz` (Thesis (9.4.1); Beuzart-Plessis, Astérisque 418, (7.5.1)):
  `∫_{A_G\G} ℓ(π(g) e) f(g) dg` converges absolutely.
* `integral_form_mul_schwartz_eq_HGQuot` (Beuzart-Plessis §7.5, p. 182): it equals
  `∫_{H\G/A_G} ℓ(π(x) e) 𝒫_{H,ξ}(R(x) f) dx`.

* `integral_form_mul_eq_apply` (Thesis (9.4.4); Beuzart-Plessis (7.5.4)): it equals `ℓ(π(f) e)`.

Let `f_T` be the wave packet `∫_{chiTorus} μ(ν) Trace(π_ν(g⁻¹) T_ν) dν` of a section `T` over the
slice of a family `π_ν = i_P^G(σ_ν)` with `σ` square-integrable.

* `xiIntegral_wavePacketChi`, `xiIntegral_wavePacketChi_translate` (Thesis Lemma 9.2.3(iv) and
  (9.4.5); Beuzart-Plessis, Lemma 7.2.2(iv) and (7.5.5)):
  `𝒫_{H,ξ}(R(x) f_T) = ∫_{chiTorus} μ(ν) 𝓛_{π_ν}(T_ν π_ν(x⁻¹)) dν`.
* `form_apply_eq_integral_LpiOp` (Thesis (9.4.6); Beuzart-Plessis (7.5.6)): for `π₀ ⊆ i_P^G(σ)` the
  value `ℓ(T₀ e)` is an integral over `H\G/A_G` and `chiTorus` of values of `𝓛_{π_ν}`.

**Three cases.**  Everything here is for `F` `p`-adic.  The statements over `ℝ` are those of
Beuzart-Plessis §7.2 and §7.5 with `π^∞` the space of smooth vectors, `𝒞` the
Harish-Chandra–Schwartz space for all derivatives and the compact group `chiTorus` replaced by the
vector space `i(a_M^G)^*`; they need the archimedean form of the bound `exists_norm_form_le` and
Schwartz sections `T`.
-/

open MeasureTheory Topology Filter Module

open scoped InnerProductSpace ContDiff

noncomputable section

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

section Unfolding

variable {d : GGPData F} {χ : CentralCharOn d} {IW : d.IwasawaDatum} {π : UnitaryRep ↥d.G}

/-- `g ↦ ℓ(π(g) e) f(g)` is right `A_G(F)`-invariant. -/
private theorem form_mul_schwartz_mul_AG (hπ : d.IsTemperedChi χ π)
    (ℓ : Module.Dual ℂ ↥(localSmoothVectors F π)) (e : ↥(localSmoothVectors F π))
    {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) (g a : ↥d.G) (ha : a ∈ d.AG) :
    ℓ (localSmoothAction F π (g * a) e) * f (g * a) = ℓ (localSmoothAction F π g e) * f g := by
  have h1 : localSmoothAction F π (g * a) e =
      ((χ.toHom ⟨a, ha⟩ : Circle) : ℂ) • localSmoothAction F π g e := by
    refine Subtype.ext ?_
    have h2 := DFunLike.congr_fun (hπ.hasCentralChar ⟨a, ha⟩) (e : π.H)
    change π.ρ (g * a) (e : π.H) = _ • π.ρ g (e : π.H)
    rw [map_mul]
    change π.ρ g (π.ρ a (e : π.H)) = _
    rw [show π.ρ a (e : π.H) = ((χ.toHom ⟨a, ha⟩ : Circle) : ℂ) • (e : π.H) from h2, map_smul]
  have h3 : f (g * a) = (((χ.toHom ⟨a, ha⟩)⁻¹ : Circle) : ℂ) * f g := by
    rw [Subgroup.mem_center_iff.1 (d.AG_le_center ha) g]
    exact hf.1 ⟨a, ha⟩ g
  rw [h1, h3, map_smul, smul_eq_mul, Circle.coe_inv]
  field_simp [Circle.coe_ne_zero]

/-- `g ↦ ℓ(π(g) e) f(g)` is continuous (locally constant). -/
private theorem continuous_form_mul_schwartz (ℓ : Module.Dual ℂ ↥(localSmoothVectors F π))
    (e : ↥(localSmoothVectors F π)) {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) :
    Continuous fun g => ℓ (localSmoothAction F π g e) * f g := by
  obtain ⟨⟨K', hK'o, -, hbi⟩, -⟩ := (d.mem_HCSchwartzChi_iff χ).1 hf
  have he : (e : π.H) ∈ smoothVectors π :=
    (localSmoothVectors_of_isUltrametricDist (F := F) π).le e.property
  obtain ⟨U, hUo, hU⟩ := (mem_smoothVectors_iff π).1 he
  refine (isLocallyConstant_of_mul_right_invariant (K := K' ⊓ U) (hK'o.inter hUo)
    fun x k hk => ?_).continuous
  have h1 : localSmoothAction F π k e = e := Subtype.ext (hU k hk.2)
  rw [localSmoothAction_mul, h1, (hbi k hk.1 x).2]

/-- The function `q ↦ ℓ(π(q) e) f(q)` on `G(F)/A_G(F)` at the class of `g`. -/
theorem form_mul_schwartz_out_mk (hπ : d.IsTemperedChi χ π)
    (ℓ : Module.Dual ℂ ↥(localSmoothVectors F π)) (e : ↥(localSmoothVectors F π))
    {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) (g : ↥d.G) :
    ℓ (localSmoothAction F π (Quotient.out (QuotientGroup.mk g : d.GmodAG)) e) *
        f (Quotient.out (QuotientGroup.mk g : d.GmodAG)) =
      ℓ (localSmoothAction F π g e) * f g :=
  comp_out_mk_of_invariant d.AG (f := fun g => ℓ (localSmoothAction F π g e) * f g)
    (form_mul_schwartz_mul_AG (χ := χ) (IW := IW) (π := π) hπ ℓ e hf) g

private theorem continuous_form_mul_schwartz_out (hπ : d.IsTemperedChi χ π)
    (ℓ : Module.Dual ℂ ↥(localSmoothVectors F π)) (e : ↥(localSmoothVectors F π))
    {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) :
    Continuous fun q : d.GmodAG =>
      ℓ (localSmoothAction F π (Quotient.out q) e) * f (Quotient.out q) :=
  continuous_comp_out_of_invariant d.AG (f := fun g => ℓ (localSmoothAction F π g e) * f g)
    (continuous_form_mul_schwartz (χ := χ) (IW := IW) (π := π) ℓ e hf)
    (form_mul_schwartz_mul_AG (χ := χ) (IW := IW) (π := π) hπ ℓ e hf)

/-- The `H(F)`-equivariance of the integrand along a fibre of `A_G\G → H\G/A_G`. -/
private theorem form_mul_schwartz_fibre (ψ : NontrivialAddChar F) (hπ : d.IsTemperedChi χ π)
    {ℓ : Module.Dual ℂ ↥(localSmoothVectors F π)}
    (hℓ : ℓ ∈ localEquivariantForms F π d.H (d.xi ψ.toAddChar))
    (e : ↥(localSmoothVectors F π)) {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW)
    (x : d.HGQuot) (s : d.HmodAGH) :
    ℓ (localSmoothAction F π (Quotient.out (d.toGmodAG s * CosetSpace.out d.toGmodAG x)) e) *
        f (Quotient.out (d.toGmodAG s * CosetSpace.out d.toGmodAG x)) =
      ℓ (localSmoothAction F π (d.repHG x) e) *
        (f ((Quotient.out s : ↥d.H) * d.repHG x) * d.xi ψ.toAddChar (Quotient.out s)) := by
  have h1 : d.toGmodAG s * CosetSpace.out d.toGmodAG x =
      QuotientGroup.mk (((Quotient.out s : ↥d.H) : ↥d.G) * d.repHG x) := by
    rw [QuotientGroup.mk_mul, ← d.toGmodAG_mk, QuotientGroup.out_eq', GGPData.repHG,
      QuotientGroup.out_eq']
  rw [h1, form_mul_schwartz_out_mk (χ := χ) (IW := IW) (π := π) hπ ℓ e hf,
    localSmoothAction_mul, hℓ.1]
  ring

/-- **Thesis (9.4.1)** (Beuzart-Plessis, Astérisque 418, (7.5.1)): absolute convergence of
`∫_{A_G\G} ℓ(π(g) e) f(g) dg` for `π` admissible, weakly contained in `L²(G)` and with central
character `χ`, `ℓ ∈ Hom_H(π^∞, ξ)`, `e ∈ π^∞`, `f ∈ 𝒞(A_G\G, χ⁻¹)`.

Three cases: `F` `p`-adic; over `ℝ` the same statement is Beuzart-Plessis (7.5.1). -/
theorem integrable_form_mul_schwartz (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hπ : d.IsTemperedChi χ π) (hadm : IsAdmissible π)
    {ℓ : Module.Dual ℂ ↥(localSmoothVectors F π)}
    (hℓ : ℓ ∈ localEquivariantForms F π d.H (d.xi ψ.toAddChar))
    (e : ↥(localSmoothVectors F π)) {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) :
    Integrable (fun q : d.GmodAG =>
      ℓ (localSmoothAction F π (Quotient.out q) e) * f (Quotient.out q)) d.measGmodAG := by
  have hcont := continuous_form_mul_schwartz_out (χ := χ) (IW := IW) (π := π) hπ ℓ e hf
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  -- the bounds of the two factors and of the fibre integral
  obtain ⟨⟨K', hK'o, hK'c, -⟩, -⟩ := (d.mem_HCSchwartzChi_iff χ).1 hf
  have hC₀' : (interior (K' : Set ↥d.G)).Nonempty :=
    ⟨1, mem_interior_iff_mem_nhds.2 (hK'o.mem_nhds K'.one_mem)⟩
  obtain ⟨U, hUo, hU⟩ := (mem_smoothVectors_iff π).1
    ((localSmoothVectors_of_isUltrametricDist (F := F) π).le e.property)
  obtain ⟨m, hm⟩ := GGPData.exists_norm_form_le hK'c hC₀' ψ
  obtain ⟨A, hA, hform⟩ := hm π hπ.weaklyContainedIn hadm ℓ hℓ U hUo
  obtain ⟨d₀, -, hint⟩ := d.prop_6_7_1_iii (K' : Set ↥d.G) hK'c hC₀'
  obtain ⟨D, C, hC, hfib⟩ := GGPData.exists_lintegralH_mul_le (K' : Set ↥d.G) hK'c hC₀' IW
    (m + ⌈d₀⌉₊)
  set B : ℝ := A * ‖(e : π.H)‖ * d.schwartzSeminorm IW D f with hB
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hA (norm_nonneg _)) (d.schwartzSeminorm_nonneg IW D f)
  -- unfold along `H\G/A_G`
  have := d.isMulRightInvariant_haar_HmodAGH
  rw [hasFiniteIntegral_iff_eNorm, d.weilMeasureHG_spec.lintegral_eq_of_measurable
    d.isClosedEmbedding_toGmodAG hcont.eNorm.measurable]
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_)
    ((hint.const_mul (B * C)).lintegral_lt_top)
  set X := d.xiHG (K' : Set ↥d.G) x
  set σ := d.logNormHG x
  have hX : 0 ≤ X := d.xiHG_nonneg _ x
  have hσ : 1 ≤ σ := d.one_le_logNormHG x
  have hσ0 : 0 < σ := zero_lt_one.trans_le hσ
  have hpt : ∀ s : d.HmodAGH,
      ‖ℓ (localSmoothAction F π (Quotient.out (d.toGmodAG s * CosetSpace.out d.toGmodAG x)) e) *
        f (Quotient.out (d.toGmodAG s * CosetSpace.out d.toGmodAG x))‖ₑ ≤
      ENNReal.ofReal (B * X * σ ^ m) *
        ENNReal.ofReal (IW.weight D ((Quotient.out s : ↥d.H) * d.repHG x)) := fun s => by
    rw [form_mul_schwartz_fibre (χ := χ) (IW := IW) (π := π) ψ hπ hℓ e hf, ← ofReal_norm,
      ← ENNReal.ofReal_mul (by positivity),
      norm_mul, norm_mul, GGPData.norm_xi, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hform e hU (d.repHG x)
    rw [d.mkHG_repHG] at h1
    have h2 := GGPData.norm_le_schwartzSeminorm_mul_weight (χ := χ) (IW := IW) hf D
      ((Quotient.out s : ↥d.H) * d.repHG x)
    refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [hB]; ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h3 := hfib (d.repHG x)
  rw [d.mkHG_repHG] at h3
  refine (mul_le_mul' le_rfl h3).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : σ ^ m * (σ ^ (m + ⌈d₀⌉₊))⁻¹ ≤ σ ^ (-d₀) := by
    rw [pow_add, mul_inv, mul_inv_cancel_left₀ (pow_pos hσ0 m).ne', Real.rpow_neg hσ0.le,
      ← Real.rpow_natCast]
    exact inv_anti₀ (Real.rpow_pos_of_pos hσ0 _)
      (Real.rpow_le_rpow_of_exponent_le hσ (Nat.le_ceil d₀))
  calc B * X * σ ^ m * (C * X * (σ ^ (m + ⌈d₀⌉₊))⁻¹)
      = B * C * X ^ 2 * (σ ^ m * (σ ^ (m + ⌈d₀⌉₊))⁻¹) := by ring
    _ ≤ B * C * X ^ 2 * σ ^ (-d₀) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- **Weil unfolding of Thesis (9.4.1)** (Beuzart-Plessis, Astérisque 418, §7.5, p. 182):
`∫_{A_G\G} ℓ(π(g) e) f(g) dg = ∫_{H\G/A_G} ℓ(π(x) e) 𝒫_{H,ξ}(R(x) f) dx`.

Three cases: `F` `p`-adic; over `ℝ` the same identity holds by the same unfolding. -/
theorem integral_form_mul_schwartz_eq_HGQuot (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hπ : d.IsTemperedChi χ π) (hadm : IsAdmissible π)
    {ℓ : Module.Dual ℂ ↥(localSmoothVectors F π)}
    (hℓ : ℓ ∈ localEquivariantForms F π d.H (d.xi ψ.toAddChar))
    (e : ↥(localSmoothVectors F π)) {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) :
    ∫ q : d.GmodAG,
        ℓ (localSmoothAction F π (Quotient.out q) e) * f (Quotient.out q) ∂d.measGmodAG =
      ∫ x : d.HGQuot, ℓ (localSmoothAction F π (d.repHG x) e) *
        d.xiIntegral χ ψ IW (fun g => f (g * d.repHG x)) ∂d.weilMeasureHG := by
  have := d.isMulRightInvariant_haar_HmodAGH
  rw [(d.weilMeasureHG_spec.integrable_fibre_and_integral_eq d.isClosedEmbedding_toGmodAG
    (integrable_form_mul_schwartz (χ := χ) (π := π) ψ IW hπ hadm hℓ e hf)).2.2]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have htr : (fun g => f (g * d.repHG x)) ∈ d.HCSchwartzChi χ IW := by
    simpa using d.translate_mem_HCSchwartzChi hf 1 (d.repHG x)
  simp only [form_mul_schwartz_fibre (χ := χ) (IW := IW) (π := π) ψ hπ hℓ e hf]
  rw [integral_const_mul, GGPData.xiIntegral_eq_integral_of_exists
    (d.existsUnique_isXiExtension χ ψ IW).exists htr]

end Unfolding

section Action

variable {d : GGPData F} {χ : CentralCharOn d} {IW : d.IwasawaDatum} {π : UnitaryRep ↥d.G}

/-- **The average of `ℓ` over a compact open subgroup `K'` is an inner product**: there is
`w ∈ π^{K'}` with `⨍_{K'} ℓ(π(k) v) dk = ⟪w, v⟫` for every `v ∈ π^∞`. -/
private theorem exists_average_form_eq_inner (hadm : IsAdmissible π) {K' : Subgroup ↥d.G}
    [CompactSpace ↥K'] (hK'o : IsOpen (K' : Set ↥d.G))
    (ℓ : Module.Dual ℂ ↥(localSmoothVectors F π)) :
    ∃ w ∈ fixedSpace π K', ∀ v : ↥(localSmoothVectors F π),
      ⨍ k : ↥K', ℓ (localSmoothAction F π k v) ∂(Measure.haar : Measure ↥K') =
        ⟪w, (v : π.H)⟫_ℂ := by
  have hK'c : IsCompact (K' : Set ↥d.G) := isCompact_iff_compactSpace.2 inferInstance
  have hμ : (Measure.haar : Measure ↥K').IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure _
  let ε := LinearEquiv.ofEq _ _ (localSmoothVectors_of_isUltrametricDist (F := F) π).symm
  let σ : Representation ℂ ↥K' ↥(smoothVectors π) := (smoothRep π).comp K'.subtype
  have hU := TauCeti.hasUnitProOrder_of_algebra (A := ℂ) (U := ↥K') ℚ
  obtain ⟨w, hw, h⟩ := exists_inner_eq_of_forall_rho π hadm hK'o hK'c
    ((ℓ ∘ₗ ε.toLinearMap) ∘ₗ σ.smoothAverage hU)
  refine ⟨w, hw, fun v => ?_⟩
  refine Eq.trans ?_ (h (ε.symm v) fun k hk u hu => ?_)
  · exact (Representation.map_smoothAverage_eq_average Measure.haar σ hU (ℓ ∘ₗ ε.toLinearMap)
      (ε.symm v)).symm
  · have h1 : u = σ ⟨k, hk⟩ (ε.symm v) := Subtype.ext hu
    rw [h1, LinearMap.comp_apply, LinearMap.comp_apply, σ.smoothAverage_apply_apply hU]
    rfl

/-- **Thesis (9.4.4)** (Beuzart-Plessis, Astérisque 418, (7.5.4)), `p`-adic form: for
`f ∈ 𝒞(A_G\G, χ⁻¹)` left invariant under a compact open subgroup `K'` and `u ∈ π^{K'}`
representing `π(f) e`, `∫_{A_G\G} ℓ(π(g) e) f(g) dg = ℓ(u)`.

Proof: by invariance of `dg` and of `f` the form `ℓ` may be replaced by its average over `K'`,
which is the inner product with a vector of `π^{K'}`.

Three cases: `F` `p`-adic; over `ℝ` the identity is Beuzart-Plessis (7.5.4), where compact open
subgroups are replaced by the theorem of Dixmier–Malliavin. -/
theorem integral_form_mul_eq_apply (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hπ : d.IsTemperedChi χ π) (hadm : IsAdmissible π)
    {ℓ : Module.Dual ℂ ↥(localSmoothVectors F π)}
    (hℓ : ℓ ∈ localEquivariantForms F π d.H (d.xi ψ.toAddChar))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G))
    {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) (hfL : ∀ k ∈ K', ∀ g, f (k * g) = f g)
    (e u : ↥(localSmoothVectors F π)) (hu : (u : π.H) ∈ fixedSpace π K')
    (hact : ∀ w ∈ localSmoothVectors F π,
      ∫ q : d.GmodAG, f (Quotient.out q) * ⟪w, π.ρ (Quotient.out q) e⟫_ℂ ∂d.measGmodAG =
        ⟪w, (u : π.H)⟫_ℂ) :
    ∫ q : d.GmodAG,
        ℓ (localSmoothAction F π (Quotient.out q) e) * f (Quotient.out q) ∂d.measGmodAG =
      ℓ u := by
  have : CompactSpace ↥K' := isCompact_iff_compactSpace.1 hK'c
  have : MeasurableMul₂ d.GmodAG := ContinuousMul.measurableMul₂
  obtain ⟨w, hw, hav⟩ := exists_average_form_eq_inner (π := π) hadm hK'o ℓ
  have hws : w ∈ localSmoothVectors F π :=
    (localSmoothVectors_of_isUltrametricDist (F := F) π).ge (fixedSpace_le_smoothVectors π hK'o hw)
  -- `ℓ(u) = ⟪w, u⟫`, since `u` is fixed by `K'`
  have hlu : ⟪w, (u : π.H)⟫_ℂ = ℓ u := by
    rw [← hav u]
    have h1 : ∀ k : ↥K', localSmoothAction F π k u = u := fun k => Subtype.ext (hu k k.2)
    simp only [h1]
    exact average_const _ _
  have hj : Measurable fun k : ↥K' => (QuotientGroup.mk (k : ↥d.G) : d.GmodAG) :=
    (QuotientGroup.continuous_mk.comp continuous_subtypeVal).measurable
  rw [integral_eq_integral_average_mul_left (Measure.haar : Measure ↥K') d.measGmodAG hj
    (integrable_form_mul_schwartz (χ := χ) (π := π) ψ IW hπ hadm hℓ e hf), ← hlu, ← hact w hws]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have h2 (k : ↥K') : ℓ (localSmoothAction F π
        (Quotient.out ((QuotientGroup.mk (k : ↥d.G) : d.GmodAG) * q)) e) *
        f (Quotient.out ((QuotientGroup.mk (k : ↥d.G) : d.GmodAG) * q)) =
      f (Quotient.out q) • ℓ (localSmoothAction F π k
        (localSmoothAction F π (Quotient.out q) e)) := by
    have h3 : (QuotientGroup.mk (k : ↥d.G) : d.GmodAG) * q =
        QuotientGroup.mk ((k : ↥d.G) * Quotient.out q) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
    rw [h3, form_mul_schwartz_out_mk (χ := χ) (IW := IW) (π := π) hπ ℓ e hf, localSmoothAction_mul,
      hfL k k.2, smul_eq_mul, mul_comm]
  simp only [h2]
  rw [average_eq, integral_smul, smul_comm, ← average_eq, hav, smul_eq_mul]
  rfl

end Action

/-- `Trace(π(g⁻¹) S π(x⁻¹)) = Trace(π((g x)⁻¹) S)`. -/
private theorem hilbertTrace_rho_comp_rho_inv {G : Type*} [Group G] [TopologicalSpace G]
    (π : UnitaryRep G) (S : π.H →L[ℂ] π.H) (g x : G) :
    hilbertTrace (π.ρ g⁻¹ ∘L S ∘L π.ρ x⁻¹) = hilbertTrace (π.ρ (g * x)⁻¹ ∘L S) := by
  have hinv (k : G) : π.ρ k⁻¹ ∘L π.ρ k = ContinuousLinearMap.id ℂ π.H := by
    change π.ρ k⁻¹ * π.ρ k = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  let U : π.H ≃L[ℂ] π.H := .ofContinuousLinearMap (π.ρ x⁻¹) (π.ρ x) (hinv x)
    (by simpa only [inv_inv] using hinv x⁻¹)
  -- `π((g x)⁻¹) S = π(x⁻¹) (π(g⁻¹) S π(x⁻¹)) π(x)`
  refine (hilbertTrace_conj U (π.ρ g⁻¹ ∘L S ∘L π.ρ x⁻¹)).symm.trans (congrArg hilbertTrace ?_)
  have h1 : π.ρ (g * x)⁻¹ = π.ρ x⁻¹ ∘L π.ρ g⁻¹ := by rw [mul_inv_rev, map_mul]; rfl
  have h2 : S = S ∘L (π.ρ x⁻¹ ∘L π.ρ x) := by rw [hinv]; rfl
  rw [h1]
  exact (congrArg (fun R => (π.ρ x⁻¹ ∘L π.ρ g⁻¹) ∘L R) h2).symm

namespace GGPData

variable {d : GGPData F}

namespace ReducedLeviDatum

variable (L : d.ReducedLeviDatum) {X : Type*} [TopologicalSpace X] {Ψ : L.aMDual → X}

/-- A function that is continuous along the translates `ν + (a_M^G)^*`, `ν ∈ L.chiSlice`, is
continuous on the slice: the slice is a discrete union of such translates. -/
theorem continuousOn_chiSlice
    (h : ∀ ν ∈ L.chiSlice, Continuous fun x : ↥L.aMGDual => Ψ (ν + x)) :
    ContinuousOn Ψ L.chiSlice := by
  intro ν hν
  have hcp : Continuous L.centralPart := L.centralPart.continuous_of_finiteDimensional
  let p : ↥L.chiSlice → ↥L.centralLattice := fun ν' =>
    ⟨L.centralPart ν', L.centralPart_mem_centralLattice ν'.2⟩
  have hp : Continuous p := (hcp.comp continuous_subtypeVal).subtype_mk _
  let y : ↥L.chiSlice → ↥L.aMGDual := fun ν' =>
    ⟨(ν' - ν) - L.centralPart (ν' - ν), L.sub_centralPart_mem _⟩
  have hsub : Continuous fun ν' : ↥L.chiSlice => (ν' : L.aMDual) - ν :=
    continuous_subtypeVal.sub continuous_const
  have hy : Continuous y := (hsub.sub (hcp.comp hsub)).subtype_mk _
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hν]
  refine ((h ν hν).comp hy).continuousAt.congr ?_
  have h2 : ∀ᶠ ν' in 𝓝 (⟨ν, hν⟩ : ↥L.chiSlice), p ν' = p ⟨ν, hν⟩ :=
    hp.continuousAt.eventually ((isOpen_discrete {p ⟨ν, hν⟩}).mem_nhds rfl)
  filter_upwards [h2] with ν' h3
  have h4 : L.centralPart ν' = L.centralPart ν := congrArg Subtype.val h3
  change Ψ (ν + ((ν' : L.aMDual) - ν - L.centralPart (ν' - ν))) = Ψ ν'
  rw [map_sub, h4, sub_self, sub_zero, add_sub_cancel]

/-- A function on the slice that is continuous and invariant under `𝒜^∨_{M,F}` defines a continuous
function on `L.chiTorus`. -/
theorem continuous_chiTorus_out (hΨ : ContinuousOn Ψ L.chiSlice)
    (hper : ∀ ν ∈ L.chiSlice, ∀ γ ∈ L.dualLattice, Ψ (ν + γ) = Ψ ν) :
    Continuous fun q : ↥L.chiTorus => Ψ (q : L.iaMF).out := by
  have hq : IsOpenQuotientMap ((L.chiTorus : Set L.iaMF).restrictPreimage
      (QuotientAddGroup.mk : L.aMDual → L.iaMF)) :=
    QuotientAddGroup.isOpenQuotientMap_mk.restrictPreimage _
  refine hq.isQuotientMap.continuous_iff.2 ?_
  have hmem (ν : (QuotientAddGroup.mk : L.aMDual → L.iaMF) ⁻¹' (L.chiTorus : Set L.iaMF)) :
      (ν : L.aMDual) ∈ L.chiSlice := L.mk_mem_chiTorus_iff.1 ν.2
  refine (hΨ.comp_continuous continuous_subtypeVal hmem).congr fun ν => ?_
  obtain ⟨γ, hγ⟩ := QuotientAddGroup.mk_out_eq_add L.dualLattice (ν : L.aMDual)
  change Ψ ν = Ψ (QuotientAddGroup.mk (ν : L.aMDual) : L.iaMF).out
  rw [hγ, hper ν (hmem ν) γ γ.2]

end ReducedLeviDatum

namespace ParIndData

variable {D : d.ParIndData} {L : d.ReducedLeviDatum} {hL : d.IsLevi D.FW D.FV L.M}
  {χ : CentralCharOn d} {T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}

/-- The representations `π_ν`, `ν ∈ L.chiSlice`, are tempered with central character `χ`. -/
private theorem isTemperedChi_unramTwist (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {ν : L.aMDual} (hν : ν ∈ L.chiSlice) :
    d.IsTemperedChi χ (d.parInd (D.unramTwist L hL ν)) :=
  ⟨weaklyContainedIn_parInd _ ((D.unramTwist L hL ν).weaklyContainedIn_σ_of_isSquareIntegrable L hL
    (isSquareIntegrable_leviRep_unramTwist hsq ν)), hasCentralChar_of_mem_chiSlice hχ hν⟩

/-- The functions `g ↦ Trace(π_ν(g⁻¹) T_ν)` for `ν ∈ L.chiSlice` are bi-invariant under one compact
open subgroup, lie in `𝒞^w`, and are bounded by `C ‖T_ν‖ Ξ^G` with `C` independent of `ν`. -/
private theorem exists_hilbertTrace_bound (IW : d.IwasawaDatum)
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    (hT_bi : D.IsBiInvariantSectionOn L hL L.chiSlice K' T) :
    ∃ K ≤ K', IsOpen (K : Set ↥d.G) ∧ IsCompact (K : Set ↥d.G) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ν ∈ L.chiSlice,
        let t := fun g : ↥d.G => hilbertTrace ((d.parInd (D.unramTwist L hL ν)).ρ g⁻¹ ∘L
          D.twistConj L hL ν (T ν))
        IsBiInvariant K t ∧ t ∈ d.WeakSchwartzChi χ IW ∧ ∀ g, ‖t g‖ ≤ C * ‖T ν‖ * IW.xiHC g := by
  obtain ⟨K, hKK', hKo, hKc, hK, n, b, hb, hb1, htr⟩ := exists_hilbertTrace_compactRho_eq_sum
    (isAdmissible_parInd_of_isSquareIntegrable hsq) hK'o hT_bi
  obtain ⟨C, hC, hCb⟩ := d.exists_weakSeminorm_matCoeff_le IW hKo
  refine ⟨K, hKK', hKo, hKc, n * C, by positivity, fun ν hν => ?_⟩
  let πν := d.parInd (D.unramTwist L hL ν)
  let A := D.twistEquiv L hL ν
  have hfix : ∀ v ∈ fixedSpace (d.parInd D) K, A v ∈ fixedSpace πν K := fun v hv k hk => by
    rw [← D.twistEquiv_compactRho L hL ν k v, hK ν k hk, hv k hk]
  have hTb (i : Fin n) : T ν (b i) ∈ fixedSpace (d.parInd D) K := fun k hk => by
    rw [← hK ν k hk]
    exact DFunLike.congr_fun ((isBiInvariantSectionOn_iff.1 hT_bi) ν hν k (hKK' hk)).1 (b i)
  have hsum : (fun g : ↥d.G => hilbertTrace (πν.ρ g⁻¹ ∘L D.twistConj L hL ν (T ν))) =
      ∑ i, d.matCoeff πν (A (T ν (b i))) (A (b i)) := by
    funext g
    rw [hilbertTrace_twistConj, htr ν hν, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [d.matCoeff_eq_inner_inv, ← D.twistEquiv_compactRho L hL ν,
      LinearIsometryEquiv.inner_map_map]
  have hs : fixedSpace πν K ≤ localSmoothVectors F πν :=
    (fixedSpace_le_smoothVectors πν hKo).trans (localSmoothVectors_of_isUltrametricDist πν).ge
  have htemp := isTemperedChi_unramTwist hsq hχ hν
  refine ⟨?_, ?_, fun g => ?_⟩
  · intro k hk g
    have h1 (i : Fin n) := d.isBiInvariant_matCoeff (hfix _ (hTb i)) (hfix _ (hb i)) k hk g
    have h2 (g : ↥d.G) := congrFun hsum g
    simp only [Finset.sum_apply] at h2
    change hilbertTrace _ = hilbertTrace _ ∧ hilbertTrace _ = hilbertTrace _
    exact ⟨(h2 _).trans ((Finset.sum_congr rfl fun i _ => (h1 i).1).trans (h2 _).symm),
      (h2 _).trans ((Finset.sum_congr rfl fun i _ => (h1 i).2).trans (h2 _).symm)⟩
  · refine hsum ▸ Submodule.sum_mem _ fun i _ => ?_
    exact d.matCoeff_mem_weakSchwartzChi IW htemp (hs (hfix _ (hTb i))) (hs (hfix _ (hb i)))
  · have hΞ : 0 ≤ IW.xiHC g := IW.toIwasawaDecomp.xi_nonneg g
    have h3 (i : Fin n) : ‖d.matCoeff πν (A (T ν (b i))) (A (b i)) g‖ ≤ C * ‖T ν‖ * IW.xiHC g := by
      obtain ⟨h4, h5⟩ := hCb πν htemp.weaklyContainedIn _ (hfix _ (hTb i)) _ (hfix _ (hb i))
      refine (h4.norm_le g).trans ?_
      rw [pow_zero, mul_one]
      refine mul_le_mul_of_nonneg_right (h5.trans ?_) hΞ
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hb1, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ hC
      simpa only [hb1, mul_one] using (T ν).le_opNorm (b i)
    refine (congrArg norm (congrFun hsum g)).trans_le ?_
    rw [Finset.sum_apply]
    refine (norm_sum_le_of_le _ fun i _ => h3 i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- A wave packet is bi-invariant under `K` if `g ↦ Trace(π_ν(g⁻¹) T_ν)` is for all `ν` in the
slice. -/
private theorem isBiInvariant_wavePacketChi (μ : L.aMDual → ℝ) {K : Subgroup ↥d.G}
    (h : ∀ ν ∈ L.chiSlice, IsBiInvariant K fun g : ↥d.G =>
      hilbertTrace ((d.parInd (D.unramTwist L hL ν)).ρ g⁻¹ ∘L D.twistConj L hL ν (T ν))) :
    IsBiInvariant K (D.wavePacketChi L hL μ T) := fun k hk g => by
  have hout (q : ↥L.chiTorus) := h _ (L.mem_chiTorus_iff.1 q.2) k hk g
  exact ⟨integral_congr_ae (.of_forall fun q => congrArg _ (hout q).1),
    integral_congr_ae (.of_forall fun q => congrArg _ (hout q).2)⟩

/-- `h ↦ Trace(π_ν(h⁻¹) T_ν) ξ(h)` on `H(F)/A_{G,H}(F)` is continuous, for a function in `𝒞^w` in
place of the trace. -/
private theorem continuous_mul_xi_out {IW : d.IwasawaDatum} (ψ : NontrivialAddChar F)
    {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) :
    Continuous fun q : d.HmodAGH =>
      f (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q) := by
  obtain ⟨⟨K', hK'o, -, hK'⟩, hχ, -⟩ := mem_weakSchwartzChi_iff.1 hf
  have hfc : Continuous f :=
    (isLocallyConstant_of_mul_right_invariant hK'o fun x k hk => (hK' k hk x).2).continuous
  refine continuous_comp_out_of_invariant d.AGHinH
    (f := fun h : ↥d.H => f h * d.xi ψ.toAddChar h)
    ((hfc.comp continuous_subtypeVal).mul (d.continuous_xi ψ)) fun h s hs => ?_
  have h1 : ((h * s : ↥d.H) : ↥d.G) = ((⟨(s : ↥d.G), d.AGH_le_AG hs⟩ : ↥d.AG) : ↥d.G) * h :=
    Subgroup.mem_center_iff.1 (d.AGH_le_center hs) h
  have h2 : d.xi ψ.toAddChar (h * s) = d.xi ψ.toAddChar h := by
    rw [xi, xi, d.lam_mul, d.lam_eq_zero_of_mem_AGH hs, add_zero]
  have h3 : χ.toHom ⟨(s : ↥d.G), d.AGH_le_AG hs⟩ = 1 := χ.trivial_AGH _ hs
  rw [h2, h1, hχ, h3, inv_one, Circle.coe_one, one_mul]

/-- **Thesis Lemma 9.2.3(iv)** (Beuzart-Plessis, Astérisque 418, Lemma 7.2.2(iv)) on one component,
at `x = 1`: `𝒫_{H,ξ}(f_T) = ∫_{chiTorus} μ(ν) 𝓛_{π_ν}(T_ν) dν`.  The section `T` only needs to be
invariant under `𝒜^∨_{M,F}`, not under all intertwining operators.

Proof: both `ξ`-integrals are truncated integrals with one truncation radius
(`exists_xiIntegral_eq_xiTrunc`), and the two integrals over a truncated set and over the compact
group `chiTorus` may be interchanged. -/
theorem xiIntegral_wavePacketChi (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {μ : L.aMDual → ℝ} (hμ : Continuous μ)
    (hμL : ∀ ν, ∀ γ ∈ L.dualLattice, μ (ν + γ) = μ ν)
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    (hT_cont : ∀ ν ∈ L.chiSlice, Continuous fun x : ↥L.aMGDual => T (ν + x))
    (hT_bi : D.IsBiInvariantSectionOn L hL L.chiSlice K' T)
    (hT_per : ∀ ν ∈ L.chiSlice, ∀ γ ∈ L.dualLattice, T (ν + γ) = T ν)
    (hmem : D.wavePacketChi L hL μ T ∈ d.WeakSchwartzChi χ IW) :
    letI : MeasurableSpace L.iaMF := borel L.iaMF
    haveI : BorelSpace L.iaMF := ⟨rfl⟩
    d.xiIntegral χ ψ IW (D.wavePacketChi L hL μ T) =
      ∫ q : ↥L.chiTorus, (μ (q : L.iaMF).out : ℂ) *
        d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL (q : L.iaMF).out))
          (D.twistConj L hL (q : L.iaMF).out (T (q : L.iaMF).out))
        ∂(Measure.addHaar : Measure ↥L.chiTorus) := by
  let _ : MeasurableSpace L.iaMF := borel L.iaMF
  have _ : BorelSpace L.iaMF := ⟨rfl⟩
  have : SecondCountableTopology L.iaMF :=
    TopologicalSpace.Quotient.secondCountableTopology QuotientAddGroup.isOpenMap_coe
  have hT : ContinuousOn T L.chiSlice := L.continuousOn_chiSlice hT_cont
  obtain ⟨K, -, hKo, hKc, C, hC, ht⟩ := exists_hilbertTrace_bound IW hsq hχ hK'o hT_bi
  have hout (q : ↥L.chiTorus) : (q : L.iaMF).out ∈ L.chiSlice := L.mem_chiTorus_iff.1 q.2
  let t (q : ↥L.chiTorus) (g : ↥d.G) : ℂ :=
    hilbertTrace ((d.parInd (D.unramTwist L hL (q : L.iaMF).out)).ρ g⁻¹ ∘L
      D.twistConj L hL (q : L.iaMF).out (T (q : L.iaMF).out))
  have hw (g : ↥d.G) : D.wavePacketChi L hL μ T g =
      ∫ q : ↥L.chiTorus, (μ (q : L.iaMF).out : ℂ) * t q g ∂Measure.addHaar := rfl
  -- one truncation radius for all the `ξ`-integrals
  obtain ⟨c, -, hc⟩ := d.exists_xiIntegral_eq_xiTrunc ψ K hKo hKc
  have hbi : IsBiInvariant K (D.wavePacketChi L hL μ T) :=
    isBiInvariant_wavePacketChi μ fun ν hν => (ht ν hν).1
  set S : Set d.HmodAGH := {h | ‖d.lam (Quotient.out h)‖ ≤ c}
  rw [hc χ IW _ hmem hbi c le_rfl]
  have hR (q : ↥L.chiTorus) : d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL (q : L.iaMF).out))
      (D.twistConj L hL (q : L.iaMF).out (T (q : L.iaMF).out)) =
        ∫ h in S, t q (Quotient.out h : ↥d.H) * d.xi ψ.toAddChar (Quotient.out h) ∂Measure.haar :=
    hc χ IW _ (ht _ (hout q)).2.1 (ht _ (hout q)).1 c le_rfl
  simp only [hR, ← integral_const_mul]
  -- the integrand on `chiTorus × H/A_{G,H}`
  let Θ (q : ↥L.chiTorus) (h : d.HmodAGH) : ℂ := (μ (q : L.iaMF).out : ℂ) *
    (t q (Quotient.out h : ↥d.H) * d.xi ψ.toAddChar (Quotient.out h))
  have hΘ : Integrable (Function.uncurry Θ) ((Measure.addHaar : Measure ↥L.chiTorus).prod
      ((Measure.haar : Measure d.HmodAGH).restrict S)) := by
    have hμc : Continuous fun q : ↥L.chiTorus => μ (q : L.iaMF).out :=
      L.continuous_chiTorus_out hμ.continuousOn fun ν _ => hμL ν
    have hTc : Continuous fun q : ↥L.chiTorus => T (q : L.iaMF).out :=
      L.continuous_chiTorus_out hT hT_per
    have hcont (g : ↥d.G) : Continuous fun q => t q g := by
      simp only [t, hilbertTrace_twistConj]
      refine L.continuous_chiTorus_out
        (Ψ := fun ν => hilbertTrace (D.compactRho L hL ν g⁻¹ ∘L T ν))
        (continuousOn_hilbertTrace_compactRho (isAdmissible_parInd_of_isSquareIntegrable hsq) hT
          hK'o hT_bi g⁻¹) fun ν hν γ hγ => ?_
      rw [compactRho_add_of_mem hγ, hT_per ν hν γ hγ]
    have hsm : StronglyMeasurable (Function.uncurry Θ) := by
      have : TopologicalSpace.MetrizableSpace ↥L.chiTorus :=
        TopologicalSpace.metrizableSpace_of_t3_secondCountable _
      refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (fun h => ?_)
        fun q => ?_
      · exact (Complex.continuous_ofReal.comp hμc).mul ((hcont _).mul continuous_const)
      · exact (continuous_const.mul
          (continuous_mul_xi_out ψ (ht _ (hout q)).2.1)).stronglyMeasurable
    -- the majorant
    obtain ⟨Mμ, hMμ⟩ := (isCompact_range hμc.norm).bddAbove
    obtain ⟨MT, hMT⟩ := (isCompact_range hTc.norm).bddAbove
    obtain ⟨B, hB, -, hle⟩ := exists_integrable_majorant IW 0 c
    have hSm : MeasurableSet S := by
      refine measurableSet_le (Continuous.measurable (Continuous.norm ?_)) measurable_const
      refine continuous_comp_out_of_invariant d.AGHinH d.continuous_lam fun h s hs => ?_
      rw [d.lam_mul, d.lam_eq_zero_of_mem_AGH hs, add_zero]
    refine ((hB.integrableOn.const_mul (Mμ * (C * MT))).comp_snd Measure.addHaar).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hSm)] with p hp
    have h1 : ‖μ (p.1 : L.iaMF).out‖ ≤ Mμ := hMμ ⟨p.1, rfl⟩
    have h2 : ‖T (p.1 : L.iaMF).out‖ ≤ MT := hMT ⟨p.1, rfl⟩
    have h3 := hle p.2 hp
    rw [pow_zero, mul_one] at h3
    have hΞ : 0 ≤ IW.xiHC (Quotient.out p.2 : ↥d.H) := IW.toIwasawaDecomp.xi_nonneg _
    have hMμ0 : 0 ≤ Mμ := (norm_nonneg _).trans h1
    have hMT0 : 0 ≤ MT := (norm_nonneg _).trans h2
    calc ‖Function.uncurry Θ p‖
        = ‖μ (p.1 : L.iaMF).out‖ * ‖t p.1 (Quotient.out p.2 : ↥d.H)‖ := by
          simp only [Function.uncurry, Θ, norm_mul, d.norm_xi, mul_one, Complex.norm_real]
      _ ≤ Mμ * (C * MT * IW.xiHC (Quotient.out p.2 : ↥d.H)) := by
          refine mul_le_mul h1 (((ht _ (hout p.1)).2.2 _).trans ?_) (norm_nonneg _) hMμ0
          gcongr
      _ ≤ Mμ * (C * MT * B p.2) := by gcongr
      _ = Mμ * (C * MT) * B p.2 := by ring
  rw [integral_integral_swap hΘ]
  refine integral_congr_ae (.of_forall fun h => ?_)
  simp only [hw, ← integral_mul_const, Θ, mul_assoc]

/-- `T_ν π_ν(x⁻¹)` is the value at `ν` of the section `ν ↦ T_ν ∘ ρ_ν(x⁻¹)` in the compact
picture. -/
theorem twistConj_comp_compactRho (ν : L.aMDual) (S : (d.parInd D).H →L[ℂ] (d.parInd D).H)
    (g : ↥d.G) : D.twistConj L hL ν (S ∘L D.compactRho L hL ν g) =
      D.twistConj L hL ν S ∘L (d.parInd (D.unramTwist L hL ν)).ρ g := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (D.twistEquiv L hL ν).surjective v
  rw [ContinuousLinearMap.comp_apply, ← D.twistEquiv_compactRho L hL ν g v, twistConj_apply,
    twistConj_apply, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- The right translate of a wave packet is the wave packet of `ν ↦ T_ν π_ν(x⁻¹)`. -/
theorem wavePacketChi_comp_compactRho (μ : L.aMDual → ℝ) (x g : ↥d.G) :
    D.wavePacketChi L hL μ (fun ν => T ν ∘L D.compactRho L hL ν x⁻¹) g =
      D.wavePacketChi L hL μ T (g * x) := by
  refine integral_congr_ae (.of_forall fun q => congrArg _ ?_)
  beta_reduce
  rw [twistConj_comp_compactRho]
  exact hilbertTrace_rho_comp_rho_inv _ _ g x

/-- A section over the slice that commutes with all intertwining operators is invariant under
`𝒜^∨_{M,F}`. -/
theorem IsIntertwiningInvariantOn.map_add
    (hT : D.IsIntertwiningInvariantOn L hL L.chiSlice T) {ν γ : L.aMDual} (hν : ν ∈ L.chiSlice)
    (hγ : γ ∈ L.dualLattice) : T (ν + γ) = T ν := by
  have h := isIntertwiningInvariantOn_iff.1 hT ν hν (ν + γ)
    (L.chiSlice.add_mem hν (L.dualLattice_le_chiSlice hγ))
    (ContinuousLinearMap.id ℂ _) fun g => by
      rw [compactRho_add_of_mem hγ, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at h
  exact h.symm

/-- **Thesis Lemma 9.2.3(iv) and (9.4.5)** (Beuzart-Plessis, Astérisque 418, Lemma 7.2.2(iv) and
(7.5.5)) on one component: for the wave packet `f_T` of a section `T` over the slice,
`𝒫_{H,ξ}(R(x) f_T) = ∫_{chiTorus} μ(ν) 𝓛_{π_ν}(T_ν π_ν(x⁻¹)) dν`.

Three cases: `F` `p`-adic; over `ℝ` the integral is over the vector space `i(a_M^G)^*` and the
exchange of integrals rests on Beuzart-Plessis, Lemma 7.1.2(ii). -/
theorem xiIntegral_wavePacketChi_translate (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {μ : L.aMDual → ℝ} (hμ : Continuous μ)
    (hμL : ∀ ν, ∀ γ ∈ L.dualLattice, μ (ν + γ) = μ ν)
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    (hT_cont : ∀ ν ∈ L.chiSlice, Continuous fun x : ↥L.aMGDual => T (ν + x))
    (hT_bi : D.IsBiInvariantSectionOn L hL L.chiSlice K' T)
    (hT_inv : D.IsIntertwiningInvariantOn L hL L.chiSlice T)
    (hmem : D.wavePacketChi L hL μ T ∈ d.HCSchwartzChi χ IW) (x : ↥d.G) :
    letI : MeasurableSpace L.iaMF := borel L.iaMF
    haveI : BorelSpace L.iaMF := ⟨rfl⟩
    d.xiIntegral χ ψ IW (fun g => D.wavePacketChi L hL μ T (g * x)) =
      ∫ q : ↥L.chiTorus, (μ (q : L.iaMF).out : ℂ) *
        d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL (q : L.iaMF).out))
          (D.twistConj L hL (q : L.iaMF).out (T (q : L.iaMF).out) ∘L
            (d.parInd (D.unramTwist L hL (q : L.iaMF).out)).ρ x⁻¹)
        ∂(Measure.addHaar : Measure ↥L.chiTorus) := by
  obtain ⟨K, -, hKo, hKT⟩ := exists_biInvariant_comp_rho hK'o x⁻¹
  have hK : D.IsBiInvariantSectionOn L hL L.chiSlice K
      fun ν => T ν ∘L D.compactRho L hL ν x⁻¹ := fun ν hν => by
    rw [twistConj_comp_compactRho]
    exact hKT _ _ (hT_bi ν hν)
  have hw : D.wavePacketChi L hL μ (fun ν => T ν ∘L D.compactRho L hL ν x⁻¹) =
      fun g => D.wavePacketChi L hL μ T (g * x) :=
    funext fun g => wavePacketChi_comp_compactRho μ x g
  have hmem' : (fun g => D.wavePacketChi L hL μ T (g * x)) ∈ d.HCSchwartzChi χ IW := by
    simpa only [inv_one, one_mul] using translate_mem_HCSchwartzChi hmem 1 x
  have h := xiIntegral_wavePacketChi ψ IW hsq hχ hμ hμL hKo (fun ν hν => (hT_cont ν hν).clm_comp
      ((D.contDiff_compactRho L hL x⁻¹).continuous.comp
        (continuous_const.add continuous_subtypeVal)))
    hK (fun ν hν γ hγ => by rw [hT_inv.map_add hν hγ, compactRho_add_of_mem hγ])
    (hw ▸ HCSchwartzChi_subset_weakSchwartzChi d χ IW hmem')
  simpa only [hw, twistConj_comp_compactRho] using h

/-- **Thesis (9.4.6)** (Beuzart-Plessis, Astérisque 418, (7.5.6)): let `π₀` embed in `i_P^G(σ)` by
`S`, and let `f_T` be the wave packet of a section `T` over the slice, with `π_ν(f_T) = T_ν`.  If
`S u = T₀ (S e)`, then
`ℓ(u) = ∫_{H\G/A_G} ℓ(π₀(x) e) (∫_{chiTorus} μ(ν) 𝓛_{π_ν}(T_ν π_ν(x⁻¹)) dν) dx`.

Three cases: `F` `p`-adic; over `ℝ` the formula is the same, with the integral over `i(a_M^G)^*` and
`T` a Schwartz section. -/
theorem form_apply_eq_integral_LpiOp (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {π₀ : UnitaryRep ↥d.G} (S : π₀.H →ₗᵢ[ℂ] (d.parInd D).H)
    (hS : ∀ g v, S (π₀.ρ g v) = (d.parInd D).ρ g (S v))
    {ℓ : Module.Dual ℂ ↥(localSmoothVectors F π₀)}
    (hℓ : ℓ ∈ localEquivariantForms F π₀ d.H (d.xi ψ.toAddChar))
    {μ : L.aMDual → ℝ} (hμ : Continuous μ)
    (hμL : ∀ ν, ∀ γ ∈ L.dualLattice, μ (ν + γ) = μ ν)
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    (hT_cont : ∀ ν ∈ L.chiSlice, Continuous fun x : ↥L.aMGDual => T (ν + x))
    (hT_bi : D.IsBiInvariantSectionOn L hL L.chiSlice K' T)
    (hT_inv : D.IsIntertwiningInvariantOn L hL L.chiSlice T)
    (hmem : D.wavePacketChi L hL μ T ∈ d.HCSchwartzChi χ IW)
    (hwp : ∀ ν ∈ L.chiSlice, ∀ v ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)),
      ∀ w ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)),
        ∫ q : d.GmodAG, D.wavePacketChi L hL μ T (Quotient.out q) *
          ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ (Quotient.out q) v⟫_ℂ ∂d.measGmodAG =
            ⟪w, D.twistConj L hL ν (T ν) v⟫_ℂ)
    (e u : ↥(localSmoothVectors F π₀)) (hu : S (u : π₀.H) = T 0 (S (e : π₀.H))) :
    letI : MeasurableSpace L.iaMF := borel L.iaMF
    haveI : BorelSpace L.iaMF := ⟨rfl⟩
    ℓ u = ∫ x : d.HGQuot, ℓ (localSmoothAction F π₀ (d.repHG x) e) *
      (∫ q : ↥L.chiTorus, (μ (q : L.iaMF).out : ℂ) *
        d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL (q : L.iaMF).out))
          (D.twistConj L hL (q : L.iaMF).out (T (q : L.iaMF).out) ∘L
            (d.parInd (D.unramTwist L hL (q : L.iaMF).out)).ρ (d.repHG x)⁻¹)
        ∂(Measure.addHaar : Measure ↥L.chiTorus)) ∂d.weilMeasureHG := by
  obtain ⟨K, hKK', hKo, hKc, _, _, ht⟩ := exists_hilbertTrace_bound IW hsq hχ hK'o hT_bi
  have hbi := isBiInvariant_wavePacketChi μ fun ν hν => (ht ν hν).1
  have hadm := isAdmissible_parInd_of_isSquareIntegrable hsq
  have hπ : d.IsTemperedChi χ π₀ := .of_isometry ⟨weaklyContainedIn_parInd _
    (D.weaklyContainedIn_σ_of_isSquareIntegrable L hL hsq), hχ⟩ S hS
  have hadm₀ : IsAdmissible π₀ := UnitaryRep.isAdmissible_of_isometry hadm S hS
  have hufix : (u : π₀.H) ∈ fixedSpace π₀ K := fun k hk => S.injective <| by
    rw [hS, hu, ← D.compactRho_zero L hL k]
    exact DFunLike.congr_fun
      ((isBiInvariantSectionOn_iff.1 hT_bi) 0 L.chiSlice.zero_mem k (hKK' hk)).1 (S e)
  -- `π₀ → i_P^G(σ) → π_0`
  let A := D.twistEquiv L hL 0
  have hA (g : ↥d.G) (v : π₀.H) :
      A (S (π₀.ρ g v)) = (d.parInd (D.unramTwist L hL 0)).ρ g (A (S v)) := by
    rw [hS, ← D.compactRho_zero L hL g]
    exact D.twistEquiv_compactRho L hL 0 g (S v)
  have hAs {v : π₀.H} (hv : v ∈ localSmoothVectors F π₀) :
      A (S v) ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL 0)) := by
    rw [localSmoothVectors_of_isUltrametricDist] at hv ⊢
    exact map_mem_smoothVectors (A := A.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      S.toContinuousLinearMap) hA hv
  have hact (w : π₀.H) (hw : w ∈ localSmoothVectors F π₀) :
      ∫ q : d.GmodAG, D.wavePacketChi L hL μ T (Quotient.out q) *
        ⟪w, π₀.ρ (Quotient.out q) e⟫_ℂ ∂d.measGmodAG = ⟪w, (u : π₀.H)⟫_ℂ := by
    have h := hwp 0 L.chiSlice.zero_mem _ (hAs e.2) _ (hAs hw)
    simp only [← hA, LinearIsometryEquiv.inner_map_map, LinearIsometry.inner_map_map] at h
    rw [h, twistConj_apply, LinearIsometryEquiv.symm_apply_apply, ← hu,
      LinearIsometryEquiv.inner_map_map, LinearIsometry.inner_map_map]
  rw [← integral_form_mul_eq_apply ψ IW hπ hadm₀ hℓ hKo hKc hmem (fun k hk g => (hbi k hk g).1) e u
    hufix hact, integral_form_mul_schwartz_eq_HGQuot ψ IW hπ hadm₀ hℓ e hmem]
  refine integral_congr_ae (.of_forall fun x => congrArg _ ?_)
  exact xiIntegral_wavePacketChi_translate ψ IW hsq hχ hμ hμL hK'o hT_cont hT_bi hT_inv hmem _

end ParIndData

end GGPData

end GSpinGGP
