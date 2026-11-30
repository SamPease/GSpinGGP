/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.MGeom
import GSpinGGP.TraceFormula.GermBoundTorus

/-!
# The limit `s → 0⁺` of `m_{geom,s}` from integrability at `s = 0`

Thesis Prop 12.1.1(i), (12.1.4) asserts that `lim_{s → 0⁺} m_{geom,s}(θ)` exists for a
quasi-character `θ`; the thesis proves it by an induction on `dim G`.  This file records a
shorter route: if, for every torus `T`, the integrand of `m_{geom,s}(θ)` is already integrable on
`T(F)/A_{G,H}(F)` at `s = 0` and `Δ` is bounded on `T_♮`, then dominated convergence gives
`m_{geom,s}(θ) → m_{geom,0}(θ)`.

The integrability at `s = 0` is, for the special orthogonal pair, the local integrability of
`t ↦ c_θ(t) c_τ(t) D^H(t) Δ(t)^r` on `T(F)` in Waldspurger, *Une formule intégrale reliée à la
conjecture locale de Gross–Prasad*, Compositio Math. 146 (2010), Prop. 7.3(ii), since
`D^G(t)^{1/2} Δ(t)^{-1/2} = D^H(t) Δ(t)^r` (from `so(V) = Λ²W ⊕ W ⊗ (D ⊕ Z) ⊕ Λ²(D ⊕ Z)`,
`dim Z = 2r`).  Its transfer to `GSpin(W) × GSpin(V)` and to quasi-characters of the product
group that are not tensor products is not stated there, so it is a hypothesis here, not an axiom.
It does not follow from the bound `|D^G(t)^{1/2} c_{θ,O_t}(t)| ≤ C` (`germ_bound_of_mem_QC`):
`Δ^{-1/2}` itself is not integrable near `1` on a torus with `W'' ≠ 0` (in the `exp` chart it is
homogeneous of degree `−dim T/A_{G,H}`); Waldspurger's proof uses the finer behaviour of the germs
at the singular points of `T` (loc. cit. §7.4–7.7).
The bound on `Δ` on `T_♮` is proved (`exists_deltaGGP_le_of_torusNat`).

* `norm_gammaIntegrand_le_of_delta_le`: the pointwise domination for `0 ≤ s < 1/2`;
* `tendsto_torusIntegral_of_integrable_zero`: the limit torus by torus;
* `tendsto_mGeomS_of_integrable_zero`: the limit of `m_{geom,s}(θ)`, with value `m_{geom,0}(θ)`;
* `exists_deltaGGP_le_of_torusNat`: `Δ` is bounded on `T_♮`;
* `tendsto_mGeomS_of_mem_QC_of_integrable_zero`: the limit, assuming only integrability at `s = 0`
  on the tori of `Γ(G,H)`.

Status: proved, no new axiom; not used by the main theorem (the integrability hypothesis is not
proved).
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (ψ : NontrivialAddChar F) (d : GGPData F)

/-- **Pointwise domination** of the integrand of `m_{geom,s}` by the one at `s = 0`, for
`0 ≤ s < 1/2`, when `Δ ≤ B` on `T_♮`: `Δ^{s - 1/2} = Δ^s Δ^{-1/2} ≤ max(1, B)^s Δ^{-1/2}`
(both sides vanish where `Δ = 0`, since `s - 1/2 ≠ 0`). -/
theorem norm_gammaIntegrand_le_of_delta_le {θ : ↥d.G → ℂ} {T : Subgroup ↥(GSpin d.QW)}
    {B : ℝ} (hB : ∀ t : ↥(GSpin d.QW), d.IsGammaElt t → d.torusOf t = T → deltaGGP d t ≤ B)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1 / 2) (t : ↥(GSpin d.QW)) :
    ‖gammaIntegrand ψ d θ T s t‖ ≤ max 1 B ^ s * ‖gammaIntegrand ψ d θ T 0 t‖ := by
  unfold gammaIntegrand
  split_ifs with h
  · set a : ℂ := (Real.sqrt (weylDisc d.lie (d.diag t : d.ambientˣ)) : ℂ) *
      germ d.G d.lie d.bilin ψ θ (d.diag t) (orbitChoice d t)
    have hΔ0 : 0 ≤ deltaGGP d t := absF_nonneg _
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hΔ0 _)]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
    rcases hΔ0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num), mul_zero]
    · rw [show s - 1 / 2 = s + (0 - 1 / 2) by ring, Real.rpow_add hpos]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hΔ0 _)
      exact Real.rpow_le_rpow hΔ0 ((hB t h.1 h.2).trans (le_max_right _ _)) hs0
  · simp

/-- **The limit `s → 0⁺` torus by torus**: if the integrand of `m_{geom,s}(θ)` is integrable on
`T(F)/A_{G,H}(F)` at `s = 0` and `Δ` is bounded on `T_♮`, then
`∫_{T(F)/A} D^G(t)^{1/2} c_{θ,O_t}(t) Δ(t)^{s-1/2} dt → ∫_{T(F)/A} … Δ(t)^{-1/2} dt` as `s → 0⁺`
(dominated convergence with the bound `max(1, B) · |integrand at 0|`). -/
theorem tendsto_torusIntegral_of_integrable_zero {χ : CentralCharOn d} {θ : ↥d.G → ℂ}
    (hθ : θ ∈ QC d χ) (T : Subgroup ↥(GSpin d.QW)) (h0 : IsTorusIntegrable ψ d θ T 0)
    (hB : ∃ B : ℝ, ∀ t : ↥(GSpin d.QW), d.IsGammaElt t → d.torusOf t = T → deltaGGP d t ≤ B) :
    Tendsto (fun s => torusIntegral ψ d θ T s) (𝓝[>] (0 : ℝ))
      (𝓝 (torusIntegral ψ d θ T 0)) := by
  obtain ⟨B, hB⟩ := hB
  let _ : MeasurableSpace (d.TorusQuot T) := borel _
  have : BorelSpace (d.TorusQuot T) := ⟨rfl⟩
  unfold torusIntegral
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun q => max 1 B * ‖gammaIntegrand ψ d θ T 0 ((Quotient.out q : ↥T) : ↥(GSpin d.QW))‖)
    (Eventually.of_forall fun s => aestronglyMeasurable_torusFn_of_mem_QC ψ d hθ T s)
    ?_ (h0.norm.const_mul _) ?_
  · filter_upwards [hev] with s hs
    refine Eventually.of_forall fun q => ?_
    refine (norm_gammaIntegrand_le_of_delta_le ψ d hB hs.1.le hs.2 _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
    calc max 1 B ^ s ≤ max 1 B ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hs.2])
      _ = max 1 B := Real.rpow_one _
  · refine Eventually.of_forall fun q => ?_
    set t : ↥(GSpin d.QW) := ((Quotient.out q : ↥T) : ↥(GSpin d.QW))
    unfold gammaIntegrand
    split_ifs with h
    · refine Tendsto.const_mul _ (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_)
      rcases (show (0 : ℝ) ≤ deltaGGP d t from absF_nonneg _).eq_or_lt with hz | hpos
      · rw [← hz, Real.zero_rpow (by norm_num)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with s hs
        rw [Real.zero_rpow (by linarith [hs.2])]
      · have hc : Continuous fun s : ℝ => deltaGGP d t ^ (s - 1 / 2) :=
          (Real.continuous_const_rpow hpos.ne').comp (continuous_id.sub continuous_const)
        exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact tendsto_const_nhds

/-- **`lim_{s → 0⁺} m_{geom,s}(θ) = m_{geom,0}(θ)`** for `θ ∈ QC(G(F), χ)`, given integrability of
the integrand at `s = 0` on every `T(F)/A_{G,H}(F)` and boundedness of `Δ` on every `T_♮`.
This gives the conclusion of `tendsto_mGeomS_of_mem_QC` (Thesis (12.1.4)) without the thesis's
induction on `dim G`; the integrability hypothesis is, for the special orthogonal pair,
Waldspurger 2010 Prop. 7.3(ii) (see the module docstring). -/
theorem tendsto_mGeomS_of_integrable_zero {χ : CentralCharOn d} {θ : ↥d.G → ℂ}
    (hθ : θ ∈ QC d χ) (h0 : ∀ T : Subgroup ↥(GSpin d.QW), IsTorusIntegrable ψ d θ T 0)
    (hB : ∀ T : Subgroup ↥(GSpin d.QW), ∃ B : ℝ,
      ∀ t : ↥(GSpin d.QW), d.IsGammaElt t → d.torusOf t = T → deltaGGP d t ≤ B) :
    Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 (mGeomS ψ d θ 0)) := by
  have := finite_gammaClass d
  have : Fintype (GammaClass d) := Fintype.ofFinite _
  unfold mGeomS
  simp only [tsum_fintype]
  exact tendsto_finsetSum _ fun c _ => (tendsto_torusIntegral_of_integrable_zero ψ d hθ
    (Quot.out c).1 (h0 _) (hB _)).const_mul _

/-- **`Δ` is bounded on `T_♮`.** For a torus `T = T_x` of `Γ(G,H)`, on
`T_♮ = {t | t ∈ Γ(G,H), T_t = T}` one has `Δ(t) = |det((P(t) − 1)|_{W''_x})|_F`
(`deltaGGP_eq_absF_det_movedSub`); the right side is a continuous function on `T(F)`, invariant
under `A_{G,H}(F)` (`P(ct) = P(t)`), hence bounded since `T(F)/A_{G,H}(F)` is compact
(`exists_bound_of_locallyBounded`).  For any other subgroup `T` the statement is vacuous. -/
theorem exists_deltaGGP_le_of_torusNat (T : Subgroup ↥(GSpin d.QW)) :
    ∃ B : ℝ, ∀ t : ↥(GSpin d.QW), d.IsGammaElt t → d.torusOf t = T → deltaGGP d t ≤ B := by
  by_cases hT : ∃ x, d.IsGammaElt x ∧ d.torusOf x = T
  swap
  · exact ⟨0, fun t ht hTt => (hT ⟨t, ht, hTt⟩).elim⟩
  obtain ⟨x, hx, rfl⟩ := hT
  have : CompactSpace (d.TorusQuot (d.torusOf x)) := hx.2.2
  set U := movedSub x with hUdef
  set P : ↥(d.torusOf x) → Module.End F (Fin d.m → F) :=
    fun t => (specP d.QW (t : ↥(GSpin d.QW)) : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) with hPdef
  have hcomm : ∀ t : ↥(d.torusOf x), Commute
      ((specP d.QW x : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) - 1) (P t - 1) := fun t => by
    have hc : Commute x (t : ↥(GSpin d.QW)) :=
      (Subgroup.mem_centralizer_singleton_iff.mp t.2.1).symm
    have hc' : Commute (specP d.QW x : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) (P t) :=
      Steinberg.commute_toLinearMap ((hc.map (specP d.QW)).symm)
    exact (hc'.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  have hmaps : ∀ t : ↥(d.torusOf x), ∀ u ∈ U, (P t - 1) u ∈ U := by
    rintro t _ ⟨w, rfl⟩
    exact ⟨(P t - 1) w, LinearMap.congr_fun (hcomm t).eq w⟩
  set g : ↥(d.torusOf x) → U →ₗ[F] U := fun t => (P t - 1).restrict (hmaps t) with hgdef
  have hPc : ∀ v, Continuous fun t : ↥(d.torusOf x) => P t v := fun v =>
    continuous_specP_apply (Q := d.QW) (x := fun t : ↥(d.torusOf x) => (t : ↥(GSpin d.QW)))
      continuous_subtypeVal v
  have hdet : Continuous fun t => LinearMap.det (g t) := by
    refine ContinuousLinearMap.continuous_det.comp
      (f := fun t => LinearMap.toContinuousLinearMap (g t)) (continuous_clm_apply.2 fun u => ?_)
    show Continuous fun t => g t u
    refine Continuous.subtype_mk ?_ _
    show Continuous fun t => (P t - 1) (u : Fin d.m → F)
    simp only [LinearMap.sub_apply, one_apply_eq_self]
    exact (hPc u).sub continuous_const
  set f : ↥(d.torusOf x) → ℝ := fun t => absF (LinearMap.det (g t)) with hfdef
  have hfc : Continuous f := continuous_absF.comp hdet
  have hinv : ∀ t : ↥(d.torusOf x), ∀ n ∈ d.scalarsIn (d.torusOf x), f (t * n) = f t := by
    intro t n hn
    obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp hn
    have hP : P (t * n) = P t := by
      simp only [hPdef, Subgroup.coe_mul, ← hc, map_mul, specP_scalarGSpin, mul_one]
    have hg : g (t * n) = g t := by
      apply LinearMap.ext; intro u; apply Subtype.ext
      simp only [hgdef, LinearMap.restrict_apply, hP]
    simp only [hfdef, hg]
  obtain ⟨B, hB⟩ := exists_bound_of_locallyBounded (d.scalarsIn (d.torusOf x)) f hinv
    (fun t₀ => ⟨f ⁻¹' Set.Iio (f t₀ + 1), hfc.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (lt_add_one _)), f t₀ + 1, fun t' ht' => le_of_lt ht'⟩)
  refine ⟨B, fun t ht hTt => ?_⟩
  have htT : t ∈ d.torusOf x := hTt ▸ d.self_mem_torusOf t
  rw [deltaGGP_eq_absF_det_movedSub d hx hTt (hmaps ⟨t, htT⟩)]
  exact hB ⟨t, htT⟩

/-- **The limit `s → 0⁺` of `m_{geom,s}(θ)` from integrability at `s = 0` alone**: for
`θ ∈ QC(G(F), χ)`, if the integrand `D^G(t)^{1/2} c_{θ,O_t}(t) Δ(t)^{-1/2}` is integrable on
`T(F)/A_{G,H}(F)` for every torus `T = T_x` of `Γ(G,H)`, then
`m_{geom,s}(θ) → m_{geom,0}(θ)`; in particular the conclusion of `tendsto_mGeomS_of_mem_QC` holds.
This is `tendsto_mGeomS_of_integrable_zero` with its bound on `Δ` discharged
(`exists_deltaGGP_le_of_torusNat`) and the integrability hypothesis needed only on the tori of
`Γ(G,H)` (on any other subgroup the integrand is `0`). -/
theorem tendsto_mGeomS_of_mem_QC_of_integrable_zero {χ : CentralCharOn d} {θ : ↥d.G → ℂ}
    (hθ : θ ∈ QC d χ)
    (h0 : ∀ x : ↥(GSpin d.QW), d.IsGammaElt x → IsTorusIntegrable ψ d θ (d.torusOf x) 0) :
    Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 (mGeomS ψ d θ 0)) := by
  refine tendsto_mGeomS_of_integrable_zero ψ d hθ (fun T => ?_)
    (exists_deltaGGP_le_of_torusNat d)
  by_cases hT : ∃ x, d.IsGammaElt x ∧ d.torusOf x = T
  · obtain ⟨x, hx, rfl⟩ := hT
    exact h0 x hx
  · unfold IsTorusIntegrable
    have h : (fun q : d.TorusQuot T =>
        gammaIntegrand ψ d θ T 0 ((Quotient.out q : ↥T) : ↥(GSpin d.QW))) = fun _ => 0 := by
      funext q
      unfold gammaIntegrand
      have hq : ¬ (d.IsGammaElt ((Quotient.out q : ↥T) : ↥(GSpin d.QW)) ∧
          d.torusOf ((Quotient.out q : ↥T) : ↥(GSpin d.QW)) = T) := fun h => hT ⟨_, h⟩
      simp only [hq, ↓reduceIte]
    simp only [h]
    exact integrable_zero _ _ _

end GSpinGGP
