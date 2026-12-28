/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DistribJTensor
import GSpinGGP.TraceFormula.GxQuotMeasure
import GSpinGGP.TraceFormula.GxThetaReadProduct

/-!
# The value of `J` on the averaged lift of a tensor

Let `x ∈ GSpin(W)(F)` be semisimple, `Ω_x = centProdSet Ω' Ω''` a product good domain at `diag x`
stable under the finite group `D_x = Z̃_G(diag x)/G_x` and rigid for a compact open `C ≤ F^×`.  Let
`f̃ ∈ C_c^∞(G(F))` be a lift of `1_{Ω_x} (f' ⊗ f₁ ⊗ f₂)` (`exists_lift_indicator_prodFn`), and
`P_χ f̃` its projection to the central character `χ`.  Then (`distribJ_chiProj_lift_prodFn`)

  `J(P_χ f̃) = |C_x|⁻¹ v Δ(x)^{-1/2} ∑_{w ∈ D_x} J^{G'_x}(f'_w) J^A(f_{1,w}, f_{2,w})`,

where `v = vol(C × C)` (`agVol`), `|C_x|` is the cardinality of `pmQuot x`,
`J^A(a, b) = ∫_{T_x/F^×} ∫_{T_x/F^×} a(q⁻¹ t q) b(t) dt dq`, and `f'_w = f' ∘ Ad(w⁻¹)`,
`f_{1,w} = f₁ ∘ Ad(w₁⁻¹)`, `f_{2,w} = f₂ ∘ Ad(w₂⁻¹)`.  This is Beuzart-Plessis, Astérisque 418,
(11.6.2), p. 251, where the centre is trivial and `C_x = D_x = 1` (Thesis, proof of Prop. 12.3.1).

`exists_lift_distribJ_chiProj` gives a lift with this value of `J` and the character formula of
`exists_lift_indicator_prodFn`.
-/

noncomputable section

open MeasureTheory Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

attribute [local instance 1100] normal_AGHinH_restrictFix locallyCompactSpace_HmodAGH_restrictFix
  secondCountableTopology_HmodAGH_restrictFix borelSpace_HmodAGH_restrictFix
  measurableSpace_HmodAGH_restrictFix normal_AG_restrictFix measurableSpace_GmodAG_restrictFix
  borelSpace_GmodAG_restrictFix locallyCompactSpace_GmodAG_restrictFix
  secondCountableTopology_GmodAG_restrictFix t2Space_GmodAG_restrictFix

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
  {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}

/-! ### The supports of the twisted factors -/

/-- `f' ∘ Ad(w)`, `w ∈ Z̃_G(diag x)`, is supported in `A_{G'_x}(F) Ω'` if `f'` is.  Unified. -/
theorem mem_AG_mul_of_comp_fixConj_ne_zero (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
    (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) (hs : d.IsDiagSignDomain hx Ω' Ω'')
    {f' : ↥(d.restrictFix x hx).G → ℂ}
    (hs' : ∀ g', f' g' ≠ 0 → g' ∈ ((d.restrictFix x hx).AG : Set ↥(d.restrictFix x hx).G) * Ω')
    (w : ↥(d.centralizerModAG (d.diag x))) (g' : ↥(d.restrictFix x hx).G)
    (h : (f' ∘ d.fixConj hx w) g' ≠ 0) :
    g' ∈ ((d.restrictFix x hx).AG : Set ↥(d.restrictFix x hx).G) * Ω' := by
  obtain ⟨a, ha, z, hz, e⟩ := hs' _ h
  have e' : a * z = d.fixConj hx w g' := e
  obtain ⟨z', hz', ez⟩ := hs.left _ (inv_mem w.2) z hz
  refine ⟨a, ha, z', hz', d.fixEmbed_injective hx ?_⟩
  obtain ⟨c₁, c₂, rfl⟩ := (d.restrictFix x hx).exists_eq_scalarPair_of_mem_AG hW' hV' ha
  have hc := Subgroup.mem_center_iff.1 (d.AG_le_center (d.scalarPair_mem_AG c₁ c₂))
  have h1 := congrArg (d.fixEmbed hx) e'
  rw [fixEmbed_fixConj, map_mul, fixEmbed_scalarPair] at h1
  change d.fixEmbed hx (_ * z') = _
  rw [map_mul, fixEmbed_scalarPair, ez, ← mul_assoc, ← mul_assoc, ← hc, mul_assoc (w : ↥d.G)⁻¹, h1]
  group

/-- `f₂ ∘ Ad(v)`, `v ∈ GSpin(V)(F)` with `v incl(x) v⁻¹ = c incl(x)`, is supported in `F^× Ω''` if
`f₂` is.  Unified. -/
theorem mem_txSat_of_comp_txConjV_ne_zero
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hs : d.IsDiagSignDomain hx Ω' Ω'') {f : ↥(d.torusOf x) → ℂ}
    (hf : ∀ t, f t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'') {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) (t : ↥(d.torusOf x))
    (h : (f ∘ d.txConjV x hxss hv) t ≠ 0) : (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'' := by
  have hv' : v⁻¹ * d.incl x * v⁻¹⁻¹ = scalarGSpin d.QV c⁻¹ * d.incl x := by
    have hc := Subgroup.mem_center_iff.1 (scalarGSpin_mem_center d.QV c⁻¹) v⁻¹
    have h1 : d.incl x = scalarGSpin d.QV c⁻¹ * (v * d.incl x * v⁻¹) := by
      rw [hv, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    conv_lhs => rw [h1, ← mul_assoc, hc]
    group
  refine mem_txSat_of_incl_eq_conj hs hv' (hf _ h) ?_
  rw [incl_txConjV]
  group

/-- `f₁ ∘ Ad(g)`, `g ∈ N^±(x)`, is supported in `F^× Ω''` if `f₁` is.  Unified. -/
theorem mem_txSat_of_comp_txConj_ne_zero (hs : d.IsDiagSignDomain hx Ω' Ω'')
    {f : ↥(d.torusOf x) → ℂ}
    (hf : ∀ t, f t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'') (g : ↥(d.pmNormalizer x))
    (t : ↥(d.torusOf x)) (h : (f ∘ d.txConj g) t ≠ 0) :
    (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'' := by
  have h1 := txSat_conj_mem_of_isDiagSignDomain hs (inv_mem g.2) (hf _ h)
  rw [coe_txConj] at h1
  convert h1 using 1
  group

/-! ### The value of `J` -/

variable [IsUltrametricDist F] {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G}
  {N'' : Set ↥(d.torusOf x)} {C : Subgroup Fˣ}

/-- `P_χ (1_{Ω_x} (f' ⊗ f₁ ⊗ f₂)) = vol(C × C) (f' ⊗ f₁ ⊗ f₂)` (`chiProj_indicator_prodFn`),
with the supports of `f₁`, `f₂` in `F^× Ω''`. -/
private theorem chiProj_indicator_prodFn_eq_smul (hW : ¬ IsHypPlane d.QW)
    {hW' : ¬ IsHypPlane (d.restrictFix x hx).QW} {hV' : ¬ IsHypPlane (d.restrictFix x hx).QV}
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') {χ : CentralCharOn d}
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) (χ.restrictFix hx hW' hV'))
    (h₁ : f₁ ∈ d.TxScuspTestFn x χ.chiW) (h₂ : f₂ ∈ d.TxScuspTestFn x χ.chiV)
    (hs' : ∀ g', f' g' ≠ 0 → g' ∈ ((d.restrictFix x hx).AG : Set ↥(d.restrictFix x hx).G) * Ω')
    (hs₁ : ∀ t, f₁ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'')
    (hs₂ : ∀ t, f₂ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'') :
    chiProj d χ ((d.centProdSet hx Ω' Ω'').indicator (d.prodFn hx f' f₁ f₂)) =
      (d.agVol C : ℂ) • d.prodFn hx f' f₁ f₂ :=
  chiProj_indicator_prodFn hW (d.not_isHypPlane_QV_of_restrictFix hx hV') hW' hV' hc χ hf'.2.1
    h₁.2.1 h₂.2.1 hs' (fun t ht => coe_mem_txSat_iff.1 (hs₁ t ht)) fun t ht =>
      coe_mem_txSat_iff.1 (hs₂ t ht)

/-- `P_χ (1_{Ω_x} (f' ⊗ f₁ ⊗ f₂)) ∘ Ad(v⁻¹)`, `v ∈ Z̃_G(diag x)`, is `vol(C × C)` times the tensor
of the twisted factors. -/
private theorem chiProj_indicator_prodFn_inv_conj
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW : ¬ IsHypPlane d.QW)
    {hW' : ¬ IsHypPlane (d.restrictFix x hx).QW} {hV' : ¬ IsHypPlane (d.restrictFix x hx).QV}
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') {χ : CentralCharOn d}
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) (χ.restrictFix hx hW' hV'))
    (h₁ : f₁ ∈ d.TxScuspTestFn x χ.chiW) (h₂ : f₂ ∈ d.TxScuspTestFn x χ.chiV)
    (hs' : ∀ g', f' g' ≠ 0 → g' ∈ ((d.restrictFix x hx).AG : Set ↥(d.restrictFix x hx).G) * Ω')
    (hs₁ : ∀ t, f₁ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'')
    (hs₂ : ∀ t, f₂ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'')
    (v : ↥(d.centralizerModAG (d.diag x))) :
    (fun y : ↥d.G => chiProj d χ ((d.centProdSet hx Ω' Ω'').indicator (d.prodFn hx f' f₁ f₂))
        ((v : ↥d.G)⁻¹ * y * v)) =
      (d.agVol C : ℂ) • d.prodFn hx (f' ∘ d.fixConj hx v⁻¹)
        (f₁ ∘ d.txConj ⟨d.fst ((v⁻¹ : ↥(d.centralizerModAG (d.diag x))) : ↥d.G),
          d.fst_mem_pmNormalizer_of_mem_centralizerModAG x v⁻¹⟩)
        (f₂ ∘ d.txConjV x hxss (d.snd_conj_incl_eq x v⁻¹)) := by
  funext y
  rw [chiProj_indicator_prodFn_eq_smul hW hc hf' h₁ h₂ hs' hs₁ hs₂, Pi.smul_apply, Pi.smul_apply,
    prodFn_inv_conj hxss hf'.2.1 h₁.2.1 h₂.2.1 v y]

/-- **One term of the descent of `J`**: for `φ = v (f' ⊗ f₁ ⊗ f₂)`, `v = vol(C × C)`, the function
`φ` satisfies the hypotheses of `distribJ_eq_sum_of_isDescentLift`, and the integral of the inner
integral over `H̄_x̄(F)\Ḡ_x̄(F)` is `v Δ(x)^{-1/2} J^{G'_x}(f') J^A(f₁, f₂)`. -/
private theorem descent_smul_prodFn
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : (d.txEllRegSet x).Nonempty) (hW : ¬ IsHypPlane d.QW)
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'')
    (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω')
    (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) (χ.restrictFix hx hW' hV'))
    (h₁ : f₁ ∈ d.TxScuspTestFn x χ.chiW) (h₂ : f₂ ∈ d.TxScuspTestFn x χ.chiV)
    (hs' : ∀ g', f' g' ≠ 0 → g' ∈ ((d.restrictFix x hx).AG : Set ↥(d.restrictFix x hx).G) * Ω')
    (hs₁ : ∀ t, f₁ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'')
    (hs₂ : ∀ t, f₂ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'')
    (hΔ : ∀ t : ↥(d.torusOf x), (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'' →
      deltaGGP d (t : ↥(GSpin d.QW)) = deltaGGP d x)
    {m₃ : Measure (CosetSpace (d.hxbToGxb x))}
    (hm₃ : IsWeilMeasure (d.hxbToGxb x) (d.gxbMeasure hx hxss hW hW' hV')
      (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
        (d.hxbEquiv hx hxss)) m₃)
    {φ : ↥d.G → ℂ} (hφ : φ = (d.agVol C : ℂ) • d.prodFn hx f' f₁ f₂) :
    (Continuous fun z : ↥(Subgroup.centralizer {d.diag x}) => φ z) ∧ IsChiEquivariant d χ φ ∧
      HasCompactSupportModAG d φ ∧
      Integrable (fun p : CosetSpace (d.hxbToGxb x) =>
        d.descentInner x (d.centProdSet hx Ω' Ω'') ψ (d.descentTwist x φ)
          (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
            (d.hxbEquiv hx hxss)) (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x))) m₃ ∧
      ∫ p : CosetSpace (d.hxbToGxb x),
        d.descentInner x (d.centProdSet hx Ω' Ω'') ψ (d.descentTwist x φ)
          (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
            (d.hxbEquiv hx hxss)) (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x)) ∂m₃ =
        (d.agVol C : ℂ) * ((Real.sqrt (deltaGGP d x) : ℂ)⁻¹ *
          distribJ (d.restrictFix x hx) ψ f' *
            ∫ q, d.txKernelChi x f₁ f₂ q ∂(d.txQuotMeasure x)) := by
  have hP' := chiProj_indicator_prodFn_eq_smul hW hc hf' h₁ h₂ hs' hs₁ hs₂
  obtain ⟨hI, hI'⟩ := integral_descentInner_tensor hxss hW hW' hV' hp hs hP χ ψ h₁.2.1 h₂.2.1
    hs' hs₁ hs₂ hf' hm₃ hΔ (txKernelChi_spec hxss hell hp hc h₁ h₂ hs₂).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hφ]
    exact continuous_const.mul (isLocallyConstant_prodFn_centralizer hxss hf'.2.1 h₁.2.1 h₂.2.1
      (χ.restrictFix_scalarPair hx hW' hV') hf'.1 h₁.1 h₂.1).continuous
  · rw [hφ, ← hP']
    exact chiProj_isChiEquivariant d χ _
  · rw [hφ, ← hP']
    exact chiProj_hasCompactSupportModAG d χ
      (hp.hasCompactSupport_indicator_prodFn_of_mem hW' hV' hf' h₁ h₂)
  · simp only [hφ, descentTwist_smul, descentInner_smul]
    exact hI.const_mul _
  · simp only [hφ, descentTwist_smul, descentInner_smul]
    rw [integral_const_mul, hI']

/-- **`J` of the averaged lift of a tensor** (Beuzart-Plessis, Astérisque 418, (11.6.2) and
(11.6.3), pp. 251–252; Thesis, proof of Prop. 12.3.1).  Let `f'`, `f₁`, `f₂` be strongly cuspidal
with central characters `χ|_{A_{G'_x}(F)}`, `χ_W`, `χ_V`, supported in `A_{G'_x}(F) Ω'`, `F^× Ω''`,
`F^× Ω''`.  Let `Δ = Δ(x)` on `F^× Ω''`, and let `f̃ ∈ C_c^∞(G(F))`, supported in `Ω_x^G`, be a
lift of `1_{Ω_x} (f' ⊗ f₁ ⊗ f₂)` with a function `α` of integral `1` over `G_x(F)\G(F)` for
`gxFactorMeasure` (`exists_lift_indicator_prodFn`).  Then
`J(P_χ f̃) = |C_x|⁻¹ vol(C × C) Δ(x)^{-1/2} ∑_{w ∈ D_x} J^{G'_x}(f' ∘ Ad(w⁻¹))
  ∫_{T_x/F^×} ∫_{T_x/F^×} (f₁ ∘ Ad(w₁⁻¹))(q⁻¹ t q) (f₂ ∘ Ad(w₂⁻¹))(t) dt dq`.

The factor `|C_x|⁻¹` is the index of (3.2.5) in `H/A_{G,H}` (`kernelK_eq_descent`), and the sum over
`D_x` comes from `P_χ` (`isDescentLift_chiProj`); no value of `χ` occurs.

Non-archimedean by nature (compact open `C`, indicator of `Ω_x`).  Real counterpart: (11.6.2) summed
over `D_x`, for a lift cut by a smooth function on `A_G(F)` of integral `1`, with `v = 1` and
`Δ^{-1/2}` inside `J^A` (`integral_descentInner_prodFn`). -/
theorem distribJ_chiProj_lift_prodFn
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : (d.txEllRegSet x).Nonempty) (hW : ¬ IsHypPlane d.QW)
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'')
    (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω')
    (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) (χ.restrictFix hx hW' hV'))
    (h₁ : f₁ ∈ d.TxScuspTestFn x χ.chiW) (h₂ : f₂ ∈ d.TxScuspTestFn x χ.chiV)
    (hs' : ∀ g', f' g' ≠ 0 → g' ∈ ((d.restrictFix x hx).AG : Set ↥(d.restrictFix x hx).G) * Ω')
    (hs₁ : ∀ t, f₁ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'')
    (hs₂ : ∀ t, f₂ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'')
    (hΔ : ∀ t : ↥(d.torusOf x), (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'' →
      deltaGGP d (t : ↥(GSpin d.QW)) = deltaGGP d x)
    {ft α : ↥d.G → ℂ} (hft : ft ∈ testFunctions ↥d.G)
    (hfts : ∀ g, ft g ≠ 0 → g ∈ d.conjSat (d.centProdSet hx Ω' Ω''))
    (hα : Continuous α) (hαz : ∀ z ∈ Subgroup.centralizer {d.diag x}, ∀ g, α (z * g) = α g)
    (hαc : ∃ K : Set ↥d.G, IsCompact K ∧
      Function.support α ⊆ (Subgroup.centralizer {d.diag x} : Set ↥d.G) * K)
    (hα1 : ∀ m : Measure (CosetSpace (Subgroup.centralizer {d.diag x}).subtype),
      IsWeilMeasure (Subgroup.centralizer {d.diag x}).subtype Measure.haar
        (d.gxFactorMeasure hx hxss) m → ∫ q, α (CosetSpace.out _ q) ∂m = 1)
    (hlift : ∀ g : ↥d.G, ∃ z ∈ Subgroup.centralizer {d.diag x}, ∀ y ∈ d.centProdSet hx Ω' Ω'',
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ) *
        ft ((z * g)⁻¹ * y * (z * g)) =
          α g * (d.centProdSet hx Ω' Ω'').indicator (d.prodFn hx f' f₁ f₂) y) :
    distribJ d ψ (chiProj d χ ft) =
      (Nat.card (d.pmQuot x) : ℂ)⁻¹ * (d.agVol C : ℂ) * (Real.sqrt (deltaGGP d x) : ℂ)⁻¹ *
        ∑ w : ↥(d.dxReps x),
          let w' : ↥(d.centralizerModAG (d.diag x)) :=
            ⟨w, d.mem_centralizerModAG_of_mem_dxReps x w.2⟩⁻¹
          distribJ (d.restrictFix x hx) ψ (f' ∘ d.fixConj hx w') *
            ∫ q, d.txKernelChi x
              (f₁ ∘ d.txConj
                ⟨d.fst (w' : ↥d.G), d.fst_mem_pmNormalizer_of_mem_centralizerModAG x w'⟩)
              (f₂ ∘ d.txConjV x hxss (d.snd_conj_incl_eq x w')) q ∂(d.txQuotMeasure x) := by
  have hV := d.not_isHypPlane_QV_of_restrictFix hx hV'
  have := d.isHaarMeasure_map_hxbEquiv hx hxss Measure.haar (d.txQuotMeasure x)
  obtain ⟨⟨m₂, hm₂⟩, m₃, hm₃⟩ := exists_isWeilMeasure_GxbSub hxss
    (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
      (d.hxbEquiv hx hxss)) (d.gxbMeasure hx hxss hW hW' hV')
  -- `P_χ f̃` descends to the functions `α(w⁻¹ ·)` and `P_χ (1_{Ω_x} Φ) ∘ Ad(w⁻¹)`
  have hD := isDescentLift_chiProj hW hV χ hp.isGoodDomain hp.mem_centralizerModAG hfts
    (isLocallyConstant_indicator_prodFn_centralizer hxss hp.isGoodDomain.isOpen
      hp.isGoodDomain.isClosed hf'.2.1 h₁.2.1 h₂.2.1 (χ.restrictFix_scalarPair hx hW' hV')
      hf'.1 h₁.1 h₂.1).continuous
    Set.support_indicator_subset (hp.hasCompactSupport_indicator_prodFn_of_mem hW' hV' hf' h₁ h₂)
    hα hαz hαc hlift
  -- the term of `w`: the twisted factors satisfy the same hypotheses
  have hT := fun w : ↥(d.dxReps x) =>
    let v : ↥(d.centralizerModAG (d.diag x)) := ⟨w, d.mem_centralizerModAG_of_mem_dxReps x w.2⟩
    descent_smul_prodFn hxss hell hW hW' hV' hp hs hc hP χ ψ
      (by with_reducible exact d.comp_fixConj_mem_scuspTestFn hx hW' hV' v⁻¹ hf')
      (d.comp_txConj_mem_txScuspTestFn x
        ⟨d.fst ((v⁻¹ : ↥(d.centralizerModAG (d.diag x))) : ↥d.G),
          d.fst_mem_pmNormalizer_of_mem_centralizerModAG x v⁻¹⟩ h₁)
      (d.comp_txConjV_mem_txScuspTestFn x hxss (d.snd_conj_incl_eq x v⁻¹) h₂)
      (mem_AG_mul_of_comp_fixConj_ne_zero hW' hV' hs hs' v⁻¹)
      (mem_txSat_of_comp_txConj_ne_zero hs hs₁ _)
      (mem_txSat_of_comp_txConjV_ne_zero hxss hs hs₂ _) hΔ hm₃
      (φ := fun y => chiProj d χ ((d.centProdSet hx Ω' Ω'').indicator (d.prodFn hx f' f₁ f₂))
        ((w : ↥d.G)⁻¹ * y * w))
      (chiProj_indicator_prodFn_inv_conj hxss hW hc hf' h₁ h₂ hs' hs₁ hs₂ v)
  -- the formula for functions that descend to `Ω_x`
  rw [distribJ_eq_sum_of_isDescentLift hxss hm₃ hm₂ hW hV hp hs hP
    (chiProj_isLocallyConstant d χ hft).continuous (chiProj_isChiEquivariant d χ ft)
    (chiProj_hasCompactSupportModAG d χ hft.2) (support_chiProj_subset hfts) hD
    (fun w => (hT w).1) (fun w => (hT w).2.1) (fun w => (hT w).2.2.1)
    (fun w => (hT w).2.2.2.1), mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [(hT w).2.2.2.2, d.integral_alpha_eq_one hx hxss hW hW' hV' hm₂ hαz hα1
    ⟨w, d.mem_centralizerModAG_of_mem_dxReps x w.2⟩, one_mul]
  ring

/-- **A lift of `1_{Ω_x} (f' ⊗ f₁ ⊗ f₂)` with its character and the value of `J`**
(Beuzart-Plessis, Astérisque 418, Prop. 5.7.1, p. 121, and (11.6.2), p. 251; Thesis, proof of
Prop. 12.3.1): `exists_lift_indicator_prodFn` and `distribJ_chiProj_lift_prodFn` for one and the
same `f̃`.  Non-archimedean by nature (compact open `C`, indicator of `Ω_x`); real counterpart as in
`distribJ_chiProj_lift_prodFn`. -/
theorem exists_lift_distribJ_chiProj
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet) (hW : ¬ IsHypPlane d.QW)
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'')
    (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω')
    (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) (χ.restrictFix hx hW' hV'))
    (h₁ : f₁ ∈ d.TxScuspTestFn x χ.chiW) (h₂ : f₂ ∈ d.TxScuspTestFn x χ.chiV)
    (hs' : ∀ g', f' g' ≠ 0 → g' ∈ ((d.restrictFix x hx).AG : Set ↥(d.restrictFix x hx).G) * Ω')
    (hs₁ : ∀ t, f₁ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'')
    (hs₂ : ∀ t, f₂ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'')
    (hΔ : ∀ t : ↥(d.torusOf x), (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'' →
      deltaGGP d (t : ↥(GSpin d.QW)) = deltaGGP d x) :
    ∃ ft ∈ testFunctions ↥d.G, IsStronglyCuspidal d ft ∧
      (∀ g, ft g ≠ 0 → g ∈ d.conjSat (d.centProdSet hx Ω' Ω'')) ∧
      (∀ p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)),
        d.centProd hx p ∈ d.centProdSet hx Ω' Ω'' → d.centProd hx p ∈ regularSet d.G d.lie →
        d.IsReadPoint hx (d.centProd hx p) →
          (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
              ((d.centProd hx p : ↥d.G) : d.ambientˣ)) : ℂ) * thetaF d ft (d.centProd hx p) =
            thetaF (d.restrictFix x hx) f' p.1 * d.txThetaEll x f₁ p.2.1 *
              d.txThetaEll x f₂ p.2.2) ∧
      distribJ d ψ (chiProj d χ ft) =
        (Nat.card (d.pmQuot x) : ℂ)⁻¹ * (d.agVol C : ℂ) * (Real.sqrt (deltaGGP d x) : ℂ)⁻¹ *
          ∑ w : ↥(d.dxReps x),
            let w' : ↥(d.centralizerModAG (d.diag x)) :=
              ⟨w, d.mem_centralizerModAG_of_mem_dxReps x w.2⟩⁻¹
            distribJ (d.restrictFix x hx) ψ (f' ∘ d.fixConj hx w') *
              ∫ q, d.txKernelChi x
                (f₁ ∘ d.txConj
                  ⟨d.fst (w' : ↥d.G), d.fst_mem_pmNormalizer_of_mem_centralizerModAG x w'⟩)
                (f₂ ∘ d.txConjV x hxss (d.snd_conj_incl_eq x w')) q ∂(d.txQuotMeasure x) := by
  have hV := d.not_isHypPlane_QV_of_restrictFix hx hV'
  obtain ⟨ft, hft, hsc, hfts, hθ, α, hα, hαz, hαc, hα1, hlift⟩ :=
    exists_lift_indicator_prodFn d hx hW hV hxss hell hp hc
      (χ.restrictFix_scalarPair hx hW' hV') hf' h₁ h₂
  have hfts' : ∀ g, ft g ≠ 0 → g ∈ d.conjSat (d.centProdSet hx Ω' Ω'') := fun g hg => by
    obtain ⟨h, y, hy, e⟩ := hfts g hg
    exact ⟨h, y, hy, e⟩
  exact ⟨ft, hft, hsc, hfts', hθ, distribJ_chiProj_lift_prodFn hxss
    (d.txEllRegSet_nonempty_of_mem_closure hV hxss hell) hW hW' hV' hp hs hc hP χ ψ hf' h₁ h₂
    hs' hs₁ hs₂ hΔ hft hfts' hα.continuous hαz hαc hα1 hlift⟩

end GGPData

end GSpinGGP
