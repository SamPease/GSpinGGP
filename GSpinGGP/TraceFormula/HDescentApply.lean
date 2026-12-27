/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.Localization
import GSpinGGP.TraceFormula.Analytic
import GSpinGGP.TraceFormula.HDescentTop
import GSpinGGP.TraceFormula.HDescentUnimod

/-!
# Semisimple descent of the kernel `K(f, g)` at `diag x`

For `x ∈ GSpin(W)(F)` semisimple, `H̄ = H/A_{G,H}` and `x̄ ∈ H̄(F)` the image of `diag x`, this file
applies the integration formula (3.2.5) of Beuzart-Plessis, Astérisque 418 (p. 63 and the Remark
p. 66; `bp_3_2_5_HmodAGH`) to the inner integral of the distribution `J`, the second equality of
his (11.6.3), p. 251 (Thesis, proof of Prop 12.3.1).

* `IsGoodDomainHbar d x Ω`: the hypotheses of the formula on `Ω ⊆ H_x(F)`; they hold for
  `Ω = A_{G,H}(F) (Ω_x ∩ H(F))` (`descentDomainH`) when `Ω_x` is one of the product good domains at
  `diag x` (`isGoodDomainHbar_descentDomainH`), so such `Ω` exist for every semisimple `x`
  (`exists_isGoodDomainHbar`);
* `IsGoodDomainHbar.integral_eq`: the formula for `f ∈ C_c(H̄(F))` supported in `Ω^{H̄}`, with the
  index `[Z_{H̄}(x̄)(F) : H̄_x̄(F)] = |C_x|`;
* `mk_mem_conj_descentDomainH_iff`: `Ω^{H̄}` is the image of `A_G(F) Ω_x^{G(F)} ∩ H(F)`;
* `kernelK_eq_descent`: the formula for `K(f, g)`, `f` supported in `A_G(F) Ω_x^{G(F)}`;
* `distribJ_eq_descent`: the resulting expression of `J(f)`.

`F` is non-archimedean here: the domains are open and closed.  Over `ℝ` and `ℂ` the formulas are
the same, for `Ω_x` open with completely invariant image in `SO(W)`.
-/

noncomputable section

open MeasureTheory Topology Filter Set Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

/-- **The goodness conditions on `Ω ⊆ H_x(F)` at `H̄ = H/A_{G,H}` and `x̄`** (Beuzart-Plessis,
Astérisque 418, §3.2, p. 63 and Remark p. 66, with the condition `η^{H̄}_x̄ ≠ 0` on `Ω` itself), for
`Ω` the preimage in `H_x(F)` of a subset of `H̄_x̄(F)`; these are the hypotheses on `Ω` of
`bp_3_2_5_HmodAGH`, where they are compared with the source.  For `F` non-archimedean, complete
invariance is replaced by the stronger condition that `Ω` is closed; over `ℝ` and `ℂ` it has to be
complete invariance of the image of `Ω` in `SO(W)(F)`, the other conditions being the same. -/
structure IsGoodDomainHbar {F : Type} [NontriviallyNormedField F] [LocalField F]
    [IsUltrametricDist F] (d : GGPData F) (x : ↥(GSpin d.QW)) (Ω : Set ↥d.H) : Prop where
  /-- `Ω ⊆ H_x(F)`. -/
  subset_HxSub : Ω ⊆ (d.HxSub x : Set ↥d.H)
  isOpen : IsOpen (Subtype.val ⁻¹' Ω : Set ↥(d.HxSub x))
  isClosed : IsClosed (Subtype.val ⁻¹' Ω : Set ↥(d.HxSub x))
  /-- `Ω` is stable under `A_{G,H}(F)`. -/
  mul_mem_of_mem_AGHinH : ∀ a ∈ d.AGHinH, ∀ y ∈ Ω, a * y ∈ Ω
  /-- `Ω` is stable under translation by the unipotent radical of `H_x`. -/
  mul_mem_of_fst_eq_one : ∀ y ∈ Ω, ∀ n ∈ d.HxSub x, d.fst (n : ↥d.G) = 1 → y * n ∈ Ω
  /-- The image of `Ω` in `SO(W)(F)` is `Z_{SO(W)}(x̄)(F)`-invariant. -/
  exists_fst_eq_conj : ∀ g : ↥(GSpin d.QW), (∃ c : Fˣ, g * x * g⁻¹ = scalarGSpin d.QW c * x) →
    ∀ y ∈ Ω, ∃ y' ∈ Ω, ∃ c : Fˣ,
      d.fst (y' : ↥d.G) = scalarGSpin d.QW c * (g * d.fst (y : ↥d.G) * g⁻¹)
  /-- `η^{SO(W)}_x̄ ≠ 0` on the image of `Ω`. -/
  descentJac_gspin_ne_zero : ∀ y ∈ Ω, descentJac (gspin d.QW) (x : (CliffordAlgebra d.QW)ˣ)
    (d.fst (y : ↥d.G) : (CliffordAlgebra d.QW)ˣ) ≠ 0
  /-- Rigidity of the image of `Ω` in `SO(W)(F)`. -/
  exists_conj_eq_of_conj_fst_eq : ∀ g : ↥(GSpin d.QW), ∀ y ∈ Ω, ∀ y' ∈ Ω, ∀ c : Fˣ,
    g * d.fst (y : ↥d.G) * g⁻¹ = scalarGSpin d.QW c * d.fst (y' : ↥d.G) →
    ∃ c' : Fˣ, g * x * g⁻¹ = scalarGSpin d.QW c' * x
  /-- `η^{H̄}_x̄ ≠ 0` on `Ω`. -/
  descentJac_lieHZero_ne_zero : ∀ y ∈ Ω,
    descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit y) ≠ 0

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

section Domain

variable {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- **`A_{G,H}(F) (Ω_x ∩ H(F))` is good at `x̄`** for the product good domains
`Ω_x = centProdSet Ω' Ω''` at `diag x` (Beuzart-Plessis, Astérisque 418, p. 251: "The intersection
`Ω_x ∩ H_x(F) ⊆ H_x(F)` is a `H`-good open neighborhood of `x`"). -/
theorem isGoodDomainHbar_descentDomainH {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G}
    {N'' : Set ↥(d.torusOf x)} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω') :
    d.IsGoodDomainHbar x (d.descentDomainH (d.centProdSet hx Ω' Ω'')) where
  subset_HxSub := descentDomainH_subset_HxSub hp.isGoodDomain.commute
  isOpen := isOpen_descentDomainH hp.isGoodDomain
  isClosed := isClosed_descentDomainH hp
  mul_mem_of_mem_AGHinH _ ha _ hy := mul_mem_descentDomainH (Subgroup.mem_subgroupOf.mp ha) hy
  mul_mem_of_fst_eq_one _ hy _ hn hn1 := mul_mem_descentDomainH_centProdSet hp hP hy hn hn1
  exists_fst_eq_conj g hg _ hy := exists_mem_descentDomainH_fst_eq hs.isDiagSignStable g hg hy
  descentJac_gspin_ne_zero _ hy :=
    descentJac_gspin_ne_zero_of_mem_descentDomainH hp.isGoodDomain.descentJac_ne_zero hy
  exists_conj_eq_of_conj_fst_eq g _ hy _ hy' c e := exists_conj_eq_scalar_mul_of_mem_descentDomainH
    (fun _ h => diag_fst_mem_centProdSet hP h) hp.mem_centralizerModAG g hy hy' c e
  descentJac_lieHZero_ne_zero _ hy :=
    descentJac_lieHZero_ne_zero_of_mem_descentDomainH hp.isGoodDomain.descentJac_ne_zero hy

/-- Good domains at `x̄` (`IsGoodDomainHbar`) containing `diag x` exist for every semisimple `x`. -/
theorem exists_isGoodDomainHbar
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ Ω : Set ↥d.H, d.diagH x ∈ Ω ∧ d.IsGoodDomainHbar x Ω := by
  obtain ⟨C, Ω', Ω'', hp, hs, -, hP⟩ :=
    exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag (d := d)
      (hx := isNondeg_fixedSub_of_isSS d.nondeg x hss) hss
      univ_mem univ_mem univ_mem
  exact ⟨_, mem_descentDomainH_of_mem hp.diag_mem, isGoodDomainHbar_descentDomainH hp hs hP⟩

end Domain

/-- **The integration formula (3.2.5) of semisimple descent on `H̄(F) = H(F)/A_{G,H}(F)` at `x̄`**
(Beuzart-Plessis, Astérisque 418, p. 63 and Remark p. 66; `bp_3_2_5_HmodAGH`), for a good `Ω`, any
Haar measures `μH` on `H̄(F)` and `μx` on `H̄_x̄(F)` and their quotient measure `m`: for `f`
continuous with compact support in `Ω^{H̄}`,
`∫_{H̄(F)} f = |C_x|⁻¹ ∫_{H̄_x̄(F)\H̄(F)} ∫_{Ω̄} η^{H̄}_x̄(y) f(k⁻¹ y k) dy dk`. -/
theorem IsGoodDomainHbar.integral_eq {Ω : Set ↥d.H} (hΩ : d.IsGoodDomainHbar x Ω)
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (μH : Measure d.HmodAGH) [μH.IsHaarMeasure]
    (μx : Measure ↥(d.HxbSub x)) [μx.IsHaarMeasure]
    {m : Measure (CosetSpace (d.HxbSub x).subtype)}
    (hm : IsWeilMeasure (d.HxbSub x).subtype μH μx m)
    {f : d.HmodAGH → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hsupp : Function.support f ⊆
      {q | ∃ k : d.HmodAGH, ∃ y ∈ Ω, q = k * QuotientGroup.mk y * k⁻¹}) :
    ∫ q, f q ∂μH = (Nat.card (d.pmQuot x) : ℂ)⁻¹ *
      ∫ q, ∫ y : ↥(d.HxbSub x),
        Set.indicator {y : ↥(d.HxbSub x) | ∃ z ∈ Ω, (y : d.HmodAGH) = QuotientGroup.mk z}
          (fun y : ↥(d.HxbSub x) =>
            (descentJac d.lieHZero (d.hUnit (d.diagH x))
                (d.hUnit (Quotient.out (y : d.HmodAGH))) : ℂ) *
              f ((CosetSpace.out (d.HxbSub x).subtype q)⁻¹ * (y : d.HmodAGH) *
                CosetSpace.out (d.HxbSub x).subtype q)) y ∂μx ∂m := by
  have := d.isMulRightInvariant_haar_HmodAGH
  have := isMulRightInvariant_haar_HxbSub hss
  have : μH.IsMulRightInvariant := isMulRightInvariant_of_haar μH
  have : μx.IsMulRightInvariant := isMulRightInvariant_of_haar μx
  have h₁ := bp_3_2_5_HmodAGH d x hss Ω hΩ.subset_HxSub hΩ.isOpen hΩ.isClosed
  have h₂ := h₁ hΩ.mul_mem_of_mem_AGHinH hΩ.mul_mem_of_fst_eq_one hΩ.exists_fst_eq_conj
    hΩ.descentJac_gspin_ne_zero hΩ.exists_conj_eq_of_conj_fst_eq hΩ.descentJac_lieHZero_ne_zero
  rw [← index_HxbSub]
  exact h₂ μH μx m hm f hfc hfs hsupp

/-- **`Ω^{H̄}` is the image in `H̄(F)` of `A_G(F) Ω_x^{G(F)} ∩ H(F)`**, for
`Ω = A_{G,H}(F) (Ω_x ∩ H(F))`: `AG_mul_conjSat_inter_H_eq` (Beuzart-Plessis, Astérisque 418, p. 251,
"`Ω ∩ H(F) = (Ω_x ∩ H_x(F))^H`") modulo `A_{G,H}(F)`. -/
theorem mk_mem_conj_descentDomainH_iff (hW : ¬ IsHypPlane d.QW) {Ωx : Set ↥d.G}
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hP : ∀ y ∈ Ωx, d.diag (d.fst y) ∈ Ωx)
    {h : ↥d.H} :
    (∃ k : d.HmodAGH, ∃ y ∈ d.descentDomainH Ωx,
        (QuotientGroup.mk h : d.HmodAGH) = k * QuotientGroup.mk y * k⁻¹) ↔
      (h : ↥d.G) ∈ (d.AG : Set ↥d.G) * d.conjSat Ωx := by
  have key : (h : ↥d.G) ∈ (d.AG : Set ↥d.G) * d.conjSat Ωx ↔
      ∃ k ∈ d.H, ∃ c ∈ d.AGH, ∃ y ∈ Ωx ∩ (d.H : Set ↥d.G), (h : ↥d.G) = k * (c * y) * k⁻¹ := by
    have := Set.ext_iff.mp (AG_mul_conjSat_inter_H_eq hW hΩ hP) (h : ↥d.G)
    exact ⟨fun hh => this.mp ⟨hh, h.property⟩, fun hh => (this.mpr hh).1⟩
  rw [key]
  constructor
  · rintro ⟨k, y, ⟨c, hc, z, hz, e⟩, hk⟩
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective k
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, eq_comm,
      QuotientGroup.eq] at hk
    have ha := Subgroup.mem_subgroupOf.mp hk
    refine ⟨k, k.property, _, d.AGH.mul_mem ha hc, z, hz, ?_⟩
    have hcen := Subgroup.mem_center_iff.mp (d.AGH_le_center ha)
    rw [mul_assoc _ c z, ← e, ← hcen (y : ↥d.G)]
    have h2 := hcen ((k : ↥d.G)⁻¹)
    rw [mul_assoc (k : ↥d.G), mul_assoc (y : ↥d.G), ← h2]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  · rintro ⟨k, hk, c, hc, z, hz, e⟩
    refine ⟨QuotientGroup.mk ⟨k, hk⟩, ⟨c * z, d.H.mul_mem (d.AGH_le_H hc) hz.2⟩,
      ⟨c, hc, z, hz, rfl⟩, ?_⟩
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    exact congrArg _ (Subtype.ext e)

/-- The integrand of `K(f, g)` is supported in `Ω^{H̄}` when `f` is supported in
`A_G(F) Ω_x^{G(F)}`. -/
theorem support_kernelIntegrand_out_subset (hW : ¬ IsHypPlane d.QW) {Ωx : Set ↥d.G}
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hP : ∀ y ∈ Ωx, d.diag (d.fst y) ∈ Ωx)
    (ψ : NontrivialAddChar F) {f : ↥d.G → ℂ}
    (hf : Function.support f ⊆ (d.AG : Set ↥d.G) * d.conjSat Ωx) (g : ↥d.G) :
    (Function.support fun q : d.HmodAGH => kernelIntegrand d ψ f g (Quotient.out q)) ⊆
      {q | ∃ k : d.HmodAGH, ∃ y ∈ d.descentDomainH Ωx, q = k * QuotientGroup.mk y * k⁻¹} := by
  intro q hq
  obtain ⟨a, ha, z, hz, e⟩ := hf (left_ne_zero_of_mul hq)
  have hq' : (QuotientGroup.mk (Quotient.out q) : d.HmodAGH) = q := Quotient.out_eq q
  rw [Set.mem_ofPred_eq, ← hq', mk_mem_conj_descentDomainH_iff hW hΩ hP]
  refine ⟨a, ha, g * z * g⁻¹, conj_mem_conjSat hz g, ?_⟩
  have hcen := Subgroup.mem_center_iff.mp (d.AG_le_center ha) g
  have e' : ((Quotient.out q : ↥d.H) : ↥d.G) = g * (a * z) * g⁻¹ := by
    simp only at e; rw [e]; group
  rw [e', ← mul_assoc g, hcen]
  simp only [mul_assoc]

/-- The change of variables in the inner integral: the integrand of `K(f, g)` at `k⁻¹ y k`,
`k, y ∈ H̄(F)`, is that of `K(f, k g)` at `y`. -/
private theorem kernelIntegrand_out_conj (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    {f : ↥d.G → ℂ} (hf : IsChiEquivariant d χ f) (g : ↥d.G) (k y : d.HmodAGH) :
    kernelIntegrand d ψ f g (Quotient.out (k⁻¹ * y * k)) =
      kernelIntegrand d ψ f (((Quotient.out k : ↥d.H) : ↥d.G) * g) (Quotient.out y) := by
  rw [kernelIntegrand_mul_left_out d χ ψ f hf, QuotientGroup.out_eq']

variable {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- **Semisimple descent of `K(f, g)` at `diag x`** (Beuzart-Plessis, Astérisque 418, (11.6.3),
p. 251, second equality, inner integral; Thesis, proof of Prop 12.3.1).  Let `x ∈ GSpin(W)(F)` be
semisimple, `W` not a hyperbolic plane, `Ω_x = centProdSet Ω' Ω''` a product good domain at `diag x`
as in `exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag`, and
`Ω = A_{G,H}(F) (Ω_x ∩ H(F))`.  For `f` continuous, `χ⁻¹`-equivariant, compactly supported modulo
`A_G(F)` and supported in `A_G(F) Ω_x^{G(F)}`, and every `g ∈ G(F)`,
`K(f, g) = |C_x|⁻¹ ∫_{H̄_x̄(F)\H̄(F)} ∫_{Ω̄} η^{H̄}_x̄(y) f((kg)⁻¹ y (kg)) ξ(y) dy dk`.
`|C_x|` is the index `[Z_{H̄}(x̄)(F) : H̄_x̄(F)]` of (3.2.5) (`index_HxbSub`): the centralizer of
`x̄` in `H̄` need not be connected, although that of `diag x` in `H` is.  Over `ℝ` the formula is
the same (Beuzart-Plessis's (3.2.5) covers both cases), for the domains described at
`IsGoodDomainHbar`. -/
theorem kernelK_eq_descent (hW : ¬ IsHypPlane d.QW)
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω')
    (μx : Measure ↥(d.HxbSub x)) [μx.IsHaarMeasure]
    {m : Measure (CosetSpace (d.HxbSub x).subtype)}
    (hm : IsWeilMeasure (d.HxbSub x).subtype (Measure.haar : Measure d.HmodAGH) μx m)
    (χ : CentralCharOn d) (ψ : NontrivialAddChar F) {f : ↥d.G → ℂ} (hfc : Continuous f)
    (hfχ : IsChiEquivariant d χ f) (hfs : HasCompactSupportModAG d f)
    (hf : Function.support f ⊆ (d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω''))
    (g : ↥d.G) :
    kernelK d ψ f g = (Nat.card (d.pmQuot x) : ℂ)⁻¹ *
      ∫ q, ∫ y : ↥(d.HxbSub x),
        Set.indicator {y : ↥(d.HxbSub x) | ∃ z ∈ d.descentDomainH (d.centProdSet hx Ω' Ω''),
            (y : d.HmodAGH) = QuotientGroup.mk z}
          (fun y : ↥(d.HxbSub x) =>
            (descentJac d.lieHZero (d.hUnit (d.diagH x))
                (d.hUnit (Quotient.out (y : d.HmodAGH))) : ℂ) *
              kernelIntegrand d ψ f
                (((Quotient.out (CosetSpace.out (d.HxbSub x).subtype q : d.HmodAGH) :
                  ↥d.H) : ↥d.G) * g)
                (Quotient.out (y : d.HmodAGH))) y ∂μx ∂m := by
  rw [kernelK, (isGoodDomainHbar_descentDomainH hp hs hP).integral_eq hss Measure.haar μx hm
    (continuous_kernelIntegrand_out d χ ψ hfc hfχ g)
    (hasCompactSupport_kernelIntegrand_out d ψ hfs g)
    (support_kernelIntegrand_out_subset hW hp.isGoodDomain
      (fun _ h => diag_fst_mem_centProdSet hP h) ψ hf g)]
  simp only [kernelIntegrand_out_conj χ ψ hfχ]

/-- **Semisimple descent of `J(f)` at `diag x`** (Beuzart-Plessis, Astérisque 418, (11.6.3), p. 251,
second equality; Thesis, proof of Prop 12.3.1): `kernelK_eq_descent` under the integral over
`H(F)\G(F)/A_G(F)`, for `f` continuous, `χ`-equivariant and compactly supported modulo `A_G(F)`,
supported in `A_G(F) Ω_x^{G(F)}`; the factor `|C_x|⁻¹` is the index of `kernelK_eq_descent`.
Strong cuspidality is not used here: it enters with the convergence of the outer integral.  Over
`ℝ` and `ℂ` the statement is the same for strongly cuspidal Schwartz functions whose support has
closure in `A_G(F) Ω_x^{G(F)}`. -/
theorem distribJ_eq_descent (hW : ¬ IsHypPlane d.QW)
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω')
    (μx : Measure ↥(d.HxbSub x)) [μx.IsHaarMeasure]
    {m : Measure (CosetSpace (d.HxbSub x).subtype)}
    (hm : IsWeilMeasure (d.HxbSub x).subtype (Measure.haar : Measure d.HmodAGH) μx m)
    (χ : CentralCharOn d) (ψ : NontrivialAddChar F) {f : ↥d.G → ℂ} (hfc : Continuous f)
    (hfχ : IsChiEquivariant d χ f) (hfs : HasCompactSupportModAG d f)
    (hf : Function.support f ⊆ (d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω'')) :
    distribJ d ψ f = (Nat.card (d.pmQuot x) : ℂ)⁻¹ *
      ∫ p : d.HGQuot, ∫ q, ∫ y : ↥(d.HxbSub x),
        Set.indicator {y : ↥(d.HxbSub x) | ∃ z ∈ d.descentDomainH (d.centProdSet hx Ω' Ω''),
            (y : d.HmodAGH) = QuotientGroup.mk z}
          (fun y : ↥(d.HxbSub x) =>
            (descentJac d.lieHZero (d.hUnit (d.diagH x))
                (d.hUnit (Quotient.out (y : d.HmodAGH))) : ℂ) *
              kernelIntegrand d ψ f
                (((Quotient.out (CosetSpace.out (d.HxbSub x).subtype q : d.HmodAGH) :
                  ↥d.H) : ↥d.G) *
                  Quotient.out (CosetSpace.out d.toGmodAG p : d.GmodAG))
                (Quotient.out (y : d.HmodAGH))) y ∂μx ∂m ∂d.weilMeasureHG := by
  simp only [distribJ, kernelK_eq_descent hW hss hp hs hP μx hm χ ψ hfc hfχ hfs hf,
    integral_const_mul]

end GGPData

end GSpinGGP
