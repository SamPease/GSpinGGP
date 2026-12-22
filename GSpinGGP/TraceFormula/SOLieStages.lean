/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.WeilBind
import GSpinGGP.TraceFormula.SOLieUnfold
import GSpinGGP.TraceFormula.SOLieConvergent
import GSpinGGP.TraceFormula.W1Untruncated

/-!
# Unfolding `J^Lie` on pure tensors to Waldspurger's `I(θ_W, θ_V)`

For a Luo datum `L` (`V = W ⊕ D ⊕ Z`, neither `W` nor `V` a hyperbolic plane), `Ḡ = SO(W) × SO(V)`
and `H̄ = SO(W) ⋉ N` project onto `SO(V)` and `U(F)SO(W)(F)` via `gbarProdEquiv` and `hbarUHEquiv`,
identifying `H̄ ⊆ Ḡ` with the graph `{(uhW x, x) | x ∈ U(F)SO(W)(F)} ⊆ SO(W) × SO(V)`.  Applying the
graph-quotient Weil formula in stages (`integral_cosetSpace_graph`, `Foundations/WeilBind.lean`) to
`K^Lie(f_W ⊗ f_V, ·)` and evaluating the inner `SO(W)(F)`-integral
(`integral_kernelLie_gbarProdEquiv_eq_Ig`, `TraceFormula/SOLieUnfold.lean`) unfolds `J^Lie` on pure
tensors of very cuspidal functions to Waldspurger's `I(θ_W, f_V)` and hence, by Waldspurger 2010
Thm 7.9 (Compositio Math. 146, p. 1220; `integral_Ig_eq_Igeom`), to `I(θ_W, θ_V)`.

The identity for a single pure tensor is computed here; it is not printed in either source (Luo
proves his Thm 7.3.3 by induction).

## Main statements

* `LuoDatum.modularCharacter_SOW_eq_one`, `LuoDatum.isMulRightInvariant_haar_SOW`: `SO(W)(F)` is
  unimodular (`modularCharacter_SOu_eq_one`);
* `LuoDatum.uhWHom`: the `SO(W)`-component `x ↦ uhW x` on `U(F)SO(W)(F)` as a continuous
  homomorphism `U(F)SO(W)(F) →* SO(W)(F)`;
* `LuoDatum.stronglyMeasurable_kernelLie`: `x ↦ K^Lie(f, x)` is strongly measurable on `Ḡ(F)`;
* `LuoDatum.distribJLie_pureTensorLie_eq_integral_Ig`: `g ↦ I(θ_W, f_V, g)` is integrable on
  `U(F)SO(W)(F)\SO(V)(F)` and `J^Lie(f_W ⊗ f_V) = ∫ I(θ_W, f_V, g) dg`;
* `LuoDatum.distribJLie_pureTensorLie_eq_Igeom`: `J^Lie(f_W ⊗ f_V) = I(θ_W, θ_V)`.
-/

noncomputable section

open MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## Unimodularity of `SO(W)(F)` and `H̄(F)` -/

section Unimodular

/-- `SO(W)(F)` is second countable. -/
instance instSecondCountableTopologySOW : SecondCountableTopology ↥L.SOW :=
  subgroup_secondCountableTopology F L.EndW L.SOW

/-- **`SO(W)(F)` is unimodular** (`modularCharacter_SOu_eq_one`). -/
theorem modularCharacter_SOW_eq_one (x : ↥L.SOW) : Measure.modularCharacter x = 1 :=
  modularCharacter_SOu_eq_one (τ := L.instTopologicalSpaceEndW)
    (hτ := L.instIsTopologicalRingEndW) (hlc := L.instLocallyCompactSpaceSOW)
    (ht2 := L.instT2SpaceSOW) (hsc := L.instSecondCountableTopologySOW)
    (mS := L.instMeasurableSpaceSOW) (hb := L.instBorelSpaceSOW)
    ((isNondeg_iff_nondegenerate L.QW).1 L.nondeg) x

/-- The Haar measure of `SO(W)(F)` is right invariant (`modularCharacter_SOW_eq_one`). -/
instance isMulRightInvariant_haar_SOW : (Measure.haar : Measure ↥L.SOW).IsMulRightInvariant :=
  ⟨fun g =>
    map_mul_right_haar_eq_self_of_modularCharacter_eq_one (L.modularCharacter_SOW_eq_one g)⟩

/-- Every Haar measure on `H̄(F)` is right invariant (`H̄(F) ≅ U(F)SO(W)(F)`, `hbarUHEquiv`, and
`U(F)SO(W)(F)` is unimodular, `isMulRightInvariant_haar_UHbar`). -/
theorem isMulRightInvariant_Hbar (μH : Measure ↥L.Hbar) [μH.IsHaarMeasure] :
    μH.IsMulRightInvariant := by
  haveI : (μH.map L.hbarUHEquiv).IsHaarMeasure :=
    L.hbarUHEquiv.toMulEquiv.isHaarMeasure_map μH
      L.hbarUHEquiv.continuous L.hbarUHEquiv.symm.continuous
  haveI : (μH.map L.hbarUHEquiv).IsMulRightInvariant :=
    isMulRightInvariant_of_haar (μH.map L.hbarUHEquiv)
  have heq : (μH.map L.hbarUHEquiv).map L.hbarUHEquiv.symm = μH :=
    L.hbarUHEquiv.symm.toHomeomorph.toMeasurableEquiv.map_map_symm
  rw [← heq]
  exact Measure.isMulRightInvariant_map L.hbarUHEquiv.symm.toMulEquiv.toMulHom
    L.hbarUHEquiv.symm.continuous.measurable L.hbarUHEquiv.symm.surjective

end Unimodular

/-! ## The graph homomorphism `U(F)SO(W)(F) →* SO(W)(F)` -/

section GraphHom

/-- The `SO(W)`-component `x ↦ uhW x` on `U(F)SO(W)(F)`, as a homomorphism
`U(F)SO(W)(F) →* SO(W)(F)` (first factor of `H̄(F) ≅ U(F)SO(W)(F)` inside
`Ḡ(F) ≅ SO(W)(F) × SO(V)(F)`). -/
def uhWHom : ↥L.UHbar →* ↥L.SOW :=
  (MonoidHom.fst ↥L.SOW ↥L.SOV).comp
    (L.gbarProdEquiv.symm.toMonoidHom.comp
      (L.Hbar.subtype.comp L.hbarUHEquiv.symm.toMonoidHom))

@[simp] theorem coe_uhWHom (x : ↥L.UHbar) :
    ((L.uhWHom x : ↥L.SOW) : L.EndWˣ) = L.uhW x :=
  L.unitFst_unitPair (L.uhW x) ((x : ↥L.SOV) : L.EndVˣ)

theorem continuous_uhWHom : Continuous L.uhWHom :=
  continuous_fst.comp
    (L.gbarProdEquiv.symm.continuous.comp
      (continuous_subtypeVal.comp L.hbarUHEquiv.symm.continuous))

/-- Under `H̄(F) ≅ U(F)SO(W)(F)` and `Ḡ(F) ≅ SO(W)(F) × SO(V)(F)`, the inclusion `H̄ ↪ Ḡ` is the
graph homomorphism `x ↦ (uhWHom x, x)`. -/
theorem uhWHom_prod_hbarUHEquiv (h : ↥L.Hbar) :
    (L.uhWHom.prod L.UHbar.subtype) (L.hbarUHEquiv h) =
      L.gbarProdEquiv.symm (L.Hbar.subtype h) := by
  refine Prod.ext ?_ rfl
  simp [uhWHom]

end GraphHom

/-! ## Measurability of `K^Lie(f, ·)` -/

section Measurable

/-- **`x ↦ K^Lie(f, x)` is strongly measurable on `Ḡ(F)`** for a continuous `f` on `𝔤(F)` and
any s-finite measure `μ` on `𝔥(F)` (`StronglyMeasurable.integral_prod_right'`). -/
theorem stronglyMeasurable_kernelLie (ψ : NontrivialAddChar F) (μ : Measure ↥L.lieH) [SFinite μ]
    {f : ↥L.lie → ℂ} (hf : Continuous f) :
    StronglyMeasurable fun x : ↥L.Gbar => L.kernelLie ψ μ f x := by
  haveI := t2Space_of_moduleTopology F L.Amb
  haveI := isTopologicalRing_of_moduleTopology F L.Amb
  haveI : SecondCountableTopology ↥L.Gbar := subgroup_secondCountableTopology F L.Amb L.Gbar
  obtain ⟨_, _, _, _, _⟩ := submodule_topology L.lieH
  haveI : BorelSpace (↥L.Gbar × ↥L.lieH) := Prod.borelSpace
  have hmem : ∀ (x : ↥L.Gbar) (X : ↥L.lieH), L.conjInv x (X : L.Amb) ∈ L.lie := fun x X => by
    have h := L.conj_mem_lie_of_mem_Gbar (x⁻¹ : ↥L.Gbar) (x⁻¹).property X X.property.1
    unfold conjInv
    simpa [Subgroup.coe_inv] using h
  let φ : ↥L.Gbar × ↥L.lieH → ↥L.lie := fun p => ⟨L.conjInv p.1 (p.2 : L.Amb), hmem p.1 p.2⟩
  have hconj_cont : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun x : ↥L.Gbar =>
        ((((x : ↥L.Gbar) : L.Ambˣ)⁻¹ : L.Ambˣ) : L.Amb) :=
      Units.continuous_coe_inv.comp continuous_subtypeVal
    have h2 : Continuous fun x : ↥L.Gbar => (((x : ↥L.Gbar) : L.Ambˣ) : L.Amb) :=
      Units.continuous_val.comp continuous_subtypeVal
    exact ((h1.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)).mul
      (h2.comp continuous_fst)
  have hxi_cont : Continuous fun X : ↥L.lieH => L.xi ψ (X : L.Amb) := by
    have hEq : (fun X : ↥L.lieH => L.xi ψ (X : L.Amb)) =
        (fun N : ↥L.lieU => (ψ (L.xiArg (fun _ => 1) (L.asV (N : L.EndV))) : ℂ)) ∘
          Prod.snd ∘ L.lieHCLE := by
      funext X
      simp only [Function.comp_apply, xi]
      congr 2
      rw [L.lam_eq_xiArg_one]
      have hsnd := L.sndA_lieHCLE_symm (L.lieHCLE X)
      rw [ContinuousLinearEquiv.symm_apply_apply] at hsnd
      rw [hsnd, L.xiArg_extLie_add]
    rw [hEq]
    exact (L.continuous_xiArg_lieU ψ (fun _ => 1)).comp (continuous_snd.comp L.lieHCLE.continuous)
  have hcont : Continuous fun p : ↥L.Gbar × ↥L.lieH =>
      L.extFn f (L.conjInv p.1 (p.2 : L.Amb)) * L.xi ψ (p.2 : L.Amb) := by
    have hEq : (fun p : ↥L.Gbar × ↥L.lieH =>
        L.extFn f (L.conjInv p.1 (p.2 : L.Amb)) * L.xi ψ (p.2 : L.Amb)) =
        fun p : ↥L.Gbar × ↥L.lieH => f (φ p) * L.xi ψ (p.2 : L.Amb) := by
      funext p
      unfold extFn
      rw [dite_eq_left_of_eq_true (eq_true (hmem p.1 p.2))]
    rw [hEq]
    exact (hf.comp hconj_cont).mul (hxi_cont.comp continuous_snd)
  unfold kernelLie
  exact hcont.stronglyMeasurable.integral_prod_right'

end Measurable

/-! ## Unfolding `J^Lie` on pure tensors -/

section Stages

variable {L} {ψ : NontrivialAddChar F}

/-- **Unfolding `J^Lie` on a pure tensor of very cuspidal functions**: for `W` and `V` not
hyperbolic planes, `I` a `W1Input` with `ξ_i = 1` and `I.μUH` matching `μH` under `H̄ ≅ UH`,
`μ` `exp`-compatible with `μH`, `m` the Weil measure on `H̄\Ḡ` for `(μW × I.μG) ∘ gbarProdEquiv⁻¹`
and `μH`, very cuspidal `f_W` on `so(W)` with representing `θ_W`, and very cuspidal `f_V` on
`so(V)`: the Waldspurger integrand `g ↦ I(θ_W, f_V, g)` is `I.m`-integrable on `UH\SO(V)` and

  `J^Lie(f_W ⊗ f_V) = ∫_{U(F)SO(W)(F)\SO(V)(F)} I(θ_W, f_V, g) dg`

(Luo §4 against Waldspurger 2010 §7.9, p. 1219).  Obtained by transporting `m` to the graph
quotient `{(uhW x, x)}\(SO(W) × SO(V))`, applying `integral_cosetSpace_graph` to
`K^Lie(f_W ⊗ f_V, ·) ∘ gbarProdEquiv` (which is integrable by `integrable_kernelLie_of_isScusp`),
and rewriting the inner `SO(W)`-integral by `integral_kernelLie_gbarProdEquiv_eq_Ig`.
Through `integrable_kernelLie_of_isScusp` this inherits the dependency on `kernelK_bound_scusp`. -/
theorem distribJLie_pureTensorLie_eq_integral_Ig (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    (I : L.W1Input ψ) (hξ : I.ξc = fun _ => 1)
    {μW : Measure ↥L.SOW} [μW.IsHaarMeasure]
    {μH : Measure ↥L.Hbar} [μH.IsHaarMeasure] (hUH : I.μUH = μH.map L.hbarUHEquiv)
    {μ : Measure ↥L.lieH} (hexp : L.IsExpCompatH μH μ)
    {m : Measure (CosetSpace L.Hbar.subtype)}
    (hm : IsWeilMeasure L.Hbar.subtype ((μW.prod I.μG).map L.gbarProdEquiv) μH m)
    {fW θW : ↥L.soW → ℂ} (hfW : L.IsVeryCuspidalW fW) (hθW : L.IsThetaFW1W ψ μW fW θW)
    {fV : ↥L.soV → ℂ} (hfV : L.IsVeryCuspidal fV) :
    Integrable (fun q => I.Ig θW fV (CosetSpace.out L.UHbar.subtype q)) I.m ∧
      L.distribJLie ψ μ m (L.pureTensorLie fW fV) =
        ∫ q, I.Ig θW fV (CosetSpace.out L.UHbar.subtype q) ∂I.m := by
  haveI := I.μG_haar
  haveI := I.μUH_haar
  haveI : μW.IsMulRightInvariant := isMulRightInvariant_of_haar μW
  haveI : I.μG.IsMulRightInvariant := isMulRightInvariant_of_haar I.μG
  haveI : I.μUH.IsMulRightInvariant := isMulRightInvariant_of_haar I.μUH
  haveI : μH.IsMulRightInvariant := L.isMulRightInvariant_Hbar μH
  haveI : SecondCountableTopology ↥L.Hbar :=
    L.hbarUHEquiv.toHomeomorph.isEmbedding.secondCountableTopology
  haveI : MeasurableMul ↥L.Hbar := inferInstance
  haveI := submodule_isTopologicalAddGroup L.lieH
  obtain ⟨_, _, _, _, _⟩ := submodule_topology L.lieH
  haveI : μ.IsAddHaarMeasure := hexp.1
  haveI : ((μW.prod I.μG).map L.gbarProdEquiv).IsHaarMeasure :=
    L.gbarProdEquiv.toMulEquiv.isHaarMeasure_map (μW.prod I.μG)
      L.gbarProdEquiv.continuous L.gbarProdEquiv.symm.continuous
  have hconj : ∀ u : ↥L.Hbar, μH.map (fun h => u⁻¹ * h * u) = μH := fun u => by
    have hcomp : (fun h : ↥L.Hbar => u⁻¹ * h * u) = (· * u) ∘ (u⁻¹ * ·) := rfl
    rw [hcomp, ← Measure.map_map (continuous_mul_const u).measurable
      (continuous_const_mul u⁻¹).measurable, map_mul_left_eq_self, map_mul_right_eq_self]
  -- transport the Weil measure `m` from `H̄\Ḡ` to the graph quotient `{(uhW x, x)}\(SO(W) × SO(V))`
  let ι := L.uhWHom.prod L.UHbar.subtype
  let ē := CosetSpace.mapHomeomorph L.Hbar.subtype ι L.hbarUHEquiv.toMulEquiv
    L.gbarProdEquiv.symm L.uhWHom_prod_hbarUHEquiv
  have hm₁ : IsWeilMeasure ι (μW.prod I.μG) I.μUH (m.map ē) := by
    have h1 := hm.map L.hbarUHEquiv L.gbarProdEquiv.symm L.uhWHom_prod_hbarUHEquiv
    have hGeq : ((μW.prod I.μG).map L.gbarProdEquiv).map L.gbarProdEquiv.symm = μW.prod I.μG :=
      L.gbarProdEquiv.symm.toHomeomorph.toMeasurableEquiv.map_map_symm
    rwa [hGeq, ← hUH] at h1
  -- the kernel pulled back to `SO(W) × SO(V)` is strongly measurable, graph-invariant, integrable
  let Φ : ↥L.SOW × ↥L.SOV → ℂ :=
    fun p => L.kernelLie ψ μ (L.pureTensorLie fW fV) (L.gbarProdEquiv p)
  have hΦm : StronglyMeasurable Φ :=
    (L.stronglyMeasurable_kernelLie ψ μ
      (L.isTestFn_pureTensorLie hfW.1 hfV.1).1.continuous).comp_measurable
      L.gbarProdEquiv.continuous.measurable
  have hΦ : ∀ (s : ↥L.UHbar) (p : ↥L.SOW × ↥L.SOV),
      Φ ((L.uhWHom s, (s : ↥L.SOV)) * p) = Φ p := by
    intro s p
    change L.kernelLie ψ μ (L.pureTensorLie fW fV)
      (L.gbarProdEquiv (L.uhWHom s * p.1, (s : ↥L.SOV) * p.2)) = _
    rw [show L.uhWHom s = ⟨L.uhW s, L.uhW_mem s⟩ from Subtype.ext (L.coe_uhWHom s),
      L.gbarProdEquiv_uhW_mul s p.1 p.2]
    exact L.kernelLie_mul_left ψ hconj hexp _ (L.uhToHbar s).property _
  have hint₀ : Integrable (fun q => L.kernelLie ψ μ (L.pureTensorLie fW fV)
      (CosetSpace.out L.Hbar.subtype q)) m :=
    L.integrable_kernelLie_of_isScusp hW hV ψ _ μH μ m hm (L.isScusp_pureTensorLie hfW hfV)
  have hΦcomp : (fun q => Φ (L.gbarProdEquiv.symm (CosetSpace.out L.Hbar.subtype q))) =
      fun q => L.kernelLie ψ μ (L.pureTensorLie fW fV) (CosetSpace.out L.Hbar.subtype q) := by
    funext q
    simp [Φ]
  have hint₁ : Integrable (fun q => Φ (CosetSpace.out ι q)) (m.map ē) :=
    (integrable_map_mapHomeomorph_iff L.hbarUHEquiv.toMulEquiv L.gbarProdEquiv.symm
      L.uhWHom_prod_hbarUHEquiv m Φ hΦ).2 (hΦcomp.symm ▸ hint₀)
  -- apply the graph-quotient Weil formula in stages and evaluate the inner `SO(W)`-integral
  obtain ⟨hint_Ig, heq_int⟩ := integral_cosetSpace_graph L.isClosed_UHbar L.continuous_uhWHom
    μW I.μG I.μUH hm₁ I.hm Φ hΦm hΦ hint₁
  have hmeas : μ.map L.lieHCLE = I.μ𝔥.prod I.μ𝔲 := L.map_lieHCLE_eq_prod I hexp hUH
  have hinner : ∀ g : ↥L.SOV, ∫ a : ↥L.SOW, Φ (a, g) ∂μW = I.Ig θW fV g := fun g =>
    integral_kernelLie_gbarProdEquiv_eq_Ig I hξ hmeas hfW.1 hθW hfV.1 g
  refine ⟨hint_Ig.congr (Eventually.of_forall fun q => hinner _), ?_⟩
  have hJeq : L.distribJLie ψ μ m (L.pureTensorLie fW fV) =
      ∫ q, Φ (CosetSpace.out ι q) ∂(m.map ē) := by
    rw [integral_map_mapHomeomorph L.hbarUHEquiv.toMulEquiv L.gbarProdEquiv.symm
      L.uhWHom_prod_hbarUHEquiv m Φ hΦ, hΦcomp]
    rfl
  rw [hJeq, heq_int]
  exact integral_congr_ae (Eventually.of_forall fun q => hinner _)

/-- **`J^Lie(f_W ⊗ f_V) = I(θ_W, θ_V)`** for pure tensors of very cuspidal functions (Luo §4,
Thm 7.3.3 against Waldspurger 2010 Thm 7.9, p. 1220), neither `W` nor `V` a hyperbolic plane:
unfolding by `distribJLie_pureTensorLie_eq_integral_Ig` and evaluating the outer integral by
`integral_Ig_eq_Igeom`. -/
theorem distribJLie_pureTensorLie_eq_Igeom (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    (I : L.W1Input ψ) (hξ : I.ξc = fun _ => 1)
    {μW : Measure ↥L.SOW} [μW.IsHaarMeasure]
    {μH : Measure ↥L.Hbar} [μH.IsHaarMeasure] (hUH : I.μUH = μH.map L.hbarUHEquiv)
    {μ : Measure ↥L.lieH} (hexp : L.IsExpCompatH μH μ)
    {m : Measure (CosetSpace L.Hbar.subtype)}
    (hm : IsWeilMeasure L.Hbar.subtype ((μW.prod I.μG).map L.gbarProdEquiv) μH m)
    {fW θW : ↥L.soW → ℂ} (hfW : L.IsVeryCuspidalW fW) (hθW : L.IsThetaFW1W ψ μW fW θW)
    {fV θV : ↥L.soV → ℂ} (hfV : L.IsVeryCuspidal fV) (hθV : L.IsThetaFW1 ψ I.μG fV θV) :
    L.distribJLie ψ μ m (L.pureTensorLie fW fV) = I.Igeom θW θV := by
  obtain ⟨hint, heq⟩ := distribJLie_pureTensorLie_eq_integral_Ig hW hV I hξ hUH hexp hm
    hfW hθW hfV
  exact heq.trans (integral_Ig_eq_Igeom L.isNondeg_QV hV I hθW.1 hfV hθV hint)

end Stages

end LuoDatum

end GSpinGGP
