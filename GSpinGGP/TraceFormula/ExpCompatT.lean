/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieAlgebra
import GSpinGGP.Foundations.ExpHaar

/-!
# The `exp`-compatible measure on `𝔱⁰(F)`

`exists_isExpCompatT`: for the tori `T = T_x` of `Γ(G,H)`, an additive Haar measure on
`𝔱⁰(F)` compatible through `exp` with the probability Haar measure on `T(F)/A_{G,H}(F)`
(`IsExpCompatT`, defined in `TraceFormula/LieAlgebra.lean`). It is a leaf file so that
`LieAlgebra.lean` need not import the analysis of `Foundations/ExpHaar.lean`. On the way,
`mem_torusOf_of_expA_of_commute`: `e^X ∈ T_x` as soon as `e^X ∈ GSpin(W)(F)`, for `X ∈ gspin(W)`
commuting with `x` and killing `W'_x` (no smallness), in particular for `X ∈ 𝔱⁰`
(`mem_torusOf_of_expA`). Shared ingredients of `exp` charts of `T(F)/F^×`: `mem_scalarsIn_iff`,
`isEmbedding_coe_subgroup_gspin`, `eventually_exists_sub_algebraMap_mem_soSub`.
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.style.haveILetI false

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- **`e^X ∈ T_x` for `X ∈ gspin(W)` commuting with `x` and killing `W'_x`**, as soon as
`e^X ∈ GSpin(W)(F)` (no smallness): `e^X` commutes with `x`, as `X` does, and fixes `W'_x`, as `X`
kills it. -/
theorem mem_torusOf_of_expA_of_commute {x : ↥(GSpin d.QW)} {X : CliffordAlgebra d.QW}
    (hX0 : X ∈ gspin d.QW)
    (hXx : Commute X ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hXW : ∀ w ∈ fixedSub x, adV d.QW X w = 0) {g : ↥(GSpin d.QW)}
    (hg : ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X) :
    g ∈ d.torusOf x := by
  refine ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_, fun w hw => ?_⟩
  · apply Subtype.ext
    apply Units.ext
    simp only [Subgroup.coe_mul, Units.val_mul]
    rw [hg]
    exact (commute_expA_of_commute (F := F) hXx.symm).eq.symm
  · have hc : Commute (CliffordAlgebra.ι d.QW w) X := by
      have := ι_adV hX0 w
      rw [hXW w hw, map_zero] at this
      exact (sub_eq_zero.mp this.symm).symm
    apply CliffordAlgebra.ι_injective d.QW
    have e : ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * CliffordAlgebra.ι d.QW w =
        CliffordAlgebra.ι d.QW w * ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      rw [hg]; exact (commute_expA_of_commute (F := F) hc).eq.symm
    rw [ι_specP, e, mul_assoc, Units.mul_inv, mul_one]

/-- **`e^X ∈ T_x` for `X ∈ 𝔱⁰` with `e^X ∈ GSpin(W)(F)`** (no smallness;
`mem_torusOf_of_expA_of_commute`, as `W'_x ⊆ W^{T_x}`). -/
theorem mem_torusOf_of_expA {x : ↥(GSpin d.QW)} {X : CliffordAlgebra d.QW}
    (hX : X ∈ d.lieTorus (d.torusOf x)) {g : ↥(GSpin d.QW)}
    (hg : ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X) :
    g ∈ d.torusOf x :=
  d.mem_torusOf_of_expA_of_commute hX.1.1 (hX.2.1 x (d.self_mem_torusOf x)).symm
    (fun w hw => hX.2.2 w ((Submodule.mem_iInf _).mpr fun t =>
      LinearMap.mem_ker.mpr (by simp [t.2.2 w hw]))) hg

/-- The scalars of a subgroup `T ⊆ GSpin(W)(F)` are its elements that are scalars in `C(W)`. -/
theorem mem_scalarsIn_iff (T : Subgroup ↥(GSpin d.QW)) (t : ↥T) :
    t ∈ d.scalarsIn T ↔ (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
      Set.range (algebraMap F (CliffordAlgebra d.QW)) := by
  rw [scalarsIn, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨(c : F), by rw [← hc]; rfl⟩
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact Units.ne_zero _ hc.symm
    exact ⟨Units.mk0 c hc0, Subtype.ext (Units.ext hc)⟩

/-- A subgroup of `GSpin(W)(F)` embeds topologically in `C(W)`. -/
theorem isEmbedding_coe_subgroup_gspin (T : Subgroup ↥(GSpin d.QW)) :
    Topology.IsEmbedding fun t : ↥T =>
      (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
  (isEmbedding_units_val F).comp
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)

/-- **A logarithm of an element of `GSpin(W)(F)` near `0` is a scalar plus an element of
`so(W)` commuting with whatever the element commutes with**: `W ∈ gspin(W) = F·1 ⊕ so(W)`
(`eventually_mem_gspin_of_expA_mem`, `gspin_eq_span_one_sup_soSub`), and what commutes with `e^W`
commutes with `W` for `W` small (`exists_nhds_commute_of_commute_expA`). -/
theorem eventually_exists_sub_algebraMap_mem_soSub :
    ∀ᶠ W in 𝓝 (0 : CliffordAlgebra d.QW), ∀ g : ↥(GSpin d.QW),
      ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F W →
      ∃ c : F, W - algebraMap F (CliffordAlgebra d.QW) c ∈ soSub d.QW ∧
        ∀ y : CliffordAlgebra d.QW,
          Commute y ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
            Commute y (W - algebraMap F (CliffordAlgebra d.QW) c) := by
  obtain ⟨U₂, hU₂, h₂⟩ := exists_nhds_commute_of_commute_expA F (A := CliffordAlgebra d.QW)
  filter_upwards [eventually_mem_gspin_of_expA_mem (F := F) d.QW, hU₂] with W hW hWU g hg
  have hWg : W ∈ (gspin d.QW).toSubmodule := hW g hg
  rw [gspin_eq_span_one_sup_soSub] at hWg
  obtain ⟨a, ha, S, hS, hWS⟩ := Submodule.mem_sup.mp hWg
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
  have hWS' : W - algebraMap F (CliffordAlgebra d.QW) c = S := by
    rw [← hWS, Algebra.algebraMap_eq_smul_one]; abel
  refine ⟨c, by rw [hWS']; exact hS, fun y hy => ?_⟩
  rw [hg] at hy
  exact (h₂ W hWU y hy).sub_right (Algebra.commutes c y).symm

/-- **`e^X ∈ T_x` for `X ∈ 𝔱⁰` near `0`**: `e^X ∈ GSpin(W)(F)` for `X ∈ so_Cliff(W)` small
(`MovedPart.exists_nhds_expA_mem_GSpin`), and then `mem_torusOf_of_expA`. -/
theorem eventually_exists_mem_torusOf_eq_expA (x : ↥(GSpin d.QW)) :
    ∀ᶠ X in 𝓝 (0 : CliffordAlgebra d.QW), X ∈ d.lieTorus (d.torusOf x) →
      ∃ t : ↥(d.torusOf x),
        (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X := by
  obtain ⟨U₁, hU₁, h₁⟩ := MovedPart.exists_nhds_expA_mem_GSpin (F := F) d.QW
  filter_upwards [hU₁] with X hX hXT
  obtain ⟨g, hg⟩ := h₁ X hX hXT.1.1
  exact ⟨⟨g, d.mem_torusOf_of_expA hXT hg⟩, hg⟩

/-- **The `exp` chart of `T(F)/A_{G,H}(F)`** for the tori `T = T_x` of `Γ(G,H)` (BP §1.6, §11.1;
Thesis §12.1): an additive Haar measure `μ` on `𝔱⁰(F)` and a map `Φ : 𝔱⁰(F) → T(F)/A_{G,H}(F)`,
`Φ(X) = e^X A_{G,H}(F)` on an open `U ∋ 0`, continuous there, carrying neighbourhoods of `0` to
neighbourhoods of `1`, with `μ(S) = vol(Φ(S))` for measurable `S ⊆ U` (probability Haar measure).
`T(F)` is commutative, so `exp` is a homomorphism on a small lattice of `𝔱⁰(F)`
(`𝔱 = Lie(A_{G,H}) ⊕ 𝔱⁰`). Proved via `exists_expA_chart`, with `j : T(F) → C(W)ˣ` and the scalars
`A_{G,H}(F) ⊆ T(F)`. -/
theorem exists_expA_chart_torusOf {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    letI : MeasurableSpace (d.TorusQuot (d.torusOf x)) := borel _
    haveI : BorelSpace (d.TorusQuot (d.torusOf x)) := ⟨rfl⟩
    ∃ μ : Measure ↥(d.lieTorus (d.torusOf x)), μ.IsAddHaarMeasure ∧
      ∃ (Φ : ↥(d.lieTorus (d.torusOf x)) → d.TorusQuot (d.torusOf x))
        (U : Set ↥(d.lieTorus (d.torusOf x))), IsOpen U ∧ (0 : ↥(d.lieTorus (d.torusOf x))) ∈ U ∧
        ContinuousOn Φ U ∧ (∀ W ∈ 𝓝 (0 : ↥(d.lieTorus (d.torusOf x))), Φ '' W ∈ 𝓝 1) ∧
        (∀ X ∈ U, ∃ t : ↥(d.torusOf x),
          (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
            expA F (X : CliffordAlgebra d.QW) ∧ Φ X = (t : d.TorusQuot (d.torusOf x))) ∧
        ∀ S ⊆ U, MeasurableSet S → μ S = probHaar (d.TorusQuot (d.torusOf x)) (Φ '' S) := by
  letI := isTopologicalRing_of_moduleTopology F (CliffordAlgebra d.QW)
  haveI := t2Space_of_moduleTopology F (CliffordAlgebra d.QW)
  haveI := submodule_isTopologicalAddGroup (d.lieTorus (d.torusOf x))
  obtain ⟨_, _, _, _, _⟩ := submodule_topology (d.lieTorus (d.torusOf x))
  set T := d.torusOf x with hT
  have hxT : x ∈ T := ⟨Subgroup.mem_centralizer_iff.mpr fun h hh => by
    rw [Set.mem_singleton_iff] at hh; rw [hh], fun v hv => by
    simpa [sub_eq_zero] using LinearMap.mem_ker.mp hv⟩
  let j : ↥T →* (CliffordAlgebra d.QW)ˣ := (GSpin d.QW).subtype.comp T.subtype
  have hj : Topology.IsEmbedding
      fun t : ↥T => ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    d.isEmbedding_coe_subgroup_gspin T
  have hZ : ∀ t : ↥T, t ∈ d.scalarsIn T ↔
      ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
        Set.range (algebraMap F (CliffordAlgebra d.QW)) :=
    d.mem_scalarsIn_iff T
  have hscal : ∀ c : F, c ≠ 0 → ∃ t : ↥T,
      ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        algebraMap F (CliffordAlgebra d.QW) c :=
    fun c hc => ⟨⟨scalarGSpin d.QW (Units.mk0 c hc), d.scalar_mem_torusOf x _⟩, rfl⟩
  have h𝔤 : ∀ t : F, algebraMap F (CliffordAlgebra d.QW) t ∈ d.lieTorus T → t = 0 :=
    fun t ht => eq_zero_of_algebraMap_mem_soSub ht.1
  have hexp : ∀ᶠ X in 𝓝 (0 : CliffordAlgebra d.QW), X ∈ d.lieTorus T →
      ∃ t : ↥T, ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X :=
    d.eventually_exists_mem_torusOf_eq_expA x
  have hlog : ∀ᶠ W in 𝓝 (0 : CliffordAlgebra d.QW), ∀ t : ↥T,
      ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F W →
      ∃ c : F, W - algebraMap F (CliffordAlgebra d.QW) c ∈ d.lieTorus T := by
    filter_upwards [d.eventually_exists_sub_algebraMap_mem_soSub] with W hW t ht
    obtain ⟨c, hS, hc⟩ := hW t ht
    refine ⟨c, hS, fun t' ht' => (hc _ ?_).eq, fun w hw => ?_⟩
    · exact congrArg (fun g : GSpin d.QW => ((g : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW)) (hx.2.1 t' ht' (t : GSpin d.QW) t.2).eq
    · have hfix : specP d.QW (t : GSpin d.QW) w = w := by
        have h0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hw t)
        simpa [sub_eq_zero] using h0
      have e2 := ι_adV hS.1 w
      rw [(hc _ (commute_ι_of_specP_eq _ hfix).symm).eq, sub_self] at e2
      exact CliffordAlgebra.ι_injective d.QW (by rw [e2, map_zero])
  haveI : CompactSpace (d.TorusQuot T) := hx.2.2
  haveI : IsClosed (d.scalarsIn T : Set ↥T) := by
    have hcl : IsClosed (Set.range (algebraMap F (CliffordAlgebra d.QW))) := by
      have := Submodule.isClosed_of_finiteDimensional
        (Subalgebra.toSubmodule (⊥ : Subalgebra F (CliffordAlgebra d.QW)))
      simpa [Algebra.coe_bot] using this
    have e : (d.scalarsIn T : Set ↥T) = (fun t : ↥T =>
        ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ⁻¹'
          Set.range (algebraMap F (CliffordAlgebra d.QW)) := by
      ext t; exact hZ t
    rw [e]; exact hcl.preimage hj.continuous
  letI : MeasurableSpace (d.TorusQuot T) := borel _
  haveI : BorelSpace (d.TorusQuot T) := ⟨rfl⟩
  exact exists_expA_chart j hj (d.scalarsIn T) hZ hscal (d.lieTorus T) h𝔤 hexp hlog
    (probHaar (d.TorusQuot T))

/-- **An `exp`-compatible Haar measure on `𝔱⁰(F)` exists** for the tori `T = T_x` of
`Γ(G,H)` (BP §1.6, §11.1; Thesis §12.1): the measure of the chart `exists_expA_chart_torusOf`, as
`Φ(S)` is the set `e^S A_{G,H}(F)` of `IsExpCompatT` for `S` in the chart's domain. -/
theorem exists_isExpCompatT (T : d.GammaTorus) : ∃ μ, d.IsExpCompatT T.1 μ := by
  obtain ⟨T, x, hx, rfl⟩ := T
  letI : MeasurableSpace (d.TorusQuot (d.torusOf x)) := borel _
  haveI : BorelSpace (d.TorusQuot (d.torusOf x)) := ⟨rfl⟩
  obtain ⟨μ, hμ, Φ, U, hUo, hU0, -, -, hΦU, hμS⟩ := d.exists_expA_chart_torusOf hx
  refine ⟨μ, hμ, U, hUo.mem_nhds hU0, fun S hS hSU => ?_⟩
  exact (hμS S hSU hS).trans (congrArg _ (setOf_expA_eq_image
    ((GSpin d.QW).subtype.comp (d.torusOf x).subtype)
    (fun a b h => Subtype.ext (Subtype.ext (Units.ext h))) (d.scalarsIn (d.torusOf x)) hΦU hSU).symm)

end GGPData

end GSpinGGP
