/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieStepAssembly
import GSpinGGP.TraceFormula.TorusSliceGerm
import GSpinGGP.TraceFormula.LieTorusSplit

/-!
# The end step of the Lie limit: from vanishing regular germs at `0` to all quasi-characters

Thesis Prop 12.1.1(i), (12.1.18)–(12.1.19) (BP Astérisque 418, Prop 11.2.1, §11.2 pp. 244–246,
(11.2.22)–(11.2.23)): if `lim_{s→0⁺} m^Lie_{geom,s}(θ')` exists for every quasi-character `θ'` on
`𝔤⁰(F)` with support compact modulo conjugation whose regular germs at `0` vanish, it exists for
every quasi-character on `𝔤⁰(F)` with support compact modulo conjugation. This is the hypothesis
`hend` of `GGPData.S2_of_decomp_of_end`.

The argument proved here: for each `O ∈ Nil_reg(𝔤⁰)` let `θ̃_O = 1_ω ĵ(O, ·)`, `ω` a descent
neighbourhood of `0` (`GGPData.jHatModel`). Its germs at `0` are `δ_{O,·}`, and `θ̃_O` vanishes near
`(X, X)` for every `X ∈ 𝔱⁰_♮` with `ad X ≠ 0` (there the odd-dimensional component of `(X, X)` has a
non-split characteristic polynomial, `LieTorusSplit.lean`), while `Δ(X) = 1` if `ad X = 0`; so
`m^Lie_{geom,s}(θ̃_O)` does not depend on `s` (`GGPData.mGeomLieS_eq_of_eqOn_zero_near_gammaLie`).
For a quasi-character `θ` with germs `c_{θ,O}(0)`, `θ - Σ_O c_{θ,O}(0) θ̃_O` has vanishing regular
germs at `0` (`GGPData.exists_tendsto_mGeomLieS_of_models`).

* `GGPData.deltaLie_eq_one_of_adV_eq_zero`, `GGPData.mGeomLieS_eq_of_eqOn_zero_near_gammaLie`:
  constancy in `s`.
* `GGPData.mGeomLieS_const_mul`, `GGPData.exists_tendsto_mGeomLieS_of_models`: the reduction, for
  any family of models `τ_O` with germs `δ_{O,·}` at `0` and a limit.
* `GGPData.jHatModel`, `GGPData.exists_tendsto_mGeomLieS_of_jHat`, `end_step_of_jHat`,
  `S2_of_decomp_of_jHat`: the models `1_ω ĵ(O, ·)` and the end step.

Two inputs on the functions `ĵ(O, ·)`, `O ∈ Nil_reg(𝔤⁰)`, appear as explicit hypotheses:
* `GGPData.JHatQC`: `ĵ(O, ·)` is a quasi-character on `𝔤⁰(F)` (BP Prop 4.1.1(i), p. 74), for every
  nontrivial character (the notion of quasi-character does not depend on it, as for `hdecomp` in
  `exists_tendsto_mGeomLieS_of_germLie0_eq_zero`);
* `GGPData.JHatVanish`: `ĵ(O, Y) = 0` for regular `Y ∈ 𝔤⁰(F)` whose odd-dimensional component has a
  non-split characteristic polynomial (proved as `GGPData.jHatVanish` in `JHatVanishProof.lean`).
-/

noncomputable section

open MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F) (ψ : NontrivialAddChar F)

/-! ## Constancy in `s` -/

/-- `Δ(X) = 1` if `ad X = 0` (the determinant on the zero space `X(W)`). -/
theorem deltaLie_eq_one_of_adV_eq_zero {X : CliffordAlgebra d.QW} (h0 : adV d.QW X = 0) :
    d.deltaLie X = 1 := by
  have : Subsingleton ↥(LinearMap.range (adV d.QW X)) := ⟨fun a b => Subtype.ext (by
    obtain ⟨v, hv⟩ := a.property
    obtain ⟨w, hw⟩ := b.property
    rw [← hv, ← hw, h0, LinearMap.zero_apply, LinearMap.zero_apply])⟩
  unfold deltaLie
  rw [LinearMap.det_eq_one_of_subsingleton, absF_one]

/-- The integrand of `m^Lie_{geom,s}(θ)` does not depend on `s` if `θ` vanishes on the regular
elements near `(X, X)` for every `X ∈ 𝔱⁰_♮` with `ad X ≠ 0`: there the germ vanishes
(`germLie0_eq_zero_of_eqOn_zero_of_mem`), and `Δ(X) = 1` where `ad X = 0`. -/
theorem gammaIntegrandLie_eq_of_eqOn_zero_near_gammaLie (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {θ : ↥d.lieZero → ℂ} (T : d.GammaTorus)
    (hvan : ∀ X : CliffordAlgebra d.QW, d.IsGammaEltLie T.val X → adV d.QW X ≠ 0 →
      ∃ U : Set d.ambient, IsOpen U ∧ d.diagLie X ∈ U ∧
        ∀ Z : ↥d.lieZero, (Z : d.ambient) ∈ U → IsRegularSS d.lieZero (Z : d.ambient) → θ Z = 0)
    (s s' : ℝ) (X : CliffordAlgebra d.QW) :
    d.gammaIntegrandLie ψ θ T.val s X = d.gammaIntegrandLie ψ θ T.val s' X := by
  unfold gammaIntegrandLie
  split_ifs with hX
  · by_cases hN : adV d.QW X = 0
    · rw [d.deltaLie_eq_one_of_adV_eq_zero hN, Real.one_rpow, Real.one_rpow]
    · obtain ⟨U, hU, hXU, h0⟩ := hvan X hX hN
      rw [d.germLie0_eq_zero_of_eqOn_zero_of_mem ψ hW hV hU h0 (d.diagLie_mem_lieZero hX.1.1) hXU
        (d.isSS_diagLie (d.isSS_of_isGammaEltLie T hX)), mul_zero, zero_mul, zero_mul]
  · rfl

/-- **`m^Lie_{geom,s}(θ)` does not depend on `s`** if `θ` vanishes on the regular elements near
`(X, X)` for every `X ∈ 𝔱⁰_♮(T)`, `T ∈ 𝒯`, with `ad X ≠ 0`. -/
theorem mGeomLieS_eq_of_eqOn_zero_near_gammaLie (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {θ : ↥d.lieZero → ℂ}
    (hvan : ∀ (T : d.GammaTorus) (X : CliffordAlgebra d.QW), d.IsGammaEltLie T.val X →
      adV d.QW X ≠ 0 → ∃ U : Set d.ambient, IsOpen U ∧ d.diagLie X ∈ U ∧
        ∀ Z : ↥d.lieZero, (Z : d.ambient) ∈ U → IsRegularSS d.lieZero (Z : d.ambient) → θ Z = 0)
    (s s' : ℝ) : d.mGeomLieS ψ θ s = d.mGeomLieS ψ θ s' := by
  unfold mGeomLieS torusIntegralLie
  refine tsum_congr fun c => ?_
  congr 2
  funext X
  exact d.gammaIntegrandLie_eq_of_eqOn_zero_near_gammaLie ψ hW hV (Quot.out c)
    (hvan (Quot.out c)) s s' X

/-! ## The reduction to vanishing regular germs at `0` -/

/-- `m^Lie_{geom,s}(aθ) = a m^Lie_{geom,s}(θ)` for a quasi-character `θ` on `𝔤⁰(F)`. -/
theorem mGeomLieS_const_mul (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {θ : ↥d.lieZero → ℂ} (h : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (a : ℂ) (s : ℝ) :
    d.mGeomLieS ψ (fun Z => a * θ Z) s = a * d.mGeomLieS ψ θ s := by
  have : Finite (GammaClass d) := finite_gammaClass d
  have := Fintype.ofFinite (GammaClass d)
  simp only [mGeomLieS, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [d.torusIntegralLie_const_mul ψ hW hV h a (Quot.out c) s]
    ring

open Classical in
/-- **The end step, from models.** Let `τ_O`, `O ∈ Nil_reg(𝔤⁰)`, be quasi-characters on `𝔤⁰(F)`
(for every character) with support compact modulo conjugation, with local expansion `δ_{O,·}` at
`0` and with `lim_{s→0⁺} m^Lie_{geom,s}(τ_O)` existing. If the limit exists for the
quasi-characters with support compact modulo conjugation whose regular germs at `0` vanish (`IH`),
it exists for every quasi-character `θ` with support compact modulo conjugation: the regular germs
at `0` of `θ - Σ_O c_{θ,O}(0) τ_O` vanish (the sum is over the finite support of an expansion of
`θ` at `0`), and `m^Lie_{geom,s}` is linear for `s > 0` (`mGeomLieS_add`). -/
theorem exists_tendsto_mGeomLieS_of_models (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (τ : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) → ↥d.lieZero → ℂ)
    (hτq : ∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
      ∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' (τ O))
    (hτc : ∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
      d.HasCompactSupportModConjLie (τ O))
    (hτ0 : ∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
      HasGermExpansionLie d.G d.lieZero d.bilin ψ (τ O) 0 (fun O' => if O' = O then 1 else 0))
    (hτL : ∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
      ∃ L : ℂ, Tendsto (d.mGeomLieS ψ (τ O)) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (IH : ∀ θ' : ↥d.lieZero → ℂ,
      (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
      d.HasCompactSupportModConjLie θ' →
      (∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
        d.germLie0 ψ θ' 0 O = 0) →
      ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L))
    {θ : ↥d.lieZero → ℂ}
    (hq : ∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ)
    (hc : d.HasCompactSupportModConjLie θ) :
    ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  set N := NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) with hNdef
  have h0 : (0 : d.ambient) ∈ d.lieZero := d.lieZero.zero_mem
  have hss0 : IsSS F (0 : d.ambient) := isSS_zero F
  obtain ⟨c, hcθ⟩ := (hq ψ).2 ⟨0, h0⟩ hss0
  -- germs of the models
  have hτg : ∀ O' ∈ N, ∀ O ∈ N, d.germLie0 ψ (τ O') 0 O = if O = O' then 1 else 0 :=
    fun O' hO' O hO => d.germLie0_eq_of_hasGermExpansionLie ψ hW hV h0 hss0 (hτ0 O' hO') hO
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := eventually_mem_nhdsWithin
  -- finite sums of the models
  have hsum : ∀ S : Finset (NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0)),
      (∀ O ∈ S, O ∈ N) →
      (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ'
        (fun Z => ∑ O ∈ S, c O * τ O Z)) ∧
      d.HasCompactSupportModConjLie (fun Z => ∑ O ∈ S, c O * τ O Z) ∧
      (∀ O ∈ N, d.germLie0 ψ (fun Z => ∑ O' ∈ S, c O' * τ O' Z) 0 O =
        ∑ O' ∈ S, c O' * d.germLie0 ψ (τ O') 0 O) ∧
      ∃ L : ℂ, Tendsto (d.mGeomLieS ψ (fun Z => ∑ O ∈ S, c O * τ O Z)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have hz : (fun Z => ∑ O ∈ (∅ : Finset _), c O * τ O Z) = fun Z => (0 : ℂ) * θ Z := by
        funext Z; simp
      rw [hz]
      refine ⟨fun ψ' => (hq ψ').const_mul 0, hc.const_mul d 0, fun O _ => ?_, ⟨0, ?_⟩⟩
      · rw [d.germLie0_const_mul ψ hW hV (hq ψ) 0 h0 hss0, zero_mul, Finset.sum_empty]
      · have : d.mGeomLieS ψ (fun Z => (0 : ℂ) * θ Z) = fun _ => 0 := by
          funext s
          rw [d.mGeomLieS_const_mul ψ hW hV (hq ψ), zero_mul]
        rw [this]
        exact tendsto_const_nhds
    | insert a S haS ih =>
      intro hS
      have ha : a ∈ N := hS a (Finset.mem_insert_self a S)
      obtain ⟨ihq, ihc, ihg, L, hL⟩ := ih fun O hO => hS O (Finset.mem_insert_of_mem hO)
      obtain ⟨La, hLa⟩ := hτL a ha
      have he : (fun Z => ∑ O ∈ insert a S, c O * τ O Z) =
          (fun Z => c a * τ a Z) + fun Z => ∑ O ∈ S, c O * τ O Z := by
        funext Z
        rw [Finset.sum_insert haS, Pi.add_apply]
      rw [he]
      have hqa : ∀ ψ', IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' (fun Z => c a * τ a Z) :=
        fun ψ' => (hτq a ha ψ').const_mul (c a)
      have hca : d.HasCompactSupportModConjLie (fun Z => c a * τ a Z) := (hτc a ha).const_mul d _
      refine ⟨fun ψ' => (hqa ψ').add (ihq ψ'), hca.add d ihc, fun O hO => ?_, ⟨c a * La + L, ?_⟩⟩
      · rw [d.germLie0_add ψ hW hV (hqa ψ) (ihq ψ) h0 hss0,
          d.germLie0_const_mul ψ hW hV (hτq a ha ψ) _ h0 hss0, ihg O hO, Finset.sum_insert haS]
      · refine ((hLa.const_mul (c a)).add hL).congr' ?_
        filter_upwards [hev] with s hs
        rw [d.mGeomLieS_add ψ hW hV (hqa ψ) (ihq ψ) hca ihc hs,
          d.mGeomLieS_const_mul ψ hW hV (hτq a ha ψ)]
  -- the finite set of regular orbits in the support of the expansion
  set S := hcθ.1.toFinset.filter (· ∈ N) with hSdef
  have hSN : ∀ O ∈ S, O ∈ N := fun O hO => (Finset.mem_filter.mp hO).2
  obtain ⟨hσq, hσc, hσg, Lσ, hLσ⟩ := hsum S hSN
  set σ : ↥d.lieZero → ℂ := fun Z => ∑ O ∈ S, c O * τ O Z with hσ
  -- `θ - σ` has vanishing regular germs at `0`
  have hθσ : ∀ O ∈ N, d.germLie0 ψ (θ - σ) 0 O = 0 := by
    intro O hO
    have hsub : θ - σ = θ + fun Z => (-1 : ℂ) * σ Z := funext fun Z => by simp [sub_eq_add_neg]
    rw [hsub, d.germLie0_add ψ hW hV (hq ψ) ((hσq ψ).const_mul _) h0 hss0,
      d.germLie0_const_mul ψ hW hV (hσq ψ) _ h0 hss0, hσg O hO,
      d.germLie0_eq_of_hasGermExpansionLie ψ hW hV h0 hss0 hcθ hO]
    have hs : ∑ O' ∈ S, c O' * d.germLie0 ψ (τ O') 0 O = if O ∈ S then c O else 0 := by
      rw [Finset.sum_congr rfl fun O' hO' => by rw [hτg O' (hSN O' hO') O hO]]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    rw [hs]
    by_cases hOS : O ∈ S
    · simp only [hOS, ↓reduceIte]; ring
    · simp only [hOS, ↓reduceIte]
      have hc0 : c O = 0 := by
        by_contra hne
        exact hOS (Finset.mem_filter.mpr ⟨hcθ.1.mem_toFinset.mpr hne, hO⟩)
      rw [hc0]; ring
  obtain ⟨L', hL'⟩ := IH (θ - σ) (fun ψ' => (hq ψ').sub (hσq ψ')) (hc.sub d hσc) hθσ
  refine ⟨L' + Lσ, (hL'.add hLσ).congr' ?_⟩
  filter_upwards [hev] with s hs
  have hθ : θ = (θ - σ) + σ := by abel
  conv_rhs => rw [hθ]
  exact (d.mGeomLieS_add ψ hW hV ((hq ψ).sub (hσq ψ)) (hσq ψ) (hc.sub d hσc) hσc hs).symm

/-! ## The models `1_ω ĵ(O, ·)` -/

open Classical in
/-- `θ̃_O = 1_ω ĵ(O, ·)` on `𝔤⁰(F)`, with `ĵ(O, ·)` the function of the local expansions at `0`
(`jHat` of `(Z_G(0), 𝔤⁰)`) and `ω` a subset of `𝔤⁰(F)` (a descent neighbourhood of `0`). -/
def jHatModel (ω : Set ↥d.lieZero)
    (O : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0)) : ↥d.lieZero → ℂ :=
  fun Y => if Y ∈ ω then jHat (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) d.bilin ψ O
    (Y : d.ambient) else 0

theorem jHatModel_of_mem {ω : Set ↥d.lieZero}
    {O : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0)} {Y : ↥d.lieZero}
    (h : Y ∈ ω) : d.jHatModel ψ ω O Y =
      jHat (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) d.bilin ψ O (Y : d.ambient) := by
  classical
  simp [jHatModel, h]

theorem jHatModel_of_notMem {ω : Set ↥d.lieZero}
    {O : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0)} {Y : ↥d.lieZero}
    (h : Y ∉ ω) : d.jHatModel ψ ω O Y = 0 := by
  classical
  simp [jHatModel, h]

/-- **`ĵ(O, ·)` is a quasi-character on `𝔤⁰(F)`** for every regular nilpotent orbit `O` and every
nontrivial character `ψ'` (BP Astérisque 418, Prop 4.1.1(i), p. 74: `ĵ(O, ·)` is a quasi-character
on `𝔤(F)`; the notion of quasi-character does not depend on the character). A hypothesis of the
end step, discharged as `GGPData.jHatQC` (`LieJHatQC.lean`). -/
def JHatQC : Prop :=
  ∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
    ∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ'
      (fun Y => jHat (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) d.bilin ψ O
        (Y : d.ambient))

/-- **`ĵ(O, Y) = 0` if the odd-dimensional component of `Y` has a non-split characteristic
polynomial**, for regular nilpotent `O` and regular semisimple `Y ∈ 𝔤⁰(F)`. Stated here as a
hypothesis of the end step; it is proved as `GGPData.jHatVanish` (`JHatVanishProof.lean`) from
three ingredients:
* a product formula: on `𝔤⁰ = so(W) ⊕ so(V)`, `ĵ(O_W × O_V, ·)` vanishes wherever the factor
  orbital integral of `O_odd` vanishes distributionally (`IsIdealSum.jHat_eq_zero_of_factor`);
* the odd-dimensional factor has at most one regular nilpotent orbit
  (`nilReg_lieOdd_subsingleton`);
* BP Astérisque 418, (3.4.6), p. 71 (printed, for a quasi-split group): the sum of `ĵ(O, ·)` over
  the regular nilpotent orbits vanishes at regular elements not conjugate into the Lie algebra of a
  maximal torus of a Borel subgroup; for the split odd-dimensional factor such a Cartan subalgebra
  is split, so its elements have split characteristic polynomial. -/
def JHatVanish : Prop :=
  ∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
    ∀ Y : ↥d.lieZero, IsRegularSS d.lieZero (Y : d.ambient) →
      ¬ (d.oddCharpoly (Y : d.ambient)).Splits →
      jHat (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) d.bilin ψ O (Y : d.ambient) = 0

/-- `1_ω ĵ(O, ·)` is a quasi-character on `𝔤⁰(F)` (for `ψ'`) if `ĵ(O, ·)` is and `ω` is a descent
neighbourhood: invariance from that of `ĵ(O, ·)` and `ω`; at semisimple `X ∈ ω` the expansion of
`ĵ(O, ·)` (`ω` is open), at semisimple `X ∉ ω` the zero expansion (`ω` is closed). -/
theorem isLieQuasiCharacter_jHatModel {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G}
    (hω : d.IsLieDescentNbhd ω Ω₀)
    {O : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0)} (ψ' : NontrivialAddChar F)
    (hO : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ'
      (fun Y => jHat (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) d.bilin ψ O
        (Y : d.ambient))) :
    IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' (d.jHatModel ψ ω O) := by
  classical
  refine ⟨fun g hg Y Z hY hZ => ?_, fun X hXss => ?_⟩
  · set g' : ↥d.G := ⟨g, hg⟩
    have hZY : Z = d.adLie0 g' Y := Subtype.ext (by rw [hZ, coe_adLie0])
    by_cases hYω : Y ∈ ω
    · have hZω : Z ∈ ω := hZY ▸ hω.adLie0_mem g' Y hYω
      rw [d.jHatModel_of_mem ψ hZω, d.jHatModel_of_mem ψ hYω]
      exact hO.1 g hg Y Z hY hZ
    · have hZω : Z ∉ ω := by rw [hZY, hω.adLie0_mem_iff]; exact hYω
      rw [d.jHatModel_of_notMem ψ hZω, d.jHatModel_of_notMem ψ hYω]
  · have hcont : Continuous fun Y : d.ambient => ((X : ↥d.lieZero) : d.ambient) + Y :=
      continuous_const.add continuous_id
    by_cases hXω : X ∈ ω
    · obtain ⟨e, hfin, ω', hω', hexp⟩ := hO.2 X hXss
      obtain ⟨t, ht, htω⟩ := isOpen_induced_iff.mp hω.isOpen
      have hXt : ((X : ↥d.lieZero) : d.ambient) ∈ t := by
        have : X ∈ Subtype.val ⁻¹' t := by rw [htω]; exact hXω
        exact this
      refine ⟨e, hfin, ω' ∩ _, inter_mem hω' (hcont.continuousAt.preimage_mem_nhds
        (by rw [add_zero]; exact ht.mem_nhds hXt)), fun Y hY hYc hYr Z hZ => ?_⟩
      have hZω : Z ∈ ω := by
        have : Z ∈ Subtype.val ⁻¹' t := by
          change (Z : d.ambient) ∈ t
          rw [hZ]; exact hY.2
        rw [htω] at this
        exact this
      rw [d.jHatModel_of_mem ψ hZω]
      exact hexp Y hY.1 hYc hYr Z hZ
    · refine ⟨0, by simp, ?_⟩
      obtain ⟨t, ht, htω⟩ := isOpen_induced_iff.mp hω.isClosed.isOpen_compl
      have hXt : ((X : ↥d.lieZero) : d.ambient) ∈ t := by
        have : X ∈ Subtype.val ⁻¹' t := by rw [htω]; exact hXω
        exact this
      refine ⟨_, hcont.continuousAt.preimage_mem_nhds (by rw [add_zero]; exact ht.mem_nhds hXt),
        fun Y hY _ _ Z hZ => ?_⟩
      have hZω : Z ∉ ω := by
        have : Z ∈ Subtype.val ⁻¹' t := by
          change (Z : d.ambient) ∈ t
          rw [hZ]; exact hY
        rw [htω] at this
        exact this
      rw [d.jHatModel_of_notMem ψ hZω]
      simp

/-- `1_ω ĵ(O, ·)` has support compact modulo conjugation for `ω` a descent neighbourhood. -/
theorem hasCompactSupportModConjLie_jHatModel {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G}
    (hω : d.IsLieDescentNbhd ω Ω₀)
    (O : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0)) :
    d.HasCompactSupportModConjLie (d.jHatModel ψ ω O) := by
  obtain ⟨Γ, hΓ, hωΓ⟩ := hω.compact_mod_conj
  refine ⟨Γ, hΓ, fun X _ hX0 => hωΓ X ?_⟩
  by_contra hX
  exact hX0 (d.jHatModel_of_notMem ψ hX)

open Classical in
/-- **The germs of `1_ω ĵ(O, ·)` at `0` are `δ_{O,·}`**: near `0` it is `ĵ(O, ·)`. -/
theorem hasGermExpansionLie_jHatModel {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G}
    (hω : d.IsLieDescentNbhd ω Ω₀)
    (O : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0)) :
    HasGermExpansionLie d.G d.lieZero d.bilin ψ (d.jHatModel ψ ω O) 0
      (fun O' => if O' = O then 1 else 0) := by
  obtain ⟨t, ht, htω⟩ := isOpen_induced_iff.mp hω.isOpen
  have h0t : (0 : d.ambient) ∈ t := by
    have : (0 : ↥d.lieZero) ∈ Subtype.val ⁻¹' t := by rw [htω]; exact hω.zero_mem
    exact this
  refine ⟨(Set.finite_singleton O).subset fun O' h => ?_, t, ht.mem_nhds h0t,
    fun Y hY _ _ Z hZ => ?_⟩
  · by_contra hne
    exact h (by simp [show O' ≠ O from hne])
  · have hZω : Z ∈ ω := by
      have : Z ∈ Subtype.val ⁻¹' t := by
        change (Z : d.ambient) ∈ t
        rw [hZ, zero_add]; exact hY
      rw [htω] at this
      exact this
    rw [d.jHatModel_of_mem ψ hZω, finsum_eq_single _ O fun O' hO' => by simp [hO'], hZ, zero_add]
    simp

/-- **`1_ω ĵ(O, ·)` vanishes near `(X, X)`, `X ∈ 𝔱⁰_♮` with `ad X ≠ 0`**, given `JHatVanish`: the
open set of elements whose odd-dimensional component has a non-split characteristic polynomial
contains `(X, X)` (`not_splits_oddCharpoly_diagLie`). -/
theorem jHatModel_eq_zero_near_gammaLie (hvan : d.JHatVanish ψ) (ω : Set ↥d.lieZero)
    {O : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0)}
    (hO : O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0))
    (T : d.GammaTorus) (X : CliffordAlgebra d.QW) (hX : d.IsGammaEltLie T.val X)
    (hN : adV d.QW X ≠ 0) :
    ∃ U : Set d.ambient, IsOpen U ∧ d.diagLie X ∈ U ∧
      ∀ Z : ↥d.lieZero, (Z : d.ambient) ∈ U → IsRegularSS d.lieZero (Z : d.ambient) →
        d.jHatModel ψ ω O Z = 0 := by
  classical
  refine ⟨_, d.isOpen_setOf_not_splits_oddCharpoly, d.not_splits_oddCharpoly_diagLie T hX hN,
    fun Z hZU hZr => ?_⟩
  by_cases hZω : Z ∈ ω
  · rw [d.jHatModel_of_mem ψ hZω]
    exact hvan O hO Z hZr hZU
  · exact d.jHatModel_of_notMem ψ hZω

/-- **The end step, Thesis Prop 12.1.1(i), (12.1.18)–(12.1.19)** (BP Astérisque 418, Prop 11.2.1,
pp. 244–246), for one datum, given `JHatQC` and `JHatVanish`: the models `1_ω ĵ(O, ·)` of
`exists_tendsto_mGeomLieS_of_models` have `m^Lie_{geom,s}` independent of `s`. -/
theorem exists_tendsto_mGeomLieS_of_jHat (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hqc : d.JHatQC ψ) (hvan : d.JHatVanish ψ)
    (IH : ∀ θ' : ↥d.lieZero → ℂ,
      (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
      d.HasCompactSupportModConjLie θ' →
      (∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
        d.germLie0 ψ θ' 0 O = 0) →
      ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L))
    {θ : ↥d.lieZero → ℂ}
    (hq : ∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ)
    (hc : d.HasCompactSupportModConjLie θ) :
    ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  obtain ⟨ω, Ω₀, hω, -⟩ :=
    d.exists_isLieDescentNbhd hW hV (Filter.univ_mem (f := 𝓝 (0 : d.ambient)))
  exact d.exists_tendsto_mGeomLieS_of_models ψ hW hV (d.jHatModel ψ ω)
    (fun O hO ψ' => d.isLieQuasiCharacter_jHatModel ψ hω ψ' (hqc O hO ψ'))
    (fun O _ => d.hasCompactSupportModConjLie_jHatModel ψ hω O)
    (fun O _ => d.hasGermExpansionLie_jHatModel ψ hω O)
    (fun O hO => ⟨d.mGeomLieS ψ (d.jHatModel ψ ω O) 1, tendsto_const_nhds.congr fun s =>
      d.mGeomLieS_eq_of_eqOn_zero_near_gammaLie ψ hW hV
        (fun T X hX hN => d.jHatModel_eq_zero_near_gammaLie ψ hvan ω hO T X hX hN) 1 s⟩)
    IH hq hc

/-- **The hypothesis `hend` of `S2_of_decomp_of_end`** (Thesis Prop 12.1.1(i), (12.1.18)–(12.1.19);
BP Astérisque 418, Prop 11.2.1, pp. 244–246), from `JHatQC` and `JHatVanish` for every datum
with neither `W` nor `V` a hyperbolic plane. -/
theorem end_step_of_jHat
    (hqc : ∀ d : GGPData F, ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV → d.JHatQC ψ)
    (hvan : ∀ d : GGPData F, ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV → d.JHatVanish ψ) :
    ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      (∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        d.HasCompactSupportModConjLie θ' →
        (∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
          d.germLie0 ψ θ' 0 O = 0) →
        ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        d.HasCompactSupportModConjLie θ' →
        ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  fun d hW hV IH _ hq hc => d.exists_tendsto_mGeomLieS_of_jHat ψ hW hV (hqc d hW hV)
    (hvan d hW hV) IH hq hc

/-- **Step (S2) of Thesis Prop 12.1.1(i)** (BP Astérisque 418, Prop 11.2.1, §11.2 pp. 244–246),
from BP Prop 4.6.1(i) on `𝔤⁰` (`hdecomp`), `JHatQC` and `JHatVanish`: `S2_of_decomp_of_end` with
`hend` discharged by `end_step_of_jHat`. -/
theorem S2_of_decomp_of_jHat
    (hdecomp : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ c : F, c ≠ 0 → absF c ≠ 1 → ∀ k : ℕ, 1 ≤ k → ∀ θ' : ↥d.lieZero → ℂ,
      (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
      d.HasCompactSupportModConjLie θ' →
      (∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
        d.germLie0 ψ θ' 0 O = 0) →
      ∃ θ₁ θ₂ : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ₁) ∧
        d.HasCompactSupportModConjLie θ₁ ∧
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ₂) ∧
        d.HasCompactSupportModConjLie θ₂ ∧
        (∀ X : ↥d.lieZero, IsRegularSS d.lieZero (X : d.ambient) →
          θ' X = ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ₁) X + θ₂ X) ∧
        ∃ U ∈ 𝓝 (0 : ↥d.lieZero), ∀ X ∈ U, IsRegularSS d.lieZero (X : d.ambient) → θ₂ X = 0)
    (hqc : ∀ d : GGPData F, ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV → d.JHatQC ψ)
    (hvan : ∀ d : GGPData F, ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV → d.JHatVanish ψ) :
    ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ χ : CentralCharOn d,
      (∀ θ ∈ QC d χ, VanishesNearOne d θ →
        ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
        ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  S2_of_decomp_of_end ψ hdecomp (end_step_of_jHat ψ hqc hvan)

end GGPData

end GSpinGGP
