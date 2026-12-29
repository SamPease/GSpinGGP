/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ModularCharacter
import GSpinGGP.Foundations.SubgroupTranslate
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Haar measure on an open product of two closed subgroups

Let `G` be a unimodular, locally compact, Hausdorff, second countable group and `Q`, `H` closed
subgroups with `H` unimodular and `Q H` open in `G`. (The first statement below only needs Haar
measure of `G` to be right invariant under `H`.) Put `S = H ∩ Q`, which need not be unimodular.
Then `Q H` is the quotient of `Q × H` by the action `s (q, h) = (q s⁻¹, s h)` of `S`, and Haar
measure of `G` on `Q H` is, up to a constant, the quotient of `d_L q dh` by the right Haar measure
of `S` (Bourbaki, *Intégration*, Ch. VII, §2, for the general theory of quotient measures).

## Main statements

* `exists_setLIntegral_mul_eq`: if `ψ(q h) = ∫_S E(q s⁻¹, s h) d_R s`, then
  `∫_{Q H} ψ(g) dg = c ∫_H ∫_Q E(q, h) d_L q dh` with `0 < c < ∞` independent of `E`;
* `exists_lintegral_lintegral_le_setLIntegral_mul`: the same with `≤`;
* `modularCharacter_inf_eq`: `δ_Q = δ_{H ∩ Q}` on `H ∩ Q`;
* `exists_haar_eq_smul_map_prod`: if `G = P K` with `K` compact, Haar measure of `G` is a multiple
  of the image of `d_L p dk` under `(p, k) ↦ p k`. Here `G` need not be unimodular;
* `integral_eq_mul_integral_compact_integral`: hence `∫_G f = c ∫_K ∫_P f(p k) d_L p dk` for `f`
  continuous with compact support.

**Proof of the first statement.** `E ↦ ∫_{Q H} ψ_E(g) dg` is given by a measure on `Q × H`, finite
on compact sets and invariant under left translation by `Q` and right translation by `H`. So it is
a multiple of `d_L q dh`, by uniqueness of Haar measure on `Q × H`.
-/

open MeasureTheory MeasureTheory.Measure Topology Set
open scoped ENNReal NNReal Pointwise

noncomputable section

namespace GSpinGGP

/-- For subgroups `H` and `Q`, `Q H = (H Q)⁻¹` is open if `H Q` is. -/
theorem isOpen_mul_comm {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H Q : Subgroup G} (hopen : IsOpen ((H : Set G) * (Q : Set G))) :
    IsOpen ((Q : Set G) * (H : Set G)) := by
  simpa only [mul_inv_rev, inv_coe_set] using hopen.inv

section OpenProduct

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Q H : Subgroup G}

/-- Subgroups of `G` are second countable. -/
local instance (P : Subgroup G) : SecondCountableTopology ↥P :=
  TopologicalSpace.Subtype.secondCountableTopology (P : Set G)

/-- The action `s (q, h) = (q s⁻¹, s h)` of `H ∩ Q` on `Q × H`. -/
private def act (s : ↥(H ⊓ Q)) (x : ↥Q × ↥H) : ↥Q × ↥H :=
  (x.1 * (⟨s, s.2.2⟩ : ↥Q)⁻¹, ⟨s, s.2.1⟩ * x.2)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
private theorem continuous_act : Continuous fun p : ↥(H ⊓ Q) × (↥Q × ↥H) => act p.1 p.2 := by
  unfold act
  fun_prop

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem act_act (s t : ↥(H ⊓ Q)) (x : ↥Q × ↥H) : act s (act t x) = act (s * t) x := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp [act, mul_assoc]

/-- `∫_S E(q s⁻¹, s h) d_R s`. -/
private def fibre [LocallyCompactSpace ↥(H ⊓ Q)] (E : ↥Q × ↥H → ℝ≥0∞) (x : ↥Q × ↥H) : ℝ≥0∞ :=
  ∫⁻ s, E (act s x) ∂(haar : Measure ↥(H ⊓ Q)).inv

variable [LocallyCompactSpace ↥(H ⊓ Q)]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem fibre_eq_of_mul_eq (E : ↥Q × ↥H → ℝ≥0∞) {x y : ↥Q × ↥H}
    (h : (x.1 : G) * x.2 = y.1 * y.2) : fibre E x = fibre E y := by
  have h1 : (x.1 : G)⁻¹ * y.1 = x.2 * (y.2 : G)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h, inv_mul_cancel_left]
  let t : ↥(H ⊓ Q) := ⟨(x.1 : G)⁻¹ * y.1, h1 ▸ H.mul_mem x.2.2 (H.inv_mem y.2.2),
    Q.mul_mem (Q.inv_mem x.1.2) y.1.2⟩
  have h2 : ∀ s, act (s * t) y = act s x := fun s => by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp [act, t, mul_assoc]
    · simp [act, t, h1, mul_assoc]
  exact (lintegral_congr fun s => congrArg E (h2 s)).symm.trans
    (lintegral_mul_right_eq_self (fun s => E (act s y)) t)

omit [LocallyCompactSpace G] [T2Space G] in
private theorem measurable_fibre {E : ↥Q × ↥H → ℝ≥0∞} (hE : Measurable E) :
    Measurable (fibre E) :=
  (hE.comp (continuous_act.comp continuous_swap).measurable).lintegral_prod_right'

open Classical in
/-- The function `q h ↦ ∫_S E(q s⁻¹, s h) d_R s` on `Q H`, extended by `0` to `G`. -/
private def descend (E : ↥Q × ↥H → ℝ≥0∞) (g : G) : ℝ≥0∞ :=
  if h : ∃ x : ↥Q × ↥H, (x.1 : G) * x.2 = g then fibre E h.choose else 0

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem descend_mul (E : ↥Q × ↥H → ℝ≥0∞) (x : ↥Q × ↥H) :
    descend E ((x.1 : G) * x.2) = fibre E x := by
  have h : ∃ y : ↥Q × ↥H, (y.1 : G) * y.2 = x.1 * x.2 := ⟨x, rfl⟩
  rw [descend, dite_eq_left h]
  exact fibre_eq_of_mul_eq E h.choose_spec

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace ↥(H ⊓ Q)] in
private theorem mem_mul_iff {g : G} :
    g ∈ (Q : Set G) * (H : Set G) ↔ ∃ x : ↥Q × ↥H, (x.1 : G) * x.2 = g :=
  ⟨fun ⟨q, hq, h, hh, e⟩ => ⟨(⟨q, hq⟩, ⟨h, hh⟩), e⟩, fun ⟨x, e⟩ => ⟨_, x.1.2, _, x.2.2, e⟩⟩

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem descend_of_notMem (E : ↥Q × ↥H → ℝ≥0∞) {g : G}
    (hg : g ∉ (Q : Set G) * (H : Set G)) : descend E g = 0 :=
  dite_eq_right fun h => hg (mem_mul_iff.2 h)

/-- `descend E` is measurable (Souslin, for the surjection `Q × H → Q H`). -/
private theorem measurable_descend (hQ : IsClosed (Q : Set G)) (hH : IsClosed (H : Set G))
    (hopen : IsOpen ((Q : Set G) * (H : Set G))) {E : ↥Q × ↥H → ℝ≥0∞} (hE : Measurable E) :
    Measurable (descend E) := by
  have : LocallyCompactSpace ↥Q := hQ.locallyCompactSpace
  have : LocallyCompactSpace ↥H := hH.locallyCompactSpace
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace (↥Q × ↥H)
  refine measurable_of_restrict_of_restrict_compl hopen.measurableSet ?_ ?_
  · let π : ↥Q × ↥H → ↥((Q : Set G) * (H : Set G)) := fun x => ⟨x.1 * x.2, mem_mul_iff.2 ⟨x, rfl⟩⟩
    have hπ : Continuous π := by unfold π; fun_prop
    refine (Measurable.measurable_comp_iff_of_surjective hπ.measurable
      fun g => (mem_mul_iff.1 g.2).imp fun x hx => Subtype.ext hx).1 ?_
    have h1 : ((Q : Set G) * (H : Set G)).domRestrict (descend E) ∘ π = fibre E :=
      funext (descend_mul E)
    rw [h1]
    exact measurable_fibre hE
  · have h0 : ((Q : Set G) * (H : Set G))ᶜ.domRestrict (descend E) = fun _ => 0 :=
      funext fun g => descend_of_notMem E g.2
    rw [h0]
    exact measurable_const

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- `descend` commutes with left translation by `Q` and right translation by `H`. -/
private theorem descend_translate (E : ↥Q × ↥H → ℝ≥0∞) (q₀ : ↥Q) (h₀ : ↥H) (g : G) :
    descend (fun x => E (q₀ * x.1, x.2 * h₀)) g = descend E (q₀ * g * h₀) := by
  by_cases hg : g ∈ (Q : Set G) * (H : Set G)
  · obtain ⟨x, rfl⟩ := mem_mul_iff.1 hg
    rw [descend_mul, show (q₀ : G) * (x.1 * x.2) * h₀ =
      ((q₀ * x.1, x.2 * h₀) : ↥Q × ↥H).1 * ((q₀ * x.1, x.2 * h₀) : ↥Q × ↥H).2 by
        simp [mul_assoc], descend_mul]
    simp [fibre, act, mul_assoc]
  · rw [descend_of_notMem _ hg, descend_of_notMem]
    refine fun h => hg ?_
    obtain ⟨x, hx⟩ := mem_mul_iff.1 h
    exact mem_mul_iff.2 ⟨(q₀⁻¹ * x.1, x.2 * h₀⁻¹), by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [mul_assoc, ← mul_assoc (x.1 : G), hx]; group⟩

omit [SecondCountableTopology G] in
/-- For `C ⊆ Q × H` compact, `descend 1_C` is bounded and vanishes off the image of `C`, so its
integral is finite. -/
private theorem lintegral_descend_indicator_lt_top (hQ : IsClosed (Q : Set G))
    (hH : IsClosed (H : Set G)) {C : Set (↥Q × ↥H)} (hC : IsCompact C) :
    ∫⁻ g, descend (C.indicator 1) g ∂(haar : Measure G) < ⊤ := by
  have hemb := (hH.inter hQ).isClosedEmbedding_inclusion (inf_le_left : H ⊓ Q ≤ H)
  obtain ⟨B, hB, hle⟩ := exists_measure_mul_mem_le hemb (haar : Measure ↥(H ⊓ Q)).inv
    (hC.image continuous_snd)
  have hπ : Continuous fun x : ↥Q × ↥H => (x.1 : G) * x.2 := by fun_prop
  have hK := hC.image hπ
  have hpt : ∀ g, descend (C.indicator 1) g ≤
      ((fun x : ↥Q × ↥H => (x.1 : G) * x.2) '' C).indicator (fun _ => B) g := by
    intro g
    by_cases hg : g ∈ (Q : Set G) * (H : Set G)
    · obtain ⟨x, rfl⟩ := mem_mul_iff.1 hg
      rw [descend_mul]
      by_cases hx : (x.1 : G) * x.2 ∈ (fun x : ↥Q × ↥H => (x.1 : G) * x.2) '' C
      · rw [indicator_of_mem hx]
        refine le_trans ?_ (hle x.2)
        have hS : MeasurableSet {s : ↥(H ⊓ Q) | act s x ∈ C} :=
          (hC.isClosed.preimage
            (continuous_act.comp (continuous_id.prodMk continuous_const))).measurableSet
        refine le_trans (le_of_eq ?_) (measure_mono (s := {s : ↥(H ⊓ Q) | act s x ∈ C})
          fun s hs => ⟨_, hs, rfl⟩)
        rw [← lintegral_indicator_one hS]
        rfl
      · rw [indicator_of_notMem hx, fibre]
        refine le_of_eq ((lintegral_congr fun s => indicator_of_notMem (fun hs => hx
          ⟨_, hs, ?_⟩) _).trans lintegral_zero)
        simp [act, mul_assoc]
    · rw [descend_of_notMem _ hg]; exact zero_le
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_indicator_const hK.measurableSet]
  exact ENNReal.mul_lt_top hB.lt_top hK.measure_lt_top

/-- **Integration over an open product `Q H ≅ (Q × H)/(H ∩ Q)`** of closed subgroups, `H`
unimodular and Haar measure of `G` right invariant under `H` (for instance `G` unimodular): if
`ψ(q h) = ∫_{H ∩ Q} E(q s⁻¹, s h) d_R s`, then
`∫_{Q H} ψ(g) dg = c ∫_H ∫_Q E(q, h) d_L q dh`, with `0 < c < ∞` independent of `E` and `ψ`. For
`H ∩ Q = 1` this is `∫_{Q H} ψ(g) dg = c ∫_H ∫_Q ψ(q h) d_L q dh`. -/
theorem exists_setLIntegral_mul_eq (Q H : Subgroup G) [LocallyCompactSpace ↥Q]
    [LocallyCompactSpace ↥H] [LocallyCompactSpace ↥(H ⊓ Q)] (hQ : IsClosed (Q : Set G))
    (hH : IsClosed (H : Set G)) (hGH : ∀ h : ↥H, (haar : Measure G).map (· * (h : G)) = haar)
    [(haar : Measure ↥H).IsMulRightInvariant] (hopen : IsOpen ((Q : Set G) * (H : Set G))) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ (E : ↥Q × ↥H → ℝ≥0∞) (ψ : G → ℝ≥0∞), Measurable E →
      (∀ (q : ↥Q) (h : ↥H), ψ (q * h) = ∫⁻ s : ↥(H ⊓ Q),
        E (q * (⟨s, s.2.2⟩ : ↥Q)⁻¹, ⟨s, s.2.1⟩ * h) ∂(haar : Measure ↥(H ⊓ Q)).inv) →
      ∫⁻ g in (Q : Set G) * (H : Set G), ψ g ∂haar =
        c * ∫⁻ h : ↥H, ∫⁻ q : ↥Q, E (q, h) ∂haar ∂haar := by
  classical
  have : (haar : Measure ↥H).IsInvInvariant := isInvInvariant_of_isMulRightInvariant _
  have hGR : ∀ (f : G → ℝ≥0∞) (h : ↥H), ∫⁻ g, f (g * h) ∂(haar : Measure G) = ∫⁻ g, f g ∂haar :=
    fun f h => by
      conv_rhs => rw [← hGH h]
      exact (lintegral_map_equiv f (MeasurableEquiv.mulRight (h : G))).symm
  -- Step 1: the measure `M` on `Q × H` with `∫ E dM = ∫_G descend E`
  let κ : G → Measure (↥Q × ↥H) := fun g =>
    if h : ∃ x : ↥Q × ↥H, (x.1 : G) * x.2 = g then
      (haar : Measure ↥(H ⊓ Q)).inv.map (act · h.choose) else 0
  have hact : ∀ x : ↥Q × ↥H, Measurable fun s : ↥(H ⊓ Q) => act s x := fun x =>
    (continuous_act.comp (continuous_id.prodMk continuous_const)).measurable
  have hκE : ∀ {E : ↥Q × ↥H → ℝ≥0∞}, Measurable E → ∀ g, ∫⁻ x, E x ∂κ g = descend E g := by
    intro E hE g
    by_cases h : ∃ x : ↥Q × ↥H, (x.1 : G) * x.2 = g
    · simp only [κ, descend, dite_eq_left h, fibre]
      exact lintegral_map hE (hact _)
    · simp only [κ, descend, dite_eq_right h, lintegral_zero_measure]
  have hκ : Measurable κ := Measure.measurable_of_measurable_coe _ fun A hA => by
    convert measurable_descend hQ hH hopen (measurable_one.indicator hA) using 2 with g
    rw [← hκE (measurable_one.indicator hA), lintegral_indicator_one hA]
  let M : Measure (↥Q × ↥H) := (haar : Measure G).bind κ
  have hM : ∀ {E : ↥Q × ↥H → ℝ≥0∞}, Measurable E → ∫⁻ x, E x ∂M = ∫⁻ g, descend E g ∂haar :=
    fun hE => by
      rw [Measure.lintegral_bind hκ.aemeasurable hE.aemeasurable]
      exact lintegral_congr (hκE hE)
  -- Step 2: its image under `(q, h) ↦ (q, h⁻¹)` is left invariant, finite on compact sets, nonzero
  let j : ↥Q × ↥H ≃ₜ ↥Q × ↥H := (Homeomorph.refl _).prodCongr (Homeomorph.inv _)
  let M' : Measure (↥Q × ↥H) := M.map j
  have hM' : ∀ {E : ↥Q × ↥H → ℝ≥0∞}, Measurable E →
      ∫⁻ x, E x ∂M' = ∫⁻ g, descend (fun x => E (x.1, x.2⁻¹)) g ∂haar := fun hE =>
    (lintegral_map hE j.continuous.measurable).trans (hM (hE.comp j.continuous.measurable))
  have hinv : M'.IsMulLeftInvariant := ⟨fun y => by
    ext A hA
    have hA' : Measurable (A.indicator (1 : ↥Q × ↥H → ℝ≥0∞)) := measurable_one.indicator hA
    rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
      lintegral_map hA' (measurable_const_mul y)]
    refine (hM' (hA'.comp (measurable_const_mul y))).trans (Eq.trans ?_ (hM' hA').symm)
    let D := descend fun x : ↥Q × ↥H => A.indicator (1 : ↥Q × ↥H → ℝ≥0∞) (x.1, x.2⁻¹)
    have h1 : ∀ g, descend
        (fun x : ↥Q × ↥H => A.indicator (1 : ↥Q × ↥H → ℝ≥0∞) (y * (x.1, x.2⁻¹))) g =
          D (y.1 * (g * (y.2⁻¹ : ↥H))) := fun g => by
      rw [← mul_assoc]
      refine Eq.trans ?_ (descend_translate _ y.1 y.2⁻¹ g)
      congr 1
      funext x
      simp [Prod.mul_def]
    exact (lintegral_congr h1).trans
      ((hGR (fun g => D (y.1 * g)) y.2⁻¹).trans
        (lintegral_mul_left_eq_self D _))⟩
  have hfin : IsFiniteMeasureOnCompacts M' := ⟨fun C hC => by
    rw [← lintegral_indicator_one hC.measurableSet,
      hM' (measurable_one.indicator hC.measurableSet)]
    have := lintegral_descend_indicator_lt_top hQ hH (j.isCompact_preimage.2 hC)
    exact this⟩
  have hne : M' ≠ 0 := by
    intro h0
    have h1 : ∫⁻ _, 1 ∂M' = 0 := by rw [h0, lintegral_zero_measure]
    rw [hM' measurable_const] at h1
    have h2 := (setLIntegral_le_lintegral ((Q : Set G) * (H : Set G)) _).trans_eq h1
    have h3 : ∀ g ∈ (Q : Set G) * (H : Set G),
        (haar : Measure ↥(H ⊓ Q)).inv univ ≤ descend (fun _ => 1) g := fun g hg => by
      obtain ⟨x, rfl⟩ := mem_mul_iff.1 hg
      rw [descend_mul, fibre, lintegral_one]
    have h4 := (setLIntegral_mono' hopen.measurableSet h3).trans h2
    rw [setLIntegral_const, nonpos_iff_eq_zero, mul_eq_zero, Measure.inv_apply, inv_univ] at h4
    rcases h4 with h4 | h4
    · exact (Measure.measure_univ_pos.2 (NeZero.ne _)).ne' h4
    · exact (hopen.measure_pos haar ⟨1, 1, Q.one_mem, 1, H.one_mem, mul_one 1⟩).ne' h4
  -- Step 3: uniqueness of Haar measure
  have huniq := isMulLeftInvariant_eq_smul M' ((haar : Measure ↥Q).prod (haar : Measure ↥H))
  set c : ℝ≥0 := haarScalarFactor M' ((haar : Measure ↥Q).prod (haar : Measure ↥H))
  refine ⟨c, fun h0 => hne ?_, ENNReal.coe_ne_top, fun E ψ hE hψ => ?_⟩
  · rw [huniq, ENNReal.coe_eq_zero.1 h0, zero_smul]
  have hψ' : ∫⁻ g in (Q : Set G) * (H : Set G), ψ g ∂haar = ∫⁻ g, descend E g ∂haar := by
    rw [← lintegral_indicator hopen.measurableSet]
    refine lintegral_congr fun g => ?_
    by_cases hg : g ∈ (Q : Set G) * (H : Set G)
    · rw [indicator_of_mem hg]
      obtain ⟨x, rfl⟩ := mem_mul_iff.1 hg
      rw [descend_mul, hψ]
      rfl
    · rw [indicator_of_notMem hg, descend_of_notMem _ hg]
  have hEj : Measurable fun x : ↥Q × ↥H => E (x.1, x.2⁻¹) := hE.comp j.continuous.measurable
  have h5 := hM' hEj
  simp only [inv_inv, Prod.mk.eta] at h5
  rw [hψ', ← h5, huniq, lintegral_smul_measure, lintegral_prod_symm' _ hEj]
  change (c : ℝ≥0∞) * _ = _
  congr 1
  exact lintegral_inv_eq_self (fun h : ↥H => ∫⁻ q : ↥Q, E (q, h) ∂haar)

/-- The inequality form of `exists_setLIntegral_mul_eq`: if
`∫_{H ∩ Q} E(q s⁻¹, s h) d_R s ≤ ψ(q h)`, then `∫_H ∫_Q E(q, h) d_L q dh ≤ c ∫_{Q H} ψ(g) dg`,
with `c < ∞` independent of `E` and `ψ`. -/
theorem exists_lintegral_lintegral_le_setLIntegral_mul (Q H : Subgroup G) [LocallyCompactSpace ↥Q]
    [LocallyCompactSpace ↥H] [LocallyCompactSpace ↥(H ⊓ Q)] (hQ : IsClosed (Q : Set G))
    (hH : IsClosed (H : Set G)) [(haar : Measure G).IsMulRightInvariant]
    [(haar : Measure ↥H).IsMulRightInvariant] (hopen : IsOpen ((Q : Set G) * (H : Set G))) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ (E : ↥Q × ↥H → ℝ≥0∞) (ψ : G → ℝ≥0∞), Measurable E →
      (∀ (q : ↥Q) (h : ↥H), ∫⁻ s : ↥(H ⊓ Q),
        E (q * (⟨s, s.2.2⟩ : ↥Q)⁻¹, ⟨s, s.2.1⟩ * h) ∂(haar : Measure ↥(H ⊓ Q)).inv ≤ ψ (q * h)) →
      ∫⁻ h : ↥H, ∫⁻ q : ↥Q, E (q, h) ∂haar ∂haar ≤
        c * ∫⁻ g in (Q : Set G) * (H : Set G), ψ g ∂haar := by
  obtain ⟨c, hc0, hct, hc⟩ := exists_setLIntegral_mul_eq Q H hQ hH
    (fun h => map_mul_right_eq_self haar (h : G)) hopen
  refine ⟨c⁻¹, ENNReal.inv_ne_top.2 hc0, fun E ψ hE hψ => ?_⟩
  rw [← ENNReal.mul_le_iff_le_inv hc0 hct, ← hc E (descend E) hE fun q h => descend_mul E (q, h)]
  refine setLIntegral_mono' hopen.measurableSet fun g hg => ?_
  obtain ⟨x, rfl⟩ := mem_mul_iff.1 hg
  rw [descend_mul]
  exact hψ x.1 x.2

/-- The reverse inequality form of `exists_setLIntegral_mul_eq`: if
`ψ(q h) ≤ ∫_{H ∩ Q} E(q s⁻¹, s h) d_R s`, then `∫_{Q H} ψ(g) dg ≤ c ∫_H ∫_Q E(q, h) d_L q dh`,
with `c < ∞` independent of `E` and `ψ`. -/
theorem exists_setLIntegral_mul_le_lintegral_lintegral (Q H : Subgroup G) [LocallyCompactSpace ↥Q]
    [LocallyCompactSpace ↥H] [LocallyCompactSpace ↥(H ⊓ Q)] (hQ : IsClosed (Q : Set G))
    (hH : IsClosed (H : Set G)) [(haar : Measure G).IsMulRightInvariant]
    [(haar : Measure ↥H).IsMulRightInvariant] (hopen : IsOpen ((Q : Set G) * (H : Set G))) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ (E : ↥Q × ↥H → ℝ≥0∞) (ψ : G → ℝ≥0∞), Measurable E →
      (∀ (q : ↥Q) (h : ↥H), ψ (q * h) ≤ ∫⁻ s : ↥(H ⊓ Q),
        E (q * (⟨s, s.2.2⟩ : ↥Q)⁻¹, ⟨s, s.2.1⟩ * h) ∂(haar : Measure ↥(H ⊓ Q)).inv) →
      ∫⁻ g in (Q : Set G) * (H : Set G), ψ g ∂haar ≤
        c * ∫⁻ h : ↥H, ∫⁻ q : ↥Q, E (q, h) ∂haar ∂haar := by
  obtain ⟨c, -, hct, hc⟩ := exists_setLIntegral_mul_eq Q H hQ hH
    (fun h => map_mul_right_eq_self haar (h : G)) hopen
  refine ⟨c, hct, fun E ψ hE hψ => ?_⟩
  rw [← hc E (descend E) hE fun q h => descend_mul E (q, h)]
  refine setLIntegral_mono' hopen.measurableSet fun g hg => ?_
  obtain ⟨x, rfl⟩ := mem_mul_iff.1 hg
  rw [descend_mul]
  exact hψ x.1 x.2

omit [LocallyCompactSpace G] [T2Space G] in
/-- The substitution `x ↦ t x` multiplies `∫_S E(s x) d_R s` by `δ_S(t⁻¹)`. -/
private theorem fibre_act {E : ↥Q × ↥H → ℝ≥0∞} (hE : Measurable E) (t : ↥(H ⊓ Q))
    (x : ↥Q × ↥H) :
    fibre (fun y => E (act t y)) x = modularCharacter t⁻¹ * fibre E x := by
  have hm : ∀ x, Measurable fun s : ↥(H ⊓ Q) => E (act s x) := fun x =>
    hE.comp (continuous_act.comp (continuous_id.prodMk continuous_const)).measurable
  have hm' : Measurable fun s : ↥(H ⊓ Q) => E (act t (act s x)) := by
    simp only [act_act]
    exact (hm x).comp (measurable_const_mul t)
  rw [fibre, fibre, Measure.inv, lintegral_map hm' measurable_inv,
    lintegral_map (hm x) measurable_inv,
    ← TauCeti.lintegral_mul_right_eq_modularCharacter_mul_of_regular]
  refine lintegral_congr fun s => ?_
  rw [act_act, mul_inv_rev, inv_inv]

omit [LocallyCompactSpace ↥(H ⊓ Q)] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] in
/-- The substitution `(q, h) ↦ (q t⁻¹, t h)` multiplies `∫_H ∫_Q E(q, h) d_L q dh` by
`δ_Q(t⁻¹)`. -/
private theorem lintegral_lintegral_act [LocallyCompactSpace ↥Q] [LocallyCompactSpace ↥H]
    (E : ↥Q × ↥H → ℝ≥0∞) (t : ↥(H ⊓ Q)) :
    ∫⁻ h : ↥H, ∫⁻ q : ↥Q, E (act t (q, h)) ∂haar ∂haar =
      modularCharacter (⟨t, t.2.2⟩ : ↥Q)⁻¹ * ∫⁻ h : ↥H, ∫⁻ q : ↥Q, E (q, h) ∂haar ∂haar := by
  rw [← lintegral_mul_left_eq_self (fun h => ∫⁻ q : ↥Q, E (q, h) ∂haar) (⟨t, t.2.1⟩ : ↥H),
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact lintegral_congr fun h => TauCeti.lintegral_mul_right_eq_modularCharacter_mul_of_regular
    (fun q => E (q, ⟨t, t.2.1⟩ * h)) _

/-- **Modular characters on an open product**: if `G` and `H` are unimodular and `H Q` is open, then
`δ_Q(s) = δ_{H ∩ Q}(s)` for `s ∈ H ∩ Q`. Substituting `(q, h) ↦ (q t⁻¹, t h)` in
`exists_setLIntegral_mul_eq` multiplies the two sides by `δ_{H ∩ Q}(t⁻¹)` and `δ_Q(t⁻¹)`. -/
theorem modularCharacter_inf_eq (Q H : Subgroup G) [LocallyCompactSpace ↥Q]
    [LocallyCompactSpace ↥H] [LocallyCompactSpace ↥(H ⊓ Q)] (hQ : IsClosed (Q : Set G))
    (hH : IsClosed (H : Set G)) [(haar : Measure G).IsMulRightInvariant]
    [(haar : Measure ↥H).IsMulRightInvariant] (hopen : IsOpen ((H : Set G) * (Q : Set G)))
    (s : ↥(H ⊓ Q)) : modularCharacter (⟨s, s.2.2⟩ : ↥Q) = modularCharacter s := by
  obtain ⟨c, hc0, hct, hc⟩ := exists_setLIntegral_mul_eq Q H hQ hH
    (fun h => map_mul_right_eq_self haar (h : G)) (isOpen_mul_comm hopen)
  -- a test function `E = 1_C` with integral in `(0, ∞)`
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : ↥Q × ↥H)
  set E : ↥Q × ↥H → ℝ≥0∞ := C.indicator 1
  have hE : Measurable E := measurable_one.indicator hC.measurableSet
  set I : ℝ≥0∞ := ∫⁻ h : ↥H, ∫⁻ q : ↥Q, E (q, h) ∂haar ∂haar with hI
  have hIC : I = ((haar : Measure ↥Q).prod (haar : Measure ↥H)) C := by
    rw [hI, ← lintegral_prod_symm' _ hE, lintegral_indicator_one hC.measurableSet]
  have hI0 : I ≠ 0 := hIC ▸ (measure_pos_of_mem_nhds _ hC1).ne'
  have hIt : I ≠ ⊤ := hIC ▸ hC.measure_ne_top
  -- the substitution by `t = s⁻¹`
  have key : ∀ t : ↥(H ⊓ Q), modularCharacter (⟨t, t.2.2⟩ : ↥Q)⁻¹ = modularCharacter t⁻¹ := by
    intro t
    have hact : Measurable fun x : ↥Q × ↥H => act t x :=
      (continuous_act.comp (continuous_const.prodMk continuous_id)).measurable
    have h1 := hc E (descend E) hE fun q h => descend_mul E (q, h)
    have h2 := hc (fun x => E (act t x)) (fun g => modularCharacter t⁻¹ * descend E g)
      (hE.comp hact) fun q h =>
        (congrArg _ (descend_mul E (q, h))).trans (fibre_act hE t (q, h)).symm
    rw [lintegral_lintegral_act, lintegral_const_mul' _ _ ENNReal.coe_ne_top, h1, ← hI,
      mul_left_comm] at h2
    exact (ENNReal.coe_inj.1 ((ENNReal.mul_left_inj hI0 hIt).1
      ((ENNReal.mul_right_inj hc0 hct).1 h2))).symm
  have h := key s⁻¹
  rw [inv_inv] at h
  exact (congrArg modularCharacter (Subtype.ext (inv_inv (s : G)).symm)).trans h

omit [LocallyCompactSpace ↥(H ⊓ Q)] in
/-- **Haar measure on `G = P K`**, `P` closed and `K` compact: it is `c` times the image of
`d_L p dk` under `(p, k) ↦ p k`, with `0 < c < ∞`. Neither `G` nor `P` need be unimodular: the
modular function of `G` is trivial on `K`. -/
theorem exists_haar_eq_smul_map_prod (P K : Subgroup G) (hP : IsClosed (P : Set G))
    [LocallyCompactSpace ↥P] [CompactSpace ↥K] (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ (haar : Measure G) =
      c • ((haar : Measure ↥P).prod (haar : Measure ↥K)).map fun x => (x.1 : G) * x.2 := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 inferInstance
  have : CompactSpace ↥(K ⊓ P) := isCompact_iff_compactSpace.1 (hK.inter_right hP)
  have := isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (haar : Measure ↥K)
  have huniv : (P : Set G) * (K : Set G) = univ := eq_univ_of_forall fun g => by
    obtain ⟨p, hp, k, hk, rfl⟩ := hPK g
    exact mul_mem_mul hp hk
  obtain ⟨c, hc0, hct, hc⟩ := exists_setLIntegral_mul_eq P K hP hK.isClosed (fun k => by
    rw [map_right_mul_eq_modularCharacter_smul_of_regular,
      TauCeti.modularCharacter_eq_one_of_mem_of_isCompact hK k.2, one_smul]) (huniv ▸ isOpen_univ)
  rw [huniv] at hc
  -- `K ∩ P` is compact, so constant functions have finite integral over it
  set v := (haar : Measure ↥(K ⊓ P)).inv univ with hv
  have hv' : v = (haar : Measure ↥(K ⊓ P)) univ := by rw [hv, Measure.inv_apply, inv_univ]
  have hv0 : v ≠ 0 := hv' ▸ (Measure.measure_univ_pos.2 (NeZero.ne _)).ne'
  have hvt : v ≠ ⊤ := hv' ▸ measure_ne_top _ _
  have hπ : Continuous fun x : ↥P × ↥K => (x.1 : G) * x.2 := by fun_prop
  refine ⟨c * v⁻¹, mul_ne_zero hc0 (ENNReal.inv_ne_zero.2 hvt),
    ENNReal.mul_ne_top hct (ENNReal.inv_ne_top.2 hv0), ext_of_lintegral _ fun f hf => ?_⟩
  have hm : Measurable fun x : ↥P × ↥K => f (x.1 * x.2) := hf.comp hπ.measurable
  have h := hc (fun x => v⁻¹ * f (x.1 * x.2)) f (hm.const_mul _) fun p k => by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left]
    rw [lintegral_const, ← hv, mul_right_comm, ENNReal.inv_mul_cancel hv0 hvt, one_mul]
  rw [setLIntegral_univ] at h
  simp only [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hv0)] at h
  rw [h, lintegral_smul_measure, lintegral_map hf hπ.measurable, lintegral_prod_symm' _ hm,
    smul_eq_mul, mul_assoc]

end OpenProduct

/-- **The integration formula for `G = P K`** (Bourbaki, *Integration* II, Ch. VII §2 no. 9,
Prop. 13 and its Corollary, formula (23), p. VII.49, for `X = P` and `Y = K` compact). Let `G` be a
locally compact, Hausdorff, second countable group, `P` a closed subgroup and `K` a compact subgroup
with `G = P K`. Then for left Haar measures `dx`, `dp` on `G`, `P` and the Haar measure `dk` on `K`
there is `c > 0` with `∫_G f(x) dx = c ∫_K ∫_P f(p k) dp dk` for every continuous compactly
supported `f`.

No unimodularity of `G` or `P` is needed; `dp` is *left* Haar measure, which matters when `P` is not
unimodular. The constant absorbs the normalizations of the three Haar measures. The instance
`[LocallyCompactSpace ↥P]` follows from `P` being closed; it is a binder for convenience. -/
theorem integral_eq_mul_integral_compact_integral {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (P K : Subgroup G) (hP : IsClosed (P : Set G)) [LocallyCompactSpace ↥P] [CompactSpace ↥K]
    (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
      ∫ x, f x ∂(Measure.haar : Measure G) =
        c * ∫ k : ↥K, ∫ p : ↥P, f ((p : G) * (k : G)) ∂(Measure.haar : Measure ↥P)
          ∂(Measure.haar : Measure ↥K) := by
  have : SecondCountableTopology ↥P := TopologicalSpace.Subtype.secondCountableTopology (P : Set G)
  have : SecondCountableTopology ↥K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  obtain ⟨c, hc0, hct, hmap⟩ := exists_haar_eq_smul_map_prod P K hP hPK
  have hπ : Continuous fun x : ↥P × ↥K => (x.1 : G) * x.2 := by fun_prop
  refine ⟨c.toReal, ENNReal.toReal_pos hc0 hct, fun f hf hfs => ?_⟩
  have h := hf.integrable_of_hasCompactSupport (μ := (haar : Measure G)) hfs
  rw [hmap, integrable_smul_measure hc0 hct,
    integrable_map_measure hf.aestronglyMeasurable hπ.aemeasurable] at h
  conv_lhs => rw [hmap]
  rw [integral_smul_measure, integral_map hπ.aemeasurable hf.aestronglyMeasurable,
    integral_prod_symm (fun x : ↥P × ↥K => f ((x.1 : G) * x.2)) h, Complex.real_smul]

end GSpinGGP
