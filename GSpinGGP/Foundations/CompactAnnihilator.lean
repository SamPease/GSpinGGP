/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.CompactAbelian

/-!
# Integrating Fourier coefficients over a group of characters

Let `X` be a compact abelian group, `A` a group and `e : A →* X^` a homomorphism to the characters
of `X`, with `(a, x) ↦ e_a(x)` continuous.  Let `Y ⊆ X` be the common kernel of the `e_a`, and
`F(a) = ∫_X e_a(x) Φ(x) dx` for a continuous function `Φ` on `X`.  If `F` is integrable on `A`, then

  `vol(Y) ∫_A F(a) da = vol(X) vol(ker e) ∫_Y Φ(y) dy`

(`integral_integral_addChar_smul_eq`).  For `A` discrete and `e` injective this is the Poisson
summation formula for `Y ⊆ X`.

Both sides are the values at `0` of the functions `x ↦ ∫_A e_a(x)⁻¹ F(a) da` and
`x ↦ ∫_Y Φ(y + x) dy` on `X ⧸ Y`.  These have the same Fourier coefficients up to the constants, and
the `e_a` separate the points of `X ⧸ Y`.
-/

noncomputable section

open MeasureTheory Topology

namespace GSpinGGP

variable {X A E : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (e : A →* AddChar X Circle) (μ : Measure X) [μ.IsAddLeftInvariant] [IsFiniteMeasure μ]
  (α : Measure A) [α.IsMulLeftInvariant] [SFinite α] {Φ : X → E}

omit [TopologicalSpace A] [IsTopologicalGroup A] [SecondCountableTopology A] [MeasurableSpace A]
  [BorelSpace A] in
/-- A continuous function on `X`, invariant under the common kernel `Y` of the `e_a`, vanishes if
its Fourier coefficients at the `e_a` do. -/
theorem eq_zero_of_forall_integral_addChar_smul_eq_zero [CompleteSpace E] [NeZero μ]
    (he : ∀ a, Continuous (e a)) (Y : AddSubgroup X) (hY : ∀ x, x ∈ Y ↔ ∀ a, e a x = 1)
    {f : X → E} (hf : Continuous f) (hfY : ∀ x, ∀ y ∈ Y, f (x + y) = f x)
    (h : ∀ a, ∫ x, (e a x : ℂ) • f x ∂μ = 0) : f = 0 := by
  borelize (X ⧸ Y)
  have : SecondCountableTopology (X ⧸ Y) :=
    TopologicalSpace.Quotient.secondCountableTopology QuotientAddGroup.isOpenMap_coe
  let p : X → X ⧸ Y := QuotientAddGroup.mk
  have hp : Continuous p := QuotientAddGroup.continuous_mk
  let ē (a : A) : AddChar (X ⧸ Y) Circle :=
    AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift Y (AddChar.toAddMonoidHomEquiv (e a))
      fun y hy => congrArg Additive.ofMul ((hY y).1 hy a))
  have hē (a : A) (x : X) : ē a (p x) = e a x := rfl
  let χ : AddChar (Additive A) (AddChar (X ⧸ Y) Circle) :=
    { toFun := fun a => ē a.toMul
      map_zero_eq_one' := by
        ext q; induction q using QuotientAddGroup.induction_on with | H x => ?_
        change ((e 1 x : Circle) : ℂ) = 1
        rw [map_one]; rfl
      map_add_eq_mul' := fun a b => by
        ext q; induction q using QuotientAddGroup.induction_on with | H x => ?_
        change ((e (a.toMul * b.toMul) x : Circle) : ℂ) = (e a.toMul x * e b.toMul x : Circle)
        rw [map_mul]; rfl }
  let g : X ⧸ Y → E := Quotient.lift f fun x x' hx => by
    have h1 := hfY x _ (QuotientAddGroup.leftRel_apply.1 hx)
    rwa [add_neg_cancel_left, eq_comm] at h1
  have hg : Continuous g := hf.quotient_lift _
  have : NeZero (μ.map p) := ⟨by
    rw [Ne, Measure.map_eq_zero_iff hp.aemeasurable]; exact NeZero.ne μ⟩
  have : (μ.map p).IsAddLeftInvariant :=
    isAddLeftInvariant_map (QuotientAddGroup.mk' Y).toAddHom hp.measurable
      (QuotientAddGroup.mk'_surjective Y)
  have h0 : g = 0 := AddChar.eq_zero_of_forall_integral_addChar_smul_eq_zero χ (μ.map p)
    (fun a => (he a.toMul).quotient_lift _) (fun q hq => by
      induction q using QuotientAddGroup.induction_on with | H x => ?_
      exact (QuotientAddGroup.eq_zero_iff x).2 ((hY x).2 fun a => hq (Additive.ofMul a)))
    hg fun a _ => by
      rw [integral_map hp.aemeasurable]
      · exact h a.toMul
      · exact (show Continuous fun q : X ⧸ Y => (ē a.toMul q : ℂ) • g q from
          (continuous_subtypeVal.comp ((he a.toMul).quotient_lift _)).smul hg).aestronglyMeasurable
  funext x
  exact congrFun h0 (p x)

omit [CompactSpace X] [SecondCountableTopology X] [SecondCountableTopology A] [IsFiniteMeasure μ]
  [SFinite α] in
/-- **Orthogonality**, integrated over `A`: with `F(a) = ∫_X e_a Φ`,
`∫_A (∫_X e_{a⁻¹ b}) F(a) da = vol(X) vol(ker e) F(b)`. -/
private theorem integral_integral_smul_eq [CompleteSpace E]
    (hker : MeasurableSet (e.ker : Set A)) (b : A) :
    ∫ a, (∫ x, (e (a⁻¹ * b) x : ℂ) ∂μ) • (∫ x, (e a x : ℂ) • Φ x ∂μ) ∂α =
      (μ.real Set.univ * α.real (e.ker : Set A)) • ∫ x, (e b x : ℂ) • Φ x ∂μ := by
  classical
  have hint (c : A) : ∫ x, (e c x : ℂ) ∂μ = if c ∈ e.ker then (μ.real Set.univ : ℂ) else 0 := by
    split_ifs with hc
    · rw [MonoidHom.mem_ker.1 hc]; simp
    · obtain ⟨y, hy⟩ := AddChar.ne_one_iff.1 (fun h => hc (MonoidHom.mem_ker.2 h))
      simpa using (e c).integral_smul_eq_zero_of_smul_comp_add μ (f := fun _ => (1 : ℂ)) (a := y)
        (c := 1) (by simp) (fun h => hy (Circle.ext (by simpa using h)))
  have h1 (a : A) : (∫ x, (e (a⁻¹ * b) x : ℂ) ∂μ) • (∫ x, (e a x : ℂ) • Φ x ∂μ) =
      ((fun a => b⁻¹ * a) ⁻¹' (e.ker : Set A)).indicator
        (fun _ => (μ.real Set.univ : ℂ) • ∫ x, (e b x : ℂ) • Φ x ∂μ) a := by
    have h3 : a⁻¹ * b ∈ e.ker ↔ b⁻¹ * a ∈ e.ker := by
      rw [← inv_mem_iff, mul_inv_rev, inv_inv]
    rw [hint]
    by_cases ha : b⁻¹ * a ∈ e.ker
    · have h2 : e a = e b := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at ha
        exact ha.symm
      rw [ite_eq_left (h3.2 ha), Set.indicator_of_mem (show a ∈ _ from ha), h2]
    · rw [ite_eq_right (mt h3.1 ha), zero_smul, Set.indicator_of_notMem (show a ∉ _ from ha)]
  simp only [h1]
  rw [integral_indicator_const _ (hker.preimage (measurable_const_mul _)), Measure.real,
    measure_preimage_mul, Complex.coe_smul, smul_smul, mul_comm]
  rfl

/-- **Integration of Fourier coefficients over a group of characters**: for the common kernel `Y` of
the characters `e_a` of the compact group `X`, a continuous `Φ`, and `F(a) = ∫_X e_a Φ` integrable
on `A`, `vol(Y) ∫_A F(a) da = vol(X) vol(ker e) ∫_Y Φ`. -/
theorem integral_integral_addChar_smul_eq [CompleteSpace E]
    (he : Continuous fun p : A × X => e p.1 p.2) (Y : AddSubgroup X)
    (hY : ∀ x, x ∈ Y ↔ ∀ a, e a x = 1) (ν : Measure ↥Y) [ν.IsAddLeftInvariant] [IsFiniteMeasure ν]
    (hΦ : Continuous Φ) (hF : Integrable (fun a => ∫ x, (e a x : ℂ) • Φ x ∂μ) α) :
    ν.real Set.univ • ∫ a, ∫ x, (e a x : ℂ) • Φ x ∂μ ∂α =
      (μ.real Set.univ * α.real (e.ker : Set A)) • ∫ y : ↥Y, Φ y ∂ν := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : NeZero μ := ⟨hμ⟩
  have hea (a : A) : Continuous (e a) := he.comp (Continuous.prodMk_right a)
  have hex (x : X) : Continuous fun a => e a x := he.comp (Continuous.prodMk_left x)
  have hYc : IsClosed (Y : Set X) := by
    have h : (Y : Set X) = ⋂ a, {x | e a x = 1} := by ext x; simp [hY]
    rw [h]
    exact isClosed_iInter fun a => isClosed_eq (hea a) continuous_const
  have : SecondCountableTopology ↥Y := TopologicalSpace.Subtype.secondCountableTopology _
  have : CompactSpace ↥Y := isCompact_iff_compactSpace.1 hYc.isCompact
  have hker : IsClosed (e.ker : Set A) := by
    have h : (e.ker : Set A) = ⋂ x, {a | e a x = 1} := by
      ext a; simp [MonoidHom.mem_ker, DFunLike.ext_iff]
    rw [h]
    exact isClosed_iInter fun x => isClosed_eq (hex x) continuous_const
  set F : A → E := fun a => ∫ x, (e a x : ℂ) • Φ x ∂μ with hFdef
  -- the two functions of `x`
  let u : X → E := fun x => ∫ a, (e a⁻¹ x : ℂ) • F a ∂α
  let w : X → E := fun x => ∫ y : ↥Y, Φ (y + x) ∂ν
  have hu : Continuous u := continuous_of_dominated (bound := fun a => ‖F a‖)
    (fun x =>
      (continuous_subtypeVal.comp ((hex x).comp continuous_inv)).aestronglyMeasurable.smul hF.1)
    (fun x => .of_forall fun a => by rw [norm_smul, Circle.norm_coe, one_mul]) hF.norm
    (.of_forall fun a => (continuous_subtypeVal.comp (hea a⁻¹)).smul continuous_const)
  have hw : Continuous w := by
    have h := continuous_parametric_integral_of_continuous (μ := ν) (s := Set.univ)
      (f := fun (x : X) (y : ↥Y) => Φ (y + x)) (by fun_prop) isCompact_univ
    simpa only [setIntegral_univ] using h
  -- their Fourier coefficients
  have hcu (b : A) : ∫ x, (e b x : ℂ) • u x ∂μ =
      (μ.real Set.univ * α.real (e.ker : Set A)) • F b := by
    rw [← integral_integral_smul_eq e μ α hker.measurableSet b]
    have hint : Integrable (fun p : X × A => (e (p.2⁻¹ * b) p.1 : ℂ) • F p.2) (μ.prod α) := by
      refine (hF.comp_snd μ).norm.mono' ?_ (.of_forall fun p => ?_)
      · exact (continuous_subtypeVal.comp (he.comp ((continuous_snd.inv.mul
          continuous_const).prodMk continuous_fst))).aestronglyMeasurable.smul (hF.comp_snd μ).1
      · rw [norm_smul, Circle.norm_coe, one_mul]
    have h1 (x : X) : (e b x : ℂ) • u x = ∫ a, (e (a⁻¹ * b) x : ℂ) • F a ∂α := by
      rw [← integral_smul]
      refine integral_congr_ae (.of_forall fun a => ?_)
      simp only [smul_smul, map_mul, _root_.mul_apply, Circle.coe_mul, mul_comm]
    simp only [h1]
    rw [integral_integral_swap hint]
    exact integral_congr_ae (.of_forall fun a => integral_smul_const _ _)
  have hcw (b : A) : ∫ x, (e b x : ℂ) • w x ∂μ = ν.real Set.univ • F b := by
    have hint : Integrable (fun p : X × ↥Y => (e b p.1 : ℂ) • Φ (p.2 + p.1)) (μ.prod ν) :=
      (show Continuous _ from (continuous_subtypeVal.comp ((hea b).comp continuous_fst)).smul
        (hΦ.comp (by fun_prop))).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h1 (x : X) : (e b x : ℂ) • w x = ∫ y : ↥Y, (e b x : ℂ) • Φ (y + x) ∂ν :=
      (integral_smul _ _).symm
    simp only [h1]
    rw [integral_integral_swap hint]
    have h2 (y : ↥Y) : ∫ x, (e b x : ℂ) • Φ (y + x) ∂μ = F b := by
      refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
        (integral_add_left_eq_self (μ := μ) (fun x => (e b x : ℂ) • Φ x) (y : X))
      simp only [AddChar.map_add_eq_mul, (hY y).1 y.2 b, one_mul]
    simp only [h2, integral_const]
  -- so they agree up to the constants
  have h0 := eq_zero_of_forall_integral_addChar_smul_eq_zero e μ hea Y hY
    (f := fun x => ν.real Set.univ • u x - (μ.real Set.univ * α.real (e.ker : Set A)) • w x)
    ((hu.const_smul _).sub (hw.const_smul _)) (fun x y hy => by
      have h1 : u (x + y) = u x := integral_congr_ae (.of_forall fun a => by
        simp only [AddChar.map_add_eq_mul, (hY y).1 hy a⁻¹, mul_one])
      have h2 : w (x + y) = w x := by
        have h3 := integral_add_right_eq_self (μ := ν) (fun z : ↥Y => Φ (z + x)) (⟨y, hy⟩ : ↥Y)
        refine Eq.trans (integral_congr_ae (.of_forall fun z => congrArg Φ ?_)) h3
        change (z : X) + (x + y) = z + y + x
        abel
      simp only [h1, h2]) fun a => by
      have hi {f : X → E} (hf : Continuous f) : Integrable (fun x => (e a x : ℂ) • f x) μ :=
        ((continuous_subtypeVal.comp (hea a)).smul hf).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have h1 (x : X) : (e a x : ℂ) • (ν.real Set.univ • u x -
          (μ.real Set.univ * α.real (e.ker : Set A)) • w x) = ν.real Set.univ • (e a x : ℂ) • u x -
          (μ.real Set.univ * α.real (e.ker : Set A)) • (e a x : ℂ) • w x := by
        rw [smul_sub, smul_comm, smul_comm (e a x : ℂ)]
      simp only [h1]
      refine (integral_sub ((hi hu).smul (ν.real Set.univ)) ((hi hw).smul _)).trans ?_
      refine (congrArg₂ (· - ·) (integral_smul _ _) (integral_smul _ _)).trans ?_
      rw [hcu, hcw]
      exact sub_eq_zero.2 (smul_comm _ _ _)
  have h1 := sub_eq_zero.1 (congrFun h0 0)
  simpa [u, w] using h1

end GSpinGGP
