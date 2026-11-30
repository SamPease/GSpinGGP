/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.Triple

/-!
# The atom `1` of `Γ(G,H)`

Bookkeeping at the central elements `x = c ∈ F^× = A_{G,H}(F)` of `GSpin(W)(F)`: `T_x = T_1 = F^×`
(`torusOf_eq_one_of_central`), `1 ∈ Γ(G,H)` (`isGammaElt_one`), the class `[T_1]` of `Γ(G,H)`
(`atomClass`, `out_atomClass`, `atomClass_unique`), `|W(T_1)| = 1`, `T_1(F)/A_{G,H}(F)` is a point,
and the integrand of `m_{geom,s}` at a central `t` is the germ `c_{θ,O_t}(t)`
(`gammaIntegrand_central`).
-/

noncomputable section

open MeasureTheory Filter Topology Module
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (ψ : NontrivialAddChar F)

section CentralAtom

variable {d : GGPData F}

/-- `x ∈ GSpin(W)(F)` is central in `G`, i.e. a scalar `c ∈ F^× = A_{G,H}(F)`: its class is the
atom `1` of `Γ(G,H)`. -/
def IsCentralW (d : GGPData F) (x : ↥(GSpin d.QW)) : Prop :=
  x ∈ (scalarGSpin d.QW).range

/-- `W'_1 = W`: the identity fixes everything. -/
theorem fixedSub_one_eq_top {V : Type*} [AddCommGroup V] [Module F V] (Q : QuadraticForm F V) :
    fixedSub (1 : GSpin Q) = ⊤ := by
  rw [fixedSub, map_one]
  ext v
  simp

/-- `W'_x = W` when `P(x) = 1`. -/
theorem fixedSub_eq_top_of {V : Type*} [AddCommGroup V] [Module F V] {Q : QuadraticForm F V}
    (x : GSpin Q) (h : specP Q x = 1) : fixedSub x = ⊤ := by
  rw [fixedSub, h]
  ext v
  simp

/-- `W'_c = W` for central scalars `c` (`P(c) = 1`). -/
theorem fixedSub_scalar (c : Fˣ) : fixedSub (scalarGSpin d.QW c) = ⊤ := by
  rw [fixedSub, specP_scalarGSpin]
  ext v
  simp

/-- `1 ∈ GSpin(W)` is semisimple. -/
theorem isSS_one_W (d : GGPData F) :
    IsSS F (((1 : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
  show Module.End.IsSemisimple (LinearMap.mulLeft F (1 : CliffordAlgebra d.QW))
  rw [LinearMap.mulLeft_one]
  exact Module.End.isSemisimple_id

-- stand-ins for Main's definitions
variable {d : GGPData F}

/-- Central scalars `c ∈ GSpin(W)` are semisimple (left multiplication is `c · id`). -/
theorem isSS_scalar (c : Fˣ) :
    IsSS F (((scalarGSpin d.QW c : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW) := by
  show Module.End.IsSemisimple (LinearMap.mulLeft F (algebraMap F (CliffordAlgebra d.QW) (c : F)))
  have : LinearMap.mulLeft F (algebraMap F (CliffordAlgebra d.QW) (c : F)) =
      (c : F) • LinearMap.id := by
    ext a; simp [Algebra.smul_def]
  rw [this]
  exact Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id

/-- `T_1 = {g ∈ GSpin(W) | P(g) = 1}` (`= A_{G,H}` by `ker_specP`). -/
theorem mem_torusOf_one_iff (g : ↥(GSpin d.QW)) : g ∈ d.torusOf 1 ↔ specP d.QW g = 1 := by
  rw [GGPData.torusOf, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  simp only [Commute.one_right, true_and]
  constructor
  · intro h
    refine LinearEquiv.ext fun w => ?_
    exact h w (by rw [fixedSub_one_eq_top]; trivial)
  · intro h w _
    rw [h]; rfl

/-- Every central `t = c ∈ F^×` has the torus `T_t = T_1`. -/
theorem torusOf_eq_one_of_central (t : ↥(GSpin d.QW)) (ht : IsCentralW d t) :
    d.torusOf t = d.torusOf 1 := by
  obtain ⟨c, rfl⟩ := ht
  ext g
  rw [GGPData.torusOf, GGPData.torusOf, Subgroup.mem_inf, Subgroup.mem_inf,
    Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff,
    fixedSub_scalar, fixedSub_one_eq_top]
  exact and_congr_left fun _ =>
    iff_of_true (scalarGSpin_commute d.QW c g).symm (Commute.one_right g)

/-- `1 ∈ Γ(G,H)`: `T_1 = F^×` (by `ker_specP`) is commutative and `T_1/A_{G,H}` is a point. -/
theorem isGammaElt_one : d.IsGammaElt 1 := by
  have hker : ∀ g ∈ d.torusOf 1, g ∈ (scalarGSpin d.QW).range := by
    intro g hg
    rw [← ker_specP d.nondeg]
    exact (mem_torusOf_one_iff g).1 hg
  refine ⟨isSS_one_W d, fun a ha b hb => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := hker a ha
    exact scalarGSpin_commute d.QW c b
  · have : Subsingleton (d.TorusQuot (d.torusOf 1)) := by
      refine ⟨fun x y => ?_⟩
      induction x using QuotientGroup.induction_on with | H a => ?_
      induction y using QuotientGroup.induction_on with | H b => ?_
      rw [QuotientGroup.eq]
      obtain ⟨c, hc⟩ := hker _ (a⁻¹ * b).2
      exact Subgroup.mem_subgroupOf.mpr ⟨c, hc⟩
    exact Finite.compactSpace

/-- Central scalars lie in `Γ(G,H)`. -/
theorem isGammaElt_of_central (t : ↥(GSpin d.QW)) (ht : IsCentralW d t) : d.IsGammaElt t := by
  have h1 := (isGammaElt_one (d := d))
  rw [GGPData.IsGammaElt, torusOf_eq_one_of_central t ht]
  obtain ⟨c, rfl⟩ := ht
  exact ⟨isSS_scalar c, h1.2⟩

/-- The atom `[T_1] ∈ GammaClass d` of `Γ(G,H)`. -/
def atomClass (d : GGPData F) : GammaClass d :=
  Quot.mk _ ⟨d.torusOf 1, 1, isGammaElt_one, rfl⟩

/-- `T_1` is normal: a conjugate `gTg⁻¹` equals `T_1` iff `T = T_1`. -/
theorem torusOf_one_conj (g : ↥(GSpin d.QW)) (T : Subgroup ↥(GSpin d.QW)) :
    T.map (MulAut.conj g).toMonoidHom = d.torusOf 1 ↔ T = d.torusOf 1 := by
  have key : ∀ x : ↥(GSpin d.QW), specP d.QW (g * x * g⁻¹) = 1 ↔ specP d.QW x = 1 := by
    intro x
    rw [map_mul, map_mul, map_inv]
    constructor
    · intro h
      have := congrArg (fun y => (specP d.QW g)⁻¹ * y * specP d.QW g) h
      simpa [mul_assoc] using this
    · intro h; rw [h, mul_one, mul_inv_cancel]
  constructor
  · intro h
    ext x
    rw [mem_torusOf_one_iff, ← key, ← mem_torusOf_one_iff, ← h]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have : y = x := by
        simpa [MulAut.conj_apply] using hyx
      rw [← this]; exact hy
  · rintro rfl
    ext x
    rw [mem_torusOf_one_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, mem_torusOf_one_iff] at hy
      show specP d.QW (g * y * g⁻¹) = 1
      rw [key]; exact hy
    · intro hx
      refine ⟨g⁻¹ * x * g, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
      rw [SetLike.mem_coe, mem_torusOf_one_iff, ← key]
      simpa [mul_assoc] using hx

/-- The chosen representative of the atom class is `T_1` itself. -/
theorem out_atomClass : (Quot.out (atomClass d)).1 = d.torusOf 1 := by
  have h := Quot.eqvGen_exact (Quot.out_eq (atomClass d))
  suffices H : ∀ T T' : d.GammaTorus, Relation.EqvGen d.TorusConj T T' →
      (T.1 = d.torusOf 1 ↔ T'.1 = d.torusOf 1) from (H _ _ h).2 rfl
  intro T T' hTT'
  induction hTT' with
  | rel T T' hr =>
    obtain ⟨g, hg⟩ := hr
    rw [hg, torusOf_one_conj]
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The atom is the only class whose representative torus is `T_1`. -/
theorem atomClass_unique (c : GammaClass d) (hc : (Quot.out c).1 = d.torusOf 1) :
    c = atomClass d := by
  have : Quot.out c = Quot.out (atomClass d) := Subtype.ext (hc.trans out_atomClass.symm)
  rw [← Quot.out_eq c, ← Quot.out_eq (atomClass d), this]

/-- `|W(T_1)| = 1`: `T_1 = A_{G,H}` consists of central scalars (`ker_specP`), so every element of
its normalizer centralizes it and `W(T_1) = N(T_1)/Z(T_1)` is trivial. -/
theorem weylCardOf_torusOf_one : weylCardOf d (d.torusOf 1) = 1 := by
  have hcomm : ∀ g : ↥(GSpin d.QW),
      g ∈ Subgroup.centralizer ((d.torusOf 1 : Subgroup ↥(GSpin d.QW)) : Set ↥(GSpin d.QW)) := by
    intro g
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have hs : h ∈ (scalarGSpin d.QW).range := by
      rw [← ker_specP d.nondeg]
      exact (mem_torusOf_one_iff _).1 hh
    obtain ⟨c, rfl⟩ := hs
    exact (scalarGSpin_commute d.QW c g).eq
  unfold weylCardOf
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => ?_⟩, ⟨1⟩⟩
  induction a using QuotientGroup.induction_on with | H a => ?_
  induction b using QuotientGroup.induction_on with | H b => ?_
  rw [QuotientGroup.eq]
  exact Subgroup.mem_subgroupOf.mpr (hcomm _)

/-- `T_1(F)/A_{G,H}(F)` is a point (by `ker_specP`). -/
theorem torusQuot_one_subsingleton : Subsingleton (d.TorusQuot (d.torusOf 1)) := by
  refine ⟨fun x y => ?_⟩
  induction x using QuotientGroup.induction_on with | H a => ?_
  induction y using QuotientGroup.induction_on with | H b => ?_
  rw [QuotientGroup.eq]
  have : ((a⁻¹ * b : ↥(d.torusOf 1)) : ↥(GSpin d.QW)) ∈ (scalarGSpin d.QW).range := by
    rw [← ker_specP d.nondeg]
    exact (mem_torusOf_one_iff _).1 (a⁻¹ * b).2
  obtain ⟨c, hc⟩ := this
  exact Subgroup.mem_subgroupOf.mpr ⟨c, hc⟩

/-- The probability-Haar integral over the point `T_1(F)/A_{G,H}(F)` is evaluation. -/
theorem integral_probHaar_torusQuot_one (f : d.TorusQuot (d.torusOf 1) → ℂ) :
    (letI : MeasurableSpace (d.TorusQuot (d.torusOf 1)) := borel _
     haveI : BorelSpace (d.TorusQuot (d.torusOf 1)) := ⟨rfl⟩
     ∫ q, f q ∂(probHaar (d.TorusQuot (d.torusOf 1)))) = f 1 := by
  let _ : MeasurableSpace (d.TorusQuot (d.torusOf 1)) := borel _
  have _ : BorelSpace (d.TorusQuot (d.torusOf 1)) := ⟨rfl⟩
  have := torusQuot_one_subsingleton (d := d)
  have : CompactSpace (d.TorusQuot (d.torusOf 1)) := Finite.compactSpace
  have hf : f = fun _ => f 1 := funext fun q => congrArg f (Subsingleton.elim _ _)
  rw [hf, integral_const]
  have hμ : probHaar (d.TorusQuot (d.torusOf 1)) Set.univ = 1 := by
    unfold probHaar
    rw [dite_eq_left ‹_›]
    exact Measure.haarMeasure_self
  simp [Measure.real, hμ]

/-- A central scalar `c` of `GSpin(W)` embeds diagonally as the scalar `c` of the ambient algebra. -/
theorem diag_central_commute (t : ↥(GSpin d.QW)) (ht : IsCentralW d t) (a : d.ambient) :
    (((d.diag t : d.G) : d.ambientˣ) : d.ambient) * a =
      a * (((d.diag t : d.G) : d.ambientˣ) : d.ambient) := by
  obtain ⟨c, rfl⟩ := ht
  rw [GGPData.coe_diag_scalarGSpin c]
  exact Algebra.commutes _ _

/-- `D^G(z) = 1` for central `z`: `Ad z = 1`, so the trailing coefficient is that of `X^{dim 𝔤}`. -/
theorem weylDisc_of_central (𝔤 : LieSubalgebra F d.ambient) (x : d.ambientˣ)
    (hx : ∀ a : d.ambient, (x : d.ambient) * a = a * x) : weylDisc 𝔤 x = 1 := by
  have hid : ∀ X, conjAd F x X = X := by
    intro X
    show (x : d.ambient) * X * (↑x⁻¹ : d.ambient) = X
    rw [hx X, mul_assoc, Units.mul_inv, mul_one]
  have hst : ∀ X ∈ 𝔤.toSubmodule, conjAd F x X ∈ 𝔤.toSubmodule := fun X hX => by
    rw [hid]; exact hX
  unfold weylDisc
  rw [dite_eq_left hst]
  have h0 : (1 - (conjAd F x).toLinearEquiv.toLinearMap.restrict hst) = 0 := by
    refine LinearMap.ext fun X => Subtype.ext ?_
    simp only [LinearMap.sub_apply, one_apply_eq_self, Submodule.coe_sub,
      LinearMap.zero_apply, Submodule.coe_zero]
    exact sub_eq_zero.2 (hid X).symm
  have htc : ∀ n : ℕ, (Polynomial.X ^ n : Polynomial F).trailingCoeff = 1 := fun n => by
    rw [← Polynomial.monomial_one_right_eq_X_pow, Polynomial.trailingCoeff,
      Polynomial.natTrailingDegree_monomial one_ne_zero, Polynomial.coeff_monomial_same]
  rw [h0, LinearMap.charpoly_zero, htc, absF_of_ne_zero one_ne_zero]
  simp

/-- At a central `t`, `D^G(t)^{1/2} = Δ(t)^{s-1/2} = 1`, so the `Γ`-integrand on `T_1` is the germ `c_{θ,O_t}(t)`. -/
theorem gammaIntegrand_central (θ : ↥d.G → ℂ) (s : ℝ) (t : ↥(GSpin d.QW))
    (ht : IsCentralW d t) :
    gammaIntegrand ψ d θ (d.torusOf 1) s t = germ d.G d.lie d.bilin ψ θ (d.diag t) (orbitChoice d t) := by
  rw [gammaIntegrand, ite_eq_left ⟨isGammaElt_of_central t ht, torusOf_eq_one_of_central t ht⟩,
    weylDisc_of_central _ _ (diag_central_commute t ht)]
  obtain ⟨c, rfl⟩ := ht
  have hΔ : deltaGGP d (scalarGSpin d.QW c) = 1 := by
    rw [← mul_one (scalarGSpin d.QW c), deltaGGP_scalar_mul, deltaGGP_one]
  rw [hΔ, Real.one_rpow]
  simp

end CentralAtom

end GSpinGGP
