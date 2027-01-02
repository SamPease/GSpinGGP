/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.Scusp
import GSpinGGP.TraceFormula.Geometric
import GSpinGGP.TraceFormula.LieAlgebra
import GSpinGGP.TraceFormula.LuoClass
import GSpinGGP.TraceFormula.LuoExpansion
import GSpinGGP.Foundations.SelfDualExists
import GSpinGGP.TraceFormula.SelfDual
import GSpinGGP.TraceFormula.LieHypW
import GSpinGGP.TraceFormula.LieHypWDescent
import GSpinGGP.TraceFormula.ZeroOrbitAux
import GSpinGGP.TraceFormula.LieDescent

/-!
# The geometric expansion near `1`, via the Lie algebra

The statement `geomAt_near` is the interface consumed
by `Spine.lean`.  It fuses Thesis Prop 12.4.1 (descent to `𝔤⁰` near `1`) and Thm 12.2.2
(`J^Lie = J^Lie_geom`, here from Luo Thm 7.3.3 for the special orthogonal triple): the group-side
consequence "the geometric expansion holds for test functions supported near `A_G(F)`".

The Lie-algebra definitions (`𝔤⁰`, `𝔥⁰`, `J^Lie`, `θ_f` on `𝔤⁰`, germs, `m^Lie_geom`) and the two
cited theorems Thesis Thm 11.6.1 (`jLie_eq_of_thetaFLie_eqOn`) and the endgame of Thesis §12.5
(`lie_endgame`) are in `TraceFormula/LieAlgebra.lean`; they exclude a hyperbolic-plane factor.
They belong to the thesis's route to Thm 12.2.2, which `geomAt_near` no longer uses.
This file holds:
* §1 `jqcLie`: `J^Lie_qc` on the `θ_f` (Prop 12.4.1(ii)), well defined by Thesis Thm 11.6.1;
* §2 Prop 12.5.1 (`prop_11_8_1_of_jqc`, SORRY; `prop_11_8_1`) and Thm 12.2.2 on `𝔤⁰`
  (`distribJLie_eq_mGeomLie`, from Luo Thm 7.3.3 for the special orthogonal triple through
  `TraceFormula/LuoTransfer.lean`, `TraceFormula/LuoClass.lean` and
  `TraceFormula/LuoExpansion.lean`; Prop 12.5.1 and the endgame are the thesis's route, not used);
* §3 the descent from `G` to `𝔤⁰` near `1` (`exists_lie_descent`, from the slices of
  `TraceFormula/LieDescent.lean`; Prop 12.4.1(i) and
  Prop 12.1.1(iv));
* §4 the triples with a hyperbolic-plane factor (`geomAt_near_of_isHypPlane_V`, elementary, proved
  with `Ω = G(F)` from the helpers in namespace `HypVAux`; `geomAt_near_of_isHypPlane_W`, from
  Waldspurger 2010 Thm 7.9 through `TraceFormula/LieHypW.lean` and
  `TraceFormula/LieHypWDescent.lean`);
* `geomAt_near`, proved from §2–§4.  Sanity checks: `Sanity/LieAudit.lean`.
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (ψ : NontrivialAddChar F) (d : GGPData F)

/-! ## 1. `J^Lie_qc` from the spectral expansion of `J^Lie` (Thesis Prop 12.4.1(ii)) -/

/-- `f ∈ S_scusp(𝔤⁰(F))` has a `θ_f` equal to `θ` on `𝔤⁰_reg(F)`. -/
def JqcPred (θ : ↥d.lieZero → ℂ) (f : ↥d.lieZero → ℂ) : Prop :=
  ∃ θ₀, d.IsLieScusp f ∧ d.IsThetaFLie ψ f θ₀ ∧
    ∀ X : ↥d.lieZero, IsRegularSS d.lieZero (X : d.ambient) → θ₀ X = θ X

open Classical in
/-- `J^Lie_qc` on the `θ_f` (Thesis Prop 12.4.1(ii)):
`θ ↦ J^Lie(f)` for any `f ∈ S_scusp(𝔤⁰(F))` with `θ_f = θ` on `𝔤⁰_reg(F)`, `0` if there is none.
Well defined by the spectral expansion of `J^Lie` (Thesis Thm 11.6.1,
`jLie_eq_of_thetaFLie_eqOn`) when neither `W` nor `V` is a hyperbolic plane (`distribJLie_eq_jqcLie`).  (Its continuous extension
to `SQC(𝔤⁰(F))`, given by the `Γ(Σ)` formula, is not needed in test-function form.) -/
def jqcLie (θ : ↥d.lieZero → ℂ) : ℂ :=
  if h : ∃ f, JqcPred ψ d θ f then d.distribJLie ψ h.choose else 0

/-- `J^Lie_qc` only sees the regular set. -/
theorem jqcLie_congr {θ θ' : ↥d.lieZero → ℂ}
    (he : ∀ X : ↥d.lieZero, IsRegularSS d.lieZero (X : d.ambient) → θ X = θ' X) :
    jqcLie ψ d θ = jqcLie ψ d θ' := by
  have e : JqcPred ψ d θ = JqcPred ψ d θ' := by
    funext f
    apply propext
    constructor
    · rintro ⟨θ₀, h1, h2, h3⟩
      exact ⟨θ₀, h1, h2, fun X hX => (h3 X hX).trans (he X hX)⟩
    · rintro ⟨θ₀, h1, h2, h3⟩
      exact ⟨θ₀, h1, h2, fun X hX => (h3 X hX).trans (he X hX).symm⟩
  unfold jqcLie
  rw [e]

/-- **Thesis Prop 12.4.1(ii), existence (from Thesis Thm 11.6.1)**: if neither `W` nor `V` is a hyperbolic
plane, `J^Lie(f) = J^Lie_qc(θ_f)` for every `f ∈ S_scusp(𝔤⁰(F))` whose `θ_f` exists.  This is
where the cited spectral expansion of `J^Lie` (`jLie_eq_of_thetaFLie_eqOn`) is used. -/
theorem distribJLie_eq_jqcLie (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {f : ↥d.lieZero → ℂ} (hf : d.IsLieScusp f) (hθ : ∃ θ, d.IsThetaFLie ψ f θ) :
    d.distribJLie ψ f = jqcLie ψ d (d.thetaFLie ψ f) := by
  classical
  have hθf := d.isThetaFLie_thetaFLie_of_exists ψ hθ
  have h : ∃ f', JqcPred ψ d (d.thetaFLie ψ f) f' := ⟨f, _, hf, hθf, fun _ _ => rfl⟩
  unfold jqcLie
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨θ₀, h1, h2, h3⟩ := h.choose_spec
  exact jLie_eq_of_thetaFLie_eqOn d ψ hW hV hf h1 hθf h2 (fun X hX => (h3 X hX).symm)

/-! ## 2. The Lie-algebra geometric expansion (Thesis Prop 12.5.1, Thm 12.2.2) -/

/-- The regular nilpotent orbits of `𝔤⁰` (at `X = 0`). -/
abbrev NilReg0 : Set (NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0)) :=
  NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0)

/-- **Thesis Prop 12.5.1 (with Prop 12.4.1(iv)), test-function form**.  Assume (HYP) and that
`J^Lie` factors through `θ_f` by a form `L` that only sees `𝔤⁰_reg` (Prop 12.4.1(ii),
`distribJLie_eq_jqcLie`).  Then `J^Lie(f) − m^Lie_geom(θ_f) = Σ_{O ∈ Nil_reg(𝔤⁰)} c_O c_{θ_f,O}(0)` for some constants `c_O`.

Proof route (own work, not formalized): `L − m^Lie_geom` is a continuous linear form on
`SQC(𝔤⁰(F))` (BP (1.7.2), Prop 12.1.1(iii)), homogeneous of degree `δ(G)/2` (from the `Γ(Σ)`
formula and Prop 12.1.1(iii)); it vanishes on quasi-characters with `0 ∉ Supp θ`
(Prop 12.4.1(iv): semisimple descent to the Lie algebras of the smaller triples `(G'_X, H'_X)`,
which satisfy the geometric expansion by (HYP), via Prop 12.4.1(iii) for them); a homogeneous
form supported at `0` is a combination of the germs at `0` (BP Prop 4.6.1).
Status: SORRY. -/
theorem prop_11_8_1_of_jqc (h : HYP ψ d) (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (L : (↥d.lieZero → ℂ) → ℂ)
    (hL : ∀ f, d.IsLieScusp f → (∃ θ, d.IsThetaFLie ψ f θ) →
      d.distribJLie ψ f = L (d.thetaFLie ψ f))
    (hLc : ∀ θ θ' : ↥d.lieZero → ℂ,
      (∀ X : ↥d.lieZero, IsRegularSS d.lieZero (X : d.ambient) → θ X = θ' X) → L θ = L θ') :
    ∃ c : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) → ℂ,
      ∀ f : ↥d.lieZero → ℂ, d.IsLieScusp f →
        d.distribJLie ψ f - d.mGeomLie ψ (d.thetaFLie ψ f) =
          ∑ᶠ O ∈ NilReg0 d, c O * d.germLie0 ψ (d.thetaFLie ψ f) 0 O := by
  sorry

/-- **Thesis Prop 12.5.1**, from `prop_11_8_1_of_jqc` and Thesis Thm 11.6.1. -/
theorem prop_11_8_1 (h : HYP ψ d) (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV) :
    ∃ c : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) → ℂ,
      ∀ f : ↥d.lieZero → ℂ, d.IsLieScusp f →
        d.distribJLie ψ f - d.mGeomLie ψ (d.thetaFLie ψ f) =
          ∑ᶠ O ∈ NilReg0 d, c O * d.germLie0 ψ (d.thetaFLie ψ f) 0 O :=
  prop_11_8_1_of_jqc ψ d h hW hV (jqcLie ψ d)
    (fun _ hf hθ => distribJLie_eq_jqcLie ψ d hW hV hf hθ) (fun _ _ he => jqcLie_congr ψ d he)

/-- **Thesis Thm 12.2.2 on `𝔤⁰`: `J^Lie = J^Lie_geom`**,
for triples without a hyperbolic-plane factor.  Proved from Luo Thm 7.3.3 for the special
orthogonal triple (`luo_lie_geomExpansion_SO`, `TraceFormula/LuoExpansion.lean`) and the
identification of `𝔤⁰` with `so(W) ⊕ so(V)` (`distribJLie_eq_mGeomLie_of_luo`,
`TraceFormula/LuoExpansion.lean`); the induction hypothesis `h` is not needed on this route.
(The thesis's own route, Prop 12.5.1 and the endgame of §12.5, is `prop_11_8_1` with
`lie_endgame`.) -/
theorem distribJLie_eq_mGeomLie (h : HYP ψ d) (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {f : ↥d.lieZero → ℂ} (hf : d.IsLieScusp f) :
    d.distribJLie ψ f = d.mGeomLie ψ (d.thetaFLie ψ f) :=
  d.distribJLie_eq_mGeomLie_of_luo ψ hW hV hf

/-! ## 3. Descent from `G` to `𝔤⁰` near `1` (Thesis Prop 12.4.1(i), Prop 12.1.1(iv)) -/

/-- **Descent to the Lie algebra near `1`** (Thesis Prop 12.4.1(i) and Prop 12.1.1(iv)), for triples without a hyperbolic-plane
factor (so `𝔤 = Lie(A_G) ⊕ 𝔤⁰` and `A_G ∩ H = A_{G,H}`).  For a `G(F)`-excellent compact open
`ω ∋ 0` in `𝔤⁰(F)`, `Ω = A_G(F)·exp(ω)` is open, closed, invariant and `A_G(F)`-stable, and for
`f ∈ 𝒞_scusp(A_G\G, χ⁻¹)` supported in `Ω`, `F = (j_G^H)^{1/2} f_ω` (`f_ω(X) = f(e^X)` on `ω`) is
strongly cuspidal on `𝔤⁰` with `J(f) = J^Lie(F)` (BP (3.3.2) on `H`: `𝔥 = Lie(A_{G,H}) ⊕ 𝔥⁰`,
`χ` trivial on `A_{G,H}`) and `m_geom(θ_f) = m^Lie_geom(θ_F)` (`exp` is a measure-preserving
homeomorphism `ω ∩ Γ^Lie(G,H) ≃ exp(ω) ∩ Γ(G,H)`, and `θ_F = (j_G^H)^{1/2}(θ_f)_ω`
near `0`).  Proved from the slices of `TraceFormula/LieDescent.lean`
(`exists_lie_descent_of_slices`; all four are proved). -/
theorem exists_lie_descent (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (χ : CentralCharOn d) :
    ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ Ω →
        ∃ F : ↥d.lieZero → ℂ, d.IsLieScusp F ∧ distribJ d ψ f = d.distribJLie ψ F ∧
          mGeom ψ d (thetaF d f) = d.mGeomLie ψ (d.thetaFLie ψ F) :=
  d.exists_lie_descent_of_slices ψ hW hV χ

/-! ## 4. Triples with a hyperbolic-plane factor -/

/-! ### Helpers for `geomAt_near_of_isHypPlane_V` (namespace `HypVAux`)

The generic lemmas (self-dual and orbit measures of the zero orbit, `ĵ(0,·) = 1`, Haar measure on a
point, local constancy along `x e^X`, the even Clifford algebra of a line or a plane; copies of
lemmas of `Sanity/Witnesses.lean`, which cannot be imported here since `Sanity` imports this file)
are in `TraceFormula/ZeroOrbitAux.lean`.  The part below shows that when `V` is a hyperbolic
plane (`dim W = 1`, `r = 0`) the datum behaves like the toy datum of `toy_geomAt`
(`Sanity/ToyThetaF.lean`): `G = A_G` is
commutative, `H = A_{G,H}`, every element of `G` and `𝔤` is regular semisimple, `𝔤` has no nonzero
nilpotent, `Γ(G,H)` is the single torus `GSpin(W) = F^×`, and `D^G = Δ = 1`. -/

namespace HypVAux

set_option linter.style.haveILetI false

open Module CliffordAlgebra Polynomial
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


section CliffHelpers

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- `algebraMap K C(Q)` is injective (characteristic `≠ 2`: transport to the exterior algebra). -/
theorem algebraMap_cliff_injective {V : Type*} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : Function.Injective (algebraMap K (CliffordAlgebra Q)) := by
  intro a b hab
  have h := congrArg (equivExterior Q) hab
  simp only [equivExterior, changeFormEquiv_apply, changeForm_algebraMap] at h
  exact (ExteriorAlgebra.algebraMap_leftInverse V).injective h

/-- A scalar `x = c` of a Clifford algebra with `x - 1` nilpotent is `1`. -/
theorem eq_one_of_scalar_of_isNilpotent {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {x : CliffordAlgebra Q} (hx : ∃ c, x = algebraMap K _ c)
    (hn : IsNilpotent (x - 1)) : x = 1 := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨n, hn⟩ := hn
  rw [← map_one (algebraMap K (CliffordAlgebra Q)), ← map_sub, ← map_pow,
    ← map_zero (algebraMap K (CliffordAlgebra Q))] at hn
  have := eq_zero_of_pow_eq_zero ((algebraMap_cliff_injective Q) hn)
  rw [sub_eq_zero.mp this, map_one]


/-- A Clifford algebra element which is a unit and a scalar `c` has `c ≠ 0`. -/
theorem scalar_ne_zero_of_unit {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (u : (CliffordAlgebra Q)ˣ) {c : K} (hc : (u : CliffordAlgebra Q) = algebraMap K _ c) :
    c ≠ 0 := by
  rintro rfl
  rw [map_zero] at hc
  have h1 : (1 : CliffordAlgebra Q) = 0 := by
    rw [← u.mul_inv, hc, zero_mul]
  have h2 : algebraMap K (CliffordAlgebra Q) 1 = algebraMap K (CliffordAlgebra Q) 0 := by
    rw [map_one, map_zero]; exact h1
  exact one_ne_zero (algebraMap_cliff_injective Q h2)

/-- A `GSpin` element which is a scalar is in the image of `scalarGSpin`. -/
theorem mem_range_scalarGSpin_of_scalar {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (g : GSpin Q)
    (hg : ∃ c, ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = algebraMap K _ c) :
    g ∈ (scalarGSpin Q).range := by
  obtain ⟨c, hc⟩ := hg
  have hc0 := scalar_ne_zero_of_unit (g : (CliffordAlgebra Q)ˣ) hc
  refine ⟨Units.mk0 c hc0, ?_⟩
  apply Subtype.ext
  apply Units.ext
  rw [hc]
  rfl

/-- For `dim V ≤ 1` the elements of `GSpin(V)` are scalars. -/
theorem exists_eq_scalarGSpin_of_finrank_le_one {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] {Q : QuadraticForm K V} (hQ : IsNondeg Q) (hV : finrank K V ≤ 1)
    (g : GSpin Q) : ∃ t, scalarGSpin Q t = g := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hV with h0 | h1
  · have : Subsingleton V := finrank_zero_iff.1 h0
    obtain ⟨t, ht⟩ := exists_eq_mul_scalarGSpin_of_specP_eq hQ (u := g) (v := 1)
      (LinearEquiv.ext fun _ => Subsingleton.elim _ _)
    exact ⟨t, by rw [ht, one_mul]⟩
  · exact mem_range_scalarGSpin_of_scalar g
      (even_scalar_of_finrank_one h1 (mem_evenOdd_zero_of_mem_GSpin g))

theorem scalarGSpin_range_le_splitCentral {V : Type*} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : (scalarGSpin Q).range ≤ splitCentralGSpin Q := by
  rintro _ ⟨c, rfl⟩
  exact scalarGSpin_mem_splitCentralGSpin Q c

end CliffHelpers

section SS

variable {K : Type*} [NontriviallyNormedField K]


/-- A pair of scalars in a product of algebras is semisimple. -/
theorem isSS_pair_algebraMap {A₁ A₂ : Type*} [Ring A₁] [Algebra K A₁] [Ring A₂] [Algebra K A₂]
    (a b : K) : IsSS K ((algebraMap K A₁ a, algebraMap K A₂ b) : A₁ × A₂) := by
  by_cases hab : a = b
  · subst hab
    refine isSS_of_aeval_eq_zero (p := X - C a) separable_X_sub_C.squarefree ?_
    simp [Prod.algebraMap_apply]
  · have hcop : IsCoprime (X - C a) (X - C b) :=
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
    refine isSS_of_aeval_eq_zero (p := (X - C a) * (X - C b))
      (separable_X_sub_C.mul separable_X_sub_C hcop).squarefree ?_
    simp only [map_mul, map_sub, aeval_X, aeval_C, Prod.algebraMap_apply]
    ext <;> simp


end SS


theorem probHaar_real_univ (Q : Type*) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MeasurableSpace Q] [BorelSpace Q] [CompactSpace Q] : (probHaar Q).real Set.univ = 1 := by
  unfold probHaar
  rw [dite_eq_left_of_eq_true (eq_true ‹_›), measureReal_def]
  have : Measure.haarMeasure (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ :
      TopologicalSpace.PositiveCompacts Q) Set.univ = 1 := Measure.haarMeasure_self
  rw [this, ENNReal.toReal_one]
/-- The restriction of `b` to `𝔤` is nondegenerate (left and right separating), for every GGP
datum (Thesis §2.4): `GGPData.bilin_nondegenerate_lie` plus symmetry. -/
theorem restrictForm_lie_nondegenerate (d : GGPData F) :
    (restrictForm d.lie d.bilin).Nondegenerate := by
  have hL : ∀ X : ↥d.lie, (∀ Y : ↥d.lie, restrictForm d.lie d.bilin X Y = 0) → X = 0 :=
    fun X hX => Subtype.ext (d.bilin_nondegenerate_lie X X.2 fun Y hY => hX ⟨Y, hY⟩)
  refine ⟨hL, fun Y hY => hL Y fun X => ?_⟩
  have := hY X
  simp only [restrictForm, LinearMap.compl₁₂_apply] at this ⊢
  rw [ggp_bilin_symm]; exact this

/-! ### Structure of a GGP datum whose `V` is a hyperbolic plane (`dim W = 1`, `r = 0`) -/


variable {d}

theorem m_r_of_isHypPlane (hV : IsHypPlane d.QV) : d.m = 1 ∧ d.r = 0 := by
  have h := hV.1
  simp only [GGPData.V, Module.finrank_prod, Module.finrank_fin_fun] at h
  omega

theorem finrank_W (hV : IsHypPlane d.QV) : finrank F (Fin d.m → F) = 1 := by
  rw [Module.finrank_fin_fun]; exact (m_r_of_isHypPlane hV).1

theorem gspinW_scalar (hV : IsHypPlane d.QV) (g : GSpin d.QW) :
    ∃ c, ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = algebraMap F _ c := by
  exact even_scalar_of_finrank_one (Q := d.QW) (finrank_W hV) (mem_evenOdd_zero_of_mem_GSpin g)

theorem gspinW_mem_range (hV : IsHypPlane d.QV) (g : GSpin d.QW) :
    g ∈ (scalarGSpin d.QW).range :=
  mem_range_scalarGSpin_of_scalar g (gspinW_scalar hV g)

theorem gspinW_comm (hV : IsHypPlane d.QV) (a b : GSpin d.QW) : a * b = b * a := by
  obtain ⟨c, rfl⟩ := gspinW_mem_range hV a
  exact ((Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QW c)) b).symm

/-- Both components even (true for `G(F)` and for `𝔤`). -/
def IsEvenPair (a : d.ambient) : Prop := a.1 ∈ evenOdd d.QW 0 ∧ a.2 ∈ evenOdd d.QV 0

theorem isEvenPair_G (g : ↥d.G) : IsEvenPair ((g : d.ambientˣ) : d.ambient) :=
  ⟨mem_evenOdd_zero_of_mem_GSpin (d.fst g), mem_evenOdd_zero_of_mem_GSpin (d.snd g)⟩

theorem isEvenPair_lie {X : d.ambient} (hX : X ∈ d.lie) : IsEvenPair X := by
  obtain ⟨h1, h2⟩ := hX
  have a := h1.1
  have b := h2.1
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at a b
  exact ⟨a, b⟩

/-- Even pairs commute when `V` is a hyperbolic plane (`C⁺(W) = F`, `C⁺(V)` commutative). -/
theorem comm_of_isEvenPair (hV : IsHypPlane d.QV) {a b : d.ambient} (ha : IsEvenPair a)
    (hb : IsEvenPair b) : a * b = b * a := by
  obtain ⟨l, hl⟩ := even_scalar_of_finrank_one (Q := d.QW) (finrank_W hV) ha.1
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_mul]
    rw [hl]
    exact Algebra.commutes _ _
  · simp only [Prod.snd_mul]
    exact even_comm_of_finrank_two hV.1 ha.2 hb.2

/-- Even pairs are semisimple when `V` is a hyperbolic plane: `a = (l, α + β ω)` with
`ω² = c ≠ 0`, the sum of a pair of scalars and `β (0, ω)`, `(0, ω)` being a root of the
squarefree `X (X² − c)`. -/
theorem isSS_of_isEvenPair (hV : IsHypPlane d.QV) {a : d.ambient} (ha : IsEvenPair a) :
    IsSS F a := by
  obtain ⟨l, hl⟩ := even_scalar_of_finrank_one (Q := d.QW) (finrank_W hV) ha.1
  obtain ⟨e, he⟩ := exists_orthogonal_basis_fin_two d.QV hV.1
  obtain ⟨α, β, hαβ⟩ := exists_eq_smul_one_add_smul_of_even e he _ ha.2
  set ω : CliffordAlgebra d.QV := ι d.QV (e 0) * ι d.QV (e 1) with hω
  set c : F := -(d.QV (e 0) * d.QV (e 1)) with hc
  have hc0 : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (Q_basis_ne_zero hV.2.1 e he 0)
    (Q_basis_ne_zero hV.2.1 e he 1))
  have hωω : ω * ω = algebraMap F _ c := omega_sq e he
  set u : d.ambient := (algebraMap F _ l, algebraMap F _ α) with hu
  set v : d.ambient := (0, ω) with hv
  have hdec : a = u + β • v := by
    refine Prod.ext ?_ ?_
    · simp [hu, hv, hl]
    · simp only [hu, hv, Prod.snd_add, Prod.smul_snd, hαβ, Algebra.algebraMap_eq_smul_one]
  have hsu : IsSS F u := isSS_pair_algebraMap l α
  have hsv : IsSS F v := by
    refine isSS_of_aeval_eq_zero (p := X * (X ^ 2 - C c)) ?_ ?_
    · have hcop : IsCoprime (X : F[X]) (X ^ 2 - C c) := by
        refine (irreducible_X.coprime_iff_not_dvd).2 ?_
        rw [X_dvd_iff]
        simp [hc0]
      exact (separable_X.mul (separable_X_pow_sub_C c (by norm_num) hc0) hcop).squarefree
    · simp only [map_mul, map_sub, map_pow, aeval_X, aeval_C]
      refine Prod.ext ?_ ?_
      · simp [hv]
      · simp only [hv, Prod.snd_mul, Prod.snd_sub, Prod.algebraMap_apply,
          Prod.snd_zero, pow_two, hωω, sub_self, mul_zero]
  have hcomm : Commute (LinearMap.mulLeft F u) (LinearMap.mulLeft F v) := by
    have huv : u * v = v * u := by
      refine Prod.ext ?_ ?_
      · simp [hu, hv]
      · simp only [hu, hv, Prod.snd_mul]
        exact Algebra.commutes _ _
    refine LinearMap.ext fun z => ?_
    simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, ← mul_assoc, huv]
  have hlin : LinearMap.mulLeft F a = LinearMap.mulLeft F u + β • LinearMap.mulLeft F v := by
    refine LinearMap.ext fun z => ?_
    simp [hdec, add_mul]
  unfold IsSS
  rw [hlin]
  exact Module.End.IsSemisimple.add_of_commute (hcomm.smul_right β) hsu
    (Module.End.IsSemisimple_smul β hsv)

theorem isLieAbelian_of_le (hV : IsHypPlane d.QV) (L : LieSubalgebra F d.ambient)
    (hL : L ≤ d.lie) : IsLieAbelian ↥L :=
  ⟨fun X Y => by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, Ring.lie_def,
      comm_of_isEvenPair hV (isEvenPair_lie (hL X.2)) (isEvenPair_lie (hL Y.2)), sub_self]
    rfl⟩

theorem lieCentralizer_eq (hV : IsHypPlane d.QV) {L : LieSubalgebra F d.ambient} (hL : L ≤ d.lie)
    {x : d.ambient} (hx : IsEvenPair x) : lieCentralizer L x = L := by
  ext X
  rw [mem_lieCentralizer]
  exact ⟨fun h => h.1, fun h => ⟨h, comm_of_isEvenPair hV hx (isEvenPair_lie (hL h))⟩⟩

theorem isRegularSS_of_isEvenPair (hV : IsHypPlane d.QV) {L : LieSubalgebra F d.ambient}
    (hL : L ≤ d.lie) {a : d.ambient} (ha : IsEvenPair a) : IsRegularSS L a :=
  ⟨isSS_of_isEvenPair hV ha, isLieAbelian_of_le hV _ (inf_le_left.trans hL)⟩

theorem regularSet_eq_univ (hV : IsHypPlane d.QV) : regularSet d.G d.lie = Set.univ :=
  Set.eq_univ_of_forall fun g => isRegularSS_of_isEvenPair hV le_rfl (isEvenPair_G g)

theorem eq_zero_of_isNilpotent (hV : IsHypPlane d.QV) {X : d.ambient} (hX : X ∈ d.lie)
    (hn : IsNilpotent X) : X = 0 := by
  have hs := isSS_of_isEvenPair hV (isEvenPair_lie hX)
  have hn' : IsNilpotent (LinearMap.mulLeft F X) := hn.map (Algebra.lmul F d.ambient)
  have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hn' hs
  have := congrArg (fun f => f 1) h0
  simpa using this

theorem N_eq_one (hV : IsHypPlane d.QV) {n : GSpin d.QV} (hn : n ∈ d.N) : n = 1 := by
  have hr := (m_r_of_isHypPlane hV).2
  have hP : specP d.QV n = 1 := d.specP_eq_one_of_mem_N hr hn
  obtain ⟨-, -, -, h3⟩ := hn
  have hk : n ∈ (specP d.QV).ker := hP
  rw [ker_specP d.nondeg_QV] at hk
  obtain ⟨c, hc⟩ := hk
  have h1 : ((n : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) = 1 :=
    eq_one_of_scalar_of_isNilpotent ⟨c, by rw [← hc]; rfl⟩ h3
  exact Subtype.ext (Units.ext h1)

theorem AG_eq_top (hV : IsHypPlane d.QV) : d.AG = ⊤ := by
  classical
  refine eq_top_iff.mpr fun g _ => ?_
  refine ⟨(d.fst g, d.snd g), ⟨?_, ?_⟩, ?_⟩
  · exact scalarGSpin_range_le_splitCentral _ (gspinW_mem_range hV _)
  · unfold splitCentralGSpin
    simp only [hV, ↓reduceIte]
    trivial
  · exact d.G_ext rfl rfl

theorem mem_AGH_of_mem_H (hV : IsHypPlane d.QV) {h : ↥d.G} (hh : h ∈ d.H) : h ∈ d.AGH := by
  have hN : d.nPart h ∈ d.N := hh
  have hn1 : d.nPart h = 1 := N_eq_one hV hN
  obtain ⟨c, hc⟩ := gspinW_mem_range hV (d.fst h)
  refine ⟨c, ?_⟩
  have hsnd : d.snd h = d.incl (d.fst h) := by
    have : (d.incl (d.fst h))⁻¹ * d.snd h = 1 := hn1
    exact (inv_mul_eq_one.mp this).symm
  apply d.G_ext
  · exact hc
  · exact (congrArg d.incl hc).trans hsnd.symm

theorem G_comm (hV : IsHypPlane d.QV) (g h : ↥d.G) : g * h = h * g := by
  apply Subtype.ext
  apply Units.ext
  show ((g : d.ambientˣ) : d.ambient) * h = h * g
  exact comm_of_isEvenPair hV (isEvenPair_G g) (isEvenPair_G h)



/-! ### The two sides of the trace formula when `V` is a hyperbolic plane -/

theorem subsingleton_GmodAG (hV : IsHypPlane d.QV) : Subsingleton d.GmodAG :=
  ⟨fun x y => Quotient.inductionOn₂' x y fun _ _ =>
    QuotientGroup.eq.mpr (by rw [AG_eq_top hV]; trivial)⟩

theorem subsingleton_HmodAGH (hV : IsHypPlane d.QV) : Subsingleton d.HmodAGH :=
  ⟨fun x y => Quotient.inductionOn₂' x y fun a b =>
    QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (mem_AGH_of_mem_H hV (a⁻¹ * b).2))⟩

theorem subsingleton_HGQuot (hV : IsHypPlane d.QV) : Subsingleton d.HGQuot := by
  haveI := subsingleton_GmodAG hV
  exact ⟨fun x y => Quotient.inductionOn₂ x y fun a b => congrArg _ (Subsingleton.elim a b)⟩

/-- A `χ⁻¹`-equivariant function takes the value `f(1)` on `A_{G,H}`. -/
theorem apply_of_mem_AGH (χ : CentralCharOn d) {f : ↥d.G → ℂ} (hf : IsChiEquivariant d χ f)
    {h : ↥d.G} (hh : h ∈ d.AGH) : f h = f 1 := by
  have := hf ⟨h, d.AGH_le_AG hh⟩ 1
  rw [mul_one, χ.trivial_AGH h hh] at this
  simpa using this

/-- `K(f, x) = f(1)` (`H = A_{G,H}`, `G` commutative, `H/A_{G,H}` a point). -/
theorem kernelK_eq (hV : IsHypPlane d.QV) (χ : CentralCharOn d) {f : ↥d.G → ℂ}
    (hf : IsChiEquivariant d χ f) (x : ↥d.G) : kernelK d ψ f x = f 1 := by
  haveI := subsingleton_HmodAGH hV
  have key : ∀ q : d.HmodAGH, kernelIntegrand d ψ f x (Quotient.out q) = f 1 := by
    intro q
    have hh : ((Quotient.out q : ↥d.H) : ↥d.G) ∈ d.AGH := mem_AGH_of_mem_H hV (Quotient.out q).2
    have hc : x⁻¹ * ((Quotient.out q : ↥d.H) : ↥d.G) * x = (Quotient.out q : ↥d.H) := by
      rw [G_comm hV x⁻¹, inv_mul_cancel_right]
    unfold kernelIntegrand
    rw [hc, apply_of_mem_AGH χ hf hh, d.xi_eq_one_of_mem_AGH' ψ.toAddChar _ hh, mul_one]
  unfold kernelK
  simp_rw [key]
  rw [integral_const, haar_real_univ_of_subsingleton, one_smul]

/-- `G(F)/A_G(F)` is a point of mass `dcScaleAG` for `measGmodAG`. -/
theorem measGmodAG_real_univ (hV : IsHypPlane d.QV) :
    d.measGmodAG.real Set.univ = d.dcScaleAG.toReal := by
  haveI := subsingleton_GmodAG hV
  have h1 := haar_real_univ_of_subsingleton (X := d.GmodAG)
  simp only [Measure.real] at h1 ⊢
  rw [GGPData.measGmodAG, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, h1, mul_one]

/-- A Weil measure exists: `dcScaleAG` times `dirac` at the unique point of `H\G/A_G`. -/
theorem exists_weil (hV : IsHypPlane d.QV) : ∃ m, IsWeilMeasure d.toGmodAG
    d.measGmodAG (Measure.haar : Measure d.HmodAGH) m := by
  haveI := subsingleton_GmodAG hV
  haveI := subsingleton_HmodAGH hV
  haveI hq := subsingleton_HGQuot hV
  refine ⟨d.dcScaleAG • Measure.dirac (CosetSpace.mk d.toGmodAG 1), ?_⟩
  intro φ _ _
  have hpt : d.toGmodAG 1 * CosetSpace.out d.toGmodAG (CosetSpace.mk d.toGmodAG 1) = 1 :=
    Subsingleton.elim _ _
  rw [integral_of_subsingleton d.measGmodAG φ 1, measGmodAG_real_univ hV, integral_smul_measure,
    @integral_of_subsingleton _ _ _ hq _ _ _
      (Measure.dirac (CosetSpace.mk d.toGmodAG 1)) _ (CosetSpace.mk d.toGmodAG 1),
    integral_of_subsingleton (Measure.haar : Measure d.HmodAGH) _ 1, hpt]
  simp only [haar_real_univ_of_subsingleton (X := d.HmodAGH), probReal_univ, one_smul]

theorem weilMeasureHG_real_univ (hV : IsHypPlane d.QV) :
    d.weilMeasureHG.real Set.univ = d.dcScaleAG.toReal := by
  haveI := subsingleton_GmodAG hV
  haveI := subsingleton_HmodAGH hV
  have hW := d.weilMeasureHG_spec_of_exists (exists_weil hV)
  have h := hW (fun _ => 1) continuous_const (HasCompactSupport.of_compactSpace _)
  simp only [integral_const, measGmodAG_real_univ hV,
    haar_real_univ_of_subsingleton (X := d.HmodAGH), smul_eq_mul, mul_one] at h
  exact h.symm

/-- **`J(f) = c f(1)`** when `V` is a hyperbolic plane, `c = dcScaleAG` the mass of the point
`G(F)/A_G(F)`. -/
theorem distribJ_eq (hV : IsHypPlane d.QV) (χ : CentralCharOn d) {f : ↥d.G → ℂ}
    (hf : IsChiEquivariant d χ f) : distribJ d ψ f = (d.dcScaleAG.toReal : ℂ) * f 1 := by
  unfold distribJ
  simp_rw [kernelK_eq ψ hV χ hf]
  rw [integral_const, weilMeasureHG_real_univ hV, Complex.real_smul]

theorem isThetaF_self (hV : IsHypPlane d.QV) {f : ↥d.G → ℂ} (hf : Continuous f) :
    IsThetaF d f ((d.dcScaleAG.toReal : ℂ) • f) := by
  haveI := subsingleton_GmodAG hV
  refine ⟨hf.locallyIntegrable.smul _, hf.continuousOn.const_smul _, fun f' _ => ?_⟩
  rw [orbitalPairing, integral_of_subsingleton d.measGmodAG _ 1, measGmodAG_real_univ hV,
    Complex.real_smul, ← integral_const_mul]
  congr 1
  funext g
  rw [G_comm hV _ g, inv_mul_cancel_right, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **`θ_f = c f`** when `V` is a hyperbolic plane (`G` commutative, `G/A_G` a point of mass
`c = dcScaleAG`, `G_reg = G`), for `f ∈ 𝒞_scusp(G, χ⁻¹)`: both represent the orbital pairing of
`f` (`thetaF_spec`, `isThetaF_self`), so they agree on `G_reg(F) = G(F)` (`thetaF_unique`).
Through `thetaF_spec` this uses the axioms about `θ_f`, the Weyl integration formula,
`exists_isMx` and `exists_specialK` (unlike the toy datum, `Sanity/ToyThetaF.lean`, no
special presentation is constructed here). -/
theorem thetaF_eq (hV : IsHypPlane d.QV) (χ : CentralCharOn d) {f : ↥d.G → ℂ}
    (hf : f ∈ ScuspTestFn d χ) : thetaF d f = (d.dcScaleAG.toReal : ℂ) • f := by
  funext g
  exact thetaF_unique d (thetaF_spec d χ hf).1 (isThetaF_self hV hf.1.continuous)
    (by rw [regularSet_eq_univ hV]; trivial)

/-! #### The geometric side -/

theorem torusOf_eq_top (hV : IsHypPlane d.QV) (x : GSpin d.QW) : d.torusOf x = ⊤ := by
  refine eq_top_iff.mpr fun g _ => ⟨?_, ?_⟩
  · exact Subgroup.mem_centralizer_iff.mpr fun h hh => by
      rw [Set.mem_singleton_iff.mp hh]; exact gspinW_comm hV _ _
  · intro w _
    obtain ⟨c, rfl⟩ := gspinW_mem_range hV g
    rw [specP_scalarGSpin_eq_one]
    rfl

theorem subsingleton_torusQuot (hV : IsHypPlane d.QV) (T : Subgroup (GSpin d.QW)) :
    Subsingleton (d.TorusQuot T) :=
  ⟨fun x y => Quotient.inductionOn₂' x y fun _ _ =>
    QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (gspinW_mem_range hV _))⟩

theorem isGammaElt (hV : IsHypPlane d.QV) (x : GSpin d.QW) : d.IsGammaElt x := by
  haveI := subsingleton_torusQuot hV (d.torusOf x)
  refine ⟨?_, fun a _ b _ => gspinW_comm hV a b, Finite.compactSpace⟩
  obtain ⟨c, hc⟩ := gspinW_scalar hV x
  rw [hc]
  exact isSS_of_aeval_eq_zero (p := X - C c) separable_X_sub_C.squarefree (by simp)

/-- The torus `GSpin(W) = F^×`. -/
def gammaTorus (hV : IsHypPlane d.QV) : d.GammaTorus :=
  ⟨⊤, 1, isGammaElt hV 1, torusOf_eq_top hV 1⟩

theorem gammaTorus_val (hV : IsHypPlane d.QV) (T : d.GammaTorus) : T.1 = ⊤ := by
  obtain ⟨x, -, hx⟩ := T.2
  rw [← hx, torusOf_eq_top hV]

theorem subsingleton_gammaClass (hV : IsHypPlane d.QV) : Subsingleton (GammaClass d) :=
  ⟨fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    congrArg _ (Subtype.ext ((gammaTorus_val hV a).trans (gammaTorus_val hV b).symm))⟩

theorem weylCardOf_eq_one (hV : IsHypPlane d.QV) (T : Subgroup (GSpin d.QW)) :
    weylCardOf d T = 1 := by
  unfold weylCardOf
  have : Subsingleton (↥(Subgroup.normalizer (T : Set (GSpin d.QW))) ⧸
      (Subgroup.centralizer (T : Set (GSpin d.QW))).subgroupOf
        (Subgroup.normalizer (T : Set (GSpin d.QW)))) :=
    ⟨fun x y => Quotient.inductionOn₂' x y fun _ _ => QuotientGroup.eq.mpr
      (Subgroup.mem_subgroupOf.mpr (Subgroup.mem_centralizer_iff.mpr fun _ _ =>
        gspinW_comm hV _ _))⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨this, ⟨1⟩⟩

/-- `Δ(t) = 1` (`P(t) = 1` on `W`, so `W''_t = 0`). -/
theorem deltaGGP_eq_one (hV : IsHypPlane d.QV) (t : GSpin d.QW) : deltaGGP d t = 1 := by
  obtain ⟨c, rfl⟩ := gspinW_mem_range hV t
  have hm : movedSub (scalarGSpin d.QW c) = ⊥ := by
    unfold movedSub
    rw [specP_scalarGSpin_eq_one]
    simp
  unfold deltaGGP
  haveI : Subsingleton ↥(movedSub (scalarGSpin d.QW c)) := by
    rw [hm]; infer_instance
  rw [LinearMap.det_eq_one_of_subsingleton, absF_one]

/-- `D^G(g) = 1` (`Ad g` is trivial on `𝔤`). -/
theorem weylDisc_eq_one (hV : IsHypPlane d.QV) (g : ↥d.G) :
    weylDisc d.lie (g : d.ambientˣ) = 1 := by
  have hconj : ∀ X ∈ d.lie, conjAd F (g : d.ambientˣ) X = X := fun X hX => by
    rw [conjAd_apply, comm_of_isEvenPair hV (isEvenPair_G g) (isEvenPair_lie hX), mul_assoc,
      Units.mul_inv, mul_one]
  have hst : ∀ X ∈ d.lie.toSubmodule, conjAd F (g : d.ambientˣ) X ∈ d.lie.toSubmodule :=
    fun X hX => by rw [hconj X hX]; exact hX
  unfold weylDisc
  rw [dite_eq_left_of_eq_true (eq_true hst)]
  have h0 : (conjAd F (g : d.ambientˣ)).toLinearEquiv.toLinearMap.restrict hst = 1 :=
    LinearMap.ext fun v => Subtype.ext (hconj (v : d.ambient) v.2)
  rw [h0, sub_self, LinearMap.charpoly_zero, Polynomial.trailingCoeff,
    Polynomial.natTrailingDegree_X_pow, Polynomial.coeff_X_pow_self, absF_one]

theorem exists_isSelfDual_lie : ∃ μ, IsSelfDual μ (restrictForm d.lie d.bilin) ψ := by
  haveI := t2Space_of_moduleTopology F d.ambient
  exact exists_isSelfDual_of_isInducing d.lie.incl.toLinearMap IsInducing.subtypeVal
    Subtype.val_injective _ (restrictForm_lie_nondegenerate _) ψ

theorem nilOrbit_eq_zero (hV : IsHypPlane d.QV) (Gx : Subgroup d.ambientˣ)
    (L : LieSubalgebra F d.ambient) (hL : L ≤ d.lie) (O : NilOrbit Gx L) :
    O = zeroOrbit Gx L := by
  induction O using Quotient.inductionOn with
  | h X =>
    obtain ⟨X, hXL, hn⟩ := X
    obtain rfl : X = 0 := eq_zero_of_isNilpotent hV (hL hXL) hn
    rfl

theorem mem_nilReg (hV : IsHypPlane d.QV) (Gx : Subgroup d.ambientˣ)
    (L : LieSubalgebra F d.ambient) (hL : L ≤ d.lie) (O : NilOrbit Gx L) : O ∈ NilReg Gx L := by
  refine ⟨(Quotient.out O).2.1, (Quotient.out O).2.2, ?_⟩
  have hc : ∀ X : ↥L, finrank F ↥(lieCentralizer L (X : d.ambient)) = finrank F ↥L :=
    fun X => by rw [lieCentralizer_eq hV hL (isEvenPair_lie (hL X.2))]
  rw [lieCentralizer_eq hV hL (isEvenPair_lie (hL (Quotient.out O).2.1))]
  unfold lieRank
  simp only [hc, ciInf_const]

/-- **The germ of a locally constant `θ`** at `x ∈ G(F)` is `θ(x)`: the only nilpotent orbit of
`𝔤_x = 𝔤` is `0`, it is regular, and `ĵ(0,·) = 1`. -/
theorem germ_eq (hV : IsHypPlane d.QV) {θ : ↥d.G → ℂ} (hθ : IsLocallyConstant θ) (x : ↥d.G)
    (O : NilOrbit (grpCentralizer d.G (x : d.ambientˣ))
      (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) :
    germ d.G d.lie d.bilin ψ θ x O = θ x := by
  have hL : (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) ≤ d.lie := inf_le_left
  haveI : Subsingleton (NilOrbit (grpCentralizer d.G (x : d.ambientˣ))
      (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) :=
    ⟨fun a b => (nilOrbit_eq_zero hV _ _ hL a).trans (nilOrbit_eq_zero hV _ _ hL b).symm⟩
  have hsd : ∃ μ, IsSelfDual μ (restrictForm (lieCentralizer d.lie
      ((x : d.ambientˣ) : d.ambient)) d.bilin) ψ := by
    rw [lieCentralizer_eq hV le_rfl (isEvenPair_G x)]
    exact exists_isSelfDual_lie ψ
  have hsum : ∀ (c : NilOrbit (grpCentralizer d.G (x : d.ambientˣ))
      (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) → ℂ) (X : d.ambient),
      X ∈ (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) →
      ∑ᶠ O', c O' * jHat (grpCentralizer d.G (x : d.ambientˣ))
        (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) d.bilin ψ O' X =
        c (zeroOrbit _ _) := by
    intro c X hX
    rw [finsum_eq_single _ (zeroOrbit _ _) (fun O' hO' => (hO' (Subsingleton.elim _ _)).elim),
      jHat_zeroOrbit_eq_one _ _ _ ψ hsd
        (fun Y => isRegularSS_of_isEvenPair hV hL (isEvenPair_lie (hL Y.2))) hX, mul_one]
  have huniq : ∀ c, HasGermExpansion d.G d.lie d.bilin ψ θ x c → c O = θ x := by
    rintro c ⟨-, ω, hω, hexp⟩
    have h0 := hexp 0 (mem_of_mem_nhds hω) (zero_mem _)
      (isRegularSS_of_isEvenPair hV hL (isEvenPair_lie (hL (zero_mem _)))) x
      (by rw [expA_zero, mul_one])
    rw [hsum c 0 (zero_mem _), ← Subsingleton.elim O (zeroOrbit _ _)] at h0
    exact h0.symm
  obtain ⟨ω, hω, hloc⟩ :=
    exists_nhds_zero_mul_expA (F := F) ((IsLocallyConstant.iff_eventually_eq _).mp hθ x)
  have hex : HasGermExpansion d.G d.lie d.bilin ψ θ x (fun _ => θ x) := by
    refine ⟨Set.toFinite _, ω, hω, fun X hXω hXL _ y hy => ?_⟩
    rw [hsum _ X hXL]
    exact hloc X hXω y hy
  have hE : ∃ c, HasGermExpansion d.G d.lie d.bilin ψ θ x c := ⟨_, hex⟩
  unfold germ
  rw [ite_eq_left_of_eq_true _ _ (eq_true (mem_nilReg hV _ _ hL O)),
    dite_eq_left_of_eq_true (eq_true hE)]
  exact huniq _ hE.choose_spec

/-- **`m_geom(θ) = θ(1)`** for `θ` locally constant and constant on `diag(GSpin(W)) = A_{G,H}`. -/
theorem mGeom_eq (hV : IsHypPlane d.QV) {θ : ↥d.G → ℂ} (hθ : IsLocallyConstant θ)
    (hθ1 : ∀ t : GSpin d.QW, θ (d.diag t) = θ 1) : mGeom ψ d θ = θ 1 := by
  haveI := subsingleton_gammaClass hV
  have hS : ∀ s, mGeomS ψ d θ s = θ 1 := by
    intro s
    unfold mGeomS
    have hsingle := tsum_eq_single (L := SummationFilter.unconditional (GammaClass d))
      (f := fun c : GammaClass d =>
      ((weylCard d c : ℂ))⁻¹ * torusIntegral ψ d θ (Quot.out c).1 s)
      (Quot.mk _ (gammaTorus hV) : GammaClass d) fun c hc => (hc (Subsingleton.elim _ _)).elim
    rw [hsingle, show weylCard d (Quot.mk _ (gammaTorus hV)) = 1 from weylCardOf_eq_one hV _,
      Nat.cast_one, inv_one, one_mul]
    unfold torusIntegral
    have hT : (Quot.out (Quot.mk _ (gammaTorus hV) : GammaClass d)).1 = ⊤ := gammaTorus_val hV _
    letI : MeasurableSpace (d.TorusQuot (Quot.out (Quot.mk _ (gammaTorus hV) : GammaClass d)).1) :=
      borel _
    haveI : BorelSpace (d.TorusQuot (Quot.out (Quot.mk _ (gammaTorus hV) : GammaClass d)).1) :=
      ⟨rfl⟩
    haveI := subsingleton_torusQuot hV (Quot.out (Quot.mk _ (gammaTorus hV) : GammaClass d)).1
    rw [integral_of_subsingleton _ _ 1, probHaar_real_univ, one_smul]
    unfold gammaIntegrand
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨isGammaElt hV _, by rw [torusOf_eq_top hV, hT]⟩),
      weylDisc_eq_one hV, germ_eq ψ hV hθ, deltaGGP_eq_one hV, hθ1, Real.sqrt_one, Real.one_rpow]
    simp
  unfold mGeom
  rw [show mGeomS ψ d θ = fun _ => θ 1 from funext hS]
  exact tendsto_const_nhds.limUnder_eq

theorem apply_diag (hV : IsHypPlane d.QV) (χ : CentralCharOn d) {f : ↥d.G → ℂ}
    (hf : IsChiEquivariant d χ f) (t : GSpin d.QW) : f (d.diag t) = f 1 := by
  obtain ⟨c, hc⟩ := gspinW_mem_range hV t
  exact apply_of_mem_AGH χ hf ⟨c, by rw [← hc]; rfl⟩

/-- **The geometric expansion `J(f) = m_geom(θ_f)` for every `f ∈ 𝒞_scusp`** when `V` is a
hyperbolic plane: `J(f) = c f(1) = m_geom(c f) = m_geom(θ_f)`, `c = dcScaleAG`. -/
theorem geomAt (hV : IsHypPlane d.QV) (χ : CentralCharOn d) :
    ∀ f ∈ ScuspTestFn d χ, distribJ d ψ f = mGeom ψ d (thetaF d f) := by
  intro f hf
  rw [distribJ_eq ψ hV χ hf.2.1, thetaF_eq hV χ hf]
  have h := mGeom_eq ψ hV (θ := (d.dcScaleAG.toReal : ℂ) • f)
    (hf.1.comp fun z => (d.dcScaleAG.toReal : ℂ) * z)
    (fun t => by simp only [Pi.smul_apply, apply_diag hV χ hf.2.1])
  rw [h, Pi.smul_apply, smul_eq_mul]


end HypVAux


/-- **`geomAt_near` when `V` is a hyperbolic plane** (`dim W = 1`, `r = 0`).
Then `GSpin(W) = G_m` and `GSpin(V) ≅ G_m²` are commutative and split, so `A_G = G` and an
`A_G(F)`-stable `Ω ∋ 1` is all of `G(F)`: the statement is the full geometric expansion, which is
elementary here.  `H = A_{G,H}` (`N = 1` since `r = 0`), so `H\G/A_G` and `H/A_{G,H}` are points
and `J(f) = c f(1)`; `G/A_G` is a point of mass `c = dcScaleAG`, so `θ_f = c f`; `Γ(G,H)` is the
class of `1` (the only torus of `GSpin(W)` is the scalars) and `𝔤 = 𝔤_1` is abelian, so
`m_geom(θ_f) = c_{θ_f,0}(1) = c f(1)`
(`ĵ(0,·) = 1`).  This is the computation `toy_geomAt` (`Sanity/ToyThetaF.lean`)
for `dim W = 0`, `dim V = 1`, to be repeated for `dim W = 1`, `dim V = 2`.  The cited
Lie-algebra theorems are not used (and do not apply: `J^Lie` of Luo diverges here).
Status: proved, with `Ω = G(F)` (`HypVAux.geomAt`), from `exists_isSelfDual` (a self-dual
measure on `𝔤`, for `ĵ(0,·) = 1`) and `θ_f = c f` (`HypVAux.thetaF_eq`).  The latter is proved by
uniqueness of the function representing the orbital pairing, so it uses `thetaF_spec`, hence the
axioms about Beuzart-Plessis' `θ_f` (`Literature/BPThetaF.lean`), the Weyl integration formula,
`exists_isMx` and `exists_specialK`.  A direct computation from the formula would need a
special `GoodK` at this datum (`V` a hyperbolic plane), which is not constructed here. -/
theorem geomAt_near_of_isHypPlane_V (hV : IsHypPlane d.QV) (χ : CentralCharOn d) :
    ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ Ω →
        distribJ d ψ f = mGeom ψ d (thetaF d f) :=
  ⟨Set.univ, isInvariantClopen_univ d, trivial, fun f hf _ => HypVAux.geomAt ψ hV χ f hf⟩

/-- **`geomAt_near` when `W` is a hyperbolic plane** (`dim V = 2r + 3`).  Then
`A_Ḡ = SO(W) ≅ G_m` is a nontrivial split central torus of `Ḡ = SO(W) × SO(V)`, and Luo's
`J^Lie` on `H̄\Ḡ` is `0` or divergent.  The Lie-algebra step is instead run for the single group
`SO(V)` with the quasi-character `θ` on `so(W)`: Waldspurger 2010 Thm 7.9
(`waldspurger2010_thm_7_9`), whose space `U(F)SO(W)(F)\SO(V)(F)` is `H(F)\G(F)/A_G(F)` through
`(t, g) ↦ t⁻¹ g`.  Status: proved (`geomAt_near_hypW`, `TraceFormula/LieHypWDescent.lean`) from
that axiom, `Igeom_of_isHypPlane` (Waldspurger's geometric side for `W` a plane), the theorem
`exists_hypW_descent` (descent and dictionary) and `kappa_spec` (`κ_N → 1`). -/
theorem geomAt_near_of_isHypPlane_W (h : HYP ψ d) (hW : IsHypPlane d.QW) (χ : CentralCharOn d) :
    ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ Ω →
        distribJ d ψ f = mGeom ψ d (thetaF d f) :=
  d.geomAt_near_hypW ψ hW χ

/-! ## Interface statement -/

/-- **The geometric expansion near `A_G(F)`** (Thesis Prop 12.4.1 and Thm 12.2.2).
Assume (HYP).  For every central character `χ` there is an invariant clopen `Ω ∋ 1`
(`A_G(F)·exp(ω)` for a `G(F)`-excellent compact open `ω ∋ 0` in `𝔤(F)`) such that
`J(f) = m_geom(θ_f)` for every `f ∈ ScuspTestFn d χ` supported in `Ω`.

Derivation: for `f` supported in `Ω`, `J(f) = J^Lie((j_G^H)^{1/2} f_ω)` (Prop 12.4.1(i)), and
`J^Lie = J^Lie_geom` on `𝔤⁰` (Thm 12.2.2, from Luo Thm 7.3.3 for `SO(W) × SO(V)`), and `J^Lie_geom` corresponds to `m_geom` near `1`
(Prop 12.1.1(iii)).  Status: proved, by cases: `V` a hyperbolic plane
(`geomAt_near_of_isHypPlane_V`), `W` a hyperbolic plane (`geomAt_near_of_isHypPlane_W`), otherwise
`exists_lie_descent` and `distribJLie_eq_mGeomLie` (Luo Thm 7.3.3, transported to `𝔤⁰`). -/
theorem geomAt_near (h : HYP ψ d) (χ : CentralCharOn d) :
    ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ Ω →
        distribJ d ψ f = mGeom ψ d (thetaF d f) := by
  by_cases hV : IsHypPlane d.QV
  · exact geomAt_near_of_isHypPlane_V ψ d hV χ
  by_cases hW : IsHypPlane d.QW
  · exact geomAt_near_of_isHypPlane_W ψ d h hW χ
  obtain ⟨Ω, hΩ, h1, hdesc⟩ := exists_lie_descent ψ d hW hV χ
  refine ⟨Ω, hΩ, h1, fun f hf hs => ?_⟩
  obtain ⟨F', hF', hJ, hm⟩ := hdesc f hf hs
  rw [hJ, hm]
  exact distribJLie_eq_mGeomLie ψ d h hW hV hF'

end GSpinGGP
