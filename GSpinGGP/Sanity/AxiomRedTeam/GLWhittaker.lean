/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.GLWhittaker
import GSpinGGP.Foundations.CosetSpaceTranslate
import GSpinGGP.Foundations.DenseSmoothVectors
import GSpinGGP.Foundations.ModularCharacter
import GSpinGGP.Foundations.UnitriangularHaar
import GSpinGGP.Foundations.VanDantzig
import GSpinGGP.Foundations.WeilQuotient
import GSpinGGP.Sanity.AxiomRedTeam.Common
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular

/-!
# Red-team checks: Whittaker and Kirillov models of tempered representations of `GL_k`

Checks of the four axioms of `Literature/GLWhittaker.lean`.

* **(V) `GL_1(F)`, every `p`-adic `F` and every continuous unitary character `χ`.**  `χ` is tempered
  (`isTempered_charRep_gl1`, by Følner sets), nonzero Whittaker functionals exist
  (`check_gl1_line`), and the conclusions of the four axioms are proved without them:
  `check_gl1_line`, `check_gl1_bound`, `check_gl1_inner`, `check_gl1_kirillov`.  The residue
  characteristic, `ψ`, the Haar measure `μU` and the Weil measure `m` are arbitrary.
* **(V) `φ ≠ 0` is needed** in the axioms on the inner product and on the Kirillov model: for
  `φ = 0` the conclusions fail on `GL_1(F)` (`gl1_inner_zero_false`, `gl1_kirillov_zero_false`).
* **(V) `IsTempered` is needed**: the trivial representation of `GL_2(F)` is irreducible, unitary
  and has no nonzero Whittaker functional (`gl2_trivialRep_multiplicity`); with the axiom, it is not
  tempered (`gl2_trivialRep_not_isTempered`), as it should be, `GL_2(F)` not being amenable.
* **(C) Two axioms together**: by the axiom on the inner product, the Kirillov map
  `e ↦ (g ↦ φ(μ(diag(g,1))e))` is injective (`eq_zero_of_whittakerFn_eq_zero`), so the vector that
  the axiom on the Kirillov model provides is unique (`existsUnique_kirillov`), as in the printed
  results over `ℝ` and `ℂ`; for `f = 0` it is `0`.

Not covered in Lean: an infinite-dimensional tempered representation of `GL_k(F)`, `k ≥ 2`.  Checked
by hand for an unramified principal series of `GL_2(F)`: the spherical Whittaker function is
`|a|^{1/2}` times a polynomial in `val a`, and `0` for `|a|` large, as the bound says.
-/

noncomputable section

open MeasureTheory TauCeti Matrix GSpinGGP.Sanity
open scoped ComplexConjugate InnerProductSpace

namespace GSpinGGP.AxiomRedTeam

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## `GL_1(F)` -/

section GL1

local instance : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))

instance subsingleton_unitriangular_one :
    Subsingleton ↥(upperUnitriangularGroup (Fin (0 + 1)) F) := by
  refine ⟨fun u v => Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))⟩
  rw [Subsingleton.elim i j, u.property.2, v.property.2]

omit [PAdicField F] in
theorem gl1_comm (a b : GL (Fin (0 + 1)) F) : a * b = b * a :=
  Units.ext (Matrix.ext fun i j => by
    simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm])

variable (χ : GL (Fin (0 + 1)) F →ₜ* Circle)

/-- The value in `ℂ` of a smooth vector of `χ`. -/
private abbrev val (e : ↥(smoothVectors (charRep χ))) : ℂ := (e : (charRep χ).H)

private theorem smoothAction_charRep (g : GL (Fin (0 + 1)) F)
    (e : ↥(smoothVectors (charRep χ))) : smoothAction (charRep χ) g e = (χ g : ℂ) • e :=
  Subtype.ext (charRep_ρ_apply χ g _)

private theorem whittakerFn_charRep (φ : Module.Dual ℂ ↥(smoothVectors (charRep χ)))
    (e : ↥(smoothVectors (charRep χ))) (g : GL (Fin (0 + 1)) F) :
    whittakerFn φ e g = (χ g : ℂ) * φ e := by
  rw [whittakerFn, smoothAction_charRep, map_smul, smul_eq_mul]

/-- `χ` has a nonzero smooth vector (smooth vectors are dense). -/
theorem exists_smoothVector_charRep : ∃ e : ↥(smoothVectors (charRep χ)), val χ e = 1 := by
  have : TotallyDisconnectedSpace (GL (Fin (0 + 1)) F) :=
    units_totallyDisconnectedSpace F (Matrix (Fin (0 + 1)) (Fin (0 + 1)) F)
  have hd := dense_smoothVectors_of_compactOpen exists_compactOpenSubgroup_subset (charRep χ)
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ smoothVectors (charRep χ), v ≠ 0 := by
    by_contra! h
    have hbot : smoothVectors (charRep χ) = ⊥ := (Submodule.eq_bot_iff _).2 h
    rw [hbot, Submodule.bot_coe, dense_iff_closure_eq, closure_singleton] at hd
    have h1 : (1 : ℂ) ∈ ({0} : Set ℂ) := hd ▸ Set.mem_univ _
    exact one_ne_zero h1
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = v := ⟨v, rfl⟩
  have hz0 : z ≠ 0 := fun h => hv0 (hz.symm.trans h)
  refine ⟨z⁻¹ • ⟨v, hv⟩, ?_⟩
  change z⁻¹ • v = (1 : ℂ)
  rw [← hz]
  exact inv_mul_cancel₀ hz0

private theorem apply_eq (φ : Module.Dual ℂ ↥(smoothVectors (charRep χ)))
    {e₁ : ↥(smoothVectors (charRep χ))} (h₁ : val χ e₁ = 1)
    (e : ↥(smoothVectors (charRep χ))) : φ e = val χ e * φ e₁ := by
  have : e = val χ e • e₁ := Subtype.ext (by
    change val χ e = val χ e * val χ e₁
    rw [h₁, mul_one])
  conv_lhs => rw [this, map_smul, smul_eq_mul]

/-- **The conclusion of `waldspurger2010_whittaker_line` for `GL_1(F)`.** -/
theorem check_gl1_line (ψ : NontrivialAddChar F) :
    multiplicity (charRep χ) (upperUnitriangularGroup (Fin (0 + 1)) F)
      (fun u => (glWhittakerChar ψ 0 u : ℂ)) = 1 := by
  obtain ⟨e₁, h₁⟩ := exists_smoothVector_charRep χ
  have htop : whittakerForms ψ (charRep χ) = ⊤ := eq_top_iff.2 fun φ _ u v => by
    rw [Subsingleton.elim u 1]
    simp
  have hV : Module.finrank ℂ ↥(smoothVectors (charRep χ)) = 1 := by
    refine finrank_eq_one e₁ (fun h => ?_) fun e => ⟨val χ e, Subtype.ext ?_⟩
    · rw [h] at h₁
      exact zero_ne_one (α := ℂ) h₁
    · change val χ e * val χ e₁ = val χ e
      rw [h₁, mul_one]
  have : Module.Finite ℂ ↥(smoothVectors (charRep χ)) :=
    Module.finite_of_finrank_pos (by omega)
  change Cardinal.toENat (Module.rank ℂ ↥(whittakerForms ψ (charRep χ))) = 1
  rw [htop, rank_top, ← Module.finrank_eq_rank, Subspace.dual_finrank_eq, hV]
  simp

/-- **The conclusion of `waldspurger2010_lemme_3_7_i` for `GL_1(F)`**, with `R = 0`. -/
theorem check_gl1_bound (φ : Module.Dual ℂ ↥(smoothVectors (charRep χ))) :
    ∃ R : ℕ, ∀ e : ↥(smoothVectors (charRep χ)), ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ a : Fin (0 + 1) → Fˣ, ‖whittakerFn φ e (GeneralLinearGroup.diagonal a)‖ ≤
        (if ∀ i : Fin 0, absF (a i.castSucc : F) ≤ c * absF (a i.succ : F) then 1 else 0) * C *
          √(diagModulus a) * diagLogNorm a ^ R := by
  refine ⟨0, fun e => ⟨1, ‖φ e‖, one_pos, norm_nonneg _, fun a => ?_⟩⟩
  have hδ : diagModulus a = 1 := Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj =>
    absurd (Subsingleton.elim i j) (Finset.mem_Ioi.1 hj).ne
  rw [ite_eq_left (fun i => i.elim0), hδ, whittakerFn_charRep, norm_mul, Circle.norm_coe]
  simp

omit [PAdicField F] in
private theorem leftCornerGL_eq_one (g : GL (Fin 0) F) : leftCornerGL g 0 = 1 := by
  rw [Subsingleton.elim g 1, leftCornerGL_one_zero]

/-- **The conclusion of `waldspurger2010_lemme_3_7_ii_top` for `GL_1(F)`**: `U_0\GL_0` is a point,
of finite positive mass `m₀` for every Weil measure, and `C = m₀ |φ(1)|²`. -/
theorem check_gl1_inner [MeasurableSpace (GL (Fin 0) F)] [BorelSpace (GL (Fin 0) F)]
    {φ : Module.Dual ℂ ↥(smoothVectors (charRep χ))} (hφ0 : φ ≠ 0)
    (μU : Measure ↥(upperUnitriangularGroup (Fin 0) F)) [μU.IsHaarMeasure] [μU.IsMulRightInvariant]
    {m : Measure (CosetSpace (upperUnitriangularGroup (Fin 0) F).subtype)}
    (hm : IsWeilMeasure (upperUnitriangularGroup (Fin 0) F).subtype Measure.haar μU m) :
    ∃ C : ℝ, 0 < C ∧ ∀ e e' : ↥(smoothVectors (charRep χ)),
      Integrable (fun q => whittakerFn φ e (leftCornerGL (CosetSpace.out _ q) 0) *
        conj (whittakerFn φ e' (leftCornerGL (CosetSpace.out _ q) 0))) m ∧
      ∫ q, whittakerFn φ e (leftCornerGL (CosetSpace.out _ q) 0) *
        conj (whittakerFn φ e' (leftCornerGL (CosetSpace.out _ q) 0)) ∂m =
          C * ⟪(e' : (charRep χ).H), (e : (charRep χ).H)⟫_ℂ := by
  obtain ⟨e₁, h₁⟩ := exists_smoothVector_charRep χ
  have hemb : Topology.IsClosedEmbedding (upperUnitriangularGroup (Fin 0) F).subtype :=
    (isClosed_upperUnitriangularGroup _ _).isClosedEmbedding_subtypeVal
  have hK := hm.isFiniteMeasureOnCompacts hemb.continuous hemb
  have : Subsingleton (CosetSpace (upperUnitriangularGroup (Fin 0) F).subtype) :=
    ⟨fun p q => by
      rw [← CosetSpace.mk_out _ p, ← CosetSpace.mk_out _ q,
        Subsingleton.elim (CosetSpace.out _ p) (CosetSpace.out _ q)]⟩
  have hfin : IsFiniteMeasure m := ⟨(Set.subsingleton_univ.isCompact).measure_lt_top⟩
  have hφ1 : φ e₁ ≠ 0 := fun h => hφ0 (LinearMap.ext fun e => by
    rw [apply_eq χ φ h₁, h, mul_zero, LinearMap.zero_apply])
  have hpos : 0 < m.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hm.ne_zero) (measure_ne_top _ _)
  refine ⟨m.real Set.univ * ‖φ e₁‖ ^ 2, by positivity, fun e e' => ?_⟩
  simp only [leftCornerGL_eq_one, whittakerFn_charRep, map_one, Circle.coe_one, one_mul]
  refine ⟨integrable_const _, ?_⟩
  have hin : ⟪(e' : (charRep χ).H), (e : (charRep χ).H)⟫_ℂ = val χ e * conj (val χ e') :=
    RCLike.inner_apply (𝕜 := ℂ) _ _
  rw [integral_const, hin, apply_eq χ φ h₁ e, apply_eq χ φ h₁ e', map_mul, Complex.real_smul]
  push_cast
  rw [← Complex.mul_conj']
  ring

/-- **The conclusion of `waldspurger2010_kirillov` for `GL_1(F)`**: `φ` is onto `ℂ`, the functions
on the point `GL_0(F)`. -/
theorem check_gl1_kirillov {φ : Module.Dual ℂ ↥(smoothVectors (charRep χ))} (hφ0 : φ ≠ 0)
    (f : GL (Fin 0) F → ℂ) :
    ∃ e : ↥(smoothVectors (charRep χ)), ∀ g, whittakerFn φ e (leftCornerGL g 0) = f g := by
  obtain ⟨e, he⟩ := LinearMap.surjective hφ0 (f 1)
  refine ⟨e, fun g => ?_⟩
  rw [leftCornerGL_eq_one, whittakerFn_charRep, he, Subsingleton.elim g 1]
  simp

/-- The conclusion on the inner product fails for `φ = 0`. -/
theorem gl1_inner_zero_false [MeasurableSpace (GL (Fin 0) F)]
    (m : Measure (CosetSpace (upperUnitriangularGroup (Fin 0) F).subtype)) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ e e' : ↥(smoothVectors (charRep χ)),
      ∫ q, whittakerFn 0 e (leftCornerGL (CosetSpace.out _ q) 0) *
        conj (whittakerFn 0 e' (leftCornerGL (CosetSpace.out _ q) 0)) ∂m =
          C * ⟪(e' : (charRep χ).H), (e : (charRep χ).H)⟫_ℂ := by
  rintro ⟨C, hC, h⟩
  obtain ⟨e₁, h₁⟩ := exists_smoothVector_charRep χ
  have h2 := h e₁ e₁
  have hin : ⟪(e₁ : (charRep χ).H), (e₁ : (charRep χ).H)⟫_ℂ = 1 := by
    change ⟪val χ e₁, val χ e₁⟫_ℂ = 1
    rw [h₁]
    simp
  rw [hin] at h2
  simp only [whittakerFn, LinearMap.zero_apply, zero_mul, integral_zero, mul_one] at h2
  exact hC.ne' (by exact_mod_cast h2.symm)

/-- The conclusion on the Kirillov model fails for `φ = 0`, `f = 1`. -/
theorem gl1_kirillov_zero_false :
    ¬ ∃ e : ↥(smoothVectors (charRep χ)), ∀ g : GL (Fin 0) F,
      whittakerFn 0 e (leftCornerGL g 0) = 1 := by
  rintro ⟨e, h⟩
  exact zero_ne_one (h 1)

variable [MeasurableSpace (GL (Fin (0 + 1)) F)] [BorelSpace (GL (Fin (0 + 1)) F)]

/-- Every continuous unitary character of `GL_1(F)` is tempered. -/
theorem isTempered_charRep_gl1 : IsTempered (charRep χ) := by
  refine ⟨charRep_isIrreducible χ, WeaklyContainedIn.twist_leftRegular ?_ χ⟩
  apply weaklyContainedIn_leftRegular_of_foelner (trivialRep _) (trivialRep_ρ_apply _)
  let : CommGroup (GL (Fin (0 + 1)) F) :=
    { (inferInstance : Group (GL (Fin (0 + 1)) F)) with mul_comm := gl1_comm }
  exact foelner_of_compactOpenSubgroup
    (Sanity.latticeStab F (A := Matrix (Fin (0 + 1)) (Fin (0 + 1)) F))
    (Sanity.isCompact_latticeStab F) (Sanity.isOpen_latticeStab F)

end GL1

/-! ## The trivial representation of `GL_2(F)` -/

section GL2

/-- **The trivial representation of `GL_2(F)` has no nonzero Whittaker functional**: temperedness
cannot be weakened to irreducibility in `waldspurger2010_whittaker_line`. -/
theorem gl2_trivialRep_multiplicity (ψ : NontrivialAddChar F) :
    multiplicity (trivialRep (GL (Fin (1 + 1)) F)) (upperUnitriangularGroup (Fin (1 + 1)) F)
      (fun u => (glWhittakerChar ψ 1 u : ℂ)) = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : F, ψ.toAddChar x ≠ 1 := by
    by_contra! h
    exact ψ.ne_one (DFunLike.ext _ _ h)
  have hbot : whittakerForms ψ (trivialRep (GL (Fin (1 + 1)) F)) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun φ hφ => LinearMap.ext fun e => ?_
    have h01 : (0 : Fin (1 + 1)) < 1 := Fin.zero_lt_one
    have he : ∀ g, smoothAction (trivialRep (GL (Fin (1 + 1)) F)) g e = e := fun g =>
      Subtype.ext (trivialRep_ρ_apply (GL (Fin (1 + 1)) F) g e)
    have hval : glWhittakerChar ψ 1 (UpperUnitriangularGroup.transvection h01 x) =
        ψ.toAddChar x :=
      (UpperUnitriangularGroup.adjacentChar_transvection ψ.toAddChar (fun _ => 1) 0 x).trans
        (by rw [one_mul])
    have h : φ e = (glWhittakerChar ψ 1 (UpperUnitriangularGroup.transvection h01 x) : ℂ) * φ e :=
      (congrArg φ (he _)).symm.trans (hφ (UpperUnitriangularGroup.transvection h01 x) e)
    rw [hval] at h
    by_contra h0
    exact hx (Circle.ext (mul_right_cancel₀ h0 (by rw [← h, Circle.coe_one, one_mul])))
  change Cardinal.toENat (Module.rank ℂ ↥(whittakerForms ψ (trivialRep _))) = 0
  rw [hbot]
  simp

/-- Hence, by the axiom, the trivial representation of `GL_2(F)` is not tempered. -/
theorem gl2_trivialRep_not_isTempered (ψ : NontrivialAddChar F)
    [MeasurableSpace (GL (Fin (1 + 1)) F)] [BorelSpace (GL (Fin (1 + 1)) F)] :
    ¬ IsTempered (trivialRep (GL (Fin (1 + 1)) F)) := fun h =>
  zero_ne_one ((gl2_trivialRep_multiplicity ψ).symm.trans (waldspurger2010_whittaker_line ψ h))

end GL2

/-! ## Two axioms together -/

section Kirillov

variable (ψ : NontrivialAddChar F) {n : ℕ}
  [MeasurableSpace (GL (Fin (n + 1)) F)] [BorelSpace (GL (Fin (n + 1)) F)]
  [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : UnitaryRep (GL (Fin (n + 1)) F)}

/-- The Kirillov map is injective, by the axiom on the inner product. -/
theorem eq_zero_of_whittakerFn_eq_zero (hμ : IsTempered μ)
    {φ : Module.Dual ℂ ↥(smoothVectors μ)} (hφ : φ ∈ whittakerForms ψ μ) (hφ0 : φ ≠ 0)
    (μU : Measure ↥(upperUnitriangularGroup (Fin n) F)) [μU.IsHaarMeasure] [μU.IsMulRightInvariant]
    {e : ↥(smoothVectors μ)} (he : ∀ g : GL (Fin n) F, whittakerFn φ e (leftCornerGL g 0) = 0) :
    e = 0 := by
  have hemb : Topology.IsClosedEmbedding (upperUnitriangularGroup (Fin n) F).subtype :=
    (isClosed_upperUnitriangularGroup _ _).isClosedEmbedding_subtypeVal
  have := Measure.isMulRightInvariant_haar_GL (K := F) (ι := Fin n)
  have := hemb.locallyCompactSpace
  have := secondCountableTopology_GL F (Fin n)
  have := hemb.isEmbedding.secondCountableTopology
  obtain ⟨m, hm, -⟩ := weil_quotient (upperUnitriangularGroup (Fin n) F).subtype hemb.continuous
    hemb Measure.haar μU
  obtain ⟨C, hC, h⟩ := waldspurger2010_lemme_3_7_ii_top ψ hμ hφ hφ0 μU hm
  have h2 := (h e e).2
  simp only [he, zero_mul, integral_zero] at h2
  have h3 := (mul_eq_zero.1 h2.symm).resolve_left (by exact_mod_cast hC.ne')
  exact Subtype.ext (inner_self_eq_zero.1 h3)

/-- **Uniqueness in the Kirillov model**: the vector of `waldspurger2010_kirillov` is unique. -/
theorem existsUnique_kirillov (hμ : IsTempered μ)
    {φ : Module.Dual ℂ ↥(smoothVectors μ)} (hφ : φ ∈ whittakerForms ψ μ) (hφ0 : φ ≠ 0)
    (μU : Measure ↥(upperUnitriangularGroup (Fin n) F)) [μU.IsHaarMeasure] [μU.IsMulRightInvariant]
    {f : GL (Fin n) F → ℂ} (hf : IsLocallyConstant f)
    (hfU : ∀ (u : GL (Fin n) F) (hu : leftCornerGL u 0 ∈ upperUnitriangularGroup (Fin (n + 1)) F)
      (g : GL (Fin n) F), f (u * g) = (glWhittakerChar ψ n ⟨_, hu⟩ : ℂ) * f g)
    (hfc : ∃ Ω : Set (GL (Fin n) F), IsCompact Ω ∧ ∀ g, f g ≠ 0 →
      ∃ u ∈ upperUnitriangularGroup (Fin n) F, ∃ k ∈ Ω, g = u * k) :
    ∃! e : ↥(smoothVectors μ), ∀ g, whittakerFn φ e (leftCornerGL g 0) = f g := by
  obtain ⟨e, he⟩ := waldspurger2010_kirillov ψ hμ hφ hφ0 hf hfU hfc
  refine ⟨e, he, fun e' he' => sub_eq_zero.1 ?_⟩
  refine eq_zero_of_whittakerFn_eq_zero ψ hμ hφ hφ0 μU fun g => ?_
  have h1 := he g
  have h2 := he' g
  simp only [whittakerFn, map_sub] at h1 h2 ⊢
  rw [h1, h2, sub_self]

end Kirillov

end GSpinGGP.AxiomRedTeam
