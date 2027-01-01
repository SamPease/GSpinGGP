/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ModularCharacter
import GSpinGGP.Foundations.TrivialRepresentation
import GSpinGGP.Foundations.UnitriangularHaar
import GSpinGGP.HarmonicAnalysis.GLParabolic
import GSpinGGP.HarmonicAnalysis.UnitaryIndRegular

/-!
# `GL_k(F)` has an irreducible tempered representation

For an Iwasawa decomposition `G = P K`, the `K`-fixed vectors of the representation `i_P^G(1)`
induced from the trivial character form a line, spanned by the section `δ_P^{1/2}(p(g))`.  So
`i_P^G(1)` contains an irreducible representation (`exists_isIrreducible_unitaryInd_trivialRep`).

* `isTempered_trivialRep_diagonal`: the trivial representation of the diagonal torus of `GL_k(F)` is
  tempered;
* `exists_isTempered_gl`: `GL_k(F)` has an irreducible tempered representation, for `F`
  non-archimedean: one contained in `i_B^G(1)`, `B` the upper triangular subgroup.

The first statement is for every locally compact group.  Over `ℝ` and `ℂ` the others hold by the
same argument, with `K = O(k)` or `U(k)`, since the upper triangular subgroup is amenable.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix

open scoped InnerProductSpace

namespace GSpinGGP

section Spherical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [(haar : Measure G).IsMulRightInvariant] (J : IwasawaDecomp G)

/-- The trivial representation of `P`. -/
private abbrev oneP {G : Type} [Group G] [TopologicalSpace G] (J : IwasawaDecomp G) :
    UnitaryRep ↥J.P :=
  trivialRep ↥J.P

/-- The section `g ↦ δ_P^{1/2}(p(g))` of `i_P^G(1)`, equal to `1` on `K`. -/
private def sphericalPre : UnitaryInd.Pre J (oneP J) :=
  UnitaryInd.mkPre J _ (fun g => ((√(J.rho g) : ℝ) : ℂ)) ⟨fun p g => by
      change ((√(J.rho (p * g)) : ℝ) : ℂ) = ((√(J.delta p) : ℝ) : ℂ) * ((√(J.rho g) : ℝ) : ℂ)
      rw [J.rho_mul_left, Real.sqrt_mul (J.delta_pos p).le, Complex.ofReal_mul],
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp J.continuous_rho)⟩

/-- The average over `K` of the translates of a section `f` of `i_P^G(1)` is a multiple of the
spherical section. -/
private theorem integral_rho_coe (f : UnitaryInd.Pre J (oneP J)) :
    ∃ c : ℂ, ∫ k : ↥J.K, UnitaryInd.rho J (oneP J) k (f : UnitaryInd.Hil J (oneP J)) ∂haar =
      c • (sphericalPre J : UnitaryInd.Hil J (oneP J)) := by
  have hc : Continuous fun k : ↥J.K =>
      UnitaryInd.rho J (oneP J) k (f : UnitaryInd.Hil J (oneP J)) :=
    (UnitaryInd.continuous_rho_coe J _ f).comp continuous_subtypeVal
  have hint := hc.integrable_of_hasCompactSupport (μ := haar) (.of_compactSpace _)
  let F : G → ℂ := UnitaryInd.toFun J _ f
  have hF : Continuous F := UnitaryInd.continuous_toFun J _ f
  refine ⟨∫ k : ↥J.K, F k ∂haar, ext_inner_left ℂ fun x => ?_⟩
  rw [← integral_inner hint, inner_smul_right]
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    have h : ∀ x : UnitaryInd.Hil J (oneP J),
        ∫ k : ↥J.K, ⟪x, UnitaryInd.rho J (oneP J) k (f : UnitaryInd.Hil J (oneP J))⟫_ℂ ∂haar =
          ⟪x, ∫ k : ↥J.K, UnitaryInd.rho J (oneP J) k (f : UnitaryInd.Hil J (oneP J)) ∂haar⟫_ℂ :=
      fun x => integral_inner hint x
    simp only [h]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih g =>
    let G' : G → ℂ := UnitaryInd.toFun J _ g
    have hG : Continuous G' := UnitaryInd.continuous_toFun J _ g
    have h1 : ∀ k : ↥J.K, ⟪(g : UnitaryInd.Hil J (oneP J)),
        UnitaryInd.rho J (oneP J) k (f : UnitaryInd.Hil J (oneP J))⟫_ℂ =
        ∫ k' : ↥J.K, F (k' * k) * star (G' k') ∂haar := fun k => by
      rw [UnitaryInd.rho_coe]
      exact UniformSpace.Completion.inner_coe _ _
    have h2 : ⟪(g : UnitaryInd.Hil J (oneP J)), (sphericalPre J : UnitaryInd.Hil J (oneP J))⟫_ℂ =
        ∫ k' : ↥J.K, star (G' k') ∂haar := by
      refine (UniformSpace.Completion.inner_coe _ _).trans
        (integral_congr_ae (.of_forall fun k => ?_))
      change ((√(J.rho k) : ℝ) : ℂ) * star (G' k) = star (G' k)
      rw [J.rho_eq_one_of_mem k.property, Real.sqrt_one, Complex.ofReal_one, one_mul]
    simp only [h1]
    rw [h2, integral_integral_swap, ← integral_const_mul]
    · refine integral_congr_ae (.of_forall fun k' => ?_)
      change ∫ k : ↥J.K, F (k' * k) * star (G' k') ∂haar = _
      rw [integral_mul_const]
      exact congrArg (· * _) (integral_mul_left_eq_self (μ := (haar : Measure ↥J.K))
        (fun k => F k) k')
    · refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
      change Continuous fun p : ↥J.K × ↥J.K => F (p.2 * p.1) * star (G' p.2)
      fun_prop

/-- A `K`-fixed vector of `i_P^G(1)` orthogonal to the spherical section is zero. -/
private theorem eq_zero_of_mem_fixedSpace {v : UnitaryInd.Hil J (oneP J)}
    (hv : v ∈ fixedSpace (unitaryInd J (oneP J)) J.K)
    (h0 : ⟪v, (sphericalPre J : UnitaryInd.Hil J (oneP J))⟫_ℂ = 0) : v = 0 := by
  have h : ∀ f : UnitaryInd.Pre J (oneP J), ⟪v, (f : UnitaryInd.Hil J (oneP J))⟫_ℂ = 0 := by
    intro f
    obtain ⟨c, hc⟩ := integral_rho_coe J f
    have hcont : Continuous fun k : ↥J.K =>
        UnitaryInd.rho J (oneP J) k (f : UnitaryInd.Hil J (oneP J)) :=
      (UnitaryInd.continuous_rho_coe J _ f).comp continuous_subtypeVal
    have h1 := integral_inner (𝕜 := ℂ)
      (hcont.integrable_of_hasCompactSupport (μ := haar) (.of_compactSpace _)) v
    rw [hc, inner_smul_right, h0, mul_zero] at h1
    have h2 : ∀ k : ↥J.K, ⟪v, UnitaryInd.rho J (oneP J) k (f : UnitaryInd.Hil J (oneP J))⟫_ℂ =
        ⟪v, (f : UnitaryInd.Hil J (oneP J))⟫_ℂ := fun k => by
      have hk : UnitaryInd.rho J (oneP J) k v = v := hv k k.property
      conv_lhs => rw [← hk]
      exact UnitaryInd.inner_rho J _ _ _ _
    simp only [h2, integral_const] at h1
    exact (smul_eq_zero.1 h1).resolve_left J.haar_K_toReal_pos.ne'
  refine (inner_self_eq_zero (𝕜 := ℂ)).1 ?_
  exact UniformSpace.Completion.denseRange_coe.induction_on (p := fun x => ⟪v, x⟫_ℂ = 0) v
    (isClosed_eq (by fun_prop) continuous_const) h

/-- **`i_P^G(1)` contains an irreducible representation**, for every Iwasawa decomposition
`G = P K`: its `K`-fixed vectors form a line. -/
theorem exists_isIrreducible_unitaryInd_trivialRep :
    ∃ μ : UnitaryRep G, μ.IsIrreducible ∧
      ∃ T : μ.H →ₗᵢ[ℂ] (unitaryInd J (trivialRep ↥J.P)).H,
        ∀ g v, T (μ.ρ g v) = (unitaryInd J (trivialRep ↥J.P)).ρ g (T v) := by
  let π := unitaryInd J (oneP J)
  let s : π.H := (sphericalPre J : UnitaryInd.Hil J (oneP J))
  let Φ : ↥((⊤ : Submodule ℂ π.H) ⊓ fixedSpace π J.K) →ₗ[ℂ] ℂ :=
    (innerSL ℂ s).toLinearMap.comp (Submodule.subtype _)
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun v hv =>
    Subtype.ext (eq_zero_of_mem_fixedSpace J v.property.2 (inner_eq_zero_symm.1 hv))
  refine π.exists_isIrreducible_of_fixedSpace J.K ⊤ isClosed_univ (fun _ _ _ => Submodule.mem_top)
    (.of_injective Φ hΦ) fun h => ?_
  have hs : s ∈ (⊤ : Submodule ℂ π.H) ⊓ fixedSpace π J.K := by
    refine ⟨Submodule.mem_top, fun k hk => ?_⟩
    refine (UnitaryInd.rho_coe J _ k _).trans (congrArg _ (Subtype.ext (funext fun g => ?_)))
    change ((√(J.rho (g * k)) : ℝ) : ℂ) = ((√(J.rho g) : ℝ) : ℂ)
    rw [J.rho_mul_right hk]
  -- the spherical section has square norm `vol(K)`
  have h0 : ⟪s, s⟫_ℂ = 0 := by
    have hs0 : s = 0 := (Submodule.mem_bot ℂ).1 (h.le hs)
    rw [hs0, inner_zero_left]
  have h1 : ⟪s, s⟫_ℂ = ∫ _ : ↥J.K, (1 : ℂ) ∂haar := by
    refine (UniformSpace.Completion.inner_coe _ _).trans
      (integral_congr_ae (.of_forall fun k => ?_))
    change ((√(J.rho k) : ℝ) : ℂ) * star ((√(J.rho k) : ℝ) : ℂ) = 1
    rw [J.rho_eq_one_of_mem k.property]
    simp
  rw [h1, integral_const, smul_eq_zero] at h0
  exact h0.elim J.haar_K_toReal_pos.ne' one_ne_zero

end Spherical

section GeneralLinear

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

omit [PAdicField F] in
/-- The diagonal torus is commutative. -/
private theorem mul_comm_leviSubgroup_id {k : ℕ} (x y : ↥(leviSubgroup (id : Fin k → Fin k) F)) :
    x * y = y * x := by
  have hd : ∀ x : ↥(leviSubgroup (id : Fin k → Fin k) F),
      ((x : GL (Fin k) F) : Matrix (Fin k) (Fin k) F) = diagonal fun i => (x : GL (Fin k) F) i i :=
    fun x => Matrix.ext fun i l => by
      by_cases h : i = l
      · rw [h, diagonal_apply_eq]
      · rw [diagonal_apply_ne _ h]; exact x.property i l h
  refine Subtype.ext (Units.ext ?_)
  change ((x : GL (Fin k) F) : Matrix (Fin k) (Fin k) F) * (y : GL (Fin k) F).val =
    (y : GL (Fin k) F).val * (x : GL (Fin k) F).val
  rw [hd x, hd y]
  exact (commute_diagonal _ _).eq

/-- A representation of the diagonal torus of `GL_k(F)` which acts trivially is weakly contained in
the regular representation. -/
theorem weaklyContainedIn_leftRegular_diagonal {k : ℕ}
    {π : UnitaryRep ↥(leviSubgroup (id : Fin k → Fin k) F)} (hπ : ∀ g v, π.ρ g v = v) :
    WeaklyContainedIn π (leftRegular ↥(leviSubgroup (id : Fin k → Fin k) F)) :=
  weaklyContainedIn_leftRegular_of_comm mul_comm_leviSubgroup_id
    ((integralGL F k).subgroupOf (leviSubgroup id F))
    ((isClosed_leviSubgroup id).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_integralGL F k))
    ((isOpen_integralGL F k).preimage continuous_subtypeVal) π hπ

/-- The trivial representation of the diagonal torus of `GL_k(F)` is tempered. -/
theorem isTempered_trivialRep_diagonal (k : ℕ) :
    IsTempered (trivialRep ↥(leviSubgroup (id : Fin k → Fin k) F)) :=
  ⟨trivialRep_isIrreducible _, weaklyContainedIn_leftRegular_diagonal (trivialRep_ρ_apply _)⟩

/-- The trivial representation of the upper triangular subgroup of `GL_k(F)` is weakly contained in
its regular representation. -/
private theorem weaklyContainedIn_trivialRep_upperTriangular {k : ℕ}
    {P : Subgroup (GL (Fin k) F)} (hP : P = blockTriangularGroup F (id : Fin k → Fin k))
    [LocallyCompactSpace ↥P] {_ : MeasurableSpace ↥P} {_ : BorelSpace ↥P} :
    WeaklyContainedIn (trivialRep ↥P) (leftRegular ↥P) := by
  have hPc : IsClosed (P : Set (GL (Fin k) F)) := hP ▸ isClosed_blockTriangularGroup _
  have hNP : unitriangularSubgroup (id : Fin k → Fin k) F ≤ P :=
    hP ▸ unitriangularSubgroup_le_blockTriangularGroup _
  have := secondCountableTopology_GL F (Fin k)
  let N := (unitriangularSubgroup (id : Fin k → Fin k) F).subgroupOf P
  have hN : N.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hNP).2
    (hP.le.trans (blockTriangularGroup_le_normalizer_unitriangularSubgroup F _))
  have hNc : IsClosed (N : Set ↥P) :=
    (isClosed_unitriangularSubgroup _).preimage continuous_subtypeVal
  have : LocallyCompactSpace ↥N := hNc.locallyCompactSpace
  have : T2Space (↥P ⧸ N) := inferInstance
  borelize (↥P ⧸ N)
  -- `P / N` is commutative: the diagonal of a product of upper triangular matrices
  have hcomm : ∀ x y : ↥P ⧸ N, x * y = y * x := by
    intro x y
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective y
    let p' : ↥(upperTriangularGroup (Fin k) F) := ⟨p, hP.le p.property⟩
    let q' : ↥(upperTriangularGroup (Fin k) F) := ⟨q, hP.le q.property⟩
    have h : UpperTriangularGroup.diag ((p' * q')⁻¹ * (q' * p')) = 1 := by
      have h0 : UpperTriangularGroup.diag (p' * q') = UpperTriangularGroup.diag (q' * p') := by
        rw [map_mul, map_mul, mul_comm]
      rw [map_mul, map_inv, h0, inv_mul_cancel]
    have h1 := UpperUnitriangularGroup.mem_iff.1 (UpperTriangularGroup.diag_eq_one_iff.1 h)
    refine QuotientGroup.eq.2 ((mem_unitriangularSubgroup _).2 ⟨h1.isUpperTriangular, ?_⟩)
    intro i l hil
    obtain rfl : i = l := hil
    rw [one_apply_eq]
    exact h1.2 i
  have h1 : WeaklyContainedIn (trivialRep (↥P ⧸ N)) (leftRegular (↥P ⧸ N)) := by
    refine weaklyContainedIn_leftRegular_of_comm hcomm
      (((integralGL F k).subgroupOf P).map (QuotientGroup.mk' N)) ?_ ?_ _ (trivialRep_ρ_apply _)
    · rw [Subgroup.coe_map]
      exact (hPc.isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompact_integralGL F k)).image continuous_quotient_mk'
    · rw [Subgroup.coe_map]
      exact QuotientGroup.isOpenMap_coe _ ((isOpen_integralGL F k).preimage continuous_subtypeVal)
  exact h1.comap_mk (isCoeffLimit_one_unitriangularSubgroup _ hNP)

/-- `GL_k(F)` has an irreducible tempered representation: one contained in the representation
induced from the trivial character of the upper triangular subgroup. -/
theorem exists_isTempered_gl (k : ℕ) [MeasurableSpace (GL (Fin k) F)] [BorelSpace (GL (Fin k) F)] :
    ∃ μ : UnitaryRep (GL (Fin k) F), IsTempered μ := by
  have := secondCountableTopology_GL F (Fin k)
  have : (haar : Measure (GL (Fin k) F)).IsMulRightInvariant := isMulRightInvariant_haar_GL
  obtain ⟨J, hJ⟩ : ∃ J : IwasawaDecomp (GL (Fin k) F), J.P = blockTriangularGroup F id :=
    ⟨glIwasawaDecomp monotone_id, rfl⟩
  obtain ⟨μ, hμ, T, hT⟩ := exists_isIrreducible_unitaryInd_trivialRep J
  exact ⟨μ, hμ, (weaklyContainedIn_unitaryInd J
    (weaklyContainedIn_trivialRep_upperTriangular hJ)).of_isometry T hT⟩

end GeneralLinear

end GSpinGGP
