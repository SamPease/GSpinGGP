/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OpenQuotientSection
import GSpinGGP.GGP.GLLift
import GSpinGGP.GGP.LeviEmbeddingTopology
import TauCeti.Topology.Algebra.Group.Units

/-!
# Topology of the lift `GL(Z') → GSpin(V)` and of the Levi quotient

Over a local field `F`, for a hyperbolic frame `e, f` of the nondegenerate space `(V, Q)`:

* `isClosedEmbedding_glLift`: `glLift : GL_n(F) → GSpin(V)` is a closed embedding;
* `isOpenQuotientMap_flagProj`: the projection of the stabilizer of `Z' = ⟨eᵢ⟩` onto its Levi
  quotient `GL(Z') × GSpin(Ṽ)` is an open quotient map.

Both hold for every local field, so in the non-archimedean, real and complex cases alike, and for
the empty frame.
-/

noncomputable section

open CliffordAlgebra Module QuadraticMap Topology

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {V' : Type*} [AddCommGroup V'] [Module F V'] [FiniteDimensional F V']
variable {Q : QuadraticForm F V} {Q' : QuadraticForm F V'} {j : Q' →qᵢ Q}
  {n : ℕ} {e f : Fin n → V}

/-- The entries of `g` are matrix coefficients of any lift. -/
private theorem polar_specP_glLift {W : Submodule F V} (hQ : IsNondeg Q) (hF : IsHypFrame Q W e f)
    (g : GL (Fin n) F) (i k : Fin n) : polar Q (specP Q (glLift hQ hF g) (e k)) (f i) =
      (g : Matrix (Fin n) (Fin n) F) i k := by
  rw [specP_glLift_e]
  simpa using hF.polar_sum_f (fun l => (g : Matrix (Fin n) (Fin n) F) l k) 0 i

/-- The image of `glLift` is closed: it is defined by linear conditions on `P(s)` and on `s`. -/
private theorem isClosed_range_glLift {W : Submodule F V} (hQ : IsNondeg Q)
    (hF : IsHypFrame Q W e f) : IsClosed ((glLift hQ hF).range : Set (GSpin Q)) := by
  let L : (Fin n → CliffordAlgebra Q) →ₗ[F] CliffordAlgebra Q :=
    ∑ i, LinearMap.mulLeft F (ι Q (e i)) ∘ₗ LinearMap.proj i
  have hL : ∀ c, L c = ∑ i, ι Q (e i) * c i := fun c => by simp [L, LinearMap.sum_apply]
  have hrange : ((glLift hQ hF).range : Set (GSpin Q)) =
      (⋂ k, {s | specP Q s (e k) - 0 ∈ Submodule.span F (Set.range e)}) ∩
      ((⋂ k, {s | specP Q s (f k) - 0 ∈ Submodule.span F (Set.range f)}) ∩
      ((⋂ w ∈ W, {s | specP Q s w - w ∈ (⊥ : Submodule F V)}) ∩
      (fun s : GSpin Q => ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1) ⁻¹'
        (LinearMap.range L : Set (CliffordAlgebra Q)))) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, sub_zero, Submodule.mem_bot,
      sub_eq_zero, Set.mem_preimage, SetLike.mem_coe]
    constructor
    · rintro ⟨g, rfl⟩
      have h := isGLLift_glLift hQ hF g
      obtain ⟨c, hc⟩ := h.exists_eq
      refine ⟨fun k => ?_, h.apply_f, h.apply_of_mem, c, by rw [hL, hc, add_sub_cancel_left]⟩
      rw [h.apply_e]
      exact Submodule.sum_smul_mem _ _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
    · rintro ⟨h1, h2, h3, c, hc⟩
      obtain ⟨g, hg⟩ := exists_gl_of_specP_mem_span hF h1
      exact ⟨g, (glLift_eq_iff hQ hF).2 ⟨hg, h2, h3, c, by rw [← hL, hc, add_sub_cancel]⟩⟩
  have : IsTopologicalRing (CliffordAlgebra Q) := isTopologicalRing_of_moduleTopology F _
  rw [hrange]
  refine (isClosed_iInter fun k => isClosed_setOf_specP_sub_mem _ _ _).inter
    ((isClosed_iInter fun k => isClosed_setOf_specP_sub_mem _ _ _).inter
      ((isClosed_biInter fun w _ => isClosed_setOf_specP_sub_mem _ _ _).inter ?_))
  exact (isClosed_submodule_of_moduleTopology _).preimage
    ((Units.continuous_val.comp continuous_subtypeVal).sub continuous_const)

/-- **`glLift : GL(Z') → GSpin(V)` is a closed embedding.**  Its inverse is continuous on the
image, which is closed and hence σ-compact, so the inverse is open.
Unified: every local field. -/
theorem isClosedEmbedding_glLift {W : Submodule F V} (hQ : IsNondeg Q)
    (hF : IsHypFrame Q W e f) : IsClosedEmbedding (glLift hQ hF) := by
  let : TopologicalSpace V := moduleTopology F V
  have : IsModuleTopology F V := ⟨rfl⟩
  have : IsTopologicalGroup (GSpin Q) := subgroup_isTopologicalGroup F _ _
  have : SigmaCompactSpace (GSpin Q) :=
    subgroup_sigmaCompactSpace_of_isClosed F _ _ (isClosed_GSpin Q)
  have hcl := isClosed_range_glLift hQ hF
  have : SigmaCompactSpace ↥(glLift hQ hF).range := hcl.sigmaCompactSpace
  let E : GL (Fin n) F ≃* ↥(glLift hQ hF).range := MonoidHom.ofInjective (glLift_injective hQ hF)
  have hE : ∀ s, glLift hQ hF (E.symm s) = s := fun s =>
    congrArg Subtype.val (E.apply_symm_apply s)
  have hval : Continuous fun s : ↥(glLift hQ hF).range =>
      ((E.symm s : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := by
    refine continuous_matrix fun i k => ?_
    have h1 : ∀ s : ↥(glLift hQ hF).range, ((E.symm s : GL (Fin n) F) : Matrix _ _ F) i k =
        (polarBilin Q).flip (f i) (specP Q (s : GSpin Q) (e k)) := fun s => by
      rw [← polar_specP_glLift hQ hF, hE]; rfl
    simp_rw [h1]
    exact (IsModuleTopology.continuous_of_linearMap _).comp
      (continuous_specP_apply continuous_subtypeVal (e k))
  have hcont : Continuous E.symm := by
    exact Units.continuous_iff.2 ⟨hval, (hval.comp continuous_inv).congr fun s => by
      rw [Function.comp_apply, map_inv]⟩
  have hopen : IsOpenMap E.symm :=
    MonoidHom.isOpenMap_of_sigmaCompact E.symm.toMonoidHom E.symm.surjective hcont
  exact hcl.isClosedEmbedding_subtypeVal.comp
    (E.symm.toEquiv.toHomeomorphOfContinuousOpen hcont hopen).symm.isClosedEmbedding

/-- The Levi subgroup `GL(Z') × GSpin(Ṽ) → GSpin(V)` is continuous. -/
theorem continuous_glLeviHom (hQ : IsNondeg Q) (hQ' : IsNondeg Q')
    (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f) :
    Continuous (glLeviHom hQ hQ' hF) := by
  have : IsTopologicalGroup (GSpin Q) := subgroup_isTopologicalGroup F _ _
  have h : Continuous (GSpin.map j hQ') := (GSpin.isClosedEmbedding_map j hQ').continuous
  exact ((isClosedEmbedding_glLift hQ hF).continuous.comp continuous_fst).mul
    (h.comp continuous_snd)

/-- **The projection of the stabilizer of `Z'` onto `GL(Z') × GSpin(Ṽ)` is an open quotient map**;
`glLeviHom` is a continuous section.  Unified: every local field. -/
theorem isOpenQuotientMap_flagProj (hQ : IsNondeg Q) (hQ' : IsNondeg Q')
    (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f) {FL : IsotropicFlag Q}
    (hlen : FL.len ≤ 1) (htop : FL.top = Submodule.span F (Set.range e)) :
    IsOpenQuotientMap (flagProj hQ hQ' hF hlen htop) := by
  have : IsTopologicalGroup (GSpin Q) := subgroup_isTopologicalGroup F _ _
  have : IsTopologicalGroup (GSpin Q') := subgroup_isTopologicalGroup F _ _
  have : T2Space (GSpin Q) := subgroup_t2Space F _ _
  have : T2Space (GSpin Q') := subgroup_t2Space F _ _
  have : LocallyCompactSpace (GSpin Q) :=
    subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin Q)
  have : LocallyCompactSpace (GSpin Q') :=
    subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin Q')
  have : SigmaCompactSpace (GSpin Q') :=
    subgroup_sigmaCompactSpace_of_isClosed F _ _ (isClosed_GSpin Q')
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : SigmaCompactSpace (GL (Fin n) F) := inferInstance
  have : LocallyCompactSpace ↥(flagStab FL) := (isClosed_flagStab FL).locallyCompactSpace
  refine isOpenQuotientMap_of_section _
    ((glLeviHom hQ hQ' hF).codRestrict _ (glLeviHom_mem_flagStab hQ hQ' hF hlen htop))
    ((continuous_glLeviHom hQ hQ' hF).subtype_mk _)
    (fun x => flagProj_glLeviHom hQ hQ' hF hlen htop x) ?_
  have hk : ((flagProj hQ hQ' hF hlen htop).ker : Set ↥(flagStab FL)) =
      Subtype.val ⁻¹' (flagUnip FL : Set (GSpin Q)) :=
    Set.ext fun _ => flagProj_eq_one_iff hQ hQ' hF hlen htop
  exact hk ▸ (isClosed_flagUnip FL).preimage continuous_subtypeVal

end GSpinGGP
