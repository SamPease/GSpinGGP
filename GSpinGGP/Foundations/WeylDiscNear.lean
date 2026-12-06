/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.WeylDiscAlgHom
import GSpinGGP.Foundations.CharpolyLimit

/-!
# The Weyl discriminant of `Φ(x') t` near a semisimple element

`exists_nhds_weylDisc_algHom_mul`: for an injective algebra map `Φ : B → A`, a semisimple unit `a`
of `A` commuting with `Φ(B)`, and `𝔤_a = Φ(𝔤') + (elements commuting with Φ(B))`,
`D^𝔤(Φ(x') t) = D^{𝔤'}(x') D^𝔤(t)` for `t` commuting with `a` and `Φ(B)`, near `a`
(`F` non-archimedean).  The non-archimedean hypothesis is essential: `|det(1 − Ad)|` on the
complement is locally constant only for ultrametric `F`.  This is the shape of the factorization of
`D^G` near a semisimple `x` in the descent to the centralizer of `x`; ingredient for
`D^{G_x}(y) = D^{G'_x}(y')·D^{G''_x}(y'')` and `η_{x,G}`, Thesis (6.5.12)–(6.5.13); BP (11.2.11).
-/

noncomputable section

open Filter Topology Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {A B : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [Ring B] [Algebra F B]
  [Module.Finite F B] [TopologicalSpace A] [IsModuleTopology F A]


/-- **`D^𝔤(Φ(x') t) = D^{𝔤'}(x') D^𝔤(t)` near a semisimple `a`** (`F` non-archimedean): let `a` be
a semisimple unit normalizing `𝔤` and commuting with `Φ(B)`, with `Φ(𝔤') ⊆ 𝔤` and every element of
`𝔤_a` congruent modulo `Φ(𝔤')` to an element commuting with `Φ(B)`.  Then near `a`, for `t`
commuting with `a` and `Φ(B)` and `Φ(x') t` near `a` (all normalizing the Lie algebras),
`D^𝔤(Φ(x') t) = D^{𝔤'}(x') D^𝔤(t)`.  Proof: `𝔤 = 𝔤_a ⊕ 𝔮`, `𝔮 = Im(1 − Ad a)`, both stable under
`Ad g` for `g` commuting with `a`; on `𝔮`, `|det(1 − Ad g)|_F` is locally constant and nonzero
near `a` (`eventually_absF_eq_of_tendsto`); on `𝔤_a`, `trailingCoeff_charpoly_restrict_algHom_mul`.
-/
theorem exists_nhds_weylDisc_algHom_mul (Φ : B →ₐ[F] A) (hΦi : Function.Injective Φ)
    (𝔤' : LieSubalgebra F B) (𝔤 : LieSubalgebra F A) (a : Aˣ) (ha : IsSS F (a : A))
    (ha𝔤 : ∀ X ∈ 𝔤.toSubmodule, conjAd F a X ∈ 𝔤.toSubmodule)
    (haΦ : ∀ b, Commute (a : A) (Φ b)) (hΦ : ∀ Y ∈ 𝔤', Φ Y ∈ 𝔤)
    (hdec : ∀ X ∈ 𝔤, (a : A) * X = X * a → ∃ Y ∈ 𝔤', ∀ b, Commute (X - Φ Y) (Φ b)) :
    ∃ U ∈ 𝓝 a, ∀ (x' : Bˣ) (t : Aˣ), Units.map Φ.toMonoidHom x' * t ∈ U → t ∈ U →
      (∀ Y ∈ 𝔤'.toSubmodule, conjAd F x' Y ∈ 𝔤'.toSubmodule) →
      (∀ X ∈ 𝔤.toSubmodule, conjAd F t X ∈ 𝔤.toSubmodule) →
      (∀ X ∈ 𝔤.toSubmodule, conjAd F (Units.map Φ.toMonoidHom x' * t) X ∈ 𝔤.toSubmodule) →
      Commute (t : A) a → (∀ b, Commute (t : A) (Φ b)) →
      weylDisc 𝔤 (Units.map Φ.toMonoidHom x' * t) = weylDisc 𝔤' x' * weylDisc 𝔤 t := by
  classical
  have := isTopologicalRing_of_moduleTopology F A
  set V := 𝔤.toSubmodule with hV
  obtain ⟨πV, hπV⟩ := LinearMap.exists_leftInverse_of_injective V.subtype V.ker_subtype
  have hπV' : ∀ w : V, πV w = w := fun w => LinearMap.congr_fun hπV w
  -- `1 − Ad g` on `𝔤`, as a total function of `g`
  let T : Aˣ → Module.End F V := fun g =>
    πV ∘ₗ (LinearMap.id - (conjAd F g).toLinearEquiv.toLinearMap) ∘ₗ V.subtype
  have hT : ∀ (g : Aˣ) (hg : ∀ X ∈ V, conjAd F g X ∈ V),
      T g = 1 - (conjAd F g).toLinearEquiv.toLinearMap.restrict hg := by
    intro g hg
    refine LinearMap.ext fun v => ?_
    have hmem : (v : A) - conjAd F g v ∈ V := V.sub_mem v.property (hg _ v.property)
    exact LinearMap.congr_fun hπV ⟨_, hmem⟩
  set S := 1 - (conjAd F a).toLinearEquiv.toLinearMap.restrict ha𝔤 with hSdef
  have hS : Module.End.IsSemisimple S := by
    have hAd := isSemisimple_conj_of_mulLeft (K := F) (u := a) ha
    have hp' : ∀ X ∈ V, (LinearMap.mulLeft F (a : A) * LinearMap.mulRight F ((a⁻¹ : Aˣ) : A)) X
        ∈ V := fun X hX => by
      have := ha𝔤 X hX
      simpa [mul_assoc] using this
    have hres := hAd.restrict ((Module.End.mem_invtSubmodule _).mpr hp')
    have heq : (conjAd F a).toLinearEquiv.toLinearMap.restrict ha𝔤 =
        (LinearMap.mulLeft F (a : A) * LinearMap.mulRight F ((a⁻¹ : Aˣ) : A)).restrict hp' :=
      LinearMap.ext fun X => Subtype.ext (mul_assoc _ _ _)
    rw [hSdef, heq]
    exact Module.End.IsSemisimple.sub_of_commute (Commute.one_left _) Module.End.isSemisimple_id
      hres
  set K := LinearMap.ker S with hK
  set Q := LinearMap.range S with hQ
  have h1 : IsCompl K Q := isCompl_ker_range_of_isSemisimple hS
  have hSQ : ∀ v ∈ Q, S v ∈ Q := fun v _ => LinearMap.mem_range_self S v
  obtain ⟨hdetSQ, -⟩ := trailingCoeff_charpoly_of_isCompl h1 rfl hSQ
  obtain ⟨πQ, hπQ⟩ := LinearMap.exists_leftInverse_of_injective Q.subtype Q.ker_subtype
  have hπQ' : ∀ w : Q, πQ w = w := fun w => LinearMap.congr_fun hπQ w
  have hcont : ∀ v : V, Continuous fun g : Aˣ => V.subtype (T g v) := by
    intro v
    have hL : Continuous (V.subtype ∘ₗ πV) := IsModuleTopology.continuous_of_linearMap _
    have hc : Continuous fun g : Aˣ => (v : A) - (g : A) * v * ((g⁻¹ : Aˣ) : A) :=
      continuous_const.sub ((Units.continuous_val.mul continuous_const).mul
        Units.continuous_coe_inv)
    exact hL.comp hc
  have hdet : Tendsto (fun g => LinearMap.det (πQ ∘ₗ T g ∘ₗ Q.subtype)) (𝓝 a)
      (𝓝 (LinearMap.det (S.restrict hSQ))) := by
    have hTa : T a = S := hT a ha𝔤
    rw [← comp_comp_subtype_eq_restrict hπQ' hSQ, ← hTa]
    exact tendsto_det_comp_comp_subtype V.subtype V.injective_subtype Q πQ T (T a)
      fun v _ => (hcont v).continuousAt
  refine ⟨_, (eventually_absF_eq_of_tendsto hdet hdetSQ).and (hdet.eventually_ne hdetSQ),
    fun x' t hgU htU hx' ht hy hta htΦ => ?_⟩
  -- `D^𝔤(g)` through `𝔤_a` for `g` near `a` commuting with `a`
  have hD : ∀ (g : Aˣ) (hg : ∀ X ∈ V, conjAd F g X ∈ V),
      absF (LinearMap.det (πQ ∘ₗ T g ∘ₗ Q.subtype)) = absF (LinearMap.det (S.restrict hSQ)) →
      LinearMap.det (πQ ∘ₗ T g ∘ₗ Q.subtype) ≠ 0 → Commute (g : A) a →
      ∃ hgK : ∀ v ∈ K, (1 - (conjAd F g).toLinearEquiv.toLinearMap.restrict hg) v ∈ K,
        weylDisc 𝔤 g = absF (((1 - (conjAd F g).toLinearEquiv.toLinearMap.restrict
          hg).restrict hgK).charpoly.trailingCoeff) * absF (LinearMap.det (S.restrict hSQ)) := by
    intro g hg habs hne hga
    set N := 1 - (conjAd F g).toLinearEquiv.toLinearMap.restrict hg with hN
    have hNS : Commute N S := by
      have hR : Commute ((conjAd F g).toLinearEquiv.toLinearMap.restrict hg)
          ((conjAd F a).toLinearEquiv.toLinearMap.restrict ha𝔤) := by
        refine LinearMap.ext fun v => Subtype.ext ?_
        change (g : A) * ((a : A) * v * ((a⁻¹ : Aˣ) : A)) * ((g⁻¹ : Aˣ) : A) =
          (a : A) * ((g : A) * v * ((g⁻¹ : Aˣ) : A)) * ((a⁻¹ : Aˣ) : A)
        have hgai : Commute ((g⁻¹ : Aˣ) : A) ((a⁻¹ : Aˣ) : A) :=
          hga.units_inv_left.units_inv_right
        calc (g : A) * ((a : A) * v * ((a⁻¹ : Aˣ) : A)) * ((g⁻¹ : Aˣ) : A)
            = ((g : A) * a) * v * (((a⁻¹ : Aˣ) : A) * ((g⁻¹ : Aˣ) : A)) := by
              simp only [mul_assoc]
          _ = ((a : A) * g) * v * (((g⁻¹ : Aˣ) : A) * ((a⁻¹ : Aˣ) : A)) := by
              rw [hga.eq, hgai.eq]
          _ = _ := by simp only [mul_assoc]
      exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right hR)
    have hNK : ∀ v ∈ K, N v ∈ K := fun v hv => by
      rw [hK, LinearMap.mem_ker] at hv ⊢
      rw [← mul_apply_eq_comp, ← hNS.eq, mul_apply_eq_comp, hv, map_zero]
    have hNQ : ∀ v ∈ Q, N v ∈ Q := fun v hv => by
      obtain ⟨w, rfl⟩ := hv
      exact ⟨N w, by rw [← mul_apply_eq_comp, ← hNS.eq, mul_apply_eq_comp]⟩
    refine ⟨hNK, ?_⟩
    have hdetQ : LinearMap.det (N.restrict hNQ) = LinearMap.det (πQ ∘ₗ T g ∘ₗ Q.subtype) := by
      rw [← comp_comp_subtype_eq_restrict hπQ' hNQ, hT g hg]
    rw [weylDisc, dite_eq_left hg, charpoly_eq_mul_of_isCompl h1 hNK hNQ,
      Polynomial.trailingCoeff_mul, absF_mul,
      trailingCoeff_charpoly_of_det_ne_zero (f := N.restrict hNQ) (by rw [hdetQ]; exact hne),
      absF_neg_one_pow_mul, hdetQ, habs]
  have hga : Commute ((Units.map Φ.toMonoidHom x' * t : Aˣ) : A) a :=
    ((haΦ x').symm.mul_left hta)
  obtain ⟨hgK, hDg⟩ := hD _ hy hgU.1 hgU.2 hga
  obtain ⟨htK, hDt⟩ := hD t ht htU.1 htU.2 hta
  have hΦK : ∀ Y ∈ 𝔤', ∃ hY : Φ Y ∈ 𝔤, (⟨Φ Y, hY⟩ : V) ∈ K := fun Y hY => by
    refine ⟨hΦ Y hY, ?_⟩
    rw [hK, LinearMap.mem_ker]
    refine Subtype.ext ?_
    change Φ Y - (a : A) * Φ Y * ((a⁻¹ : Aˣ) : A) = 0
    rw [(haΦ Y).eq, mul_assoc, Units.mul_inv, mul_one, sub_self]
  have hdecK : ∀ v ∈ K, ∃ Y ∈ 𝔤', ∀ b, Commute ((v : A) - Φ Y) (Φ b) := by
    intro v hv
    rw [hK, LinearMap.mem_ker] at hv
    have hv' : (v : A) - (a : A) * v * ((a⁻¹ : Aˣ) : A) = 0 := congrArg Subtype.val hv
    refine hdec v v.property ?_
    rw [sub_eq_zero] at hv'
    calc (a : A) * v = (a : A) * v * ((a⁻¹ : Aˣ) : A) * a := by
          rw [mul_assoc _ ((a⁻¹ : Aˣ) : A), Units.inv_mul, mul_one]
      _ = v * a := by rw [← hv']
  rw [hDg, hDt, trailingCoeff_charpoly_restrict_algHom_mul Φ hΦi 𝔤' 𝔤 x' t hx' hy ht K hgK htK
    hΦK htΦ hdecK, absF_mul, weylDisc, dite_eq_left hx']
  ring

end GSpinGGP
