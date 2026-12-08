/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParabolicLie
import GSpinGGP.GGP.Descent
import GSpinGGP.Foundations.IsotropicFlagMap
import GSpinGGP.GGP.LeviDiagConj

/-!
# Conjugating a flag Levi datum

Conjugation by `g ∈ GSpin(V)` carries the parabolic `P_F`, its Levi `M = flagLevi b wt` and their
Lie algebras to those of the flag `P(g) F` with the splitting `P(g) ∘ b` (same weights).  For a
flag Levi datum `L` of `G = GSpin(W) × GSpin(V)` and `v ∈ GSpin(V)`, `L.conjV v` is the datum with
the `V`-side conjugated by `v`; conjugation by `(1, v)` carries `𝔩` and `𝔲` of `L` onto those of
`L.conjV v`.  Used in the proof of Thesis Lemma 7.3.1 to bring a Levi embedding into a normalized
position.

## Main results

* `IsFlagSplitting.map`, `wtSpan_map`, `wtProj_map`: splittings and weight spaces along an
  isometry.
* `conj_mem_flagLeviLie_map_iff`, `conj_mem_flagUnipLie_map_iff`: `g X g⁻¹` lies in the Lie
  algebra of the conjugated Levi (resp. unipotent radical) iff `X` lies in the original one.
* `exists_specPIso_comp_eq`: two isometric embeddings into a larger nondegenerate space differ by
  `P(v)`, `v ∈ GSpin`; `map_specPIso_comp`, `GSpin.map_specPIso_comp`: then `C(P(v) ∘ f)` is
  conjugation by `v` after `C(f)`.
* `GGPData.FlagLeviDatum.conjV`, `mem_lie_conjV_iff`, `mem_unipLie_conjV_iff`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open Module

namespace GSpinGGP

section General

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
variable {Q : QuadraticForm K V} {Q' : QuadraticForm K V'}
variable {ι : Type*} [Fintype ι]

/-- **A splitting of a flag, carried along an isometry**, splits the image flag. -/
theorem IsFlagSplitting.map {Fl : IsotropicFlag Q} {b : Basis ι K V} {wt : ι → ℤ}
    (hs : IsFlagSplitting Fl b wt) (e : Q.IsometryEquiv Q') :
    IsFlagSplitting (Fl.map e) (b.map e.toLinearEquiv) wt where
  mem i := by
    rw [flagWt_map, Basis.map_apply]
    exact Submodule.mem_map_of_mem (hs.mem i)
  repr_eq_zero w v hv i hi := by
    rw [flagWt_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact hs.repr_eq_zero w u hu i hi
  orth i j h := by
    rw [Basis.map_apply, Basis.map_apply]
    change bform Q' (e (b i)) (e (b j)) = 0
    rw [bform_map]
    exact hs.orth i j h
  sum_wt := hs.sum_wt

omit [Invertible (2 : K)] [Fintype ι] in
/-- The weight spaces of a transported basis are the transported weight spaces. -/
theorem wtSpan_map (b : Basis ι K V) (wt : ι → ℤ) (f : V ≃ₗ[K] V') (w : ℤ) :
    wtSpan (b.map f) wt w = (wtSpan b wt w).map (f : V →ₗ[K] V') := by
  rw [wtSpan, wtSpan, Submodule.map_span, ← Set.image_comp]
  rfl

omit [Invertible (2 : K)] [Fintype ι] in
/-- The weight projections of a transported basis are the conjugated weight projections. -/
theorem wtProj_map (b : Basis ι K V) (wt : ι → ℤ) (f : V ≃ₗ[K] V) (w : ℤ) :
    wtProj (b.map f) wt w = f.conj (wtProj b wt w) := by
  refine (b.map f).ext fun j => ?_
  rw [wtProj_basis, LinearEquiv.conj_apply]
  simp only [LinearMap.comp_apply, Basis.map_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, wtProj_basis]
  split_ifs <;> simp

/-- `adV(g X g⁻¹)` is `adV X` conjugated by `P(g)`. -/
theorem adV_conj_eq_linearEquivConj (g : GSpin Q) {X : CliffordAlgebra Q} (hX : X ∈ gspin Q) :
    adV Q (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * X *
      (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) =
      (specP Q g).conj (adV Q X) := by
  ext v
  rw [adV_conj g hX v, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, map_inv]
  rfl

omit [Invertible (2 : K)] in
/-- `g X g⁻¹` lies in `gspin(V)` iff `X` does. -/
theorem conj_mem_gspin_iff (g : GSpin Q) {X : CliffordAlgebra Q} :
    ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * X *
      (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ gspin Q ↔
      X ∈ gspin Q := by
  refine ⟨fun h => ?_, conj_mem_gspin Q g⟩
  have := conj_mem_gspin Q g⁻¹ h
  simpa [mul_assoc] using this

omit [Fintype ι] in
/-- **`g X g⁻¹` lies in the Lie algebra of the Levi of `P(g) ∘ b`** iff `X` lies in that of
`b`. -/
theorem conj_mem_flagLeviLie_map_iff (g : GSpin Q) {b : Basis ι K V} {wt : ι → ℤ}
    {X : CliffordAlgebra Q} :
    ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * X *
      (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
        flagLeviLie Q (b.map (specP Q g)) wt ↔ X ∈ flagLeviLie Q b wt := by
  rw [mem_flagLeviLie, mem_flagLeviLie, conj_mem_gspin_iff]
  refine and_congr_right fun hX => forall_congr' fun w => ?_
  rw [adV_conj_eq_linearEquivConj g hX, wtProj_map, ← LinearEquiv.conj_comp,
    ← LinearEquiv.conj_comp, (LinearEquiv.conj (specP Q g)).injective.eq_iff]

variable [Module.Finite K V]

/-- **`g X g⁻¹` lies in the Lie algebra of the unipotent radical of `P(g) F`** iff `X` lies in
that of `F`. -/
theorem conj_mem_flagUnipLie_map_iff (g : GSpin Q) {Fl : IsotropicFlag Q}
    {X : CliffordAlgebra Q} :
    ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * X *
      (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
        flagUnipLie Q (Fl.map (specPIso g)) ↔ X ∈ flagUnipLie Q Fl := by
  have hso : ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * X *
      (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ soSub Q ↔
      X ∈ soSub Q := by
    refine ⟨fun h => ?_, conj_mem_soSub g⟩
    simpa [mul_assoc] using conj_mem_soSub g⁻¹ h
  refine ⟨fun h => ⟨hso.1 h.1, fun w v hv => ?_⟩, fun h => ⟨hso.2 h.1, fun w v hv => ?_⟩⟩
  · have hX : X ∈ gspin Q := (hso.1 h.1).1
    have h' := h.2 w (specP Q g v) (by rw [flagWt_map]; exact Submodule.mem_map_of_mem hv)
    simp only [adV_conj_eq_linearEquivConj g hX, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, flagWt_map] at h'
    obtain ⟨u, hu, hue⟩ := h'
    rw [← (specP Q g).injective hue]
    exact hu
  · rw [flagWt_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    simp only [adV_conj_eq_linearEquivConj g h.1.1, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, show (specPIso g).toLinearEquiv = specP Q g from rfl,
      LinearEquiv.symm_apply_apply, flagWt_map]
    exact Submodule.mem_map_of_mem (h.2 w u hu)

end General

section Normalize

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}

/-- `C(P(v) ∘ f)` is `C(f)` followed by conjugation by `v`. -/
theorem map_specPIso_comp (v : GSpin Q₂) (f : Q₁ →qᵢ Q₂) (z : CliffordAlgebra Q₁) :
    CliffordAlgebra.map ((specPIso v).toIsometry.comp f) z =
      ((v : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂) * CliffordAlgebra.map f z *
        (((v : (CliffordAlgebra Q₂)ˣ)⁻¹ : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂) := by
  rw [← map_specPIso_apply]
  exact (AlgHom.congr_fun (CliffordAlgebra.map_comp_map _ _) z).symm

variable [Module.Finite K V₁] [Module.Finite K V₂]

/-- `GSpin.map (P(v) ∘ f)` is `GSpin.map f` followed by conjugation by `v`. -/
theorem GSpin.map_specPIso_comp (v : GSpin Q₂) (f : Q₁ →qᵢ Q₂) (h₁ : IsNondeg Q₁)
    (x : GSpin Q₁) :
    GSpin.map ((specPIso v).toIsometry.comp f) h₁ x = v * GSpin.map f h₁ x * v⁻¹ :=
  Subtype.ext (Units.ext (GSpinGGP.map_specPIso_comp v f _))

/-- **Two isometric embeddings into a larger nondegenerate space differ by `P(v)`**,
`v ∈ GSpin(Q₂)` (`exists_det_one_comp_eq`, `gspin_specP_surjective_SO`). -/
theorem exists_specPIso_comp_eq (hQ₁ : IsNondeg Q₁) (hQ₂ : IsNondeg Q₂) (a b : Q₁ →qᵢ Q₂)
    (hlt : finrank K V₁ < finrank K V₂) :
    ∃ v : GSpin Q₂, (specPIso v).toIsometry.comp a = b := by
  obtain ⟨g, hgQ, hgdet, hab⟩ := exists_det_one_comp_eq hQ₁ hQ₂ a b hlt
  obtain ⟨v, hv⟩ := gspin_specP_surjective_SO Q₂ hQ₂ g hgQ hgdet
  refine ⟨v, ?_⟩
  ext w
  change specP Q₂ v (a w) = b w
  rw [hv, hab]

end Normalize

section Levi

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace GGPData

namespace FlagLeviDatum

variable (L : d.FlagLeviDatum)

/-- **The flag Levi datum with its `V`-side conjugated by `v ∈ GSpin(V)`**: the flag `P(v) F_V`
with the splitting `P(v) ∘ b_V` and the same weights; the `W`-side is unchanged. -/
noncomputable def conjV (v : GSpin d.QV) : d.FlagLeviDatum where
  FW := L.FW
  FV := L.FV.map (specPIso v)
  ιW := L.ιW
  ιV := L.ιV
  bW := L.bW
  wtW := L.wtW
  bV := L.bV.map (specP d.QV v)
  wtV := L.wtV
  hsW := L.hsW
  hsV := L.hsV.map (specPIso v)

@[simp] theorem conjV_FW (v : GSpin d.QV) : (L.conjV v).FW = L.FW := rfl

@[simp] theorem conjV_FV (v : GSpin d.QV) : (L.conjV v).FV = L.FV.map (specPIso v) := rfl

/-- Conjugation by `(1, v)` on `C(W) × C(V)`. -/
theorem conj_inr_apply (v : GSpin d.QV) (X : d.ambient) :
    conjAd F ((d.pair (1, v) : d.G) : d.ambientˣ) X =
      (X.1, ((v : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * X.2 *
        (((v : (CliffordAlgebra d.QV)ˣ)⁻¹ : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) := by
  rw [conjAd_apply, d.pair_conj]
  simp

/-- **Conjugation by `(1, v)` carries `𝔩` of `L` onto `𝔩` of `L.conjV v`.** -/
theorem mem_lie_conjV_iff (v : GSpin d.QV) (X : d.ambient) :
    conjAd F ((d.pair (1, v) : d.G) : d.ambientˣ) X ∈ (L.conjV v).lie ↔ X ∈ L.lie := by
  rw [conj_inr_apply]
  exact and_congr Iff.rfl (conj_mem_flagLeviLie_map_iff v)

/-- **Conjugation by `(1, v)` carries `𝔲` of `L` onto `𝔲` of `L.conjV v`.** -/
theorem mem_unipLie_conjV_iff (v : GSpin d.QV) (X : d.ambient) :
    conjAd F ((d.pair (1, v) : d.G) : d.ambientˣ) X ∈ d.unipLie (L.conjV v).FW (L.conjV v).FV ↔
      X ∈ d.unipLie L.FW L.FV := by
  rw [conj_inr_apply]
  exact and_congr Iff.rfl (conj_mem_flagUnipLie_map_iff v)

/-- **Conjugation by `(1, v⁻¹)` carries `𝔩` of `L.conjV v` back onto `𝔩` of `L`.** -/
theorem conj_inr_inv_mem_lie_iff (v : GSpin d.QV) (Y : d.ambient) :
    conjAd F ((d.pair (1, v⁻¹) : d.G) : d.ambientˣ) Y ∈ L.lie ↔ Y ∈ (L.conjV v).lie := by
  rw [← L.mem_lie_conjV_iff v, conj_inr_apply, conj_inr_apply]
  simp [mul_assoc]

/-- **Conjugation by `(1, v⁻¹)` carries `𝔲` of `L.conjV v` back onto `𝔲` of `L`.** -/
theorem conj_inr_inv_mem_unipLie_iff (v : GSpin d.QV) (Y : d.ambient) :
    conjAd F ((d.pair (1, v⁻¹) : d.G) : d.ambientˣ) Y ∈ d.unipLie L.FW L.FV ↔
      Y ∈ d.unipLie (L.conjV v).FW (L.conjV v).FV := by
  rw [← L.mem_unipLie_conjV_iff v, conj_inr_apply, conj_inr_apply]
  simp [mul_assoc]

/-- The weight-zero space of the `V`-side of `L.conjV v` is `P(v)` of that of `L`. -/
theorem wtSpan_conjV (v : GSpin d.QV) (w : ℤ) :
    wtSpan (L.conjV v).bV (L.conjV v).wtV w =
      (wtSpan L.bV L.wtV w).map (specP d.QV v : d.V →ₗ[F] d.V) :=
  wtSpan_map L.bV L.wtV (specP d.QV v) w

end FlagLeviDatum

end GGPData

end Levi

end GSpinGGP
