/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.EllipticSemisimple
import GSpinGGP.TraceFormula.EllipticCompact
import GSpinGGP.TraceFormula.TxHarmonic
import GSpinGGP.TraceFormula.LuoTorus
import GSpinGGP.GGP.GSpinSemisimple
import GSpinGGP.GGP.LeviEmbeddingTopology
import GSpinGGP.GGP.TorusEmbed
import GSpinGGP.Foundations.SemisimpleSup
import GSpinGGP.Foundations.CentralizerQuotientCompact
import TauCeti.LinearAlgebra.Semisimple

/-!
# Elliptic regular elements of `T_x` from elliptic regular elements of `G_x`

Let `x ∈ GSpin(W)(F)` be semisimple, `T_x = torusOf x` and
`centProd : G'_x(F) × T_x(F) × T_x(F) → G_x(F)`, `(g', t₁, t₂) ↦ ι(g') · (t₁, incl t₂)`
(`GGP/DiagCentralizer.lean`), the decomposition `G_x = G'_x × G''_x`, `G''_x = H''_x × H''_x`,
`H''_x = T_x`, of Beuzart-Plessis, Astérisque 418, (11.1.1), p. 234.

* `mem_txEllRegSet_of`: a criterion for `t ∈ txEllRegSet x` (semisimple, abelian centralizer in
  `𝔱_x`, centralizer in `T_x(F)` contained in `C · F^×` for a compact `C`), which unfolds the
  presentation of `T_x(F)` inside `C(W)^×` used by `txEllRegSet`.
* `mem_txEllRegSet_snd_of_centProd_mem_ellRegSet`: if `y = centProd (g', t₁, t₂)` is elliptic
  regular in `G(F)` and `V` is not a hyperbolic plane, then `t₂` is elliptic regular in `T_x`.
  The proof reads `t₂` off the `V`-component `y_V = μ_V(g'_V) · incl t₂` of `y`, where
  `μ_V(g'_V)` acts on `V'_x = W'_x ⊕ Z` and `incl t₂` on `W''_x`:
  - *semisimple*: `P(y_V)` is semisimple (`isSemisimple_specP_of_isSS`) and agrees with `P(t₂)` on
    `W''_x` (`μ_V(g'_V)` fixes `W''_x ⊥ V'_x`); `P(t₂)` is the identity on `W'_x`, and
    `W = W'_x ⊕ W''_x`; so `P(t₂)` is semisimple, hence `t₂`
    (`isSS_of_isSemisimple_specP_baseChange`);
  - *regular*: `X ↦ (0, X)` maps the centralizer of `t₂` in `𝔱_x` into the centralizer of `y` in
    `𝔤`, which is abelian;
  - *elliptic*: `s ↦ (1, incl s)` maps the centralizer of `t₂` in `T_x(F)` into the centralizer of
    `y` in `G(F)`, which is compact modulo `A_G(F)`; as `V` is not a hyperbolic plane, the
    `V`-part of `A_G(F)` is the scalars, and `incl` is a closed embedding.
* `mem_txEllRegSet_fst_of_centProd_mem_ellRegSet`: the same for `t₁`, read off the
  `W`-component `y_W = μ_W(g'_W) · t₁`, when `W` is not a hyperbolic plane.  This hypothesis
  cannot be dropped from this argument: when `W` is a hyperbolic plane,
  `A_G(F) ⊇ GSpin(W)(F) × 1`, so `Z_G(y)/A_G(F)` says nothing about `t₁`.  The non-emptiness
  below therefore goes through `t₂` and needs only `V` not a hyperbolic plane.
* `txEllRegSet_nonempty`, `txEllRegSet_nonempty_of_mem_closure`: **for `x` semisimple with
  `diag x` elliptic in `G` (BP §1.1, p. 13), `T_x(F)` has an elliptic regular element**.  Since
  `A_{T_x} = G_m ≠ 1` here, `Γ_ani(T_x)` (BP §1.7, p. 33) is empty; `txEllRegSet x ≠ ∅` is the
  analogue of BP's `Γ_ani(H''_x) ≠ ∅` for the unitary group `H''_x`, where `A_{H''_x} = 1`.
  Indeed `diag x` commutes with an elliptic regular `y` (`IsEllipticSS`), and
  `y ∈ Z_G(diag x)(F) = range centProd` (`range_centProd`).  This is the converse of the remark
  in BP §11.1, p. 236, that `Γ(G_x, H_x) = ∅` unless `x ∈ G(F)_ell` "because otherwise
  `Γ_ani(H''_x) = ∅`".
-/

noncomputable section

open Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)}

/-- `T_x(F) → txAmb ⊆ C(W)^×` is continuous. -/
theorem continuous_txAmbEquiv : Continuous (d.txAmbEquiv x) :=
  Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _

/-- **A criterion for `t ∈ txEllRegSet x`**: `t` is semisimple in `C(W)`, the elements of `𝔱_x`
commuting with `t` commute with each other, and the centralizer of `t` in `T_x(F)` lies in
`C · F^×` for a compact `C ⊆ GSpin(W)(F)`. -/
theorem mem_txEllRegSet_of {t : ↥(d.torusOf x)}
    (hss : IsSS F (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hab : ∀ X₁ ∈ d.lieTx x, ∀ X₂ ∈ d.lieTx x,
      (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X₁ =
        X₁ * (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
      (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X₂ =
        X₂ * (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
      X₁ * X₂ = X₂ * X₁)
    (hC : ∃ C : Set ↥(GSpin d.QW), IsCompact C ∧ ∀ s : ↥(d.torusOf x), Commute s t →
      ∃ k ∈ C, ∃ c : Fˣ, (s : ↥(GSpin d.QW)) = k * scalarGSpin d.QW c) :
    t ∈ d.txEllRegSet x := by
  refine ⟨⟨hss, ?_⟩, ?_⟩
  · rw [isLieAbelian_iff_forall_commute]
    intro X₁ h₁ X₂ h₂
    rw [mem_lieCentralizer] at h₁ h₂
    exact hab X₁ h₁.1 X₂ h₂.1 h₁.2 h₂.2
  obtain ⟨C, hC, hCs⟩ := hC
  have hsc : ∀ c : Fˣ, scalarGSpin d.QW c ∈ d.torusOf x := fun c =>
    ⟨Subgroup.mem_centralizer_singleton_iff.2 (scalarGSpin_commute d.QW c x),
      fun w _ => by rw [specP_scalarGSpin_eq_one]; rfl⟩
  set e := d.txAmbEquiv x
  have hK : IsCompact (e '' (Subtype.val ⁻¹' C : Set ↥(d.torusOf x))) :=
    ((d.isClosed_torusOf x).isClosedEmbedding_subtypeVal.isCompact_preimage hC).image
      (d.continuous_txAmbEquiv)
  refine isCompact_image_mk_centralizer_of_forall_eq_mul _ _ hK fun u hu => ?_
  obtain ⟨s, rfl⟩ := e.surjective u
  obtain ⟨k, hk, c, hkc⟩ := hCs s (e.injective (by rw [map_mul, map_mul]; exact hu))
  have hkT : k ∈ d.torusOf x := by
    have : k = (s : ↥(GSpin d.QW)) * scalarGSpin d.QW c⁻¹ := by rw [hkc, map_inv]; group
    rw [this]
    exact mul_mem s.property (hsc _)
  set c' : ↥(d.torusOf x) := ⟨scalarGSpin d.QW c, hsc c⟩
  refine ⟨e ⟨k, hkT⟩, ⟨⟨k, hkT⟩, hk, rfl⟩, e c', ⟨c', ⟨c, rfl⟩, rfl⟩, fun r => ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := e.surjective r
    exact (show Commute c' r from Subtype.ext (scalarGSpin_commute d.QW c r)).map e
  · rw [← map_mul]
    exact congrArg e (Subtype.ext hkc)

variable {d} in
/-- `T_x(F) ≃ txAmb` is inducing (both carry the topology of `C(W)^×`). -/
theorem isInducing_txAmbEquiv : Topology.IsInducing (d.txAmbEquiv x) := by
  have hc : (fun t : ↥(d.torusOf x) => ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)) =
      Subtype.val ∘ (d.txAmbEquiv x) := rfl
  exact (Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal).1
    (hc ▸ Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)

variable {d} in
/-- **The centralizer of an elliptic regular `s ∈ T_x(F)` is compact modulo `F^×`**: there is a
compact `C ⊆ T_x(F)` with every `t ∈ T_x(F)` commuting with `s` of the form `k c`, `k ∈ C`, `c` a
scalar. -/
theorem exists_isCompact_of_mem_txEllRegSet {s : ↥(d.torusOf x)} (hs : s ∈ d.txEllRegSet x) :
    ∃ C : Set ↥(d.torusOf x), IsCompact C ∧ ∀ t : ↥(d.torusOf x), Commute t s →
      ∃ k ∈ C, ∃ c : Fˣ, (t : ↥(GSpin d.QW)) = k * scalarGSpin d.QW c := by
  set e := d.txAmbEquiv x
  have : LocallyCompactSpace ↥(d.txAmb x) := by
    have : IsClosed (d.txAmb x : Set (CliffordAlgebra d.QW)ˣ) := by
      have h := (isClosed_GSpin d.QW).isClosedEmbedding_subtypeVal.isClosedMap _
        (d.isClosed_torusOf x)
      convert h using 1
      exact Subgroup.coe_map _ _
    exact this.locallyCompactSpace
  obtain ⟨K, hK, hKs⟩ := QuotientGroup.exists_isCompact_subset_image_mk hs.2
  refine ⟨e ⁻¹' K, (isInducing_txAmbEquiv.isCompact_preimage_iff (by simp)).2 hK,
    fun t ht => ?_⟩
  have hct : e t ∈ Subgroup.centralizer ({e s} : Set ↥(d.txAmb x)) :=
    Subgroup.mem_centralizer_singleton_iff.2 (ht.map e)
  obtain ⟨k, hk, hky⟩ := hKs ⟨_, hct, rfl⟩
  obtain ⟨m, hm, hme⟩ := QuotientGroup.eq.1 hky
  have hkn : e t = k * e m := by
    change e m = k⁻¹ * e t at hme
    rw [hme]
    group
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 hm
  refine ⟨e.symm k, by simpa using hk, c, ?_⟩
  have : t = e.symm k * m := by
    apply e.injective
    rw [map_mul, e.apply_symm_apply, hkn]
  rw [this, Subgroup.coe_mul, ← hc]

/-! ## Semisimplicity in `T_x` -/

/-- `x ∈ T_x`. -/
private theorem self_mem_torusOf_aux : x ∈ d.torusOf x :=
  ⟨Subgroup.mem_centralizer_singleton_iff.2 rfl, fun v hv => by
    simpa [fixedSub, sub_eq_zero] using hv⟩

/-- `W = W'_x ⊕ W''_x` for semisimple `x`. -/
theorem isCompl_fixedSub_movedSub
    (hxss : IsSS F (((x : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    IsCompl (fixedSub x) (movedSub x) :=
  isCompl_fixedSub_movedSub_of_isSS x hxss

/-- **`t ∈ T_x` is semisimple once `P(t)` is semisimple on `W''_x`**, for semisimple `x`: `P(t)` is
the identity on `W'_x`, and `W = W'_x ⊕ W''_x`. -/
theorem isSS_of_isSemisimple_restrict_movedSub
    (hxss : IsSS F (((x : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (t : ↥(d.torusOf x))
    (h : Module.End.IsSemisimple ((specP d.QW (t : ↥(GSpin d.QW)) :
      (Fin d.m → F) →ₗ[F] (Fin d.m → F)).restrict
        fun _ hv => d.specP_mem_movedSub t.property hv)) :
    IsSS F (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
  set E : Module.End F (Fin d.m → F) :=
    (specP d.QW (t : ↥(GSpin d.QW)) : (Fin d.m → F) →ₗ[F] (Fin d.m → F))
  have hfix : ∀ v ∈ fixedSub x, E v = v := fun v hv => t.property.2 v hv
  have hfix' : ∀ v ∈ fixedSub x, E v ∈ fixedSub x := fun v hv => by rw [hfix v hv]; exact hv
  have hF : Module.End.IsSemisimple (E.restrict hfix') := by
    rw [show E.restrict hfix' = LinearMap.id from
      LinearMap.ext fun v => Subtype.ext (hfix v v.property)]
    exact Module.End.isSemisimple_id
  have hEss : E.IsSemisimple :=
    Module.End.isSemisimple_of_sup_eq_top hfix' _ (d.isCompl_fixedSub_movedSub hxss).sup_eq_top
      hF h
  exact isSS_of_isSemisimple_specP_baseChange d.nondeg _
    (IsomCent.isSemisimple_baseChange_algebraicClosure hEss)

variable (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-! ## The `V`-torus component -/

/-- **`t₂` is semisimple** if `centProd (g', t₁, t₂)` is, for semisimple `x`: on `W''_x`, `P(t₂)`
agrees with `P` of the `V`-component `μ_V(g'_V) · incl t₂` (`μ_V(g'_V)` fixes `W''_x ⊥ V'_x`),
which is semisimple. -/
theorem isSS_of_isSS_centProd_snd
    (hxss : IsSS F (((x : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G} {t₁ t₂ : ↥(d.torusOf x)}
    (hy : IsSS F (((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) :
    IsSS F (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
  have hyV : IsSS F (((d.snd (d.centProd hx (g', (t₁, t₂))) : ↥(GSpin d.QV)) :
      (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) :=
    isSS_algHom (AlgHom.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hy
  have hS := isSemisimple_specP_of_isSS d.QV _ hyV
  rw [snd_centProd] at hS
  refine d.isSS_of_isSemisimple_restrict_movedSub hxss t₂ ?_
  refine hS.of_injective ((LinearMap.inl F (Fin d.m → F) d.Z) ∘ₗ (movedSub x).subtype)
    (fun a c h => Subtype.ext (congrArg Prod.fst h)) (Eq.symm ?_)
  refine LinearMap.ext fun v => ?_
  have horth : ∀ w, QuadraticMap.polar d.QV (d.fixIsoV hx w)
      (specP d.QW (t₂ : ↥(GSpin d.QW)) v, 0) = 0 := fun w => by
    rw [fixIsoV_apply, QuadraticMap.polar_prod, QuadraticMap.polar_zero_right, add_zero]
    exact d.polar_fixIsoW_movedSub d.self_mem_torusOf_aux
      (d.specP_mem_movedSub t₂.property v.property) w.1
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.inl_apply,
    LinearMap.coe_restrict_apply, map_mul, LinearEquiv.coe_coe, mul_apply_eq_comp,
    specP_incl_inl]
  exact specP_map_apply_of_orth _ _ _ horth

/-- **The centralizer of `t₂` in `𝔱_x` is abelian** if `y = centProd (g', t₁, t₂)` has abelian
centralizer `𝔤_y`: `X ↦ (0, X)` maps the centralizer of `t₂` in `𝔱_x` injectively into `𝔤_y` (an
element of `𝔱_x` kills `W'_x`, so it commutes with `μ_V(C(V'_x))`). -/
theorem commute_of_isLieAbelian_centProd_snd {g' : ↥(d.restrictFix x hx).G}
    {t₁ t₂ : ↥(d.torusOf x)}
    (hy : IsLieAbelian ↥(lieCentralizer d.lie
      (((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)))
    {X₁ X₂ : CliffordAlgebra d.QW} (h₁ : X₁ ∈ d.lieTx x) (h₂ : X₂ ∈ d.lieTx x)
    (hc₁ : (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X₁ =
      X₁ * (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hc₂ : (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X₂ =
      X₂ * (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    X₁ * X₂ = X₂ * X₁ := by
  set j := QuadraticMap.Isometry.inl d.QW d.QZ
  set y := d.centProd hx (g', (t₁, t₂))
  have hmem : ∀ X ∈ d.lieTx x,
      (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X =
        X * (((t₂ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
      ((0, CliffordAlgebra.map j X) : d.ambient) ∈
        lieCentralizer d.lie (((y : ↥d.G) : d.ambientˣ) : d.ambient) := by
    intro X hX hXt
    have hXg : CliffordAlgebra.map j X ∈ gspin d.QV := map_mem_gspin_of_isNondeg j d.nondeg hX.1
    refine mem_lieCentralizer.2 ⟨⟨zero_mem _, hXg⟩, Prod.ext (by simp) ?_⟩
    have hy2 : (((y : ↥d.G) : d.ambientˣ) : d.ambient).2 =
        (((d.snd y : ↥(GSpin d.QV)) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) := rfl
    rw [Prod.snd_mul, Prod.snd_mul, hy2, snd_centProd]
    simp only [Subgroup.coe_mul, Units.val_mul]
    have hb : Commute (CliffordAlgebra.map j X)
        (((GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV
          ((d.restrictFix x hx).snd g') : ↥(GSpin d.QV)) : (CliffordAlgebra d.QV)ˣ) :
          CliffordAlgebra d.QV) := by
      rw [GSpin.coe_map]
      refine commute_map_of_commute_ι _ (fun v => ?_) _
      have hw : Commute X (CliffordAlgebra.ι d.QW (d.fixIsoW x v.1)) := by
        have := ι_adV hX.1 (d.fixIsoW x v.1)
        rw [hX.2.2 _ (d.fixIsoW_mem x v.1), map_zero] at this
        exact (sub_eq_zero.1 this.symm)
      have hz : Commute (CliffordAlgebra.map j X) (CliffordAlgebra.ι d.QV (0, v.2)) :=
        map_even_commute_ι j (by rw [← CliffordAlgebra.even_toSubmodule]; exact hX.1.1)
          fun w => by simp [j]
      have he : (d.fixIsoV hx v : d.V) = j (d.fixIsoW x v.1) + (0, v.2) := by
        rw [fixIsoV_apply]; simp [j]
      rw [he, map_add]
      refine Commute.add_right ?_ hz
      rw [← CliffordAlgebra.map_apply_ι j]
      exact hw.map (CliffordAlgebra.map j)
    have ht : Commute (CliffordAlgebra.map j X)
        (((d.incl (t₂ : ↥(GSpin d.QW)) : ↥(GSpin d.QV)) : (CliffordAlgebra d.QV)ˣ) :
          CliffordAlgebra d.QV) := by
      rw [incl, GSpin.coe_map]
      exact (Commute.map (Commute.symm hXt) (CliffordAlgebra.map j))
    exact ((hb.mul_right ht).eq).symm
  have := isLieAbelian_iff_forall_commute.1 hy _ (hmem X₁ h₁ hc₁) _ (hmem X₂ h₂ hc₂)
  have h2 := congrArg Prod.snd this
  simp only [Prod.snd_mul, ← map_mul] at h2
  exact map_injective_of_injective j (injective_of_isNondeg j d.nondeg) h2

/-- **The centralizer of `t₂` in `T_x(F)` is compact modulo the scalars** if
`y = centProd (g', t₁, t₂)` is elliptic regular and `V` is not a hyperbolic plane:
`s ↦ (1, incl s)` maps it into `Z_G(y)(F) ⊆ K · A_G(F)`, the `V`-part of `A_G(F)` is the scalars,
and `incl` is a closed embedding. -/
theorem exists_isCompact_commute_of_centProd_mem_ellRegSet_snd (hV : ¬ IsHypPlane d.QV)
    {g' : ↥(d.restrictFix x hx).G} {t₁ t₂ : ↥(d.torusOf x)}
    (hy : d.centProd hx (g', (t₁, t₂)) ∈ ellipticRegularSet d.G d.lie d.AG) :
    ∃ C : Set ↥(GSpin d.QW), IsCompact C ∧ ∀ s : ↥(d.torusOf x), Commute s t₂ →
      ∃ k ∈ C, ∃ c : Fˣ, (s : ↥(GSpin d.QW)) = k * scalarGSpin d.QW c := by
  obtain ⟨KG, hKG, hKGs⟩ := QuotientGroup.exists_isCompact_subset_image_mk (H := d.AG) hy.2
  have hemb : IsClosedEmbedding d.incl := GSpin.isClosedEmbedding_map _ d.nondeg
  refine ⟨d.incl ⁻¹' (d.snd '' KG), hemb.isCompact_preimage (hKG.image d.continuous_snd),
    fun s hs => ?_⟩
  have hmem : d.torusPairHom (1, s) ∈
      Subgroup.centralizer ({d.centProd hx (g', (t₁, t₂))} : Set ↥d.G) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h1 := (d.commute_fixEmbed_torusPairHom hx g' (1, s)).symm
    have h2 : Commute (d.torusPairHom ((1, s) : ↥(d.torusOf x) × ↥(d.torusOf x)))
        (d.torusPairHom (t₁, t₂)) :=
      (show Commute ((1, s) : ↥(d.torusOf x) × ↥(d.torusOf x)) (t₁, t₂) from
        Prod.ext (by simp) hs.eq).map _
    exact (h1.mul_right h2).eq
  obtain ⟨k, hk, hky⟩ := hKGs ⟨_, hmem, rfl⟩
  obtain ⟨p, hp, hpe⟩ := QuotientGroup.eq.1 hky
  have he : d.torusPairHom (1, s) = k * d.pair p := by rw [hpe]; group
  have hp2 := hp.2
  rw [splitCentralGSpin, ite_eq_right_of_eq_false _ _ (eq_false hV)] at hp2
  obtain ⟨c, hc⟩ := hp2
  have hs2 : d.incl (s : ↥(GSpin d.QW)) = d.snd k * scalarGSpin d.QV c := by
    have := congrArg d.snd he
    rw [map_mul, snd_pair, ← hc] at this
    exact this
  refine ⟨(s : ↥(GSpin d.QW)) * scalarGSpin d.QW c⁻¹, ⟨k, hk, ?_⟩, c, by rw [map_inv]; group⟩
  rw [map_mul, hs2, incl_scalarGSpin, map_inv, mul_inv_cancel_right]

/-- **The `V`-torus component of an elliptic regular element of `G_x` is elliptic regular**: if
`y = centProd (g', t₁, t₂) = ι(g') · (t₁, incl t₂)` is elliptic regular in `G(F)`, `x` is
semisimple and `V` is not a hyperbolic plane, then `t₂ ∈ txEllRegSet x`. -/
theorem mem_txEllRegSet_snd_of_centProd_mem_ellRegSet (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F (((x : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G} {t₁ t₂ : ↥(d.torusOf x)}
    (hy : d.centProd hx (g', (t₁, t₂)) ∈ ellipticRegularSet d.G d.lie d.AG) :
    t₂ ∈ d.txEllRegSet x :=
  d.mem_txEllRegSet_of (d.isSS_of_isSS_centProd_snd hx hxss hy.1.1)
    (fun _ h₁ _ h₂ hc₁ hc₂ => d.commute_of_isLieAbelian_centProd_snd hx hy.1.2 h₁ h₂ hc₁ hc₂)
    (d.exists_isCompact_commute_of_centProd_mem_ellRegSet_snd hx hV hy)

/-! ## The `W`-torus component -/

/-- **`t₁` is semisimple** if `centProd (g', t₁, t₂)` is, for semisimple `x`: on `W''_x`, `P(t₁)`
agrees with `P` of the `W`-component `μ_W(g'_W) · t₁` (`μ_W(g'_W)` fixes `W''_x ⊥ W'_x`). -/
theorem isSS_of_isSS_centProd_fst
    (hxss : IsSS F (((x : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G} {t₁ t₂ : ↥(d.torusOf x)}
    (hy : IsSS F (((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) :
    IsSS F (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
  have hyW : IsSS F (((d.fst (d.centProd hx (g', (t₁, t₂))) : ↥(GSpin d.QW)) :
      (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    isSS_algHom (AlgHom.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hy
  have hS := isSemisimple_specP_of_isSS d.QW _ hyW
  rw [fst_centProd] at hS
  refine d.isSS_of_isSemisimple_restrict_movedSub hxss t₁ ?_
  refine hS.of_injective (movedSub x).subtype Subtype.val_injective (Eq.symm ?_)
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.coe_restrict_apply, map_mul,
    LinearEquiv.coe_coe, mul_apply_eq_comp]
  exact specP_map_apply_of_orth _ _ _ fun w => d.polar_fixIsoW_movedSub d.self_mem_torusOf_aux
    (d.specP_mem_movedSub t₁.property v.property) w

/-- **The centralizer of `t₁` in `𝔱_x` is abelian** if `y = centProd (g', t₁, t₂)` has abelian
centralizer `𝔤_y`: `X ↦ (X, 0)` maps the centralizer of `t₁` in `𝔱_x` injectively into `𝔤_y`. -/
theorem commute_of_isLieAbelian_centProd_fst {g' : ↥(d.restrictFix x hx).G}
    {t₁ t₂ : ↥(d.torusOf x)}
    (hy : IsLieAbelian ↥(lieCentralizer d.lie
      (((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)))
    {X₁ X₂ : CliffordAlgebra d.QW} (h₁ : X₁ ∈ d.lieTx x) (h₂ : X₂ ∈ d.lieTx x)
    (hc₁ : (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X₁ =
      X₁ * (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hc₂ : (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X₂ =
      X₂ * (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    X₁ * X₂ = X₂ * X₁ := by
  set y := d.centProd hx (g', (t₁, t₂))
  have hmem : ∀ X ∈ d.lieTx x,
      (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X =
        X * (((t₁ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
      ((X, 0) : d.ambient) ∈ lieCentralizer d.lie (((y : ↥d.G) : d.ambientˣ) : d.ambient) := by
    intro X hX hXt
    refine mem_lieCentralizer.2 ⟨⟨hX.1, zero_mem _⟩, Prod.ext ?_ (by simp)⟩
    have hy1 : (((y : ↥d.G) : d.ambientˣ) : d.ambient).1 =
        (((d.fst y : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := rfl
    rw [Prod.fst_mul, Prod.fst_mul, hy1, fst_centProd]
    simp only [Subgroup.coe_mul, Units.val_mul]
    have hb : Commute X
        (((GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg
          ((d.restrictFix x hx).fst g') : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW) := by
      rw [GSpin.coe_map]
      refine commute_map_of_commute_ι _ (fun v => ?_) _
      have := ι_adV hX.1 (d.fixIsoW x v)
      rw [hX.2.2 _ (d.fixIsoW_mem x v), map_zero] at this
      exact (sub_eq_zero.1 this.symm)
    exact ((hb.mul_right (Commute.symm hXt)).eq).symm
  have := isLieAbelian_iff_forall_commute.1 hy _ (hmem X₁ h₁ hc₁) _ (hmem X₂ h₂ hc₂)
  simpa only [Prod.fst_mul] using congrArg Prod.fst this

/-- **The centralizer of `t₁` in `T_x(F)` is compact modulo the scalars** if
`y = centProd (g', t₁, t₂)` is elliptic regular and `W` is not a hyperbolic plane:
`s ↦ (s, 1)` maps it into `Z_G(y)(F) ⊆ K · A_G(F)`, and the `W`-part of `A_G(F)` is the
scalars. -/
theorem exists_isCompact_commute_of_centProd_mem_ellRegSet_fst (hW : ¬ IsHypPlane d.QW)
    {g' : ↥(d.restrictFix x hx).G} {t₁ t₂ : ↥(d.torusOf x)}
    (hy : d.centProd hx (g', (t₁, t₂)) ∈ ellipticRegularSet d.G d.lie d.AG) :
    ∃ C : Set ↥(GSpin d.QW), IsCompact C ∧ ∀ s : ↥(d.torusOf x), Commute s t₁ →
      ∃ k ∈ C, ∃ c : Fˣ, (s : ↥(GSpin d.QW)) = k * scalarGSpin d.QW c := by
  obtain ⟨KG, hKG, hKGs⟩ := QuotientGroup.exists_isCompact_subset_image_mk (H := d.AG) hy.2
  refine ⟨d.fst '' KG, hKG.image d.continuous_fst, fun s hs => ?_⟩
  have hmem : d.torusPairHom (s, 1) ∈
      Subgroup.centralizer ({d.centProd hx (g', (t₁, t₂))} : Set ↥d.G) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h1 := (d.commute_fixEmbed_torusPairHom hx g' (s, 1)).symm
    have h2 : Commute (d.torusPairHom ((s, 1) : ↥(d.torusOf x) × ↥(d.torusOf x)))
        (d.torusPairHom (t₁, t₂)) :=
      (show Commute ((s, 1) : ↥(d.torusOf x) × ↥(d.torusOf x)) (t₁, t₂) from
        Prod.ext hs.eq (by simp)).map _
    exact (h1.mul_right h2).eq
  obtain ⟨k, hk, hky⟩ := hKGs ⟨_, hmem, rfl⟩
  obtain ⟨p, hp, hpe⟩ := QuotientGroup.eq.1 hky
  have he : d.torusPairHom (s, 1) = k * d.pair p := by rw [hpe]; group
  have hp1 := hp.1
  rw [splitCentralGSpin, ite_eq_right_of_eq_false _ _ (eq_false hW)] at hp1
  obtain ⟨c, hc⟩ := hp1
  refine ⟨d.fst k, ⟨k, hk, rfl⟩, c, ?_⟩
  have := congrArg d.fst he
  rw [map_mul, fst_pair, ← hc] at this
  exact this

/-- **The `W`-torus component of an elliptic regular element of `G_x` is elliptic regular**
when `W` is not a hyperbolic plane (mirror of `mem_txEllRegSet_snd_of_centProd_mem_ellRegSet`). -/
theorem mem_txEllRegSet_fst_of_centProd_mem_ellRegSet (hW : ¬ IsHypPlane d.QW)
    (hxss : IsSS F (((x : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G} {t₁ t₂ : ↥(d.torusOf x)}
    (hy : d.centProd hx (g', (t₁, t₂)) ∈ ellipticRegularSet d.G d.lie d.AG) :
    t₁ ∈ d.txEllRegSet x :=
  d.mem_txEllRegSet_of (d.isSS_of_isSS_centProd_fst hx hxss hy.1.1)
    (fun _ h₁ _ h₂ hc₁ hc₂ => d.commute_of_isLieAbelian_centProd_fst hx hy.1.2 h₁ h₂ hc₁ hc₂)
    (d.exists_isCompact_commute_of_centProd_mem_ellRegSet_fst hx hW hy)

/-! ## Non-emptiness -/

omit hx in
/-- **`T_x(F)` has an elliptic regular element when `diag x` is elliptic** (BP Astérisque 418,
§1.1, p. 13, for "elliptic"; the converse of the remark in §11.1, p. 236, that `Γ(G_x, H_x) = ∅`
unless `x` is elliptic): for `x` semisimple, `V` not a hyperbolic plane and `diag x` commuting
with an elliptic regular `y` (`IsEllipticSS`), write `y = centProd (g', t₁, t₂)`
(`range_centProd`); then `t₂ ∈ txEllRegSet x`. -/
theorem txEllRegSet_nonempty (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F (((x : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.IsEllipticSS (d.diag x)) : (d.txEllRegSet x).Nonempty := by
  obtain ⟨-, y, hy, hxy⟩ := hell
  have hx := isNondeg_fixedSub_of_isSS d.nondeg x hxss
  have hmem : y ∈ (d.centProd hx).range := by
    rw [d.range_centProd hx hxss, Subgroup.mem_centralizer_singleton_iff]
    exact hxy.symm
  obtain ⟨⟨g', t₁, t₂⟩, rfl⟩ := hmem
  exact ⟨t₂, d.mem_txEllRegSet_snd_of_centProd_mem_ellRegSet hx hV hxss hy⟩

omit hx in
/-- `txEllRegSet_nonempty` under the hypothesis of Thesis Prop 12.3.1 (BP Prop 11.6.1): `diag x`
in the closure of the elliptic regular set (`isEllipticSS_diag_of_mem_closure`). -/
theorem txEllRegSet_nonempty_of_mem_closure [IsUltrametricDist F] (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F (((x : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet) : (d.txEllRegSet x).Nonempty :=
  d.txEllRegSet_nonempty hV hxss (d.isEllipticSS_diag_of_mem_closure hxss hell)

end GGPData

end GSpinGGP
