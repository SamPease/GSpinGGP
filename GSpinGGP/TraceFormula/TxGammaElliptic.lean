/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.TorusPair
import GSpinGGP.TraceFormula.GeomDescentDomain
import GSpinGGP.TraceFormula.TxEllRegular
import GSpinGGP.TraceFormula.TxEllTorus

/-!
# `Γ(G,H)` near `x` and the elliptic maximal tori of `T_x`

Let `x ∈ GSpin(W)(F)` be semisimple, `T_x = torusOf x`, and let `u ∈ T_x(F)` be near `x`, in the
sense that `W'_u = W'_x` and `Z(u) ⊆ Z(x)`.

* `torusOf_eq_inf_centralizer`: `T_u = T_x ∩ Z(u)`.
* `isGammaElt_iff_mem_txEllRegSet`: `u ∈ Γ(G,H)` if and only if `u` is elliptic regular in `T_x`.
* `IsGeomDescentDomain.isGammaElt_iff_mem_txEllRegSet`: the same for `u` in the set `U` of a
  geometric descent domain.
* `inf_centralizer_eq_torusOf_of_commute`: an elliptic maximal torus `T_x ∩ Z(u₀)` of `T_x` which
  contains such a `u ∈ Γ(G,H)` is `T_u`.  Here `u₀` need not be near `x`.
-/

noncomputable section

open CliffordAlgebra Topology
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- **`T_u = T_x ∩ Z(u)`** for `u ∈ T_x(F)` near `x`: `W'_u = W'_x` and `Z(u) ⊆ Z(x)` in
`GSpin(W)(F)`.

Unified (the proof uses nothing about `F`). -/
theorem torusOf_eq_inf_centralizer {u : ↥(GSpin d.QW)}
    (hfix : fixedSub u = fixedSub x) (hcent : ∀ g, Commute g u → Commute g x) :
    d.torusOf u = d.torusOf x ⊓ Subgroup.centralizer {u} := by
  unfold torusOf
  rw [hfix]
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => ⟨⟨(hcent g h.1).eq, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

variable [IsUltrametricDist F]

/-- **The elements of `Γ(G,H)` near `x` are the elliptic regular elements of `T_x`**
(Beuzart-Plessis, Astérisque 418, §11.1, p. 236, and the proof of Prop. 11.6.1, p. 252): for
`u ∈ T_x(F)` with `W'_u = W'_x` and `Z(u) ⊆ Z(x)`, `u ∈ Γ(G,H)` if and only if `u` is elliptic
regular in `T_x`.

* `→`: the moved part of the Lie centralizer of `u` is abelian (`movedPartAbelian_of_isGammaElt`)
  and contains the centralizer of `u` in `𝔱_x`; `T_u = T_x ∩ Z(u)` is compact modulo `F^×`.
* `←`: an `X` in the moved part at `u` has the commutant of a point of `T_u`
  (`exists_mem_torusOf_commute_iff`), so it commutes with `x`, i.e. `X ∈ 𝔱_x`.  Hence the moved part
  at `u` is abelian, and `T_u` is commutative (`commute_torusOf_of_commute_of_movedPartAbelian`).

Non-archimedean only through the binders of `GGP/MovedCentralizer.lean`; the real counterpart is the
same statement. -/
theorem isGammaElt_iff_mem_txEllRegSet {u : ↥(d.torusOf x)}
    (hfix : fixedSub (u : ↥(GSpin d.QW)) = fixedSub x)
    (hcent : ∀ g, Commute g (u : ↥(GSpin d.QW)) → Commute g x) :
    d.IsGammaElt u ↔ u ∈ d.txEllRegSet x := by
  have hT := torusOf_eq_inf_centralizer hfix hcent
  constructor
  · -- `→`: `u` is regular in `T_x`, and `T_x ∩ Z(u) = T_u` is compact modulo `F^×`
    intro hu
    have hA := movedPartAbelian_of_isGammaElt d u hu
    have hmov : ∀ X ∈ d.lieTx x, ∀ v ∈ fixedSub (u : ↥(GSpin d.QW)),
        ⁅X, CliffordAlgebra.ι d.QW v⁆ = 0 := fun X hX v hv => by
      rw [Ring.lie_def, ← ι_adV hX.1, hX.2.2 v (hfix ▸ hv), map_zero]
    refine mem_txEllRegSet_of d hu.1 (fun X₁ h₁ X₂ h₂ hc₁ hc₂ => ?_) ?_
    · have := hA X₁ (mem_lieCentralizer.2 ⟨h₁.1, hc₁⟩) X₂ (mem_lieCentralizer.2 ⟨h₂.1, hc₂⟩)
        (hmov X₁ h₁) (hmov X₂ h₂)
      rwa [Ring.lie_def, sub_eq_zero] at this
    · have := hu.2.2
      have : LocallyCompactSpace ↥(GSpin d.QW) := (isClosed_GSpin d.QW).locallyCompactSpace
      have : LocallyCompactSpace ↥(d.torusOf (u : ↥(GSpin d.QW))) :=
        (d.isClosed_torusOf _).locallyCompactSpace
      obtain ⟨K, hK, hKs⟩ := exists_isCompact_subset_mul_of_isCompact_image_mk
        (d.scalarsIn (d.torusOf (u : ↥(GSpin d.QW)))) (s := Set.univ)
        (by rw [Set.image_univ, Set.range_eq_univ.2 QuotientGroup.mk_surjective]
            exact isCompact_univ)
      refine ⟨Subtype.val '' K, hK.image continuous_subtypeVal, fun s hs => ?_⟩
      have hsT : (s : ↥(GSpin d.QW)) ∈ d.torusOf (u : ↥(GSpin d.QW)) := by
        rw [hT]
        exact ⟨s.2, Subgroup.mem_centralizer_singleton_iff.2 (congrArg Subtype.val hs.eq)⟩
      obtain ⟨k, hk, n, hn, hkn⟩ := hKs ⟨s, hsT⟩ trivial
      obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 hn
      exact ⟨k, ⟨k, hk, rfl⟩, c, by rw [hc]; exact congrArg Subtype.val hkn⟩
  · -- `←`: the moved part at `u` is contained in `𝔱_x`, hence abelian
    intro hu
    have hss : IsSS F (((u : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
      hu.1.1
    have hab := isLieAbelian_iff_forall_commute.1 hu.1.2
    have hA : MovedPartAbelian d.QW (u : ↥(GSpin d.QW)) := by
      have key : ∀ X ∈ lieCentralizer (gspin d.QW)
          (((u : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
          (∀ v ∈ fixedSub (u : ↥(GSpin d.QW)), ⁅X, CliffordAlgebra.ι d.QW v⁆ = 0) →
          X ∈ lieCentralizer (d.lieTx x)
            (((u : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
        intro X hX hXf
        have hX' := mem_lieCentralizer.1 hX
        obtain ⟨g, hgT, hg, -⟩ := exists_mem_torusOf_commute_iff d hX'.1 hX'.2 hXf
        have hgx : Commute g x := hcent g (Subgroup.mem_centralizer_singleton_iff.1 hgT.1)
        have hxX : Commute ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) X :=
          (hg _).1 (congrArg (fun k : ↥(GSpin d.QW) =>
            ((k : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) hgx.symm.eq)
        refine mem_lieCentralizer.2 ⟨⟨hX'.1, hxX.symm.eq, fun w hw => ?_⟩, hX'.2⟩
        apply CliffordAlgebra.ι_injective d.QW
        rw [ι_adV hX'.1, map_zero, ← Ring.lie_def]
        exact hXf w (hfix.symm ▸ hw)
      intro X hX Y hY hXf hYf
      rw [Ring.lie_def, sub_eq_zero]
      exact hab X (key X hX hXf) Y (key Y hY hYf)
    refine ⟨hss, fun a ha b hb => ?_, ?_⟩
    · exact (commute_torusOf_of_commute_of_movedPartAbelian hss hA
        (Subgroup.mem_centralizer_singleton_iff.1 ha.1) hb).eq
    · -- `T_u / F^×` is the image of a compact set
      obtain ⟨C, hC, hCs⟩ := exists_isCompact_of_mem_txEllRegSet hu
      set T := d.torusOf (u : ↥(GSpin d.QW))
      have hK : IsCompact (Subtype.val ⁻¹' (Subtype.val '' C) : Set ↥T) :=
        (d.isClosed_torusOf _).isClosedEmbedding_subtypeVal.isCompact_preimage
          (hC.image continuous_subtypeVal)
      refine ⟨?_⟩
      convert hK.image (QuotientGroup.continuous_mk (N := d.scalarsIn T))
      refine (Set.eq_univ_of_forall fun q => ?_).symm
      induction q using QuotientGroup.induction_on with | H t => ?_
      have ht : (t : ↥(GSpin d.QW)) ∈ d.torusOf x ⊓ Subgroup.centralizer {(u : ↥(GSpin d.QW))} :=
        hT ▸ t.2
      obtain ⟨k, hk, c, hkc⟩ := hCs ⟨t, ht.1⟩
        (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 ht.2))
      have hcT : scalarGSpin d.QW c ∈ T :=
        ⟨Subgroup.mem_centralizer_singleton_iff.2 (scalarGSpin_commute d.QW c _),
          fun w _ => by rw [specP_scalarGSpin_eq_one]; rfl⟩
      have hkT : (k : ↥(GSpin d.QW)) ∈ T := by
        have : (k : ↥(GSpin d.QW)) = t * (scalarGSpin d.QW c)⁻¹ :=
          eq_mul_inv_of_mul_eq hkc.symm
        rw [this]; exact T.mul_mem t.2 (T.inv_mem hcT)
      refine ⟨⟨k, hkT⟩, ⟨k, hk, rfl⟩, QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ⟨c, ?_⟩)⟩
      change _ = (k : ↥(GSpin d.QW))⁻¹ * (t : ↥(GSpin d.QW))
      rw [eq_inv_mul_iff_mul_eq]; exact hkc.symm

/-- **`Z(u) ⊆ Z(x)`** in `GSpin(W)(F)` for `u ∈ U ∩ T_x(F)`, `U` the second set of a geometric
descent domain: `IsGeomDescentDomain.transport` at `y' = 1`, applied to `diag g`.

Non-archimedean, as `IsGeomDescentDomain`; the real counterpart is the same clause for the domains
of the real descent. -/
theorem IsGeomDescentDomain.commute_of_commute {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
    {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)} {Ω : Set ↥d.G}
    (h : d.IsGeomDescentDomain hx ω' U Ω) {u : ↥(GSpin d.QW)} (hu : u ∈ U)
    (huT : u ∈ d.torusOf x) {g : ↥(GSpin d.QW)} (hg : Commute g u) : Commute g x := by
  have h1 := (h.transport 1 u hu huT (by rw [map_one]; exact h.one_mem)).1 (d.diag g)
    (by rw [map_one, one_mul, ← map_mul, ← map_mul, hg.eq])
  rw [← map_mul, ← map_mul] at h1
  exact congrArg d.fst h1

/-- `isGammaElt_iff_mem_txEllRegSet` for `u ∈ U ∩ T_x(F)`, `U` the second set of a geometric descent
domain (non-archimedean, as `IsGeomDescentDomain`). -/
theorem IsGeomDescentDomain.isGammaElt_iff_mem_txEllRegSet
    {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
    {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)} {Ω : Set ↥d.G}
    (h : d.IsGeomDescentDomain hx ω' U Ω) {u : ↥(d.torusOf x)} (hu : (u : ↥(GSpin d.QW)) ∈ U) :
    d.IsGammaElt u ↔ u ∈ d.txEllRegSet x :=
  GGPData.isGammaElt_iff_mem_txEllRegSet (h.fix _ hu u.2).1 fun _ => h.commute_of_commute hu u.2

/-! ## Elliptic maximal tori through a point of `Γ(G,H)` near `x` -/

set_option hygiene false in
local notation "Kb" => AlgebraicClosure F

set_option hygiene false in
local notation "Qb" => d.QW.baseChange (AlgebraicClosure F)

/-- **An elliptic maximal torus of `T_x` through a point `u ∈ Γ(G,H)` near `x` is `T_u`**: if
`u₀ ∈ T_x(F)` is elliptic regular and commutes with `u`, then `T_x ∩ Z(u₀) = T_u`.

Proof.  `T_u` is commutative and contains `x`, `u₀`, so `T_u ⊆ T_x ∩ Z(u₀)`.  Conversely, over `F̄`
take the hyperbolic frame `eᵢ, fᵢ` of `u` (`exists_hypFrame_torusFbar`), in which `P(x)` and `P(u₀)`
are diagonal.  The centralizer of `u₀` in `𝔱_x` is abelian, also over `F̄`
(`commute_baseChange_of_commute_pair`), and contains the regular diagonal maps of the frame; so it
contains no nonzero `polar(b, ·) a − polar(a, ·) b` for two vectors `a`, `b` of the frame which are
not of the form `eᵢ`, `fᵢ`, which says that the pairs of eigenvalues of `P(x)`, `P(u₀)` are distinct
up to inversion (`Steinberg.eigenvalues_ne_of_commute_diag`).  By
`Steinberg.mem_hypTorus_of_commute_pair`, `P(s)` lies in the torus of the frame for
`s ∈ T_x ∩ Z(u₀)`, so `s` commutes with `u`.

Non-archimedean only through the binders of `GGP/TorusFrame.lean`; the real counterpart is the same
statement. -/
theorem inf_centralizer_eq_torusOf_of_commute {u u₀ : ↥(d.torusOf x)}
    (hfix : fixedSub (u : ↥(GSpin d.QW)) = fixedSub x)
    (hcent : ∀ g, Commute g (u : ↥(GSpin d.QW)) → Commute g x)
    (hu : d.IsGammaElt u) (hu₀ : u₀ ∈ d.txEllRegSet x) (h : Commute u u₀) :
    d.torusOf x ⊓ Subgroup.centralizer {(u₀ : ↥(GSpin d.QW))} = d.torusOf u := by
  have hT := torusOf_eq_inf_centralizer hfix hcent
  have hu' : Commute (u : ↥(GSpin d.QW)) u₀ := congrArg Subtype.val h.eq
  have hu₀T : (u₀ : ↥(GSpin d.QW)) ∈ d.torusOf (u : ↥(GSpin d.QW)) := by
    rw [hT]; exact ⟨u₀.2, Subgroup.mem_centralizer_singleton_iff.2 hu'.symm.eq⟩
  have hxT : x ∈ d.torusOf (u : ↥(GSpin d.QW)) := by
    rw [hT]
    exact ⟨d.self_mem_torusOf x,
      Subgroup.mem_centralizer_singleton_iff.2
        (Subgroup.mem_centralizer_singleton_iff.1 u.2.1).symm⟩
  refine le_antisymm (fun s hs => ?_) fun s hs => ?_
  swap
  · rw [hT] at hs
    exact ⟨hs.1, Subgroup.mem_centralizer_singleton_iff.2 (hu.2.1 s (hT ▸ hs) _ hu₀T).eq⟩
  have hsx : Commute s x := Subgroup.mem_centralizer_singleton_iff.1 hs.1.1
  have hsu₀ : Commute s u₀ := Subgroup.mem_centralizer_singleton_iff.1 hs.2
  rw [hT]
  refine ⟨hs.1, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
  -- the frame of `u` over `F̄`; `P(x)` and `P(u₀)` are diagonal in it
  obtain ⟨n, e, f, hF, hTor⟩ := exists_hypFrame_torusFbar (u : ↥(GSpin d.QW)) hu
  have hE : Module.End.eigenspace (specP Qb (bcGSpin d.QW (u : ↥(GSpin d.QW))) :
      Kb ⊗[F] (Fin d.m → F) →ₗ[Kb] _) 1 =
      Module.End.eigenspace (specP Qb (bcGSpin d.QW x) : Kb ⊗[F] (Fin d.m → F) →ₗ[Kb] _) 1 := by
    rw [eigenspace_bc_one, eigenspace_bc_one, hfix]
  rw [hE] at hF hTor
  obtain ⟨-, μ, hμ⟩ : specP Qb (bcGSpin d.QW x) ∈ hypTorus _ e f := by
    rw [← hTor]; exact ⟨_, bcGSpin_mem_torusFbar hxT, rfl⟩
  obtain ⟨hu₀W, ν, hν⟩ : specP Qb (bcGSpin d.QW (u₀ : ↥(GSpin d.QW))) ∈ hypTorus _ e f := by
    rw [← hTor]; exact ⟨_, bcGSpin_mem_torusFbar hu₀T, rfl⟩
  -- the centralizer of `u₀` in `𝔱_x` is abelian over `F̄`
  have hab := isLieAbelian_iff_forall_commute.1 hu₀.1.2
  have hLb : ∀ Y₁ Y₂ : Module.End Kb (Kb ⊗[F] (Fin d.m → F)), (bform Qb).IsSkewAdjoint Y₁ →
      (bform Qb).IsSkewAdjoint Y₂ →
      Commute (specP Qb (bcGSpin d.QW x) : _ →ₗ[Kb] _) Y₁ →
      Commute (specP Qb (bcGSpin d.QW x) : _ →ₗ[Kb] _) Y₂ →
      Commute (specP Qb (bcGSpin d.QW (u₀ : ↥(GSpin d.QW))) : _ →ₗ[Kb] _) Y₁ →
      Commute (specP Qb (bcGSpin d.QW (u₀ : ↥(GSpin d.QW))) : _ →ₗ[Kb] _) Y₂ →
      (∀ w ∈ Module.End.eigenspace (specP Qb (bcGSpin d.QW x) : _ →ₗ[Kb] _) 1, Y₁ w = 0) →
      (∀ w ∈ Module.End.eigenspace (specP Qb (bcGSpin d.QW x) : _ →ₗ[Kb] _) 1, Y₂ w = 0) →
      Commute Y₁ Y₂ := by
    intro Y₁ Y₂ hs₁ hs₂ hx₁ hx₂ hy₁ hy₂ hf₁ hf₂
    rw [specP_bcGSpin] at hx₁ hx₂ hy₁ hy₂ hf₁ hf₂
    have hmem : ∀ X ∈ gspin d.QW, Commute ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) X →
        Commute (((u₀ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) X →
        (∀ v ∈ fixedSub x, Commute X (ι d.QW v)) → X ∈ lieCentralizer (d.lieTx x)
          (((u₀ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
      fun X hX hXx hXu hXf => mem_lieCentralizer.2 ⟨⟨hX, hXx.symm.eq, fun w hw => by
        rw [adV_apply, (hXf w hw).eq, sub_self, map_zero]⟩, hXu⟩
    exact commute_baseChange_of_commute_pair d.nondeg x (u₀ : ↥(GSpin d.QW)) (fixedSub x)
      (fun X hX X' hX' h1 h2 h3 h1' h2' h3' =>
        hab X (hmem X hX h1 h2 h3) X' (hmem X' hX' h1' h2' h3'))
      hs₁ hs₂ hx₁ hx₂ hy₁ hy₂ (fun _ hw => hf₁ _ (tmul_mem_eigenspace_baseChange_one x hw))
      (fun _ hw => hf₂ _ (tmul_mem_eigenspace_baseChange_one x hw))
  obtain ⟨h1, h2⟩ := Steinberg.eigenvalues_ne_of_commute_diag (isNondeg_baseChange _ d.nondeg)
    hF hμ hu₀W hν hLb
  -- `P(s)` lies in the torus of the frame, which is `P(T_u(F̄))`
  have hsT : specP Qb (bcGSpin d.QW s) ∈ hypTorus _ e f :=
    Steinberg.mem_hypTorus_of_commute_pair (isNondeg_baseChange _ d.nondeg) hF hμ hν h1 h2
      (hsx.map _) (hsu₀.map _) fun w hw => (bcGSpin_mem_torusFbar hs.1).2 w
        (by rwa [eigenspace_bc_one] at hw)
  rw [← hTor] at hsT
  obtain ⟨g, hg, hgs⟩ := hsT
  obtain ⟨c, hc⟩ := exists_eq_mul_scalarGSpin_of_specP_eq (isNondeg_baseChange _ d.nondeg) hgs.symm
  have hcomm : Commute (bcGSpin d.QW s) (bcGSpin d.QW (u : ↥(GSpin d.QW))) := by
    rw [hc]
    exact (show Commute g _ from Subtype.ext hg.1.eq).mul_left
      ((scalarGSpin_mem_center _ c).comm _)
  exact bcGSpin_injective d.QW (by rw [map_mul, map_mul, hcomm.eq])

end GGPData

end GSpinGGP
