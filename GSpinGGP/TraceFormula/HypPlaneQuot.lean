/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LuoTransfer
import GSpinGGP.TraceFormula.W1Lie
import GSpinGGP.TraceFormula.LuoJLie
import GSpinGGP.TraceFormula.ExpIntertwine

/-!
# `G(F)/A_G(F) ≅ SO(V)(F)` when `W` is a hyperbolic plane

When `W` is a hyperbolic plane, `A_G = GSpin(W) × Z_V` (`splitCentralGSpin`), so the homomorphism
`G(F) → SO(V)(F)`, `(a, b) ↦ P(b)` (`toSOV`) has kernel exactly `A_G(F)` (the kernel of
`P : GSpin(V) → SO(V)` is the scalars, `ker_specP`) and is onto (Hilbert 90,
`Pbar_surjective`).  Hence `G(F)/A_G(F) ≅ SO(V)(F)` as topological groups
(`exists_continuousMulEquiv_toSOV`, by the open mapping theorem).  This is the first step of the
identification of `H(F)\G(F)/A_G(F)` with `U(F)SO(W)(F)\SO(V)(F)` used in the descent to the Lie
algebra when `W` is a hyperbolic plane (Thesis §12.4; Waldspurger 2010 §7.2).
`eventually_toSOV_eq_expA`: `P(e^X) = e^{ad X_V}` near `0`.
-/

noncomputable section

open Topology Filter

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- `G(F) → SO(V)(F)`, `(a, b) ↦ P(b)`: the second component of `toGbar`.  For `g = (t, g_V)` it
gives the same class in `U(F)SO(W)(F)\SO(V)(F)` as the map `Φ(t, g) = t⁻¹ g` of the descent when `W`
is a hyperbolic plane, since `P(t) ∈ SO(W)(F)`. -/
def toSOV : ↥d.G →* ↥d.luoOf.SOV :=
  (d.luoOf.unitSnd.comp d.toGbarU).codRestrict d.luoOf.SOV fun g => (d.toGbarU_mem g).2

theorem toSOV_val (g : ↥d.G) :
    (((d.toSOV g : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) =
      (specP d.QV (d.snd g)).toLinearMap := rfl

/-- `G(F) → SO(V)(F)` is continuous. -/
theorem continuous_toSOV : Continuous d.toSOV := by
  let ℓ : d.luoOf.Amb →ₗ[F] d.luoOf.EndV := d.luoOf.sndA.toLinearMap
  have hs : Continuous fun g : ↥d.G =>
      ((((d.luoOf.unitSnd (d.toGbarU g)) : (Module.End F d.luoOf.V)ˣ) : Module.End F d.luoOf.V) :
        d.luoOf.EndV) :=
    (IsModuleTopology.continuous_of_linearMap ℓ).comp d.continuous_toGbarU_val
  apply continuous_induced_rng.2
  show Continuous fun g => (d.luoOf.unitSnd (d.toGbarU g) : d.luoOf.EndVˣ)
  rw [Units.continuous_iff]
  refine ⟨hs, ?_⟩
  have : (fun g : ↥d.G => ((((d.luoOf.unitSnd (d.toGbarU g))⁻¹ : (Module.End F d.luoOf.V)ˣ) :
      Module.End F d.luoOf.V) : d.luoOf.EndV)) = (fun g : ↥d.G =>
        ((((d.luoOf.unitSnd (d.toGbarU g)) : (Module.End F d.luoOf.V)ˣ) :
          Module.End F d.luoOf.V) : d.luoOf.EndV)) ∘ (fun g => g⁻¹) := by
    funext g; simp [map_inv]
  rw [this]
  exact hs.comp continuous_inv

/-- **When `W` is a hyperbolic plane, the kernel of `G(F) → SO(V)(F)` is `A_G(F)`.** -/
theorem toSOV_eq_one_iff (hW : IsHypPlane d.QW) {g : ↥d.G} : d.toSOV g = 1 ↔ g ∈ d.AG := by
  constructor
  · intro h
    have hv := congrArg (fun u : ↥d.luoOf.SOV => ((u : d.luoOf.EndVˣ) : d.luoOf.EndV)) h
    simp only [toSOV_val, OneMemClass.coe_one, Units.val_one] at hv
    have h1 : specP d.QV (d.snd g) = 1 := LinearEquiv.toLinearMap_injective hv
    have hs : d.snd g ∈ (scalarGSpin d.QV).range := by
      rw [← ker_specP d.nondeg_QV]; exact h1
    obtain ⟨c, hc⟩ := hs
    refine ⟨(d.fst g, d.snd g), ⟨?_, ?_⟩, d.pair_fst_snd g⟩
    · show d.fst g ∈ splitCentralGSpin d.QW
      unfold splitCentralGSpin
      rw [ite_eq_left_of_eq_true _ _ (eq_true hW)]
      trivial
    · show d.snd g ∈ splitCentralGSpin d.QV
      rw [← hc]; exact scalarGSpin_mem_splitCentralGSpin d.QV c
  · intro hg
    have hV : ¬ IsHypPlane d.QV := fun h => by
      have h1 := h.1
      have h2 := hW.1
      simp only [GGPData.V, Module.finrank_prod, Module.finrank_fin_fun] at h1 h2
      omega
    apply Subtype.ext
    apply Units.ext
    rw [toSOV_val]
    have h := congrArg (fun p : ↥(SOGrp d.QV) => (p : d.V ≃ₗ[F] d.V))
      (d.Pbar_snd_eq_one_of_mem_AG hV hg)
    change specP d.QV (d.snd g) = 1 at h
    rw [h]
    rfl

/-- `G(F) → SO(V)(F)` is onto (Hilbert 90: `Pbar_surjective`). -/
theorem toSOV_surjective : Function.Surjective d.toSOV := by
  intro y
  obtain ⟨g, hg⟩ := d.Pbar_surjective (1,
    ⟨LinearMap.GeneralLinearGroup.generalLinearEquiv F _ (y : d.luoOf.EndVˣ), y.2⟩)
  refine ⟨g, Subtype.ext (Units.ext ?_)⟩
  rw [toSOV_val]
  have h2 : specP d.QV (d.snd g) =
      LinearMap.GeneralLinearGroup.generalLinearEquiv F _ (y : d.luoOf.EndVˣ) :=
    congrArg (fun p : d.GbarGrp => (p.2 : d.V ≃ₗ[F] d.V)) hg
  rw [h2]
  rfl

/-- **`G(F)/A_G(F) ≅ SO(V)(F)` as topological groups when `W` is a hyperbolic plane**, by
`x ↦ toSOV (out x)`: `toSOV` descends to a continuous bijective homomorphism (kernel `A_G`:
`toSOV_eq_one_iff`; onto: `toSOV_surjective`), open by the open mapping theorem for locally
compact σ-compact groups. -/
theorem exists_continuousMulEquiv_toSOV (hW : IsHypPlane d.QW) :
    ∃ e : d.GmodAG ≃ₜ* ↥d.luoOf.SOV,
      ⇑e = fun x : d.GmodAG => d.toSOV (Quotient.out x) := by
  have hker : d.AG ≤ d.toSOV.ker := fun g hg =>
    MonoidHom.mem_ker.2 ((d.toSOV_eq_one_iff hW).2 hg)
  let φ : d.GmodAG →* ↥d.luoOf.SOV := QuotientGroup.lift d.AG d.toSOV hker
  have hφ : (fun x : d.GmodAG => d.toSOV (Quotient.out x)) = φ := by
    funext x
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    rfl
  have hcont : Continuous φ :=
    (QuotientGroup.isQuotientMap_mk d.AG).continuous_iff.mpr d.continuous_toSOV
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with | H g => ?_
    rw [QuotientGroup.eq_one_iff]
    exact (d.toSOV_eq_one_iff hW).1 hx
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨g, hg⟩ := d.toSOV_surjective y
    exact ⟨QuotientGroup.mk g, hg⟩
  have hopen : IsOpenMap φ := φ.isOpenMap_of_sigmaCompact hsurj hcont
  let e : d.GmodAG ≃* ↥d.luoOf.SOV := MulEquiv.ofBijective φ ⟨hinj, hsurj⟩
  let h : d.GmodAG ≃ₜ ↥d.luoOf.SOV := e.toEquiv.toHomeomorphOfContinuousOpen hcont hopen
  exact ⟨{ e with continuous_toFun := hcont, continuous_invFun := h.symm.continuous }, hφ.symm⟩

/-- **The image of `H(F)` in `SO(V)(F)` is `U(F)SO(W)(F)`** (`UHbar`): the second components of
`H̄ = ⟨(s, s ⊕ 1), (1, n)⟩` generate `U(F)SO(W)(F) = ⟨s ⊕ 1, n⟩`, and `P(H) = H̄`
(`toGbarU_mem_HbarU`, `exists_mem_H_toGbarU_eq`).  No condition on `W` is needed. -/
theorem map_H_toSOV : d.H.map d.toSOV = d.luoOf.UHbar := by
  have hgen : d.luoOf.HbarU.map d.luoOf.unitSnd = d.luoOf.UHV := by
    rw [LuoDatum.HbarU, MonoidHom.map_closure, LuoDatum.UHV, Set.image_union, Set.image_image,
      Set.image_image]
    have h1 : (fun x => d.luoOf.unitSnd (d.luoOf.diagU x)) = d.luoOf.extU :=
      funext fun x => Units.ext rfl
    have h2 : (fun x => d.luoOf.unitSnd (d.luoOf.inrU x)) = id :=
      funext fun x => Units.ext rfl
    rw [h1, h2, Set.image_id]
    rfl
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    show ((d.toSOV g : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) ∈ d.luoOf.UHV
    rw [← hgen]
    exact ⟨_, d.toGbarU_mem_HbarU hg, rfl⟩
  · intro hy
    have hy' : (y : d.luoOf.EndVˣ) ∈ d.luoOf.HbarU.map d.luoOf.unitSnd := by rw [hgen]; exact hy
    obtain ⟨u, hu, hyu⟩ := hy'
    obtain ⟨g, hg, hgu⟩ := d.exists_mem_H_toGbarU_eq hu
    refine ⟨g, hg, Subtype.ext ?_⟩
    show d.luoOf.unitSnd (d.toGbarU g) = (y : d.luoOf.EndVˣ)
    rw [hgu]; exact hyu

/-- `toSOV` is constant on `A_G(F)`-cosets when `W` is a hyperbolic plane. -/
theorem toSOV_out_mk_of_hypW (hW : IsHypPlane d.QW) (g : ↥d.G) :
    d.toSOV (Quotient.out (QuotientGroup.mk g : d.GmodAG)) = d.toSOV g := by
  obtain ⟨⟨a, ha⟩, he⟩ := QuotientGroup.mk_out_eq_mul d.AG g
  rw [he, map_mul, (d.toSOV_eq_one_iff hW).2 ha, mul_one]

/-- **`H(F)\G(F)/A_G(F) ≃ U(F)SO(W)(F)\SO(V)(F)` when `W` is a hyperbolic plane**, by
`[g] ↦ [P(g_V)]`: `G(F)/A_G(F) ≅ SO(V)(F)` (`exists_continuousMulEquiv_toSOV`) carries the image
of `H(F)` onto `U(F)SO(W)(F)` (`map_H_toSOV`). -/
theorem exists_cosetSpace_equiv_toSOV (hW : IsHypPlane d.QW) :
    ∃ E : d.HGQuot ≃ CosetSpace d.luoOf.UHbar.subtype, ∀ g : ↥d.G,
      E (CosetSpace.mk d.toGmodAG (QuotientGroup.mk g)) =
        CosetSpace.mk d.luoOf.UHbar.subtype (d.toSOV g) := by
  obtain ⟨e, he⟩ := d.exists_continuousMulEquiv_toSOV hW
  have hemk : ∀ g : ↥d.G, e (QuotientGroup.mk g) = d.toSOV g := fun g => by
    rw [he]; exact d.toSOV_out_mk_of_hypW hW g
  have hmem : ∀ x : d.GmodAG, x ∈ d.toGmodAG.range ↔ e x ∈ d.luoOf.UHbar.subtype.range := by
    intro x
    induction x using QuotientGroup.induction_on with | H g => ?_
    rw [Subgroup.range_subtype, hemk, ← d.map_H_toSOV]
    constructor
    · rintro ⟨q, hq⟩
      induction q using QuotientGroup.induction_on with | H h => ?_
      rw [toGmodAG_mk] at hq
      refine ⟨h, h.2, ?_⟩
      rw [← hemk, ← hemk, hq]
    · rintro ⟨h, hh, hhg⟩
      refine ⟨QuotientGroup.mk ⟨h, hh⟩, ?_⟩
      rw [toGmodAG_mk]
      apply e.injective
      rw [hemk, hemk]; exact hhg
  refine ⟨Quotient.congr e.toEquiv fun a b => ?_, fun g => ?_⟩
  · rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, hmem]
    simp [map_mul, map_inv]
  · show Quotient.mk _ (e (QuotientGroup.mk g)) = _
    rw [hemk]; rfl

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- **`P(e^X) = e^{ad X_V}` on `SO(V)` near `0`**: for `X ∈ 𝔤` near `0` and `g = e^X ∈ G(F)`,
`toSOV g = e^{ad X_V}` (the `V`-component of `eventually_toGbarU_eq_expA_toSOLin`). -/
theorem eventually_toSOV_eq_expA :
    ∀ᶠ X in 𝓝 (0 : d.ambient), X ∈ d.lie → ∀ g : ↥d.G,
      ((g : d.ambientˣ) : d.ambient) = expA F X →
        (((d.toSOV g : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) =
          expA F (adV d.QV X.2 : d.luoOf.EndV) := by
  haveI : IsModuleTopology F (Module.End F d.luoOf.V) := ⟨rfl⟩
  have hs := eventually_map_expA (F := F) (A := d.luoOf.Amb) d.luoOf.sndA.toLinearMap
    (fun X n => map_pow d.luoOf.sndA X n)
  have hc : Continuous d.toSOLin := IsModuleTopology.continuous_of_linearMap _
  have e0 := (hc.tendsto' 0 0 (map_zero _)).eventually hs
  filter_upwards [e0, d.eventually_toGbarU_eq_expA_toSOLin] with X h0 h1 hX g hg
  have k := congrArg d.luoOf.sndA (h1 hX g hg)
  rw [show d.luoOf.sndA (expA F (d.toSOLin X)) = _ from h0] at k
  exact k

end GGPData

end GSpinGGP
