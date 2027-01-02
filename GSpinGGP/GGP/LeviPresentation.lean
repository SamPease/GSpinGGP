/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GSpinIsomAut
import GSpinGGP.GGP.LeviParabolics
import GSpinGGP.GGP.QuadClassify
import GSpinGGP.GGP.WeightVM
import GSpinGGP.GGP.WtSpan
import GSpinGGP.Foundations.IsotropicFlagMap

/-!
# Arthur's weight `v_M` depends on the presentation only through the weight spaces

A reduced Levi datum `L` presents its Levi subgroup `M` by bases with weights `(b_W, wt_W)`,
`(b_V, wt_V)`; `a_M` is written in the coordinates of the characters `char L c` (determinants on
the weight spaces of weights `1, …, len`, and the `GSpin`-norms).  This file shows that `v_M`
does not see the presentation beyond the family of weight spaces, up to relabelling the weights.

**Transport along a linear isomorphism of `a_M`.**  If `L.M = L'.M`, `A_M(F)` is the same and a
linear isomorphism `ψ : a_M^L ≃ a_M^{L'}` carries `H_M^L` to `H_M^{L'}` (exactly, not modulo
`a_G`), then `ψ` carries `a_G` (`aG_eq_map`), the lattice `proj_M^G(H_M(A_M(F)))`
(`latticeMG_eq_map`) and the points `H_P(g)` (`mkQ_hPar_eq`) of `L` to those of `L'`, so
`v_M` is the same for any two `IwasawaK` with the same underlying `K` (`vM_eq_of_equiv`).
The inverse of `ψ` need not be given: linear maps both ways compatible with `H_M` are inverse to
each other because `H_M(A_M(F))` spans `a_M` (`aMEquivOfHM`).

These are the case `α = id` of statements along a group automorphism `α` of `G(F)` with
`α(M) = M'` that preserves `A_G(F)`, for `ψ` carrying `H_M^L(m)` to `H_{M'}^{L'}(α(m))`:
* `aG_eq_map_of_mulEquiv`, with no further condition;
* `latticeMG_eq_map_of_mulEquiv`, if also `α(A_M(F)) = A_{M'}(F)`;
* `mkQ_hPar_eq_of_mulEquiv`, for `P ∈ 𝒫(M)` and `P' ∈ 𝒫(M')`, if `α` also maps `K` into `K'` and the
  unipotent radical of `P` into that of `P'`;
* `vM_eq_of_mulEquiv`, i.e. `v_{M'}(α(g)) = v_M(g)`, if also `α(A_M(F)) = A_{M'}(F)`, `α` maps `K`
  into `K'`, and every `P ∈ 𝒫(M)` has a `P' ∈ 𝒫(M')`, and conversely, such that `α` maps the
  unipotent radical of `P` into that of `P'`.

**Same weight spaces up to relabelling** (`SameWtSpacesW`, `SameWtSpacesV`).  If the families
`w ↦ wtSpan b wt w` of `L` and `L'` have the same members (`Set.range`), for `W` and for `V` (this
covers reindexing and rescaling the bases, `L ↦ L.opp`, and permuting the weight spaces with
independent signs), then:
* the weight projections agree up to relabelling (`wtProj_eq_of_wtSpan_eq`), so `L.M = L'.M`
  (`M_eq_of_sameWtSpaces`);
* the weight-`0` spaces agree (`wtSpan_zero_eq_of_wtSpan_eq`: the other weight spaces are totally
  isotropic, a nonzero weight-`0` space is not), so `A_M(F)` agrees (`AMF_eq_of_sameWtSpaces`);
* every coordinate of `H_M^{L'}` is `0`, or `±` a coordinate of `H_M^{L}`
  (`exists_HM_coord_eq`; the sign `−` by determinant duality `det_wtBlock_neg_mul`), which gives
  the isomorphism `ψ` (`exists_aMEquiv_of_sameWtSpaces`);
* hence `v_M^{L'} = v_M^{L}` (`vM_eq_of_sameWtSpaces`).

A good `K` for `L` is good for `L'` (`goodKOfSameWtSpaces`).  Examples: `rebase` (reindexed and
rescaled bases, `sameWtSpaces_rebase`) and `L.opp` (`sameWtSpaces_opp`).

Conversely, two reduced data with the same Levi subgroup have the same weight spaces up to
relabelling (`sameWtSpaces_of_M_eq`).

**Image of a presentation under orthogonal automorphisms** `φW` of `W` and `φV` of `V`
(`FlagLeviDatum.mapIsom`, `ReducedLeviDatum.mapIsom`): the flags and bases are moved by `φW`, `φV`
and the weights are kept.  Its Levi subgroup is the image of `M` under `d.isomAut φW φV`
(`FlagLeviDatum.isomAut_mem_M_mapIsom_iff`).
-/

noncomputable section

open Module MeasureTheory

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- The projection `P → M` does not depend on how `M` is written. -/
theorem IsLevi.coe_proj_congr {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {M M' : Subgroup ↥d.G} (h : M = M') (hL : d.IsLevi FW FV M) (hL' : d.IsLevi FW FV M')
    (p : ↥(d.whittB FW FV)) : ((hL.proj p : ↥M) : ↥d.G) = ((hL'.proj p : ↥M') : ↥d.G) := by
  subst h; rfl

namespace ReducedLeviDatum

/-! ## 1. Transport of `v_M` along an isomorphism of `a_M` -/

variable {L L' : d.ReducedLeviDatum}

/-- **Linear maps both ways compatible with `H_M` are inverse isomorphisms**: `H_M(A_M(F))` spans
`a_M` (`span_HMAMF_eq_top`). -/
def aMEquivOfHM (hM : L'.M = L.M) (Φ : L.aM →ₗ[ℝ] L'.aM)
    (Ψ : L'.aM →ₗ[ℝ] L.aM)
    (hΦ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = m → L'.HM m' = Φ (L.HM m))
    (hΨ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = m → L.HM m = Ψ (L'.HM m')) :
    L.aM ≃ₗ[ℝ] L'.aM :=
  LinearEquiv.ofLinearMap Φ Ψ
    (LinearMap.ext_on L'.span_HMAMF_eq_top (by
      rintro _ ⟨⟨m', hm'⟩, rfl⟩
      let m : ↥L.M := ⟨m', hM.le m'.2⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [← hΨ m m' rfl, ← hΦ m m' rfl]))
    (LinearMap.ext_on L.span_HMAMF_eq_top (by
      rintro _ ⟨⟨m, hm⟩, rfl⟩
      let m' : ↥L'.M := ⟨m, hM.ge m.2⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [← hΦ m m' rfl, ← hΨ m m' rfl]))

@[simp] theorem aMEquivOfHM_apply (hM : L'.M = L.M)
    (Φ : L.aM →ₗ[ℝ] L'.aM) (Ψ : L'.aM →ₗ[ℝ] L.aM) (hΦ hΨ) (H : L.aM) :
    aMEquivOfHM hM Φ Ψ hΦ hΨ H = Φ H := rfl

variable (ψ : L.aM ≃ₗ[ℝ] L'.aM)

/-- **`a_G` is carried by `ψ`** along a group automorphism `α : G ≃* G` preserving `M` and `A_G`. -/
theorem aG_eq_map_of_mulEquiv (α : ↥d.G ≃* ↥d.G)
    (hM : ∀ g : ↥d.G, α g ∈ L'.M ↔ g ∈ L.M) (hAG : ∀ g : ↥d.G, α g ∈ d.AG ↔ g ∈ d.AG)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = α m → L'.HM m' = ψ (L.HM m)) :
    L'.aG = L.aG.map (ψ : L.aM →ₗ[ℝ] L'.aM) := by
  rw [ReducedLeviDatum.aG, ReducedLeviDatum.aG, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨⟨m', hm'⟩, rfl⟩
    let m : ↥L.M := ⟨α.symm m', (hM _).1 (by rw [α.apply_symm_apply]; exact m'.2)⟩
    have hm : (m : ↥d.G) ∈ d.AG := (hAG _).1 (by rw [α.apply_symm_apply]; exact hm')
    exact ⟨_, ⟨⟨m, hm⟩, rfl⟩, (hψ m m' (α.apply_symm_apply _).symm).symm⟩
  · rintro ⟨_, ⟨⟨m, hm⟩, rfl⟩, rfl⟩
    exact ⟨⟨⟨α m, (hM _).2 m.2⟩, (hAG _).2 hm⟩, hψ m _ rfl⟩

/-- **`a_G` is carried by `ψ`** (it is spanned by `H_M(A_G(F))`). -/
theorem aG_eq_map (hM : L'.M = L.M)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = m → L'.HM m' = ψ (L.HM m)) :
    L'.aG = L.aG.map (ψ : L.aM →ₗ[ℝ] L'.aM) :=
  aG_eq_map_of_mulEquiv ψ (MulEquiv.refl _) (fun g => by rw [hM]; rfl) (fun _ => Iff.rfl) hψ

/-- `ψ` on `a_M^G = a_M / a_G` along a group automorphism `α : G ≃* G`. -/
def aMGEquiv_of_mulEquiv (α : ↥d.G ≃* ↥d.G)
    (hM : ∀ g : ↥d.G, α g ∈ L'.M ↔ g ∈ L.M) (hAG : ∀ g : ↥d.G, α g ∈ d.AG ↔ g ∈ d.AG)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = α m → L'.HM m' = ψ (L.HM m)) :
    L.aMG ≃L[ℝ] L'.aMG :=
  (Submodule.Quotient.equiv L.aG L'.aG ψ
    (aG_eq_map_of_mulEquiv ψ α hM hAG hψ).symm).toContinuousLinearEquiv

/-- `ψ` on `a_M^G = a_M / a_G`. -/
def aMGEquiv (hM : L'.M = L.M)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = m → L'.HM m' = ψ (L.HM m)) :
    L.aMG ≃L[ℝ] L'.aMG :=
  aMGEquiv_of_mulEquiv ψ (MulEquiv.refl _) (fun g => by rw [hM]; rfl) (fun _ => Iff.rfl) hψ

theorem aMGEquiv_of_mulEquiv_mkQ (α : ↥d.G ≃* ↥d.G)
    (hM : ∀ g : ↥d.G, α g ∈ L'.M ↔ g ∈ L.M) (hAG : ∀ g : ↥d.G, α g ∈ d.AG ↔ g ∈ d.AG)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = α m → L'.HM m' = ψ (L.HM m)) (H : L.aM) :
    aMGEquiv_of_mulEquiv ψ α hM hAG hψ (L.aG.mkQ H) = L'.aG.mkQ (ψ H) := rfl

theorem aMGEquiv_mkQ (hM : L'.M = L.M)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = m → L'.HM m' = ψ (L.HM m)) (H : L.aM) :
    aMGEquiv ψ hM hψ (L.aG.mkQ H) = L'.aG.mkQ (ψ H) := rfl

theorem finrank_aMG_eq_of_mulEquiv (α : ↥d.G ≃* ↥d.G)
    (hM : ∀ g : ↥d.G, α g ∈ L'.M ↔ g ∈ L.M) (hAG : ∀ g : ↥d.G, α g ∈ d.AG ↔ g ∈ d.AG)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = α m → L'.HM m' = ψ (L.HM m)) :
    finrank ℝ L'.aMG = finrank ℝ L.aMG :=
  (aMGEquiv_of_mulEquiv ψ α hM hAG hψ).toLinearEquiv.finrank_eq.symm

theorem finrank_aMG_eq (hM : L'.M = L.M)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = m → L'.HM m' = ψ (L.HM m)) :
    finrank ℝ L'.aMG = finrank ℝ L.aMG :=
  (aMGEquiv ψ hM hψ).toLinearEquiv.finrank_eq.symm

theorem mkQ_HM_eq_of_mulEquiv (α : ↥d.G ≃* ↥d.G)
    (hM : ∀ g : ↥d.G, α g ∈ L'.M ↔ g ∈ L.M) (hAG : ∀ g : ↥d.G, α g ∈ d.AG ↔ g ∈ d.AG)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = α m → L'.HM m' = ψ (L.HM m))
    (m : ↥L.M) (m' : ↥L'.M) (hmm : (m' : ↥d.G) = α m) :
    L'.aG.mkQ (L'.HM m') = aMGEquiv_of_mulEquiv ψ α hM hAG hψ (L.aG.mkQ (L.HM m)) := by
  rw [aMGEquiv_of_mulEquiv_mkQ, hψ m m' hmm]

theorem mkQ_HM_eq (hM : L'.M = L.M)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = m → L'.HM m' = ψ (L.HM m))
    (m : ↥L.M) (m' : ↥L'.M) (hmm : (m' : ↥d.G) = m) :
    L'.aG.mkQ (L'.HM m') = aMGEquiv ψ hM hψ (L.aG.mkQ (L.HM m)) :=
  mkQ_HM_eq_of_mulEquiv ψ (MulEquiv.refl _) (fun g => by rw [hM]; rfl) (fun _ => Iff.rfl) hψ m m'
    hmm

/-- **The lattice `proj_M^G(H_M(A_M(F)))` is carried by `ψ`** along `α`. -/
theorem latticeMG_eq_map_of_mulEquiv (α : ↥d.G ≃* ↥d.G)
    (hM : ∀ g : ↥d.G, α g ∈ L'.M ↔ g ∈ L.M) (hA : ∀ g : ↥d.G, α g ∈ L'.AMF ↔ g ∈ L.AMF)
    (hAG : ∀ g : ↥d.G, α g ∈ d.AG ↔ g ∈ d.AG)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = α m → L'.HM m' = ψ (L.HM m)) :
    L'.latticeMG = L.latticeMG.map (aMGEquiv_of_mulEquiv ψ α hM hAG hψ : L.aMG →+ L'.aMG) := by
  rw [ReducedLeviDatum.latticeMG, ReducedLeviDatum.latticeMG, AddMonoidHom.map_closure]
  congr 1
  ext v
  constructor
  · rintro ⟨⟨m', hm'⟩, rfl⟩
    let m : ↥L.M := ⟨α.symm m', (hM _).1 (by rw [α.apply_symm_apply]; exact m'.2)⟩
    have hm : (m : ↥d.G) ∈ L.AMF := (hA _).1 (by rw [α.apply_symm_apply]; exact hm')
    exact ⟨_, ⟨⟨m, hm⟩, rfl⟩,
      (mkQ_HM_eq_of_mulEquiv ψ α hM hAG hψ m m' (α.apply_symm_apply _).symm).symm⟩
  · rintro ⟨_, ⟨⟨m, hm⟩, rfl⟩, rfl⟩
    exact ⟨⟨⟨α m, (hM _).2 m.2⟩, (hA _).2 hm⟩, mkQ_HM_eq_of_mulEquiv ψ α hM hAG hψ m _ rfl⟩

/-- **The lattice `proj_M^G(H_M(A_M(F)))` is carried by `ψ`.** -/
theorem latticeMG_eq_map (hM : L'.M = L.M) (hA : L'.AMF = L.AMF)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = m → L'.HM m' = ψ (L.HM m)) :
    L'.latticeMG = L.latticeMG.map (aMGEquiv ψ hM hψ : L.aMG →+ L'.aMG) :=
  latticeMG_eq_map_of_mulEquiv ψ (MulEquiv.refl _) (fun g => by rw [hM]; rfl)
    (fun g => by rw [hA]; rfl) (fun _ => Iff.rfl) hψ

/-- **The points `H_P(g)` are carried by `ψ`** along a group automorphism `α : G ≃* G` carrying
`M`, `K`, and the unipotent radical `U` of `P` into `U'` of `P'`. -/
theorem mkQ_hPar_eq_of_mulEquiv (α : ↥d.G ≃* ↥d.G)
    (hM : ∀ g : ↥d.G, α g ∈ L'.M ↔ g ∈ L.M) (hAG : ∀ g : ↥d.G, α g ∈ d.AG ↔ g ∈ d.AG)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = α m → L'.HM m' = ψ (L.HM m))
    (K : d.IwasawaK L.toFlagLeviDatum) (K' : d.IwasawaK L'.toFlagLeviDatum)
    (hK : ∀ k : ↥d.G, k ∈ K.K → α k ∈ K'.K)
    {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV} (hL : d.IsLevi FW FV L.M)
    {FW' : IsotropicFlag d.QW} {FV' : IsotropicFlag d.QV} (hL' : d.IsLevi FW' FV' L'.M)
    (hU : ∀ u : ↥d.G, u ∈ d.whittU FW FV → α u ∈ d.whittU FW' FV') (g : ↥d.G) :
    L'.aG.mkQ (L'.hPar K' ⟨d.whittB FW' FV', ⟨FW', FV', rfl, hL'⟩⟩ (α g)) =
      aMGEquiv_of_mulEquiv ψ α hM hAG hψ
        (L.aG.mkQ (L.hPar K ⟨d.whittB FW FV, ⟨FW, FV, rfl, hL⟩⟩ g)) := by
  obtain ⟨p, hp, k, hk, rfl⟩ := K.mul_eq _ ⟨FW, FV, rfl, hL⟩ g
  obtain ⟨⟨m, u⟩, hmu⟩ := hL.isComplement'.2 ⟨p, hp⟩
  have hmul : p * k = m.val.val * u.val.val * k :=
    congrArg (· * k) (congrArg Subtype.val hmu).symm
  rw [L.hPar_eq K ⟨_, ⟨FW, FV, rfl, hL⟩⟩ rfl hL,
    L'.hPar_eq K' ⟨_, ⟨FW', FV', rfl, hL'⟩⟩ rfl hL', hmul, map_mul, map_mul]
  have hu : u.val.val ∈ d.whittU FW FV := u.property
  have h1 := L.hP_mul hL K.isCompact (fun x => K.mul_eq _ ⟨FW, FV, rfl, hL⟩ x)
    ⟨m.val.val, m.property⟩ hu hk
  have h2 := L'.hP_mul hL' K'.isCompact (fun x => K'.mul_eq _ ⟨FW', FV', rfl, hL'⟩ x)
    ⟨α m.val.val, (hM _).2 m.property⟩ (hU _ hu) (hK _ hk)
  change L'.aG.mkQ (L'.hP hL' K'.K K'.isCompact _ (α m.val.val * α u.val.val * α k)) =
    aMGEquiv_of_mulEquiv ψ α hM hAG hψ
      (L.aG.mkQ (L.hP hL K.K K.isCompact _ (m.val.val * u.val.val * k)))
  rw [h1, h2]
  exact mkQ_HM_eq_of_mulEquiv ψ α hM hAG hψ ⟨m.val.val, m.property⟩
    ⟨α m.val.val, (hM _).2 m.property⟩ rfl

/-- **The points `H_P(g)` are carried by `ψ`**, for subgroups `K`, `K'` of `L`, `L'` with the
same underlying subgroup and the same parabolic `P ∈ 𝒫(M)`. -/
theorem mkQ_hPar_eq (hM : L'.M = L.M)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = m → L'.HM m' = ψ (L.HM m))
    (K : d.IwasawaK L.toFlagLeviDatum) (K' : d.IwasawaK L'.toFlagLeviDatum) (hK : K'.K = K.K)
    {P : Subgroup ↥d.G} (hP' : P ∈ d.parabolics L'.M) (hP : P ∈ d.parabolics L.M) (g : ↥d.G) :
    L'.aG.mkQ (L'.hPar K' ⟨P, hP'⟩ g) = aMGEquiv ψ hM hψ (L.aG.mkQ (L.hPar K ⟨P, hP⟩ g)) := by
  obtain ⟨FW, FV, rfl, hL'⟩ := id hP'
  exact mkQ_hPar_eq_of_mulEquiv ψ (MulEquiv.refl _) (fun x => by rw [hM]; rfl) (fun _ => Iff.rfl)
    hψ K K' (fun _ hk => hK ▸ hk) (hM ▸ hL') hL' (fun _ hu => hu) g

/-- **`v_M` is carried by `ψ` along a group automorphism `α : G ≃* G`** preserving `M`, `A_M`,
`A_G`, `K`, and matching parabolics: `v_M^{L'}(K', α g) = v_M^{L}(K, g)`
(`Measure.hullVolume_map`). -/
theorem vM_eq_of_mulEquiv (α : ↥d.G ≃* ↥d.G)
    (hM : ∀ g : ↥d.G, α g ∈ L'.M ↔ g ∈ L.M) (hA : ∀ g : ↥d.G, α g ∈ L'.AMF ↔ g ∈ L.AMF)
    (hAG : ∀ g : ↥d.G, α g ∈ d.AG ↔ g ∈ d.AG)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = α m → L'.HM m' = ψ (L.HM m))
    (K : d.IwasawaK L.toFlagLeviDatum) (K' : d.IwasawaK L'.toFlagLeviDatum)
    (hK : ∀ k : ↥d.G, k ∈ K.K → α k ∈ K'.K)
    (hpar_fwd : ∀ {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}, d.IsLevi FW FV L.M →
      ∃ (FW' : IsotropicFlag d.QW) (FV' : IsotropicFlag d.QV),
        d.IsLevi FW' FV' L'.M ∧ ∀ u ∈ d.whittU FW FV, α u ∈ d.whittU FW' FV')
    (hpar_bwd : ∀ {FW' : IsotropicFlag d.QW} {FV' : IsotropicFlag d.QV}, d.IsLevi FW' FV' L'.M →
      ∃ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV),
        d.IsLevi FW FV L.M ∧ ∀ u ∈ d.whittU FW FV, α u ∈ d.whittU FW' FV')
    (g : ↥d.G) : L'.vM K' (α g) = L.vM K g := by
  let eQ := aMGEquiv_of_mulEquiv ψ α hM hAG hψ
  have hS :
      (Set.range fun P' : ↥(d.parabolics L'.M) => L'.aG.mkQ (L'.hPar K' P' (α g))) =
      eQ '' Set.range fun P : ↥(d.parabolics L.M) => L.aG.mkQ (L.hPar K P g) := by
    ext v
    constructor
    · rintro ⟨⟨P', hP'⟩, rfl⟩
      obtain ⟨FW', FV', rfl, hL'⟩ := hP'
      obtain ⟨FW, FV, hL, hU⟩ := hpar_bwd hL'
      exact ⟨_, ⟨⟨d.whittB FW FV, ⟨FW, FV, rfl, hL⟩⟩, rfl⟩,
        (mkQ_hPar_eq_of_mulEquiv ψ α hM hAG hψ K K' hK hL hL' hU g).symm⟩
    · rintro ⟨_, ⟨⟨P, hP⟩, rfl⟩, rfl⟩
      obtain ⟨FW, FV, rfl, hL⟩ := hP
      obtain ⟨FW', FV', hL', hU⟩ := hpar_fwd hL
      exact ⟨⟨d.whittB FW' FV', ⟨FW', FV', rfl, hL'⟩⟩,
        mkQ_hPar_eq_of_mulEquiv ψ α hM hAG hψ K K' hK hL hL' hU g⟩
  obtain ⟨D, hD, -⟩ := L'.exists_isAddFundamentalDomain_latticeHaar_eq_one
  have hcount : Countable ↥(L'.latticeMG.toIntSubmodule) := by
    obtain ⟨h1, h2⟩ := L'.latticeMG_isLattice
    have : IsZLattice ℝ L'.latticeMG.toIntSubmodule := ⟨h2⟩
    infer_instance
  simp only [ReducedLeviDatum.vM]
  rw [hS]
  have hlat := latticeMG_eq_map_of_mulEquiv ψ α hM hA hAG hψ
  have : Countable ↥(L.latticeMG.map (eQ : L.aMG →+ L'.aMG)) := by rw [← hlat]; exact hcount
  rw [hlat] at hD ⊢
  exact Measure.hullVolume_map eQ hD _

/-- **`v_M` is carried by `ψ`**: `v_M^{L'}(g) = v_M^{L}(g)` for subgroups with the same
underlying `K` (the hull and the lattice are carried by the linear isomorphism `aMGEquiv ψ`,
`Measure.hullVolume_map`). -/
theorem vM_eq_of_equiv (hM : L'.M = L.M) (hA : L'.AMF = L.AMF)
    (hψ : ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = m → L'.HM m' = ψ (L.HM m))
    (K : d.IwasawaK L.toFlagLeviDatum) (K' : d.IwasawaK L'.toFlagLeviDatum) (hK : K'.K = K.K)
    (g : ↥d.G) : L'.vM K' g = L.vM K g :=
  vM_eq_of_mulEquiv ψ (MulEquiv.refl _) (fun x => by rw [hM]; rfl) (fun x => by rw [hA]; rfl)
    (fun _ => Iff.rfl) hψ K K' (fun _ hk => hK ▸ hk)
    (fun hL => ⟨_, _, hM.symm ▸ hL, fun _ hu => hu⟩)
    (fun hL' => ⟨_, _, hM ▸ hL', fun _ hu => hu⟩) g

/-! ## 2. Same weight spaces up to relabelling -/

variable (L L')

/-- The family of weight spaces of `W` of `L'` has the same members as that of `L`. -/
def SameWtSpacesW : Prop :=
  Set.range (wtSpan L'.bW L'.wtW) = Set.range (wtSpan L.bW L.wtW)

/-- The family of weight spaces of `V` of `L'` has the same members as that of `L`. -/
def SameWtSpacesV : Prop :=
  Set.range (wtSpan L'.bV L'.wtV) = Set.range (wtSpan L.bV L.wtV)

variable {L L'}

theorem SameWtSpacesW.exists (h : SameWtSpacesW L L') (u' : ℤ) :
    ∃ u, wtSpan L'.bW L'.wtW u' = wtSpan L.bW L.wtW u := by
  obtain ⟨u, hu⟩ : wtSpan L'.bW L'.wtW u' ∈ Set.range (wtSpan L.bW L.wtW) := h ▸ ⟨u', rfl⟩
  exact ⟨u, hu.symm⟩

theorem SameWtSpacesW.exists' (h : SameWtSpacesW L L') (u : ℤ) :
    ∃ u', wtSpan L.bW L.wtW u = wtSpan L'.bW L'.wtW u' := by
  obtain ⟨u', hu'⟩ : wtSpan L.bW L.wtW u ∈ Set.range (wtSpan L'.bW L'.wtW) := h.symm ▸ ⟨u, rfl⟩
  exact ⟨u', hu'.symm⟩

theorem SameWtSpacesV.exists (h : SameWtSpacesV L L') (u' : ℤ) :
    ∃ u, wtSpan L'.bV L'.wtV u' = wtSpan L.bV L.wtV u := by
  obtain ⟨u, hu⟩ : wtSpan L'.bV L'.wtV u' ∈ Set.range (wtSpan L.bV L.wtV) := h ▸ ⟨u', rfl⟩
  exact ⟨u, hu.symm⟩

theorem SameWtSpacesV.exists' (h : SameWtSpacesV L L') (u : ℤ) :
    ∃ u', wtSpan L.bV L.wtV u = wtSpan L'.bV L'.wtV u' := by
  obtain ⟨u', hu'⟩ : wtSpan L.bV L.wtV u ∈ Set.range (wtSpan L'.bV L'.wtV) := h.symm ▸ ⟨u, rfl⟩
  exact ⟨u', hu'.symm⟩

theorem SameWtSpacesW.symm (h : SameWtSpacesW L L') : SameWtSpacesW L' L := Eq.symm h

theorem SameWtSpacesV.symm (h : SameWtSpacesV L L') : SameWtSpacesV L' L := Eq.symm h

/-- **The Levi subgroup is the same.** -/
theorem M_eq_of_sameWtSpaces (hW : SameWtSpacesW L L') (hV : SameWtSpacesV L L') :
    L'.M = L.M := by
  change d.flagLeviG L'.bW L'.wtW L'.bV L'.wtV = d.flagLeviG L.bW L.wtW L.bV L.wtV
  unfold GGPData.flagLeviG
  rw [flagLevi_eq_of_wtSpan_eq hW.exists' hW.exists, flagLevi_eq_of_wtSpan_eq hV.exists' hV.exists]

theorem wtSpanW_zero_eq (hW : SameWtSpacesW L L') :
    wtSpan L'.bW L'.wtW 0 = wtSpan L.bW L.wtW 0 :=
  wtSpan_zero_eq_of_wtSpan_eq d.nondeg L.hsW.orth L'.hsW.orth hW.exists' hW.exists

theorem wtSpanV_zero_eq (hV : SameWtSpacesV L L') :
    wtSpan L'.bV L'.wtV 0 = wtSpan L.bV L.wtV 0 :=
  wtSpan_zero_eq_of_wtSpan_eq d.nondeg_QV L.hsV.orth L'.hsV.orth hV.exists' hV.exists

/-- **`A_M(F)` is the same.** -/
theorem AMF_eq_of_sameWtSpaces (hW : SameWtSpacesW L L') (hV : SameWtSpacesV L L') :
    L'.AMF = L.AMF := by
  have eW : wtScalar d.QW L'.bW L'.wtW = wtScalar d.QW L.bW L.wtW :=
    le_antisymm (wtScalar_le_of_wtSpan_eq hW.exists' (wtSpanW_zero_eq hW).symm)
      (wtScalar_le_of_wtSpan_eq hW.exists (wtSpanW_zero_eq hW))
  have eV : wtScalar d.QV L'.bV L'.wtV = wtScalar d.QV L.bV L.wtV :=
    le_antisymm (wtScalar_le_of_wtSpan_eq hV.exists' (wtSpanV_zero_eq hV).symm)
      (wtScalar_le_of_wtSpan_eq hV.exists (wtSpanV_zero_eq hV))
  ext g
  rw [L'.mem_AMF_iff, L.mem_AMF_iff, eW, eV]

/-- **Each coordinate of `H_M^{L'}` is a real multiple of one coordinate of `H_M^{L}`**, uniformly
in `m`, when the weight spaces are the same up to relabelling.  (The proof gives the multiplier
`0` or `±1`; the statement only records some real `s`.) -/
theorem exists_HM_coord_eq (hW : SameWtSpacesW L L') (hV : SameWtSpacesV L L') (c' : L'.Coord) :
    ∃ (s : ℝ) (c : L.Coord), ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = m →
      L'.HM m' c' = s * L.HM m c := by
  rcases c' with (i' | _) | (i' | _)
  · obtain ⟨w, hw⟩ := hW.exists ((i' : ℤ) + 1)
    have hw0 : w = 0 → ∀ j, L.wtW j ≠ 0 := by
      rintro rfl j hj
      have h1 : L.bW j ∈ wtSpan L'.bW L'.wtW ((i' : ℤ) + 1) := by
        rw [hw, ← hj]; exact basis_mem_wtSpan j
      have h2 : L.bW j ∈ wtSpan L'.bW L'.wtW 0 := by
        rw [wtSpanW_zero_eq hW, ← hj]; exact basis_mem_wtSpan j
      exact L.bW.ne_zero j (Submodule.disjoint_def.1 (disjoint_wtSpan (by omega)) _ h1 h2)
    rcases L.hsW.log_det_wtBlock_cases d.nondeg w hw0 with h0 | ⟨s, i, h⟩
    · refine ⟨0, Sum.inl (Sum.inr ()), fun m m' hmm => ?_⟩
      change Real.log ‖LinearMap.det (wtBlock L'.bW L'.wtW ((i' : ℤ) + 1)
        (specP d.QW (d.fst (m' : ↥d.G)) : _ →ₗ[F] _))‖ = _
      rw [wtBlock_eq_of_wtSpan_eq hW.exists' hw, hmm, h0 _ m.2.1, zero_mul]
    · refine ⟨s, Sum.inl (Sum.inl i), fun m m' hmm => ?_⟩
      change Real.log ‖LinearMap.det (wtBlock L'.bW L'.wtW ((i' : ℤ) + 1)
        (specP d.QW (d.fst (m' : ↥d.G)) : _ →ₗ[F] _))‖ = s * Real.log ‖LinearMap.det
          (wtBlock L.bW L.wtW ((i : ℤ) + 1) (specP d.QW (d.fst (m : ↥d.G)) : _ →ₗ[F] _))‖
      rw [wtBlock_eq_of_wtSpan_eq hW.exists' hw, hmm, h _ m.2.1]
  · refine ⟨1, Sum.inl (Sum.inr ()), fun m m' hmm => ?_⟩
    change Real.log ‖((detChar d.QW (d.fst (m' : ↥d.G)) : Fˣ) : F)‖ =
      1 * Real.log ‖((detChar d.QW (d.fst (m : ↥d.G)) : Fˣ) : F)‖
    rw [hmm, one_mul]
  · obtain ⟨w, hw⟩ := hV.exists ((i' : ℤ) + 1)
    have hw0 : w = 0 → ∀ j, L.wtV j ≠ 0 := by
      rintro rfl j hj
      have h1 : L.bV j ∈ wtSpan L'.bV L'.wtV ((i' : ℤ) + 1) := by
        rw [hw, ← hj]; exact basis_mem_wtSpan j
      have h2 : L.bV j ∈ wtSpan L'.bV L'.wtV 0 := by
        rw [wtSpanV_zero_eq hV, ← hj]; exact basis_mem_wtSpan j
      exact L.bV.ne_zero j (Submodule.disjoint_def.1 (disjoint_wtSpan (by omega)) _ h1 h2)
    rcases L.hsV.log_det_wtBlock_cases d.nondeg_QV w hw0 with h0 | ⟨s, i, h⟩
    · refine ⟨0, Sum.inl (Sum.inr ()), fun m m' hmm => ?_⟩
      change Real.log ‖LinearMap.det (wtBlock L'.bV L'.wtV ((i' : ℤ) + 1)
        (specP d.QV (d.snd (m' : ↥d.G)) : _ →ₗ[F] _))‖ = _
      rw [wtBlock_eq_of_wtSpan_eq hV.exists' hw, hmm, h0 _ m.2.2, zero_mul]
    · refine ⟨s, Sum.inr (Sum.inl i), fun m m' hmm => ?_⟩
      change Real.log ‖LinearMap.det (wtBlock L'.bV L'.wtV ((i' : ℤ) + 1)
        (specP d.QV (d.snd (m' : ↥d.G)) : _ →ₗ[F] _))‖ = s * Real.log ‖LinearMap.det
          (wtBlock L.bV L.wtV ((i : ℤ) + 1) (specP d.QV (d.snd (m : ↥d.G)) : _ →ₗ[F] _))‖
      rw [wtBlock_eq_of_wtSpan_eq hV.exists' hw, hmm, h _ m.2.2]
  · refine ⟨1, Sum.inr (Sum.inr ()), fun m m' hmm => ?_⟩
    change Real.log ‖((detChar d.QV (d.snd (m' : ↥d.G)) : Fˣ) : F)‖ =
      1 * Real.log ‖((detChar d.QV (d.snd (m : ↥d.G)) : Fˣ) : F)‖
    rw [hmm, one_mul]

/-- A linear map `a_M^L → a_M^{L'}` carrying `H_M^L` to `H_M^{L'}`, for the same weight spaces up to
relabelling (`exists_HM_coord_eq`). -/
theorem exists_linearMap_HM (hW : SameWtSpacesW L L') (hV : SameWtSpacesV L L') :
    ∃ Φ : L.aM →ₗ[ℝ] L'.aM, ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = m →
      L'.HM m' = Φ (L.HM m) := by
  choose s c hsc using exists_HM_coord_eq hW hV
  refine ⟨LinearMap.pi fun c' => s c' • LinearMap.proj (c c'), fun m m' hmm => ?_⟩
  funext c'
  rw [hsc c' m m' hmm]
  simp [smul_eq_mul]

/-- **The isomorphism `a_M^L ≃ a_M^{L'}` carrying `H_M`**, for the same weight spaces up to
relabelling. -/
theorem exists_aMEquiv_of_sameWtSpaces (hW : SameWtSpacesW L L') (hV : SameWtSpacesV L L') :
    ∃ ψ : L.aM ≃ₗ[ℝ] L'.aM, ∀ (m : ↥L.M) (m' : ↥L'.M), (m' : ↥d.G) = m →
      L'.HM m' = ψ (L.HM m) := by
  have hM := M_eq_of_sameWtSpaces hW hV
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_HM hW hV
  obtain ⟨Ψ, hΨ⟩ := exists_linearMap_HM hW.symm hV.symm
  exact ⟨aMEquivOfHM hM Φ Ψ hΦ (fun m m' hmm => hΨ m' m hmm.symm), fun m m' hmm => hΦ m m' hmm⟩

/-- **`v_M` depends on the presentation only through the weight spaces**: for reduced data `L`,
`L'` whose families of weight spaces have the same members (for `W` and for `V`), and
subgroups `K`, `K'` with the same underlying subgroup, `v_M^{L'}(g) = v_M^{L}(g)`. -/
theorem vM_eq_of_sameWtSpaces (hW : SameWtSpacesW L L') (hV : SameWtSpacesV L L')
    (K : d.IwasawaK L.toFlagLeviDatum) (K' : d.IwasawaK L'.toFlagLeviDatum) (hK : K'.K = K.K)
    (g : ↥d.G) : L'.vM K' g = L.vM K g := by
  obtain ⟨ψ, hψ⟩ := exists_aMEquiv_of_sameWtSpaces hW hV
  exact vM_eq_of_equiv ψ (M_eq_of_sameWtSpaces hW hV) (AMF_eq_of_sameWtSpaces hW hV) hψ K K' hK g

/-- **`dim a_M^G` is the same** for the same weight spaces up to relabelling. -/
theorem finrank_aMG_eq_of_sameWtSpaces (hW : SameWtSpacesW L L') (hV : SameWtSpacesV L L') :
    finrank ℝ L'.aMG = finrank ℝ L.aMG := by
  obtain ⟨ψ, hψ⟩ := exists_aMEquiv_of_sameWtSpaces hW hV
  exact finrank_aMG_eq ψ (M_eq_of_sameWtSpaces hW hV) hψ

/-! ## 3. Good subgroups, rebased data, the opposite datum -/

/-- **A good `K` for `L` is good for `L'`** with the same weight spaces up to relabelling (same
subgroup `K`). -/
def goodKOfSameWtSpaces (hW : SameWtSpacesW L L') (hV : SameWtSpacesV L L')
    (K : d.GoodK L.toFlagLeviDatum) : d.GoodK L'.toFlagLeviDatum where
  K := K.K
  isOpen := K.isOpen
  isCompact := K.isCompact
  mul_eq P hP := K.mul_eq P (M_eq_of_sameWtSpaces hW hV ▸ hP)
  goodPositionW := K.goodPositionW.of_wtSpan_eq hW.exists'
  goodPositionV := K.goodPositionV.of_wtSpan_eq hV.exists'

@[simp] theorem goodKOfSameWtSpaces_K (hW : SameWtSpacesW L L') (hV : SameWtSpacesV L L')
    (K : d.GoodK L.toFlagLeviDatum) : (goodKOfSameWtSpaces hW hV K).K = K.K := rfl

variable (L) in
/-- **The rebased datum**: the same flags, with the splitting bases reindexed by `eW`, `eV` and
rescaled by the units `uW`, `uV` (`IsFlagSplitting.reindexUnits`); the weights are carried along. -/
def rebase {κW κV : Type} [Fintype κW] [Fintype κV] (eW : L.ιW ≃ κW) (uW : κW → Fˣ)
    (eV : L.ιV ≃ κV) (uV : κV → Fˣ) : d.ReducedLeviDatum where
  FW := L.FW
  FV := L.FV
  ιW := κW
  ιV := κV
  bW := (L.bW.reindex eW).unitsSMul uW
  wtW := L.wtW ∘ eW.symm
  bV := (L.bV.reindex eV).unitsSMul uV
  wtV := L.wtV ∘ eV.symm
  hsW := L.hsW.reindexUnits eW uW
  hsV := L.hsV.reindexUnits eV uV
  reducedW := by rw [wtSpan_reindexUnits]; exact L.reducedW
  reducedV := by rw [wtSpan_reindexUnits]; exact L.reducedV

variable (L) in
theorem sameWtSpaces_rebase {κW κV : Type} [Fintype κW] [Fintype κV] (eW : L.ιW ≃ κW)
    (uW : κW → Fˣ) (eV : L.ιV ≃ κV) (uV : κV → Fˣ) :
    SameWtSpacesW L (L.rebase eW uW eV uV) ∧ SameWtSpacesV L (L.rebase eW uW eV uV) :=
  ⟨congrArg Set.range (funext fun w => wtSpan_reindexUnits (b := L.bW) eW uW w),
    congrArg Set.range (funext fun w => wtSpan_reindexUnits (b := L.bV) eV uV w)⟩

variable (L) in
/-- `L.opp` has the same weight spaces as `L`, relabelled by `w ↦ −w` (`wtSpan_neg_wt`). -/
theorem sameWtSpaces_opp : SameWtSpacesW L L.opp ∧ SameWtSpacesV L L.opp := by
  refine ⟨?_, ?_⟩
  · change Set.range (wtSpan L.bW (-L.wtW)) = Set.range (wtSpan L.bW L.wtW)
    rw [show wtSpan L.bW (-L.wtW) = wtSpan L.bW L.wtW ∘ Neg.neg from
      funext fun w => wtSpan_neg_wt w]
    exact neg_surjective.range_comp _
  · change Set.range (wtSpan L.bV (-L.wtV)) = Set.range (wtSpan L.bV L.wtV)
    rw [show wtSpan L.bV (-L.wtV) = wtSpan L.bV L.wtV ∘ Neg.neg from
      funext fun w => wtSpan_neg_wt w]
    exact neg_surjective.range_comp _

/-- **The weight spaces are intrinsic to `M`**: two reduced data with the same Levi subgroup have
the same weight spaces up to relabelling (`range_wtSpan_eq_of_flagLevi_eq` on each factor). -/
theorem sameWtSpaces_of_M_eq (hM : L'.M = L.M) : SameWtSpacesW L L' ∧ SameWtSpacesV L L' := by
  have hτ : ∃ τ : F, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k) :=
    ⟨2, two_ne_zero, two_zpow_injective⟩
  obtain ⟨hW, hV⟩ := comap_fst_inf_comap_snd_le_iff.1 hM.le
  obtain ⟨hW', hV'⟩ := comap_fst_inf_comap_snd_le_iff.1 hM.ge
  exact ⟨range_wtSpan_eq_of_flagLevi_eq d.nondeg L.hsW L'.hsW L.reducedW L'.reducedW hτ
      (hW.antisymm hW'),
    range_wtSpan_eq_of_flagLevi_eq d.nondeg_QV L.hsV L'.hsV L.reducedV L'.reducedV hτ
      (hV.antisymm hV')⟩

/-- `A_M(F)` depends only on `M`. -/
theorem AMF_eq_of_M_eq (hM : L'.M = L.M) : L'.AMF = L.AMF :=
  AMF_eq_of_sameWtSpaces (sameWtSpaces_of_M_eq hM).1 (sameWtSpaces_of_M_eq hM).2

end ReducedLeviDatum

/-! ## 4. Image of a Levi datum under orthogonal automorphisms -/

/-- **Image of a flag Levi datum under `(φW, φV)`** (generalizing `FlagLeviDatum.conjV`). -/
def FlagLeviDatum.mapIsom {d : GGPData F} (L : d.FlagLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) : d.FlagLeviDatum where
  FW := L.FW.map φW
  FV := L.FV.map φV
  ιW := L.ιW
  ιV := L.ιV
  bW := L.bW.map φW.toLinearEquiv
  wtW := L.wtW
  bV := L.bV.map φV.toLinearEquiv
  wtV := L.wtV
  hsW := L.hsW.map φW
  hsV := L.hsV.map φV

theorem FlagLeviDatum.isomAut_mem_M_mapIsom_iff {d : GGPData F} (L : d.FlagLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) (g : ↥d.G) :
    d.isomAut φW φV g ∈ (L.mapIsom φW φV).M ↔ g ∈ L.M :=
  and_congr (isomMulEquiv_mem_flagLevi_map_iff d.nondeg φW L.bW L.wtW (d.fst g))
    (isomMulEquiv_mem_flagLevi_map_iff d.nondeg_QV φV L.bV L.wtV (d.snd g))

/-- **Image of a reduced Levi datum under `(φW, φV)`**. -/
def ReducedLeviDatum.mapIsom {d : GGPData F} (L : d.ReducedLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) : d.ReducedLeviDatum where
  toFlagLeviDatum := L.toFlagLeviDatum.mapIsom φW φV
  reducedW := by
    change ¬ IsHypPlane (d.QW.comp (wtSpan (L.bW.map φW.toLinearEquiv) L.wtW 0).subtype)
    rw [wtSpan_map L.bW L.wtW φW.toLinearEquiv 0]
    exact (isHypPlane_iff_of_isometryEquiv (φW.submoduleMap (wtSpan L.bW L.wtW 0))).not.1 L.reducedW
  reducedV := by
    change ¬ IsHypPlane (d.QV.comp (wtSpan (L.bV.map φV.toLinearEquiv) L.wtV 0).subtype)
    rw [wtSpan_map L.bV L.wtV φV.toLinearEquiv 0]
    exact (isHypPlane_iff_of_isometryEquiv (φV.submoduleMap (wtSpan L.bV L.wtV 0))).not.1 L.reducedV

end GGPData

end GSpinGGP
