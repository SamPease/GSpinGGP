/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieTorusDims
import GSpinGGP.TraceFormula.LuoTorusHyps
import GSpinGGP.TraceFormula.NilRegGammaFinite
import GSpinGGP.GGP.RegularRank
import GSpinGGP.Foundations.SoSplit
import GSpinGGP.GGP.SemisimpleNbhd

/-!
# The dimension of `𝔱⁰ = Lie(T_x)`

For `x ∈ Γ(G,H)`, with `W'_x` the fixed space of `P(x)` and `W''_x = (W'_x)^⊥`:

* `finrank_lieTorus_eq_finrank_soCent`: `X ↦ (ad X)|_{W''_x}` identifies `𝔱⁰` with
  `so(W''_x)_{P(x)}` (`exists_mem_lieTorus_adV_eq`; an element of `𝔱⁰` kills `W'_x`).
* `finrank_lieTorus_torusOf`: hence `dim 𝔱⁰ = ⌊dim W''_x / 2⌋`, since `P(x)` is a semisimple
  isometry of `W''_x` of determinant `1` with abelian centralizer in `so(W''_x)`
  (`finrank_soCent_of_commute_of_charZero`, `movedPartAbelian_of_isGammaElt`).
* `sub_finrank_fixedSub_eq_two_mul`, `sub_finrank_commonFixed_eq_two_mul`:
  `dim W − dim W'_x = 2 dim 𝔱⁰` (`dim W''_x` is even, `even_finrank_movedSub`).
-/

noncomputable section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **`𝔱⁰ ≅ so(W''_x)_{P(x)}`** for `x ∈ Γ(G,H)` (Thesis Prop 12.1.1(iii)): `X ↦ (ad X)|_{W''_x}`
is injective (`ad X` kills `W'_x`, and `ad` is injective on `so_Cliff(W)`) and onto (extend by `0`
on `W'_x`, `exists_mem_lieTorus_adV_eq`). -/
theorem finrank_lieTorus_eq_finrank_soCent {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    finrank F ↥(d.lieTorus (d.torusOf x)) =
      finrank F ↥(soCent (d.QW.comp ((bform d.QW).orthogonal (fixedSub x)).subtype)
        ((specP d.QW x : Module.End F (Fin d.m → F)).restrict
          (mapsTo_specP_fixedSub d.nondeg x).2)) := by
  set A := fixedSub x with hAdef
  set B := (bform d.QW).orthogonal A with hBdef
  set P : Module.End F (Fin d.m → F) := (specP d.QW x : Module.End F (Fin d.m → F)) with hPdef
  have hc : IsCompl A B := d.isCompl_fixedSub_W hx
  have horth : ∀ u ∈ A, ∀ w ∈ B, bform d.QW u w = 0 := fun u hu w hw => hw u hu
  have hPA : ∀ v ∈ A, P v ∈ A := (mapsTo_specP_fixedSub d.nondeg x).1
  have hPB : ∀ v ∈ B, P v ∈ B := (mapsTo_specP_fixedSub d.nondeg x).2
  have hfix : commonFixed (d.torusOf x) = A := d.commonFixed_torusOf x
  -- `ad X ∈ so(W)_{P(x)}` preserves `W''_x` for `X ∈ 𝔱⁰`
  have hmem : ∀ X ∈ d.lieTorus (d.torusOf x), adV d.QW X ∈ soCent d.QW P := fun X hX =>
    mem_soCent.2 ⟨bform_adV hX.1.1, ((commute_iff_adV d.nondeg x hX.1.1).mp
      (hX.2.1 x (d.self_mem_torusOf x))).symm⟩
  have hkill : ∀ X ∈ d.lieTorus (d.torusOf x), ∀ a ∈ A, adV d.QW X a = 0 := fun X hX a ha =>
    hX.2.2 a (hfix ▸ ha)
  have hmapsB : ∀ X ∈ d.lieTorus (d.torusOf x), Set.MapsTo (adV d.QW X) B B := fun X hX =>
    mapsTo_orthogonal_of_skew (bform_adV hX.1.1) fun a ha => by
      rw [hkill X hX a ha]; exact A.zero_mem
  let φ : ↥(d.lieTorus (d.torusOf x)) →ₗ[F]
      ↥(soCent (d.QW.comp B.subtype) (P.restrict hPB)) :=
    { toFun := fun X => ⟨(adV d.QW X).restrict (hmapsB X X.2),
        restrict_mem_soCent hPB (hmem X X.2) (hmapsB X X.2)⟩
      map_add' := fun X Y => Subtype.ext (LinearMap.ext fun v => Subtype.ext (by
        change adV d.QW ((X : CliffordAlgebra d.QW) + Y) v = adV d.QW X v + adV d.QW Y v
        rw [map_add, LinearMap.add_apply]))
      map_smul' := fun c X => Subtype.ext (LinearMap.ext fun v => Subtype.ext (by
        change adV d.QW (c • (X : CliffordAlgebra d.QW)) v = c • adV d.QW X v
        rw [map_smul, LinearMap.smul_apply])) }
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun X hX0 => ?_
    have hB0 : ∀ b ∈ B, adV d.QW X b = 0 := fun b hb =>
      congrArg Subtype.val (LinearMap.congr_fun (congrArg Subtype.val hX0) ⟨b, hb⟩)
    have h0 : adV d.QW X = 0 := LinearMap.ext fun v => by
      obtain ⟨a, b, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl hc v
      rw [map_add, hkill X X.2 a a.2, hB0 b b.2, add_zero, LinearMap.zero_apply]
    exact Subtype.ext (eq_zero_of_mem_soSub_of_adV_eq_zero d.nondeg X.2.1 h0)
  have hsurj : Function.Surjective φ := by
    rintro ⟨N, hN⟩
    have h0 : (0 : Module.End F A) ∈ soCent (d.QW.comp A.subtype) (P.restrict hPA) := zero_mem _
    set S := sumEnd hc 0 N with hS
    have hSm := mem_soCent.1 (sumEnd_mem_soCent horth hc hPA hPB h0 hN)
    have hSA : ∀ w ∈ A, S w = 0 := fun w hw => by
      have := sumEnd_left hc (0 : Module.End F A) N ⟨w, hw⟩
      simpa using this
    obtain ⟨Y, hY, hYS⟩ := d.exists_mem_lieTorus_adV_eq hx hSm.1 hSm.2.symm hSA
    refine ⟨⟨Y, hY⟩, Subtype.ext (LinearMap.ext fun b => Subtype.ext ?_)⟩
    change adV d.QW Y b = (N b : Fin d.m → F)
    rw [hYS]
    exact sumEnd_right hc _ _ b
  exact (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq

/-- **`dim 𝔱⁰ = ⌊dim W''_x / 2⌋`** for `x ∈ Γ(G,H)`, `W''_x = (W'_x)^⊥` (Thesis Prop 12.1.1(iii)):
`𝔱⁰ ≅ so(W''_x)_{P(x)}` (`finrank_lieTorus_eq_finrank_soCent`), and `P(x)|_{W''_x}` is a semisimple
isometry of determinant `1` whose centralizer in `so(W''_x)` is abelian
(`finrank_soCent_of_commute_of_charZero`). -/
theorem finrank_lieTorus_torusOf {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    finrank F ↥(d.lieTorus (d.torusOf x)) =
      finrank F ↥((bform d.QW).orthogonal (fixedSub x)) / 2 := by
  set A := fixedSub x with hAdef
  set B := (bform d.QW).orthogonal A with hBdef
  set P : Module.End F (Fin d.m → F) := (specP d.QW x : Module.End F (Fin d.m → F)) with hPdef
  have hc : IsCompl A B := d.isCompl_fixedSub_W hx
  have horth : ∀ u ∈ A, ∀ w ∈ B, bform d.QW u w = 0 := fun u hu w hw => hw u hu
  have horth' : ∀ u ∈ B, ∀ w ∈ A, bform d.QW u w = 0 := fun u hu w hw => by
    rw [bform_comm]; exact hu w hw
  have hPA : ∀ v ∈ A, P v ∈ A := (mapsTo_specP_fixedSub d.nondeg x).1
  have hPB : ∀ v ∈ B, P v ∈ B := (mapsTo_specP_fixedSub d.nondeg x).2
  have h0 : (0 : Module.End F A) ∈ soCent (d.QW.comp A.subtype) (P.restrict hPA) := zero_mem _
  rw [d.finrank_lieTorus_eq_finrank_soCent hx]
  refine finrank_soCent_of_commute_of_charZero (isNondeg_comp_subtype horth' d.nondeg hc.symm)
    (fun u w => by
      rw [bform_comp_subtype, bform_comp_subtype]
      exact bform_specP x u w)
    ((isSemisimple_specP_of_isSS d.QW x hx.1).restrict hPB) ?_ ?_
  · -- `det P(x) = det P(x)|_{W'} · det P(x)|_{W''}` and `P(x)|_{W'} = 1`
    have hd := det_eq_det_restrict_mul_det_restrict hc hPA hPB
    have hid : P.restrict hPA = LinearMap.id := LinearMap.ext fun a => Subtype.ext
      ((d.mem_fixedSub_iff).1 a.2)
    rw [hid, LinearMap.det_id, one_mul] at hd
    rw [← hd]
    exact det_specP x
  · -- extend by `0` on `W'_x`: the extensions are `ad Y` with `Y ∈ 𝔱⁰`, which commute
    intro N₁ hN₁ N₂ hN₂
    have lift : ∀ N ∈ soCent (d.QW.comp B.subtype) (P.restrict hPB),
        ∃ Y ∈ d.lieTorus (d.torusOf x), adV d.QW Y = sumEnd hc 0 N := fun N hN => by
      have hSm := mem_soCent.1 (sumEnd_mem_soCent horth hc hPA hPB h0 hN)
      refine d.exists_mem_lieTorus_adV_eq hx hSm.1 hSm.2.symm fun w hw => ?_
      have := sumEnd_left hc (0 : Module.End F A) N ⟨w, hw⟩
      simpa using this
    obtain ⟨Y₁, hY₁, e₁⟩ := lift N₁ hN₁
    obtain ⟨Y₂, hY₂, e₂⟩ := lift N₂ hN₂
    have hcomm := (d.commute_adV_of_mem_lieTorus hx hY₁ hY₂).eq
    rw [e₁, e₂] at hcomm
    refine LinearMap.ext fun b => Subtype.ext ?_
    have := congrArg (fun M : Module.End F (Fin d.m → F) => M b) hcomm
    simpa only [mul_apply_eq_comp, sumEnd_right] using this

/-- **`dim W − dim W'_x = 2 dim 𝔱⁰`** for `x ∈ Γ(G,H)` (`finrank_lieTorus_torusOf`;
`W''_x = (P(x) − 1)W` and `(W'_x)^⊥` are both complements of `W'_x`, and `dim W''_x` is even,
`even_finrank_movedSub`). -/
theorem sub_finrank_fixedSub_eq_two_mul {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    d.m - finrank F ↥(fixedSub x) = 2 * finrank F ↥(d.lieTorus (d.torusOf x)) := by
  have heven := even_finrank_movedSub d.nondeg x hx.1
  rw [d.finrank_lieTorus_torusOf hx]
  have h1 := Submodule.finrank_add_eq_of_isCompl (d.isCompl_fixedSub_W hx)
  have h2 := Submodule.finrank_add_eq_of_isCompl
    (isCompl_fixedSub_movedSub x (fixedSub_inf_movedSub_of_isSS x hx.1))
  rw [Module.finrank_fin_fun] at h1 h2
  obtain ⟨k, hk⟩ := heven
  omega

/-- `sub_finrank_fixedSub_eq_two_mul` for a torus `T = T_x` of `𝒯`: `dim W − dim W^T = 2 dim 𝔱⁰`,
the hypothesis `hdim` of `torusIntegralLie_lieScale_sq_of_rank`. -/
theorem sub_finrank_commonFixed_eq_two_mul (T : d.GammaTorus) :
    d.m - finrank F ↥(commonFixed T.1) = 2 * finrank F ↥(d.lieTorus T.1) := by
  obtain ⟨_, x, hx, rfl⟩ := T
  rw [d.commonFixed_torusOf x]
  exact d.sub_finrank_fixedSub_eq_two_mul hx

end GGPData

end GSpinGGP
