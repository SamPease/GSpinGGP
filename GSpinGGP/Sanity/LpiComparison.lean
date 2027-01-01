/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.EmptyFlag
import GSpinGGP.GGP.GLLiftTopology
import GSpinGGP.GGP.GSpinIsomAut
import GSpinGGP.Sanity.ExplicitIntertwining
import GSpinGGP.Sanity.ParIndStagesAudit
import GSpinGGP.TraceFormula.MirabolicComparison

/-!
# Checks of the definitions in `TraceFormula/MirabolicComparison.lean`

* `exists_isMirabolicLeviMap`: the first field of `GGPData.MirabolicComparison` holds, over every
  local field: there is an isomorphism of topological groups `GL(Z') × G̃(F) ≅ P/U` which satisfies
  `GGPData.IsMirabolicLeviMap`.
* `toyD_lpiNeZero`: `𝓛_1 ≠ 0` for the datum `toyD`, where `H = A_{G,H}`.
* `agActsBy_one`: on `gl2Data`, `A_G(F)` acts through the trivial representation by the trivial
  character.

Not covered: the equivalence `GGPData.MirabolicComparison.lpiNeZero_iff`.
-/

noncomputable section

open Matrix Topology GSpinGGP.AxiomRedTeam

namespace GSpinGGP.Sanity

open GGPData

section LeviMap

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

omit [LocalField F] in
private theorem len_eq_zero_of_top_eq_bot {V : Type*} [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (Fl : IsotropicFlag Q) (h : Fl.top = ⊥) : Fl.len = 0 := by
  by_contra h0
  refine (Fl.strictMono (show (0 : Fin (Fl.len + 1)) < Fin.last Fl.len from
    Fin.pos_of_ne_zero fun e => h0 (congrArg Fin.val e))).ne ?_
  exact Fl.sub_zero.trans h.symm

/-- **The Levi quotient of the stabilizer of `Z'` is `GL(Z') × G̃(F)`**, by a map as in
`GGPData.IsMirabolicLeviMap`. -/
theorem exists_isMirabolicLeviMap (d : GGPData F) (FW : IsotropicFlag d.auxData.QW)
    (FV : IsotropicFlag d.auxData.QV) (hW : FW.top = ⊥) (hlen : FV.len ≤ 1)
    (hV : FV.top = Submodule.span F (Set.range d.auxE)) :
    ∃ j : (GL (Fin (d.r + 1)) F × ↥d.G) ≃ₜ* d.auxData.LeviQuot FW FV,
      IsMirabolicLeviMap (j.toMulEquiv.toMonoidHom) := by
  have hW0 := len_eq_zero_of_top_eq_bot FW hW
  let φ₀ : GL (Fin (d.r + 1)) F × ↥d.G →* ↥d.auxData.G :=
    d.auxData.pair.comp (((GSpin.map d.auxIso.toIsometry d.nondeg_QV).comp
      (d.snd.comp (MonoidHom.snd _ _))).prod ((glLeviHom d.auxData.nondeg_QV d.nondeg
        d.isHypFrame_aux).comp ((MonoidHom.fst _ _).prod (d.fst.comp (MonoidHom.snd _ _)))))
  have hφ₀ : ∀ x, φ₀ x ∈ d.auxData.whittB FW FV := fun x =>
    ⟨GSpin.map_mem_flagStab _ d.nondeg_QV _ (fun y z hz => by
        have hz0 : z = 0 := (Submodule.mem_bot F).1 (hW.le hz)
        rw [hz0, QuadraticMap.polar_zero_right]) _,
      glLeviHom_mem_flagStab d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux hlen hV _⟩
  let j : GL (Fin (d.r + 1)) F × ↥d.G →* d.auxData.LeviQuot FW FV :=
    (QuotientGroup.mk' ((d.auxData.whittU FW FV).subgroupOf (d.auxData.whittB FW FV))).comp
      (φ₀.codRestrict _ hφ₀)
  have hU : flagUnip FW = ⊥ := flagUnip_of_len_eq_zero d.auxData.nondeg FW hW0
  have hinj : Function.Injective j := (injective_iff_map_eq_one j).2 fun ⟨A, g⟩ h => by
    obtain ⟨h1, h2⟩ : φ₀ (A, g) ∈ d.auxData.whittU FW FV :=
      (QuotientGroup.eq_one_iff (⟨φ₀ (A, g), hφ₀ (A, g)⟩ : ↥(d.auxData.whittB FW FV))).1 h
    have h3 : GSpin.map d.auxIso.toIsometry d.nondeg_QV (d.snd g) = 1 :=
      Subgroup.mem_bot.1 (hU ▸ h1)
    have h4 : ((A, d.fst g) : GL (Fin (d.r + 1)) F × GSpin d.QW) = 1 :=
      eq_one_of_glLeviHom_mem_flagUnip d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux hlen hV h2
    have h5 : d.snd g = 1 :=
      (GSpin.isClosedEmbedding_map d.auxIso.toIsometry d.nondeg_QV).injective (h3.trans
        (map_one _).symm)
    have h6 : d.fst g = 1 := congrArg Prod.snd h4
    have h7 : g = 1 := by
      rw [← d.pair_fst_snd g, h5, h6]
      exact map_one d.pair
    exact Prod.ext (show A = 1 from congrArg Prod.fst h4) h7
  have hsurj : Function.Surjective j := fun y => by
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, hx⟩ := exists_glLeviHom_inv_mul_mem d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux
      hlen hV p.property.2
    obtain ⟨g₂, hg₂⟩ : ∃ g₂, GSpin.map d.auxIso.toIsometry d.nondeg_QV g₂ = d.auxData.fst p :=
      (GSpin.mapEquiv d.nondeg_QV d.auxData.nondeg d.auxIso).surjective _
    refine ⟨(x.1, d.pair (x.2, g₂)), QuotientGroup.eq.2 ⟨?_, ?_⟩⟩
    · change (GSpin.map d.auxIso.toIsometry d.nondeg_QV g₂)⁻¹ * d.auxData.fst p ∈ flagUnip FW
      rw [hg₂, inv_mul_cancel]
      exact one_mem _
    · exact hx
  have hcont : Continuous j := by
    refine QuotientGroup.continuous_mk.comp (Continuous.subtype_mk ?_ _)
    exact d.auxData.continuous_pair.comp
      (((GSpin.isClosedEmbedding_map d.auxIso.toIsometry d.nondeg_QV).continuous.comp
        (d.continuous_snd.comp continuous_snd)).prodMk
      ((continuous_glLeviHom d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux).comp
        (continuous_fst.prodMk (d.continuous_fst.comp continuous_snd))))
  have := secondCountableTopology_GL F (Fin (d.r + 1))
  have : LocallyCompactSpace (d.auxData.LeviQuot FW FV) := inferInstance
  have hopen : IsOpenMap j := MonoidHom.isOpenMap_of_sigmaCompact j hsurj hcont
  let e : GL (Fin (d.r + 1)) F × ↥d.G ≃* d.auxData.LeviQuot FW FV :=
    MulEquiv.ofBijective j ⟨hinj, hsurj⟩
  refine ⟨{ e with
    continuous_toFun := hcont
    continuous_invFun := (e.toEquiv.toHomeomorphOfContinuousOpen hcont hopen).symm.continuous },
    fun A g => ⟨⟨φ₀ (A, g), hφ₀ (A, g)⟩, rfl, rfl⟩⟩

end LeviMap

section PAdic

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **`𝓛_1 ≠ 0` for `toyD`.** -/
theorem toyD_lpiNeZero (ψ : NontrivialAddChar F) (IW : (toyD (F := F)).IwasawaDatum) :
    (toyD (F := F)).LpiNeZero (CentralCharOn.one _) ψ IW (trivialRep ↥(toyD (F := F)).G) := by
  have h (a : (trivialRep ↥(toyD (F := F)).G).H) :
      a ∈ localSmoothVectors F (trivialRep ↥(toyD (F := F)).G) := by
    rw [localSmoothVectors_of_isUltrametricDist]
    exact (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun u _ => trivialRep_ρ_apply _ u a⟩
  refine ⟨(1 : ℂ), h _, (1 : ℂ), h _, ?_⟩
  rw [toyD_Lpi_trivialRep, map_one, mul_one]
  exact one_ne_zero

/-- **`A_G(F)` acts through `σ = 1` by `χ = 1`** on `gl2Data`. -/
theorem agActsBy_one : (gl2TrivialParIndData (F := F)).AGActsBy (CentralCharOn.one _) := fun _ =>
  (ContinuousLinearMap.ext fun v => (one_smul ℂ v).symm)

end PAdic

end GSpinGGP.Sanity
