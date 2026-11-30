/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.CentralAtom
import GSpinGGP.TraceFormula.LieHypW
import GSpinGGP.TraceFormula.LuoGamma
import GSpinGGP.TraceFormula.GermTranslate
import GSpinGGP.TraceFormula.HypPlaneSoW
import GSpinGGP.TraceFormula.SOVGermUnique

/-!
# `m_geom(θ)` is a germ at `1` when `W` is a hyperbolic plane

When `W` is a hyperbolic plane, `GSpin(W)` is a split torus, so `Γ(G,H)` consists of the
central scalars: for `x ∈ Γ(G,H)` the torus `T_x` is `T_1 = F^×`
(`torusOf_eq_torusOf_one_of_isGammaElt`: by `exists_luo_isGammaElt_torusOf_eq`, the image of
`T_x` is Luo's `H''_X` for some `X ∈ Γ^Lie(Ḡ, H̄)`, and only `X = 0` has compact `H''_X`,
`not_compactSpace_torusH`).  Hence `Γ(G,H)` is the single class `[T_1]` and
`m_geom(θ) = c_{θ, O_1}(1)` (`mGeom_eq_germ_one_of_hypW`; Thesis Prop 12.1.1 for this case; the
central translation of germs is `germ_diag_central_eq_germ_one` in `GGP/CentralAtom.lean`).  Also W1's `c_θ(0) = 1` for
`θ = 1` (`cThetaW_one_zero_of_hypW`), and `O_1` is the regular orbit of `𝔤` (`OrbitSpec d 1` is
vacuous, `orbitChoice_one_eq_of_hypW`).
-/

noncomputable section

open MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (ψ : NontrivialAddChar F)
  (d : GGPData F)

/-- **`T_x = T_1` for `x ∈ Γ(G,H)` when `W` is a hyperbolic plane.**  The image of `T_x` under
`t ↦ (P(t), P(t) ⊕ 1)` is Luo's `H''_X` for some `X ∈ Γ^Lie(Ḡ, H̄)`
(`exists_luo_isGammaElt_torusOf_eq`); `H''_X = SO(W)_X` is not compact for `X ≠ 0`
(`not_compactSpace_torusH`), so `X = 0`, `H''_0 = 1`, and `T_x` lies in the kernel `F^× = T_1`
of `P`. -/
theorem torusOf_eq_torusOf_one_of_isGammaElt (hW : IsHypPlane d.QW) {x : ↥(GSpin d.QW)}
    (hx : d.IsGammaElt x) : d.torusOf x = d.torusOf 1 := by
  obtain ⟨X, hX, hT⟩ := d.exists_luo_isGammaElt_torusOf_eq hx
  have hX0 : X = 0 := by
    by_contra h0
    refine LuoDatum.not_compactSpace_torusH (L := d.luoOf) hW hX.1 h0 ?_
    have hc : IsCompact ((d.luoOf.torusOf X : Set d.luoOf.Ambˣ)) :=
      isCompact_iff_compactSpace.2 hX.2.2.2
    set u : d.luoOf.Ambˣ → d.luoOf.EndWˣ := fun g => d.luoOf.unitFst g with hu
    have hcont : Continuous u := by
      have : IsModuleTopology F (Module.End F d.luoOf.W) := ⟨rfl⟩
      exact Continuous.units_map _
        (IsModuleTopology.continuous_of_linearMap d.luoOf.fstA.toLinearMap)
    have himg : u '' (d.luoOf.torusOf X : Set d.luoOf.Ambˣ) =
        (d.luoOf.torusH X : Set d.luoOf.EndWˣ) := by
      ext g
      constructor
      · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
        simp only [hu, LuoDatum.unitFst_diagU]; exact hh
      · intro hg
        exact ⟨d.luoOf.diagU g, ⟨g, hg, rfl⟩, LuoDatum.unitFst_diagU _ _⟩
    have hci := hc.image hcont
    rw [himg] at hci
    exact isCompact_iff_compactSpace.1 hci
  subst hX0
  have hbot : (d.torusOf x).map (d.toGbarU.comp d.diag) = ⊥ := by
    rw [← hT]
    change (d.luoOf.torusW 0).map d.luoOf.diagU = ⊥
    rw [show d.luoOf.torusW 0 = d.luoOf.torusH 0 from rfl, LuoDatum.torusH_zero]
    exact Subgroup.map_bot _
  ext g
  rw [mem_torusOf_one_iff]
  constructor
  · intro hg
    have : d.toGbarU.comp d.diag g ∈ (⊥ : Subgroup d.luoOf.Ambˣ) := hbot ▸ ⟨g, hg, rfl⟩
    exact (d.toGbarU_comp_diag_eq_one_iff g).1 (Subgroup.mem_bot.1 this)
  · intro hg
    have : g ∈ (scalarGSpin d.QW).range := by rw [← ker_specP d.nondeg]; exact hg
    obtain ⟨c, rfl⟩ := this
    exact d.scalar_mem_torusOf x c

/-- Every element of `T_1` is a central scalar. -/
theorem isCentralW_of_mem_torusOf_one {t : ↥(GSpin d.QW)} (ht : t ∈ d.torusOf 1) :
    IsCentralW d t := by
  show t ∈ (scalarGSpin d.QW).range
  rw [← ker_specP d.nondeg]
  exact (mem_torusOf_one_iff t).1 ht

/-- **`Γ(G,H)` is the single class `[T_1]`** when `W` is a hyperbolic plane. -/
theorem subsingleton_gammaClass_of_hypW (hW : IsHypPlane d.QW) : Subsingleton (GammaClass d) := by
  refine ⟨fun c c' => ?_⟩
  have key : ∀ c : GammaClass d, c = atomClass d := fun c => by
    refine atomClass_unique c ?_
    obtain ⟨x, hx, hxT⟩ := (Quot.out c).2
    rw [← hxT]
    exact d.torusOf_eq_torusOf_one_of_isGammaElt hW hx
  rw [key c, key c']

/-- **`m_geom(θ) = c_{θ, O_1}(1)` when `W` is a hyperbolic plane** (Thesis Prop 12.1.1 for this
case): `Γ(G,H)` is the class of `T_1` (`subsingleton_gammaClass_of_hypW`), `|W(T_1)| = 1`,
`T_1(F)/A_{G,H}(F)` is a point, and the integrand at the central representative `t` is
`c_{θ, O_t}(t)` (`gammaIntegrand_central`), which is `c_{θ, O_1}(1)` for `θ` invariant under
`A_{G,H}(F)` on `G_reg(F)` (`germ_diag_central_eq_germ_one`).  The local expansion at `1` is
assumed to exist (the callers construct one). -/
theorem mGeom_eq_germ_one_of_hypW (hW : IsHypPlane d.QW) {θ : ↥d.G → ℂ}
    (hθ : ∀ c : Fˣ, ∀ y ∈ regularSet d.G d.lie, θ (d.diag (scalarGSpin d.QW c) * y) = θ y)
    (hex : ∃ c, HasGermExpansion d.G d.lie d.bilin ψ θ (d.diag 1) c) :
    mGeom ψ d θ = germ d.G d.lie d.bilin ψ θ (d.diag 1) (orbitChoice d 1) := by
  have := d.subsingleton_gammaClass_of_hypW hW
  have hT : ∀ (T : Subgroup ↥(GSpin d.QW)) (s : ℝ), T = d.torusOf 1 →
      ((weylCardOf d T : ℂ))⁻¹ * torusIntegral ψ d θ T s =
        germ d.G d.lie d.bilin ψ θ (d.diag 1) (orbitChoice d 1) := by
    rintro T s rfl
    rw [weylCardOf_torusOf_one]
    unfold torusIntegral
    rw [integral_probHaar_torusQuot_one]
    set t : ↥(GSpin d.QW) := ((Quotient.out (1 : d.TorusQuot (d.torusOf 1)) :
      ↥(d.torusOf 1)) : ↥(GSpin d.QW))
    have ht : IsCentralW d t :=
      d.isCentralW_of_mem_torusOf_one (Quotient.out (1 : d.TorusQuot (d.torusOf 1))).2
    rw [gammaIntegrand_central ψ _ s t ht, d.germ_diag_central_eq_germ_one ψ hθ hex t ht]
    simp
  have hS : ∀ s, mGeomS ψ d θ s = germ d.G d.lie d.bilin ψ θ (d.diag 1) (orbitChoice d 1) := by
    intro s
    unfold mGeomS
    rw [tsum_eq_single (L := SummationFilter.unconditional (GammaClass d)) (atomClass d)
      fun c hc => (hc (Subsingleton.elim _ _)).elim]
    exact hT _ s out_atomClass
  unfold mGeom
  rw [show mGeomS ψ d θ = fun _ => germ d.G d.lie d.bilin ψ θ (d.diag 1) (orbitChoice d 1) from
    funext hS]
  exact tendsto_const_nhds.limUnder_eq

/-- **`OrbitSpec d 1` is vacuous** when `W` is a hyperbolic plane: `W'_1 = W`, so
`dim V'_1 = dim V` is odd and `dim W'_1 = 2 < 4`. -/
theorem orbitSpec_one_of_hypW (hW : IsHypPlane d.QW) (X : d.ambient) : OrbitSpec d 1 X := by
  have hV : Module.finrank F d.luoOf.V = 2 * (d.r + 1) + 1 :=
    LuoDatum.finrank_V_of_isHypPlane (L := d.luoOf) hW
  have h1 : ¬ Even (Module.finrank F ↥((fixedSub (1 : ↥(GSpin d.QW))).prod
      (⊤ : Submodule F d.Z))) := by
    rw [fixedSub_one_eq_top, Submodule.prod_top, finrank_top]
    change ¬ Even (Module.finrank F d.luoOf.V)
    rw [hV, Nat.not_even_iff_odd]
    exact odd_two_mul_add_one _
  have h2 : ¬ (4 ≤ Module.finrank F ↥(fixedSub (1 : ↥(GSpin d.QW)))) := by
    rw [fixedSub_one_eq_top, finrank_top, Module.finrank_fin_fun]
    have := hW.1
    rw [Module.finrank_fin_fun] at this
    omega
  unfold OrbitSpec
  split_ifs with ha hb
  · exact absurd ha.1 h1
  · exact absurd hb.2 h2

/-- **`O_1` is the regular orbit** when `W` is a hyperbolic plane: `OrbitSpec d 1` is vacuous
(`orbitSpec_one_of_hypW`), so `orbitChoice d 1` is a regular orbit whenever one exists, hence the
regular orbit if there is at most one. -/
theorem orbitChoice_one_eq_of_hypW (hW : IsHypPlane d.QW)
    {O : NilOrbit (grpCentralizer d.G ((d.diag 1 : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((d.diag 1 : ↥d.G) : d.ambientˣ) : d.ambient))}
    (hO : O ∈ NilReg _ _)
    (hsub : (NilReg (grpCentralizer d.G ((d.diag 1 : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((d.diag 1 : ↥d.G) : d.ambientˣ) : d.ambient))).Subsingleton) :
    orbitChoice d 1 = O := by
  have h : ∃ O ∈ NilReg (grpCentralizer d.G (d.diag 1 : d.ambientˣ))
      (lieCentralizer d.lie (((d.diag 1 : d.ambientˣ)) : d.ambient)),
      ∃ X ∈ nilOrbitSet O, OrbitSpec d 1 (X : d.ambient) := by
    refine ⟨O, hO, ⟨(Quotient.out O).1, (Quotient.out O).2.1⟩,
      ⟨(Quotient.out O).2.2, Quotient.out_eq O⟩, d.orbitSpec_one_of_hypW hW _⟩
  have e : orbitChoice d 1 = h.choose := by
    unfold orbitChoice
    exact dite_eq_left h
  rw [e]
  exact hsub h.choose_spec.1 hO

/-- **W1's `c_θ(0) = 1` for `θ = 1`** on `so(W)(F)`, `W` a hyperbolic plane
(`cThetaW_zero_of_isLocallyConstant`). -/
theorem cThetaW_one_zero_of_hypW (hW : IsHypPlane d.QW) :
    d.luoOf.cThetaW ψ (fun _ => 1) 0 = 1 :=
  LuoDatum.cThetaW_zero_of_isLocallyConstant (L := d.luoOf) hW ψ (IsLocallyConstant.const 1)

end GGPData

end GSpinGGP
