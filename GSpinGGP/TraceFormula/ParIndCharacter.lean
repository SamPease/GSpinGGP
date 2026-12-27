/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.InducedCharacter
import GSpinGGP.TraceFormula.QCContinuous
import GSpinGGP.TraceFormula.LeviGammaCount
import GSpinGGP.Foundations.GermRegularCongr
import GSpinGGP.Foundations.HyperbolicSplit

/-!
# The character of a parabolically induced representation on `G_reg(F)` and its germs

Pointwise consequences of `bp_eq_3_4_3_parInd` and `waldspurger2010_lemme_2_3`
(`Literature/InducedCharacter.lean`), together with the unified extraction of a shared flag Levi
datum `L`, Levi map `Φ`, isometric embedding `j : W̃ → W`, and hyperbolic decompositions from
`IsLeviEmbedding`:

* `GGPData.FlagLeviDatum.IsLeviMap.weylDisc_lie_grpHom`: `D^L(ι g) = D^{G̃}(g)` directly from
  `hΦ : L.IsLeviMap Φ`, unifying the direct and swapped cases.
* `GGPData.IsLeviEmbedding.exists_flagLeviDatum_isLeviMap`: extracts `L`, `j`, `v`, `Φ`,
  `hΦ : L.IsLeviMap Φ`, the quotient identification `L.equivLeviQuot (hΦ.grpHom g) = ι g`, the
  diagonal conjugacy `(1, v) · ι(diag' x) · (1, v)⁻¹ = diag (μ x)`, and the hyperbolic
  decompositions for the **same** `L`.
* `GGPData.eqOn_charG_parInd`: for tempered `D.σ`, `d.indFun L θ_σ` is a quasi-character and
  agrees pointwise on `G_reg(F)` with `charG d (d.parInd D)`.
* `GGPData.isQuasiCharacter_charG_parInd`: `charG d (d.parInd D)` is a quasi-character of `G(F)`.
* `GGPData.germ_charG_parInd`: at every semisimple `x ∈ G(F)` and regular nilpotent orbit `O` of
  `𝔤_x`, `c_{θ_{i_P^G σ}, O}(x)` is given by Waldspurger's germ formula
  (`waldspurger2010_lemme_2_3`).

Sources: Thesis §3.5.3, Lemma 7.3.1, Prop. 7.4.1(i); Beuzart-Plessis, Astérisque 418 (2020),
§3.4 (3.4.2)–(3.4.3), p. 70, and Prop. 4.7.1, p. 100; Waldspurger, arXiv:0904.0314, §2.3, Lemme,
p. 15.  Non-archimedean with real counterpart: the same formulas hold over `ℝ` (Beuzart-Plessis
§3.4, §4.7).
-/

noncomputable section

open Module CliffordAlgebra MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Discriminant along a Levi map and shared extraction from `IsLeviEmbedding` -/

/-- **`D^L(ι g) = D^{G̃}(g)` along any Levi map `Φ`** (unifying `weylDisc_lie_pair_map` and
`weylDisc_lie_pair_map_swap`). -/
theorem FlagLeviDatum.IsLeviMap.weylDisc_lie_grpHom {d d' : GGPData F} {L : d.FlagLeviDatum}
    {Φ : d'.ambient →ₐ[F] d.ambient} (hΦ : L.IsLeviMap Φ) (g : ↥d'.G) :
    weylDisc L.lie (hΦ.grpHom g : d.ambientˣ) = weylDisc d'.lie (g : d'.ambientˣ) := by
  rcases hΦ with ⟨jW, jV, hW0, hV0, rfl⟩ | ⟨jW, jV, hW0, hV0, rfl⟩
  · exact L.weylDisc_lie_pair_map jW jV hW0 hV0 g
  · exact L.weylDisc_lie_pair_map_swap jW jV hW0 hV0 g

/-- **Shared Levi datum, Levi map, embedding, and hyperbolic decompositions from
`IsLeviEmbedding`**: constructs a single flag Levi datum `L` with flags `(FW, FV)`, an isometric
embedding `j : W̃ → W`, a conjugator `v ∈ GSpin(V)`, and a Levi map `Φ` with `hΦ : L.IsLeviMap Φ`
such that:
* `hW ▸ hV ▸ L.equivLeviQuot (hΦ.grpHom g) = ι g` for every `g ∈ G̃(F)`;
* `(1, v) · ι(diag' x) · (1, v)⁻¹ = diag (GSpin.map j x)` for every `x ∈ GSpin(W̃)`;
* in the direct (resp. swapped) case, `jW`, `jV` have ranges `wtSpan L.bW L.wtW 0`,
  `wtSpan L.bV L.wtV 0`, realize `Φ` and `j`, and satisfy the hyperbolic decompositions
  `W ≅ H^a ⊥ W̃`, `V ≅ H^b ⊥ Ṽ` (resp. `W ≅ H^a ⊥ Ṽ`, `V ≅ H^b ⊥ W̃`). -/
theorem IsLeviEmbedding.exists_flagLeviDatum_isLeviMap {d d' : GGPData F}
    {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {ι : ↥d'.G →* d.LeviQuot FW FV} (hι : d.IsLeviEmbedding FW FV d' ι) :
    ∃ (L : d.FlagLeviDatum) (hW : L.FW = FW) (hV : L.FV = FV)
      (j : d'.QW →qᵢ d.QW) (v : ↥(GSpin d.QV))
      (Φ : d'.ambient →ₐ[F] d.ambient) (hΦ : L.IsLeviMap Φ),
      (∀ g : ↥d'.G, hW ▸ hV ▸ L.equivLeviQuot (hΦ.grpHom g) = ι g) ∧
      (∀ x : ↥(GSpin d'.QW),
        d.inr v * (⟨(hΦ.grpHom (d'.diag x) : d.ambientˣ),
          L.Mamb_le (hΦ.grpHom (d'.diag x)).property⟩ : ↥d.G) * (d.inr v)⁻¹ =
          d.diag (GSpin.map j d'.nondeg x)) ∧
      ((∃ (jW : d'.QW →qᵢ d.QW) (jV : d'.QV →qᵢ d.QV),
          j = jW ∧
          wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap ∧
          wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap ∧
          Φ = ((CliffordAlgebra.map jW).comp (AlgHom.fst F _ _)).prod
            ((CliffordAlgebra.map jV).comp (AlgHom.snd F _ _)) ∧
          Nonempty (d.QW.IsometryEquiv ((hypForm F (finrank F ↥FW.top)).prod d'.QW)) ∧
          Nonempty (d.QV.IsometryEquiv ((hypForm F (finrank F ↥FV.top)).prod d'.QV))) ∨
        (∃ (jW : d'.QV →qᵢ d.QW) (jV : d'.QW →qᵢ d.QV),
          j = jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ) ∧
          wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap ∧
          wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap ∧
          Φ = ((CliffordAlgebra.map jW).comp (AlgHom.snd F _ _)).prod
            ((CliffordAlgebra.map jV).comp (AlgHom.fst F _ _)) ∧
          Nonempty (d.QW.IsometryEquiv ((hypForm F (finrank F ↥FW.top)).prod d'.QV)) ∧
          Nonempty (d.QV.IsometryEquiv ((hypForm F (finrank F ↥FV.top)).prod d'.QW)))) := by
  have fW : ∀ e : GGPData F, finrank F (Fin e.m → F) = e.m := fun _ => finrank_fin_fun F
  have fV : ∀ e : GGPData F, finrank F e.V = e.m + (2 * e.r + 1) := fun e => by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]
  have hconj : ∀ (v : ↥(GSpin d.QV)) (y : ↥(GSpin d.QW)) (z : ↥(GSpin d.QV)),
      d.inr v * d.pair (y, z) * (d.inr v)⁻¹ = d.pair (y, v * z * v⁻¹) := fun v y z => by
    simp only [inr, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inr_apply, ← map_mul,
      ← map_inv, Prod.mk_mul_mk, Prod.inv_mk, one_mul, inv_one, mul_one]
  rcases hι with ⟨jW, jV, hjW, hjV, hdW, hdV, hg⟩ | ⟨jW, jV, hjW, hjV, hdW, hdV, hg⟩
  · obtain ⟨L, rfl, rfl, hW0, hV0⟩ := exists_flagLeviDatum_wtSpan_zero d'.nondeg d'.nondeg_QV
      jW jV hjW hjV (by rw [fW]; omega) (by rw [fV]; omega)
    let Φ : d'.ambient →ₐ[F] d.ambient :=
      ((CliffordAlgebra.map jW).comp (AlgHom.fst F _ _)).prod
        ((CliffordAlgebra.map jV).comp (AlgHom.snd F _ _))
    have hΦ : L.IsLeviMap Φ := Or.inl ⟨jW, jV, hW0, hV0, rfl⟩
    obtain ⟨v, hv⟩ := exists_conj_map_eq_map d'.nondeg d.nondeg_QV
      (jV.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ))
      ((QuadraticMap.Isometry.inl d.QW d.QZ).comp jW) (by rw [fV, fW]; omega)
    have hhypW := equivalent_hypForm_prod_of_isometry_orthogonal d.QW d.nondeg L.FW.top
      (L.FW.isotropic _) d'.nondeg jW hjW (by rw [fW, fW]; omega)
    have hhypV := equivalent_hypForm_prod_of_isometry_orthogonal d.QV d.nondeg_QV L.FV.top
      (L.FV.isotropic _) d'.nondeg_QV jV hjV (by rw [fV, fV]; omega)
    refine ⟨L, rfl, rfl, jW, v, Φ, hΦ, fun g => ?_, fun x => ?_,
      Or.inl ⟨jW, jV, rfl, hW0, hV0, rfl, hhypW, hhypV⟩⟩
    · obtain ⟨p, hp, hιg⟩ := hg g
      exact (L.equivLeviQuot_apply _ p (by rw [hp]; exact Units.ext rfl)).trans hιg.symm
    · have hpair : (⟨(hΦ.grpHom (d'.diag x) : d.ambientˣ),
          L.Mamb_le (hΦ.grpHom (d'.diag x)).property⟩ : ↥d.G) =
          d.pair (GSpin.map jW d'.nondeg x, GSpin.map jV d'.nondeg_QV (d'.incl x)) :=
        Subtype.ext (Units.ext rfl)
      rw [hpair, hconj]
      change d.pair (GSpin.map jW d'.nondeg x,
          v * GSpin.map jV d'.nondeg_QV (GSpin.map _ d'.nondeg x) * v⁻¹) =
        d.pair (GSpin.map jW d'.nondeg x,
          GSpin.map _ d.nondeg (GSpin.map jW d'.nondeg x))
      rw [← GSpin.map_comp, ← GSpin.map_comp, hv]
  · obtain ⟨L, rfl, rfl, hW0, hV0⟩ := exists_flagLeviDatum_wtSpan_zero d'.nondeg_QV d'.nondeg
      jW jV hjW hjV (by rw [fV]; omega) (by rw [fW]; omega)
    let Φ : d'.ambient →ₐ[F] d.ambient :=
      ((CliffordAlgebra.map jW).comp (AlgHom.snd F _ _)).prod
        ((CliffordAlgebra.map jV).comp (AlgHom.fst F _ _))
    have hΦ : L.IsLeviMap Φ := Or.inr ⟨jW, jV, hW0, hV0, rfl⟩
    let j : d'.QW →qᵢ d.QW := jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)
    obtain ⟨v, hv⟩ := exists_conj_map_eq_map d'.nondeg d.nondeg_QV jV
      ((QuadraticMap.Isometry.inl d.QW d.QZ).comp j) (by rw [fV, fW]; omega)
    have hhypW := equivalent_hypForm_prod_of_isometry_orthogonal d.QW d.nondeg L.FW.top
      (L.FW.isotropic _) d'.nondeg_QV jW hjW (by rw [fV, fW]; omega)
    have hhypV := equivalent_hypForm_prod_of_isometry_orthogonal d.QV d.nondeg_QV L.FV.top
      (L.FV.isotropic _) d'.nondeg jV hjV (by rw [fW, fV]; omega)
    refine ⟨L, rfl, rfl, j, v, Φ, hΦ, fun g => ?_, fun x => ?_,
      Or.inr ⟨jW, jV, rfl, hW0, hV0, rfl, hhypW, hhypV⟩⟩
    · obtain ⟨p, hp, hιg⟩ := hg g
      exact (L.equivLeviQuot_apply _ p (by rw [hp]; exact Units.ext rfl)).trans hιg.symm
    · have hpair : (⟨(hΦ.grpHom (d'.diag x) : d.ambientˣ),
          L.Mamb_le (hΦ.grpHom (d'.diag x)).property⟩ : ↥d.G) =
          d.pair (GSpin.map jW d'.nondeg_QV (d'.incl x), GSpin.map jV d'.nondeg x) :=
        Subtype.ext (Units.ext rfl)
      rw [hpair, hconj]
      change d.pair (GSpin.map jW d'.nondeg_QV (GSpin.map _ d'.nondeg x),
          v * GSpin.map jV d'.nondeg x * v⁻¹) =
        d.pair (GSpin.map j d'.nondeg x,
          GSpin.map _ d.nondeg (GSpin.map j d'.nondeg x))
      rw [← GSpin.map_comp, ← GSpin.map_comp, hv]

/-! ## 2. The character of `i_P^G(σ)` on `G_reg(F)` and its germs -/

/-- **The character of `σ` transported to `M(F)` is a quasi-character**: for an irreducible
unitary `D.σ` on `P/U` and matching flag Levi datum `L`, `characterOn σM M_reg` is a
quasi-character of `M(F)` (`hc_character_isQuasiCharacter_admissible_levi`). -/
theorem isQuasiCharacter_characterOn_levi (d : GGPData F) (ψ : NontrivialAddChar F)
    (D : d.ParIndData) (L : d.FlagLeviDatum)
    (hLW : L.FW = D.FW) (hLV : L.FV = D.FV) (hσ : D.σ.IsIrreducible) :
    IsQuasiCharacter L.Mamb L.lie d.bilin ψ
      (characterOn (D.σ.comapCME (hLW ▸ hLV ▸ L.equivLeviQuot)) (regularSet L.Mamb L.lie)) := by
  set σM := D.σ.comapCME (hLW ▸ hLV ▸ L.equivLeviQuot)
  have hσM : σM.IsIrreducible := (UnitaryRep.isIrreducible_comapCME _ D.σ).2 hσ
  obtain ⟨hirr, hadm⟩ := L.smoothRep_isIrreducible_isAdmissible_Mamb hσM
  rw [← characterOn_smoothRep]
  exact hc_character_isQuasiCharacter_admissible_levi d L ψ (smoothRep σM) hirr hadm
    L.restrictForm_lieCentralizer_nondegenerate

/-- **Pointwise formula for `charG d (d.parInd D)` on `G_reg(F)`** (Thesis §3.5.3;
Beuzart-Plessis, Astérisque 418, §3.4 (3.4.2)–(3.4.3), p. 70; Waldspurger, arXiv:0904.0314,
§2.3, Lemme, p. 15).  For tempered `D.σ` and a matching flag Levi datum `L`:
1. `i_M^G(θ_σ)` is a quasi-character of `G(F)` (`waldspurger2010_lemme_2_3`, `indFun_conj`), hence
   continuous on `G_reg(F)` (`continuousOn_regularSet_of_isQuasiCharacter`);
2. `charG d (d.parInd D)` agrees pointwise with `i_M^G(θ_σ)` on `G_reg(F)` (`bp_eq_3_4_3_parInd`,
   `eqOn_charG_of_isCharacterOf_continuousOn`).

Non-archimedean with real counterpart: the same formula holds over `ℝ` (Beuzart-Plessis §3.4). -/
theorem eqOn_charG_parInd (d : GGPData F) (ψ : NontrivialAddChar F)
    (D : d.ParIndData) (L : d.FlagLeviDatum)
    (hLW : L.FW = D.FW) (hLV : L.FV = D.FV) (hσ : IsTempered D.σ) :
    let θσ := characterOn (D.σ.comapCME (hLW ▸ hLV ▸ L.equivLeviQuot)) (regularSet L.Mamb L.lie)
    IsQuasiCharacter d.G d.lie d.bilin ψ (d.indFun L θσ) ∧
      Set.EqOn (charG d (d.parInd D)) (d.indFun L θσ) (regularSet d.G d.lie) := by
  classical
  intro θσ
  have hθσ_qc : IsQuasiCharacter L.Mamb L.lie d.bilin ψ θσ :=
    d.isQuasiCharacter_characterOn_levi ψ D L hLW hLV hσ.1
  have hind_qc : IsQuasiCharacter d.G d.lie d.bilin ψ (d.indFun L θσ) := by
    refine ⟨fun g y _ => d.indFun_conj L θσ g y, fun x hx => ?_⟩
    let r : ConjClasses ↥L.Mamb → ↥L.Mamb := Quotient.out
    have hr : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ), ConjClasses.mk (r c) = c :=
      fun c _ => Quotient.out_eq c
    let g : ConjClasses ↥L.Mamb → d.ambientˣ := fun c =>
      if hc : c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ) then
        ((mem_relConjClasses_mk L.Mamb_le (r c)).1 ((hr c hc).symm ▸ hc)).choose
      else 1
    have hg : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
        g c ∈ d.G ∧ g c * (x : d.ambientˣ) * (g c)⁻¹ = (r c : d.ambientˣ) := fun c hc => by
      simp only [g, dite_eq_left hc]
      exact ((mem_relConjClasses_mk L.Mamb_le (r c)).1 ((hr c hc).symm ▸ hc)).choose_spec
    obtain ⟨cx, hcx, -⟩ := waldspurger2010_lemme_2_3 d ψ L θσ hθσ_qc x hx r g hr hg
    exact ⟨cx, hcx⟩
  have hcont : ContinuousOn (d.indFun L θσ) (regularSet d.G d.lie) :=
    d.continuousOn_regularSet_of_isQuasiCharacter ψ hind_qc
  exact ⟨hind_qc, d.eqOn_charG_of_isCharacterOf_continuousOn (d.parInd D)
    (bp_eq_3_4_3_parInd d D L hLW hLV hσ) hcont⟩

/-- **`charG d (d.parInd D)` is a quasi-character of `G(F)`** (Thesis §3.5.3; Waldspurger,
arXiv:0904.0314, §2.3, Lemme (i), p. 15): it agrees on `G_reg(F)` with the quasi-character
`i_M^G(θ_σ)` (`eqOn_charG_parInd`, `isQuasiCharacter_congr_regularSet_iff`). -/
theorem isQuasiCharacter_charG_parInd (d : GGPData F) (ψ : NontrivialAddChar F)
    (D : d.ParIndData) (hσ : IsTempered D.σ) :
    IsQuasiCharacter d.G d.lie d.bilin ψ (charG d (d.parInd D)) := by
  obtain ⟨L, hLW, hLV⟩ := d.exists_flagLeviDatum D.FW D.FV
  obtain ⟨hqc, heq⟩ := d.eqOn_charG_parInd ψ D L hLW hLV hσ
  exact (isQuasiCharacter_congr_regularSet_iff (conj_mem_regularSet d) heq).2 hqc

open Classical in
/-- **Germs of `charG d (d.parInd D)` at semisimple points** (Thesis Lemma 7.3.1, Prop. 7.4.1(i);
Waldspurger, arXiv:0904.0314, §2.3, Lemme (ii), p. 15): for tempered `D.σ`, a matching flag Levi
datum `L`, semisimple `x ∈ G(F)`, arbitrary representatives `(r, g)` of `X^M(x)`, and a regular
nilpotent orbit `O` of `𝔤_x`, the germ `c_{θ_{i_P^G σ}, O}(x)` equals Waldspurger's induced-germ
sum over `X^M(x)`.

Non-archimedean with real counterpart: the same germ formula holds over `ℝ` (Beuzart-Plessis,
Astérisque 418, Prop. 4.7.1, p. 100). -/
theorem germ_charG_parInd (d : GGPData F) (ψ : NontrivialAddChar F)
    (D : d.ParIndData) (L : d.FlagLeviDatum)
    (hLW : L.FW = D.FW) (hLV : L.FV = D.FV) (hσ : IsTempered D.σ)
    (x : ↥d.G) (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (r : ConjClasses ↥L.Mamb → ↥L.Mamb) (g : ConjClasses ↥L.Mamb → d.ambientˣ)
    (hr : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ), ConjClasses.mk (r c) = c)
    (hg : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
      g c ∈ d.G ∧ g c * (x : d.ambientˣ) * (g c)⁻¹ = (r c : d.ambientˣ))
    {O : NilOrbit (grpCentralizer d.G (x : d.ambientˣ))
      (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))}
    (hO : O ∈ NilReg _ _) :
    let θσ := characterOn (D.σ.comapCME (hLW ▸ hLV ▸ L.equivLeviQuot)) (regularSet L.Mamb L.lie)
    germ d.G d.lie d.bilin ψ (charG d (d.parInd D)) x O =
      ((Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ))⁻¹ *
        ∑ᶠ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
          (Real.sqrt (weylDisc L.lie (r c : d.ambientˣ)) : ℂ) *
          ∑ᶠ O' ∈ NilReg (grpCentralizer L.Mamb (r c : d.ambientˣ))
              (lieCentralizer L.lie ((r c : d.ambientˣ) : d.ambient)),
            if IsInducedFrom
                (lieCentralizer (d.unipLie L.FW L.FV) ((r c : d.ambientˣ) : d.ambient) :
                  Set d.ambient)
                (conjAd F (g c) '' (Subtype.val '' nilOrbitSet O))
                (Subtype.val '' nilOrbitSet O')
            then germ L.Mamb L.lie d.bilin ψ θσ (r c) O' else 0 := by
  intro θσ
  have hθσ_qc : IsQuasiCharacter L.Mamb L.lie d.bilin ψ θσ :=
    d.isQuasiCharacter_characterOn_levi ψ D L hLW hLV hσ.1
  obtain ⟨-, heq⟩ := d.eqOn_charG_parInd ψ D L hLW hLV hσ
  obtain ⟨cx, hcx, hcx_val⟩ := waldspurger2010_lemme_2_3 d ψ L θσ hθσ_qc x hx r g hr hg
  rw [germ_congr_nhds_regularSet hx (Filter.Eventually.of_forall heq) O,
    germ_eq_of_hasGermExpansion d ψ hx hcx hO, hcx_val O hO]

end GGPData

end GSpinGGP
