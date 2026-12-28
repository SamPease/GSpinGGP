/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviGLPart
import GSpinGGP.GGP.MirabolicCentre
import GSpinGGP.GGP.MirabolicTripleExists
import GSpinGGP.GGP.TwistToForm

/-!
# The Levi quotient `P/U` as `GL(Z_W) × GL(Z_V) × G̃`

Let `P = P_{F_W} × P_{F_V}` be the stabilizer of two isotropic flags with at most one step, with
tops `Z_W`, `Z_V`, and `d'` a triple with a Levi embedding `ι : G̃'(F) → M = P/U`
(Thesis §5.1.2, §9.3).

* `exists_isHypFrame_of_orth`: `Z` has a hyperbolic frame whose complement is a given nondegenerate
  subspace orthogonal to `Z` of dimension `dim V − 2 dim Z`.
* `GGPData.IsLeviEmbedding.exists_mulEquiv`: **`M ≅ (GL(Z_W) × GL(Z_V)) × G̃'(F)`** as topological
  groups, `ι` being the inclusion of the last factor and `glLift` that of the general linear groups.
* `GGPData.exists_isLeviEmbedding_auxData`: `(W̃, Ṽ)` is the Levi triple of the triple `(Ṽ, V₁)` for
  the flags `0` and `0 ⊂ Z'`, the two factors being exchanged.
* `GGPData.FlagLeviDatum.mem_glPart_iff_exists_glLift`: for flags with one step, the `GL`-part of
  the Levi subgroup is `GL(Z_W) × GL(Z_V)` times the centre `F^× × F^×`.
-/

noncomputable section

open CliffordAlgebra Module QuadraticMap Topology

namespace GSpinGGP

section Frame

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  {Q : QuadraticForm K V} {Q' : QuadraticForm K V'}

omit [FiniteDimensional K V'] in
/-- **A frame of a totally isotropic subspace with a given complement**: if `j(V')` is orthogonal to
the totally isotropic subspace `Z` and `dim V' + 2 dim Z = dim V`, then `Z` has a basis `e` which is
half of a hyperbolic frame `e, f` with orthogonal complement `j(V')`.
Unified: any field with `2` invertible. -/
theorem exists_isHypFrame_of_orth (hQ : IsNondeg Q) (hQ' : IsNondeg Q') (j : Q' →qᵢ Q)
    {Z : Submodule K V} (hZ : ∀ z ∈ Z, Q z = 0) (hj : ∀ y, ∀ z ∈ Z, polar Q (j y) z = 0)
    (hdim : finrank K V' + 2 * finrank K ↥Z = finrank K V) :
    ∃ e f : Fin (finrank K ↥Z) → V, IsHypFrame Q (LinearMap.range j.toLinearMap) e f ∧
      Submodule.span K (Set.range e) = Z := by
  have hinj := injective_of_isNondeg j hQ'
  have hsup : LinearMap.range j.toLinearMap ⊔
      (bform Q).orthogonal (LinearMap.range j.toLinearMap) = ⊤ := by
    refine (isCompl_orthogonal_of_isNondeg ((isNondeg_iff _).2 ?_)).sup_eq_top
    rintro ⟨_, x, rfl⟩ hx
    have : x = 0 := (isNondeg_iff Q').1 hQ' x fun y => by
      rw [← bform_isometry j]
      exact (bform_comp_subtype Q _ _ _).symm.trans (hx ⟨_, y, rfl⟩)
    exact Subtype.ext (by simp [this])
  obtain ⟨e, f, hF, he, hB⟩ := exists_frame_of_sup_orthogonal hQ (fun z hz => hZ z hz) hsup
    (by rintro _ ⟨y, rfl⟩ z hz; exact hj y z hz)
  have h := hF.finrank_add
  have hE : LinearMap.range j.toLinearMap = orthFrame Q e f :=
    Submodule.eq_of_le_of_finrank_eq hB (by
      rw [LinearMap.finrank_range_of_inj hinj]; omega)
  exact ⟨e, f, hE ▸ hF, he⟩

end Frame

namespace GGPData

section LeviQuot

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

/-- **`P/U ≅ (GL(Z_W) × GSpin(X)) × (GL(Z_V) × GSpin(Y))`** as topological groups, for flags with at
most one step and complements `X`, `Y` of the frames; the class of the image of `(x, y)` under
`glLeviHom` corresponds to `(x, y)`. -/
private theorem exists_leviQuot_equiv {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hW : FW.len ≤ 1) (hV : FV.len ≤ 1) {X Y : Type} [AddCommGroup X] [Module F X]
    [FiniteDimensional F X] [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    {QX : QuadraticForm F X} {QY : QuadraticForm F Y} (hX : IsNondeg QX) (hY : IsNondeg QY)
    {jX : QX →qᵢ d.QW} {jY : QY →qᵢ d.QV} {a b : ℕ} {eW fW : Fin a → Fin d.m → F}
    {eV fV : Fin b → d.V} (hFW : IsHypFrame d.QW (LinearMap.range jX.toLinearMap) eW fW)
    (hFV : IsHypFrame d.QV (LinearMap.range jY.toLinearMap) eV fV)
    (heW : FW.top = Submodule.span F (Set.range eW))
    (heV : FV.top = Submodule.span F (Set.range eV)) :
    ∃ Θ : ((GL (Fin a) F × GSpin QX) × (GL (Fin b) F × GSpin QY)) ≃ₜ* d.LeviQuot FW FV,
      ∀ x y, ∃ p : ↥(d.whittB FW FV), (p : ↥d.G) =
        d.pair (glLeviHom d.nondeg hX hFW x, glLeviHom d.nondeg_QV hY hFV y) ∧
          Θ (x, y) = QuotientGroup.mk p := by
  have : IsTopologicalGroup (GSpin QX) := subgroup_isTopologicalGroup F _ _
  have : IsTopologicalGroup (GSpin QY) := subgroup_isTopologicalGroup F _ _
  have : T2Space (GSpin QX) := subgroup_t2Space F _ _
  have : T2Space (GSpin QY) := subgroup_t2Space F _ _
  have : LocallyCompactSpace (GSpin QX) :=
    subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin QX)
  have : LocallyCompactSpace (GSpin QY) :=
    subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin QY)
  have : SigmaCompactSpace (GSpin QX) :=
    subgroup_sigmaCompactSpace_of_isClosed F _ _ (isClosed_GSpin QX)
  have : SigmaCompactSpace (GSpin QY) :=
    subgroup_sigmaCompactSpace_of_isClosed F _ _ (isClosed_GSpin QY)
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : LocallyCompactSpace ↥(d.whittB FW FV) := (d.isClosed_whittB FW FV).locallyCompactSpace
  -- the projection `π : P → (GL × GSpin(X)) × (GL × GSpin(Y))` and its section `s`
  let π : ↥(d.whittB FW FV) →* (GL (Fin a) F × GSpin QX) × (GL (Fin b) F × GSpin QY) :=
    ((flagProj d.nondeg hX hFW hW heW).comp
      ((d.fst.comp (d.whittB FW FV).subtype).codRestrict _ fun p => p.2.1)).prod
    ((flagProj d.nondeg_QV hY hFV hV heV).comp
      ((d.snd.comp (d.whittB FW FV).subtype).codRestrict _ fun p => p.2.2))
  let s : (GL (Fin a) F × GSpin QX) × (GL (Fin b) F × GSpin QY) →* ↥(d.whittB FW FV) :=
    (d.pair.comp ((glLeviHom d.nondeg hX hFW).prodMap (glLeviHom d.nondeg_QV hY hFV))).codRestrict _
      fun x => ⟨glLeviHom_mem_flagStab d.nondeg hX hFW hW heW x.1,
        glLeviHom_mem_flagStab d.nondeg_QV hY hFV hV heV x.2⟩
  have hs : Continuous s := (d.continuous_pair.comp
    ((continuous_glLeviHom d.nondeg hX hFW).prodMap
      (continuous_glLeviHom d.nondeg_QV hY hFV))).subtype_mk _
  have hπs : ∀ x, π (s x) = x := fun x =>
    Prod.ext (flagProj_glLeviHom d.nondeg hX hFW hW heW x.1)
      (flagProj_glLeviHom d.nondeg_QV hY hFV hV heV x.2)
  have hker : ∀ p, π p = 1 ↔ (p : ↥d.G) ∈ d.whittU FW FV := fun p =>
    Prod.ext_iff.trans (and_congr (flagProj_eq_one_iff d.nondeg hX hFW hW heW)
      (flagProj_eq_one_iff d.nondeg_QV hY hFV hV heV))
  have hπ : IsOpenQuotientMap π := by
    refine isOpenQuotientMap_of_section π s hs hπs ?_
    have : (π.ker : Set ↥(d.whittB FW FV)) = Subtype.val ⁻¹' (d.whittU FW FV : Set ↥d.G) :=
      Set.ext hker
    exact this ▸ (d.isClosed_whittU FW FV).preimage continuous_subtypeVal
  obtain ⟨Θ, hΘ⟩ := exists_continuousMulEquiv_of_isOpenQuotientMap (f := π)
    (g := QuotientGroup.mk' ((d.whittU FW FV).subgroupOf (d.whittB FW FV))) hπ
    QuotientGroup.isOpenQuotientMap_mk fun p => (hker p).trans
      (QuotientGroup.eq_one_iff (N := (d.whittU FW FV).subgroupOf (d.whittB FW FV)) p).symm
  exact ⟨Θ, fun x y => ⟨s (x, y), rfl, by
    rw [← hπs (x, y), hΘ, hπs]; rfl⟩⟩

/-- **`M = (GL(Z_W) × GL(Z_V)) × G̃'(F)`** (Thesis §9.3), for flags with at most one step (possibly
none, when the general linear group is trivial): a Levi embedding `ι` extends to an isomorphism of
topological groups whose restriction to the general linear groups is `glLift` for frames of the tops
of the flags.  Unified: every local field. -/
theorem IsLeviEmbedding.exists_mulEquiv {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hW : FW.len ≤ 1) (hV : FV.len ≤ 1) {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot FW FV}
    (hι : d.IsLeviEmbedding FW FV d' ι) :
    ∃ (eW fW : Fin (finrank F ↥FW.top) → Fin d.m → F) (eV fV : Fin (finrank F ↥FV.top) → d.V)
      (W₀ : Submodule F (Fin d.m → F)) (V₀ : Submodule F d.V)
      (hFW : IsHypFrame d.QW W₀ eW fW) (hFV : IsHypFrame d.QV V₀ eV fV)
      (Ψ : ((GL (Fin (finrank F ↥FW.top)) F × GL (Fin (finrank F ↥FV.top)) F) × ↥d'.G) ≃ₜ*
        d.LeviQuot FW FV),
      Submodule.span F (Set.range eW) = FW.top ∧ Submodule.span F (Set.range eV) = FV.top ∧
      (∀ g, Ψ (1, g) = ι g) ∧
      ∀ A B, ∃ p : ↥(d.whittB FW FV), (p : ↥d.G) =
        d.pair (glLift d.nondeg hFW A, glLift d.nondeg_QV hFV B) ∧
          Ψ ((A, B), 1) = QuotientGroup.mk p := by
  have fW : finrank F (Fin d'.m → F) = d'.m := finrank_fin_fun F
  have fV : finrank F d'.V = d'.m + (2 * d'.r + 1) := by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]
  have gW : finrank F (Fin d.m → F) = d.m := finrank_fin_fun F
  have gV : finrank F d.V = d.m + (2 * d.r + 1) := by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]
  -- complements `X`, `Y` and an isomorphism `s : G̃' ≅ GSpin(X) × GSpin(Y)`, in both cases
  obtain ⟨X, Y, _, _, _, _, _, _, QX, QY, hX, hY, jX, jY, s, hjX, hjY, hdX, hdY, hg⟩ :
      ∃ (X Y : Type) (_ : AddCommGroup X) (_ : Module F X) (_ : FiniteDimensional F X)
        (_ : AddCommGroup Y) (_ : Module F Y) (_ : FiniteDimensional F Y) (QX : QuadraticForm F X)
        (QY : QuadraticForm F Y) (hX : IsNondeg QX) (hY : IsNondeg QY)
        (jX : QX →qᵢ d.QW) (jY : QY →qᵢ d.QV) (s : ↥d'.G ≃ₜ* GSpin QX × GSpin QY),
        (∀ x, ∀ z ∈ FW.top, polar d.QW (jX x) z = 0) ∧
        (∀ y, ∀ z ∈ FV.top, polar d.QV (jY y) z = 0) ∧
        finrank F X + 2 * finrank F ↥FW.top = finrank F (Fin d.m → F) ∧
        finrank F Y + 2 * finrank F ↥FV.top = finrank F d.V ∧
        ∀ g, ∃ p : ↥(d.whittB FW FV),
          (p : ↥d.G) = d.pair (GSpin.map jX hX (s g).1, GSpin.map jY hY (s g).2) ∧
            ι g = QuotientGroup.mk p := by
    rcases hι with ⟨jW, jV, hjW, hjV, hdW, hdV, hg⟩ | ⟨jW, jV, hjW, hjV, hdW, hdV, hg⟩
    · exact ⟨_, _, _, _, inferInstance, _, _, inferInstance, _, _, d'.nondeg, d'.nondeg_QV, jW, jV,
        d'.pairEquiv.symm, hjW, hjV, by omega, by omega, hg⟩
    · exact ⟨_, _, _, _, inferInstance, _, _, inferInstance, _, _, d'.nondeg_QV, d'.nondeg, jW, jV,
        d'.pairEquiv.symm.trans (.mk' (Homeomorph.prodComm _ _) fun _ _ => rfl),
        hjW, hjV, by omega, by omega, hg⟩
  have hZW : ∀ z ∈ FW.top, d.QW z = 0 := FW.isotropic _
  have hZV : ∀ z ∈ FV.top, d.QV z = 0 := FV.isotropic _
  obtain ⟨eW, fW, hFW, heW⟩ := exists_isHypFrame_of_orth d.nondeg hX jX hZW hjX hdX
  obtain ⟨eV, fV, hFV, heV⟩ := exists_isHypFrame_of_orth d.nondeg_QV hY jY hZV hjY hdY
  obtain ⟨Θ, hΘ⟩ := d.exists_leviQuot_equiv hW hV hX hY hFW hFV heW.symm heV.symm
  refine ⟨eW, fW, eV, fV, _, _, hFW, hFV,
    ((ContinuousMulEquiv.refl _).prodCongr s).trans
      ((ContinuousMulEquiv.mk' (Homeomorph.prodProdProdComm _ _ _ _) fun _ _ => rfl).trans Θ),
    heW, heV, fun g => ?_,
    fun A B => ?_⟩
  · obtain ⟨p, hp, hpg⟩ := hg g
    obtain ⟨q, hq, hqg⟩ := hΘ (1, (s g).1) (1, (s g).2)
    refine hqg.trans (Eq.trans (congrArg _ (Subtype.ext ?_)) hpg.symm)
    rw [hq, hp, glLeviHom_apply, glLeviHom_apply, map_one, map_one, one_mul, one_mul]
  · obtain ⟨q, hq, hqg⟩ := hΘ (A, 1) (B, 1)
    refine ⟨q, ?_, ?_⟩
    · rw [hq, glLeviHom_apply, glLeviHom_apply, map_one, map_one, mul_one, mul_one]
    · rw [← hqg]
      change Θ ((A, (s 1).1), (B, (s 1).2)) = _
      rw [map_one]; rfl

/-- **`(W̃, Ṽ)` is the Levi triple of `(Ṽ, V₁)`** for the flags `0` and `0 ⊂ Z'`: there is a Levi
embedding `G̃(F) → P/U`, with the two factors exchanged, given by `Ṽ ≅ Ṽ` and `W̃ ⊆ V₁`.
Unified: every local field. -/
theorem exists_isLeviEmbedding_auxData :
    ∃ ι : ↥d.G →* d.auxData.LeviQuot (.bot _) d.isHypFrame_aux.stepFlag,
      d.auxData.IsLeviEmbedding (.bot _) d.isHypFrame_aux.stepFlag d ι ∧
      ∀ g : ↥d.G, ∃ p : ↥(d.auxData.whittB (.bot _) d.isHypFrame_aux.stepFlag),
        (p : ↥d.auxData.G) = d.auxData.pair (GSpin.map d.auxIso.toIsometry d.nondeg_QV (d.snd g),
          GSpin.map d.auxEmbW d.nondeg (d.fst g)) ∧ ι g = QuotientGroup.mk p := by
  obtain ⟨h1, h2⟩ := d.polar_auxEmbW_eq_zero_and_finrank
  have h0 : ∀ y, ∀ z ∈ (IsotropicFlag.bot d.auxData.QW).top,
      polar d.auxData.QW (d.auxIso.toIsometry y) z = 0 := fun y z hz => by
    rw [(Submodule.mem_bot F).1 hz, polar_zero_right]
  let q := QuotientGroup.mk' ((d.auxData.whittU (.bot _) d.isHypFrame_aux.stepFlag).subgroupOf
    (d.auxData.whittB (.bot _) d.isHypFrame_aux.stepFlag))
  let φ : ↥d.G →* ↥(d.auxData.whittB (.bot _) d.isHypFrame_aux.stepFlag) :=
    (d.auxData.pair.comp (((GSpin.map d.auxIso.toIsometry d.nondeg_QV).comp d.snd).prod
      ((GSpin.map d.auxEmbW d.nondeg).comp d.fst))).codRestrict _ fun g =>
        ⟨GSpin.map_mem_flagStab _ d.nondeg_QV _ h0 _, GSpin.map_mem_flagStab _ d.nondeg _ h1 _⟩
  have hφ : ∀ g : ↥d.G, ∃ p : ↥(d.auxData.whittB (.bot _) d.isHypFrame_aux.stepFlag),
      (p : ↥d.auxData.G) = d.auxData.pair (GSpin.map d.auxIso.toIsometry d.nondeg_QV (d.snd g),
        GSpin.map d.auxEmbW d.nondeg (d.fst g)) ∧
          q.comp φ g = QuotientGroup.mk p := fun g => ⟨φ g, rfl, rfl⟩
  refine ⟨q.comp φ, Or.inr ⟨_, _, h0, h1, ?_, h2, hφ⟩, hφ⟩
  rw [show (IsotropicFlag.bot d.auxData.QW).top = ⊥ from rfl, finrank_bot]
  rfl

end LeviQuot

section GLPart

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- One factor of `mem_glPart_iff_exists_glLift`. -/
private theorem mem_flagLevi_and_commute_iff {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} (hQ : IsNondeg Q) {κ : Type*}
    {b : Basis κ F V} {wt : κ → ℤ} {n : ℕ} {e f : Fin n → V}
    (hF : IsHypFrame Q (wtSpan b wt 0) e f) (hwt : ∀ i, wt i = 1 ∨ wt i = 0 ∨ wt i = -1)
    (h1 : wtSpan b wt 1 = Submodule.span F (Set.range e))
    (h2 : wtSpan b wt (-1) = Submodule.span F (Set.range f)) {m : GSpin Q} :
    (m ∈ flagLevi (Q := Q) b wt ∧ ∀ v ∈ wtSpan b wt 0,
      Commute (ι Q v) ((m : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ↔
      ∃ (A : GL (Fin n) F) (a : Fˣ), m = glLift hQ hF A * scalarGSpin Q a := by
  let j : Q.comp (wtSpan b wt 0).subtype →qᵢ Q := ⟨(wtSpan b wt 0).subtype, fun _ => rfl⟩
  have hj : LinearMap.range j.toLinearMap = wtSpan b wt 0 := Submodule.range_subtype _
  have hW := hF.isNondeg_comp_subtype hQ
  have hF' : IsHypFrame Q (LinearMap.range j.toLinearMap) e f := hj.symm ▸ hF
  rw [← range_glLeviHom_eq_flagLevi hQ hW hF' hwt h1 hj.symm h2]
  refine Iff.trans (and_congr_right fun _ => ?_)
    ((mem_range_glLeviHom_and_commute_iff hQ hW hF').trans ?_)
  · exact ⟨fun h y => h _ y.2, fun h v hv => h ⟨v, hv⟩⟩
  · have h : ∀ {W₁ W₂ : Submodule F V} (_ : W₁ = W₂) (h₁ : IsHypFrame Q W₁ e f)
        (h₂ : IsHypFrame Q W₂ e f), glLift hQ h₁ = glLift hQ h₂ := by
      rintro _ _ rfl _ _; rfl
    rw [h hj hF' hF]

/-- **The `GL`-part of the Levi subgroup for flags with one step** (Thesis §9.3): it is
`GL(Z_W) × GL(Z_V)`, embedded by `glLift`, times the centre `F^× × F^×`.  The scalars are needed,
since `glLift` meets the centre trivially.
For a non-archimedean `F`, because `FlagLeviDatum` is defined there; the real and complex
statement is the same. -/
theorem FlagLeviDatum.mem_glPart_iff_exists_glLift (L : d.FlagLeviDatum) {nW nV : ℕ}
    {eW fW : Fin nW → Fin d.m → F} {eV fV : Fin nV → d.V}
    (hW : IsHypFrame d.QW (wtSpan L.bW L.wtW 0) eW fW)
    (hV : IsHypFrame d.QV (wtSpan L.bV L.wtV 0) eV fV)
    (hwW : ∀ i, L.wtW i = 1 ∨ L.wtW i = 0 ∨ L.wtW i = -1)
    (hwV : ∀ i, L.wtV i = 1 ∨ L.wtV i = 0 ∨ L.wtV i = -1)
    (hW1 : wtSpan L.bW L.wtW 1 = Submodule.span F (Set.range eW))
    (hW2 : wtSpan L.bW L.wtW (-1) = Submodule.span F (Set.range fW))
    (hV1 : wtSpan L.bV L.wtV 1 = Submodule.span F (Set.range eV))
    (hV2 : wtSpan L.bV L.wtV (-1) = Submodule.span F (Set.range fV)) {c : d.ambientˣ} :
    c ∈ L.glPart ↔ ∃ (A : GL (Fin nW) F) (B : GL (Fin nV) F) (a b : Fˣ),
      c = (d.pair (glLift d.nondeg hW A * scalarGSpin d.QW a,
        glLift d.nondeg_QV hV B * scalarGSpin d.QV b) : d.ambientˣ) := by
  have hc : ∀ g : ↥d.G, (g : d.ambientˣ) ∈ L.glPart ↔
      (∃ (A : GL (Fin nW) F) (a : Fˣ), d.fst g = glLift d.nondeg hW A * scalarGSpin d.QW a) ∧
      ∃ (B : GL (Fin nV) F) (b : Fˣ), d.snd g = glLift d.nondeg_QV hV B * scalarGSpin d.QV b := by
    intro g
    rw [← mem_flagLevi_and_commute_iff d.nondeg hW hwW hW1 hW2,
      ← mem_flagLevi_and_commute_iff d.nondeg_QV hV hwV hV1 hV2, L.mem_glPart,
      L.forall_wtZeroVec_iff]
    have hM : (g : d.ambientˣ) ∈ L.Mamb ↔ g ∈ L.M :=
      Subgroup.mem_map_iff_mem d.G.subtype_injective
    rw [hM]
    exact ⟨fun h => ⟨⟨h.1.1, fun v hv => (h.2.1 v hv).symm⟩, h.1.2, fun v hv => (h.2.2 v hv).symm⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, fun v hv => (h.1.2 v hv).symm, fun v hv => (h.2.2 v hv).symm⟩⟩
  constructor
  · intro h
    obtain ⟨⟨A, a, hA⟩, B, b, hB⟩ := (hc ⟨c, L.Mamb_le h.1⟩).1 h
    refine ⟨A, B, a, b, ?_⟩
    rw [← hA, ← hB, d.pair_fst_snd]
  · rintro ⟨A, B, a, b, rfl⟩
    exact (hc _).2 ⟨⟨A, a, rfl⟩, B, b, rfl⟩

end GLPart

end GGPData

end GSpinGGP
