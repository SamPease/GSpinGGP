/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ParIndCharacter
import GSpinGGP.TraceFormula.ParIndRegroup
import GSpinGGP.TraceFormula.LeviGLPartRep
import GSpinGGP.TraceFormula.OrbitChoiceLeviInduced

/-!
# Pointwise formula for the `m_geom` integrand of an induced character

Proves the pointwise integrand identity `HasInducedGammaIntegrand` (in its `s`-independent
`√D · c_{θ, O}` form via `hasInducedGammaIntegrand_of_germ_eq`) for `θ = charG d (d.parInd D)` and
`θ' = charG d' σ'` along the isometric embedding `j : W̃ → W` underlying a Levi factor
`hf : d.IsLeviFactor D.FW D.FV d' D.σ σ'` (Thesis Lemma 7.3.1, Prop. 7.4.1(i); Waldspurger,
arXiv:0904.0314, §7.2, (5)–(8); Beuzart-Plessis, Astérisque 418, §11.3, Lemma 11.3.1).

The direct (`W̃ ⊆ W, Ṽ ⊆ V`) and swapped (`Ṽ ⊆ W, W̃ ⊆ V`) Levi embeddings share one proof
(`sqrt_weylDisc_mul_germ_charG_parInd_eq_of_data`):

1. **Class bijection**: `q ↦ [hΦ.grpHom (d'.diag q.out)]` identifies
   `Quot (ConjOn (gammaConjPreimage j t))` with `relConjClasses L.Mamb d.G (d.diag t)`
   (`bijOn_relConjClasses_diag`, `subsingleton_snd_of_finrank_lt`,
   `subsingleton_fst_of_finrank_lt`, `exists_conj_incl_iff`, `mk_pair_map_eq_mk_iff`).
2. **Orbit induction**: off `NilReg`, both sides vanish (`orbitChoice_mem_nilReg_iff_map` /
   `_swap`); on `NilReg`, `orbitChoice_isInducedFrom_iff_of_conj'` / `_swap'` with `m = 1`
   collapses the inner sum over `NilReg(𝔩_y)` to a single orbit `O₀` containing `C + Φ X`.
3. **Product orbit**: `C ∈ L.glLieZero` is nilpotent (`isIdealSum_levi`), identifying `O₀` with
   `hΦ.nilOrbitProd (d'.diag a) (O₁, orbitChoice d' a)` with `O₁` regular.
4. **Germ and discriminant factors**: `germ_levi_prod_of_isTempered` (combining
   `characterOn_levi_eq_mul`, `germ_levi_prod`, and `rodier_germ_one_glPart`) equates the germ at
   `O₀` with `germ d' ... (charG d' σ') (d'.diag a) (orbitChoice d' a)`, and `weylDisc_lie_grpHom`
   matches `√D^L` with `√D^{G̃}`.

Combined with `mGeom_charG_parInd_eq_of_pointwise` (`TraceFormula/ParIndRegroup.lean`), this yields
`mGeom ψ d (charG d (d.parInd D)) = mGeom ψ d' (charG d' σ')`.
-/

noncomputable section

open Module CliffordAlgebra MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Product orbit identification from a witness `C + Φ X ∈ O₀` -/

/-- If `C ∈ L.lie` commutes with `im Φ`, `X ∈ O₂`, and `C + Φ X ∈ O₀` for a regular nilpotent orbit
`O₀` of `𝔩_{ι t}`, then `C ∈ L.glLieZero` is nilpotent and `O₀ = hΦ.nilOrbitProd t (O₁, O₂)` for a
regular nilpotent orbit `O₁` of `𝔠`. -/
private theorem exists_nilOrbitProd_eq_of_add_mem {d d' : GGPData F} {L : d.FlagLeviDatum}
    {Φ : d'.ambient →ₐ[F] d.ambient} (hΦ : L.IsLeviMap Φ) (t : ↥d'.G)
    {O₂ : NilOrbit (grpCentralizer d'.G (t : d'.ambientˣ))
      (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient))}
    {O₀ : NilOrbit (grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ))
      (lieCentralizer L.lie (((hΦ.grpHom t : ↥L.Mamb) : d.ambientˣ) : d.ambient))}
    (hO₀ : O₀ ∈ NilReg _ _)
    {X : d'.ambient} (hX : X ∈ Subtype.val '' nilOrbitSet O₂)
    {C : d.ambient} (hClie : C ∈ L.lie) (hCcomm : ∀ z : d'.ambient, Commute C (Φ z))
    (hmem : C + Φ X ∈ Subtype.val '' nilOrbitSet O₀) :
    ∃ O₁ ∈ NilReg (grpCentralizer L.glPart (1 : ↥L.glPart))
        (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)),
      O₀ = hΦ.nilOrbitProd t (O₁, O₂) := by
  have hCgl : C ∈ L.glLie := L.mem_glLie.mpr ⟨hClie, hΦ.commute_iff.mpr hCcomm⟩
  obtain ⟨⟨X', hX'lie⟩, ⟨hX'nil, hX'O₂⟩, hX'eq⟩ := hX
  subst hX'eq
  obtain ⟨⟨Y₀, hY₀lie⟩, ⟨hY₀nil, hY₀O₀⟩, hY₀eq⟩ := hmem
  -- Split `C = s + C₀` with `s ∈ d.scalarSub`, `C₀ ∈ L.glLieZero`, and lift `s = Φ s'`.
  let s : d.ambient := (algebraMap F _ (scalarTrace d.QW C.1),
    algebraMap F _ (scalarTrace d.QV C.2))
  have hs : s ∈ d.scalarSub := d.mem_scalarSub.mpr ⟨_, _, rfl⟩
  let C₀ : d.ambient := C - s
  have hC₀ : C₀ ∈ L.glLieZero := L.sub_scalar_mem_glLieZero hCgl
  obtain ⟨s', hs'_scal, hs'_map⟩ := hΦ.exists_scalarSub_map_eq hs
  have hs'_lie : s' ∈ lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient) := by
    obtain ⟨a, b, rfl⟩ := d'.mem_scalarSub.mp hs'_scal
    exact mem_lieCentralizer.mpr ⟨d'.scalar_mem_lie a b, (d'.commute_scalar a b _).eq.symm⟩
  have hsplit : C + Φ X' = C₀ + Φ (s' + X') := by
    rw [map_add, hs'_map]; dsimp only [C₀]; abel
  have hnil_sum : IsNilpotent (C₀ + Φ (s' + X')) := by
    rw [← hsplit, ← hY₀eq]; exact hY₀nil
  have hΦsX : Φ (s' + X') ∈ hΦ.lieMap t :=
    (hΦ.mem_lieMap t).mpr ⟨s' + X', LieSubalgebra.add_mem _ hs'_lie hX'lie, rfl⟩
  obtain ⟨hC₀nil, hΦsXnil⟩ := (hΦ.isIdealSum_levi t).nil_comp C₀ hC₀ _ hΦsX hnil_sum
  -- Since `s'` is semisimple and commutes with nilpotent `X'`, `s' + X'` nilpotent forces `s' = 0`.
  have hsXnil : IsNilpotent (s' + X') := (IsNilpotent.map_iff hΦ.injective).mp hΦsXnil
  have hcomm_sX : Commute (s' + X') X' :=
    (d'.commute_of_mem_scalarSub hs'_scal X').add_left (Commute.refl X')
  have hs'nil : IsNilpotent s' := by
    have hsub : s' = (s' + X') - X' := (add_sub_cancel_right s' X').symm
    rw [hsub]
    exact hcomm_sX.isNilpotent_sub hsXnil hX'nil
  have hs'0 : s' = 0 := eq_zero_of_isSS_of_isNilpotent (d'.isSS_of_mem_scalarSub hs'_scal) hs'nil
  have hs0 : s = 0 := by rw [← hs'_map, hs'0, map_zero]
  have hCC₀ : C = C₀ := by simp [C₀, hs0]
  have hCnil : IsNilpotent C := hCC₀ ▸ hC₀nil
  let N₁ : {Z : d.ambient //
      Z ∈ lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient) ∧ IsNilpotent Z} :=
    ⟨C, mem_lieCentralizer.mpr ⟨hCgl, by simp⟩, hCnil⟩
  let N₂ : {Z : d'.ambient //
      Z ∈ lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient) ∧ IsNilpotent Z} :=
    ⟨X', hX'lie, hX'nil⟩
  let O₁ : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) :=
    Quotient.mk _ N₁
  obtain ⟨hP, hprod_eq⟩ := hΦ.nilOrbitProd_mk t N₁ N₂
  have hO₂_eq : O₂ = Quotient.mk _ N₂ := hX'O₂.symm
  have hO₀_eq : O₀ = hΦ.nilOrbitProd t (O₁, O₂) := by
    rw [hO₂_eq]
    change O₀ = hΦ.nilOrbitProd t (Quotient.mk _ N₁, Quotient.mk _ N₂)
    rw [hprod_eq, ← hY₀O₀]
    exact congrArg (Quotient.mk _) (Subtype.ext hY₀eq)
  have hO₁_reg : O₁ ∈ NilReg _ _ := ((hΦ.nilOrbitProd_mem_nilReg_iff t O₁ O₂).mp (hO₀_eq ▸ hO₀)).1
  exact ⟨O₁, hO₁_reg, hO₀_eq⟩

/-! ## 2. Conjugation of `orbitChoice` as a set -/

/-- `conjAd (diag g) '' orbitChoice d t = orbitChoice d (g t g⁻¹)` as sets in `d.ambient`. -/
private theorem conjAd_image_orbitChoice_diag (d : GGPData F) (g : ↥(GSpin d.QW))
    {t : ↥(GSpin d.QW)} (ht : d.IsGammaElt t) :
    conjAd F ((d.diag g : ↥d.G) : d.ambientˣ) '' (Subtype.val '' nilOrbitSet (orbitChoice d t)) =
      Subtype.val '' nilOrbitSet (orbitChoice d (g * t * g⁻¹)) := by
  rw [← d.nilOrbitEquiv_diagConj_orbitChoice g ht]
  let ι := d.diagConjCentralizerIso g t
  ext Z
  simp only [Set.mem_image]
  have hiff := ι.exists_mem_nilOrbitSet_nilOrbitEquiv_iff d.conj_mem_lie_of_mem
    (orbitChoice d t) (· = Z)
  rw [hiff]
  constructor
  · rintro ⟨_, ⟨X, hXO, rfl⟩, hXZ⟩
    exact ⟨X, hXO, hXZ⟩
  · rintro ⟨X, hXO, hXZ⟩
    exact ⟨X.val, ⟨X, hXO, rfl⟩, hXZ⟩

/-! ## 3. Unified proof of the pointwise `√D · c_{θ, O}` identity -/

open Classical in
/-- **Unified pointwise `√D · c_{θ, O}` identity** for both the direct and swapped Levi embeddings:
given a flag Levi datum `L`, a Levi map `Φ`, an isometric embedding `j : W̃ → W`, and `v ∈ GSpin(V)`
satisfying the four shared properties (diagonal conjugacy, class bijection, regularity equivalence,
and induced-orbit uniqueness), `√D^G(diag t) · c_{θ_{i_P^G σ}, O_t}(diag t)` equals the finite sum
over `Quot (ConjOn (gammaConjPreimage j t))` of `√D^{G̃}(diag a) · c_{θ_{σ'}, O_a}(diag a)`. -/
private theorem sqrt_weylDisc_mul_germ_charG_parInd_eq_of_data
    (ψ : NontrivialAddChar F) (d : GGPData F) {D : d.ParIndData} (hσ : IsTempered D.σ)
    {d' : GGPData F} {σ' : UnitaryRep ↥d'.G} (hσ' : IsTempered σ')
    (L : d.FlagLeviDatum) (hLW : L.FW = D.FW) (hLV : L.FV = D.FV)
    (j : d'.QW →qᵢ d.QW) (v : ↥(GSpin d.QV))
    (Φ : d'.ambient →ₐ[F] d.ambient) (hΦ : L.IsLeviMap Φ)
    (T : σ'.H →ₗᵢ[ℂ] D.σ.H)
    (hT : ∀ g w, T (σ'.ρ g w) =
      (D.σ.comapCME (hLW ▸ hLV ▸ L.equivLeviQuot)).ρ (hΦ.grpHom g) (T w))
    (hconj_diag : ∀ a : ↥(GSpin d'.QW),
      d.inr v * (⟨(hΦ.grpHom (d'.diag a) : d.ambientˣ),
        L.Mamb_le (hΦ.grpHom (d'.diag a)).property⟩ : ↥d.G) * (d.inr v)⁻¹ =
        d.diag (GSpin.map j d'.nondeg a))
    (hbij : ∀ (t : ↥(GSpin d.QW)), d.IsGammaElt t →
      ∃ e : Quot (ConjOn (d := d') (gammaConjPreimage j t)) ≃
        ↥(relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)),
        ∀ q, (e q : ConjClasses ↥L.Mamb) =
          ConjClasses.mk (hΦ.grpHom (d'.diag (Quot.out q).val)))
    (hreg_iff : ∀ {a : ↥(GSpin d'.QW)}, d'.IsGammaElt a →
      (orbitChoice d' a ∈ NilReg _ _ ↔ orbitChoice d (GSpin.map j d'.nondeg a) ∈ NilReg _ _))
    (hind_orbit : ∀ (a : ↥(GSpin d'.QW)), d'.IsGammaElt a →
      orbitChoice d' a ∈ NilReg _ _ →
      ∃ O₀ ∈ NilReg (grpCentralizer L.Mamb (hΦ.grpHom (d'.diag a) : d.ambientˣ))
          (lieCentralizer L.lie (((hΦ.grpHom (d'.diag a) : ↥L.Mamb) : d.ambientˣ) : d.ambient)),
        (∃ X ∈ Subtype.val '' nilOrbitSet (orbitChoice d' a), ∃ C ∈ L.lie,
          (∀ z : d'.ambient, Commute C (Φ z)) ∧ C + Φ X ∈ Subtype.val '' nilOrbitSet O₀) ∧
        ∀ O', IsInducedFrom
            (lieCentralizer (d.unipLie L.FW L.FV)
              (((hΦ.grpHom (d'.diag a) : ↥L.Mamb) : d.ambientˣ) : d.ambient) : Set d.ambient)
            (conjAd F (((d.inr v)⁻¹ : ↥d.G) : d.ambientˣ) ''
              (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map j d'.nondeg a))))
            (Subtype.val '' nilOrbitSet O') ↔ O' = O₀)
    (t : ↥(GSpin d.QW)) (ht : d.IsGammaElt t) :
    (Real.sqrt (weylDisc d.lie (d.diag t : d.ambientˣ)) : ℂ) *
        germ d.G d.lie d.bilin ψ (charG d (d.parInd D)) (d.diag t) (orbitChoice d t) =
      ∑ᶠ q : Quot (ConjOn (d := d') (gammaConjPreimage j t)),
        (Real.sqrt (weylDisc d'.lie (d'.diag (Quot.out q).val : d'.ambientˣ)) : ℂ) *
          germ d'.G d'.lie d'.bilin ψ (charG d' σ') (d'.diag (Quot.out q).val)
            (orbitChoice d' (Quot.out q).val) := by
  have hreg_conj : ∀ {a : ↥(GSpin d'.QW)}, a ∈ gammaConjPreimage j t →
      (orbitChoice d' a ∈ NilReg _ _ ↔ orbitChoice d t ∈ NilReg _ _) := by
    rintro a ⟨ha, g₁, hg₁⟩
    rw [hreg_iff ha, hg₁, ← d.nilOrbitEquiv_diagConj_orbitChoice g₁ ht]
    exact (d.diagConjCentralizerIso g₁ t).nilOrbitEquiv_mem_nilReg_iff
      d.conj_mem_lie_of_mem d.conj_mem_lie_of_mem (orbitChoice d t)
  by_cases hO : orbitChoice d t ∈ NilReg _ _
  · -- Regular case: apply `germ_charG_parInd` with representatives `r c = hΦ.grpHom (d'.diag a)`.
    have := subgroup_secondCountableTopology F d.ambient L.Mamb
    set σM := D.σ.comapCME (hLW ▸ hLV ▸ L.equivLeviQuot)
    have hσM : IsTempered σM := (isTempered_comapCME_iff _ D.σ).2 hσ
    set θσ := characterOn σM (regularSet L.Mamb L.lie)
    obtain ⟨e_cls, he_cls⟩ := hbij t ht
    let r : ConjClasses ↥L.Mamb → ↥L.Mamb := fun c =>
      if hc : c ∈ relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ) then
        hΦ.grpHom (d'.diag (Quot.out (e_cls.symm ⟨c, hc⟩)).val)
      else 1
    let g : ConjClasses ↥L.Mamb → d.ambientˣ := fun c =>
      if hc : c ∈ relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ) then
        (((d.inr v)⁻¹ * d.diag (Quot.out (e_cls.symm ⟨c, hc⟩)).property.2.choose : ↥d.G) :
          d.ambientˣ)
      else 1
    have hr : ∀ c ∈ relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ),
        ConjClasses.mk (r c) = c := fun c hc => by
      simp only [r, dite_eq_left hc]
      rw [← he_cls (e_cls.symm ⟨c, hc⟩), Equiv.apply_symm_apply]
    have hg : ∀ c ∈ relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ),
        g c ∈ d.G ∧ g c * ((d.diag t : ↥d.G) : d.ambientˣ) * (g c)⁻¹ = (r c : d.ambientˣ) := by
      intro c hc
      simp only [r, g, dite_eq_left hc]
      set q := e_cls.symm ⟨c, hc⟩
      set a := (Quot.out q).val
      set g₁ := (Quot.out q).property.2.choose
      have hg₁ : GSpin.map j d'.nondeg a = g₁ * t * g₁⁻¹ :=
        (Quot.out q).property.2.choose_spec
      refine ⟨((d.inr v)⁻¹ * d.diag g₁).property, ?_⟩
      have hG_eq : ((d.inr v)⁻¹ * d.diag g₁) * d.diag t * ((d.inr v)⁻¹ * d.diag g₁)⁻¹ =
          ⟨(hΦ.grpHom (d'.diag a) : d.ambientˣ), L.Mamb_le (hΦ.grpHom (d'.diag a)).property⟩ := by
        have h1 : d.diag g₁ * d.diag t * (d.diag g₁)⁻¹ = d.diag (GSpin.map j d'.nondeg a) := by
          rw [hg₁, map_mul, map_mul, map_inv]
        have h2 := hconj_diag a
        calc ((d.inr v)⁻¹ * d.diag g₁) * d.diag t * ((d.inr v)⁻¹ * d.diag g₁)⁻¹
            = (d.inr v)⁻¹ * (d.diag g₁ * d.diag t * (d.diag g₁)⁻¹) * d.inr v := by group
          _ = (d.inr v)⁻¹ * d.diag (GSpin.map j d'.nondeg a) * d.inr v := by rw [h1]
          _ = ⟨(hΦ.grpHom (d'.diag a) : d.ambientˣ),
                L.Mamb_le (hΦ.grpHom (d'.diag a)).property⟩ := by
              rw [← h2]; group
      exact congrArg Subtype.val hG_eq
    have hgerm := d.germ_charG_parInd ψ D L hLW hLV hσ (d.diag t) (isSS_diag_of_isSS d ht.1)
      r g hr hg hO
    rw [hgerm]
    have hD_ne : (Real.sqrt (weylDisc d.lie ((d.diag t : ↥d.G) : d.ambientˣ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (weylDisc_pos d (d.diag t))).ne'
    rw [mul_inv_cancel_left₀ hD_ne]
    -- Reindex the outer sum over `relConjClasses` along `e_cls`.
    rw [← finsum_subtype_eq_finsum_cond
      (p := (· ∈ relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ))),
      ← finsum_comp_equiv e_cls]
    refine finsum_congr fun q => ?_
    set a := (Quot.out q).val
    have ha : d'.IsGammaElt a := (Quot.out q).property.1
    set g₁ := (Quot.out q).property.2.choose
    have hg₁ : GSpin.map j d'.nondeg a = g₁ * t * g₁⁻¹ :=
      (Quot.out q).property.2.choose_spec
    have hq' : e_cls.symm ⟨(e_cls q).val, (e_cls q).property⟩ = q := by
      rw [Subtype.coe_eta, Equiv.symm_apply_apply]
    have hrq : r (e_cls q).val = hΦ.grpHom (d'.diag a) := by
      simp only [r, dite_eq_left (e_cls q).property, hq']; rfl
    have hgq : g (e_cls q).val = (((d.inr v)⁻¹ * d.diag g₁ : ↥d.G) : d.ambientˣ) := by
      simp only [g, dite_eq_left (e_cls q).property]
      exact congrArg (fun q' : Quot (ConjOn (d := d') (gammaConjPreimage j t)) =>
        (((d.inr v)⁻¹ * d.diag (Quot.out q').property.2.choose : ↥d.G) : d.ambientˣ)) hq'
    -- Compute the inner sum at `q` using `hind_orbit`, product orbit, and Rodier on `L.glPart`.
    have hreg_a : orbitChoice d' a ∈ NilReg _ _ := (hreg_conj (Quot.out q).property).mpr hO
    obtain ⟨O₀, hO₀_reg, ⟨X, hX, C, hClie, hCcomm, hCΦX⟩, hiff⟩ := hind_orbit a ha hreg_a
    have hconj_set : conjAd F (g (e_cls q).val) '' (Subtype.val '' nilOrbitSet (orbitChoice d t)) =
        conjAd F (((d.inr v)⁻¹ : ↥d.G) : d.ambientˣ) ''
          (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map j d'.nondeg a))) := by
      rw [hgq, hg₁, ← d.conjAd_image_orbitChoice_diag g₁ ht]
      simp only [Set.image_image]
      refine Set.image_congr fun Y _ => ?_
      simp [conjAd_apply, mul_assoc]
    have hinner :
        (∑ᶠ O' ∈ NilReg (grpCentralizer L.Mamb (r (e_cls q).val : d.ambientˣ))
            (lieCentralizer L.lie ((r (e_cls q).val : d.ambientˣ) : d.ambient)),
          if IsInducedFrom
              (lieCentralizer (d.unipLie L.FW L.FV)
                ((r (e_cls q).val : d.ambientˣ) : d.ambient) : Set d.ambient)
              (conjAd F (g (e_cls q).val) '' (Subtype.val '' nilOrbitSet (orbitChoice d t)))
              (Subtype.val '' nilOrbitSet O')
          then germ L.Mamb L.lie d.bilin ψ θσ (r (e_cls q).val) O' else 0) =
        germ L.Mamb L.lie d.bilin ψ θσ (hΦ.grpHom (d'.diag a)) O₀ := by
      rw [hconj_set]
      -- Transport `r (e_cls q).val = hΦ.grpHom (d'.diag a)` by rewriting.
      have hbody : ∀ (y : ↥L.Mamb) (hy : y = hΦ.grpHom (d'.diag a)),
          (∑ᶠ O' ∈ NilReg (grpCentralizer L.Mamb (y : d.ambientˣ))
              (lieCentralizer L.lie ((y : d.ambientˣ) : d.ambient)),
            if IsInducedFrom
                (lieCentralizer (d.unipLie L.FW L.FV) ((y : d.ambientˣ) : d.ambient) :
                  Set d.ambient)
                (conjAd F (((d.inr v)⁻¹ : ↥d.G) : d.ambientˣ) ''
                  (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map j d'.nondeg a))))
                (Subtype.val '' nilOrbitSet O')
            then germ L.Mamb L.lie d.bilin ψ θσ y O' else 0) =
          germ L.Mamb L.lie d.bilin ψ θσ (hΦ.grpHom (d'.diag a)) O₀ := by
        rintro _ rfl
        simp_rw [hiff]
        rw [finsum_eq_single
          (f := fun O' => ∑ᶠ (_ : O' ∈ NilReg _ _),
            if O' = O₀ then germ L.Mamb L.lie d.bilin ψ θσ (hΦ.grpHom (d'.diag a)) O' else 0)
          O₀ (fun O' hne => by simp only [ite_eq_right hne, finsum_zero])]
        simp only [hO₀_reg, finsum_true, ↓reduceIte]
      exact hbody (r (e_cls q).val) hrq
    obtain ⟨O₁, hO₁_reg, hO₀_prod⟩ :=
      exists_nilOrbitProd_eq_of_add_mem hΦ (d'.diag a) hO₀_reg hX hClie hCcomm hCΦX
    have hgerm_eq : germ L.Mamb L.lie d.bilin ψ θσ (hΦ.grpHom (d'.diag a)) O₀ =
        germ d'.G d'.lie d'.bilin ψ (charG d' σ') (d'.diag a) (orbitChoice d' a) := by
      rw [hO₀_prod]
      exact hΦ.germ_levi_prod_of_isTempered ψ hσM hσ' T hT (d'.diag a)
        (isSS_diag_of_isSS d' ha.1) hO₁_reg (orbitChoice d' a)
    have hD_eq : weylDisc L.lie (r (e_cls q).val : d.ambientˣ) =
        weylDisc d'.lie ((d'.diag a : ↥d'.G) : d'.ambientˣ) := by
      rw [hrq]
      exact hΦ.weylDisc_lie_grpHom (d'.diag a)
    rw [hinner, hgerm_eq, hD_eq]
  · -- Non-regular case: both sides vanish because `germ` is `0` off `NilReg`.
    have hlhs :
        germ d.G d.lie d.bilin ψ (charG d (d.parInd D)) (d.diag t) (orbitChoice d t) = 0 := by
      unfold germ; simp [hO]
    rw [hlhs, mul_zero]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
    have hOa : orbitChoice d' (Quot.out q).val ∉ NilReg _ _ := fun h =>
      hO ((hreg_conj (Quot.out q).property).mp h)
    have hrhs : germ d'.G d'.lie d'.bilin ψ (charG d' σ') (d'.diag (Quot.out q).val)
        (orbitChoice d' (Quot.out q).val) = 0 := by
      unfold germ; simp [hOa]
    rw [hrhs, mul_zero]

/-! ## 4. Class bijection for direct and swapped Levi embeddings -/

/-- Class bijection `Quot (ConjOn (gammaConjPreimage j t)) ≃ relConjClasses L.Mamb d.G (d.diag t)`
for a direct Levi embedding (`j = jW`, `Φ = C(jW) × C(jV)`). -/
private theorem exists_classEquiv_direct {d d' : GGPData F} (L : d.FlagLeviDatum)
    (jW : d'.QW →qᵢ d.QW) (jV : d'.QV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap)
    (v : ↥(GSpin d.QV))
    (Φ : d'.ambient →ₐ[F] d.ambient) (hΦ : L.IsLeviMap Φ)
    (hΦeq : Φ = ((CliffordAlgebra.map jW).comp (AlgHom.fst F _ _)).prod
      ((CliffordAlgebra.map jV).comp (AlgHom.snd F _ _)))
    (hconj_diag : ∀ a : ↥(GSpin d'.QW),
      d.inr v * (⟨(hΦ.grpHom (d'.diag a) : d.ambientˣ),
        L.Mamb_le (hΦ.grpHom (d'.diag a)).property⟩ : ↥d.G) * (d.inr v)⁻¹ =
        d.diag (GSpin.map jW d'.nondeg a))
    (t : ↥(GSpin d.QW)) (ht : d.IsGammaElt t) :
    ∃ e : Quot (ConjOn (d := d') (gammaConjPreimage jW t)) ≃
      ↥(relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)),
      ∀ q, (e q : ConjClasses ↥L.Mamb) =
        ConjClasses.mk (hΦ.grpHom (d'.diag (Quot.out q).val)) := by
  have hmem_pair : ∀ (a : ↥(GSpin d'.QW)) (b : ↥(GSpin d'.QV)),
      ((d.pair (GSpin.map jW d'.nondeg a, GSpin.map jV d'.nondeg_QV b) : ↥d.G) : d.ambientˣ) ∈
        L.Mamb := fun a b =>
    ⟨d.pair (GSpin.map jW d'.nondeg a, GSpin.map jV d'.nondeg_QV b),
      ⟨GSpin.map_mem_flagLevi jW d'.nondeg L.bW L.wtW L.hsW.orth hW0 a,
       GSpin.map_mem_flagLevi jV d'.nondeg_QV L.bV L.wtV L.hsV.orth hV0 b⟩, rfl⟩
  have hgrp_eq : ∀ a : ↥(GSpin d'.QW),
      hΦ.grpHom (d'.diag a) = ⟨_, hmem_pair a (d'.incl a)⟩ := fun a => by
    apply Subtype.ext; apply Units.ext
    change Φ ((d'.diag a : d'.ambientˣ) : d'.ambient) = _
    rw [hΦeq]; rfl
  have hlt : finrank F (Fin d'.m → F) < finrank F d'.V := by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]; omega
  -- Define the map `Quot → relConjClasses` by `a ↦ [hΦ.grpHom (d'.diag a)]`.
  have hrel_mem : ∀ a ∈ gammaConjPreimage jW t,
      ConjClasses.mk (hΦ.grpHom (d'.diag a)) ∈
        relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ) := by
    rintro a ⟨-, g₁, hg₁⟩
    refine (mem_relConjClasses_mk L.Mamb_le _).2 ⟨((d.inr v)⁻¹ * d.diag g₁ : ↥d.G),
      ((d.inr v)⁻¹ * d.diag g₁).property, ?_⟩
    have hG_eq : ((d.inr v)⁻¹ * d.diag g₁) * d.diag t * ((d.inr v)⁻¹ * d.diag g₁)⁻¹ =
        ⟨(hΦ.grpHom (d'.diag a) : d.ambientˣ), L.Mamb_le (hΦ.grpHom (d'.diag a)).property⟩ := by
      have h1 : d.diag g₁ * d.diag t * (d.diag g₁)⁻¹ = d.diag (GSpin.map jW d'.nondeg a) := by
        rw [hg₁, map_mul, map_mul, map_inv]
      calc ((d.inr v)⁻¹ * d.diag g₁) * d.diag t * ((d.inr v)⁻¹ * d.diag g₁)⁻¹
          = (d.inr v)⁻¹ * (d.diag g₁ * d.diag t * (d.diag g₁)⁻¹) * d.inr v := by group
        _ = (d.inr v)⁻¹ * d.diag (GSpin.map jW d'.nondeg a) * d.inr v := by rw [h1]
        _ = _ := by rw [← hconj_diag a]; group
    exact congrArg Subtype.val hG_eq
  let f : Quot (ConjOn (d := d') (gammaConjPreimage jW t)) →
      ↥(relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)) :=
    Quot.lift (fun y => ⟨ConjClasses.mk (hΦ.grpHom (d'.diag y.val)), hrel_mem y.val y.property⟩)
      fun a b ⟨k, hk⟩ => Subtype.ext <| by
        rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
        refine ⟨hΦ.grpHom (d'.diag k), ?_⟩
        rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul, hk]
  have hf_bij : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun ⟨c, hc⟩ => ?_⟩
    · induction p using Quot.ind with | mk a => ?_
      induction q using Quot.ind with | mk b => ?_
      have hmk : ConjClasses.mk (hΦ.grpHom (d'.diag a.val)) =
          ConjClasses.mk (hΦ.grpHom (d'.diag b.val)) := congrArg Subtype.val hpq
      rw [hgrp_eq, hgrp_eq, L.mk_pair_map_eq_mk_iff d'.nondeg d'.nondeg_QV jW jV hW0 hV0] at hmk
      obtain ⟨k, hk⟩ := isConj_iff.1 hmk.1
      exact Quot.sound ⟨k, hk.symm⟩
    · obtain ⟨a, b, hab, h1, h2, rfl⟩ :=
        (L.mem_relConjClasses_diag_iff d'.nondeg d'.nondeg_QV jW jV hW0 hV0 ht c).1 hc
      obtain ⟨g₁, hg₁⟩ := h1
      have haΓ : d'.IsGammaElt a := by
        rw [← isGammaElt_map_iff jW, hg₁]; exact d.isGammaElt_conj ht g₁
      have ha_mem : a ∈ gammaConjPreimage jW t := ⟨haΓ, g₁, hg₁⟩
      -- Both `b` and `d'.incl a` lie in the subsingleton `V`-factor class set.
      have hsub := subsingleton_snd_of_finrank_lt d d'.nondeg d'.nondeg_QV jW jV ht hlt
        ⟨_, a, rfl, g₁, hg₁⟩
      have hV_incl : ∃ g, GSpin.map jV d'.nondeg_QV (d'.incl a) = g * d.incl t * g⁻¹ := by
        have hpair : (⟨(hΦ.grpHom (d'.diag a) : d.ambientˣ),
            L.Mamb_le (hΦ.grpHom (d'.diag a)).property⟩ : ↥d.G) =
            d.pair (GSpin.map jW d'.nondeg a, GSpin.map jV d'.nondeg_QV (d'.incl a)) := by
          apply Subtype.ext; apply Units.ext
          change Φ ((d'.diag a : d'.ambientˣ) : d'.ambient) = _
          rw [hΦeq]; rfl
        have hcd := congrArg d.snd (hconj_diag a)
        rw [hpair] at hcd
        simp only [inr, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inr_apply,
          map_mul, map_inv, snd_pair, snd_diag] at hcd
        refine ⟨v⁻¹ * d.incl g₁, ?_⟩
        have h1 : d.incl (GSpin.map jW d'.nondeg a) = d.incl g₁ * d.incl t * (d.incl g₁)⁻¹ := by
          rw [hg₁, map_mul, map_mul, map_inv]
        calc GSpin.map jV d'.nondeg_QV (d'.incl a)
            = v⁻¹ * (v * GSpin.map jV d'.nondeg_QV (d'.incl a) * v⁻¹) * v := by group
          _ = v⁻¹ * d.incl (GSpin.map jW d'.nondeg a) * v := by rw [hcd]
          _ = v⁻¹ * (d.incl g₁ * d.incl t * (d.incl g₁)⁻¹) * v := by rw [h1]
          _ = v⁻¹ * d.incl g₁ * d.incl t * (v⁻¹ * d.incl g₁)⁻¹ := by group
      have hbc : IsConj (d'.incl a) b :=
        ConjClasses.mk_eq_mk_iff_isConj.1 (hsub ⟨d'.incl a, rfl, hV_incl⟩ ⟨b, rfl, h2⟩)
      refine ⟨Quot.mk _ ⟨a, ha_mem⟩, Subtype.ext ?_⟩
      change ConjClasses.mk (hΦ.grpHom (d'.diag a)) = _
      rw [hgrp_eq, L.mk_pair_map_eq_mk_iff d'.nondeg d'.nondeg_QV jW jV hW0 hV0]
      exact ⟨IsConj.refl a, hbc⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun q => ?_⟩
  conv_lhs => rw [← Quot.out_eq q]
  rfl

/-- Class bijection `Quot (ConjOn (gammaConjPreimage j t)) ≃ relConjClasses L.Mamb d.G (d.diag t)`
for a swapped Levi embedding (`j = jW ∘ inl`, `Φ = (C(jW) ∘ snd, C(jV) ∘ fst)`). -/
private theorem exists_classEquiv_swap {d d' : GGPData F} (L : d.FlagLeviDatum)
    (jW : d'.QV →qᵢ d.QW) (jV : d'.QW →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap)
    (v : ↥(GSpin d.QV))
    (Φ : d'.ambient →ₐ[F] d.ambient) (hΦ : L.IsLeviMap Φ)
    (hΦeq : Φ = ((CliffordAlgebra.map jW).comp (AlgHom.snd F _ _)).prod
      ((CliffordAlgebra.map jV).comp (AlgHom.fst F _ _)))
    (hconj_diag : ∀ a : ↥(GSpin d'.QW),
      d.inr v * (⟨(hΦ.grpHom (d'.diag a) : d.ambientˣ),
        L.Mamb_le (hΦ.grpHom (d'.diag a)).property⟩ : ↥d.G) * (d.inr v)⁻¹ =
        d.diag (GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg a))
    (t : ↥(GSpin d.QW)) (ht : d.IsGammaElt t) :
    ∃ e : Quot (ConjOn (d := d')
        (gammaConjPreimage (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) t)) ≃
      ↥(relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)),
      ∀ q, (e q : ConjClasses ↥L.Mamb) =
        ConjClasses.mk (hΦ.grpHom (d'.diag (Quot.out q).val)) := by
  set j : d'.QW →qᵢ d.QW := jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)
  have hmem_pair : ∀ (a : ↥(GSpin d'.QV)) (b : ↥(GSpin d'.QW)),
      ((d.pair (GSpin.map jW d'.nondeg_QV a, GSpin.map jV d'.nondeg b) : ↥d.G) : d.ambientˣ) ∈
        L.Mamb := fun a b =>
    ⟨d.pair (GSpin.map jW d'.nondeg_QV a, GSpin.map jV d'.nondeg b),
      ⟨GSpin.map_mem_flagLevi jW d'.nondeg_QV L.bW L.wtW L.hsW.orth hW0 a,
       GSpin.map_mem_flagLevi jV d'.nondeg L.bV L.wtV L.hsV.orth hV0 b⟩, rfl⟩
  have hgrp_eq : ∀ a : ↥(GSpin d'.QW),
      hΦ.grpHom (d'.diag a) = ⟨_, hmem_pair (d'.incl a) a⟩ := fun a => by
    apply Subtype.ext; apply Units.ext
    change Φ ((d'.diag a : d'.ambientˣ) : d'.ambient) = _
    rw [hΦeq]; rfl
  have hlt_V : finrank F (Fin d'.m → F) < finrank F d'.V := by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]; omega
  have hlt_W : finrank F (Fin d'.m → F) < d.m := by
    have h1 := LinearMap.finrank_le_finrank_of_injective (injective_of_isNondeg jW d'.nondeg_QV)
    simp only [finrank_prod, finrank_fin_fun] at h1 ⊢; omega
  have hj_incl : ∀ a : ↥(GSpin d'.QW),
      GSpin.map jW d'.nondeg_QV (d'.incl a) = GSpin.map j d'.nondeg a := fun a =>
    (GSpin.map_comp jW _ d'.nondeg d'.nondeg_QV a).symm
  have hrel_mem : ∀ a ∈ gammaConjPreimage j t,
      ConjClasses.mk (hΦ.grpHom (d'.diag a)) ∈
        relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ) := by
    rintro a ⟨-, g₁, hg₁⟩
    refine (mem_relConjClasses_mk L.Mamb_le _).2 ⟨((d.inr v)⁻¹ * d.diag g₁ : ↥d.G),
      ((d.inr v)⁻¹ * d.diag g₁).property, ?_⟩
    have hG_eq : ((d.inr v)⁻¹ * d.diag g₁) * d.diag t * ((d.inr v)⁻¹ * d.diag g₁)⁻¹ =
        ⟨(hΦ.grpHom (d'.diag a) : d.ambientˣ), L.Mamb_le (hΦ.grpHom (d'.diag a)).property⟩ := by
      have h1 : d.diag g₁ * d.diag t * (d.diag g₁)⁻¹ = d.diag (GSpin.map j d'.nondeg a) := by
        rw [hg₁, map_mul, map_mul, map_inv]
      calc ((d.inr v)⁻¹ * d.diag g₁) * d.diag t * ((d.inr v)⁻¹ * d.diag g₁)⁻¹
          = (d.inr v)⁻¹ * (d.diag g₁ * d.diag t * (d.diag g₁)⁻¹) * d.inr v := by group
        _ = (d.inr v)⁻¹ * d.diag (GSpin.map j d'.nondeg a) * d.inr v := by rw [h1]
        _ = _ := by rw [← hconj_diag a]; group
    exact congrArg Subtype.val hG_eq
  let f : Quot (ConjOn (d := d') (gammaConjPreimage j t)) →
      ↥(relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)) :=
    Quot.lift (fun y => ⟨ConjClasses.mk (hΦ.grpHom (d'.diag y.val)), hrel_mem y.val y.property⟩)
      fun a b ⟨k, hk⟩ => Subtype.ext <| by
        rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
        refine ⟨hΦ.grpHom (d'.diag k), ?_⟩
        rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul, hk]
  have hf_bij : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun ⟨c, hc⟩ => ?_⟩
    · induction p using Quot.ind with | mk a => ?_
      induction q using Quot.ind with | mk b => ?_
      have hmk : ConjClasses.mk (hΦ.grpHom (d'.diag a.val)) =
          ConjClasses.mk (hΦ.grpHom (d'.diag b.val)) := congrArg Subtype.val hpq
      rw [hgrp_eq, hgrp_eq, L.mk_pair_map_eq_mk_iff d'.nondeg_QV d'.nondeg jW jV hW0 hV0] at hmk
      obtain ⟨k, hk⟩ := isConj_iff.1 hmk.2
      exact Quot.sound ⟨k, hk.symm⟩
    · obtain ⟨a, b, hab, h1, h2, rfl⟩ :=
        (L.mem_relConjClasses_diag_iff d'.nondeg_QV d'.nondeg jW jV hW0 hV0 ht c).1 hc
      obtain ⟨g₁, hg₁⟩ := (exists_conj_incl_iff d d'.nondeg jV j hlt_W b ht.1).1 h2
      have hbΓ : d'.IsGammaElt b := by
        rw [← isGammaElt_map_iff j, hg₁]; exact d.isGammaElt_conj ht g₁
      have hb_mem : b ∈ gammaConjPreimage j t := ⟨hbΓ, g₁, hg₁⟩
      have hsub := subsingleton_fst_of_finrank_lt d d'.nondeg_QV d'.nondeg jW jV ht hlt_V
        ⟨_, b, rfl, h2⟩
      have hW_incl : ∃ g, GSpin.map jW d'.nondeg_QV (d'.incl b) = g * t * g⁻¹ :=
        ⟨g₁, (hj_incl b).trans hg₁⟩
      have hac : IsConj (d'.incl b) a :=
        ConjClasses.mk_eq_mk_iff_isConj.1 (hsub ⟨d'.incl b, rfl, hW_incl⟩ ⟨a, rfl, h1⟩)
      refine ⟨Quot.mk _ ⟨b, hb_mem⟩, Subtype.ext ?_⟩
      change ConjClasses.mk (hΦ.grpHom (d'.diag b)) = _
      rw [hgrp_eq, L.mk_pair_map_eq_mk_iff d'.nondeg_QV d'.nondeg jW jV hW0 hV0]
      exact ⟨hac, IsConj.refl b⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun q => ?_⟩
  conv_lhs => rw [← Quot.out_eq q]
  rfl

/-! ## 5. Main theorem: `HasInducedGammaIntegrand` -/

/-- **Pointwise induced-character integrand identity for a Levi factor** (Thesis Lemma 7.3.1,
Prop. 7.4.1(i); Waldspurger, arXiv:0904.0314, §7.2, (5)–(8); Beuzart-Plessis, Astérisque 418,
§11.3, Lemma 11.3.1): given `hf : d.IsLeviFactor D.FW D.FV d' D.σ σ'`, there is an isometric
embedding `j : d'.QW →qᵢ d.QW` (underlying the Levi embedding in `hf`) such that
`HasInducedGammaIntegrand ψ j (charG d (d.parInd D)) (charG d' σ') s` holds for every `s : ℝ`.

Non-archimedean with real counterpart: the same pointwise identity holds over `ℝ`
(Beuzart-Plessis, Astérisque 418, §3.4, §4.7, §4.8, §11.3). -/
theorem exists_hasInducedGammaIntegrand_charG_parInd (ψ : NontrivialAddChar F) (d : GGPData F)
    {D : d.ParIndData} (hσ : IsTempered D.σ)
    {d' : GGPData F} {σ' : UnitaryRep ↥d'.G} (hσ' : IsTempered σ')
    (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ') :
    ∃ j : d'.QW →qᵢ d.QW,
      ∀ s : ℝ, HasInducedGammaIntegrand ψ j (charG d (d.parInd D)) (charG d' σ') s := by
  obtain ⟨ι, hι, T, hT⟩ := hf
  obtain ⟨L, hLW, hLV, j, v, Φ, hΦ, hLι, hconj_diag, hcase⟩ := hι.exists_flagLeviDatum_isLeviMap
  have hT_M : ∀ g w, T (σ'.ρ g w) =
      (D.σ.comapCME (hLW ▸ hLV ▸ L.equivLeviQuot)).ρ (hΦ.grpHom g) (T w) := fun g w => by
    change T (σ'.ρ g w) = D.σ.ρ ((hLW ▸ hLV ▸ L.equivLeviQuot) (hΦ.grpHom g)) (T w)
    have hE : (hLW ▸ hLV ▸ L.equivLeviQuot) (hΦ.grpHom g) = ι g := by
      have h1 : ∀ {FW₁ FW₂ : IsotropicFlag d.QW} {FV₁ FV₂ : IsotropicFlag d.QV}
          (hW : FW₁ = FW₂) (hV : FV₁ = FV₂) (e : ↥L.Mamb ≃ₜ* d.LeviQuot FW₁ FV₁) (m : ↥L.Mamb),
          (hW ▸ hV ▸ e) m = hW ▸ hV ▸ e m := by rintro _ _ _ _ rfl rfl _ _; rfl
      rw [h1 hLW hLV L.equivLeviQuot (hΦ.grpHom g)]
      exact hLι g
    rw [hE]
    exact hT g w
  refine ⟨j, hasInducedGammaIntegrand_of_germ_eq ψ j fun t ht => ?_⟩
  rcases hcase with
    ⟨jW, jV, hj_eq, hW0, hV0, hΦeq, hhypW, hhypV⟩ |
    ⟨jW, jV, hj_eq, hW0, hV0, hΦeq, hhypW, hhypV⟩
  · subst j
    exact sqrt_weylDisc_mul_germ_charG_parInd_eq_of_data ψ d hσ hσ' L hLW hLV jW v Φ hΦ T hT_M
      hconj_diag
      (exists_classEquiv_direct L jW jV hW0 hV0 v Φ hΦ hΦeq hconj_diag)
      (fun ha => d.orbitChoice_mem_nilReg_iff_map hhypW hhypV jW ha)
      (fun a ha hreg => by
        have hmy : (1 : d.ambientˣ) *
            ((d.pair (GSpin.map jW d'.nondeg a, GSpin.map jV d'.nondeg_QV (d'.incl a)) :
              ↥d.G) : d.ambientˣ) * 1⁻¹ = (hΦ.grpHom (d'.diag a) : d.ambientˣ) := by
          rw [one_mul, inv_one, mul_one]
          exact Units.ext (by change _ = Φ ((d'.diag a : d'.ambientˣ) : d'.ambient); rw [hΦeq]; rfl)
        have hgy : (((d.inr v)⁻¹ : ↥d.G) : d.ambientˣ) *
            ((d.diag (GSpin.map jW d'.nondeg a) : ↥d.G) : d.ambientˣ) *
            (((d.inr v)⁻¹ : ↥d.G) : d.ambientˣ)⁻¹ = (hΦ.grpHom (d'.diag a) : d.ambientˣ) := by
          have h1 : (d.inr v)⁻¹ * d.diag (GSpin.map jW d'.nondeg a) * ((d.inr v)⁻¹)⁻¹ =
              ⟨(hΦ.grpHom (d'.diag a) : d.ambientˣ),
                L.Mamb_le (hΦ.grpHom (d'.diag a)).property⟩ := by
            rw [← hconj_diag a]; group
          exact congrArg Subtype.val h1
        obtain ⟨O₀, hO₀_reg, ⟨X, hX, C, hClie, hCcomm, hCΦX⟩, hiff⟩ :=
          d.orbitChoice_isInducedFrom_iff_of_conj' L jW jV hW0 hV0 hhypW hhypV a ha hreg
            L.Mamb.one_mem (d.inr v)⁻¹.property hmy hgy
        have hΦ_eval : ∀ z : d'.ambient,
            Φ z = (CliffordAlgebra.map jW z.1, CliffordAlgebra.map jV z.2) := fun z => by
          rw [hΦeq]; rfl
        refine ⟨O₀, hO₀_reg, ⟨X, hX, C, hClie, fun z => ?_, ?_⟩, hiff⟩
        · rw [hΦ_eval z]; exact hCcomm z
        · rw [hΦ_eval X]; simpa [conjAd_apply] using hCΦX)
      t ht
  · subst hj_eq
    exact sqrt_weylDisc_mul_germ_charG_parInd_eq_of_data ψ d hσ hσ' L hLW hLV
      (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) v Φ hΦ T hT_M
      hconj_diag
      (exists_classEquiv_swap L jW jV hW0 hV0 v Φ hΦ hΦeq hconj_diag)
      (fun ha => d.orbitChoice_mem_nilReg_iff_map_swap hhypW hhypV jW ha)
      (fun a ha hreg => by
        have hmy : (1 : d.ambientˣ) *
            ((d.pair (GSpin.map jW d'.nondeg_QV (d'.incl a), GSpin.map jV d'.nondeg a) :
              ↥d.G) : d.ambientˣ) * 1⁻¹ = (hΦ.grpHom (d'.diag a) : d.ambientˣ) := by
          rw [one_mul, inv_one, mul_one]
          exact Units.ext (by change _ = Φ ((d'.diag a : d'.ambientˣ) : d'.ambient); rw [hΦeq]; rfl)
        have hgy : (((d.inr v)⁻¹ : ↥d.G) : d.ambientˣ) *
            ((d.diag (GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg a) :
              ↥d.G) : d.ambientˣ) *
            (((d.inr v)⁻¹ : ↥d.G) : d.ambientˣ)⁻¹ = (hΦ.grpHom (d'.diag a) : d.ambientˣ) := by
          have h1 : (d.inr v)⁻¹ *
              d.diag (GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg a) *
              ((d.inr v)⁻¹)⁻¹ =
              ⟨(hΦ.grpHom (d'.diag a) : d.ambientˣ),
                L.Mamb_le (hΦ.grpHom (d'.diag a)).property⟩ := by
            rw [← hconj_diag a]; group
          exact congrArg Subtype.val h1
        obtain ⟨O₀, hO₀_reg, ⟨X, hX, C, hClie, hCcomm, hCΦX⟩, hiff⟩ :=
          d.orbitChoice_isInducedFrom_iff_of_conj_swap' L jW jV hW0 hV0 hhypW hhypV a ha hreg
            L.Mamb.one_mem (d.inr v)⁻¹.property hmy hgy
        have hΦ_eval : ∀ z : d'.ambient,
            Φ z = (CliffordAlgebra.map jW z.2, CliffordAlgebra.map jV z.1) := fun z => by
          rw [hΦeq]; rfl
        refine ⟨O₀, hO₀_reg, ⟨X, hX, C, hClie, fun z => ?_, ?_⟩, hiff⟩
        · rw [hΦ_eval z]; exact hCcomm z
        · rw [hΦ_eval X]; simpa [conjAd_apply] using hCΦX)
      t ht

end GGPData

end GSpinGGP
