/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ParIndClass
import GSpinGGP.TraceFormula.TorusConjugation
import GSpinGGP.GGP.CentralChar
import GSpinGGP.GGP.Levi

/-!
# Torus regrouping for the geometric multiplicity of an induced character

For an isometric embedding `j : W̃ → W` between the first spaces of two GGP data `d'`, `d` and
`μ = GSpin.map j`, the class map `φ = gammaClassMap j : Γ(G̃,H̃)/conj → Γ(G,H)/conj` regroups the
torus-by-torus integrals of `m_{geom,s}` (Thesis Lemma 7.3.1, Prop. 7.4.1(i); for special
orthogonal groups, Waldspurger, *Une formule intégrale reliée à la conjecture locale de
Gross–Prasad, 2e partie*, arXiv:0904.0314, §7.2, Lemme, (5)–(8); for the archimedean counterpart,
Beuzart-Plessis, Astérisque 418, §11.3, Lemma 11.3.1).

Assuming a pointwise integrand identity (`HasInducedGammaIntegrand ψ j θ θ' s`) expressing
`gammaIntegrand ψ d θ (d.torusOf t) s t` as the finite sum over `GSpin(W̃)(F)`-conjugacy classes of
`a ∈ Γ(G̃,H̃)` with `μ a ~ t` of `gammaIntegrand ψ d' θ' (d'.torusOf a) s a`, and using invariance
and torus integrability on the smaller datum `d'` only (with no quasi-character assumption on `θ`):

* `mGeom_eq_of_mGeomS_eq`, `mGeomS_eq_of_fiber`: reduction of `m_geom` equality to a
  fibre-by-fibre torus-integral identity along `φ`.
* `HasInducedGammaIntegrand`: the pointwise integrand hypothesis, together with
  `hasInducedGammaIntegrand_of_germ_eq` (the `s`-independent `√D · c_{θ, O}` form) and
  `hasInducedGammaIntegrand_id_of_isQuasiCharacter` (the `M = G` check).
* `gammaIntegrand_eq_sum_fiber_weyl`: pointwise expansion on a representative torus `T_c` over the
  fibre `φ⁻¹(c)` and the Weyl group `W(T_c)` (for every `t ∈ T_c`, generic or not).
* `torusIntegral_eq_sum_fiber`: abstract torus-by-torus regrouping, concluding the exact fibre
  identity of `mGeomS_eq_of_fiber` with `φ = gammaClassMap j`.
* `torusIntegral_eq_sum_fiber_of_mem_QC`, `mGeom_eq_of_hasInducedGammaIntegrand`: specialization
  to `θ' ∈ QC d' χ'` and `s > 0`.
* `torusIntegral_charG_parInd_eq_sum_fiber`, `mGeom_charG_parInd_eq_of_pointwise`: specialization
  to `θ = charG d (d.parInd D)` and `θ' = charG d' σ'` for a Levi factor `σ'` of `D.σ`.
-/

noncomputable section

open MeasureTheory Topology Filter

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Reduction of `m_geom` equality to a fibre-by-fibre identity -/

/-- **`m_geom` from `m_{geom,s}`**: if `m_{geom,s}(θ) = m_{geom,s}(θ')` for every `s > 0`, for two
GGP data `d`, `d'`, then `m_geom(θ) = m_geom(θ')`.  No convergence is needed: the two limits are
taken along the same filter of functions that agree on it. -/
theorem mGeom_eq_of_mGeomS_eq (ψ : NontrivialAddChar F) {d d' : GGPData F}
    {θ : ↥d.G → ℂ} {θ' : ↥d'.G → ℂ}
    (h : ∀ s : ℝ, 0 < s → mGeomS ψ d θ s = mGeomS ψ d' θ' s) :
    mGeom ψ d θ = mGeom ψ d' θ' := by
  unfold mGeom
  have hev : mGeomS ψ d θ =ᶠ[𝓝[>] (0 : ℝ)] mGeomS ψ d' θ' :=
    eventually_nhdsWithin_of_forall fun s hs => h s hs
  simp only [limUnder, Filter.map_congr hev]

/-- **Regrouping the class sum of `m_{geom,s}` along a map of classes.**  Let
`φ : Γ(G̃,H̃)/conj → Γ(G,H)/conj`.  If, for every class `c` of `d`, the term
`|W(c)|⁻¹ ∫_{T_c/A} …` of `m_{geom,s}(θ)` equals the sum of the terms of `m_{geom,s}(θ')` over the
fibre `φ⁻¹(c)` (so it is `0` when the fibre is empty), then `m_{geom,s}(θ) = m_{geom,s}(θ')`.  Both
class sets are finite (`finite_gammaClass`). -/
theorem mGeomS_eq_of_fiber (ψ : NontrivialAddChar F) {d d' : GGPData F}
    {θ : ↥d.G → ℂ} {θ' : ↥d'.G → ℂ} (s : ℝ) (φ : GammaClass d' → GammaClass d)
    (hφ : ∀ c : GammaClass d,
      ((weylCard d c : ℂ))⁻¹ * torusIntegral ψ d θ (Quot.out c).val s =
        ∑' c' : {c' : GammaClass d' // φ c' = c},
          ((weylCard d' c'.val : ℂ))⁻¹ * torusIntegral ψ d' θ' (Quot.out c'.val).val s) :
    mGeomS ψ d θ s = mGeomS ψ d' θ' s := by
  have := finite_gammaClass d
  have := finite_gammaClass d'
  have : Fintype (GammaClass d) := Fintype.ofFinite _
  have : Fintype (GammaClass d') := Fintype.ofFinite _
  classical
  unfold mGeomS
  rw [tsum_fintype, tsum_fintype]
  simp_rw [hφ]
  rw [← Finset.sum_fiberwise Finset.univ φ (fun c' : GammaClass d' =>
    ((weylCard d' c' : ℂ))⁻¹ * torusIntegral ψ d' θ' (Quot.out c').val s)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tsum_fintype]
  exact (Finset.sum_subtype (p := fun c' => φ c' = c) (Finset.univ.filter fun c' => φ c' = c)
    (fun _ => by simp) (fun c' : GammaClass d' =>
      ((weylCard d' c' : ℂ))⁻¹ * torusIntegral ψ d' θ' (Quot.out c').val s)).symm

/-! ## 2. The pointwise integrand hypothesis -/

/-- **Pointwise induced-character integrand identity** along an isometric embedding `j : W̃ → W`:
for every `t ∈ Γ(G,H)`, the `m_{geom,s}` integrand of `θ` at `t` equals the finite sum over the
`GSpin(W̃)(F)`-conjugacy classes of elements `a ∈ Γ(G̃,H̃)` with `μ a` conjugate to `t` in
`GSpin(W)(F)` of the `m_{geom,s}` integrand of `θ'` at `a`.

In the proof of Thesis Lemma 7.3.1 (Waldspurger, arXiv:0904.0314, §7.2, (5)–(8)), this identity is
supplied by the induced-character germ formula and Rodier's theorem on the general linear factor.
Non-archimedean with real counterpart: the same statement over `ℝ` once `gammaIntegrand` is
stated over `LocalField`. -/
def HasInducedGammaIntegrand (ψ : NontrivialAddChar F) {d d' : GGPData F}
    (j : d'.QW →qᵢ d.QW) (θ : ↥d.G → ℂ) (θ' : ↥d'.G → ℂ) (s : ℝ) : Prop :=
  ∀ t : ↥(GSpin d.QW), d.IsGammaElt t →
    gammaIntegrand ψ d θ (d.torusOf t) s t =
      ∑ᶠ q : Quot (GGPData.ConjOn (d := d') (GGPData.gammaConjPreimage j t)),
        gammaIntegrand ψ d' θ' (d'.torusOf (Quot.out q).val) s (Quot.out q).val

/-- **`HasInducedGammaIntegrand` from the `s`-independent `√D · c_{θ, O}` identity**: since
`Δ(a) = Δ(μ a) = Δ(t)` for every `a ∈ gammaConjPreimage j t` (`deltaGGP_map`, `deltaGGP_conj`),
multiplying the `√D · c_{θ, O}` identity by `Δ(t)^{s - 1/2}` yields `HasInducedGammaIntegrand` for
every `s : ℝ`. -/
theorem hasInducedGammaIntegrand_of_germ_eq (ψ : NontrivialAddChar F) {d d' : GGPData F}
    (j : d'.QW →qᵢ d.QW) {θ : ↥d.G → ℂ} {θ' : ↥d'.G → ℂ}
    (h : ∀ t : ↥(GSpin d.QW), d.IsGammaElt t →
      (Real.sqrt (weylDisc d.lie (d.diag t : d.ambientˣ)) : ℂ) *
          germ d.G d.lie d.bilin ψ θ (d.diag t) (orbitChoice d t) =
        ∑ᶠ q : Quot (GGPData.ConjOn (d := d') (GGPData.gammaConjPreimage j t)),
          (Real.sqrt (weylDisc d'.lie (d'.diag (Quot.out q).val : d'.ambientˣ)) : ℂ) *
            germ d'.G d'.lie d'.bilin ψ θ' (d'.diag (Quot.out q).val)
              (orbitChoice d' (Quot.out q).val))
    (s : ℝ) : HasInducedGammaIntegrand ψ j θ θ' s := by
  classical
  intro t ht
  have := GGPData.finite_quot_conjOn_gammaConjPreimage j ht
  let _ : Fintype (Quot (GGPData.ConjOn (d := d') (GGPData.gammaConjPreimage j t))) :=
    Fintype.ofFinite _
  unfold gammaIntegrand
  simp only [ht, and_self, ↓reduceIte]
  rw [h t ht, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hqΓ : d'.IsGammaElt (Quot.out q).val := (Quot.out q).property.1
  obtain ⟨g, hg⟩ := (Quot.out q).property.2
  have hΔ : deltaGGP d t = deltaGGP d' (Quot.out q).val := by
    rw [← GGPData.deltaGGP_map j, hg, deltaGGP_conj]
  simp only [hqΓ, and_self, ↓reduceIte, hΔ]

/-- **Non-vacuity check (`M = G`)**: for `j = id`, every quasi-character `θ` satisfies
`HasInducedGammaIntegrand ψ id θ θ s` (the conjugacy preimage of `t` is a single class). -/
theorem hasInducedGammaIntegrand_id_of_isQuasiCharacter (ψ : NontrivialAddChar F)
    {d : GGPData F} {θ : ↥d.G → ℂ} (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ) (s : ℝ) :
    HasInducedGammaIntegrand ψ (QuadraticMap.Isometry.id d.QW) θ θ s := by
  intro t ht
  set Y := GGPData.gammaConjPreimage (QuadraticMap.Isometry.id d.QW) t
  have hmap : ∀ a : ↥(GSpin d.QW),
      GSpin.map (QuadraticMap.Isometry.id d.QW) d.nondeg a = a := fun a => by
    apply Subtype.ext; apply Units.ext
    simp [GSpin.coe_map, CliffordAlgebra.map_id]
  have htY : t ∈ Y := ⟨ht, 1, by rw [hmap]; group⟩
  let q₀ : Quot (GGPData.ConjOn (d := d) Y) := Quot.mk _ ⟨t, htY⟩
  let _ : Unique (Quot (GGPData.ConjOn (d := d) Y)) :=
    { default := q₀
      uniq := fun q => by
        induction q using Quot.ind with | mk a => ?_
        obtain ⟨-, g, hg⟩ := a.property
        rw [hmap] at hg
        exact (Quot.sound ⟨g, hg⟩).symm }
  rw [finsum_eq_sum_of_fintype, Fintype.sum_unique]
  set a₀ : Y := Quot.out (default : Quot (GGPData.ConjOn (d := d) Y))
  have hout : Quot.mk (GGPData.ConjOn (d := d) Y) a₀ =
      Quot.mk (GGPData.ConjOn (d := d) Y) ⟨t, htY⟩ :=
    Quot.out_eq (default : Quot (GGPData.ConjOn (d := d) Y))
  obtain ⟨g, hg⟩ := GGPData.conjOn_of_mk_eq Y hout
  have hval : a₀.val = g⁻¹ * t * g⁻¹⁻¹ := by
    change (t : ↥(GSpin d.QW)) = g * a₀.val * g⁻¹ at hg
    rw [hg]; group
  rw [hval, d.torusOf_conj]
  exact (d.gammaIntegrand_conj ψ hθ (d.torusOf t) s g⁻¹ t).symm

/-! ## 3. Torus-by-torus regrouping -/

namespace GGPData

/-- **Pointwise expansion on a representative torus `T_c`**: assuming
`HasInducedGammaIntegrand ψ j θ θ' s` and conjugation invariance of the `d'`-integrand, for every
`t ∈ T_c` (generic or not), `gammaIntegrand ψ d θ T_c s t` equals the finite double sum over the
fibre `c' ∈ φ⁻¹(c)` and the Weyl group `w ∈ W(T_c)` of
`|W(T_{c'})|⁻¹ * gammaIntegrand ψ d' θ' T_{c'} s (e_{c', w} t)`, where `e_{c', w} : T_c ≃ₜ* T_{c'}`
is the torus isomorphism attached to `k c'` and `w`. -/
theorem gammaIntegrand_eq_sum_fiber_weyl (ψ : NontrivialAddChar F) {d d' : GGPData F}
    (j : d'.QW →qᵢ d.QW) {θ : ↥d.G → ℂ} {θ' : ↥d'.G → ℂ} {s : ℝ}
    (hpt : HasInducedGammaIntegrand ψ j θ θ' s)
    (hconj' : ∀ (a g : ↥(GSpin d'.QW)),
      gammaIntegrand ψ d' θ' (d'.torusOf (g * a * g⁻¹)) s (g * a * g⁻¹) =
        gammaIntegrand ψ d' θ' (d'.torusOf a) s a)
    (c : GammaClass d)
    (k : {c' : GammaClass d' // gammaClassMap j c' = c} → ↥(GSpin d.QW))
    (hk : ∀ c' : {c' : GammaClass d' // gammaClassMap j c' = c},
      (Quot.out c).val =
        ((Quot.out c'.val).val.map (GSpin.map j d'.nondeg)).map
          (MulAut.conj (k c')).toMonoidHom)
    [Fintype {c' : GammaClass d' // gammaClassMap j c' = c}]
    [Fintype (d.WeylQuot (Quot.out c).val)]
    (t : ↥(Quot.out c).val) :
    gammaIntegrand ψ d θ (Quot.out c).val s t =
      ∑ c' : {c' : GammaClass d' // gammaClassMap j c' = c},
        ((weylCard d' c'.val : ℂ))⁻¹ *
          ∑ w : d.WeylQuot (Quot.out c).val,
            gammaIntegrand ψ d' θ' (Quot.out c'.val).val s
              (torusFibreEquiv j (Quot.out c).val (Quot.out c'.val).val
                ((k c')⁻¹ * (Quotient.out w).val)
                (map_conj_inv_mul_normalizer j (hk c') (Quotient.out w)) t :
                ↥(GSpin d'.QW)) := by
  classical
  have := finite_gammaClass d'
  let _ : Fintype (GammaClass d') := Fintype.ofFinite _
  by_cases hcond : d.IsGammaElt t ∧ d.torusOf t = (Quot.out c).val
  · -- Step 1: Generic `t ∈ T_{c,♮}`: apply the pointwise hypothesis and the weighted orbit count.
    obtain ⟨ht, htT⟩ := hcond
    rw [congrArg (fun S => gammaIntegrand ψ d θ S s (t : ↥(GSpin d.QW))) htT.symm, hpt t ht]
    have hYc : ∀ y ∈ gammaConjPreimage j t, ∀ g : ↥(GSpin d'.QW),
        d'.IsGammaElt (g * y * g⁻¹) → g * y * g⁻¹ ∈ gammaConjPreimage j t := by
      rintro y ⟨-, h, hh⟩ g hg
      exact ⟨hg, GSpin.map j d'.nondeg g * h, by rw [map_mul, map_mul, map_inv, hh]; group⟩
    rw [sum_quot_conjOn (Y := gammaConjPreimage j t) (fun _ hy => hy.1) hYc
        (finite_fibOn_gammaConjPreimage j ht htT)
        (fun a => gammaIntegrand ψ d' θ' (d'.torusOf a) s a) (fun a _ g => hconj' a g),
      tsum_fintype]
    -- Step 2: Evaluate each class `b` of `Γ(G̃,H̃)`: empty outside `φ⁻¹(c)`, `W(T_c)`-orbit inside.
    have hterm : ∀ b : GammaClass d',
        ((weylCard d' b : ℂ))⁻¹ *
            ∑ᶠ y ∈ fibOn (gammaConjPreimage j t) b,
              gammaIntegrand ψ d' θ' (d'.torusOf y) s y =
          if hb : gammaClassMap j b = c then
            ((weylCard d' b : ℂ))⁻¹ *
              ∑ w : d.WeylQuot (Quot.out c).val,
                gammaIntegrand ψ d' θ' (Quot.out b).val s
                  (torusFibreEquiv j (Quot.out c).val (Quot.out b).val
                    ((k ⟨b, hb⟩)⁻¹ * (Quotient.out w).val)
                    (map_conj_inv_mul_normalizer j (hk ⟨b, hb⟩) (Quotient.out w)) t :
                    ↥(GSpin d'.QW))
          else 0 := by
      intro b
      split_ifs with hb
      · congr 1
        have hfinb := finite_fibOn_gammaConjPreimage j ht htT b
        rw [finsum_mem_eq_finite_toFinset_sum _ hfinb]
        have : Finite (fibOn (gammaConjPreimage j t) b) := hfinb.to_subtype
        let _ : Fintype (fibOn (gammaConjPreimage j t) b) := Fintype.ofFinite _
        rw [Finset.sum_subtype hfinb.toFinset
          (p := fun y => y ∈ fibOn (gammaConjPreimage j t) b) (by simp)
          (fun y => gammaIntegrand ψ d' θ' (d'.torusOf y) s y)]
        rw [← Equiv.sum_comp (fibOn_gammaConjPreimage_equiv j ht htT (hk ⟨b, hb⟩))]
        refine Finset.sum_congr rfl fun w _ => ?_
        have htor : d'.torusOf (fibOn_gammaConjPreimage_equiv j ht htT (hk ⟨b, hb⟩) w :
            ↥(GSpin d'.QW)) = (Quot.out b).val :=
          (fibOn_gammaConjPreimage_equiv j ht htT (hk ⟨b, hb⟩) w).property.2
        rw [htor, fibOn_gammaConjPreimage_equiv_apply]
      · rw [fibOn_gammaConjPreimage_eq_empty j ht htT hb, finsum_mem_empty, mul_zero]
    rw [Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_dite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij (fun x _ => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun b _ => ⟨⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩⟩,
        Finset.mem_attach _ _, rfl⟩)
      (fun _ _ => rfl)
  · -- Step 3: Non-generic `t ∉ T_{c,♮}`: both sides vanish identically.
    have hlhs : gammaIntegrand ψ d θ (Quot.out c).val s t = 0 := by
      unfold gammaIntegrand; simp [hcond]
    rw [hlhs]
    symm
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [Finset.sum_eq_zero fun w _ => ?_, mul_zero]
    have hnot : ¬ (d'.IsGammaElt
        (torusFibreEquiv j (Quot.out c).val (Quot.out c'.val).val
          ((k c')⁻¹ * (Quotient.out w).val)
          (map_conj_inv_mul_normalizer j (hk c') (Quotient.out w)) t : ↥(GSpin d'.QW)) ∧
        d'.torusOf (torusFibreEquiv j (Quot.out c).val (Quot.out c'.val).val
          ((k c')⁻¹ * (Quotient.out w).val)
          (map_conj_inv_mul_normalizer j (hk c') (Quotient.out w)) t : ↥(GSpin d'.QW)) =
          (Quot.out c'.val).val) := by
      rwa [gammaCond_torusFibreEquiv_iff]
    unfold gammaIntegrand; simp [hnot]

/-- **Torus-by-torus regrouping for an induced integrand** (abstract form; Thesis Lemma 7.3.1,
Waldspurger, arXiv:0904.0314, §7.2, (5)–(8)).

Assuming `HasInducedGammaIntegrand ψ j θ θ' s` and, on the smaller datum `d'` only, conjugation
invariance, scalar invariance on the fibre `φ⁻¹(c)`, and torus integrability on the fibre `φ⁻¹(c)`
(no quasi-character assumption on `θ`), the term of `c` in `m_{geom,s}(θ)` equals the sum of the
terms of `m_{geom,s}(θ')` over `φ⁻¹(c)` for `φ = gammaClassMap j`.

Non-archimedean with real counterpart: the same Weyl regrouping over the tori of `Γ(G,H)` holds
over `ℝ` (Beuzart-Plessis, Astérisque 418, §11.3, Lemma 11.3.1). -/
theorem torusIntegral_eq_sum_fiber (ψ : NontrivialAddChar F) {d d' : GGPData F}
    (j : d'.QW →qᵢ d.QW) {θ : ↥d.G → ℂ} {θ' : ↥d'.G → ℂ} {s : ℝ}
    (hpt : HasInducedGammaIntegrand ψ j θ θ' s)
    (hconj' : ∀ (a g : ↥(GSpin d'.QW)),
      gammaIntegrand ψ d' θ' (d'.torusOf (g * a * g⁻¹)) s (g * a * g⁻¹) =
        gammaIntegrand ψ d' θ' (d'.torusOf a) s a)
    (c : GammaClass d)
    (hscal' : ∀ c' : GammaClass d', gammaClassMap j c' = c →
      ∀ (t a : ↥(Quot.out c').val), a ∈ d'.scalarsIn (Quot.out c').val →
        gammaIntegrand ψ d' θ' (Quot.out c').val s
            ((t * a : ↥(Quot.out c').val) : ↥(GSpin d'.QW)) =
          gammaIntegrand ψ d' θ' (Quot.out c').val s t)
    (hint' : ∀ c' : GammaClass d', gammaClassMap j c' = c →
      IsTorusIntegrable ψ d' θ' (Quot.out c').val s) :
    ((weylCard d c : ℂ))⁻¹ * torusIntegral ψ d θ (Quot.out c).val s =
      ∑' c' : {c' : GammaClass d' // gammaClassMap j c' = c},
        ((weylCard d' c'.val : ℂ))⁻¹ * torusIntegral ψ d' θ' (Quot.out c'.val).val s := by
  classical
  have := finite_gammaClass d'
  let _ : Fintype {c' : GammaClass d' // gammaClassMap j c' = c} := Fintype.ofFinite _
  obtain ⟨x₀, hx₀, hx₀T⟩ := (Quot.out c).property
  have hfinW : Finite (d.WeylQuot (Quot.out c).val) := by
    have := finite_weylQuot hx₀
    rwa [hx₀T] at this
  let _ : Fintype (d.WeylQuot (Quot.out c).val) := Fintype.ofFinite _
  -- Step 1: Fix a conjugator `k c'` for each `c' ∈ φ⁻¹(c)` and the torus isomorphisms `e c' w`.
  have hk_ex : ∀ c' : {c' : GammaClass d' // gammaClassMap j c' = c},
      ∃ k : ↥(GSpin d.QW), (Quot.out c).val =
        ((Quot.out c'.val).val.map (GSpin.map j d'.nondeg)).map
          (MulAut.conj k).toMonoidHom := fun c' => by
    have h := exists_conj_out_gammaClassMap j c'.val
    rwa [c'.property] at h
  let k : {c' : GammaClass d' // gammaClassMap j c' = c} → ↥(GSpin d.QW) :=
    fun c' => (hk_ex c').choose
  have hk : ∀ c' : {c' : GammaClass d' // gammaClassMap j c' = c}, (Quot.out c).val =
      ((Quot.out c'.val).val.map (GSpin.map j d'.nondeg)).map
        (MulAut.conj (k c')).toMonoidHom := fun c' => (hk_ex c').choose_spec
  let e : (c' : {c' : GammaClass d' // gammaClassMap j c' = c}) →
      d.WeylQuot (Quot.out c).val → ↥(Quot.out c).val ≃ₜ* ↥(Quot.out c'.val).val :=
    fun c' w => torusFibreEquiv j (Quot.out c).val (Quot.out c'.val).val
      ((k c')⁻¹ * (Quotient.out w).val)
      (map_conj_inv_mul_normalizer j (hk c') (Quotient.out w))
  -- Step 2: Each transported summand is integrable and integrates to `torusIntegral` on `T_{c'}`.
  let _ : MeasurableSpace (d.TorusQuot (Quot.out c).val) := borel _
  have _ : BorelSpace (d.TorusQuot (Quot.out c).val) := ⟨rfl⟩
  have he_int : ∀ c' w,
      Integrable (fun q : d.TorusQuot (Quot.out c).val =>
        gammaIntegrand ψ d' θ' (Quot.out c'.val).val s
          (e c' w (Quotient.out q) : ↥(GSpin d'.QW)))
        (probHaar (d.TorusQuot (Quot.out c).val)) := fun c' w =>
    integrable_torusQuot_comp_mulEquiv (e c' w) (scalarsIn_map_torusFibreEquiv j _ _ _ _)
      (hscal' c'.val c'.property) (hint' c'.val c'.property)
  have he_val : ∀ c' w,
      (∫ q : d.TorusQuot (Quot.out c).val,
        gammaIntegrand ψ d' θ' (Quot.out c'.val).val s
          (e c' w (Quotient.out q) : ↥(GSpin d'.QW))
        ∂(probHaar (d.TorusQuot (Quot.out c).val))) =
      torusIntegral ψ d' θ' (Quot.out c'.val).val s := fun c' w =>
    integral_torusQuot_comp_mulEquiv (e c' w) (scalarsIn_map_torusFibreEquiv j _ _ _ _)
      (hscal' c'.val c'.property)
  -- Step 3: Integrate the pointwise expansion, pull the finite sums out using integrability, and
  -- cancel the factor `|W(T_c)|`.
  have htor : torusIntegral ψ d θ (Quot.out c).val s =
      ∑ c' : {c' : GammaClass d' // gammaClassMap j c' = c},
        ((weylCard d' c'.val : ℂ))⁻¹ *
          ((weylCard d c : ℂ) * torusIntegral ψ d' θ' (Quot.out c'.val).val s) := by
    change (∫ q : d.TorusQuot (Quot.out c).val,
      gammaIntegrand ψ d θ (Quot.out c).val s ((Quotient.out q : ↥(Quot.out c).val) :
        ↥(GSpin d.QW)) ∂(probHaar (d.TorusQuot (Quot.out c).val))) = _
    have hcongr : (fun q : d.TorusQuot (Quot.out c).val =>
        gammaIntegrand ψ d θ (Quot.out c).val s ((Quotient.out q : ↥(Quot.out c).val) :
          ↥(GSpin d.QW))) =
      fun q : d.TorusQuot (Quot.out c).val =>
        ∑ c' : {c' : GammaClass d' // gammaClassMap j c' = c},
          ((weylCard d' c'.val : ℂ))⁻¹ *
            ∑ w : d.WeylQuot (Quot.out c).val,
              gammaIntegrand ψ d' θ' (Quot.out c'.val).val s
                (e c' w (Quotient.out q) : ↥(GSpin d'.QW)) :=
      funext fun q => gammaIntegrand_eq_sum_fiber_weyl ψ j hpt hconj' c k hk (Quotient.out q)
    rw [hcongr]
    have hsum := integral_finsetSum Finset.univ
      (f := fun c' (q : d.TorusQuot (Quot.out c).val) =>
        ((weylCard d' c'.val : ℂ))⁻¹ *
          ∑ w : d.WeylQuot (Quot.out c).val,
            gammaIntegrand ψ d' θ' (Quot.out c'.val).val s
              (e c' w (Quotient.out q) : ↥(GSpin d'.QW)))
      (μ := probHaar (d.TorusQuot (Quot.out c).val))
      (fun c' _ => (integrable_finsetSum Finset.univ fun w _ => he_int c' w).const_mul _)
    refine hsum.trans (Finset.sum_congr rfl fun c' _ => ?_)
    rw [integral_const_mul]
    have hsumW := integral_finsetSum Finset.univ
      (f := fun w (q : d.TorusQuot (Quot.out c).val) =>
        gammaIntegrand ψ d' θ' (Quot.out c'.val).val s
          (e c' w (Quotient.out q) : ↥(GSpin d'.QW)))
      (μ := probHaar (d.TorusQuot (Quot.out c).val))
      (fun w _ => he_int c' w)
    rw [hsumW]
    simp_rw [he_val c']
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    rfl
  have hW : (weylCard d c : ℂ) ≠ 0 := by
    have := weylCardOf_pos hx₀
    rw [hx₀T] at this
    exact_mod_cast this.ne'
  rw [htor, Finset.mul_sum, tsum_fintype]
  refine Finset.sum_congr rfl fun c' _ => ?_
  calc ((weylCard d c : ℂ))⁻¹ *
        (((weylCard d' c'.val : ℂ))⁻¹ *
          ((weylCard d c : ℂ) * torusIntegral ψ d' θ' (Quot.out c'.val).val s))
      = ((weylCard d' c'.val : ℂ))⁻¹ *
        ((((weylCard d c : ℂ))⁻¹ * (weylCard d c : ℂ)) *
          torusIntegral ψ d' θ' (Quot.out c'.val).val s) := by ring
    _ = ((weylCard d' c'.val : ℂ))⁻¹ * torusIntegral ψ d' θ' (Quot.out c'.val).val s := by
        rw [inv_mul_cancel₀ hW, one_mul]

/-- **Torus-by-torus regrouping for `θ' ∈ QC d' χ'` and `s > 0`**: conjugation invariance
(`gammaIntegrand_conj`), scalar invariance (`gammaIntegrand_scalar_mul_of_mem_QC`), and torus
integrability (`isTorusIntegrable_of_mem_QC`) on `d'` are all supplied by `θ' ∈ QC d' χ'`.
No quasi-character assumption is placed on `θ`. -/
theorem torusIntegral_eq_sum_fiber_of_mem_QC (ψ : NontrivialAddChar F) {d d' : GGPData F}
    (j : d'.QW →qᵢ d.QW) {χ' : CentralCharOn d'} {θ : ↥d.G → ℂ} {θ' : ↥d'.G → ℂ}
    (hθ' : θ' ∈ QC d' χ') {s : ℝ} (hs : 0 < s)
    (hpt : HasInducedGammaIntegrand ψ j θ θ' s) (c : GammaClass d) :
    ((weylCard d c : ℂ))⁻¹ * torusIntegral ψ d θ (Quot.out c).val s =
      ∑' c' : {c' : GammaClass d' // gammaClassMap j c' = c},
        ((weylCard d' c'.val : ℂ))⁻¹ * torusIntegral ψ d' θ' (Quot.out c'.val).val s :=
  torusIntegral_eq_sum_fiber ψ j hpt
    (fun a g => by
      rw [d'.torusOf_conj]
      exact d'.gammaIntegrand_conj ψ (hθ'.1 ψ) (d'.torusOf a) s g a)
    c
    (fun c' _ t a ha =>
      gammaIntegrand_mul_mem_scalarsIn_of_mem_QC ψ d' hθ' (Quot.out c').val s t a ha)
    (fun c' _ => isTorusIntegrable_of_mem_QC ψ d' hθ' (Quot.out c').val hs)

/-- **`m_geom` equality from the pointwise integrand formula**, for `θ' ∈ QC d' χ'` (no
quasi-character assumption on `θ`). -/
theorem mGeom_eq_of_hasInducedGammaIntegrand (ψ : NontrivialAddChar F) {d d' : GGPData F}
    (j : d'.QW →qᵢ d.QW) {χ' : CentralCharOn d'} {θ : ↥d.G → ℂ} {θ' : ↥d'.G → ℂ}
    (hθ' : θ' ∈ QC d' χ')
    (hpt : ∀ s : ℝ, 0 < s → HasInducedGammaIntegrand ψ j θ θ' s) :
    mGeom ψ d θ = mGeom ψ d' θ' :=
  mGeom_eq_of_mGeomS_eq ψ fun s hs =>
    mGeomS_eq_of_fiber ψ s (gammaClassMap j)
      (torusIntegral_eq_sum_fiber_of_mem_QC ψ j hθ' hs (hpt s hs))

end GGPData

/-! ## 4. Application to `charG d (d.parInd D)` and `charG d' σ'` -/

/-- **Fibre-by-fibre torus-integral identity for an induced character** (the exact hypothesis `hφ`
of `mGeom_charG_parInd_eq_of_fiber` with `φ = gammaClassMap j`): given a Levi factor `σ'` of `D.σ`,
an isometric embedding `j : W̃ → W`, and the pointwise integrand formula for every `s > 0`, the
torus-integral identity holds for every `s > 0` and every class `c` of `Γ(G,H)`. -/
theorem torusIntegral_charG_parInd_eq_sum_fiber (ψ : NontrivialAddChar F) (d : GGPData F)
    {η : CentralCharOn d} {D : d.ParIndData} (hD : d.IsTempIndData η D)
    {d' : GGPData F} {σ' : UnitaryRep ↥d'.G} (hσ' : IsTempered σ')
    (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ')
    (j : d'.QW →qᵢ d.QW)
    (hpt : ∀ s : ℝ, 0 < s →
      HasInducedGammaIntegrand ψ j (charG d (d.parInd D)) (charG d' σ') s) :
    ∀ s : ℝ, 0 < s → ∀ c : GammaClass d,
      ((weylCard d c : ℂ))⁻¹ * torusIntegral ψ d (charG d (d.parInd D)) (Quot.out c).val s =
        ∑' c' : {c' : GammaClass d' // GGPData.gammaClassMap j c' = c},
          ((weylCard d' c'.val : ℂ))⁻¹ * torusIntegral ψ d' (charG d' σ') (Quot.out c'.val).val s :=
  fun s hs c =>
    GGPData.torusIntegral_eq_sum_fiber_of_mem_QC ψ j
      (charG_mem_QC d' (centralCharOf_spec d' σ' hσ'
        (GGPData.IsLeviFactor.isTrivialOn_AGH d hD hf)))
      hs (hpt s hs) c

/-- **`m_geom` of an induced character from the pointwise integrand formula** (Thesis
Prop. 7.4.1(i), Lemma 7.3.1): in the form of `mGeom_charG_parInd_eq`, assuming only the pointwise
integrand identity `HasInducedGammaIntegrand ψ j (charG d (d.parInd D)) (charG d' σ') s` for every
`s > 0`.

Non-archimedean with real counterpart: the same reduction holds over `ℝ` (Beuzart-Plessis,
Astérisque 418, §11.3, Lemma 11.3.1). -/
theorem mGeom_charG_parInd_eq_of_pointwise (ψ : NontrivialAddChar F) (d : GGPData F)
    {η : CentralCharOn d} {D : d.ParIndData} (hD : d.IsTempIndData η D)
    {d' : GGPData F} {σ' : UnitaryRep ↥d'.G} (hσ' : IsTempered σ')
    (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ')
    (j : d'.QW →qᵢ d.QW)
    (hpt : ∀ s : ℝ, 0 < s →
      HasInducedGammaIntegrand ψ j (charG d (d.parInd D)) (charG d' σ') s) :
    mGeom ψ d (charG d (d.parInd D)) = mGeom ψ d' (charG d' σ') :=
  GGPData.mGeom_eq_of_hasInducedGammaIntegrand ψ j
    (charG_mem_QC d' (centralCharOf_spec d' σ' hσ'
      (GGPData.IsLeviFactor.isTrivialOn_AGH d hD hf)))
    hpt

end GSpinGGP
