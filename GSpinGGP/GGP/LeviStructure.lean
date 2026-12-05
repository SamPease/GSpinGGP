/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.WtSpan
import GSpinGGP.GGP.Descent
import GSpinGGP.Foundations.Misc
import GSpinGGP.Literature.GSpin

/-!
# The Levi quotient as `C · GSpin(W̃)`

Ingredients for the decomposition of the Levi `M = P/U` of a flag stabilizer as `C · ι(G̃(F))`, with `C`
commuting with the image `ι(G̃(F))` of the `GSpin` factor (Thesis §9.3; the abstract isomorphism
`M ≅ ∏ GL × GSpin` is M. Asgari, *Local L-functions for split spinor groups*, Canad. J. Math. 54
(2002), 673–693, §2).

## Main results

* `exists_flagSplitting_wtSpan_zero`: a flag splitting with a prescribed weight-zero space.
* `exists_mul_map_mul_of_mem_flagStab`: every element of a flag stabilizer is `c · GSpin.map j h · u`
  with `c` acting trivially on the image of `j` and `u` unipotent.
* `GGPData.IsLeviEmbedding.exists_commute_mul`: for a Levi embedding `ι`, every element of `M = P/U`
  is `c · ι(g)` with `c` commuting with `ι(G̃(F))`.
-/

namespace GSpinGGP

open CliffordAlgebra

section Splitting

universe u

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V}

open Module

/-- **A flag splitting with prescribed weight-zero space**: for a nondegenerate subspace `Wt`
orthogonal to the top `Z` of the flag, of dimension `dim V − 2 dim Z`, there is a splitting `(b, wt)`
of the flag whose weight-zero span is `Wt`: the splitting of `exists_flagSplitting_of_orth` has
`Wt` inside its weight-zero span, and the dimensions agree. -/
theorem exists_flagSplitting_wtSpan_zero (hQ : IsNondeg Q) (F : IsotropicFlag Q)
    (Wt : Submodule K V) (horth : ∀ w ∈ Wt, ∀ z ∈ F.top, bform Q w z = 0)
    (hnd : ∀ w ∈ Wt, (∀ w' ∈ Wt, bform Q w w' = 0) → w = 0)
    (hdim : finrank K Wt + 2 * finrank K F.top = finrank K V) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (b : Basis ι K V) (wt : ι → ℤ),
      IsFlagSplitting F b wt ∧ wtSpan b wt 0 = Wt := by
  obtain ⟨ι, hι, hd, b, wt, hs, hW, hcard⟩ := exists_flagSplitting_of_orth hQ F Wt horth hnd
  refine ⟨ι, hι, hd, b, wt, hs, ?_⟩
  have hle : Wt ≤ wtSpan b wt 0 := fun w hw => isHomog_iff_mem_wtSpan.1 (hW w hw)
  have hfin : finrank K (wtSpan b wt 0) = Fintype.card {i // wt i = 0} := by
    have e : wtSpan b wt 0 = Submodule.span K (Set.range fun i : {i // wt i = 0} => b i) := by
      rw [wtSpan]
      congr 1
      ext x
      simp
    rw [e]
    exact finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

end Splitting

section OneFactor

open Module

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
variable {Q : QuadraticForm K V} {Q' : QuadraticForm K V'}

omit [FiniteDimensional K V] [FiniteDimensional K V'] in
/-- An isometric embedding of a nondegenerate quadratic space is injective (any field with `2`
invertible). -/
theorem injective_of_isNondeg (j : Q' →qᵢ Q) (hQ' : IsNondeg Q') : Function.Injective j := by
  intro x y hxy
  rw [← sub_eq_zero]
  apply hQ'.1
  intro z
  rw [← bform_isometry j, map_sub, hxy, sub_self]; simp

omit [FiniteDimensional K V] in
/-- `GSpin.map` along an isometric embedding of a nondegenerate space is injective (any field with
`2` invertible): `C(j)` is injective. -/
theorem GSpin.map_injective (j : Q' →qᵢ Q) (hQ' : IsNondeg Q') :
    Function.Injective (GSpin.map j hQ') := fun _ _ hab =>
  Subtype.ext (Units.ext (map_injective_of_injective j (injective_of_isNondeg j hQ')
    (congrArg (fun g : GSpin Q => ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) hab)))

omit [FiniteDimensional K V] in
/-- **Transporting a block of `P(g)` along `j`.**  If `P(g)` preserves `j(V')` and its block there
has determinant one, then `P(g) ∘ j = P(GSpin.map j h) ∘ j` for some `h ∈ GSpin(Q')`: the block,
transported by `j`, is an isometry of determinant one of `V'`, hence `P(h)`
(`gspin_specP_surjective_SO`). -/
theorem exists_specP_map_eq_of_mapsTo_range (hQ' : IsNondeg Q') (j : Q' →qᵢ Q) (g : GSpin Q)
    (hgW : ∀ v ∈ LinearMap.range j.toLinearMap,
      (specP Q g : V →ₗ[K] V) v ∈ LinearMap.range j.toLinearMap)
    (hdet : LinearMap.det ((specP Q g : V →ₗ[K] V).restrict hgW) = 1) :
    ∃ h : GSpin Q', ∀ y, specP Q (GSpin.map j hQ' h) (j y) = specP Q g (j y) := by
  set A : V →ₗ[K] V := (specP Q g : V →ₗ[K] V) with hA
  have hjinj : Function.Injective j := injective_of_isNondeg j hQ'
  let e : V' ≃ₗ[K] LinearMap.range j.toLinearMap := LinearEquiv.ofInjective j.toLinearMap hjinj
  have he : ∀ x, (e x : V) = j x := fun x => rfl
  let g₀ : V' →ₗ[K] V' := e.symm.toLinearMap ∘ₗ A.restrict hgW ∘ₗ e.toLinearMap
  have hg₀ : ∀ x, j (g₀ x) = A (j x) := fun x => by
    rw [← he]; simp [g₀]; rfl
  have hg₀inj : Function.Injective g₀ := fun x y hxy => by
    apply hjinj
    apply (specP Q g).injective
    change A (j x) = A (j y)
    rw [← hg₀, ← hg₀, hxy]
  let g' : V' ≃ₗ[K] V' := LinearMap.linearEquivOfInjective g₀ hg₀inj rfl
  have hgdet : LinearMap.det (g' : V' →ₗ[K] V') = 1 := by
    change LinearMap.det g₀ = 1
    have := LinearMap.det_conj (A.restrict hgW) e.symm
    rw [← hdet, ← this]
    rfl
  have hgiso : ∀ x, Q' (g' x) = Q' x := fun x => by
    change Q' (g₀ x) = Q' x
    rw [← j.map_app, hg₀, hA, LinearEquiv.coe_coe, specP_isometry, j.map_app]
  obtain ⟨h, hh⟩ := gspin_specP_surjective_SO Q' hQ' g' hgiso hgdet
  refine ⟨h, fun y => ?_⟩
  rw [specP_map_apply, hh]
  exact hg₀ y

omit [FiniteDimensional K V] [FiniteDimensional K V'] in
/-- A flag splitting whose weight-zero space is the image of an isometric embedding `j` of a
nondegenerate space orthogonal to the top of the flag, of complementary dimension
(`exists_flagSplitting_wtSpan_zero`). -/
theorem exists_flagSplitting_wtSpan_zero_range {V : Type u} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : IsNondeg Q)
    (hQ' : IsNondeg Q') (F : IsotropicFlag Q) (j : Q' →qᵢ Q)
    (horth : ∀ x, ∀ z ∈ F.top, QuadraticMap.polar Q (j x) z = 0)
    (hdim : finrank K V' + 2 * finrank K F.top = finrank K V) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (b : Basis ι K V) (wt : ι → ℤ),
      IsFlagSplitting F b wt ∧ wtSpan b wt 0 = LinearMap.range j.toLinearMap := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero' K
  have hQ'n : ∀ x, (∀ y, bform Q' x y = 0) → x = 0 := fun x hx => hQ'.1 x hx
  refine exists_flagSplitting_wtSpan_zero hQ F _ ?_ ?_ ?_
  · rintro _ ⟨x, rfl⟩ z hz
    have := horth x z hz
    rw [polar_eq_two_mul_bform] at this
    exact (mul_eq_zero.1 this).resolve_left h2
  · rintro _ ⟨x, rfl⟩ hx
    have : x = 0 := hQ'n x fun y => by
      rw [← bform_isometry j]; exact hx _ ⟨y, rfl⟩
    simp [this]
  · rw [LinearMap.finrank_range_of_inj (injective_of_isNondeg j hQ')]; exact hdim

/-- **The weight-zero block of an element of a flag Levi subgroup comes from `GSpin(Q')`.**  If the
weight-zero space of a flag splitting is the image of an isometric embedding `j` of a nondegenerate
space, then for `m ∈ flagLevi b wt` the restriction of `P(m)` to `im j` is, transported by `j`,
`P(h)` for some `h ∈ GSpin(Q')`: `P(m)` preserves `im j`, its block there has determinant one
(`det_wtBlock_zero_eq_one`), and `exists_specP_map_eq_of_mapsTo_range` applies. -/
theorem exists_specP_map_eq_of_mem_flagLevi (hQ : IsNondeg Q) (hQ' : IsNondeg Q')
    {F : IsotropicFlag Q} {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (hs : IsFlagSplitting F b wt) (j : Q' →qᵢ Q)
    (hW0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap) {m : GSpin Q}
    (hm : m ∈ flagLevi (Q := Q) b wt) :
    ∃ h : GSpin Q', ∀ y, specP Q (GSpin.map j hQ' h) (j y) = specP Q m (j y) := by
  classical
  set A : V →ₗ[K] V := (specP Q m : V →ₗ[K] V) with hA
  set Wt := LinearMap.range j.toLinearMap with hWt
  have hmemW : ∀ {v}, v ∈ Wt ↔ wtProj b wt 0 v = v := fun {v} => by
    rw [← hW0, ← isHomog_iff_mem_wtSpan, isHomog_iff_wtProj]
  have hAW : ∀ v ∈ Wt, A v ∈ Wt := fun v hv => by
    rw [hmemW] at hv ⊢
    have := congr($(hm 0) v)
    simp only [LinearMap.comp_apply] at this
    rw [← this, hv]
  -- `det (A|_{W̃}) = 1`
  have hdetW : LinearMap.det (A.restrict hAW) = 1 := by
    set M := wtBlock b wt 0 A with hMd
    have hMdef : ∀ v, M v = wtProj b wt 0 (A v) + (v - wtProj b wt 0 v) := fun v => rfl
    let pr : V →ₗ[K] Wt := (wtProj b wt 0).codRestrict Wt fun v => by
      rw [hmemW]; exact congr($(wtProj_comp_self (b := b) (wt := wt) 0) v)
    have hcompl : IsCompl Wt (LinearMap.ker pr) :=
      LinearMap.isCompl_of_proj (f := pr) fun x => Subtype.ext (hmemW.1 x.2)
    have hMW : ∀ v ∈ Wt, M v ∈ Wt := fun v hv => by
      have hv' := hmemW.1 hv
      rw [hMdef, hv', sub_self, add_zero]
      exact hmemW.2 (by rw [← LinearMap.comp_apply, wtProj_comp_self (b := b) (wt := wt)])
    have hMR : ∀ v ∈ LinearMap.ker pr, M v ∈ LinearMap.ker pr := fun v hv => by
      have hv' : wtProj b wt 0 v = 0 := congrArg Subtype.val hv
      have hAv : wtProj b wt 0 (A v) = 0 := by
        have := congr($(hm 0) v)
        simp only [LinearMap.comp_apply] at this
        rw [← hA] at this
        rw [← this, hv', map_zero]
      have : M v = v := by rw [hMdef, hAv, hv', zero_add, sub_zero]
      rw [this]; exact hv
    have h1 := det_eq_det_restrict_mul_det_restrict hcompl hMW hMR
    have hRid : M.restrict hMR = LinearMap.id := by
      ext ⟨v, hv⟩
      have hv' : wtProj b wt 0 v = 0 := congrArg Subtype.val hv
      have hAv : wtProj b wt 0 (A v) = 0 := by
        have := congr($(hm 0) v)
        simp only [LinearMap.comp_apply] at this
        rw [← hA] at this
        rw [← this, hv', map_zero]
      change M v = v
      rw [hMdef, hAv, hv', zero_add, sub_zero]
    have hWeq : M.restrict hMW = A.restrict hAW := by
      ext ⟨v, hv⟩
      have hv' := hmemW.1 hv
      change M v = A v
      rw [hMdef, hv', sub_self, add_zero]
      exact hmemW.1 (hAW v hv)
    rw [hRid, LinearMap.det_id, mul_one, hWeq, det_wtBlock_zero_eq_one hQ hs hm] at h1
    exact h1.symm
  exact exists_specP_map_eq_of_mapsTo_range hQ' j m hAW hdetW

/-- **One factor of the Levi decomposition.**  Let `j : Q' → Q` be an isometric embedding whose
image `W̃` is orthogonal to the top `Z` of the flag and has dimension `dim V − 2 dim Z`.  Every `p` in
the flag stabilizer is `c · GSpin.map j h · u` with `c` in the stabilizer acting trivially on `W̃`,
`h ∈ GSpin(Q')` and `u` in the unipotent radical.  Proof: take a splitting with weight-zero space
`W̃` (`exists_flagSplitting_wtSpan_zero`) and the Levi decomposition `p = m u`; the block of `P(m)` on
`W̃` has determinant one (`det_wtBlock_zero_eq_one`), so, transported by `j`, it is `P(h)` for some
`h ∈ GSpin(Q')` (`gspin_specP_surjective_SO`); put `c = m · GSpin.map j h⁻¹`. -/
theorem exists_mul_map_mul_of_mem_flagStab (hQ : IsNondeg Q) (hQ' : IsNondeg Q')
    (F : IsotropicFlag Q) (j : Q' →qᵢ Q)
    (horth : ∀ x, ∀ z ∈ F.top, QuadraticMap.polar Q (j x) z = 0)
    (hdim : finrank K V' + 2 * finrank K F.top = finrank K V) {p : GSpin Q}
    (hp : p ∈ flagStab F) :
    ∃ c ∈ flagStab F, ∃ h : GSpin Q', ∃ u ∈ flagUnip F,
      p = c * GSpin.map j hQ' h * u ∧ ∀ w, specP Q c (j w) = j w := by
  classical
  obtain ⟨ι, _, _, b, wt, hs, hW0⟩ :=
    exists_flagSplitting_wtSpan_zero_range hQ hQ' F j horth hdim
  obtain ⟨m, hm, u, hu, rfl⟩ := hs.exists_mem_flagLevi_mul hQ hp
  obtain ⟨h, hmapj⟩ := exists_specP_map_eq_of_mem_flagLevi hQ hQ' hs j hW0 hm
  refine ⟨m * (GSpin.map j hQ' h)⁻¹, (flagStab F).mul_mem (hs.flagLevi_le_flagStab hm)
    ((flagStab F).inv_mem (GSpin.map_mem_flagStab j hQ' F horth h)), h, u, hu, by group, ?_⟩
  intro w
  rw [specP_mul_apply, ← map_inv, specP_map_apply, ← hmapj, specP_map_apply, ← specP_mul_apply,
    mul_inv_cancel, map_one]
  rfl

end OneFactor

section Levi

open Module

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- **Both factors**: an element `p` of `P = P_{F_W} × P_{F_V}` is, modulo `U`, `c · q` with
`q = (GSpin.map jW hW, GSpin.map jV hV)` and `c ∈ P` commuting with every
`(GSpin.map jW aW, GSpin.map jV aV)` (`exists_mul_map_mul_of_mem_flagStab` on each factor). -/
theorem exists_pair_decomp {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {XW XV : Type} [AddCommGroup XW] [Module F XW] [FiniteDimensional F XW]
    [AddCommGroup XV] [Module F XV] [FiniteDimensional F XV]
    {QXW : QuadraticForm F XW} {QXV : QuadraticForm F XV} (hXW : IsNondeg QXW) (hXV : IsNondeg QXV)
    (jW : QXW →qᵢ d.QW) (jV : QXV →qᵢ d.QV)
    (hjW : ∀ x, ∀ z ∈ FW.top, QuadraticMap.polar d.QW (jW x) z = 0)
    (hjV : ∀ y, ∀ z ∈ FV.top, QuadraticMap.polar d.QV (jV y) z = 0)
    (hdW : finrank F XW + 2 * finrank F FW.top = d.m)
    (hdV : finrank F XV + 2 * finrank F FV.top = d.m + 2 * d.r + 1)
    (p : ↥(d.whittB FW FV)) :
    ∃ (c : ↥(d.whittB FW FV)) (hW : GSpin QXW) (hV : GSpin QXV) (q : ↥(d.whittB FW FV)),
      (q : ↥d.G) = d.pair (GSpin.map jW hXW hW, GSpin.map jV hXV hV) ∧
      (QuotientGroup.mk p : d.LeviQuot FW FV) = QuotientGroup.mk c * QuotientGroup.mk q ∧
      ∀ (aW : GSpin QXW) (aV : GSpin QXV),
        Commute (c : ↥d.G) (d.pair (GSpin.map jW hXW aW, GSpin.map jV hXV aV)) := by
  have hp := p.2
  obtain ⟨cW, hcW, hW, uW, huW, hpW, hfixW⟩ := exists_mul_map_mul_of_mem_flagStab d.nondeg hXW FW
    jW hjW (by rw [finrank_fin_fun]; exact hdW) hp.1
  obtain ⟨cV, hcV, hV, uV, huV, hpV, hfixV⟩ := exists_mul_map_mul_of_mem_flagStab d.nondeg_QV hXV FV
    jV hjV (by rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]; omega) hp.2
  have hcmem : d.pair (cW, cV) ∈ d.whittB FW FV := ⟨hcW, hcV⟩
  have hqmem : d.pair (GSpin.map jW hXW hW, GSpin.map jV hXV hV) ∈ d.whittB FW FV :=
    ⟨GSpin.map_mem_flagStab jW hXW FW hjW hW, GSpin.map_mem_flagStab jV hXV FV hjV hV⟩
  have humem : d.pair (uW, uV) ∈ d.whittB FW FV := ⟨huW.1, huV.1⟩
  refine ⟨⟨_, hcmem⟩, hW, hV, ⟨_, hqmem⟩, rfl, ?_, fun aW aV => ?_⟩
  · have hpu : p = ⟨_, hcmem⟩ * ⟨_, hqmem⟩ * ⟨_, humem⟩ := by
      apply Subtype.ext
      change (p : ↥d.G) = d.pair (cW, cV) * d.pair (_, _) * d.pair (uW, uV)
      rw [← map_mul, ← map_mul, ← d.pair_fst_snd p]
      congr 1
      exact Prod.ext hpW hpV
    have hu1 : (QuotientGroup.mk (⟨_, humem⟩ : ↥(d.whittB FW FV)) : d.LeviQuot FW FV) = 1 := by
      rw [QuotientGroup.eq_one_iff]
      exact ⟨huW, huV⟩
    rw [hpu, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hu1, mul_one]
  · have hW' := GSpin.commute_map_of_specP_eq jW hXW hfixW aW
    have hV' := GSpin.commute_map_of_specP_eq jV hXV hfixV aV
    change d.pair (cW, cV) * _ = _ * d.pair (cW, cV)
    rw [← map_mul, ← map_mul]
    congr 1
    exact Prod.ext hW'.eq hV'.eq

/-- **The Levi quotient is `C · ι(G̃(F))`** (the input `hstr` of `exists_leviFactor_of_commute_mul`):
every `m ∈ M = P/U` is `c · ι(g)` with `c` commuting with `ι(G̃(F))`.  Both the direct and the
swapped Levi embeddings are covered. -/
theorem IsLeviEmbedding.exists_commute_mul {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot FW FV} (hι : d.IsLeviEmbedding FW FV d' ι)
    (m : d.LeviQuot FW FV) :
    ∃ (c : d.LeviQuot FW FV) (g : ↥d'.G), m = c * ι g ∧ ∀ g', Commute c (ι g') := by
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective m
  have key : ∀ (c q : ↥(d.whittB FW FV)) (g : ↥d'.G), ι g = QuotientGroup.mk q →
      (QuotientGroup.mk p : d.LeviQuot FW FV) = QuotientGroup.mk c * QuotientGroup.mk q →
      (∀ g', ∃ q' : ↥(d.whittB FW FV), ι g' = QuotientGroup.mk q' ∧
        Commute (c : ↥d.G) (q' : ↥d.G)) →
      ∃ (c : d.LeviQuot FW FV) (g : ↥d'.G), QuotientGroup.mk p = c * ι g ∧
        ∀ g', Commute c (ι g') := by
    intro c q g hg hpq hc
    refine ⟨QuotientGroup.mk c, g, by rw [hg, hpq], fun g' => ?_⟩
    obtain ⟨q', hq', hcq'⟩ := hc g'
    rw [hq']
    change QuotientGroup.mk c * QuotientGroup.mk q' = QuotientGroup.mk q' * QuotientGroup.mk c
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1
    exact Subtype.ext hcq'.eq
  have fW : finrank F (Fin d'.m → F) = d'.m := finrank_fin_fun F
  have fV : finrank F d'.V = d'.m + (2 * d'.r + 1) := by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]
  rcases hι with ⟨jW, jV, hjW, hjV, hdW, hdV, hg⟩ | ⟨jW, jV, hjW, hjV, hdW, hdV, hg⟩
  · obtain ⟨c, hW, hV, q, hq, hpq, hcomm⟩ := d.exists_pair_decomp d'.nondeg d'.nondeg_QV jW jV
      hjW hjV (by omega) (by omega) p
    refine key c q (d'.pair (hW, hV)) ?_ hpq fun g' => ?_
    · obtain ⟨p', hp', hι'⟩ := hg (d'.pair (hW, hV))
      rw [hι']
      congr 1
      exact Subtype.ext (hp'.trans hq.symm)
    · obtain ⟨p', hp', hι'⟩ := hg g'
      exact ⟨p', hι', hp' ▸ hcomm _ _⟩
  · obtain ⟨c, hW, hV, q, hq, hpq, hcomm⟩ := d.exists_pair_decomp d'.nondeg_QV d'.nondeg jW jV
      hjW hjV (by omega) (by omega) p
    refine key c q (d'.pair (hV, hW)) ?_ hpq fun g' => ?_
    · obtain ⟨p', hp', hι'⟩ := hg (d'.pair (hV, hW))
      rw [hι']
      congr 1
      exact Subtype.ext (hp'.trans hq.symm)
    · obtain ⟨p', hp', hι'⟩ := hg g'
      exact ⟨p', hι', hp' ▸ hcomm _ _⟩

end GGPData

end Levi

end GSpinGGP
