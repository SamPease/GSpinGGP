/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.OrbitSpecUnique
import GSpinGGP.GGP.Steinberg
import GSpinGGP.Foundations.PAdicSquareClass

/-!
# Finitely many regular nilpotent orbits of `𝔤_x` for `x ∈ Γ(G,H)`

For `x ∈ Γ(G,H)` let `A_W = W'_x` (fixed space of `P(x)` on `W`) and `A_V = V'_x` (on `V`).

* `adV_fst_eq_zero_of_isNilpotent_diag`, `adV_snd_eq_zero_of_isNilpotent_diag`: a nilpotent element
  of `𝔤_x` kills `A_W^⊥`, `A_V^⊥` (its part there lies in the torus `G''_x`, whose elements are
  semisimple, `isSS_of_commute_of_isGammaElt`).
* `finrank_soCent_fixed_fst_eq`, `finrank_soCent_fixed_snd_eq`: a regular nilpotent element of
  `𝔤_x` has minimal centralizer on `A_W` and on `A_V`.
* `exists_conj_of_isRegularNil_diag`: two regular nilpotent elements of `𝔤_x` lying in the same
  `O_ν` on the even factor (when it has dimension `≥ 4`) are `G_x(F)`-conjugate: the factors are
  `SO`-conjugate by isometries fixing `A^⊥` (`exists_isometry_conj_of_finrank_soCent_eq`), and their
  lifts to `GSpin` commute with `x` (`Steinberg.commute_iff`).
* `exists_isInOrbitNu_of_isRegularNil_diag`: on an even factor of dimension `≥ 4` a regular
  nilpotent element lies in some `O_ν`.
* `finite_nilReg_diag_of_isGammaElt`: `Nil_reg(𝔤_x)` is finite (the square classes of `ν` on the
  two factors separate the orbits, and `F^×/F^{×2}` is finite).
-/

noncomputable section

open Module CliffordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## General lemmas on fixed spaces -/

section Fixed

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **A regular nilpotent of an even factor lies in some `O_ν`**: for `W = U ⊥ U^⊥` with
`dim U ≥ 4` even and a nilpotent skew `N` preserving `U` with minimal centralizer on `U`,
`IsInOrbitNu Q U ν N` for `ν = q(e)`, `e` from `exists_orbitNu_data` (applied on `U`; `N|_U` has
`N^{dim U − 2} ≠ 0` by `pow_ne_zero_of_finrank_soCent_eq`). -/
theorem exists_isInOrbitNu_of_finrank_soCent_eq {W : Type*} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {Q : QuadraticForm F W} {U : Submodule F W}
    (hc : IsCompl U ((bform Q).orthogonal U)) {N : Module.End F W}
    (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w)) (hn : IsNilpotent N)
    (hNU : ∀ u ∈ U, N u ∈ U)
    (hd : finrank F ↥(soCent (Q.comp U.subtype) (N.restrict hNU)) = finrank F U / 2)
    (he : Even (finrank F U)) (h4 : 4 ≤ finrank F U) :
    ∃ ν : F, ν ≠ 0 ∧ IsInOrbitNu Q U ν N := by
  classical
  have hQU := isNondeg_comp_subtype_of_isCompl hc
  set M := N.restrict hNU
  have hMs := skew_restrict hN hNU
  have hMn : IsNilpotent M := Module.End.isNilpotent.restrict hNU hn
  obtain ⟨k, hk⟩ : ∃ k, finrank F U = 2 * k + 2 := by
    obtain ⟨j, hj⟩ := he; exact ⟨j - 1, by omega⟩
  have hp : M ^ (2 * k) ≠ 0 := by
    have := (pow_ne_zero_of_finrank_soCent_eq hQU hMs hMn hd (by omega)).2 he
    rwa [hk, show 2 * k + 2 - 2 = 2 * k by omega] at this
  obtain ⟨d₀, U₁, e, L, hQd, hd₀o, hsup, hMd, hMU, ⟨u, hu, hpu⟩, hdimU, heU, hQe, hL, hLiso,
    hdimL⟩ := exists_orbitNu_data hQU hMs hMn hk hp
  have hpow : ∀ (j : ℕ) (y : U), (N ^ j) (y : W) = ((M ^ j) y : W) := fun j y => by
    rw [Module.End.pow_restrict, LinearMap.restrict_apply]
  set U₁' := U₁.map U.subtype
  have hdimU' : finrank F U₁' = 2 * k + 1 := by
    rw [Submodule.finrank_map_subtype_eq, hdimU]
  set S := U₁' ⊓ (bform Q).orthogonal (Submodule.span F {(e : W)})
  have hLS : L.map U.subtype ≤ S := by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨⟨l, (hL l hl).1, rfl⟩, fun n hn' => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hn'
    change bform Q (c • (e : W)) (l : W) = 0
    rw [map_smul, LinearMap.smul_apply, ← bform_comp_subtype, (hL l hl).2, smul_zero]
  have hwitt : k ≤ wittIndex (Q.comp S.subtype) := by
    have hiso : IsTotallyIsotropic (Q.comp S.subtype) ((L.map U.subtype).comap S.subtype) := by
      intro y hy
      obtain ⟨l, hl, hly⟩ := hy
      change Q (y : W) = 0
      rw [show (y : W) = l from hly.symm]
      exact hLiso l hl
    have h := QuadClassify.le_wittIndex hiso
    rwa [(Submodule.comapSubtypeEquivOfLe hLS).finrank_eq, Submodule.finrank_map_subtype_eq,
      hdimL] at h
  refine ⟨Q e, hQe, d₀, U₁', d₀.2, hQd, Submodule.map_subtype_le _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    change bform Q (d₀ : W) (y : W) = 0
    rw [← bform_comp_subtype]; exact hd₀o y hy
  · have := congrArg (Submodule.map U.subtype) hsup
    rwa [Submodule.map_sup, Submodule.map_span, Set.image_singleton, Submodule.map_subtype_top]
      at this
  · rw [show N (d₀ : W) = (M d₀ : W) from rfl, hMd, ZeroMemClass.coe_zero]
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨M y, hMU y hy, rfl⟩
  · refine ⟨u, ⟨u, hu, rfl⟩, ?_⟩
    rw [hdimU', show 2 * k + 1 - 1 = 2 * k by omega, hpow]
    exact fun h => hpu (Subtype.ext h)
  · refine ⟨e, ⟨e, heU, rfl⟩, rfl, ?_⟩
    show finrank F S ≤ 2 * wittIndex (Q.comp S.subtype) + 1
    calc finrank F S ≤ finrank F U₁' := Submodule.finrank_mono inf_le_left
      _ ≤ 2 * wittIndex (Q.comp S.subtype) + 1 := by omega

/-- `P(y)` preserves its fixed space and the orthogonal of it. -/
theorem mapsTo_specP_fixedSub {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Q : QuadraticForm F V} (hQ : IsNondeg Q) (y : GSpin Q) :
    Set.MapsTo (specP Q y : Module.End F V) (fixedSub y) (fixedSub y) ∧
      Set.MapsTo (specP Q y : Module.End F V) ((bform Q).orthogonal (fixedSub y))
        ((bform Q).orthogonal (fixedSub y)) := by
  have h1 : Set.MapsTo (specP Q y : Module.End F V) (fixedSub y) (fixedSub y) := fun v hv => by
    have hv' : specP Q y v = v := by
      simpa [fixedSub, sub_eq_zero] using hv
    change specP Q y v ∈ fixedSub y
    rwa [hv']
  exact ⟨h1, mapsTo_orthogonal_of_isometry hQ (Steinberg.isOrthogonal_specP y) h1⟩

/-- **A minimizer of `dim gspin(V)_{y,·}` has minimal centralizer on the fixed space**: the step
of `isQuasiSplitQF_fixedSub_of_forall_finrank_le` before quasi-splitness. -/
theorem finrank_soCent_fixed_eq_of_forall_le {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} (hQ : IsNondeg Q) (y : GSpin Q)
    (hc : IsCompl (fixedSub y) ((bform Q).orthogonal (fixedSub y))) {X : CliffordAlgebra Q}
    (hXm : X ∈ lieCentralizer (gspin Q) ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
    (hmin : ∀ Y ∈ lieCentralizer (gspin Q) ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q),
      finrank F (lieCentralizer (lieCentralizer (gspin Q) ((y : (CliffordAlgebra Q)ˣ) :
        CliffordAlgebra Q)) X) ≤
      finrank F (lieCentralizer (lieCentralizer (gspin Q) ((y : (CliffordAlgebra Q)ˣ) :
        CliffordAlgebra Q)) Y))
    (h : ∀ a ∈ fixedSub y, adV Q X a ∈ fixedSub y) :
    finrank F (soCent (Q.comp (fixedSub y).subtype) ((adV Q X).restrict h)) =
      finrank F (fixedSub y) / 2 := by
  obtain ⟨h', e0⟩ := finrank_lieCentralizer_fixed hQ y hc hXm
  have hXg := (mem_lieCentralizer.mp hXm).1
  have hQA := isNondeg_comp_subtype_of_isCompl hc
  have hskew : ∀ u w, bform (Q.comp (fixedSub y).subtype) ((adV Q X).restrict h u) w =
      -bform (Q.comp (fixedSub y).subtype) u ((adV Q X).restrict h w) := fun u w => by
    simp only [bform_comp_subtype, LinearMap.coe_restrict_apply]
    exact bform_adV hXg _ _
  have hle : ∀ M : Module.End F (fixedSub y), (∀ u w, bform (Q.comp (fixedSub y).subtype) (M u) w =
      -bform (Q.comp (fixedSub y).subtype) u (M w)) →
      finrank F (soCent (Q.comp (fixedSub y).subtype) ((adV Q X).restrict h)) ≤
        finrank F (soCent (Q.comp (fixedSub y).subtype) M) := fun M hM => by
    obtain ⟨Y, hYm, e⟩ := exists_lieCentralizer_fixed_swap hQ y hc hXm h hM
    have := hmin Y hYm
    omega
  obtain ⟨M, hM, hMle⟩ := exists_skew_finrank_soCent_le _ (Q.comp (fixedSub y).subtype) rfl hQA
  have h1 := hle M (mem_soCent.1 hM).1
  have h2 := le_finrank_soCent hQA hskew
  omega

/-- **A lift of an isometry of determinant `1` fixing `(W'_y)^⊥` pointwise commutes with `y`**, `y`
semisimple: `P(γ)` commutes with `P(y)`, and its determinants on `W'_y` and on the `(−1)`-eigenspace
(which lies in `(W'_y)^⊥`) are `1` (`Steinberg.commute_iff`). -/
theorem commute_of_specP_fix_orthogonal {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} (hQ : IsNondeg Q) (y : GSpin Q)
    (hy : IsSS F ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
    (hc : IsCompl (fixedSub y) ((bform Q).orthogonal (fixedSub y))) (g : Q.IsometryEquiv Q)
    (hg1 : LinearMap.det (g.toLinearEquiv : V →ₗ[F] V) = 1)
    (hgB : ∀ b ∈ (bform Q).orthogonal (fixedSub y), g b = b) (γ : GSpin Q)
    (hγ : specP Q γ = g.toLinearEquiv) :
    Commute ((γ : (CliffordAlgebra Q)ˣ)) ((y : (CliffordAlgebra Q)ˣ)) := by
  have hγv : ∀ v, specP Q γ v = g v := fun v => by rw [hγ]; rfl
  have hfix : ∀ v ∈ fixedSub y, specP Q y v = v := fun v hv => by
    simpa [fixedSub, sub_eq_zero] using hv
  have hgA : ∀ v ∈ fixedSub y, (specP Q γ : V →ₗ[F] V) v ∈ fixedSub y := fun v hv => by
    rw [hγ]; exact isometry_mem_of_fix_orthogonal hQ hc g hgB hv
  have hPB := (mapsTo_specP_fixedSub hQ y).2
  have hnegB : ∀ v ∈ negFixedSub y, v ∈ (bform Q).orthogonal (fixedSub y) := fun v hv u hu => by
    have h := Steinberg.polar_eq_zero_of_mem_eigenspace (x := y)
      (by rw [← Steinberg.fixedSub_eq_eigenspace]; exact hu)
      (by rw [← Steinberg.negFixedSub_eq_eigenspace]; exact hv)
    rw [polar_eq_two_mul_bform] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have hcomm : Commute (specP Q γ) (specP Q y) := by
    refine LinearEquiv.ext fun v => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := v))
    change specP Q γ (specP Q y (a + b)) = specP Q y (specP Q γ (a + b))
    rw [map_add, map_add, map_add, map_add, hfix a ha]
    have hga : g a ∈ fixedSub y := by have := hgA a ha; rwa [LinearEquiv.coe_coe, hγv] at this
    simp only [hγv]
    rw [hgB (specP Q y b) (hPB hb), hgB b hb, hfix (g a) hga]
  have hNeg : ∀ v ∈ negFixedSub y, (specP Q γ : V →ₗ[F] V) v ∈ negFixedSub y := fun v hv => by
    rw [hγ]; change g v ∈ _; rwa [hgB v (hnegB v hv)]
  refine (Steinberg.commute_iff hQ y hy γ).2 ⟨hcomm, ⟨hgA, ?_⟩, ⟨hNeg, ?_⟩⟩
  · have hBm : ∀ v ∈ (bform Q).orthogonal (fixedSub y),
        (specP Q γ : V →ₗ[F] V) v ∈ (bform Q).orthogonal (fixedSub y) := fun v hv => by
      rw [hγ]; change g v ∈ _; rwa [hgB v hv]
    have hd := det_eq_det_restrict_mul_det_restrict hc hgA hBm
    have hid : (specP Q γ : V →ₗ[F] V).restrict hBm = LinearMap.id :=
      LinearMap.ext fun v => Subtype.ext (by
        change specP Q γ (v : V) = v; rw [hγv]; exact hgB v v.2)
    rw [hid, LinearMap.det_id, mul_one] at hd
    rw [← hd, congrArg (fun e : V ≃ₗ[F] V => (e : V →ₗ[F] V)) hγ]
    exact hg1
  · have hid : (specP Q γ : V →ₗ[F] V).restrict hNeg = LinearMap.id :=
      LinearMap.ext fun v => Subtype.ext (by
        change specP Q γ (v : V) = v; rw [hγv]; exact hgB v (hnegB v v.2))
    rw [hid, LinearMap.det_id]

end Fixed

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-! ## Nilpotent elements of `𝔤_x` vanish on the moved part -/

theorem isCompl_fixedSub_W {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    IsCompl (fixedSub x) ((bform d.QW).orthogonal (fixedSub x)) :=
  isCompl_fixedSub_orthogonal d.nondeg x (fixedSub_inf_movedSub_of_isSS x hx.1)

theorem isCompl_fixedSub_V {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    IsCompl (fixedSub (d.incl x)) ((bform d.QV).orthogonal (fixedSub (d.incl x))) :=
  isCompl_fixedSub_orthogonal d.nondeg_QV (d.incl x)
    (fixedSub_inf_movedSub_incl d x (fixedSub_inf_movedSub_of_isSS x hx.1))

/-- A nilpotent `Y ∈ gspin(W)_x` kills `W''_x = (W'_x)^⊥`, `x ∈ Γ(G,H)`. -/
theorem adV_fst_eq_zero_of_isNilpotent_diag {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {Y : CliffordAlgebra d.QW}
    (hY : Y ∈ lieCentralizer (gspin d.QW) ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hYn : IsNilpotent Y) :
    ∀ b ∈ (bform d.QW).orthogonal (fixedSub x), adV d.QW Y b = 0 := by
  have hc := d.isCompl_fixedSub_W hx
  obtain ⟨hYg, hYc⟩ := mem_lieCentralizer.mp hY
  obtain ⟨hA, -⟩ := finrank_lieCentralizer_fixed d.nondeg x hc hY
  obtain ⟨hPA, hPB⟩ := mapsTo_specP_fixedSub d.nondeg x
  exact apply_eq_zero_of_mem_orthogonal_of_killPart hc hPA hPB (bform_adV hYg)
    ((commute_iff_adV d.nondeg x hYg).mp hYc).symm hA (isNilpotent_adV hYg hYn)
    fun M hMs hMX hMn hMA => d.eq_zero_of_isNilpotent_of_commute_specP hx hMs hMn hMX.symm hMA

/-- A nilpotent `Y ∈ gspin(V)_x` kills `(V'_x)^⊥ = W''_x`, `x ∈ Γ(G,H)` (through the `W`-part). -/
theorem adV_snd_eq_zero_of_isNilpotent_diag {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {Y : CliffordAlgebra d.QV}
    (hY : Y ∈ lieCentralizer (gspin d.QV) ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV))
    (hYn : IsNilpotent Y) :
    ∀ b ∈ (bform d.QV).orthogonal (fixedSub (d.incl x)), adV d.QV Y b = 0 := by
  have hc := d.isCompl_fixedSub_V hx
  obtain ⟨hYg, hYc⟩ := mem_lieCentralizer.mp hY
  obtain ⟨hA, -⟩ := finrank_lieCentralizer_fixed d.nondeg_QV (d.incl x) hc hY
  obtain ⟨hPA, hPB⟩ := mapsTo_specP_fixedSub d.nondeg_QV (d.incl x)
  refine apply_eq_zero_of_mem_orthogonal_of_killPart hc hPA hPB (bform_adV hYg)
    ((commute_iff_adV d.nondeg_QV (d.incl x) hYg).mp hYc).symm hA (isNilpotent_adV hYg hYn)
    fun M hMs hMX hMn hMA => ?_
  have hMz : ∀ z : d.Z, M (0, z) = 0 := fun z =>
    hMA _ ((d.mem_fixedSub_incl_iff x 0 z).mpr (zero_mem _))
  have hcomm : (specP d.QW x : Module.End F (Fin d.m → F)) * d.wPart M =
      d.wPart M * (specP d.QW x : Module.End F (Fin d.m → F)) := by
    refine LinearMap.ext fun w => ?_
    have := congrArg (fun T : Module.End F d.V => (T (w, 0)).1) hMX
    simp only [mul_apply_eq_comp, d.specP_incl_eq_prodMap, LinearMap.prodMap_apply,
      LinearMap.id_apply] at this
    have e : (M (w, 0)) = ((M (w, 0)).1, 0) := d.apply_eq_of_skew hMs hMz (w, 0)
    rw [e] at this
    exact this.symm
  refine d.eq_zero_of_wPart_eq_zero hMs hMz (d.eq_zero_of_isNilpotent_of_commute_specP hx
    (d.wPart_skew hMs hMz) (d.isNilpotent_wPart hMs hMz hMn) hcomm fun a ha => ?_)
  change (M (a, 0)).1 = 0
  rw [hMA (a, 0) ((d.mem_fixedSub_incl_iff x a 0).mpr ha), Prod.fst_zero]

/-! ## Regular nilpotent elements of `𝔤_x` are regular on each fixed space -/

/-- The components of a regular nilpotent element of `𝔤_x`: nilpotent, in `gspin(W)_x` and
`gspin(V)_x`, each minimizing the centralizer dimension of its factor. -/
theorem isRegularNil_diag_factors (x : ↥(GSpin d.QW)) {Y : d.ambient}
    (hY : IsRegularNil (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)) Y) :
    Y.1 ∈ lieCentralizer (gspin d.QW) ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
    Y.2 ∈ lieCentralizer (gspin d.QV)
      ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) ∧
    IsNilpotent Y.1 ∧ IsNilpotent Y.2 ∧
    (∀ Z ∈ lieCentralizer (gspin d.QW) ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
      finrank F (lieCentralizer (lieCentralizer (gspin d.QW)
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) Y.1) ≤
      finrank F (lieCentralizer (lieCentralizer (gspin d.QW)
        ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) Z)) ∧
    (∀ Z ∈ lieCentralizer (gspin d.QV)
        ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV),
      finrank F (lieCentralizer (lieCentralizer (gspin d.QV)
        ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) Y.2) ≤
      finrank F (lieCentralizer (lieCentralizer (gspin d.QV)
        ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) Z)) := by
  set dx : d.ambient := (((d.diag x : d.G) : d.ambientˣ) : d.ambient)
  obtain ⟨hXm, hXn, hXr⟩ := hY
  have hdx : dx = (((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
      ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) := rfl
  have hmin : ∀ Z ∈ lieCentralizer d.lie dx, finrank F (lieCentralizer (lieCentralizer d.lie dx) Y) ≤
      finrank F (lieCentralizer (lieCentralizer d.lie dx) Z) := fun Z hZ => by
    rw [hXr]
    exact ciInf_le (OrderBot.bddBelow _) (⟨Z, hZ⟩ : lieCentralizer d.lie dx)
  have hmem : ∀ Z : d.ambient, Z ∈ lieCentralizer d.lie dx ↔
      Z.1 ∈ lieCentralizer (gspin d.QW) ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
      Z.2 ∈ lieCentralizer (gspin d.QV)
        ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) := by
    intro Z
    simp only [mem_lieCentralizer, hdx]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc⟩
      exact ⟨⟨h1, congrArg Prod.fst hc⟩, ⟨h2, congrArg Prod.snd hc⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      exact ⟨⟨h1, h2⟩, Prod.ext h3 h4⟩
  obtain ⟨hX1, hX2⟩ := (hmem Y).1 hXm
  refine ⟨hX1, hX2, hXn.map (RingHom.fst _ _), hXn.map (RingHom.snd _ _), fun Z hZ => ?_,
    fun Z hZ => ?_⟩
  · have := hmin (Z, Y.2) ((hmem _).2 ⟨hZ, hX2⟩)
    rw [finrank_lieCentralizer_lieCentralizer_lie, finrank_lieCentralizer_lieCentralizer_lie] at this
    exact Nat.le_of_add_le_add_right this
  · have := hmin (Y.1, Z) ((hmem _).2 ⟨hX1, hZ⟩)
    rw [finrank_lieCentralizer_lieCentralizer_lie, finrank_lieCentralizer_lieCentralizer_lie] at this
    exact Nat.le_of_add_le_add_left this

/-! ## Conjugating regular nilpotent elements in `G_x(F)` -/

/-- **Two regular nilpotent elements of `𝔤_x` in the same `O_ν` on the even factors are
`G_x(F)`-conjugate**, `x ∈ Γ(G,H)`. On each of `W'_x`, `V'_x` the restrictions are conjugate by an
isometry of determinant `1` fixing the orthogonal complement
(`exists_isometry_conj_of_finrank_soCent_eq`: one Jordan block on an odd factor, `O_ν` on an even
factor of dimension `≥ 4`, `0` on an even factor of dimension `≤ 2`); off `W'_x`, `V'_x` both
elements vanish (`adV_fst_eq_zero_of_isNilpotent_diag`, `adV_snd_eq_zero_of_isNilpotent_diag`). The
isometries lift to `GSpin` (`gspin_specP_surjective_SO`) commuting with `x`
(`commute_of_specP_fix_orthogonal`). -/
theorem exists_conj_of_isRegularNil_diag {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {Y Y' : d.ambient}
    (hY : IsRegularNil (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)) Y)
    (hY' : IsRegularNil (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)) Y')
    {νW νV : F} (hνW : νW ≠ 0) (hνV : νV ≠ 0)
    (hW : Even (finrank F (fixedSub x)) → 4 ≤ finrank F (fixedSub x) →
      IsInOrbitNu d.QW (fixedSub x) νW (adV d.QW Y.1) ∧
        IsInOrbitNu d.QW (fixedSub x) νW (adV d.QW Y'.1))
    (hV : Even (finrank F (fixedSub (d.incl x))) → 4 ≤ finrank F (fixedSub (d.incl x)) →
      IsInOrbitNu d.QV (fixedSub (d.incl x)) νV (adV d.QV Y.2) ∧
        IsInOrbitNu d.QV (fixedSub (d.incl x)) νV (adV d.QV Y'.2)) :
    ∃ γ ∈ grpCentralizer d.G ((d.diag x : d.G) : d.ambientˣ),
      ((γ : d.ambientˣ) : d.ambient) * Y * ((γ⁻¹ : d.ambientˣ) : d.ambient) = Y' := by
  obtain ⟨hY1, hY2, hn1, hn2, hm1, hm2⟩ := d.isRegularNil_diag_factors x hY
  obtain ⟨hY1', hY2', hn1', hn2', hm1', hm2'⟩ := d.isRegularNil_diag_factors x hY'
  have hcW := d.isCompl_fixedSub_W hx
  have hcV := d.isCompl_fixedSub_V hx
  have hg1 := (mem_lieCentralizer.mp hY1).1
  have hg2 := (mem_lieCentralizer.mp hY2).1
  have hg1' := (mem_lieCentralizer.mp hY1').1
  have hg2' := (mem_lieCentralizer.mp hY2').1
  obtain ⟨hA, -⟩ := finrank_lieCentralizer_fixed d.nondeg x hcW hY1
  obtain ⟨hA', -⟩ := finrank_lieCentralizer_fixed d.nondeg x hcW hY1'
  obtain ⟨hAV, -⟩ := finrank_lieCentralizer_fixed d.nondeg_QV (d.incl x) hcV hY2
  obtain ⟨hAV', -⟩ := finrank_lieCentralizer_fixed d.nondeg_QV (d.incl x) hcV hY2'
  obtain ⟨gW, hgW1, hgWB, hgWU⟩ := exists_isometry_conj_of_finrank_soCent_eq d.nondeg hcW hνW
    (bform_adV hg1) (bform_adV hg1') (isNilpotent_adV hg1 hn1) (isNilpotent_adV hg1' hn1') hA hA'
    (finrank_soCent_fixed_eq_of_forall_le d.nondeg x hcW hY1 hm1 hA)
    (finrank_soCent_fixed_eq_of_forall_le d.nondeg x hcW hY1' hm1' hA') hW
  obtain ⟨gV, hgV1, hgVB, hgVU⟩ := exists_isometry_conj_of_finrank_soCent_eq d.nondeg_QV hcV hνV
    (bform_adV hg2) (bform_adV hg2') (isNilpotent_adV hg2 hn2) (isNilpotent_adV hg2' hn2') hAV
    hAV' (finrank_soCent_fixed_eq_of_forall_le d.nondeg_QV (d.incl x) hcV hY2 hm2 hAV)
    (finrank_soCent_fixed_eq_of_forall_le d.nondeg_QV (d.incl x) hcV hY2' hm2' hAV') hV
  obtain ⟨γ₁, h₁⟩ := gspin_specP_surjective_SO d.QW d.nondeg gW.toLinearEquiv
    (fun v => gW.map_app v) hgW1
  obtain ⟨γ₂, h₂⟩ := gspin_specP_surjective_SO d.QV d.nondeg_QV gV.toLinearEquiv
    (fun v => gV.map_app v) hgV1
  have hc₁ := commute_of_specP_fix_orthogonal d.nondeg x hx.1 hcW gW hgW1 hgWB γ₁ h₁
  have hc₂ := commute_of_specP_fix_orthogonal d.nondeg_QV (d.incl x) (d.isSS_incl hx.1) hcV gV
    hgV1 hgVB γ₂ h₂
  set γ : d.G := d.pair (γ₁, γ₂)
  have hconj : ∀ Z : d.ambient, _ := d.pair_conj γ₁ γ₂
  refine ⟨γ, ⟨γ.2, ?_⟩, ?_⟩
  · refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
    refine Units.ext (Prod.ext ?_ ?_)
    · exact congrArg Units.val hc₁.eq
    · exact congrArg Units.val hc₂.eq
  · rw [hconj]
    refine Prod.ext (conj_eq_of_specP_conj d.nondeg γ₁ (mem_soSub_of_isNilpotent hg1 hn1)
      (mem_soSub_of_isNilpotent hg1' hn1') fun v => ?_)
      (conj_eq_of_specP_conj d.nondeg_QV γ₂ (mem_soSub_of_isNilpotent hg2 hn2)
      (mem_soSub_of_isNilpotent hg2' hn2') fun v => ?_)
    · rw [h₁]
      exact isometry_conj_of_fix_orthogonal hcW gW hgWB hgWU (fun b hb => by
        rw [d.adV_fst_eq_zero_of_isNilpotent_diag hx hY1 hn1 b hb,
          d.adV_fst_eq_zero_of_isNilpotent_diag hx hY1' hn1' b hb]
        exact ⟨zero_mem _, rfl⟩) v
    · rw [h₂]
      exact isometry_conj_of_fix_orthogonal hcV gV hgVB hgVU (fun b hb => by
        rw [d.adV_snd_eq_zero_of_isNilpotent_diag hx hY2 hn2 b hb,
          d.adV_snd_eq_zero_of_isNilpotent_diag hx hY2' hn2' b hb]
        exact ⟨zero_mem _, rfl⟩) v

/-- **Regular nilpotent elements of `𝔤_x` lie in some `O_ν` on an even factor of dimension `≥ 4`**,
`x ∈ Γ(G,H)` (`exists_isInOrbitNu_of_finrank_soCent_eq` on `W'_x` and on `V'_x`). -/
theorem exists_isInOrbitNu_of_isRegularNil_diag {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {Y : d.ambient}
    (hY : IsRegularNil (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)) Y) :
    (Even (finrank F (fixedSub x)) → 4 ≤ finrank F (fixedSub x) →
      ∃ ν : F, ν ≠ 0 ∧ IsInOrbitNu d.QW (fixedSub x) ν (adV d.QW Y.1)) ∧
    (Even (finrank F (fixedSub (d.incl x))) → 4 ≤ finrank F (fixedSub (d.incl x)) →
      ∃ ν : F, ν ≠ 0 ∧ IsInOrbitNu d.QV (fixedSub (d.incl x)) ν (adV d.QV Y.2)) := by
  obtain ⟨hY1, hY2, hn1, hn2, hm1, hm2⟩ := d.isRegularNil_diag_factors x hY
  have hcW := d.isCompl_fixedSub_W hx
  have hcV := d.isCompl_fixedSub_V hx
  have hg1 := (mem_lieCentralizer.mp hY1).1
  have hg2 := (mem_lieCentralizer.mp hY2).1
  obtain ⟨hA, -⟩ := finrank_lieCentralizer_fixed d.nondeg x hcW hY1
  obtain ⟨hAV, -⟩ := finrank_lieCentralizer_fixed d.nondeg_QV (d.incl x) hcV hY2
  exact ⟨exists_isInOrbitNu_of_finrank_soCent_eq hcW (bform_adV hg1) (isNilpotent_adV hg1 hn1) hA
      (finrank_soCent_fixed_eq_of_forall_le d.nondeg x hcW hY1 hm1 hA),
    exists_isInOrbitNu_of_finrank_soCent_eq hcV (bform_adV hg2) (isNilpotent_adV hg2 hn2) hAV
      (finrank_soCent_fixed_eq_of_forall_le d.nondeg_QV (d.incl x) hcV hY2 hm2 hAV)⟩

/-- **Finitely many regular nilpotent orbits at `x ∈ Γ(G,H)`**: `Nil_reg(𝔤_x)` is finite for the
`G_x(F)`-action, `G = GSpin(W) × GSpin(V)`. The map sending an orbit to the square classes of a `ν`
with the orbit in `O_ν` on `W'_x` and on `V'_x` (when the factor is even of dimension `≥ 4`;
`exists_isInOrbitNu_of_isRegularNil_diag`) is injective (`exists_conj_of_isRegularNil_diag`,
`isInOrbitNu_mul_sq`), and `F^×/F^{×2}` is finite. -/
theorem finite_nilReg_diag_of_isGammaElt {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    (NilReg (grpCentralizer d.G ((d.diag x : d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient))).Finite := by
  classical
  set G' := grpCentralizer d.G ((d.diag x : d.G) : d.ambientˣ)
  set 𝔤' := lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)
  -- the square class of `ν`, `0` for `ν = 0`
  let cl : F → TauCeti.SquareClassGroup F := fun ν =>
    if h : ν ≠ 0 then TauCeti.squareClass (Units.mk0 ν h) else 0
  -- a choice of `ν` for each factor
  let νW : NilOrbit G' 𝔤' → F := fun O =>
    if h : ∃ ν : F, ν ≠ 0 ∧ IsInOrbitNu d.QW (fixedSub x) ν (adV d.QW (Quotient.out O).1.1)
    then h.choose else 1
  let νV : NilOrbit G' 𝔤' → F := fun O =>
    if h : ∃ ν : F, ν ≠ 0 ∧ IsInOrbitNu d.QV (fixedSub (d.incl x)) ν
      (adV d.QV (Quotient.out O).1.2) then h.choose else 1
  have hνW0 : ∀ O, νW O ≠ 0 := fun O => by
    simp only [νW]; split_ifs with h
    · exact h.choose_spec.1
    · exact one_ne_zero
  have hνV0 : ∀ O, νV O ≠ 0 := fun O => by
    simp only [νV]; split_ifs with h
    · exact h.choose_spec.1
    · exact one_ne_zero
  -- equal square classes: transfer `IsInOrbitNu` from `ν'` to `ν`
  have htrans : ∀ {V : Type} [AddCommGroup V] [Module F V] {Q : QuadraticForm F V}
      {U : Submodule F V} {N : V →ₗ[F] V} {ν ν' : F} (hν : ν ≠ 0) (hν' : ν' ≠ 0),
      cl ν = cl ν' → IsInOrbitNu Q U ν' N → IsInOrbitNu Q U ν N := by
    intro V _ _ Q U N ν ν' hν hν' hcl h
    simp only [cl, ne_eq, hν, hν', not_false_eq_true, dite_true] at hcl
    obtain ⟨t, ht⟩ := (TauCeti.squareClass_eq_iff_isSquare_mul _ _).1 hcl
    have ht' : ν * ν' = (t : F) * t := by
      have := congrArg (fun u : Fˣ => (u : F)) ht
      simpa using this
    have hc : (ν / t) ≠ 0 := div_ne_zero hν (Units.ne_zero t)
    have := isInOrbitNu_mul_sq hc h
    convert this using 1
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 (Units.ne_zero t))]
    linear_combination (-ν) * ht'
  have hmem : ∀ O ∈ NilReg G' 𝔤', IsRegularNil 𝔤' (Quotient.out O).1 := fun O hO => hO
  refine Set.Finite.of_finite_image (f := fun O => (cl (νW O), cl (νV O)))
    (Set.toFinite _) fun O hO O' hO' heq => ?_
  simp only [Prod.mk.injEq] at heq
  have hY := hmem O hO
  have hY' := hmem O' hO'
  obtain ⟨hgW, hgV⟩ := d.exists_isInOrbitNu_of_isRegularNil_diag hx hY
  obtain ⟨hgW', hgV'⟩ := d.exists_isInOrbitNu_of_isRegularNil_diag hx hY'
  obtain ⟨γ, hγ, hγY⟩ := d.exists_conj_of_isRegularNil_diag hx hY hY' (hνW0 O) (hνV0 O)
    (fun he h4 => by
      have h1 := hgW he h4
      have h2 := hgW' he h4
      have e1 : IsInOrbitNu d.QW (fixedSub x) (νW O) (adV d.QW (Quotient.out O).1.1) := by
        rw [show νW O = h1.choose from dite_eq_left_of_eq_true (eq_true h1)]; exact h1.choose_spec.2
      have e2 : IsInOrbitNu d.QW (fixedSub x) (νW O') (adV d.QW (Quotient.out O').1.1) := by
        rw [show νW O' = h2.choose from dite_eq_left_of_eq_true (eq_true h2)]; exact h2.choose_spec.2
      exact ⟨e1, htrans (hνW0 O) (hνW0 O') heq.1 e2⟩)
    (fun he h4 => by
      have h1 := hgV he h4
      have h2 := hgV' he h4
      have e1 : IsInOrbitNu d.QV (fixedSub (d.incl x)) (νV O) (adV d.QV (Quotient.out O).1.2) := by
        rw [show νV O = h1.choose from dite_eq_left_of_eq_true (eq_true h1)]; exact h1.choose_spec.2
      have e2 : IsInOrbitNu d.QV (fixedSub (d.incl x)) (νV O')
          (adV d.QV (Quotient.out O').1.2) := by
        rw [show νV O' = h2.choose from dite_eq_left_of_eq_true (eq_true h2)]; exact h2.choose_spec.2
      exact ⟨e1, htrans (hνV0 O) (hνV0 O') heq.2 e2⟩)
  rw [← Quotient.out_eq O, ← Quotient.out_eq O']
  exact Quotient.sound ⟨γ, hγ, hγY⟩

end GGPData

end GSpinGGP
