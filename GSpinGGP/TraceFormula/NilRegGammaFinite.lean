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

/-! ## The part of a skew endomorphism on `U^⊥` -/

section KillPart

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- For `V = U ⊥ U^⊥`, an endomorphism `X` preserving `U` and `U^⊥`, and a skew `N` preserving `U`
and commuting with `X`, the endomorphism `M = 0 ⊕ N|_{U^⊥}` is skew, commutes with `X`, kills `U`,
agrees with `N` on `U^⊥`, and is nilpotent if `N` is (`exists_killPart` for `U = ker E`). -/
theorem exists_killPart_of_mapsTo {Q : QuadraticForm K V} {U : Submodule K V}
    (hc : IsCompl U ((bform Q).orthogonal U)) {X N : Module.End K V} (hXU : Set.MapsTo X U U)
    (hXB : Set.MapsTo X ((bform Q).orthogonal U) ((bform Q).orthogonal U))
    (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w)) (hNX : N * X = X * N)
    (hNU : Set.MapsTo N U U) :
    ∃ M : Module.End K V, (∀ u w, bform Q (M u) w = -bform Q u (M w)) ∧ M * X = X * M ∧
      (IsNilpotent N → IsNilpotent M) ∧ (∀ a ∈ U, M a = 0) ∧
      ∀ b ∈ (bform Q).orthogonal U, M b = N b := by
  have horth : ∀ u ∈ U, ∀ w ∈ (bform Q).orthogonal U, bform Q u w = 0 := fun u hu w hw => hw u hu
  have hNB := mapsTo_orthogonal_of_skew hN hNU
  have hNmem : N ∈ soCent Q X := mem_soCent.2 ⟨hN, hNX⟩
  have h0 : (0 : Module.End K U) ∈ soCent (Q.comp U.subtype) (X.restrict hXU) :=
    mem_soCent.2 ⟨fun _ _ => by simp, by simp⟩
  have hM := sumEnd_mem_soCent horth hc hXU hXB h0 (restrict_mem_soCent hXB hNmem hNB)
  refine ⟨_, (mem_soCent.1 hM).1, (mem_soCent.1 hM).2,
    fun hNn => isNilpotent_sumEnd_zero hc (Module.End.isNilpotent.restrict hNB hNn),
    fun a ha => ?_, fun b hb => ?_⟩
  · simpa using sumEnd_left hc 0 (N.restrict hNB) ⟨a, ha⟩
  · exact sumEnd_right hc 0 (N.restrict hNB) ⟨b, hb⟩

end KillPart

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-! ## Nilpotent elements of `𝔤_x` vanish on the moved part -/

/-- **A nilpotent skew endomorphism of `W` commuting with `P(x)` and killing `W'_x` is `0`**, for
`x ∈ Γ(G,H)`: its lift to `so_Cliff(W)` commutes with `x` and kills `W'_x`, so it is semisimple
(`isSS_of_commute_of_isGammaElt`). -/
theorem eq_zero_of_isNilpotent_of_commute_specP {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {M : Module.End F (Fin d.m → F)} (hMs : ∀ u w, bform d.QW (M u) w = -bform d.QW u (M w))
    (hMn : IsNilpotent M)
    (hMX : (specP d.QW x : Module.End F (Fin d.m → F)) * M =
      M * (specP d.QW x : Module.End F (Fin d.m → F)))
    (hMA : ∀ a ∈ fixedSub x, M a = 0) : M = 0 := by
  obtain ⟨Z, hZ, rfl⟩ := exists_mem_soSub_adV_eq d.nondeg M hMs
  have hxZ := (commute_iff_adV d.nondeg x hZ.1).mpr hMX
  have hss : IsSS F Z := d.isSS_of_commute_of_isGammaElt hx hZ.1 hxZ hMA
  exact Module.End.eq_zero_of_isNilpotent_isSemisimple hMn (isSemisimple_adV hZ.1 hss)

theorem isCompl_fixedSub_W {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    IsCompl (fixedSub x) ((bform d.QW).orthogonal (fixedSub x)) :=
  isCompl_fixedSub_orthogonal d.nondeg x (fixedSub_inf_movedSub_of_isSS x hx.1)

theorem isCompl_fixedSub_V {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    IsCompl (fixedSub (d.incl x)) ((bform d.QV).orthogonal (fixedSub (d.incl x))) :=
  isCompl_fixedSub_orthogonal d.nondeg_QV (d.incl x)
    (fixedSub_inf_movedSub_incl d x (fixedSub_inf_movedSub_of_isSS x hx.1))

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
  obtain ⟨M, hMs, hMX, hMn, hMA, hMB⟩ := exists_killPart_of_mapsTo hc hPA hPB (bform_adV hYg)
    ((commute_iff_adV d.nondeg x hYg).mp hYc).symm hA
  have h0 := d.eq_zero_of_isNilpotent_of_commute_specP hx hMs (hMn (isNilpotent_adV hYg hYn))
    hMX.symm hMA
  intro b hb
  rw [← hMB b hb, h0, LinearMap.zero_apply]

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
  obtain ⟨M, hMs, hMX, hMn, hMA, hMB⟩ := exists_killPart_of_mapsTo hc hPA hPB (bform_adV hYg)
    ((commute_iff_adV d.nondeg_QV (d.incl x) hYg).mp hYc).symm hA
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
  have hw := d.eq_zero_of_isNilpotent_of_commute_specP hx (d.wPart_skew hMs hMz)
    (d.isNilpotent_wPart hMs hMz (hMn (isNilpotent_adV hYg hYn))) hcomm fun a ha => by
      change (M (a, 0)).1 = 0
      rw [hMA (a, 0) ((d.mem_fixedSub_incl_iff x a 0).mpr ha), Prod.fst_zero]
  have h0 := d.eq_zero_of_wPart_eq_zero hMs hMz hw
  intro b hb
  rw [← hMB b hb, h0, LinearMap.zero_apply]

end GGPData

end GSpinGGP
