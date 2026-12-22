/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.EquivWittCancel
import GSpinGGP.Foundations.GermRegularCongr
import GSpinGGP.Foundations.InducedOrbit
import GSpinGGP.GGP.LeviGammaConj
import GSpinGGP.GGP.LeviGLPart
import GSpinGGP.GGP.LeviLie
import GSpinGGP.GGP.Germs
import GSpinGGP.GGP.Steinberg
import GSpinGGP.TraceFormula.RegularSetAG
import TauCeti.LinearAlgebra.Charpoly.Semisimple

/-!
# Induced characters from a Levi subgroup

For a Levi subgroup `M = M_{F_W} × M_{F_V}` of a flag Levi datum `L` of
`G = GSpin(W) × GSpin(V)` and a conjugation-invariant function `θ^M` on `M(F)`, the induced
function `i_M^G(θ^M)` on `G(F)` is given on `G_reg(F)` by

  `D^G(x)^{1/2} (i_M^G θ^M)(x) = ∑_{y ∈ X^M(x)} D^M(y)^{1/2} θ^M(y)`

where `X^M(x)` is the set of `M(F)`-conjugacy classes of elements of `M(F)` that are
`G(F)`-conjugate to `x` (`relConjClasses L.Mamb d.G x`).

Sources:
* Thesis §3.5.3 (3.5.3.1)–(3.5.3.2), §7.3 Lemma 7.3.1, §7.4 Prop. 7.4.1(i);
* R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary
  groups: the archimedean case*, Astérisque 418 (2020), §3.4 (3.4.2)–(3.4.3), p. 70;
* J.-L. Waldspurger, *Une formule intégrale reliée à la conjecture locale de Gross–Prasad,
  2e partie : extension aux représentations tempérées*, arXiv:0904.0314, §2.3 (1), p. 14;
* G. van Dijk, *Computation of certain induced characters of p-adic groups*, Math. Ann. 199
  (1972), 229–240, Lemma 6(ii) p. 235 and Theorem 3 p. 238.

## Main definitions

* `GGPData.indFun`: the induced function `i_M^G(θ^M)` on `G(F)`.

## Main results

* `finite_relConjClasses_flagLevi`: for any semisimple element `x` of `GSpin(V)` over a field of
  characteristic `0` and any flag splitting `(b, wt)`, the set of `M_F`-conjugacy classes of
  elements of `M_F = flagLevi b wt` conjugate to `x` in `GSpin(V)` is finite.
* `GGPData.FlagLeviDatum.finite_relConjClasses_of_isSS`,
  `GGPData.FlagLeviDatum.finite_relConjClasses_of_mem_regularSet`: `X^M(x)` is finite for every
  semisimple (in particular, every regular semisimple) `x ∈ G(F)`.
* `GGPData.indFun_conj`, `GGPData.indFun_zero`, `GGPData.indFun_smul`,
  `GGPData.indFun_add_of_isSS`, `GGPData.indFun_eq_zero_of_relConjClasses_eq_empty`,
  `GGPData.indFun_of_len_eq_zero`: basic properties of `indFun`.
* `GGPData.FlagLeviDatum.mem_regularSet_of_conj_mem_regularSet`,
  `GGPData.indFun_congr_regularSet`, `GGPData.indFun_eq_sum_of_isConjInv`: behaviour on the
  regular set and representative-free sum formula.
* `GGPData.FlagLeviDatum.relConjClasses_eq_empty_of_mem_ellRegSet`,
  `GGPData.indFun_eq_zero_of_mem_ellRegSet`: for a proper flag Levi datum, `X^M(x) = ∅` and
  `indFun L θM x = 0` on the elliptic regular set `G_{ell,reg}(F)`.
* `GGPData.eqOn_charG_of_isCharacterOf_continuousOn`: a character function continuous on
  `G_reg(F)` agrees with `charG d π` on `G_reg(F)` (hence has the same germs at every semisimple
  point by `germ_congr_nhds_regularSet`).
-/

noncomputable section

open Module CliffordAlgebra MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## 1. Finiteness of `X^M(x)` for semisimple elements -/

section OneFactorFinite

open Polynomial

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V}

omit [CharZero K] in
private theorem finite_monic_dvd {P : K[X]} (hP : P ≠ 0) :
    {d : K[X] | d.Monic ∧ d ∣ P}.Finite := by
  classical
  set S : Finset (Multiset K[X]) :=
    (UniqueFactorizationMonoid.normalizedFactors P).powerset.toFinset
  refine (S.finite_toSet.image Multiset.prod).subset ?_
  rintro d ⟨hd_mon, q, hq⟩
  have hd0 : d ≠ 0 := hd_mon.ne_zero
  have hq0 : q ≠ 0 := fun h => hP (by rw [hq, h, mul_zero])
  have hle : UniqueFactorizationMonoid.normalizedFactors d ≤
      UniqueFactorizationMonoid.normalizedFactors P := by
    rw [hq, UniqueFactorizationMonoid.normalizedFactors_mul hd0 hq0]
    exact Multiset.le_add_right _ _
  refine ⟨UniqueFactorizationMonoid.normalizedFactors d, ?_, ?_⟩
  · exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 (Multiset.mem_powerset.2 hle))
  · rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hd0, hd_mon.normalize_eq_self]

omit [CharZero K] [FiniteDimensional K V] in
private theorem det_mulLeft_mul_inv_field [Invertible (2 : K)] (g : GSpin Q) :
    LinearMap.det (LinearMap.mulLeft K ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) *
      LinearMap.det (LinearMap.mulLeft K (((g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) :
        CliffordAlgebra Q)) = 1 := by
  rw [← LinearMap.det_comp, ← LinearMap.mulLeft_mul, ← Units.val_mul, ← Subgroup.coe_mul,
    mul_inv_cancel, Subgroup.coe_one, Units.val_one, LinearMap.mulLeft_one, LinearMap.det_id]

omit [CharZero K] [FiniteDimensional K V] in
private theorem det_mulLeft_conj_field [Invertible (2 : K)] (g y : GSpin Q) :
    LinearMap.det (LinearMap.mulLeft K (((g * y * g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q)) =
      LinearMap.det (LinearMap.mulLeft K ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
  have h1 := det_mulLeft_mul_inv_field (Q := Q) g
  simp only [Subgroup.coe_mul, Units.val_mul, LinearMap.mulLeft_mul, LinearMap.det_comp]
  linear_combination (LinearMap.det (LinearMap.mulLeft K
    ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))) * h1

omit [CharZero K] in
private theorem det_mulLeft_mul_scalar_field [Invertible (2 : K)] (y : GSpin Q) (c : Kˣ) :
    LinearMap.det (LinearMap.mulLeft K (((y * scalarGSpin Q c : GSpin Q) : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q)) = (c : K) ^ finrank K (CliffordAlgebra Q) *
      LinearMap.det (LinearMap.mulLeft K ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
  rw [← LinearMap.det_smul]
  congr 1
  ext z
  simp [scalarGSpin, Algebra.smul_def, Algebra.commutes]

omit [CharZero K] [FiniteDimensional K V] in
private theorem wtProj_mem_wtSpan {ι : Type*} (b : Basis ι K V) (wt : ι → ℤ)
    (w : ℤ) (v : V) : wtProj b wt w v ∈ wtSpan b wt w :=
  isHomog_iff_mem_wtSpan.1 fun i hi => by rw [repr_wtProj, ite_eq_right hi]

omit [CharZero K] [FiniteDimensional K V] in
private theorem wtProj_idem {ι : Type*} (b : Basis ι K V) (wt : ι → ℤ)
    (w : ℤ) (v : V) : wtProj b wt w (wtProj b wt w v) = wtProj b wt w v := by
  rw [wtProj_apply_of_mem_wtSpan (wtProj_mem_wtSpan b wt w v), ite_eq_left rfl]

omit [FiniteDimensional K V] in
private theorem polarBilin_wtSpan_eq_zero {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι]
    {b : Basis ι K V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt) {w₁ w₂ : ℤ} (h : w₁ + w₂ ≠ 0)
    {u v : V} (hu : u ∈ wtSpan b wt w₁) (hv : v ∈ wtSpan b wt w₂) : Q.polarBilin u v = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [Set.mem_ofPred_eq] at hi
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      simp only [Set.mem_ofPred_eq] at hj
      change QuadraticMap.polar Q (b i) (b j) = 0
      rw [polar_eq_two_mul_bform, hs.orth i j (by omega), mul_zero]
    | zero => simp
    | add y₁ y₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
    | smul c y _ hy => rw [map_smul, hy, smul_zero]
  | zero => simp
  | add x₁ x₂ _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  | smul c x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]

omit [FiniteDimensional K V] in
private theorem mapsTo_wtSpan_of_mem_flagLevi {ι : Type*} {b : Basis ι K V}
    {wt : ι → ℤ} {m : GSpin Q} (hm : m ∈ flagLevi (Q := Q) b wt) (w : ℤ) :
    ∀ v ∈ wtSpan b wt w, (specP Q m : Module.End K V) v ∈ wtSpan b wt w := by
  intro v hv
  rw [← isHomog_iff_mem_wtSpan, isHomog_iff_wtProj]
  have h := LinearMap.congr_fun (hm w) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
  change wtProj b wt w (specP Q m v) = specP Q m v
  rw [← h, wtProj_apply_of_mem_wtSpan hv, ite_eq_left rfl]

omit [FiniteDimensional K V] in
private theorem mapsTo_ker_wtProj_of_mem_flagLevi {ι : Type*} {b : Basis ι K V}
    {wt : ι → ℤ} {m : GSpin Q} (hm : m ∈ flagLevi (Q := Q) b wt) (w : ℤ) :
    ∀ v ∈ LinearMap.ker (wtProj b wt w),
      (specP Q m : Module.End K V) v ∈ LinearMap.ker (wtProj b wt w) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  have h := LinearMap.congr_fun (hm w) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hv, map_zero] at h
  exact h.symm

omit [CharZero K] [FiniteDimensional K V] in
private lemma isSemisimple_restrict_sub {f : Module.End K V} {U : Submodule K V}
    (hf : f.IsSemisimple) (hU : ∀ v ∈ U, f v ∈ U) :
    Module.End.IsSemisimple (f.restrict hU) :=
  hf.restrict hU

omit [FiniteDimensional K V] in
private def specPRestrictIsom {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (m : ↥(flagLevi (Q := Q) b wt)) (U : Submodule K V)
    (hU : ∀ k ∈ flagLevi (Q := Q) b wt, ∀ v ∈ U, (specP Q k : Module.End K V) v ∈ U) :
    (Q.restrict U).IsometryEquiv (Q.restrict U) where
  toFun v := ⟨specP Q m.val v.val, hU m.val m.property v.val v.property⟩
  invFun v := ⟨specP Q m.val⁻¹ v.val,
    hU m.val⁻¹ ((flagLevi (Q := Q) b wt).inv_mem m.property) v.val v.property⟩
  map_add' u v := Subtype.ext (map_add (specP Q m.val) u.val v.val)
  map_smul' c v := Subtype.ext (map_smul (specP Q m.val) c v.val)
  left_inv v := Subtype.ext (by
    have := specP_inv_apply_apply m.val⁻¹ v.val
    rwa [inv_inv] at this)
  right_inv v := Subtype.ext (specP_inv_apply_apply m.val v.val)
  map_app' v := specP_isometry m.val v.val

omit [CharZero K] [FiniteDimensional K V] in
private def prodCongrIsom {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    {R₁ : QuadraticForm K W₁} {R₂ : QuadraticForm K W₂}
    (e₁ : Q₁.IsometryEquiv R₁) (e₂ : Q₂.IsometryEquiv R₂) :
    (Q₁.prod Q₂).IsometryEquiv (R₁.prod R₂) where
  toLinearEquiv := e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv
  map_app' p := by
    change R₁ (e₁ p.1) + R₂ (e₂ p.2) = Q₁ p.1 + Q₂ p.2
    rw [e₁.map_app, e₂.map_app]

omit [FiniteDimensional K V] in
private def splitZeroIsom {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι]
    {b : Basis ι K V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt) :
    Q.IsometryEquiv
      ((Q.restrict (LinearMap.ker (wtProj b wt 0))).prod (Q.restrict (wtSpan b wt 0))) where
  toFun v :=
    (⟨v - wtProj b wt 0 v, by rw [LinearMap.mem_ker, map_sub, wtProj_idem, sub_self]⟩,
     ⟨wtProj b wt 0 v, wtProj_mem_wtSpan b wt 0 v⟩)
  invFun p := p.1.val + p.2.val
  map_add' u v := Prod.ext
    (Subtype.ext (by
      change (u + v) - wtProj b wt 0 (u + v) =
        (u - wtProj b wt 0 u) + (v - wtProj b wt 0 v)
      rw [map_add]; abel))
    (Subtype.ext (map_add _ u v))
  map_smul' c v := Prod.ext
    (Subtype.ext (by
      change c • v - wtProj b wt 0 (c • v) = c • (v - wtProj b wt 0 v)
      rw [map_smul, smul_sub]))
    (Subtype.ext (map_smul _ c v))
  left_inv v := by
    change (v - wtProj b wt 0 v) + wtProj b wt 0 v = v
    abel
  right_inv p := by
    have hp1 : wtProj b wt 0 p.1.val = 0 := p.1.property
    have hp2 : wtProj b wt 0 p.2.val = p.2.val := by
      rw [wtProj_apply_of_mem_wtSpan p.2.property, ite_eq_left rfl]
    exact Prod.ext
      (Subtype.ext (by
        change (p.1.val + p.2.val) - wtProj b wt 0 (p.1.val + p.2.val) = p.1.val
        rw [map_add, hp1, hp2, zero_add, add_sub_cancel_right]))
      (Subtype.ext (by
        change wtProj b wt 0 (p.1.val + p.2.val) = p.2.val
        rw [map_add, hp1, hp2, zero_add]))
  map_app' v := by
    classical
    set h : V := v - wtProj b wt 0 v
    set v₀ : V := wtProj b wt 0 v
    have hh0 : wtProj b wt 0 h = 0 := by rw [map_sub, wtProj_idem, sub_self]
    have hv₀ : v₀ ∈ wtSpan b wt 0 := wtProj_mem_wtSpan b wt 0 v
    have horth : Q.polarBilin h v₀ = 0 := by
      rw [← sum_wtProj_eq_self (b := b) (wt := wt) h, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : w = 0
      · subst hw; rw [hh0, map_zero, LinearMap.zero_apply]
      · exact polarBilin_wtSpan_eq_zero hs (by omega) (wtProj_mem_wtSpan b wt w h) hv₀
    change Q h + Q v₀ = Q v
    have hv : v = h + v₀ := by simp [h, v₀]
    conv_rhs => rw [hv]
    have hpol : Q.polarBilin h v₀ = Q (h + v₀) - Q h - Q v₀ := rfl
    linear_combination -horth + hpol

omit [FiniteDimensional K V] in
private theorem polarBilin_wtSpan_nondeg (hQ : IsNondeg Q) {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt)
    (w : ℤ) (u : wtSpan b wt w) (hu : ∀ v : wtSpan b wt (-w), Q.polarBilin u.val v.val = 0) :
    u = 0 := by
  apply Subtype.ext
  have hall : ∀ j : ι, Q.polarBilin u.val (b j) = 0 := fun j => by
    by_cases hj : wt j = -w
    · exact hu ⟨b j, hj ▸ basis_mem_wtSpan j⟩
    · exact polarBilin_wtSpan_eq_zero hs (by omega) u.property (basis_mem_wtSpan j)
  refine (isNondeg_iff Q).1 hQ u.val fun y => ?_
  have hpol : Q.polarBilin u.val y = 0 := by
    rw [← b.sum_repr y, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hall j, smul_zero]
  have h2 : (2 : K) * bform Q u.val y = 0 := by
    rw [← polar_eq_two_mul_bform]; exact hpol
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

omit [CharZero K] [FiniteDimensional K V] in
private lemma polarBilin_comm_field (u v : V) : Q.polarBilin u v = Q.polarBilin v u := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_comm]

omit [FiniteDimensional K V] in
private lemma polarBilin_specP_field (g : GSpin Q) (u v : V) :
    Q.polarBilin (specP Q g u) (specP Q g v) = Q.polarBilin u v := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply]
  simp only [QuadraticMap.polar, ← map_add, specP_isometry]

omit [FiniteDimensional K V] in
/-- Assemble a family of weight-space equivalences `ew` for `w ≠ 0` into an isometry of
`H = ker (wtProj 0)`. -/
private theorem exists_offZero_isometry_of_family
    {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    {m₀ m : ↥(flagLevi (Q := Q) b wt)}
    (ew : ∀ w : ℤ, wtSpan b wt w ≃ₗ[K] wtSpan b wt w)
    (hew_int : ∀ (w : ℤ) (u : wtSpan b wt w), w ≠ 0 →
      (ew w ⟨specP Q m₀.val u.val,
          mapsTo_wtSpan_of_mem_flagLevi m₀.property w u.val u.property⟩).val =
        specP Q m.val (ew w u).val)
    (hew_pair : ∀ (w₁ w₂ : ℤ) (u : wtSpan b wt w₁) (v : wtSpan b wt w₂),
      w₁ ≠ 0 → w₂ ≠ 0 → Q.polarBilin (ew w₁ u).val (ew w₂ v).val = Q.polarBilin u.val v.val) :
    ∃ eH : (Q.restrict (LinearMap.ker (wtProj b wt 0))).IsometryEquiv
        (Q.restrict (LinearMap.ker (wtProj b wt 0))),
      (∀ (w : ℤ), w ≠ 0 → ∀ h : LinearMap.ker (wtProj b wt 0),
        h.val ∈ wtSpan b wt w → (eH h).val ∈ wtSpan b wt w) ∧
      ∀ h : LinearMap.ker (wtProj b wt 0),
        (eH (specPRestrictIsom m₀ _ (fun _ hk => mapsTo_ker_wtProj_of_mem_flagLevi hk 0) h)).val =
          specP Q m.val (eH h).val := by
  classical
  set H : Submodule K V := LinearMap.ker (wtProj b wt 0)
  set W : Finset ℤ := (Finset.univ.image wt).erase 0
  have hsumH : ∀ h : H, ∑ w ∈ W, wtProj b wt w h.val = h.val := fun h => by
    have h0 : wtProj b wt 0 h.val = 0 := h.property
    have hall := sum_wtProj_eq_self (b := b) (wt := wt) h.val
    by_cases hmem : (0 : ℤ) ∈ Finset.univ.image wt
    · rw [← Finset.add_sum_erase _ _ hmem, h0, zero_add] at hall; exact hall
    · dsimp only [W]; rwa [Finset.erase_eq_of_notMem hmem]
  have hmemH : ∀ (f : ∀ w : ℤ, wtSpan b wt w →ₗ[K] wtSpan b wt w) (h : H),
      ∑ w ∈ W, (f w ⟨wtProj b wt w h.val, wtProj_mem_wtSpan b wt w h.val⟩).val ∈ H := by
    intro f h
    rw [LinearMap.mem_ker, map_sum]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [wtProj_apply_of_mem_wtSpan (f w _).property, ite_eq_right (Finset.mem_erase.1 hw).1]
  have hwtProj_sum : ∀ (f : ∀ w : ℤ, wtSpan b wt w →ₗ[K] wtSpan b wt w) (h : H) (u : ℤ),
      u ∈ W → wtProj b wt u
        (∑ w ∈ W, (f w ⟨wtProj b wt w h.val, wtProj_mem_wtSpan b wt w h.val⟩).val) =
        (f u ⟨wtProj b wt u h.val, wtProj_mem_wtSpan b wt u h.val⟩).val := by
    intro f h u hu
    rw [map_sum, Finset.sum_eq_single u]
    · rw [wtProj_apply_of_mem_wtSpan (f u _).property, ite_eq_left rfl]
    · intro w _ hwu; rw [wtProj_apply_of_mem_wtSpan (f w _).property, ite_eq_right hwu]
    · intro hnu; exact absurd hu hnu
  let mkSum (f : ∀ w : ℤ, wtSpan b wt w →ₗ[K] wtSpan b wt w) : H →ₗ[K] H :=
    { toFun := fun h =>
        ⟨∑ w ∈ W, (f w ⟨wtProj b wt w h.val, wtProj_mem_wtSpan b wt w h.val⟩).val, hmemH f h⟩
      map_add' := fun h₁ h₂ => Subtype.ext (by
        change ∑ w ∈ W, (f w ⟨wtProj b wt w (h₁.val + h₂.val), _⟩).val =
          (∑ w ∈ W, (f w ⟨wtProj b wt w h₁.val, _⟩).val) +
          (∑ w ∈ W, (f w ⟨wtProj b wt w h₂.val, _⟩).val)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hsub : (⟨wtProj b wt w (h₁.val + h₂.val),
            wtProj_mem_wtSpan b wt w (h₁.val + h₂.val)⟩ : wtSpan b wt w) =
            ⟨wtProj b wt w h₁.val, wtProj_mem_wtSpan b wt w h₁.val⟩ +
            ⟨wtProj b wt w h₂.val, wtProj_mem_wtSpan b wt w h₂.val⟩ :=
          Subtype.ext (map_add (wtProj b wt w) h₁.val h₂.val)
        rw [hsub, map_add, Submodule.coe_add])
      map_smul' := fun c h => Subtype.ext (by
        change ∑ w ∈ W, (f w ⟨wtProj b wt w (c • h.val), _⟩).val =
          c • ∑ w ∈ W, (f w ⟨wtProj b wt w h.val, _⟩).val
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hsub : (⟨wtProj b wt w (c • h.val),
            wtProj_mem_wtSpan b wt w (c • h.val)⟩ : wtSpan b wt w) =
            c • ⟨wtProj b wt w h.val, wtProj_mem_wtSpan b wt w h.val⟩ :=
          Subtype.ext (map_smul (wtProj b wt w) c h.val)
        rw [hsub, map_smul, SetLike.val_smul]) }
  let fH := mkSum fun w => (ew w).toLinearMap
  let fH_inv := mkSum fun w => (ew w).symm.toLinearMap
  let eH : (Q.restrict H).IsometryEquiv (Q.restrict H) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap fH fH_inv
        (LinearMap.ext fun h => Subtype.ext (by
          change ∑ w ∈ W, (ew w ⟨wtProj b wt w (fH_inv h).val, _⟩).val = h.val
          conv_rhs => rw [← hsumH h]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hp := hwtProj_sum (fun u => (ew u).symm.toLinearMap) h w hw
          have heq : (⟨wtProj b wt w (fH_inv h).val, wtProj_mem_wtSpan b wt w (fH_inv h).val⟩ :
              wtSpan b wt w) = (ew w).symm ⟨wtProj b wt w h.val, wtProj_mem_wtSpan b wt w h.val⟩ :=
            Subtype.ext hp
          rw [heq, LinearEquiv.apply_symm_apply]))
        (LinearMap.ext fun h => Subtype.ext (by
          change ∑ w ∈ W, ((ew w).symm ⟨wtProj b wt w (fH h).val, _⟩).val = h.val
          conv_rhs => rw [← hsumH h]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hp := hwtProj_sum (fun u => (ew u).toLinearMap) h w hw
          have heq : (⟨wtProj b wt w (fH h).val, wtProj_mem_wtSpan b wt w (fH h).val⟩ :
              wtSpan b wt w) = ew w ⟨wtProj b wt w h.val, wtProj_mem_wtSpan b wt w h.val⟩ :=
            Subtype.ext hp
          rw [heq, LinearEquiv.symm_apply_apply]))
      map_app' := fun h => by
        have hpol : Q.polarBilin (fH h).val (fH h).val = Q.polarBilin h.val h.val := by
          conv_rhs => rw [← hsumH h]
          change Q.polarBilin (∑ w₁ ∈ W, _) (∑ w₂ ∈ W, _) =
            Q.polarBilin (∑ w₁ ∈ W, _) (∑ w₂ ∈ W, _)
          simp only [map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun w₁ hw₁ => Finset.sum_congr rfl fun w₂ hw₂ => ?_
          exact hew_pair w₂ w₁ _ _ (Finset.mem_erase.1 hw₂).1 (Finset.mem_erase.1 hw₁).1
        have h2 : (2 : K) * Q (fH h).val = (2 : K) * Q h.val := by
          have hq : ∀ v : V, Q.polarBilin v v = (2 : K) * Q v := fun v => by
            change QuadraticMap.polar Q v v = (2 : K) * Q v
            rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
          rw [← hq, ← hq, hpol]
        exact mul_left_cancel₀ two_ne_zero h2 }
  refine ⟨eH, fun w _ h hh => ?_, fun h => ?_⟩
  · change ∑ u ∈ W, (ew u ⟨wtProj b wt u h.val, wtProj_mem_wtSpan b wt u h.val⟩).val ∈
      wtSpan b wt w
    refine Submodule.sum_mem _ fun u _ => ?_
    by_cases huw : u = w
    · subst huw; exact (ew u _).property
    · have h0 : (⟨wtProj b wt u h.val, wtProj_mem_wtSpan b wt u h.val⟩ : wtSpan b wt u) = 0 :=
        Subtype.ext (by
          change wtProj b wt u h.val = 0
          rw [wtProj_apply_of_mem_wtSpan hh, ite_eq_right (Ne.symm huw)])
      rw [h0, map_zero, Submodule.coe_zero]
      exact Submodule.zero_mem _
  · change ∑ w ∈ W, (ew w ⟨wtProj b wt w (specP Q m₀.val h.val), _⟩).val =
      specP Q m.val (∑ w ∈ W, (ew w ⟨wtProj b wt w h.val, _⟩).val)
    rw [map_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hcomm := LinearMap.congr_fun (m₀.property w) h.val
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcomm
    have hsub : (⟨wtProj b wt w (specP Q m₀.val h.val),
        wtProj_mem_wtSpan b wt w (specP Q m₀.val h.val)⟩ : wtSpan b wt w) =
        ⟨specP Q m₀.val (wtProj b wt w h.val),
          mapsTo_wtSpan_of_mem_flagLevi m₀.property w _ (wtProj_mem_wtSpan b wt w h.val)⟩ :=
      Subtype.ext hcomm.symm
    rw [hsub]
    exact hew_int w ⟨wtProj b wt w h.val, wtProj_mem_wtSpan b wt w h.val⟩ (Finset.mem_erase.1 hw).1

/-- Build the intertwining isometry on `H = ker (wtProj 0)` from equal characteristic polynomials
on positive weight spaces. -/
private theorem exists_offZero_isometry (hQ : IsNondeg Q) {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt)
    {m₀ m : ↥(flagLevi (Q := Q) b wt)}
    (hm₀_ss : Module.End.IsSemisimple (specP Q m₀.val : Module.End K V))
    (hm_ss : Module.End.IsSemisimple (specP Q m.val : Module.End K V))
    (hcp : ∀ w : ℤ, 0 < w →
      ((specP Q m₀.val : Module.End K V).restrict
        (mapsTo_wtSpan_of_mem_flagLevi m₀.property w)).charpoly =
      ((specP Q m.val : Module.End K V).restrict
        (mapsTo_wtSpan_of_mem_flagLevi m.property w)).charpoly) :
    ∃ eH : (Q.restrict (LinearMap.ker (wtProj b wt 0))).IsometryEquiv
        (Q.restrict (LinearMap.ker (wtProj b wt 0))),
      (∀ (w : ℤ), w ≠ 0 → ∀ h : LinearMap.ker (wtProj b wt 0),
        h.val ∈ wtSpan b wt w → (eH h).val ∈ wtSpan b wt w) ∧
      ∀ h : LinearMap.ker (wtProj b wt 0),
        (eH (specPRestrictIsom m₀ _ (fun _ hk => mapsTo_ker_wtProj_of_mem_flagLevi hk 0) h)).val =
          specP Q m.val (eH h).val := by
  classical
  have hpos : ∀ (w : ℤ), 0 < w → ∃ φ : wtSpan b wt w ≃ₗ[K] wtSpan b wt w,
      ∀ u : wtSpan b wt w,
        (φ ⟨specP Q m₀.val u.val, mapsTo_wtSpan_of_mem_flagLevi m₀.property w u.val u.property⟩).val
          = specP Q m.val (φ u).val := by
    intro w hw
    have hs₀ := hm₀_ss.restrict (mapsTo_wtSpan_of_mem_flagLevi m₀.property w)
    have hs₁ := hm_ss.restrict (mapsTo_wtSpan_of_mem_flagLevi m.property w)
    obtain ⟨φ, hφ⟩ := (hs₀.exists_linearEquiv_comp_eq_iff_charpoly_eq hs₁).2 (hcp w hw)
    exact ⟨φ, fun u => congrArg Subtype.val (LinearMap.congr_fun hφ u)⟩
  choose φ hφ using hpos
  have hneg : ∀ (w : ℤ) (hw : w < 0), ∃ ψ : wtSpan b wt w ≃ₗ[K] wtSpan b wt w,
      (∀ u : wtSpan b wt (-w), ∀ v : wtSpan b wt w,
        Q.polarBilin (φ (-w) (by omega) u).val (ψ v).val = Q.polarBilin u.val v.val) ∧
      (∀ v : wtSpan b wt w,
        (ψ ⟨specP Q m₀.val v.val, mapsTo_wtSpan_of_mem_flagLevi m₀.property w v.val v.property⟩).val
          = specP Q m.val (ψ v).val) := by
    intro w hw
    let B : wtSpan b wt (-w) →ₗ[K] wtSpan b wt w →ₗ[K] K :=
      { toFun := fun u =>
          { toFun := fun v => Q.polarBilin u.val v.val
            map_add' := fun v₁ v₂ => by simp
            map_smul' := fun c v => by simp }
        map_add' := fun u₁ u₂ => LinearMap.ext fun v => by simp
        map_smul' := fun c u => LinearMap.ext fun v => by simp }
    have hBl : ∀ u : wtSpan b wt (-w), (∀ v : wtSpan b wt w, B u v = 0) → u = 0 := fun u hu =>
      polarBilin_wtSpan_nondeg hQ hs (-w) u fun v =>
        hu ⟨v.val, by simpa [neg_neg] using v.property⟩
    have hBr : ∀ v : wtSpan b wt w, (∀ u : wtSpan b wt (-w), B u v = 0) → v = 0 := fun v hv =>
      polarBilin_wtSpan_nondeg hQ hs w v fun u => by
        rw [polarBilin_comm_field]; exact hv u
    let T₁ := (specPRestrictIsom m₀ (wtSpan b wt (-w))
      (fun _ hk => mapsTo_wtSpan_of_mem_flagLevi hk (-w))).toLinearEquiv
    let T₂ := (specPRestrictIsom m₀ (wtSpan b wt w)
      (fun _ hk => mapsTo_wtSpan_of_mem_flagLevi hk w)).toLinearEquiv
    let S₁ := (specPRestrictIsom m (wtSpan b wt (-w))
      (fun _ hk => mapsTo_wtSpan_of_mem_flagLevi hk (-w))).toLinearEquiv
    let S₂ := (specPRestrictIsom m (wtSpan b wt w)
      (fun _ hk => mapsTo_wtSpan_of_mem_flagLevi hk w)).toLinearEquiv
    obtain ⟨ψ, hBψ, hTψ⟩ := exists_dual_intertwine_of_nondegenerate_pairing (B := B) (B' := B)
      hBl hBr hBl hBr (φ (-w) (by omega)) T₁ T₂ S₁ S₂
      (fun u v => polarBilin_specP_field m₀.val u.val v.val)
      (fun u v => polarBilin_specP_field m.val u.val v.val)
      (fun u => Subtype.ext (hφ (-w) (by omega) u))
    exact ⟨ψ, hBψ, fun v => congrArg Subtype.val (hTψ v)⟩
  choose ψ hψ_pair hψ_int using hneg
  let ew (w : ℤ) : wtSpan b wt w ≃ₗ[K] wtSpan b wt w :=
    if hw : 0 < w then φ w hw else if hw' : w < 0 then ψ w hw' else LinearEquiv.refl K _
  have hφ_congr : ∀ {a c : ℤ} (ha : 0 < a) (hc : 0 < c) (heq : a = c) (z : wtSpan b wt a),
      (φ a ha z).val = (φ c hc ⟨z.val, heq ▸ z.property⟩).val := by
    rintro a _ ha hc rfl z; rfl
  refine exists_offZero_isometry_of_family ew (fun w u hw => ?_) (fun w₁ w₂ u v hw₁ hw₂ => ?_)
  · dsimp only [ew]
    split_ifs with h1 h2
    · exact hφ w h1 u
    · exact hψ_int w h2 u
    · omega
  · by_cases hsum : w₁ + w₂ = 0
    · have hw₂eq : w₂ = -w₁ := by omega
      subst hw₂eq
      rcases lt_or_gt_of_ne hw₁ with hlt | hgt
      · have hpos' : 0 < -w₁ := by omega
        have he1 : ew w₁ u = ψ w₁ hlt u := by
          dsimp only [ew]; rw [dite_eq_right (by omega), dite_eq_left hlt]
        have he2 : ew (-w₁) v = φ (-w₁) hpos' v := by
          dsimp only [ew]; rw [dite_eq_left hpos']
        rw [he1, he2, polarBilin_comm_field, hψ_pair w₁ hlt v u, polarBilin_comm_field]
      · have hneg' : -w₁ < 0 := by omega
        have he1 : ew w₁ u = φ w₁ hgt u := by
          dsimp only [ew]; rw [dite_eq_left hgt]
        have he2 : ew (-w₁) v = ψ (-w₁) hneg' v := by
          dsimp only [ew]; rw [dite_eq_right (by omega), dite_eq_left hneg']
        rw [he1, he2]
        have := hψ_pair (-w₁) hneg' ⟨u.val, by rw [neg_neg]; exact u.property⟩ v
        rw [hφ_congr (by omega) hgt (neg_neg w₁)] at this
        exact this
    · rw [polarBilin_wtSpan_eq_zero hs hsum (ew w₁ u).property (ew w₂ v).property,
        polarBilin_wtSpan_eq_zero hs hsum u.property v.property]

/-- Given an orthogonal splitting `V ≃ H × V₀` preserved by `T₀, T ∈ O(V)` that are conjugate
on `V` and intertwined on `H` by `eH`, equivariant Witt cancellation yields `e₀` intertwining
`T₀|_{V₀}` and `T|_{V₀}`. -/
private theorem exists_zero_isometry_of_split
    {H V₀ : Submodule K V} (hQ_H : (Q.restrict H).Nondegenerate)
    (hQ_V₀ : (Q.restrict V₀).Nondegenerate)
    (ιHV : Q.IsometryEquiv ((Q.restrict H).prod (Q.restrict V₀)))
    (hι_symm : ∀ p : H × V₀, ιHV.symm p = p.1.val + p.2.val)
    {T₀ T : Q.IsometryEquiv Q}
    (TH₀ TH₁ : (Q.restrict H).IsometryEquiv (Q.restrict H))
    (T₁ T₂ : (Q.restrict V₀).IsometryEquiv (Q.restrict V₀))
    (hTH₀ : ∀ h : H, (TH₀ h).val = T₀ h.val)
    (hTH₁ : ∀ h : H, (TH₁ h).val = T h.val)
    (hT₁ : ∀ v : V₀, (T₁ v).val = T₀ v.val)
    (hT₂ : ∀ v : V₀, (T₂ v).val = T v.val)
    (hTH₀_ss : Module.End.IsSemisimple (TH₀.toLinearEquiv : Module.End K H))
    (hT₁_ss : Module.End.IsSemisimple (T₁.toLinearEquiv : Module.End K V₀))
    (hT₂_ss : Module.End.IsSemisimple (T₂.toLinearEquiv : Module.End K V₀))
    (E_conj : Q.IsometryEquiv Q) (hE_conj : ∀ v, E_conj (T₀ v) = T (E_conj v))
    (eH : (Q.restrict H).IsometryEquiv (Q.restrict H))
    (heH : ∀ h : H, eH (TH₀ h) = TH₁ (eH h)) :
    ∃ e₀ : (Q.restrict V₀).IsometryEquiv (Q.restrict V₀), ∀ v : V₀, e₀ (T₁ v) = T₂ (e₀ v) := by
  let E_prod : ((Q.restrict H).prod (Q.restrict V₀)).IsometryEquiv
      ((Q.restrict H).prod (Q.restrict V₀)) :=
    ιHV.symm.trans (E_conj.trans ιHV)
  have hE_prod_int : ∀ p : H × V₀,
      E_prod (TH₀ p.1, T₁ p.2) = (TH₁ (E_prod p).1, T₂ (E_prod p).2) := fun p => by
    apply ιHV.symm.injective
    change ιHV.symm (ιHV (E_conj (ιHV.symm (TH₀ p.1, T₁ p.2)))) =
      ιHV.symm (TH₁ (E_prod p).1, T₂ (E_prod p).2)
    rw [ιHV.symm_apply_apply, hι_symm, hι_symm, hTH₀, hT₁, hTH₁, hT₂, ← map_add, hE_conj,
      ← map_add]
    congr 1
    rw [← hι_symm, ← hι_symm]
    exact (ιHV.symm_apply_apply (E_conj (ιHV.symm p))).symm
  let E := E_prod.trans (prodCongrIsom eH.symm (QuadraticMap.IsometryEquiv.refl (Q.restrict V₀)))
  have hE_int : ∀ p : H × V₀, E (TH₀ p.1, T₁ p.2) = (TH₀ (E p).1, T₂ (E p).2) := fun p => by
    have heH_symm : ∀ h : H, eH.symm (TH₁ h) = TH₀ (eH.symm h) := fun h => by
      apply eH.injective
      change eH (eH.symm (TH₁ h)) = eH (TH₀ (eH.symm h))
      rw [eH.apply_symm_apply, heH, eH.apply_symm_apply]
    have hEa : ∀ q : H × V₀, E q = (eH.symm (E_prod q).1, (E_prod q).2) := fun _ => rfl
    rw [hEa, hEa, hE_prod_int p, heH_symm]
  exact exists_isometryEquiv_intertwine_of_prod hQ_H hQ_V₀ hQ_V₀
    TH₀ T₁ T₂ hTH₀_ss hT₁_ss hT₂_ss E hE_int

/-- Given two elements `m₀, m ∈ flagLevi b wt` conjugate to the same semisimple `x ∈ GSpin(V)`
whose restrictions to every positive weight space have equal characteristic polynomials, there is
a weight-preserving isometry `e ∈ O(V)` conjugating `P(m₀)` to `P(m)`. -/
private theorem exists_weight_preserving_isometry_of_charpoly_eq (hQ : IsNondeg Q)
    {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (hs : IsFlagSplitting Fl b wt) {x : GSpin Q}
    (hx : Module.End.IsSemisimple (specP Q x : Module.End K V))
    {m₀ m : ↥(flagLevi (Q := Q) b wt)} {g₀ g : GSpin Q}
    (hg₀ : g₀ * x * g₀⁻¹ = m₀.val) (hg : g * x * g⁻¹ = m.val)
    (hcp : ∀ w : ℤ, 0 < w →
      ((specP Q m₀.val : Module.End K V).restrict
        (mapsTo_wtSpan_of_mem_flagLevi m₀.property w)).charpoly =
      ((specP Q m.val : Module.End K V).restrict
        (mapsTo_wtSpan_of_mem_flagLevi m.property w)).charpoly) :
    ∃ e : Q.IsometryEquiv Q,
      (∀ w : ℤ, (e.toLinearEquiv : Module.End K V) ∘ₗ wtProj b wt w =
        wtProj b wt w ∘ₗ (e.toLinearEquiv : Module.End K V)) ∧
      ∀ v, e (specP Q m₀.val v) = specP Q m.val (e v) := by
  have hss_conj : ∀ {k y : GSpin Q}, k * x * k⁻¹ = y →
      Module.End.IsSemisimple (specP Q y : Module.End K V) := by
    intro k y hky
    refine (LinearEquiv.isSemisimple_iff (specP Q x : Module.End K V)
      (specP Q y : Module.End K V) (specP Q k) ?_).1 hx
    ext v
    change specP Q k (specP Q x v) = specP Q y (specP Q k v)
    rw [← hky, specP_mul_apply, specP_mul_apply, ← specP_mul_apply k⁻¹, inv_mul_cancel, map_one]
    rfl
  have hm₀_ss := hss_conj hg₀
  have hm_ss := hss_conj hg
  obtain ⟨eH, heH_wt, heH_int_val⟩ := exists_offZero_isometry hQ hs hm₀_ss hm_ss hcp
  let ιHV := splitZeroIsom hs
  have hQ_nd_eq : ∀ u : V, (∀ y : V, Q.polarBilin u y = 0) → u = 0 := fun u hu => by
    refine (isNondeg_iff Q).1 hQ u fun y => ?_
    have h2 : (2 : K) * bform Q u y = 0 := by rw [← polar_eq_two_mul_bform]; exact hu y
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hQ_H : (Q.restrict (LinearMap.ker (wtProj b wt 0))).Nondegenerate := by
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
      LinearMap.ker_eq_bot']
    intro u hu
    apply Subtype.ext
    refine hQ_nd_eq u.val fun y => ?_
    have hy : y = (ιHV y).1.val + (ιHV y).2.val := (ιHV.symm_apply_apply y).symm
    rw [hy, map_add]
    have h1 : Q.polarBilin u.val (ιHV y).1.val = 0 := LinearMap.congr_fun hu (ιHV y).1
    have h2 : Q.polarBilin u.val (ιHV y).2.val = 0 := by
      rw [← sum_wtProj_eq_self (b := b) (wt := wt) u.val, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : w = 0
      · subst hw; rw [show wtProj b wt 0 u.val = 0 from u.property, map_zero, LinearMap.zero_apply]
      · exact polarBilin_wtSpan_eq_zero hs (by omega) (wtProj_mem_wtSpan b wt w u.val)
          (ιHV y).2.property
    rw [h1, h2, add_zero]
  have hQ_V₀ : (Q.restrict (wtSpan b wt 0)).Nondegenerate := by
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
      LinearMap.ker_eq_bot']
    intro u hu
    exact polarBilin_wtSpan_nondeg hQ hs 0 u fun v =>
      LinearMap.congr_fun hu ⟨v.val, by simp⟩
  let T₀ : Q.IsometryEquiv Q :=
    { toLinearEquiv := specP Q m₀.val, map_app' := specP_isometry m₀.val }
  let T : Q.IsometryEquiv Q :=
    { toLinearEquiv := specP Q m.val, map_app' := specP_isometry m.val }
  let E_conj : Q.IsometryEquiv Q :=
    { toLinearEquiv := specP Q (g * g₀⁻¹), map_app' := specP_isometry (g * g₀⁻¹) }
  have hE_conj_int : ∀ v : V, E_conj (T₀ v) = T (E_conj v) := fun v => by
    change specP Q (g * g₀⁻¹) (specP Q m₀.val v) = specP Q m.val (specP Q (g * g₀⁻¹) v)
    rw [← specP_mul_apply, ← specP_mul_apply, ← hg₀, ← hg]
    have hgrp : g * g₀⁻¹ * (g₀ * x * g₀⁻¹) = g * x * g⁻¹ * (g * g₀⁻¹) := by group
    rw [hgrp]
  let TH₀ := specPRestrictIsom m₀ (LinearMap.ker (wtProj b wt 0))
    (fun _ hk => mapsTo_ker_wtProj_of_mem_flagLevi hk 0)
  let TH₁ := specPRestrictIsom m (LinearMap.ker (wtProj b wt 0))
    (fun _ hk => mapsTo_ker_wtProj_of_mem_flagLevi hk 0)
  let T₁ := specPRestrictIsom m₀ (wtSpan b wt 0)
    (fun _ hk => mapsTo_wtSpan_of_mem_flagLevi hk 0)
  let T₂ := specPRestrictIsom m (wtSpan b wt 0)
    (fun _ hk => mapsTo_wtSpan_of_mem_flagLevi hk 0)
  have hTH₀_ss : Module.End.IsSemisimple (TH₀.toLinearEquiv.toLinearMap) := by
    have h : TH₀.toLinearEquiv.toLinearMap =
        (specP Q m₀.val : Module.End K V).restrict
          (mapsTo_ker_wtProj_of_mem_flagLevi m₀.property 0) :=
      LinearMap.ext fun _ => rfl
    rw [h]
    exact isSemisimple_restrict_sub hm₀_ss (mapsTo_ker_wtProj_of_mem_flagLevi m₀.property 0)
  have hT₁_ss : Module.End.IsSemisimple (T₁.toLinearEquiv.toLinearMap) := by
    have h : T₁.toLinearEquiv.toLinearMap =
        (specP Q m₀.val : Module.End K V).restrict
          (mapsTo_wtSpan_of_mem_flagLevi m₀.property 0) :=
      LinearMap.ext fun _ => rfl
    rw [h]
    exact isSemisimple_restrict_sub hm₀_ss (mapsTo_wtSpan_of_mem_flagLevi m₀.property 0)
  have hT₂_ss : Module.End.IsSemisimple (T₂.toLinearEquiv.toLinearMap) := by
    have h : T₂.toLinearEquiv.toLinearMap =
        (specP Q m.val : Module.End K V).restrict
          (mapsTo_wtSpan_of_mem_flagLevi m.property 0) :=
      LinearMap.ext fun _ => rfl
    rw [h]
    exact isSemisimple_restrict_sub hm_ss (mapsTo_wtSpan_of_mem_flagLevi m.property 0)
  obtain ⟨e₀, he₀⟩ := exists_zero_isometry_of_split hQ_H hQ_V₀ ιHV (fun _ => rfl)
    TH₀ TH₁ T₁ T₂ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hTH₀_ss hT₁_ss hT₂_ss E_conj hE_conj_int eH (fun h => Subtype.ext (heH_int_val h))
  let e : Q.IsometryEquiv Q := ιHV.trans ((prodCongrIsom eH e₀).trans ιHV.symm)
  have he_app : ∀ v : V, e v = (eH (ιHV v).1).val + (e₀ (ιHV v).2).val := fun _ => rfl
  refine ⟨e, wtProj_comp_of_isHomog fun j => ?_, fun v => ?_⟩
  · rw [isHomog_iff_mem_wtSpan]
    by_cases hj : wt j = 0
    · have hbj : b j ∈ wtSpan b wt 0 := hj ▸ basis_mem_wtSpan j
      have hι : ιHV (b j) = (0, ⟨b j, hbj⟩) := Prod.ext
        (Subtype.ext (by
          change b j - wtProj b wt 0 (b j) = 0
          rw [wtProj_apply_of_mem_wtSpan hbj, ite_eq_left rfl, sub_self]))
        (Subtype.ext (by
          change wtProj b wt 0 (b j) = b j
          rw [wtProj_apply_of_mem_wtSpan hbj, ite_eq_left rfl]))
      change e (b j) ∈ wtSpan b wt (wt j)
      rw [he_app, hι, map_zero, Submodule.coe_zero, zero_add, hj]
      exact (e₀ ⟨b j, hbj⟩).property
    · have hbjH : b j ∈ LinearMap.ker (wtProj b wt 0) := by
        rw [LinearMap.mem_ker, wtProj_apply_of_mem_wtSpan (basis_mem_wtSpan j), ite_eq_right hj]
      have hι : ιHV (b j) = (⟨b j, hbjH⟩, 0) := Prod.ext
        (Subtype.ext (by
          change b j - wtProj b wt 0 (b j) = b j
          rw [show wtProj b wt 0 (b j) = 0 from hbjH, sub_zero]))
        (Subtype.ext (by change wtProj b wt 0 (b j) = 0; exact hbjH))
      change e (b j) ∈ wtSpan b wt (wt j)
      rw [he_app, hι, map_zero, Submodule.coe_zero, add_zero]
      exact heH_wt (wt j) hj ⟨b j, hbjH⟩ (basis_mem_wtSpan j)
  · have hι1 : ιHV (specP Q m₀.val v) = (TH₀ (ιHV v).1, T₁ (ιHV v).2) := by
      apply ιHV.symm.injective
      change ιHV.symm (ιHV (specP Q m₀.val v)) =
        specP Q m₀.val (ιHV v).1.val + specP Q m₀.val (ιHV v).2.val
      rw [ιHV.symm_apply_apply, ← map_add]
      congr 1
      exact (ιHV.symm_apply_apply v).symm
    rw [he_app, hι1, heH_int_val, congrArg Subtype.val (he₀ (ιHV v).2), he_app, map_add]
    rfl

/-- **Finiteness of `X^M(x)` in a single `GSpin(V)` factor**: for a semisimple `x ∈ GSpin(V)`
over a field of characteristic `0` and a flag splitting `(b, wt)`, there are only finitely many
`M`-conjugacy classes in `M ∩ GSpin(V)·x`, where `M = flagLevi b wt`.

Proof: for `m ∈ M` conjugate to `x`, the characteristic polynomial of `P(m)` on each positive
weight space `V_w` (`1 ≤ w ≤ len`) divides the fixed polynomial `charpoly(P(x))`, so only finitely
many tuples of characteristic polynomials occur.  Within one fibre, two elements have `GL(V_w)`-
conjugate restrictions on each `V_w` (`w > 0`, by semisimplicity and equal characteristic
polynomial), extending via contragredients to an isometry on `⨁_{w ≠ 0} V_w`, and then equivariant
Witt cancellation (`exists_isometryEquiv_intertwine_of_prod`) conjugates their restrictions on
`V_0` as well.  Lifting the resulting weight-preserving isometry to `M` splits each fibre into at
most two `SO`-classes (by determinant `±1`), and comparing `det(z ↦ m z)` on `C(V)` bounds the
central scalar ambiguity to the `N`-th roots of unity (`N = dim C(V)`). -/
theorem finite_relConjClasses_flagLevi (hQ : IsNondeg Q) {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (hs : IsFlagSplitting Fl b wt) {x : GSpin Q}
    (hx : Module.End.IsSemisimple (specP Q x : Module.End K V)) :
    (relConjClasses (flagLevi (Q := Q) b wt) ⊤ x).Finite := by
  classical
  set M := flagLevi (Q := Q) b wt
  set P : K[X] := (specP Q x : Module.End K V).charpoly
  set Wpos : Finset ℤ := (Finset.univ.image wt).filter (0 < ·)
  let resCP (m : ↥M) (w : ↥Wpos) : K[X] :=
    ((specP Q m.val : Module.End K V).restrict
      (mapsTo_wtSpan_of_mem_flagLevi m.property w.val)).charpoly
  -- Step 1: partition by the tuple of characteristic polynomials on positive weight spaces
  set DivSet : Set K[X] := {d : K[X] | d.Monic ∧ d ∣ P}
  have hDivFin : DivSet.Finite := finite_monic_dvd (LinearMap.charpoly_monic _).ne_zero
  set Φ : Set (↥Wpos → K[X]) := Set.pi Set.univ fun _ => DivSet
  have hΦFin : Φ.Finite := Set.Finite.pi fun _ => hDivFin
  let fibre (φ : ↥Wpos → K[X]) : Set (ConjClasses ↥M) :=
    {c | ∃ m : ↥M, ConjClasses.mk m = c ∧ (∀ w : ↥Wpos, resCP m w = φ w) ∧
      ∃ g : GSpin Q, g * x * g⁻¹ = m.val}
  have hsub : relConjClasses M ⊤ x ⊆ ⋃ φ ∈ Φ, fibre φ := by
    rintro c ⟨m, rfl, g, -, hgm⟩
    refine Set.mem_biUnion ?_ ⟨m, rfl, fun _ => rfl, g, hgm⟩
    intro w _
    refine ⟨LinearMap.charpoly_monic _, ?_⟩
    have hPeq : (specP Q m.val : Module.End K V).charpoly = P := by
      have hconj : (specP Q g).conj (specP Q x : Module.End K V) =
          (specP Q m.val : Module.End K V) := by
        ext v
        change specP Q g (specP Q x ((specP Q g).symm v)) = specP Q m.val v
        have hsymm : (specP Q g).symm v = specP Q g⁻¹ v := by
          apply (specP Q g).injective
          rw [LinearEquiv.apply_symm_apply, specP_inv_apply_apply]
        rw [hsymm, ← specP_mul_apply, ← specP_mul_apply, hgm]
      rw [← hconj, LinearEquiv.charpoly_conj]
    rw [← hPeq]
    exact ⟨_, LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (wtSpan b wt w.val)
      (specP Q m.val : Module.End K V) (mapsTo_wtSpan_of_mem_flagLevi m.property w.val)⟩
  refine (hΦFin.biUnion fun φ _ => ?_).subset hsub
  -- Step 2: finiteness of each fibre via equivariant Witt cancellation + lifting + scalar bound
  rcases (fibre φ).eq_empty_or_nonempty with hemp | ⟨_, m₀, rfl, hm₀_cp, g₀, hg₀⟩
  · rw [hemp]; exact Set.finite_empty
  have hcp_all : ∀ {m : ↥M}, (∀ w : ↥Wpos, resCP m w = φ w) → ∀ w : ℤ, 0 < w →
      ((specP Q m₀.val : Module.End K V).restrict
        (mapsTo_wtSpan_of_mem_flagLevi m₀.property w)).charpoly =
      ((specP Q m.val : Module.End K V).restrict
        (mapsTo_wtSpan_of_mem_flagLevi m.property w)).charpoly := by
    intro m hm_cp w hw
    by_cases hwmem : w ∈ Wpos
    · exact (hm₀_cp ⟨w, hwmem⟩).trans (hm_cp ⟨w, hwmem⟩).symm
    · have hbot : wtSpan b wt w = ⊥ := by
        by_contra hne
        obtain ⟨j, hj⟩ := exists_wt_eq_of_wtSpan_ne_bot hne
        exact hwmem (Finset.mem_filter.2 ⟨hj ▸ Finset.mem_image_of_mem wt (Finset.mem_univ j), hw⟩)
      have : Subsingleton (wtSpan b wt w) := by
        refine ⟨fun u v => Subtype.ext ?_⟩
        have hu : u.val = 0 := by rw [← Submodule.mem_bot (R := K), ← hbot]; exact u.property
        have hv : v.val = 0 := by rw [← Submodule.mem_bot (R := K), ← hbot]; exact v.property
        rw [hu, hv]
      congr 1; exact Subsingleton.elim _ _
  -- Step 3: split by determinant `±1` using a second base point `m₁ ∈ M`
  let isWtPres (r : Q.IsometryEquiv Q) : Prop :=
    ∀ w : ℤ, (r.toLinearEquiv : Module.End K V) ∘ₗ wtProj b wt w =
      wtProj b wt w ∘ₗ (r.toLinearEquiv : Module.End K V)
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ↥M, ∀ r : Q.IsometryEquiv Q, isWtPres r →
      LinearMap.det (r.toLinearEquiv : Module.End K V) = -1 →
      ∃ k : ↥M, ∀ v, specP Q (k * m₁ * k⁻¹).val v = r (specP Q m₀.val (r.symm v)) := by
    by_cases hr : ∃ r : Q.IsometryEquiv Q, isWtPres r ∧
        LinearMap.det (r.toLinearEquiv : Module.End K V) = -1
    · obtain ⟨r₀, hr₀_wt, hr₀_det⟩ := hr
      have hr₀_inv_wt : ∀ w : ℤ, (r₀.symm.toLinearEquiv : Module.End K V) ∘ₗ wtProj b wt w =
          wtProj b wt w ∘ₗ (r₀.symm.toLinearEquiv : Module.End K V) := fun w => by
        ext v
        apply r₀.injective
        change r₀ (r₀.symm (wtProj b wt w v)) = r₀ (wtProj b wt w (r₀.symm v))
        have h := LinearMap.congr_fun (hr₀_wt w) (r₀.symm v)
        change r₀ (wtProj b wt w (r₀.symm v)) = wtProj b wt w (r₀ (r₀.symm v)) at h
        rw [r₀.apply_symm_apply, h, r₀.apply_symm_apply]
      obtain ⟨m₁_raw, hm₁_spec⟩ := gspin_specP_surjective_SO Q hQ
        ((r₀.toLinearEquiv.symm.trans (specP Q m₀.val)).trans r₀.toLinearEquiv)
        (fun v => by
          change Q (r₀ (specP Q m₀.val (r₀.symm v))) = Q v
          rw [r₀.map_app, specP_isometry, r₀.symm.map_app])
        (by rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, LinearMap.det_conj, det_specP])
      have hm₁_mem : m₁_raw ∈ M := fun w => by
        ext v
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [hm₁_spec]
        change r₀ (specP Q m₀.val (r₀.symm (wtProj b wt w v))) =
          wtProj b wt w (r₀ (specP Q m₀.val (r₀.symm v)))
        have h1 : r₀.symm (wtProj b wt w v) = wtProj b wt w (r₀.symm v) :=
          LinearMap.congr_fun (hr₀_inv_wt w) v
        have h2 : specP Q m₀.val (wtProj b wt w (r₀.symm v)) =
            wtProj b wt w (specP Q m₀.val (r₀.symm v)) :=
          LinearMap.congr_fun (m₀.property w) (r₀.symm v)
        have h3 : r₀ (wtProj b wt w (specP Q m₀.val (r₀.symm v))) =
            wtProj b wt w (r₀ (specP Q m₀.val (r₀.symm v))) :=
          LinearMap.congr_fun (hr₀_wt w) (specP Q m₀.val (r₀.symm v))
        rw [h1, h2, h3]
      have hdet₀ : LinearMap.det (r₀.toLinearEquiv.symm : Module.End K V) = -1 := by
        have := LinearMap.det_comp (r₀.toLinearEquiv : Module.End K V) r₀.toLinearEquiv.symm
        rw [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
          LinearMap.det_id, hr₀_det] at this
        linear_combination this
      refine ⟨⟨m₁_raw, hm₁_mem⟩, fun r hr_wt hr_det => ?_⟩
      obtain ⟨k_raw, hk_spec⟩ :=
        gspin_specP_surjective_SO Q hQ (r₀.toLinearEquiv.symm.trans r.toLinearEquiv)
        (fun v => by
          change Q (r (r₀.symm v)) = Q v
          rw [r.map_app, r₀.symm.map_app])
        (by rw [LinearEquiv.coe_trans, LinearMap.det_comp, hr_det, hdet₀]; norm_num)
      have hk_mem : k_raw ∈ M := fun w => by
        have hspec : (specP Q k_raw : Module.End K V) =
            (r.toLinearEquiv : Module.End K V) ∘ₗ (r₀.symm.toLinearEquiv : Module.End K V) := by
          rw [hk_spec]; rfl
        rw [hspec, LinearMap.comp_assoc, hr₀_inv_wt w, ← LinearMap.comp_assoc, hr_wt w,
          LinearMap.comp_assoc]
      have hki : ∀ v, specP Q k_raw⁻¹ v = r₀ (r.symm v) := fun v => by
        apply (specP Q k_raw).injective
        rw [specP_inv_apply_apply, hk_spec]
        change v = r (r₀.symm (r₀ (r.symm v)))
        rw [QuadraticMap.IsometryEquiv.symm_apply_apply,
          QuadraticMap.IsometryEquiv.apply_symm_apply]
      refine ⟨⟨k_raw, hk_mem⟩, fun v => ?_⟩
      change specP Q (k_raw * m₁_raw * k_raw⁻¹) v = _
      rw [specP_mul_apply, specP_mul_apply, hki, hm₁_spec, hk_spec]
      change r (r₀.symm (r₀ (specP Q m₀.val (r₀.symm (r₀ (r.symm v)))))) = _
      rw [QuadraticMap.IsometryEquiv.symm_apply_apply, QuadraticMap.IsometryEquiv.symm_apply_apply]
    · exact ⟨m₀, fun r hr_wt hr_det => absurd ⟨r, hr_wt, hr_det⟩ hr⟩
  -- Step 4: bound the central scalar via `det(mulLeft)` on `C(V)`
  set D : GSpin Q → K := fun y =>
    LinearMap.det (LinearMap.mulLeft K ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
  set N := finrank K (CliffordAlgebra Q)
  have hN : 0 < N := Module.finrank_pos
  have hD0 : ∀ y, D y ≠ 0 := fun y h0 => by
    have := det_mulLeft_mul_inv_field (Q := Q) y
    change D y * _ = 1 at this
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  let sc : K → ↥M := fun c =>
    if h : c = 0 then 1 else ⟨scalarGSpin Q (Units.mk0 c h), scalarGSpin_mem_flagLevi b wt _⟩
  refine Set.Finite.subset ((Set.toFinite ({m₀, m₁} : Set ↥M)).biUnion fun mb _ =>
    (((Polynomial.nthRoots N (D x * (D mb.val)⁻¹)).toFinset.finite_toSet).image
      fun c => ConjClasses.mk (mb * sc c))) ?_
  rintro _ ⟨m, rfl, hm_cp, g, hg⟩
  obtain ⟨e, he_wt, he_int⟩ := exists_weight_preserving_isometry_of_charpoly_eq hQ hs hx hg₀ hg
    (hcp_all hm_cp)
  obtain ⟨mb, hmb, k, hk⟩ : ∃ mb ∈ ({m₀, m₁} : Set ↥M), ∃ k : ↥M,
      specP Q (k * mb * k⁻¹).val = specP Q m.val := by
    rcases det_isometryEquiv_eq_one_or hQ e with hd | hd
    · obtain ⟨k_raw, hk_spec⟩ := gspin_specP_surjective_SO Q hQ e.toLinearEquiv e.map_app hd
      have hk_mem : k_raw ∈ M := fun w => by
        have hspec : (specP Q k_raw : Module.End K V) = (e.toLinearEquiv : Module.End K V) := by
          rw [hk_spec]
        rw [hspec]; exact he_wt w
      have hki : ∀ v, specP Q k_raw⁻¹ v = e.symm v := fun v => by
        apply (specP Q k_raw).injective
        rw [specP_inv_apply_apply, hk_spec]
        exact (e.apply_symm_apply v).symm
      refine ⟨m₀, Or.inl rfl, ⟨k_raw, hk_mem⟩, LinearEquiv.ext fun v => ?_⟩
      change specP Q (k_raw * m₀.val * k_raw⁻¹) v = specP Q m.val v
      rw [specP_mul_apply, specP_mul_apply, hki, hk_spec]
      change e (specP Q m₀.val (e.symm v)) = _
      rw [he_int, e.apply_symm_apply]
    · obtain ⟨k, hk⟩ := hm₁ e he_wt hd
      exact ⟨m₁, Or.inr rfl, k, LinearEquiv.ext fun v => by
        rw [hk v, he_int, e.apply_symm_apply]⟩
  have hker : ((k * mb * k⁻¹).val)⁻¹ * m.val ∈ (specP Q).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hk, inv_mul_cancel]
  rw [ker_specP hQ] at hker
  obtain ⟨c, hc⟩ := hker
  have hm_eq : m = k * (mb * ⟨scalarGSpin Q c, scalarGSpin_mem_flagLevi b wt c⟩) * k⁻¹ := by
    apply Subtype.ext
    change m.val = k.val * (mb.val * scalarGSpin Q c) * k.val⁻¹
    have hcen : k.val⁻¹ * scalarGSpin Q c = scalarGSpin Q c * k.val⁻¹ :=
      Subgroup.mem_center_iff.mp (scalarGSpin_mem_center Q c) k.val⁻¹
    calc m.val = (k * mb * k⁻¹).val * (((k * mb * k⁻¹).val)⁻¹ * m.val) := by group
      _ = k.val * mb.val * (k.val⁻¹ * scalarGSpin Q c) := by
            rw [hc]; simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
      _ = k.val * (mb.val * scalarGSpin Q c) * k.val⁻¹ := by
            rw [hcen]; group
  have hDc : D m.val = (c : K) ^ N * D mb.val := by
    have hm1 : m.val = k.val * (mb.val * scalarGSpin Q c) * k.val⁻¹ := congrArg Subtype.val hm_eq
    rw [hm1]
    exact (det_mulLeft_conj_field k.val _).trans (det_mulLeft_mul_scalar_field mb.val c)
  have hDm : D m.val = D x := by rw [← hg]; exact det_mulLeft_conj_field g x
  refine Set.mem_biUnion hmb ⟨(c : K), ?_, ?_⟩
  · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hN, ← hDm, hDc,
      mul_inv_cancel_right₀ (hD0 _)]
  · simp only [sc, Units.ne_zero, dite_false, Units.mk0_val]
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    exact ⟨k, hm_eq.symm⟩

end OneFactorFinite

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace FlagLeviDatum

variable {d : GGPData F} (L : d.FlagLeviDatum)

/-- **`X^M(x)` is finite for every semisimple `x ∈ G(F)`**: `X^M(x)` embeds into the product of
the corresponding relative conjugacy class sets in the `W` and `V` factors, each finite by
`finite_relConjClasses_flagLevi`. -/
theorem finite_relConjClasses_of_isSS {x : ↥d.G}
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) :
    (relConjClasses L.Mamb d.G (x : d.ambientˣ)).Finite := by
  have hxW_ss : IsSS F (((d.fst x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :=
    isSS_algHom (AlgHom.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hx
  have hxV_ss : IsSS F (((d.snd x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) :=
    isSS_algHom (AlgHom.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hx
  have hxW : Module.End.IsSemisimple (specP d.QW (d.fst x) : Module.End F (Fin d.m → F)) :=
    isSemisimple_specP_of_isSS d.QW (d.fst x) hxW_ss
  have hxV : Module.End.IsSemisimple (specP d.QV (d.snd x) : Module.End F d.V) :=
    isSemisimple_specP_of_isSS d.QV (d.snd x) hxV_ss
  have hfinW := finite_relConjClasses_flagLevi d.nondeg L.hsW hxW
  have hfinV := finite_relConjClasses_flagLevi d.nondeg_QV L.hsV hxV
  set MW := flagLevi (Q := d.QW) L.bW L.wtW
  set MV := flagLevi (Q := d.QV) L.bV L.wtV
  let toProd : ↥L.Mamb ≃* ↥MW × ↥MV :=
    { toFun := fun m =>
        (⟨d.fst ⟨m.val, L.Mamb_le m.property⟩, by
            obtain ⟨g, hg, hgm⟩ := m.property
            have heq : (⟨m.val, L.Mamb_le m.property⟩ : ↥d.G) = g := Subtype.ext hgm.symm
            rw [heq]; exact hg.1⟩,
         ⟨d.snd ⟨m.val, L.Mamb_le m.property⟩, by
            obtain ⟨g, hg, hgm⟩ := m.property
            have heq : (⟨m.val, L.Mamb_le m.property⟩ : ↥d.G) = g := Subtype.ext hgm.symm
            rw [heq]; exact hg.2⟩)
      invFun := fun p =>
        ⟨(d.pair (p.1.val, p.2.val) : d.ambientˣ),
          ⟨d.pair (p.1.val, p.2.val), ⟨p.1.property, p.2.property⟩, rfl⟩⟩
      left_inv := fun m => Subtype.ext (Units.ext (Prod.ext rfl rfl))
      right_inv := fun p => Prod.ext (Subtype.ext (Subtype.ext (Units.ext rfl)))
        (Subtype.ext (Subtype.ext (Units.ext rfl)))
      map_mul' := fun m₁ m₂ => Prod.ext
        (Subtype.ext (by
          change d.fst (⟨m₁.val, L.Mamb_le m₁.property⟩ * ⟨m₂.val, L.Mamb_le m₂.property⟩) =
            d.fst ⟨m₁.val, L.Mamb_le m₁.property⟩ * d.fst ⟨m₂.val, L.Mamb_le m₂.property⟩
          rw [map_mul]))
        (Subtype.ext (by
          change d.snd (⟨m₁.val, L.Mamb_le m₁.property⟩ * ⟨m₂.val, L.Mamb_le m₂.property⟩) =
            d.snd ⟨m₁.val, L.Mamb_le m₁.property⟩ * d.snd ⟨m₂.val, L.Mamb_le m₂.property⟩
          rw [map_mul])) }
  let Φ : ConjClasses ↥L.Mamb → ConjClasses ↥MW × ConjClasses ↥MV :=
    fun c => (ConjClasses.map ((MonoidHom.fst ↥MW ↥MV).comp toProd.toMonoidHom) c,
              ConjClasses.map ((MonoidHom.snd ↥MW ↥MV).comp toProd.toMonoidHom) c)
  have hΦ_inj : Function.Injective Φ := by
    intro c₁ c₂ h
    obtain ⟨m₁, rfl⟩ := ConjClasses.mk_surjective c₁
    obtain ⟨m₂, rfl⟩ := ConjClasses.mk_surjective c₂
    have h1 : ConjClasses.mk (toProd m₁).1 = ConjClasses.mk (toProd m₂).1 := congrArg Prod.fst h
    have h2 : ConjClasses.mk (toProd m₁).2 = ConjClasses.mk (toProd m₂).2 := congrArg Prod.snd h
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h1 h2
    obtain ⟨kW, hkW⟩ := h1
    obtain ⟨kV, hkV⟩ := h2
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    refine ⟨toProd.symm (kW, kV), toProd.injective ?_⟩
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    exact Prod.ext hkW hkV
  refine Set.Finite.of_finite_image ((hfinW.prod hfinV).subset ?_) hΦ_inj.injOn
  rintro _ ⟨c, ⟨m, rfl, g, hg, hgm⟩, rfl⟩
  have hgm' : (⟨g, hg⟩ : ↥d.G) * x * (⟨g, hg⟩ : ↥d.G)⁻¹ = ⟨m.val, L.Mamb_le m.property⟩ :=
    Subtype.ext hgm
  refine ⟨⟨(toProd m).1, rfl, d.fst ⟨g, hg⟩, trivial, ?_⟩,
          ⟨(toProd m).2, rfl, d.snd ⟨g, hg⟩, trivial, ?_⟩⟩
  · have := congrArg d.fst hgm'
    simpa [map_mul, map_inv, toProd] using this
  · have := congrArg d.snd hgm'
    simpa [map_mul, map_inv, toProd] using this

/-- **`X^M(x)` is finite for every regular semisimple `x ∈ G_reg(F)`** (van Dijk 1972, §5,
p. 237; Beuzart-Plessis, Astérisque 418, §3.4 (3.4.2), p. 70; Waldspurger, arXiv:0904.0314,
§2.3 (1), p. 14). -/
theorem finite_relConjClasses_of_mem_regularSet {x : ↥d.G}
    (hx : x ∈ regularSet d.G d.lie) :
    (relConjClasses L.Mamb d.G (x : d.ambientˣ)).Finite :=
  L.finite_relConjClasses_of_isSS hx.1

/-- `D^L(m) > 0` for `m ∈ M(F)`: the characteristic polynomial of `1 − Ad m` on `𝔩` is monic, so
its trailing coefficient is nonzero. -/
theorem weylDisc_lie_pos (m : ↥L.Mamb) : 0 < weylDisc L.lie (m : d.ambientˣ) := by
  sorry

/-- **Elements of `M(F)` that are regular in `G(F)` are regular in `M(F)`** (van Dijk,
Math. Ann. 199 (1972), Lemma 6(ii), p. 235): if `m ∈ M(F)` is `G(F)`-conjugate to
`x ∈ G_reg(F)`, then `m ∈ M_reg(F)`. -/
theorem mem_regularSet_of_conj_mem_regularSet {x : ↥d.G} (hx : x ∈ regularSet d.G d.lie)
    {m : ↥L.Mamb} {g : d.ambientˣ} (hg : g ∈ d.G)
    (hgm : g * (x : d.ambientˣ) * g⁻¹ = (m : d.ambientˣ)) :
    m ∈ regularSet L.Mamb L.lie := by
  sorry

/-- **No elliptic regular element is conjugate into a proper flag Levi subgroup** (used in
van Dijk's vanishing of induced characters on `G_{ell,reg}(F)`, Math. Ann. 199 (1972), Thm. 3,
p. 238; Thesis §3.5.3 (3.5.3.2)): for a proper flag pair, `X^M(x) = ∅` for every
`x ∈ G_{ell,reg}(F)`. -/
theorem relConjClasses_eq_empty_of_mem_ellRegSet (hprop : d.IsProperFlagPair L.FW L.FV)
    {x : ↥d.G} (hx : x ∈ d.ellRegSet) :
    relConjClasses L.Mamb d.G (x : d.ambientˣ) = ∅ := by
  sorry

end FlagLeviDatum

/-! ## 2. The induced function `i_M^G(θ^M)` and its basic properties -/

section IndFun

variable (d : GGPData F)

/-- **The induced function `i_M^G(θ^M)` on `G(F)`** (Thesis §3.5.3 (3.5.3.1); Beuzart-Plessis,
Astérisque 418, §3.4 (3.4.2), p. 70; Waldspurger, arXiv:0904.0314, §2.3 (1), p. 14; van Dijk,
Math. Ann. 199 (1972), Theorem 3, p. 238):

  `(i_M^G θ^M)(x) = D^G(x)^{-1/2} ∑_{c ∈ X^M(x)} D^M(x_c)^{1/2} θ^M(x_c)`,

where `X^M(x) = relConjClasses L.Mamb d.G x` is the set of `M(F)`-conjugacy classes of elements
of `M(F)` that are `G(F)`-conjugate to `x`, finite for every semisimple `x`
(`FlagLeviDatum.finite_relConjClasses_of_isSS`).  When `θ^M` is `M(F)`-conjugation-invariant on
`M(F) ∩ G(F)·x` (for instance, on `M_reg(F)` for `x ∈ G_reg(F)`), the summand does not depend on
the chosen representative `Quotient.out c` (`indFun_eq_sum_of_isConjInv`). -/
noncomputable def indFun (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ) (x : ↥d.G) : ℂ :=
  ((Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ))⁻¹ *
    ∑ᶠ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
      (Real.sqrt (weylDisc L.lie ((Quotient.out c : ↥L.Mamb) : d.ambientˣ)) : ℂ) *
        θM (Quotient.out c)

/-- The formula in the form of Thesis §3.5.3 (3.5.3.1) / Beuzart-Plessis §3.4 (3.4.2):
`D^G(x)^{1/2} (i_M^G θ^M)(x) = ∑_{c ∈ X^M(x)} D^M(x_c)^{1/2} θ^M(x_c)`. -/
theorem sqrt_weylDisc_mul_indFun (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ) (x : ↥d.G) :
    (Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ) * d.indFun L θM x =
      ∑ᶠ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
        (Real.sqrt (weylDisc L.lie ((Quotient.out c : ↥L.Mamb) : d.ambientˣ)) : ℂ) *
          θM (Quotient.out c) := by
  sorry

/-- **`i_M^G(θ^M)` is conjugation-invariant on `G(F)`** (Thesis §3.5.3; Waldspurger,
arXiv:0904.0314, §2.3, p. 14; van Dijk 1972, Theorem 3(i), p. 238). -/
theorem indFun_conj (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ) (g x : ↥d.G) :
    d.indFun L θM (g * x * g⁻¹) = d.indFun L θM x := by
  sorry

/-- `i_M^G(0) = 0`. -/
theorem indFun_zero (L : d.FlagLeviDatum) (x : ↥d.G) :
    d.indFun L 0 x = 0 := by
  sorry

/-- `i_M^G(a • θ^M) = a · i_M^G(θ^M)`. -/
theorem indFun_smul (L : d.FlagLeviDatum) (a : ℂ) (θM : ↥L.Mamb → ℂ) (x : ↥d.G) :
    d.indFun L (a • θM) x = a * d.indFun L θM x := by
  sorry

/-- `i_M^G(θ₁ + θ₂)(x) = i_M^G(θ₁)(x) + i_M^G(θ₂)(x)` at every semisimple `x ∈ G(F)`
(`FlagLeviDatum.finite_relConjClasses_of_isSS`). -/
theorem indFun_add_of_isSS (L : d.FlagLeviDatum) (θ₁ θ₂ : ↥L.Mamb → ℂ) {x : ↥d.G}
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) :
    d.indFun L (θ₁ + θ₂) x = d.indFun L θ₁ x + d.indFun L θ₂ x := by
  sorry

/-- `i_M^G(θ^M)(x) = 0` when no `G(F)`-conjugate of `x` lies in `M(F)` (`X^M(x) = ∅`). -/
theorem indFun_eq_zero_of_relConjClasses_eq_empty (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ)
    {x : ↥d.G} (hempty : relConjClasses L.Mamb d.G (x : d.ambientˣ) = ∅) :
    d.indFun L θM x = 0 := by
  sorry

/-- **`i_M^G(θ^M)` vanishes on `G_{ell,reg}(F)` for every proper Levi subgroup** (van Dijk 1972,
Theorem 3, p. 238; Thesis §3.5.3 (3.5.3.2)). -/
theorem indFun_eq_zero_of_mem_ellRegSet (L : d.FlagLeviDatum)
    (hprop : d.IsProperFlagPair L.FW L.FV) (θM : ↥L.Mamb → ℂ)
    {x : ↥d.G} (hx : x ∈ d.ellRegSet) :
    d.indFun L θM x = 0 := by
  sorry

/-- **Degenerate case `M = G` (empty flags)**: when both flags are empty (`M = G`, `𝔩 = 𝔤`) and
`θM` is `M`-conjugation-invariant on the conjugacy class of `x`, `indFun L θM x = θM x`. -/
theorem indFun_of_len_eq_zero (L : d.FlagLeviDatum) (hW : L.FW.len = 0) (hV : L.FV.len = 0)
    (θM : ↥L.Mamb → ℂ) (x : ↥d.G) (hxM : (x : d.ambientˣ) ∈ L.Mamb)
    (hconj : ∀ m : ↥L.Mamb, θM (m * ⟨(x : d.ambientˣ), hxM⟩ * m⁻¹) =
      θM ⟨(x : d.ambientˣ), hxM⟩) :
    d.indFun L θM x = θM ⟨(x : d.ambientˣ), hxM⟩ := by
  sorry

/-- **On `G_reg(F)`, `i_M^G(θ^M)` depends only on the values of `θ^M` on `M_reg(F)`**
(`FlagLeviDatum.mem_regularSet_of_conj_mem_regularSet`). -/
theorem indFun_congr_regularSet (L : d.FlagLeviDatum) {θ₁ θ₂ : ↥L.Mamb → ℂ}
    (heq : Set.EqOn θ₁ θ₂ (regularSet L.Mamb L.lie))
    {x : ↥d.G} (hx : x ∈ regularSet d.G d.lie) :
    d.indFun L θ₁ x = d.indFun L θ₂ x := by
  sorry

/-- **Representative-free sum formula**: when `θ^M` is `M(F)`-conjugation-invariant on
`M(F) ∩ G(F)·x`, `i_M^G(θ^M)(x)` equals the sum over any finite set of representatives `S` of
`X^M(x)`, independent of `Quotient.out` (Waldspurger, arXiv:0904.0314, §2.3 (1), p. 14;
Beuzart-Plessis, Astérisque 418, §3.4 (3.4.2), p. 70). -/
theorem indFun_eq_sum_of_isConjInv (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ) {x : ↥d.G}
    (hinv : ∀ m k : ↥L.Mamb, (∃ g ∈ d.G, g * (x : d.ambientˣ) * g⁻¹ = (m : d.ambientˣ)) →
      θM (k * m * k⁻¹) = θM m)
    {S : Finset ↥L.Mamb}
    (hS_mem : ∀ m ∈ S, ∃ g ∈ d.G, g * (x : d.ambientˣ) * g⁻¹ = (m : d.ambientˣ))
    (hS_inj : Set.InjOn (ConjClasses.mk : ↥L.Mamb → ConjClasses ↥L.Mamb) (S : Set ↥L.Mamb))
    (hS_surj : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
      ∃ m ∈ S, ConjClasses.mk m = c) :
    d.indFun L θM x =
      ((Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ))⁻¹ *
        ∑ m ∈ S, (Real.sqrt (weylDisc L.lie (m : d.ambientˣ)) : ℂ) * θM m := by
  sorry

/-- **Pointwise identification on `G_reg(F)` from a character distribution**: if a function `θ`
continuous on `G_reg(F)` represents the distribution character of `π^∞`, then `charG d π = θ`
pointwise on `G_reg(F)` (since `G_reg(F)` is open and conull, `hc_regularSet_open_conull`).
Combined with `germ_congr_nhds_regularSet`, both functions have the same germs at every
semisimple point. -/
theorem eqOn_charG_of_isCharacterOf_continuousOn (π : UnitaryRep ↥d.G) {θ : ↥d.G → ℂ}
    (hchar : (smoothRep π).IsCharacterOf θ) (hcont : ContinuousOn θ (regularSet d.G d.lie)) :
    Set.EqOn (charG d π) θ (regularSet d.G d.lie) := by
  sorry

end IndFun

end GGPData

end GSpinGGP
