/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviGammaConj
import GSpinGGP.GGP.LeviDiagConj
import GSpinGGP.GGP.SemisimpleNbhd

/-!
# The classes of `X^M((t, t))`

Waldspurger's formula for the germs of an induced quasi-character (arXiv 0904.0314, §2.3,
Lemme (ii), p. 15; used in the proof of Thesis Lemma 7.3.1) sums over the set `X^M(x)` of
`M(F)`-classes of elements of `M(F)` that are `G(F)`-conjugate to `x`.  For `x = (t, t)`,
`t ∈ Γ(G,H)`, and a flag Levi subgroup `M = M_{F_W} × M_{F_V}` of `G = GSpin(W) × GSpin(V)` whose
weight-zero spaces are the images of isometric embeddings `jW : X_W → W`, `jV : X_V → V`, every
class of `X^M((t, t))` is that of `(C(jW) a, C(jV) b)` (`mem_relConjClasses_diag_iff`).  Here we
show that this identifies `X^M((t, t))` with the product of the two sets
`{classes of a ∈ GSpin(X_W) : C(jW) a ~ t}` and `{classes of b ∈ GSpin(X_V) : C(jV) b ~ t}`.

## Main results

* `isConj_of_conj_map_of_mem_flagLevi`: two elements of `GSpin(Q')` whose images under
  `GSpin.map j` (with `im j` the weight-zero space of a flag splitting) are conjugate by an element
  of the flag Levi subgroup are conjugate in `GSpin(Q')`.
* `GGPData.FlagLeviDatum.mk_pair_map_eq_mk_iff`: two elements `(C(jW) a, C(jV) b)` of `M(F)` are
  `M(F)`-conjugate iff `a ~ a'` and `b ~ b'`.
* `GGPData.FlagLeviDatum.bijOn_relConjClasses_diag`: `X^M((t, t))` is in bijection with the classes
  of pairs `(a, b)` with `C(jW) a ~ t`, `C(jV) b ~ t`.
* `GGPData.FlagLeviDatum.ncard_relConjClasses_diag`: hence `|X^M((t, t))|` is the product of the
  numbers of classes of the two factors.
* `isConj_of_isConj_map`: for `j : V₁ → V₂` isometric and `a` semisimple with `V'_a ≠ 0`,
  `C(j) a ~ C(j) a'` implies `a ~ a'` (Witt's theorem with a determinant correction in `V'_a`).
* `subsingleton_conjClasses_map_of_finrank_lt`, `subsingleton_conjClasses_map_of_odd`: at most one
  class of `a` with `C(j) a ~ x₂` when `dim V''_{x₂} < dim V₁`, resp. when `dim V₁` is odd.
* `GGPData.subsingleton_snd_of_finrank_lt`, `GGPData.subsingleton_fst_of_finrank_lt`: if one factor
  set is nonempty, the factor on the larger of `X_W`, `X_V` has at most one class.  The factor on
  the smaller space can have two classes (when `V''_t` is isometric to all of it; Waldspurger,
  arXiv 0904.0314, §7.2, (9), p. 122, for special orthogonal groups).
* `GGPData.exists_conj_incl_iff`: for `j : X → W`, `jV : X → V` with `dim X < dim W`,
  `C(jV) b ~ t` in `GSpin(V)` iff `C(j) b ~ t` in `GSpin(W)`.
-/

noncomputable section

open Module

namespace GSpinGGP

section OneFactor

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
variable {Q : QuadraticForm K V} {Q' : QuadraticForm K V'}

/-- **Conjugacy in a flag Levi subgroup comes from `GSpin` of the weight-zero space.**  If the
weight-zero space of a flag splitting is the image of an isometric embedding `j`, and
`m C(j)(a) m⁻¹ = C(j)(a')` with `m` in the flag Levi subgroup, then `a` and `a'` are conjugate in
`GSpin(Q')`: the weight-zero block of `P(m)` is `P(k)` for some `k ∈ GSpin(Q')`
(`exists_specP_map_eq_of_mem_flagLevi`), so `m C(j)(k)⁻¹` acts trivially on `im j` and commutes with
the image of `GSpin(Q')` (`GSpin.commute_map_of_specP_eq`); hence `C(j)(k a k⁻¹) = C(j)(a')`. -/
theorem isConj_of_conj_map_of_mem_flagLevi (hQ : IsNondeg Q) (hQ' : IsNondeg Q')
    {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (hs : IsFlagSplitting Fl b wt) (j : Q' →qᵢ Q)
    (hW0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap) {m : GSpin Q}
    (hm : m ∈ flagLevi (Q := Q) b wt) {a a' : GSpin Q'}
    (h : m * GSpin.map j hQ' a * m⁻¹ = GSpin.map j hQ' a') : IsConj a a' := by
  obtain ⟨k, hk⟩ := exists_specP_map_eq_of_mem_flagLevi hQ hQ' hs j hW0 hm
  set μ := GSpin.map j hQ'
  have hc : ∀ w, specP Q (m * (μ k)⁻¹) (j w) = j w := fun w => by
    rw [specP_mul_apply, ← map_inv, specP_map_apply, ← hk, specP_map_apply, ← specP_mul_apply,
      mul_inv_cancel, map_one]
    rfl
  have hcomm := GSpin.commute_map_of_specP_eq j hQ' hc (k * a * k⁻¹)
  refine isConj_iff.2 ⟨k, GSpin.map_injective j hQ' ?_⟩
  calc μ (k * a * k⁻¹)
      = (m * (μ k)⁻¹) * μ (k * a * k⁻¹) * (m * (μ k)⁻¹)⁻¹ := by
        rw [hcomm.eq, mul_inv_cancel_right]
    _ = m * μ a * m⁻¹ := by simp only [map_mul, map_inv]; group
    _ = μ a' := h

end OneFactor

section OneClass

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
  [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
  {Q₁ : QuadraticForm F V₁} {Q₂ : QuadraticForm F V₂}

/-- **One class over an isometric embedding when the fixed space is nonzero** (the determinant
correction of Waldspurger, arXiv 0904.0314, §7.2, p. 119 and p. 123, for special orthogonal
groups): let `j : V₁ → V₂` be an isometric embedding of a nondegenerate space and `a ∈ GSpin(V₁)`
semisimple with `V'_a = ker(P(a) − 1) ≠ 0`.  If `C(j)(a)` and `C(j)(a')` are conjugate in
`GSpin(V₂)`, then `a` and `a'` are conjugate in `GSpin(V₁)`.
Proof: for `g C(j)(a) g⁻¹ = C(j)(a')`, Witt's theorem gives an isometry `e` of `V₁` that is the
transport of `P(g)` on `V''_a` (`exists_isometryEquiv_conj_of_map_conj`); composing with a
reflection in an anisotropic vector of the nondegenerate space `V'_a ≠ 0` makes `det e = 1` without
changing `e` on `V''_a`; lift `e = P(k)`.  Then `g⁻¹ C(j)(k)` acts trivially on `j(V''_a)`, and `a`
lies in the image of `GSpin(V''_a)` (`mem_range_map_of_fixes_orth`), so `g⁻¹ C(j)(k)` commutes with
`C(j)(a)` (`GSpin.commute_map_of_specP_eq`): `C(j)(k a k⁻¹) = g C(j)(a) g⁻¹ = C(j)(a')`. -/
theorem isConj_of_isConj_map (hQ₁ : IsNondeg Q₁) (j : Q₁ →qᵢ Q₂) {a a' : GSpin Q₁}
    (hss : IsSS F ((a : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁)) (hfix : fixedSub a ≠ ⊥)
    (h : IsConj (GSpin.map j hQ₁ a) (GSpin.map j hQ₁ a')) : IsConj a a' := by
  classical
  set μ := GSpin.map j hQ₁
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  obtain ⟨e, -, hej⟩ := exists_isometryEquiv_conj_of_map_conj hQ₁ j hss hg
  have hc₀ := isCompl_fixedSub_movedSub a (fixedSub_inf_movedSub_of_isSS a hss)
  -- an isometry of determinant one agreeing with `e` on `V''_a`
  obtain ⟨e', he'Q, he'det, he'm⟩ : ∃ e' : V₁ ≃ₗ[F] V₁, (∀ v, Q₁ (e' v) = Q₁ v) ∧
      LinearMap.det (e' : V₁ →ₗ[F] V₁) = 1 ∧ ∀ m ∈ movedSub a, e' m = e m := by
    rcases det_isometryEquiv_eq_one_or hQ₁ e with hd | hd
    · exact ⟨e.toLinearEquiv, e.map_app, hd, fun _ _ => rfl⟩
    set A := fixedSub a
    have hAnd : IsNondeg (Q₁.comp A.subtype) :=
      isNondeg_comp_subtype (fixedSub_orthogonal_movedSub a) hQ₁ hc₀
    have hAnt : Nontrivial A := Submodule.nontrivial_iff_ne_bot.2 hfix
    obtain ⟨u, hu⟩ : ∃ u : A, Q₁ u ≠ 0 := by
      refine QuadraticMap.exists_quadraticMap_ne_zero (Q := Q₁.comp A.subtype) fun h0 => ?_
      obtain ⟨x, hx⟩ := exists_ne (0 : A)
      refine hx ((isNondeg_iff _).1 hAnd x fun y => ?_)
      change QuadraticMap.associated (Q₁.comp A.subtype) x y = 0
      rw [show QuadraticMap.associated (Q₁.comp A.subtype) = QuadraticMap.associated' _ from rfl,
        h0]
      rfl
    have : Invertible (Q₁ u) := invertibleOfNonzero hu
    set r := TauCeti.QuadraticMap.reflection Q₁ (u : V₁)
    have hr : ∀ y, r y = y - (⅟(Q₁ u) * QuadraticMap.polar Q₁ u y) • (u : V₁) :=
      TauCeti.QuadraticMap.reflection_apply Q₁ (u : V₁)
    have hrQ : ∀ y, Q₁ (r y) = Q₁ y :=
      TauCeti.QuadraticMap.reflection_mem_orthogonalGroup (Q := Q₁) (v := (u : V₁))
    refine ⟨r.trans e.toLinearEquiv, fun v => (e.map_app _).trans (hrQ v), ?_, fun m hm => ?_⟩
    · have hdr : LinearMap.det (r : V₁ →ₗ[F] V₁) = -1 := by
        rw [← LinearEquiv.coe_det, TauCeti.QuadraticMap.det_reflection, Units.val_neg,
          Units.val_one]
      change LinearMap.det ((e.toLinearEquiv : V₁ →ₗ[F] V₁) ∘ₗ (r : V₁ →ₗ[F] V₁)) = 1
      rw [LinearMap.det_comp, hdr, hd]
      ring
    · have h0 : QuadraticMap.polar Q₁ u m = 0 := by
        rw [polar_eq_two_mul_bform, fixedSub_orthogonal_movedSub a u u.property m hm, mul_zero]
      change e (r m) = e m
      rw [hr, h0, mul_zero, zero_smul, sub_zero]
  obtain ⟨k, hk⟩ := gspin_specP_surjective_SO Q₁ hQ₁ e' he'Q he'det
  -- `a` comes from `GSpin(V''_a)`
  set i : (Q₁.comp (movedSub a).subtype) →qᵢ Q₁ := ⟨(movedSub a).subtype, fun _ => rfl⟩
  have hi : IsNondeg (Q₁.comp (movedSub a).subtype) :=
    isNondeg_comp_subtype (fun u hu w hw => by
      rw [bform_comm]; exact fixedSub_orthogonal_movedSub a w hw u hu) hQ₁ hc₀.symm
  obtain ⟨y, hy⟩ : a ∈ (GSpin.map i hi).range := by
    refine mem_range_map_of_fixes_orth hQ₁ i hi fun v hv => ?_
    have hv' := mem_fixedSub_of_forall_polar hQ₁ a (v := v) fun w hw => by
      rw [QuadraticMap.polar_comm]; exact hv ⟨w, hw⟩
    rw [mem_fixedSub_iff, LinearEquiv.coe_coe] at hv'
    exact hv'
  -- `g⁻¹ C(j)(k)` acts trivially on `j(V''_a)`
  have hfixr : ∀ w, specP Q₂ (g⁻¹ * μ k) ((j.comp i) w) = (j.comp i) w := fun w => by
    change specP Q₂ (g⁻¹ * μ k) (j w) = j w
    rw [specP_mul_apply, specP_map_apply, hk]
    change specP Q₂ g⁻¹ (j (e' w)) = j w
    rw [he'm w w.property, hej w w.property, ← specP_mul_apply, inv_mul_cancel, map_one]
    rfl
  have hcomm := GSpin.commute_map_of_specP_eq (j.comp i) hi hfixr y
  rw [GSpin.map_comp j i hi hQ₁, hy] at hcomm
  refine isConj_iff.2 ⟨k, GSpin.map_injective j hQ₁ ?_⟩
  calc μ (k * a * k⁻¹) = g * ((g⁻¹ * μ k) * μ a * (g⁻¹ * μ k)⁻¹) * g⁻¹ := by
        simp only [map_mul, map_inv]; group
    _ = g * μ a * g⁻¹ := by rw [hcomm.eq, mul_inv_cancel_right]
    _ = μ a' := hg

omit [FiniteDimensional F V₁] [FiniteDimensional F V₂] in
/-- `V''_{g x g⁻¹} = P(g)(V''_x)`. -/
theorem movedSub_conj (g x : GSpin Q₁) :
    movedSub (g * x * g⁻¹) = (movedSub x).map (specP Q₁ g : V₁ →ₗ[F] V₁) := by
  have hgg : ∀ w, specP Q₁ g (specP Q₁ g⁻¹ w) = w := fun w => by
    rw [← specP_mul_apply, mul_inv_cancel, map_one]; rfl
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨specP Q₁ x (specP Q₁ g⁻¹ w) - specP Q₁ g⁻¹ w, sub_mem_movedSub _, ?_⟩
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, map_sub,
      specP_mul_apply, hgg]
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨specP Q₁ g u, ?_⟩
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, map_sub,
      specP_mul_apply]
    rw [← specP_mul_apply g⁻¹, inv_mul_cancel, map_one]
    rfl

omit [FiniteDimensional F V₁] [FiniteDimensional F V₂] in
/-- `dim V''_{g x g⁻¹} = dim V''_x`. -/
theorem finrank_movedSub_conj (g x : GSpin Q₁) :
    finrank F (movedSub (g * x * g⁻¹)) = finrank F (movedSub x) := by
  rw [movedSub_conj]
  exact LinearEquiv.finrank_map_eq (specP Q₁ g) _

/-- `dim V''_{C(j) x} = dim V''_x` (`movedSub_map`). -/
theorem finrank_movedSub_map (hQ₁ : IsNondeg Q₁) (j : Q₁ →qᵢ Q₂) (x : GSpin Q₁) :
    finrank F (movedSub (GSpin.map j hQ₁ x)) = finrank F (movedSub x) := by
  rw [movedSub_map]
  exact (Submodule.equivMapOfInjective _ (isometry_injective j hQ₁) _).finrank_eq.symm

omit [FiniteDimensional F V₂] in
/-- For `x` semisimple, `V'_x ≠ 0` as soon as `dim V''_x < dim V`. -/
theorem fixedSub_ne_bot_of_finrank_lt (x : GSpin Q₁)
    (hss : IsSS F ((x : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁))
    (hlt : finrank F (movedSub x) < finrank F V₁) : fixedSub x ≠ ⊥ := by
  intro h0
  have := Submodule.finrank_add_eq_of_isCompl
    (isCompl_fixedSub_movedSub x (fixedSub_inf_movedSub_of_isSS x hss))
  rw [h0, finrank_bot] at this
  omega

omit [FiniteDimensional F V₂] in
/-- For `x` semisimple in `GSpin` of an odd-dimensional nondegenerate space, `V'_x ≠ 0`
(`dim V''_x` is even, `even_finrank_movedSub`). -/
theorem fixedSub_ne_bot_of_odd (hQ₁ : IsNondeg Q₁) (x : GSpin Q₁)
    (hss : IsSS F ((x : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁))
    (hodd : Odd (finrank F V₁)) : fixedSub x ≠ ⊥ := by
  refine fixedSub_ne_bot_of_finrank_lt x hss (lt_of_le_of_ne (Submodule.finrank_le _) fun he => ?_)
  rw [← Nat.not_even_iff_odd, ← he] at hodd
  exact hodd (even_finrank_movedSub hQ₁ x hss)

/-- **At most one class over an isometric embedding** (`isConj_of_isConj_map`): for `x₂ ∈ GSpin(V₂)`
semisimple, the `GSpin(V₁)`-classes of `a` with `C(j)(a)` conjugate to `x₂` form a subsingleton
when every such `a` has `V'_a ≠ 0`. -/
theorem subsingleton_conjClasses_map (hQ₁ : IsNondeg Q₁) (j : Q₁ →qᵢ Q₂) {x₂ : GSpin Q₂}
    (hss : IsSS F ((x₂ : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂))
    (hfix : ∀ a : GSpin Q₁, IsSS F ((a : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁) →
      (∃ g, GSpin.map j hQ₁ a = g * x₂ * g⁻¹) → fixedSub a ≠ ⊥) :
    {c : ConjClasses (GSpin Q₁) |
      ∃ a, ConjClasses.mk a = c ∧ ∃ g, GSpin.map j hQ₁ a = g * x₂ * g⁻¹}.Subsingleton := by
  rintro _ ⟨a, rfl, g, hg⟩ _ ⟨a', rfl, g', hg'⟩
  have hssa : IsSS F ((a : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁) := by
    rw [← isSS_map_iff j hQ₁, ← GSpin.coe_map]
    change IsSS F ((GSpin.map j hQ₁ a : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂)
    rw [hg]
    simpa using (isSS_units_conj (g : (CliffordAlgebra Q₂)ˣ) _).2 hss
  refine ConjClasses.mk_eq_mk_iff_isConj.2
    (isConj_of_isConj_map hQ₁ j hssa (hfix a hssa ⟨g, hg⟩) (isConj_iff.2 ⟨g' * g⁻¹, ?_⟩))
  rw [hg, hg']
  group

/-- **At most one class when `dim V''_{x₂} < dim V₁`** (`subsingleton_conjClasses_map`;
`dim V''_a = dim V''_{x₂}` for `C(j)(a) ~ x₂`). -/
theorem subsingleton_conjClasses_map_of_finrank_lt (hQ₁ : IsNondeg Q₁) (j : Q₁ →qᵢ Q₂)
    {x₂ : GSpin Q₂} (hss : IsSS F ((x₂ : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂))
    (hlt : finrank F (movedSub x₂) < finrank F V₁) :
    {c : ConjClasses (GSpin Q₁) |
      ∃ a, ConjClasses.mk a = c ∧ ∃ g, GSpin.map j hQ₁ a = g * x₂ * g⁻¹}.Subsingleton :=
  subsingleton_conjClasses_map hQ₁ j hss fun a hssa ⟨g, hg⟩ =>
    fixedSub_ne_bot_of_finrank_lt a hssa (by
      rwa [← finrank_movedSub_map hQ₁ j, hg, finrank_movedSub_conj])

/-- **At most one class when `dim V₁` is odd** (`subsingleton_conjClasses_map`,
`fixedSub_ne_bot_of_odd`). -/
theorem subsingleton_conjClasses_map_of_odd (hQ₁ : IsNondeg Q₁) (j : Q₁ →qᵢ Q₂)
    {x₂ : GSpin Q₂} (hss : IsSS F ((x₂ : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂))
    (hodd : Odd (finrank F V₁)) :
    {c : ConjClasses (GSpin Q₁) |
      ∃ a, ConjClasses.mk a = c ∧ ∃ g, GSpin.map j hQ₁ a = g * x₂ * g⁻¹}.Subsingleton :=
  subsingleton_conjClasses_map hQ₁ j hss fun a hssa _ => fixedSub_ne_bot_of_odd hQ₁ a hssa hodd

end OneClass

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-- **The factor on the larger weight-zero space has at most one class** (used in the proof of
Thesis Lemma 7.3.1; for special orthogonal groups this is the determinant correction of
Waldspurger, arXiv 0904.0314, §7.2, p. 119 and (9), p. 122–123): if `dim X_W < dim X_V` and some
`a ∈ GSpin(X_W)` has `C(jW) a ~ t`, then `V''_t` embeds in `X_W`, so every `b ∈ GSpin(X_V)` with
`C(jV) b ~ t` has `dim V''_b = dim V''_t < dim X_V`, and the classes of such `b` form a subsingleton
(`subsingleton_conjClasses_map_of_finrank_lt`).  (For the weight-zero spaces of a flag Levi
datum, `dim X_W ≠ dim X_V` by parity, so one of the two versions applies.) -/
theorem subsingleton_snd_of_finrank_lt (d : GGPData F) {XW XV : Type*}
    [AddCommGroup XW] [Module F XW] [FiniteDimensional F XW] [AddCommGroup XV] [Module F XV]
    [FiniteDimensional F XV] {QXW : QuadraticForm F XW} {QXV : QuadraticForm F XV}
    (hXW : IsNondeg QXW) (hXV : IsNondeg QXV) (jW : QXW →qᵢ d.QW) (jV : QXV →qᵢ d.QV)
    {t : ↥(GSpin d.QW)} (ht : d.IsGammaElt t)
    (hlt : finrank F XW < finrank F XV)
    (hne : {α : ConjClasses (GSpin QXW) |
      ∃ a, ConjClasses.mk a = α ∧ ∃ g, GSpin.map jW hXW a = g * t * g⁻¹}.Nonempty) :
    {β : ConjClasses (GSpin QXV) |
      ∃ b, ConjClasses.mk b = β ∧ ∃ g, GSpin.map jV hXV b = g * d.incl t * g⁻¹}.Subsingleton := by
  obtain ⟨_, a, rfl, g, hg⟩ := hne
  have hssV : IsSS F (((d.incl t : ↥(GSpin d.QV)) : (CliffordAlgebra d.QV)ˣ) :
      CliffordAlgebra d.QV) := by
    simp only [incl, GSpin.coe_map]
    exact (isSS_map_iff _ d.nondeg _).2 ht.1
  refine subsingleton_conjClasses_map_of_finrank_lt hXV jV hssV ?_
  calc finrank F (movedSub (d.incl t)) = finrank F (movedSub t) :=
        finrank_movedSub_map d.nondeg _ t
    _ = finrank F (movedSub a) := by
        rw [← finrank_movedSub_map hXW jW a, hg, finrank_movedSub_conj]
    _ ≤ finrank F XW := Submodule.finrank_le _
    _ < finrank F XV := hlt

/-- **The factor on the larger weight-zero space has at most one class**, the case
`dim X_V < dim X_W` (as `GGPData.subsingleton_snd_of_finrank_lt`, with the roles of the factors
exchanged). -/
theorem subsingleton_fst_of_finrank_lt (d : GGPData F) {XW XV : Type*}
    [AddCommGroup XW] [Module F XW] [FiniteDimensional F XW] [AddCommGroup XV] [Module F XV]
    [FiniteDimensional F XV] {QXW : QuadraticForm F XW} {QXV : QuadraticForm F XV}
    (hXW : IsNondeg QXW) (hXV : IsNondeg QXV) (jW : QXW →qᵢ d.QW) (jV : QXV →qᵢ d.QV)
    {t : ↥(GSpin d.QW)} (ht : d.IsGammaElt t)
    (hlt : finrank F XV < finrank F XW)
    (hne : {β : ConjClasses (GSpin QXV) |
      ∃ b, ConjClasses.mk b = β ∧ ∃ g, GSpin.map jV hXV b = g * d.incl t * g⁻¹}.Nonempty) :
    {α : ConjClasses (GSpin QXW) |
      ∃ a, ConjClasses.mk a = α ∧ ∃ g, GSpin.map jW hXW a = g * t * g⁻¹}.Subsingleton := by
  obtain ⟨_, b, rfl, g, hg⟩ := hne
  refine subsingleton_conjClasses_map_of_finrank_lt hXW jW ht.1 ?_
  calc finrank F (movedSub t) = finrank F (movedSub (d.incl t)) :=
        (finrank_movedSub_map d.nondeg _ t).symm
    _ = finrank F (movedSub b) := by
        rw [← finrank_movedSub_map hXV jV b, hg, finrank_movedSub_conj]
    _ ≤ finrank F XV := Submodule.finrank_le _
    _ < finrank F XW := hlt

/-- **Conjugacy in `GSpin(V)` versus `GSpin(W)` over a space smaller than `W`** (for the swapped
Levi embedding, where the factor of `X^M((t, t))` on `X_V` is counted through `j : X_V → W`): let
`jV : X → V` and `j : X → W` be isometric embeddings of a nondegenerate `X` with `dim X < dim W`.
Then `C(jV) b ~ t` in `GSpin(V)` iff `C(j) b ~ t` in `GSpin(W)`.  (`⇐`: the embeddings `jV` and
`W ⊆ V` after `j` differ by an element of `GSpin(V)`, `exists_conj_map_eq_map`.  `⇒`:
`isConj_of_isConj_map` for `W ⊆ V`, since `dim V''_{C(j) b} = dim V''_b ≤ dim X < dim W`.) -/
theorem exists_conj_incl_iff (d : GGPData F) {X : Type*} [AddCommGroup X] [Module F X]
    [FiniteDimensional F X] {QX : QuadraticForm F X} (hX : IsNondeg QX) (jV : QX →qᵢ d.QV)
    (j : QX →qᵢ d.QW) (hlt : finrank F X < d.m) (b : GSpin QX) {t : ↥(GSpin d.QW)}
    (hss : IsSS F ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (∃ g, GSpin.map jV hX b = g * d.incl t * g⁻¹) ↔ ∃ g, GSpin.map j hX b = g * t * g⁻¹ := by
  have hdV : finrank F d.V = d.m + (2 * d.r + 1) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hinc : ∀ y, d.incl y = GSpin.map (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg y :=
    fun _ => rfl
  obtain ⟨v, hv⟩ := exists_conj_map_eq_map hX d.nondeg_QV
    ((QuadraticMap.Isometry.inl d.QW d.QZ).comp j) jV (by omega)
  have hvb := hv b
  rw [GSpin.map_comp _ j hX d.nondeg, ← hinc] at hvb
  constructor
  · rintro ⟨g, hg⟩
    have hssI : IsSS F (((d.incl t : ↥(GSpin d.QV)) : (CliffordAlgebra d.QV)ˣ) :
        CliffordAlgebra d.QV) := by
      simp only [incl, GSpin.coe_map]
      exact (isSS_map_iff _ d.nondeg _).2 hss
    have hssb : IsSS F ((b : (CliffordAlgebra QX)ˣ) : CliffordAlgebra QX) := by
      rw [← isSS_map_iff jV hX, ← GSpin.coe_map]
      change IsSS F ((GSpin.map jV hX b : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)
      rw [hg]
      simpa using (isSS_units_conj (g : (CliffordAlgebra d.QV)ˣ) _).2 hssI
    have hssa : IsSS F ((GSpin.map j hX b : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      rw [GSpin.coe_map]; exact (isSS_map_iff j hX _).2 hssb
    have hfix : fixedSub (GSpin.map j hX b) ≠ ⊥ :=
      fixedSub_ne_bot_of_finrank_lt _ hssa (by
        rw [finrank_movedSub_map hX j, Module.finrank_fin_fun]
        exact (Submodule.finrank_le _).trans_lt hlt)
    have hc : IsConj (GSpin.map (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg
        (GSpin.map j hX b)) (GSpin.map (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg t) := by
      rw [← hinc, ← hinc]
      refine (isConj_iff.2 ⟨v⁻¹ * g, ?_⟩).symm
      have h2 : d.incl (GSpin.map j hX b) = v⁻¹ * GSpin.map jV hX b * v := by
        rw [← hvb]; group
      rw [h2, hg]; group
    obtain ⟨k, hk⟩ := isConj_iff.1 (isConj_of_isConj_map d.nondeg _ hssa hfix hc)
    exact ⟨k⁻¹, by rw [← hk]; group⟩
  · rintro ⟨g, hg⟩
    refine ⟨v * d.incl g, ?_⟩
    rw [← hvb, hg, map_mul, map_mul, map_inv]
    group

end GGPData

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- **`M(F)`-conjugacy of the representatives of `X^M((t, t))`** (used in the proof of Thesis
Lemma 7.3.1): for a flag Levi datum whose weight-zero spaces are `im jW`, `im jV`, the elements
`(C(jW) a, C(jV) b)` and `(C(jW) a', C(jV) b')` of `M(F)` are `M(F)`-conjugate iff `a ~ a'` in
`GSpin(X_W)` and `b ~ b'` in `GSpin(X_V)` (`isConj_of_conj_map_of_mem_flagLevi` on each factor;
conversely `GSpin.map_mem_flagLevi`). -/
theorem FlagLeviDatum.mk_pair_map_eq_mk_iff (L : d.FlagLeviDatum) {XW XV : Type*}
    [AddCommGroup XW] [Module F XW] [FiniteDimensional F XW] [AddCommGroup XV] [Module F XV]
    [FiniteDimensional F XV] {QXW : QuadraticForm F XW} {QXV : QuadraticForm F XV}
    (hXW : IsNondeg QXW) (hXV : IsNondeg QXV) (jW : QXW →qᵢ d.QW) (jV : QXV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap)
    {a a' : GSpin QXW} {b b' : GSpin QXV}
    (hab : ((d.pair (GSpin.map jW hXW a, GSpin.map jV hXV b) : ↥d.G) : d.ambientˣ) ∈ L.Mamb)
    (hab' : ((d.pair (GSpin.map jW hXW a', GSpin.map jV hXV b') : ↥d.G) : d.ambientˣ) ∈ L.Mamb) :
    ConjClasses.mk (⟨_, hab⟩ : ↥L.Mamb) = ConjClasses.mk ⟨_, hab'⟩ ↔ IsConj a a' ∧ IsConj b b' := by
  set μW := GSpin.map jW hXW
  set μV := GSpin.map jV hXV
  have hmemM : ∀ (a : GSpin QXW) (b : GSpin QXV), d.pair (μW a, μV b) ∈ L.M := fun a b =>
    ⟨GSpin.map_mem_flagLevi jW hXW L.bW L.wtW L.hsW.orth hW0 a,
      GSpin.map_mem_flagLevi jV hXV L.bV L.wtV L.hsV.orth hV0 b⟩
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨⟨_, m, hm, rfl⟩, hc⟩
    have hc' : m * d.pair (μW a, μV b) * m⁻¹ = d.pair (μW a', μV b') := by
      apply Subtype.ext
      have := congrArg Subtype.val hc
      simpa using this
    have h1 := congrArg d.fst hc'
    have h2 := congrArg d.snd hc'
    rw [map_mul, map_mul, map_inv, fst_pair, fst_pair] at h1
    rw [map_mul, map_mul, map_inv, snd_pair, snd_pair] at h2
    exact ⟨isConj_of_conj_map_of_mem_flagLevi d.nondeg hXW L.hsW jW hW0 hm.1 h1,
      isConj_of_conj_map_of_mem_flagLevi d.nondeg_QV hXV L.hsV jV hV0 hm.2 h2⟩
  · rintro ⟨hA, hB⟩
    obtain ⟨k, hk⟩ := isConj_iff.1 hA
    obtain ⟨k', hk'⟩ := isConj_iff.1 hB
    have hg : d.pair (μW k, μV k') * d.pair (μW a, μV b) * (d.pair (μW k, μV k'))⁻¹ =
        d.pair (μW a', μV b') := by
      rw [← map_inv, ← map_mul, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk, Prod.mk_mul_mk, ← map_inv,
        ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul, hk, hk']
    refine ⟨⟨_, ⟨_, hmemM k k', rfl⟩⟩, Subtype.ext ?_⟩
    simpa using congrArg Subtype.val hg

/-- **`X^M((t, t))` as a set of classes of pairs** (Waldspurger, arXiv 0904.0314, §2.3, p. 14, at
`x = (t, t)`; used in the proof of Thesis Lemma 7.3.1): for `t ∈ Γ(G,H)` and a flag Levi datum whose
weight-zero spaces are `im jW`, `im jV`, the map `[(a, b)] ↦ [(C(jW) a, C(jV) b)]` from the classes
of `GSpin(X_W) × GSpin(X_V)` to those of `M(F)` is a bijection from the classes of the pairs with
`C(jW) a ~ t` in `GSpin(W)` and `C(jV) b ~ t` in `GSpin(V)` onto `X^M((t, t))`
(`mem_relConjClasses_diag_iff`, `mk_pair_map_eq_mk_iff`). -/
theorem FlagLeviDatum.bijOn_relConjClasses_diag (L : d.FlagLeviDatum) {XW XV : Type*}
    [AddCommGroup XW] [Module F XW] [FiniteDimensional F XW] [AddCommGroup XV] [Module F XV]
    [FiniteDimensional F XV] {QXW : QuadraticForm F XW} {QXV : QuadraticForm F XV}
    (hXW : IsNondeg QXW) (hXV : IsNondeg QXV) (jW : QXW →qᵢ d.QW) (jV : QXV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap) {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t) :
    Set.BijOn (ConjClasses.map ((d.G.subtype.comp (d.pair.comp
        ((GSpin.map jW hXW).prodMap (GSpin.map jV hXV)))).codRestrict L.Mamb fun p =>
          Subgroup.mem_map_of_mem d.G.subtype (x := d.pair (GSpin.map jW hXW p.1,
            GSpin.map jV hXV p.2)) ⟨GSpin.map_mem_flagLevi jW hXW L.bW L.wtW L.hsW.orth hW0 p.1,
            GSpin.map_mem_flagLevi jV hXV L.bV L.wtV L.hsV.orth hV0 p.2⟩))
      {c | ∃ p : GSpin QXW × GSpin QXV, ConjClasses.mk p = c ∧
        (∃ g, GSpin.map jW hXW p.1 = g * t * g⁻¹) ∧
        (∃ g, GSpin.map jV hXV p.2 = g * d.incl t * g⁻¹)}
      (relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl, h1, h2⟩
    exact (L.mem_relConjClasses_diag_iff hXW hXV jW jV hW0 hV0 ht _).2
      ⟨p.1, p.2, _, h1, h2, rfl⟩
  · rintro _ ⟨p, rfl, -⟩ _ ⟨p', rfl, -⟩ h
    obtain ⟨h1, h2⟩ := (L.mk_pair_map_eq_mk_iff hXW hXV jW jV hW0 hV0 _ _).1 h
    obtain ⟨k, hk⟩ := isConj_iff.1 h1
    obtain ⟨k', hk'⟩ := isConj_iff.1 h2
    exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨(k, k'), Prod.ext hk hk'⟩)
  · intro c hc
    obtain ⟨a, b, hab, h1, h2, rfl⟩ :=
      (L.mem_relConjClasses_diag_iff hXW hXV jW jV hW0 hV0 ht c).1 hc
    exact ⟨ConjClasses.mk (a, b), ⟨(a, b), rfl, h1, h2⟩, rfl⟩

/-- **The number of classes in `X^M((t, t))`** (used in the proof of Thesis Lemma 7.3.1): it is the
product of the number of `GSpin(X_W)`-classes of `a` with `C(jW) a ~ t` and the number of
`GSpin(X_V)`-classes of `b` with `C(jV) b ~ t` (`bijOn_relConjClasses_diag`; classes in a product
group are pairs of classes).  All three sets are finite (`finite_relConjClasses`). -/
theorem FlagLeviDatum.ncard_relConjClasses_diag (L : d.FlagLeviDatum) {XW XV : Type*}
    [AddCommGroup XW] [Module F XW] [FiniteDimensional F XW] [AddCommGroup XV] [Module F XV]
    [FiniteDimensional F XV] {QXW : QuadraticForm F XW} {QXV : QuadraticForm F XV}
    (hXW : IsNondeg QXW) (hXV : IsNondeg QXV) (jW : QXW →qᵢ d.QW) (jV : QXV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap) {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t) :
    (relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)).ncard =
      {α : ConjClasses (GSpin QXW) |
          ∃ a, ConjClasses.mk a = α ∧ ∃ g, GSpin.map jW hXW a = g * t * g⁻¹}.ncard *
        {β : ConjClasses (GSpin QXV) |
          ∃ b, ConjClasses.mk b = β ∧ ∃ g, GSpin.map jV hXV b = g * d.incl t * g⁻¹}.ncard := by
  have hB := L.bijOn_relConjClasses_diag hXW hXV jW jV hW0 hV0 ht
  rw [← hB.image_eq, hB.injOn.ncard_image, ← Set.ncard_prod]
  set π : ConjClasses (GSpin QXW × GSpin QXV) → ConjClasses (GSpin QXW) × ConjClasses (GSpin QXV) :=
    fun c => (ConjClasses.map (MonoidHom.fst _ _) c, ConjClasses.map (MonoidHom.snd _ _) c)
  have hπ : Function.Injective π := by
    intro c c' h
    obtain ⟨p, rfl⟩ := ConjClasses.mk_surjective c
    obtain ⟨p', rfl⟩ := ConjClasses.mk_surjective c'
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨k, hk⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h1)
    obtain ⟨k', hk'⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h2)
    exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨(k, k'), Prod.ext hk hk'⟩)
  rw [← Set.ncard_image_of_injective _ hπ]
  congr 1
  ext ⟨α, β⟩
  constructor
  · rintro ⟨_, ⟨p, rfl, h1, h2⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    exact ⟨⟨p.1, rfl, h1⟩, ⟨p.2, rfl, h2⟩⟩
  · rintro ⟨⟨a, rfl, h1⟩, ⟨b, rfl, h2⟩⟩
    exact ⟨ConjClasses.mk (a, b), ⟨(a, b), rfl, h1, h2⟩, rfl⟩

end GGPData

end GSpinGGP
