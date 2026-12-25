/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.TorusEmbed
import GSpinGGP.GGP.LeviLattice
import GSpinGGP.GGP.MovedAniso
import GSpinGGP.GGP.TorusCount
import GSpinGGP.Foundations.OrthogonalSum
import GSpinGGP.GGP.LeviLie
import GSpinGGP.Foundations.InducedOrbit

/-!
# Elements of `Γ(G,H)` in a Levi subgroup

Waldspurger's formula for the germs of an induced quasi-character (arXiv 0904.0314, §2.3,
Lemme (ii), p. 15; used in the proof of Thesis Lemma 7.3.1) sums over the set `X^M(x)` of
`M(F)`-classes of elements of `M(F)` that are `G(F)`-conjugate to `x`.  For `x = (t, t)` with
`t ∈ Γ(G,H)` and `M` a flag Levi subgroup, the first step of the class analysis (in the case of
special orthogonal groups: Waldspurger, arXiv 0904.0314, §7.2, p. 119) is that such a conjugate
has trivial `GL`-part: it acts trivially on every nonzero weight space, hence lies in the image
of `GSpin` of the weight-zero space.  The reason is that the torus `T_t(F)` is compact modulo the
centre, while a nontrivial `GL`-part would give an unbounded one-parameter subgroup of it (a
variant of Waldspurger's argument, which goes through `g⁻¹ A_L g ⊆ Z_G(t)` instead).

## Main results

* `fixes_basis_of_mem_flagLevi`: for `x ∈ GSpin(V)` semisimple whose torus
  `{g : g x = x g, P(g)|_{V'_x} = 1}` has bounded matrix coefficients, and `x` in the Levi
  subgroup `flagLevi b wt` of a flag splitting, `P(x)` fixes every basis vector of nonzero weight.
* `mem_range_map_of_mem_flagLevi`: then `x` lies in the image of `GSpin` of any isometric
  embedding onto the weight-zero space.
* `GGPData.bddCoeff_of_isGammaElt`, `BddCoeff.map`, `BddCoeff.conj`: the boundedness holds for
  `t ∈ Γ(G,H)`, for its image in `GSpin(V)` and for their conjugates.
* `GGPData.conj_mem_range_map_fst`, `GGPData.conj_mem_range_map_snd`: the two factors of a
  `G(F)`-conjugate of `(t, t)` lying in a flag Levi subgroup `M` of `G`.
* `GGPData.FlagLeviDatum.mem_relConjClasses_diag_iff`: description of `X^M((t, t))` by the classes
  of `(C(jW) a, C(jV) b)` with `C(jW) a ~ t` and `C(jV) b ~ incl t`.
* `exists_isometryEquiv_conj_of_map_conj` (Witt step), `detMulLeft`,
  `finite_conjClasses_of_isometry_conj`, `finite_conjClasses_map`: finitely many `GSpin(Q₁)`-
  classes of `a` with `C(j) a` conjugate to a given semisimple element.
* `GGPData.FlagLeviDatum.finite_relConjClasses`, `..._of_isGammaElt`: `X^M((t, t))` is finite
  (for every flag Levi datum).
-/

noncomputable section

open Module

namespace GSpinGGP

/-! ## 1. Projections commuting with endomorphisms -/

section Projection

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] {p q : Submodule R E}

/-- The projection onto `p` along `q` commutes with an endomorphism preserving `p` and `q`. -/
theorem projection_apply_of_mapsTo (hpq : IsCompl p q) {T : E →ₗ[R] E}
    (hp : ∀ v ∈ p, T v ∈ p) (hq : ∀ v ∈ q, T v ∈ q) (v : E) :
    p.projection q hpq (T v) = T (p.projection q hpq v) :=
  LinearMap.congr_fun ((LinearMap.IsIdempotentElem.commute_iff
    (Submodule.isIdempotentElem_projection hpq)).2
    ⟨(Submodule.range_projection hpq).symm ▸ (Module.End.mem_invtSubmodule _).2 hp,
      (Submodule.ker_projection hpq).symm ▸ (Module.End.mem_invtSubmodule _).2 hq⟩).eq v

end Projection

/-! ## 3. Bounded tori and the trivial `GL`-part -/

section Moved

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V}

variable (x : GSpin Q) (hc : IsCompl (movedSub x) (fixedSub x))

/-- The map equal to `P(g)` on `V''_x` and to the identity on `V'_x` (helper for
`fixes_basis_of_mem_flagLevi`, whose argument follows Waldspurger, arXiv 0904.0314, §7.2, p. 119;
an isometry when `P(g)` commutes with `P(x)`: `movedPart_isometry`; sanity: `movedPart_one`).
Not `sumEnd` of `Foundations/SoSplit`: that needs `P(g)` to preserve `V''_x`, so it would depend on
a commutation proof, while here `g` ranges over all of `GSpin(V)` (`movedPart_movedPart`). -/
def movedPart (g : GSpin Q) : V →ₗ[K] V :=
  (specP Q g : V →ₗ[K] V) ∘ₗ (movedSub x).projection (fixedSub x) hc +
    (LinearMap.id - (movedSub x).projection (fixedSub x) hc)

variable {x hc}

theorem movedPart_apply (g : GSpin Q) (v : V) :
    movedPart x hc g v = specP Q g ((movedSub x).projection (fixedSub x) hc v) +
      (v - (movedSub x).projection (fixedSub x) hc v) := rfl

theorem movedPart_apply_of_mem_fixedSub (g : GSpin Q) {v : V} (hv : v ∈ fixedSub x) :
    movedPart x hc g v = v := by
  rw [movedPart_apply, Submodule.projection_apply_of_mem_right hc hv, map_zero, zero_add, sub_zero]

theorem movedPart_apply_of_mem_movedSub (g : GSpin Q) {v : V} (hv : v ∈ movedSub x) :
    movedPart x hc g v = specP Q g v := by
  rw [movedPart_apply, Submodule.projection_apply_of_mem_left hc hv, sub_self, add_zero]

theorem movedPart_movedPart {g h : GSpin Q} (hh : Commute (specP Q h) (specP Q x)) (v : V) :
    movedPart x hc g (movedPart x hc h v) = movedPart x hc (g * h) v := by
  set ρ := (movedSub x).projection (fixedSub x) hc
  have h1 : ρ (specP Q h (ρ v)) = specP Q h (ρ v) :=
    Submodule.projection_apply_of_mem_left hc
      (mapsTo_range_sub_one_of_commute (Steinberg.commute_toLinearMap hh) _
        (Submodule.projection_apply_mem hc v))
  have h2 : ρ (v - ρ v) = 0 :=
    Submodule.projection_apply_of_mem_right hc (Submodule.sub_projection_mem hc v)
  simp only [movedPart_apply]
  rw [show ρ (specP Q h (ρ v) + (v - ρ v)) = specP Q h (ρ v) by rw [map_add, h1, h2, add_zero],
    specP_mul_apply]
  abel

theorem movedPart_one (v : V) : movedPart x hc 1 v = v := by
  rw [movedPart_apply, map_one]
  simp

theorem movedPart_isometry {g : GSpin Q} (hg : Commute (specP Q g) (specP Q x)) (v : V) :
    Q (movedPart x hc g v) = Q v := by
  set ρ := (movedSub x).projection (fixedSub x) hc
  have hm : ρ v ∈ movedSub x := Submodule.projection_apply_mem hc v
  have ha : v - ρ v ∈ fixedSub x := Submodule.sub_projection_mem hc v
  have horth : ∀ m ∈ movedSub x, QuadraticMap.polar Q m (v - ρ v) = 0 := fun m hm' => by
    rw [polar_eq_two_mul_bform, bform_comm, fixedSub_orthogonal_movedSub x _ ha _ hm', mul_zero]
  have hgm : specP Q g (ρ v) ∈ movedSub x :=
    mapsTo_range_sub_one_of_commute (Steinberg.commute_toLinearMap hg) _ hm
  rw [movedPart_apply, QuadraticMap.map_add Q, horth _ hgm,
    specP_isometry]
  conv_rhs => rw [show v = ρ v + (v - ρ v) by abel, QuadraticMap.map_add Q, horth _ hm]

theorem movedPart_comm {g : GSpin Q} (hg : Commute (specP Q g) (specP Q x)) (v : V) :
    movedPart x hc g (specP Q x v) = specP Q x (movedPart x hc g v) := by
  have hρ := projection_apply_of_mapsTo hc (T := (specP Q x : V →ₗ[K] V))
    (fun v hv => mapsTo_range_sub_one_of_commute (Commute.refl _) _ hv)
    (fun v hv => mapsTo_fixedSub_of_commute (Commute.refl _) v hv) v
  simp only [LinearEquiv.coe_coe] at hρ
  have hgx := congrArg (fun e : V ≃ₗ[K] V => e ((movedSub x).projection (fixedSub x) hc v)) hg.eq
  simp only [mul_apply_eq_comp] at hgx
  rw [movedPart_apply, movedPart_apply, hρ, hgx, map_add, map_sub]

end Moved

section Bounded

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {Q : QuadraticForm F V}

/-- **The torus of `x` has bounded matrix coefficients**: for all `u, u' ∈ V`, the function
`g ↦ polar(u', P(g) u)` is bounded on the elements `g ∈ GSpin(V)` that commute with `x` and fix
`V'_x = ker(P(x) − 1)` pointwise (the torus `T_x` when `x ∈ Γ(G,H)`, Thesis §6.5).  It holds when
`T_x(F)` is compact modulo the central scalars (`GGPData.bddCoeff_of_isGammaElt`). -/
def BddCoeff (x : GSpin Q) : Prop :=
  ∀ u u' : V, ∃ R : ℝ, ∀ g : GSpin Q, Commute g x → (∀ v ∈ fixedSub x, specP Q g v = v) →
    ‖QuadraticMap.polar Q u' (specP Q g u)‖ ≤ R

/-- **A semisimple element with bounded torus in a flag Levi subgroup has trivial `GL`-part**:
`P(x)` fixes every basis vector of nonzero weight of the splitting. (This is a variant of the
argument of Waldspurger, arXiv 0904.0314, §7.2, p. 119, for special orthogonal groups, which goes
through `g⁻¹ A_L g ⊆ Z_G(t)` and the anisotropy of `T`.) Otherwise the projection `m ≠ 0` of `bᵢ` to
`V''_x` is homogeneous of weight `w = wtᵢ ≠ 0`, and the one-weight cocharacter `T(s)`
(`IsFlagSplitting.exists_oneWt_lift`), which commutes with `P(x)`, acts on it by `s`; the square of
"`P(T(s))` on `V''_x`, identity on `V'_x`" lies in `SO(V)`, lifts to the torus of `x`
(`gspin_specP_surjective_SO`, `commute_of_commute_specP_of_fixes`) and acts on `m` by `s²`. -/
theorem fixes_basis_of_mem_flagLevi (hQ : IsNondeg Q) {Fl : IsotropicFlag Q} {ι : Type*}
    [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt) {x : GSpin Q}
    (hss : IsSS F ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) (hbdd : BddCoeff x)
    (hx : x ∈ flagLevi (Q := Q) b wt) {i : ι} (hi : wt i ≠ 0) :
    specP Q x (b i) = b i := by
  classical
  have hc : IsCompl (movedSub x) (fixedSub x) :=
    (isCompl_fixedSub_movedSub x (fixedSub_inf_movedSub_of_isSS x hss)).symm
  set ρ := (movedSub x).projection (fixedSub x) hc with hρdef
  set w := wt i with hw
  -- the weight projection preserves `V''_x` and `V'_x`
  have hπ : ∀ v, wtProj b wt w (specP Q x v) = specP Q x (wtProj b wt w v) := fun v =>
    (congrArg (fun f : V →ₗ[F] V => f v) (hx w)).symm
  have hπM : ∀ v ∈ movedSub x, wtProj b wt w v ∈ movedSub x := by
    rintro _ ⟨y, rfl⟩
    refine ⟨wtProj b wt w y, ?_⟩
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, map_sub, hπ]
  have hπF : ∀ v ∈ fixedSub x, wtProj b wt w v ∈ fixedSub x := by
    intro v hv
    rw [mem_fixedSub_iff] at hv ⊢
    exact (hπ v).symm.trans (congrArg _ hv)
  set m := ρ (b i) with hmdef
  have hmM : m ∈ movedSub x := Submodule.projection_apply_mem hc _
  have hmH : IsHomog b wt m w := by
    rw [isHomog_iff_wtProj, hmdef, ← projection_apply_of_mapsTo hc hπM hπF, wtProj_basis,
      ite_eq_left rfl]
  by_contra hne
  have hm0 : m ≠ 0 := by
    intro h0
    apply hne
    have := Submodule.sub_projection_mem hc (b i)
    rw [← hρdef, ← hmdef, h0, sub_zero, mem_fixedSub_iff] at this
    exact this
  -- a vector pairing nontrivially with `m`
  obtain ⟨y, hy⟩ : ∃ y, QuadraticMap.polar Q y m ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hm0 ((isNondeg_iff Q).1 hQ m fun y => ?_)
    have := hall y
    rw [polar_eq_two_mul_bform, bform_comm] at this
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  set c := QuadraticMap.polar Q y m
  obtain ⟨R, hR⟩ := hbdd m y
  obtain ⟨s, hs'⟩ := NormedField.exists_lt_norm F (max 1 (R / ‖c‖))
  have hs1 : 1 < ‖s‖ := lt_of_le_of_lt (le_max_left _ _) hs'
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hs1
    linarith
  obtain ⟨T, hT⟩ := hs.exists_oneWt_lift hQ w hs0
  have hTc : Commute (specP Q T) (specP Q x) := by
    refine LinearEquiv.toLinearMap_injective ?_
    exact commute_of_mem_flagLevi hx (c := fun v => s ^ oneWt w v) fun k => hT k
  have hTm : specP Q T m = s • m := by
    have := apply_of_isHomog (E := (specP Q T : V →ₗ[F] V)) (c := fun v => s ^ oneWt w v)
      (fun k => hT k) hmH
    rw [LinearEquiv.coe_coe] at this
    rw [this]
    simp [oneWt, show w ≠ -w by omega]
  -- the square of the moved part of `T` is in `SO(V)`
  set A := movedPart x hc T with hA
  have hTi : Commute (specP Q T⁻¹) (specP Q x) := by
    rw [map_inv]; exact hTc.inv_left
  let Ae : V ≃ₗ[F] V := LinearEquiv.ofLinearMap A (movedPart x hc T⁻¹)
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hA]
      rw [movedPart_movedPart hTi, mul_inv_cancel, movedPart_one])
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hA]
      rw [movedPart_movedPart hTc, inv_mul_cancel, movedPart_one])
  let Ai : Q.IsometryEquiv Q := { Ae with map_app' := movedPart_isometry hTc }
  have hdetA := det_isometryEquiv_eq_one_or hQ Ai
  set B : V ≃ₗ[F] V := Ae.trans Ae with hB
  have hBapp : ∀ v, B v = A (A v) := fun v => rfl
  have hBiso : ∀ v, Q (B v) = Q v := fun v => by
    rw [hBapp, movedPart_isometry hTc, movedPart_isometry hTc]
  have hBdet : LinearMap.det (B : V →ₗ[F] V) = 1 := by
    rw [hB, LinearEquiv.coe_trans, LinearMap.det_comp]
    change LinearMap.det (Ai.toLinearEquiv : V →ₗ[F] V) *
      LinearMap.det (Ai.toLinearEquiv : V →ₗ[F] V) = 1
    rcases hdetA with h | h <;> rw [h] <;> norm_num
  obtain ⟨g, hg⟩ := gspin_specP_surjective_SO Q hQ B hBiso hBdet
  have hgc : Commute (specP Q g) (specP Q x) := by
    rw [hg]
    refine LinearEquiv.ext fun v => ?_
    simp only [mul_apply_eq_comp, hBapp, hA, movedPart_comm hTc]
  have hgfix : ∀ v ∈ fixedSub x, specP Q g v = v := fun v hv => by
    rw [hg, hBapp, movedPart_apply_of_mem_fixedSub T hv, movedPart_apply_of_mem_fixedSub T hv]
  have hgx : Commute g x := commute_of_commute_specP_of_fixes hQ x hss hgc hgfix
  have hb := hR g hgx hgfix
  rw [hg, hBapp, movedPart_apply_of_mem_movedSub T hmM, hTm, map_smul,
    movedPart_apply_of_mem_movedSub T hmM, hTm, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul] at hb
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hy
  have h1 : R / ‖c‖ < ‖s‖ := lt_of_le_of_lt (le_max_right _ _) hs'
  have h2 : R < ‖s‖ * ‖c‖ := by rwa [div_lt_iff₀ hcpos] at h1
  have h3 : ‖s‖ * ‖c‖ ≤ ‖s‖ * (‖s‖ * ‖c‖) := by
    have := mul_le_mul_of_nonneg_right hs1.le (mul_nonneg (norm_nonneg s) hcpos.le)
    linarith
  linarith

/-- **The trivial `GL`-part, as membership in an image**: if moreover the weight-zero space of
the splitting is the image of an isometric embedding `j`, then `x` lies in the image of
`GSpin.map j` (`mem_range_map_of_fixes_orth`: `P(x)` fixes `(im j)^⊥`, spanned by the basis
vectors of nonzero weight). -/
theorem mem_range_map_of_mem_flagLevi (hQ : IsNondeg Q) {Fl : IsotropicFlag Q} {ι : Type*}
    [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt)
    {X : Type*} [AddCommGroup X] [Module F X] [FiniteDimensional F X] {QX : QuadraticForm F X}
    (hX : IsNondeg QX) (j : QX →qᵢ Q) (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap)
    {x : GSpin Q} (hss : IsSS F ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
    (hbdd : BddCoeff x) (hx : x ∈ flagLevi (Q := Q) b wt) :
    x ∈ (GSpin.map j hX).range := by
  classical
  refine mem_range_map_of_fixes_orth hQ j hX fun u hu => ?_
  have hrepr : ∀ k, wt k = 0 → b.repr u k = 0 := fun k hk =>
    hs.repr_eq_zero_of_bform hQ (c := 0) (fun k' hk' => by
      have hmem : b k' ∈ LinearMap.range j.toLinearMap := by
        rw [← h0]
        exact Submodule.subset_span ⟨k', by simpa using hk', rfl⟩
      obtain ⟨w, hw⟩ := hmem
      have := hu w
      rw [polar_eq_two_mul_bform] at this
      rw [← hw]
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero) hk
  conv_lhs => rw [← b.sum_repr u]
  conv_rhs => rw [← b.sum_repr u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : wt k = 0
  · rw [hrepr k hk, zero_smul, map_zero]
  · rw [map_smul, fixes_basis_of_mem_flagLevi hQ hs hss hbdd hx hk]

omit [FiniteDimensional F V] in
/-- `BddCoeff` is invariant under conjugation. -/
theorem BddCoeff.conj {x : GSpin Q} (h : BddCoeff x) (k : GSpin Q) : BddCoeff (k * x * k⁻¹) := by
  intro u u'
  obtain ⟨R, hR⟩ := h (specP Q k⁻¹ u) (specP Q k⁻¹ u')
  refine ⟨R, fun g hg hfix => ?_⟩
  have hg' : Commute (k⁻¹ * g * k) x := by
    have := (hg.conj k⁻¹)
    simpa [mul_assoc] using this
  have hk' : ∀ v, specP Q k⁻¹ (specP Q k v) = v := fun v => by
    simp
  have hfix' : ∀ v ∈ fixedSub x, specP Q (k⁻¹ * g * k) v = v := by
    intro v hv
    have hkv : specP Q k v ∈ fixedSub (k * x * k⁻¹) := by
      rw [mem_fixedSub_iff, LinearEquiv.coe_coe] at hv ⊢
      rw [specP_mul_apply, specP_mul_apply, hk', hv]
    rw [specP_mul_apply, specP_mul_apply, hfix _ hkv, hk']
  have hb := hR _ hg' hfix'
  have hpol : QuadraticMap.polar Q u' (specP Q g u) =
      QuadraticMap.polar Q (specP Q k⁻¹ u') (specP Q (k⁻¹ * g * k) (specP Q k⁻¹ u)) := by
    rw [specP_mul_apply, specP_mul_apply, specP_inv_apply_apply]
    simp only [QuadraticMap.polar, ← map_add, specP_isometry]
  rw [hpol]
  exact hb

/-- `BddCoeff` passes to the image under an isometric embedding (the torus of `C(j)(x)` is the
image of that of `x`, `centralizer_inf_fixerOf_map`, and `P(C(j)(g))` is `P(g)` on `im j` and
the identity on `(im j)^⊥`). -/
theorem BddCoeff.map {V₁ : Type*} [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
    {Q₁ : QuadraticForm F V₁} (hQ : IsNondeg Q) (j : Q₁ →qᵢ Q) (hj : IsNondeg Q₁) {x : GSpin Q₁}
    (h : BddCoeff x) : BddCoeff (GSpin.map j hj x) := by
  intro u u'
  set U := LinearMap.range j.toLinearMap
  have hc := isCompl_range_orthogonal j hj
  obtain ⟨_, ⟨a, rfl⟩, r, hr, rfl⟩ :=
    Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := u))
  obtain ⟨_, ⟨a', rfl⟩, r', hr', rfl⟩ :=
    Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := u'))
  have horth : ∀ {r : V}, r ∈ (bform Q).orthogonal U → ∀ w, QuadraticMap.polar Q (j w) r = 0 :=
    fun {r} hr w => by
      rw [polar_eq_two_mul_bform, show bform Q (j w) r = 0 from hr _ ⟨w, rfl⟩, mul_zero]
  obtain ⟨R, hR⟩ := h a a'
  refine ⟨R + ‖QuadraticMap.polar Q (j a' + r') r‖, fun g hg hfix => ?_⟩
  have hmem : g ∈ Subgroup.centralizer {GSpin.map j hj x} ⊓
      fixerOf Q (fixedSub (GSpin.map j hj x)) :=
    ⟨Subgroup.mem_centralizer_singleton_iff.2 hg, hfix⟩
  obtain ⟨g₁, ⟨hg₁c, hg₁f⟩, rfl⟩ := (centralizer_inf_fixerOf_map hQ j hj x).le hmem
  have hb := hR g₁ (Subgroup.mem_centralizer_singleton_iff.1 hg₁c) hg₁f
  have hr'' : QuadraticMap.polar Q r' (j (specP Q₁ g₁ a)) = 0 := by
    rw [QuadraticMap.polar_comm]; exact horth hr' _
  rw [QuadraticMap.Isometry.coe_toLinearMap, map_add, specP_map_apply,
    specP_map_apply_of_orth j hj g₁
    (horth hr), QuadraticMap.polar_add_right, QuadraticMap.polar_add_left, hr'', add_zero,
    polar_isometry]
  calc _ ≤ ‖QuadraticMap.polar Q₁ a' (specP Q₁ g₁ a)‖ + ‖QuadraticMap.polar Q (j a' + r') r‖ :=
        norm_add_le _ _
    _ ≤ _ := by linarith

end Bounded

/-! ## 4. Finiteness of the classes over an isometric embedding -/

section Finite

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
  [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
  {Q : QuadraticForm F V} {Q₁ : QuadraticForm F V₁} {Q₂ : QuadraticForm F V₂}

omit [FiniteDimensional F V] in
/-- A vector orthogonal to `V''_x = Im(P(x) − 1)` is fixed by `P(x)`. -/
theorem mem_fixedSub_of_forall_polar (hQ : IsNondeg Q) (x : GSpin Q) {v : V}
    (hv : ∀ w ∈ movedSub x, QuadraticMap.polar Q v w = 0) : v ∈ fixedSub x := by
  have h : specP Q x⁻¹ v = v := by
    refine sub_eq_zero.1 ((isNondeg_iff Q).1 hQ _ fun y => ?_)
    have h1 := hv _ (sub_mem_movedSub (x := x) y)
    have h2 : QuadraticMap.polar Q (specP Q x⁻¹ v) y = QuadraticMap.polar Q v (specP Q x y) := by
      conv_rhs => rw [← specP_inv_apply_apply x v]
      simp only [QuadraticMap.polar, ← map_add, specP_isometry]
    have h3 : QuadraticMap.polar Q (specP Q x⁻¹ v - v) y = 0 := by
      rw [QuadraticMap.polar_sub_left, h2, ← QuadraticMap.polar_sub_right, h1]
    rw [polar_eq_two_mul_bform] at h3
    exact (mul_eq_zero.1 h3).resolve_left two_ne_zero
  rw [mem_fixedSub_iff, LinearEquiv.coe_coe]
  conv_lhs => rw [← h]
  exact specP_inv_apply_apply x v

/-- **Conjugate images have orthogonally conjugate preimages** (the Witt step of the class count;
cf. Waldspurger, arXiv 0904.0314, §7.2, p. 119, for special orthogonal groups): if
`C(j)(a₀)` and `C(j)(a)` are conjugate in `GSpin(V₂)` and `a₀` is semisimple, then `P(a₀)` and
`P(a)` are conjugate by an isometry `e` of `V₁` (an isometry of `V''_{a₀}` onto `V''_a` intertwining
them is transported from `V₂`, and extends by Witt's theorem); on `V''_{a₀}`, `e` is the transport
of `P(h)`. -/
theorem exists_isometryEquiv_conj_of_map_conj (hQ₁ : IsNondeg Q₁) (j : Q₁ →qᵢ Q₂)
    {a₀ a : GSpin Q₁} (hss₀ : IsSS F ((a₀ : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁))
    {h : GSpin Q₂}
    (hh : h * GSpin.map j hQ₁ a₀ * h⁻¹ = GSpin.map j hQ₁ a) :
    ∃ e : Q₁.IsometryEquiv Q₁, (∀ v, e (specP Q₁ a₀ v) = specP Q₁ a (e v)) ∧
      ∀ m ∈ movedSub a₀, j (e m) = specP Q₂ h (j m) := by
  classical
  have hinj := injective_of_isNondeg j hQ₁
  set μ := GSpin.map j hQ₁
  -- `P(h) P(μ a₀) = P(μ a) P(h)`
  have hcomm : ∀ {g y z : GSpin Q₂}, g * y * g⁻¹ = z → ∀ v, specP Q₂ g (specP Q₂ y v) =
      specP Q₂ z (specP Q₂ g v) := fun {g y z} hgz v => by
    rw [← hgz, specP_mul_apply, specP_mul_apply, ← specP_mul_apply g⁻¹, inv_mul_cancel, map_one]
    rfl
  have hh' : h⁻¹ * μ a * h⁻¹⁻¹ = μ a₀ := by rw [← hh]; group
  -- transport of the moved spaces
  have htr : ∀ {b₀ b : GSpin Q₁} {g : GSpin Q₂}, g * μ b₀ * g⁻¹ = μ b →
      ∀ m ∈ movedSub b₀, ∃ m' ∈ movedSub b, j m' = specP Q₂ g (j m) := by
    intro b₀ b g hg m hm
    have hjm : j m ∈ movedSub (μ b₀) := by
      rw [movedSub_map]; exact ⟨m, hm, rfl⟩
    obtain ⟨y, hy⟩ := hjm
    have : specP Q₂ g (j m) ∈ movedSub (μ b) := by
      refine ⟨specP Q₂ g y, ?_⟩
      rw [← hy]
      simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, map_sub,
        hcomm hg]
    rw [movedSub_map] at this
    obtain ⟨m', hm', he⟩ := this
    exact ⟨m', hm', he⟩
  choose! f hfM hfj using fun m => htr hh m
  choose! f' hf'M hf'j using fun m => htr hh' m
  set M₀ := movedSub a₀
  set M := movedSub a
  have hfadd : ∀ m ∈ M₀, ∀ m'' ∈ M₀, f (m + m'') = f m + f m'' := fun m hm m'' hm'' => hinj (by
    rw [hfj _ (M₀.add_mem hm hm''), map_add, map_add, map_add, hfj _ hm, hfj _ hm''])
  have hfsmul : ∀ (c : F), ∀ m ∈ M₀, f (c • m) = c • f m := fun c m hm => hinj (by
    rw [hfj _ (M₀.smul_mem c hm), map_smul, map_smul, map_smul, hfj _ hm])
  have hf'add : ∀ m ∈ M, ∀ m'' ∈ M, f' (m + m'') = f' m + f' m'' := fun m hm m'' hm'' =>
    hinj (by rw [hf'j _ (M.add_mem hm hm''), map_add, map_add, map_add, hf'j _ hm, hf'j _ hm''])
  have hf'smul : ∀ (c : F), ∀ m ∈ M, f' (c • m) = c • f' m := fun c m hm => hinj (by
    rw [hf'j _ (M.smul_mem c hm), map_smul, map_smul, map_smul, hf'j _ hm])
  let φ : M₀ →ₗ[F] M :=
    { toFun := fun m => ⟨f m, hfM m m.2⟩
      map_add' := fun m m'' => Subtype.ext (hfadd m m.2 m'' m''.2)
      map_smul' := fun c m => Subtype.ext (hfsmul c m m.2) }
  let φ' : M →ₗ[F] M₀ :=
    { toFun := fun m => ⟨f' m, hf'M m m.2⟩
      map_add' := fun m m'' => Subtype.ext (hf'add m m.2 m'' m''.2)
      map_smul' := fun c m => Subtype.ext (hf'smul c m m.2) }
  have hφφ' : ∀ m : M, φ (φ' m) = m := fun m => Subtype.ext (hinj (by
    change j (f (f' m)) = j m
    rw [hfj _ (hf'M m m.2), hf'j _ m.2, ← specP_mul_apply, mul_inv_cancel, map_one]; rfl))
  have hφ'φ : ∀ m : M₀, φ' (φ m) = m := fun m => Subtype.ext (hinj (by
    change j (f' (f m)) = j m
    rw [hf'j _ (hfM m m.2), hfj _ m.2, ← specP_mul_apply, inv_mul_cancel, map_one]; rfl))
  let fe : (Q₁.restrict M₀).IsometryEquiv (Q₁.restrict M) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap φ φ' (LinearMap.ext hφφ') (LinearMap.ext hφ'φ)
      map_app' := fun m => by
        change Q₁ (f m) = Q₁ m
        rw [← j.map_app, hfj _ m.2, specP_isometry, j.map_app] }
  have hc₀ := isCompl_fixedSub_movedSub a₀ (fixedSub_inf_movedSub_of_isSS a₀ hss₀)
  have hnd : (Q₁.restrict M₀).Nondegenerate :=
    (isNondeg_iff_nondegenerate _).1 (isNondeg_comp_subtype (fun u hu w hw => by
      rw [bform_comm]; exact fixedSub_orthogonal_movedSub a₀ w hw u hu) hQ₁ hc₀.symm)
  obtain ⟨e, he⟩ := QuadraticMap.IsometryEquiv.exists_extension fe hnd
  have hem : ∀ m ∈ M₀, e m = f m := fun m hm => he ⟨m, hm⟩
  refine ⟨e, fun v => ?_, fun m hm => by rw [hem m hm, hfj m hm]⟩
  obtain ⟨u, hu, m, hm, rfl⟩ := Submodule.mem_sup.1 (hc₀.sup_eq_top ▸ Submodule.mem_top (x := v))
  have hPm : specP Q₁ a₀ m ∈ M₀ :=
    mapsTo_range_sub_one_of_commute (Commute.refl _) _ hm
  have hu' : specP Q₁ a₀ u = u := by rw [mem_fixedSub_iff, LinearEquiv.coe_coe] at hu; exact hu
  -- the fixed part goes to `V'_a`
  have heu : e u ∈ fixedSub a := by
    refine mem_fixedSub_of_forall_polar hQ₁ a fun w hw => ?_
    have hw₀ : f (f' w) = w := congrArg Subtype.val (hφφ' ⟨w, hw⟩)
    rw [← hw₀, ← hem _ (hf'M w hw)]
    simp only [QuadraticMap.polar, ← map_add, QuadraticMap.IsometryEquiv.map_app]
    have := fixedSub_orthogonal_movedSub a₀ u hu _ (hf'M w hw)
    rw [← QuadraticMap.polar, polar_eq_two_mul_bform, this, mul_zero]
  rw [mem_fixedSub_iff, LinearEquiv.coe_coe] at heu
  rw [map_add, map_add, map_add, map_add, hu', heu, hem _ hPm, hem _ hm]
  congr 1
  apply hinj
  rw [hfj _ hPm, ← specP_map_apply j hQ₁, hcomm hh, ← hfj _ hm, specP_map_apply j hQ₁]

end Finite

section ConjClassesFinite

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}

omit [FiniteDimensional K V] in
/-- `det(z ↦ g z)` on `C(V)` for `g ∈ GSpin(V)`: `det(g) det(g⁻¹) = 1`. -/
theorem det_mulLeft_mul_inv (g : GSpin Q) :
    LinearMap.det (LinearMap.mulLeft K ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) *
      LinearMap.det (LinearMap.mulLeft K (((g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) :
        CliffordAlgebra Q)) = 1 := by
  rw [← LinearMap.det_comp, ← LinearMap.mulLeft_mul, ← Units.val_mul, ← Subgroup.coe_mul,
    mul_inv_cancel, Subgroup.coe_one, Units.val_one, LinearMap.mulLeft_one, LinearMap.det_id]

omit [FiniteDimensional K V] in
/-- `det(z ↦ y z)` on `C(V)` is a conjugation-invariant function on `GSpin(V)`. -/
theorem det_mulLeft_conj (g y : GSpin Q) :
    LinearMap.det (LinearMap.mulLeft K (((g * y * g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q)) =
      LinearMap.det (LinearMap.mulLeft K ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
  have h1 := det_mulLeft_mul_inv (Q := Q) g
  simp only [Subgroup.coe_mul, Units.val_mul, LinearMap.mulLeft_mul, LinearMap.det_comp]
  linear_combination (LinearMap.det (LinearMap.mulLeft K
    ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))) * h1

/-- Under `y ↦ y c` (`c` a central scalar), `det(z ↦ y z)` on `C(V)` scales by `c^N`,
`N = dim C(V)`. -/
theorem det_mulLeft_mul_scalar (y : GSpin Q) (c : Kˣ) :
    LinearMap.det (LinearMap.mulLeft K (((y * scalarGSpin Q c : GSpin Q) : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q)) = (c : K) ^ finrank K (CliffordAlgebra Q) *
      LinearMap.det (LinearMap.mulLeft K ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
  rw [← LinearMap.det_smul]
  congr 1
  ext z
  simp [scalarGSpin, Algebra.smul_def, Algebra.commutes]

/-- `det(z ↦ y z)` on `C(V)`, as a character `GSpin(V) →* Kˣ`. -/
def detMulLeft (Q : QuadraticForm K V) : GSpin Q →* Kˣ where
  toFun y := Units.mk0 (LinearMap.det (LinearMap.mulLeft K ((y : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q))) fun h0 => by
    have := det_mulLeft_mul_inv (Q := Q) y
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  map_one' := Units.ext (by simp)
  map_mul' y z := Units.ext (by simp [LinearMap.mulLeft_mul, LinearMap.det_comp])

/-- **Finitely many classes in a set of `P`-conjugates.** Let `M ≤ GSpin(V)` be the preimage under
`P` of a group `Γ` of linear automorphisms, and `χ` a character of `GSpin(V)` with
`χ(c) = c ^ N` on central scalars (`N > 0`).  A set `S ⊆ M` all of whose elements `a` have
`χ a = χ a₀` and `P(a) = e P(a₀) e⁻¹` for an isometry `e ∈ Γ` meets only finitely many
`M`-conjugacy classes: `a` is `M`-conjugate to `b c` with `b` one of two base points (one per
value `±1` of `det e`) and `c` a root of `X ^ N = χ a₀ / χ b`. -/
theorem finite_conjClasses_of_isometry_conj (hQ : IsNondeg Q)
    {Γ : Subgroup (V ≃ₗ[K] V)} {M : Subgroup (GSpin Q)} (hM : ∀ k, k ∈ M ↔ specP Q k ∈ Γ)
    (χ : GSpin Q →* Kˣ) {N : ℕ} (hN : 0 < N) (hχ : ∀ c, χ (scalarGSpin Q c) = c ^ N)
    (a₀ : M) (S : Set M)
    (hS : ∀ a ∈ S, χ a = χ a₀ ∧ ∃ e : V ≃ₗ[K] V, (∀ v, Q (e v) = Q v) ∧ e ∈ Γ ∧
      e * specP Q a₀ = specP Q a * e) :
    (ConjClasses.mk '' S).Finite := by
  classical
  -- Isometries in `Γ` of determinant `1` are `P` of elements of `M`.
  have hlift : ∀ g : V ≃ₗ[K] V, (∀ v, Q (g v) = Q v) → g ∈ Γ → LinearEquiv.det g = 1 →
      ∃ k : M, specP Q k = g := fun g hg hΓ hdet => by
    obtain ⟨k, hk⟩ := gspin_specP_surjective_SO Q hQ g hg (by
      rw [← LinearEquiv.coe_det, hdet, Units.val_one])
    exact ⟨⟨k, (hM k).2 (hk ▸ hΓ)⟩, hk⟩
  have hdet : ∀ g : V ≃ₗ[K] V, (∀ v, Q (g v) = Q v) →
      LinearEquiv.det g = 1 ∨ LinearEquiv.det g = -1 := fun g hg => by
    rcases det_isometryEquiv_eq_one_or hQ ⟨g, hg⟩ with h | h
    · exact Or.inl (Units.ext (by rw [LinearEquiv.coe_det]; exact h))
    · exact Or.inr (Units.ext (by rw [LinearEquiv.coe_det]; exact h))
  have hisom_mul : ∀ g h : V ≃ₗ[K] V, (∀ v, Q (g v) = Q v) → (∀ v, Q (h v) = Q v) →
      ∀ v, Q ((g * h) v) = Q v := fun g h hg hh v => by
    rw [mul_apply_eq_comp, hg, hh]
  have hisom_inv : ∀ g : V ≃ₗ[K] V, (∀ v, Q (g v) = Q v) → ∀ v, Q (g⁻¹ v) = Q v :=
    fun g hg v => by rw [← hg (g⁻¹ v), ← mul_apply_eq_comp, mul_inv_cancel]; rfl
  have hdetP : ∀ a : GSpin Q, LinearEquiv.det (specP Q a) = 1 := fun a =>
    Units.ext (by rw [LinearEquiv.coe_det, det_specP, Units.val_one])
  -- Step 1: a second base point `a₁`, for conjugating isometries of determinant `-1`.
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : M, ∀ r : V ≃ₗ[K] V, (∀ v, Q (r v) = Q v) → r ∈ Γ →
      LinearEquiv.det r = -1 → ∃ k : M, specP Q ↑(k * a₁ * k⁻¹) = r * specP Q a₀ * r⁻¹ := by
    by_cases hr : ∃ r : V ≃ₗ[K] V, (∀ v, Q (r v) = Q v) ∧ r ∈ Γ ∧ LinearEquiv.det r = -1
    · obtain ⟨r₀, hr₀Q, hr₀Γ, hr₀⟩ := hr
      have hPa₀ : ∀ v, Q (specP Q a₀ v) = Q v := specP_isometry _
      obtain ⟨a₁, ha₁⟩ := hlift (r₀ * specP Q a₀ * r₀⁻¹)
        (hisom_mul _ _ (hisom_mul _ _ hr₀Q hPa₀) (hisom_inv _ hr₀Q))
        (Γ.mul_mem (Γ.mul_mem hr₀Γ ((hM _).1 a₀.property)) (Γ.inv_mem hr₀Γ)) (by simp [hdetP])
      refine ⟨a₁, fun r hrQ hrΓ hr => ?_⟩
      obtain ⟨k, hk⟩ := hlift (r * r₀⁻¹) (hisom_mul _ _ hrQ (hisom_inv _ hr₀Q))
        (Γ.mul_mem hrΓ (Γ.inv_mem hr₀Γ)) (by rw [map_mul, map_inv, hr, hr₀]; simp)
      refine ⟨k, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hk, ha₁]
      group
    · exact ⟨a₀, fun r hrQ hrΓ hr' => absurd ⟨r, hrQ, hrΓ, hr'⟩ hr⟩
  -- Step 2: every `a ∈ S` is `M`-conjugate to `P`-preimage of `P(a₀)` or of `P(a₁)`.
  have hscM : ∀ c : Kˣ, scalarGSpin Q c ∈ M := fun c => by
    rw [hM, specP_scalarGSpin_eq_one]; exact Γ.one_mem
  let sc : K → M := fun c => if h : c = 0 then 1 else ⟨scalarGSpin Q (Units.mk0 c h), hscM _⟩
  refine Set.Finite.subset ((Set.toFinite ({a₀, a₁} : Set M)).biUnion fun b _ =>
    (((Polynomial.nthRoots N (((χ a₀ / χ b : Kˣ)) : K)).toFinset.finite_toSet).image
      fun c => ConjClasses.mk (b * sc c))) ?_
  rintro _ ⟨a, haS, rfl⟩
  obtain ⟨hχa, e, heQ, heΓ, he⟩ := hS a haS
  obtain ⟨b, hb, k, hk⟩ : ∃ b ∈ ({a₀, a₁} : Set M), ∃ k : M,
      specP Q ↑(k * b * k⁻¹) = specP Q a := by
    have hPa : specP Q a = e * specP Q a₀ * e⁻¹ := by rw [he, mul_inv_cancel_right]
    rcases hdet e heQ with hd | hd
    · obtain ⟨k, hk⟩ := hlift e heQ heΓ hd
      exact ⟨a₀, Or.inl rfl, k, by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hk, hPa]⟩
    · obtain ⟨k, hk⟩ := ha₁ e heQ heΓ hd
      exact ⟨a₁, Or.inr rfl, k, hk.trans hPa.symm⟩
  -- Step 3: `a = k (b c) k⁻¹` with `c` central, and `c ^ N = χ a₀ / χ b`.
  have hker : (↑(k * b * k⁻¹) : GSpin Q)⁻¹ * a ∈ (specP Q).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hk, inv_mul_cancel]
  rw [ker_specP hQ] at hker
  obtain ⟨c, hc⟩ := hker
  have ha : a = k * (b * ⟨scalarGSpin Q c, hscM c⟩) * k⁻¹ := by
    have hcen := Subgroup.mem_center_iff.mp (scalarGSpin_mem_center Q c) (k⁻¹ : M)
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hc hcen ⊢
    calc (a : GSpin Q) = ↑k * ↑b * (↑k)⁻¹ * ((↑k * ↑b * (↑k)⁻¹)⁻¹ * ↑a) := by group
      _ = ↑k * (↑b * scalarGSpin Q c) * (↑k)⁻¹ := by rw [← hc, mul_assoc, hcen]; group
  have hcN : c ^ N = χ a₀ / χ b := by
    have h1 : χ a = χ b * c ^ N := by
      rw [ha, ← hχ c]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      rw [mul_comm, inv_mul_cancel_left]
    rw [eq_div_iff_mul_eq', mul_comm, ← h1, hχa]
  refine Set.mem_biUnion hb ⟨(c : K), ?_, ?_⟩
  · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hN,
      ← Units.val_pow_eq_pow_val, hcN]
  · simp only [sc, Units.ne_zero, dite_false, Units.mk0_val]
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    exact ⟨k, ha.symm⟩

end ConjClassesFinite

section FiniteMap

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
  [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
  {Q₁ : QuadraticForm F V₁} {Q₂ : QuadraticForm F V₂}

/-- **Finiteness of `X^M`-type class sets over an isometric embedding**: for an isometric
embedding `j : V₁ → V₂` of a nondegenerate space and `x₂ ∈ GSpin(V₂)` semisimple, the
`GSpin(V₁)(F)`-classes of elements `a` with `C(j)(a)` conjugate to `x₂` are finitely many.
Witt (`exists_isometryEquiv_conj_of_map_conj`) makes all `P(a)` conjugate under `O(V₁)`, and
`finite_conjClasses_of_isometry_conj` bounds the remaining `det = ±1` and central scalar
ambiguity using `detMulLeft Q₂ ∘ C(j)`. -/
theorem finite_conjClasses_map (hQ₁ : IsNondeg Q₁) (j : Q₁ →qᵢ Q₂) {x₂ : GSpin Q₂}
    (hss : IsSS F ((x₂ : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂)) :
    {c : ConjClasses (GSpin Q₁) |
      ∃ a, ConjClasses.mk a = c ∧ ∃ g, GSpin.map j hQ₁ a = g * x₂ * g⁻¹}.Finite := by
  classical
  set μ := GSpin.map j hQ₁
  set S := {c : ConjClasses (GSpin Q₁) | ∃ a, ConjClasses.mk a = c ∧ ∃ g, μ a = g * x₂ * g⁻¹}
  rcases S.eq_empty_or_nonempty with hS | ⟨_, a₀, rfl, g₀, hg₀⟩
  · rw [hS]; exact Set.finite_empty
  have hss₀ : IsSS F ((a₀ : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁) := by
    rw [← isSS_map_iff j hQ₁, ← GSpin.coe_map]
    change IsSS F ((μ a₀ : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂)
    rw [hg₀]
    simpa using (isSS_units_conj (g₀ : (CliffordAlgebra Q₂)ˣ) _).2 hss
  let χ := (detMulLeft Q₂).comp μ
  have hfin := finite_conjClasses_of_isometry_conj hQ₁ (Γ := ⊤) (M := ⊤) (fun _ => by simp) χ
    (N := finrank F (CliffordAlgebra Q₂)) Module.finrank_pos
    (fun c => Units.ext (by
      simp only [χ, MonoidHom.comp_apply, μ, map_scalarGSpin]
      simpa [detMulLeft] using det_mulLeft_mul_scalar (1 : GSpin Q₂) c))
    ⟨a₀, trivial⟩ {a | ∃ g, μ a = g * x₂ * g⁻¹} (fun a ⟨g, hg⟩ => by
      have hh : (g * g₀⁻¹) * μ a₀ * (g * g₀⁻¹)⁻¹ = μ a := by rw [hg₀, hg]; group
      obtain ⟨e, he, -⟩ := exists_isometryEquiv_conj_of_map_conj hQ₁ j hss₀ hh
      refine ⟨Units.ext ?_, e.toLinearEquiv, e.map_app, trivial,
        LinearEquiv.ext fun v => he v⟩
      change LinearMap.det _ = LinearMap.det _
      rw [hg, hg₀, det_mulLeft_conj, det_mulLeft_conj])
  refine (hfin.image (ConjClasses.map (⊤ : Subgroup (GSpin Q₁)).subtype)).subset ?_
  rintro _ ⟨a, rfl, hg⟩
  exact ⟨ConjClasses.mk ⟨a, trivial⟩, ⟨⟨a, trivial⟩, hg, rfl⟩, rfl⟩

end FiniteMap

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

/-- **`T_t(F)/A(F)` compact gives bounded coefficients**: for `t ∈ Γ(G,H)`, every
`g ↦ polar(u', P(g) u)` is continuous on `T_t(F)`, invariant under the scalars, hence bounded on
the compact quotient. -/
theorem bddCoeff_of_isGammaElt {t : ↥(GSpin d.QW)} (ht : d.IsGammaElt t) : BddCoeff t := by
  intro u u'
  have : CompactSpace (d.TorusQuot (d.torusOf t)) := ht.2.2
  let φ : ↥(d.torusOf t) → F := fun g =>
    QuadraticMap.polar d.QW u' (specP d.QW (g : ↥(GSpin d.QW)) u)
  have hPc : Continuous fun g : ↥(d.torusOf t) => specP d.QW (g : ↥(GSpin d.QW)) u := by
    have hn : Continuous fun g : ↥(d.torusOf t) =>
        ((g : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    simp only [specP_apply_eq]
    exact (IsModuleTopology.continuous_of_linearMap (CliffordAlgebra.ιInv d.QW)).comp
      ((Units.continuous_val.comp hn).mul (continuous_const.mul (Units.continuous_coe_inv.comp hn)))
  have hφc : Continuous φ :=
    (LinearMap.continuous_of_finiteDimensional (QuadraticMap.polarBilin d.QW u')).comp hPc
  have hφinv : ∀ a b : ↥(d.torusOf t),
      (QuotientGroup.leftRel (d.scalarsIn (d.torusOf t))) a b → φ a = φ b := by
    intro a b hab
    obtain ⟨c, hc⟩ := (Subgroup.mem_subgroupOf).1 (QuotientGroup.leftRel_apply.1 hab)
    have hb : (b : ↥(GSpin d.QW)) = (a : ↥(GSpin d.QW)) * scalarGSpin d.QW c := by
      rw [hc]; simp
    simp only [φ, hb, map_mul, specP_scalarGSpin_eq_one, mul_one]
  let ψ : d.TorusQuot (d.torusOf t) → F := Quotient.lift φ hφinv
  have hψc : Continuous ψ := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hφc
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hψc.continuousOn
  exact ⟨C, fun g hg hfix =>
    hC (QuotientGroup.mk ⟨g, Subgroup.mem_centralizer_singleton_iff.2 hg, hfix⟩) (Set.mem_univ _)⟩

end GGPData

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- **The `W`-component of a conjugate of `t ∈ Γ(G,H)` in a flag Levi subgroup**: if
`g t g⁻¹ ∈ M_{F_W}` and the weight-zero space of the splitting is `im j`, then `g t g⁻¹` lies in the
image of `GSpin(X) → GSpin(W)` (trivial `GL`-part; a variant of the argument of Waldspurger,
arXiv 0904.0314, §7.2, p. 119, for special orthogonal groups, which goes through
`g⁻¹ A_L g ⊆ Z_G(t)` and the anisotropy of `T`). -/
theorem conj_mem_range_map_fst (L : d.FlagLeviDatum) {X : Type*} [AddCommGroup X] [Module F X]
    [FiniteDimensional F X] {QX : QuadraticForm F X} (hX : IsNondeg QX) (j : QX →qᵢ d.QW)
    (h0 : wtSpan L.bW L.wtW 0 = LinearMap.range j.toLinearMap) {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t) (g : ↥(GSpin d.QW)) (hg : g * t * g⁻¹ ∈ flagLevi (Q := d.QW) L.bW L.wtW) :
    g * t * g⁻¹ ∈ (GSpin.map j hX).range :=
  mem_range_map_of_mem_flagLevi d.nondeg L.hsW hX j h0 ((d.isSS_conj t g).2 ht.1)
    ((d.bddCoeff_of_isGammaElt ht).conj g) hg

/-- **The `V`-component of a conjugate of `t ∈ Γ(G,H)` in a flag Levi subgroup**: the same for
`g t g⁻¹ ∈ M_{F_V}`, `t` viewed in `GSpin(V)`. -/
theorem conj_mem_range_map_snd (L : d.FlagLeviDatum) {X : Type*} [AddCommGroup X] [Module F X]
    [FiniteDimensional F X] {QX : QuadraticForm F X} (hX : IsNondeg QX) (j : QX →qᵢ d.QV)
    (h0 : wtSpan L.bV L.wtV 0 = LinearMap.range j.toLinearMap) {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t) (g : ↥(GSpin d.QV))
    (hg : g * d.incl t * g⁻¹ ∈ flagLevi (Q := d.QV) L.bV L.wtV) :
    g * d.incl t * g⁻¹ ∈ (GSpin.map j hX).range := by
  have hss : IsSS F (((d.incl t : ↥(GSpin d.QV)) : (CliffordAlgebra d.QV)ˣ) :
      CliffordAlgebra d.QV) := by
    simp only [incl, GSpin.coe_map]
    exact (isSS_map_iff _ d.nondeg _).2 ht.1
  refine mem_range_map_of_mem_flagLevi d.nondeg_QV L.hsV hX j h0
    ((isSS_units_conj (g : (CliffordAlgebra d.QV)ˣ) _).2 hss)
    (((d.bddCoeff_of_isGammaElt ht).map d.nondeg_QV _ d.nondeg).conj g) hg

/-- **Every element of `X^M((t, t))` has trivial `GL`-part** (the first step of the class analysis
in the proof of Thesis Lemma 7.3.1; a variant of the argument of Waldspurger, arXiv 0904.0314, §7.2,
p. 119, for special orthogonal groups, which goes through `g⁻¹ A_L g ⊆ Z_G(t)` and the anisotropy of
`T`): for `t ∈ Γ(G,H)` and a flag Levi datum whose weight-zero spaces are the images of isometric
embeddings `jW : X_W → W`, `jV : X_V → V`, every element of `M(F)` that is `G(F)`-conjugate to
`(t, t)` is `(C(jW) a, C(jV) b)` for some `a ∈ GSpin(X_W)`, `b ∈ GSpin(X_V)`. -/
theorem FlagLeviDatum.exists_pair_map_of_conj_diag (L : d.FlagLeviDatum) {XW XV : Type*}
    [AddCommGroup XW] [Module F XW] [FiniteDimensional F XW] [AddCommGroup XV] [Module F XV]
    [FiniteDimensional F XV] {QXW : QuadraticForm F XW} {QXV : QuadraticForm F XV}
    (hXW : IsNondeg QXW) (hXV : IsNondeg QXV) (jW : QXW →qᵢ d.QW) (jV : QXV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap) {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t) {m : ↥d.G} (hm : m ∈ L.M) {g : ↥d.G} (hg : g * d.diag t * g⁻¹ = m) :
    ∃ (a : GSpin QXW) (b : GSpin QXV), m = d.pair (GSpin.map jW hXW a, GSpin.map jV hXV b) := by
  have h1 : d.fst g * t * (d.fst g)⁻¹ = d.fst m := by
    rw [← hg, map_mul, map_mul, map_inv, fst_diag]
  have h2 : d.snd g * d.incl t * (d.snd g)⁻¹ = d.snd m := by
    rw [← hg, map_mul, map_mul, map_inv, snd_diag]
  obtain ⟨a, ha⟩ := conj_mem_range_map_fst L hXW jW hW0 ht (d.fst g) (h1 ▸ hm.1)
  obtain ⟨b, hb⟩ := conj_mem_range_map_snd L hXV jV hV0 ht (d.snd g) (h2 ▸ hm.2)
  refine ⟨a, b, ?_⟩
  rw [ha, hb, h1, h2, pair_fst_snd]

/-- **The classes of `X^M((t, t))`** (the same statement for `relConjClasses`, the set `X^M(x)` of
Waldspurger, arXiv 0904.0314, §2.3, p. 14): each is the `M(F)`-class of an element
`(C(jW) a, C(jV) b)`. -/
theorem FlagLeviDatum.exists_pair_map_of_mem_relConjClasses (L : d.FlagLeviDatum) {XW XV : Type*}
    [AddCommGroup XW] [Module F XW] [FiniteDimensional F XW] [AddCommGroup XV] [Module F XV]
    [FiniteDimensional F XV] {QXW : QuadraticForm F XW} {QXV : QuadraticForm F XV}
    (hXW : IsNondeg QXW) (hXV : IsNondeg QXV) (jW : QXW →qᵢ d.QW) (jV : QXV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap) {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t) {c : ConjClasses ↥L.Mamb}
    (hc : c ∈ relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)) :
    ∃ (a : GSpin QXW) (b : GSpin QXV) (hab : ((d.pair (GSpin.map jW hXW a,
        GSpin.map jV hXV b) : ↥d.G) : d.ambientˣ) ∈ L.Mamb),
      c = ConjClasses.mk ⟨_, hab⟩ := by
  obtain ⟨⟨_, ⟨m, hm, rfl⟩⟩, rfl, g, hg, hgm⟩ := hc
  obtain ⟨a, b, hab⟩ := L.exists_pair_map_of_conj_diag hXW hXV jW jV hW0 hV0 ht (m := m) hm
    (g := ⟨g, hg⟩) (Subtype.ext (by simpa using hgm))
  subst hab
  exact ⟨a, b, ⟨_, hm, rfl⟩, rfl⟩

/-- **`X^M((t, t))` described** (Waldspurger, arXiv 0904.0314, §2.3, p. 14, at `x = (t, t)`; used
in the proof of Thesis Lemma 7.3.1): for `t ∈ Γ(G,H)` and a flag Levi datum whose weight-zero
spaces are `im jW`, `im jV`, the classes in `X^M((t, t))` are exactly the `M(F)`-classes of the
elements `(C(jW) a, C(jV) b)` with `C(jW) a` conjugate to `t` in `GSpin(W)` and `C(jV) b`
conjugate to `t` in `GSpin(V)`. -/
theorem FlagLeviDatum.mem_relConjClasses_diag_iff (L : d.FlagLeviDatum) {XW XV : Type*}
    [AddCommGroup XW] [Module F XW] [FiniteDimensional F XW] [AddCommGroup XV] [Module F XV]
    [FiniteDimensional F XV] {QXW : QuadraticForm F XW} {QXV : QuadraticForm F XV}
    (hXW : IsNondeg QXW) (hXV : IsNondeg QXV) (jW : QXW →qᵢ d.QW) (jV : QXV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap) {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t) (c : ConjClasses ↥L.Mamb) :
    c ∈ relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ) ↔
      ∃ (a : GSpin QXW) (b : GSpin QXV) (hab : ((d.pair (GSpin.map jW hXW a,
          GSpin.map jV hXV b) : ↥d.G) : d.ambientˣ) ∈ L.Mamb),
        (∃ g, GSpin.map jW hXW a = g * t * g⁻¹) ∧
        (∃ g, GSpin.map jV hXV b = g * d.incl t * g⁻¹) ∧ c = ConjClasses.mk ⟨_, hab⟩ := by
  have hle : L.Mamb ≤ d.G := by
    rintro _ ⟨m, -, rfl⟩
    exact m.2
  constructor
  · intro hc
    obtain ⟨a, b, hab, rfl⟩ :=
      L.exists_pair_map_of_mem_relConjClasses hXW hXV jW jV hW0 hV0 ht hc
    obtain ⟨g, hg, hgx⟩ := (mem_relConjClasses_mk hle ⟨_, hab⟩).1 hc
    have hg' : (⟨g, hg⟩ : ↥d.G) * d.diag t * (⟨g, hg⟩ : ↥d.G)⁻¹ =
        d.pair (GSpin.map jW hXW a, GSpin.map jV hXV b) := Subtype.ext hgx
    refine ⟨a, b, hab, ⟨d.fst ⟨g, hg⟩, ?_⟩, ⟨d.snd ⟨g, hg⟩, ?_⟩, rfl⟩
    · have := congrArg d.fst hg'
      rw [map_mul, map_mul, map_inv, d.fst_diag, fst_pair] at this
      exact this.symm
    · have := congrArg d.snd hg'
      rw [map_mul, map_mul, map_inv, d.snd_diag, snd_pair] at this
      exact this.symm
  · rintro ⟨a, b, hab, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩, rfl⟩
    refine (mem_relConjClasses_mk hle ⟨_, hab⟩).2 ⟨((d.pair (g₁, g₂) : ↥d.G) : d.ambientˣ),
      (d.pair (g₁, g₂)).2, ?_⟩
    rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, ← Subgroup.coe_mul]
    refine congrArg Subtype.val ?_
    rw [← d.pair_fst_snd (d.diag t), d.fst_diag, d.snd_diag, ← map_inv, ← map_mul, ← map_mul,
      Prod.inv_mk, Prod.mk_mul_mk, Prod.mk_mul_mk, hg₁, hg₂]

/-- **`X^M((t, t))` is finite** for `t ∈ Γ(G,H)` (needed for the sum over `X^M(x)` in Waldspurger,
arXiv 0904.0314, §2.3, Lemme (ii), p. 15, at `x = (t, t)`; used in the proof of Thesis
Lemma 7.3.1): each class is that of `(C(jW) a, C(jV) b)`
(`exists_pair_map_of_mem_relConjClasses`), it depends only on the classes of `a` and `b`
(`GSpin.map_mem_flagLevi`), and these are finitely many (`finite_conjClasses_map`). -/
theorem FlagLeviDatum.finite_relConjClasses (L : d.FlagLeviDatum) {XW XV : Type*}
    [AddCommGroup XW] [Module F XW] [FiniteDimensional F XW] [AddCommGroup XV] [Module F XV]
    [FiniteDimensional F XV] {QXW : QuadraticForm F XW} {QXV : QuadraticForm F XV}
    (hXW : IsNondeg QXW) (hXV : IsNondeg QXV) (jW : QXW →qᵢ d.QW) (jV : QXV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap) {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t) :
    (relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)).Finite := by
  classical
  set μW := GSpin.map jW hXW
  set μV := GSpin.map jV hXV
  have hssV : IsSS F (((d.incl t : ↥(GSpin d.QV)) : (CliffordAlgebra d.QV)ˣ) :
      CliffordAlgebra d.QV) := by
    simp only [incl, GSpin.coe_map]
    exact (isSS_map_iff _ d.nondeg _).2 ht.1
  have hA := finite_conjClasses_map hXW jW ht.1
  have hB := finite_conjClasses_map hXV jV hssV
  have hmemM : ∀ (a : GSpin QXW) (b : GSpin QXV), d.pair (μW a, μV b) ∈ L.M := fun a b =>
    ⟨GSpin.map_mem_flagLevi jW hXW L.bW L.wtW L.hsW.orth hW0 a,
      GSpin.map_mem_flagLevi jV hXV L.bV L.wtV L.hsV.orth hV0 b⟩
  let Φ : ConjClasses (GSpin QXW) × ConjClasses (GSpin QXV) → ConjClasses ↥L.Mamb :=
    fun p => ConjClasses.mk ⟨_, ⟨_, hmemM p.1.exists_rep.choose p.2.exists_rep.choose, rfl⟩⟩
  refine ((hA.prod hB).image Φ).subset ?_
  intro c hc
  obtain ⟨a, b, hab, rfl⟩ :=
    L.exists_pair_map_of_mem_relConjClasses hXW hXV jW jV hW0 hV0 ht hc
  -- `(μW a, μV b)` is `G`-conjugate to `(t, t)`
  have hle : L.Mamb ≤ d.G := by
    rintro _ ⟨m, -, rfl⟩
    exact m.2
  obtain ⟨g, hg, hgx⟩ := (mem_relConjClasses_mk hle ⟨_, hab⟩).1 hc
  set g' : ↥d.G := ⟨g, hg⟩
  have hg' : g' * d.diag t * g'⁻¹ = d.pair (μW a, μV b) := Subtype.ext hgx
  have h1 : μW a = d.fst g' * t * (d.fst g')⁻¹ := by
    have := congrArg d.fst hg'
    rw [map_mul, map_mul, map_inv, d.fst_diag, fst_pair] at this
    exact this.symm
  have h2 : μV b = d.snd g' * d.incl t * (d.snd g')⁻¹ := by
    have := congrArg d.snd hg'
    rw [map_mul, map_mul, map_inv, d.snd_diag, snd_pair] at this
    exact this.symm
  refine ⟨(ConjClasses.mk a, ConjClasses.mk b), ⟨⟨a, rfl, _, h1⟩, ⟨b, rfl, _, h2⟩⟩, ?_⟩
  -- the representatives are conjugate to `a` and `b`
  set a' := (ConjClasses.mk a).exists_rep.choose
  set b' := (ConjClasses.mk b).exists_rep.choose
  have ha' : ConjClasses.mk a' = ConjClasses.mk a := (ConjClasses.mk a).exists_rep.choose_spec
  have hb' : ConjClasses.mk b' = ConjClasses.mk b := (ConjClasses.mk b).exists_rep.choose_spec
  obtain ⟨k, hk⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 ha')
  obtain ⟨k', hk'⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hb')
  change ConjClasses.mk _ = ConjClasses.mk _
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  refine ⟨⟨_, ⟨_, hmemM k k', rfl⟩⟩, Subtype.ext ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  rw [← map_inv, ← map_mul, ← map_mul]
  rw [Subgroup.coe_subtype]
  refine congrArg Subtype.val ?_
  rw [← map_inv, ← map_mul, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk, Prod.mk_mul_mk, ← map_inv,
    ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul, hk, hk']

/-- **`X^M((t, t))` is finite for every flag Levi datum** (`FlagLeviDatum.finite_relConjClasses`
with the weight-zero spaces themselves, embedded by inclusion; nondegenerate by
`isNondeg_comp_wtSpan_zero`). -/
theorem FlagLeviDatum.finite_relConjClasses_of_isGammaElt (L : d.FlagLeviDatum)
    {t : ↥(GSpin d.QW)} (ht : d.IsGammaElt t) :
    (relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)).Finite := by
  exact L.finite_relConjClasses (isNondeg_comp_wtSpan_zero d.nondeg L.hsW.orth)
    (isNondeg_comp_wtSpan_zero d.nondeg_QV L.hsV.orth)
    ⟨(wtSpan L.bW L.wtW 0).subtype, fun _ => rfl⟩ ⟨(wtSpan L.bV L.wtV 0).subtype, fun _ => rfl⟩
    (Submodule.range_subtype _).symm (Submodule.range_subtype _).symm ht

end GGPData

end GSpinGGP
