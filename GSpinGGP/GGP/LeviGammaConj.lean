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
centre, while a nontrivial `GL`-part would give an unbounded one-parameter subgroup of it.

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
    p.projection q hpq (T v) = T (p.projection q hpq v) := by
  have h1 := Submodule.projection_apply_mem hpq v
  have h2 := Submodule.sub_projection_mem hpq v
  conv_lhs => rw [show v = p.projection q hpq v + (v - p.projection q hpq v) by abel]
  rw [map_add, map_add, Submodule.projection_apply_of_mem_left hpq (hp _ h1),
    Submodule.projection_apply_of_mem_right hpq (hq _ h2), add_zero]

end Projection

/-! ## 2. Weight-diagonal endomorphisms -/

section WtDiag

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}

/-- An endomorphism acting on each basis vector by a scalar depending only on its weight acts by
that scalar on every homogeneous vector. -/
theorem apply_of_isHomog {E : V →ₗ[K] V} {c : ℤ → K} (hE : ∀ i, E (b i) = c (wt i) • b i)
    {v : V} {w : ℤ} (hv : IsHomog b wt v w) : E v = c w • v := by
  classical
  conv_lhs => rw [← b.sum_repr v]
  conv_rhs => rw [← b.sum_repr v]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hwi : wt i = w
  · rw [map_smul, hE, hwi, smul_comm]
  · rw [hv i hwi, zero_smul, map_zero, smul_zero]

/-- A weight-diagonal endomorphism commutes with `P(g)` for `g` in the Levi subgroup. -/
theorem commute_of_mem_flagLevi [Invertible (2 : K)] {Q : QuadraticForm K V} {g : GSpin Q}
    (hg : g ∈ flagLevi (Q := Q) b wt) {E : V →ₗ[K] V} {c : ℤ → K}
    (hE : ∀ i, E (b i) = c (wt i) • b i) :
    E ∘ₗ (specP Q g : V →ₗ[K] V) = (specP Q g : V →ₗ[K] V) ∘ₗ E := by
  refine b.ext fun i => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hE, map_smul]
  exact apply_of_isHomog hE (mem_flagLevi_iff.1 hg i)

end WtDiag

/-! ## 3. Bounded tori and the trivial `GL`-part -/

section Moved

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V}

/-- An element whose image commutes with `P(x)` preserves `V''_x = Im(P(x) − 1)`. -/
theorem specP_mem_movedSub_of_commute {x g : GSpin Q} (h : Commute (specP Q g) (specP Q x))
    {v : V} (hv : v ∈ movedSub x) : specP Q g v ∈ movedSub x := by
  obtain ⟨y, rfl⟩ := hv
  refine ⟨specP Q g y, ?_⟩
  have := congrArg (fun e : V ≃ₗ[K] V => e y) h.eq
  simp only [mul_apply_eq_comp] at this
  simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, map_sub, this]

variable (x : GSpin Q) (hc : IsCompl (movedSub x) (fixedSub x))

/-- The map equal to `P(g)` on `V''_x` and to the identity on `V'_x` (helper for
`fixes_basis_of_mem_flagLevi`; an isometry when `P(g)` commutes with `P(x)`). -/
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
      (specP_mem_movedSub_of_commute hh (Submodule.projection_apply_mem hc v))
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
  rw [movedPart_apply, QuadraticMap.map_add Q, horth _ (specP_mem_movedSub_of_commute hg hm),
    specP_isometry]
  conv_rhs => rw [show v = ρ v + (v - ρ v) by abel, QuadraticMap.map_add Q, horth _ hm]

theorem movedPart_comm {g : GSpin Q} (hg : Commute (specP Q g) (specP Q x)) (v : V) :
    movedPart x hc g (specP Q x v) = specP Q x (movedPart x hc g v) := by
  have hρ := projection_apply_of_mapsTo hc (T := (specP Q x : V →ₗ[K] V))
    (fun v hv => specP_mem_movedSub_of_commute (Commute.refl _) hv)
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
`P(x)` fixes every basis vector of nonzero weight of the splitting.  (Waldspurger, arXiv
0904.0314, §7.2, p. 119, for special orthogonal groups.)  Otherwise the projection `m ≠ 0` of
`bᵢ` to `V''_x` is homogeneous of weight `w = wtᵢ ≠ 0`, and the one-weight cocharacter `T(s)`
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
  obtain ⟨_, ⟨a, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := u))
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
  rw [QuadraticMap.Isometry.coe_toLinearMap, map_add, specP_map_apply, specP_map_apply_of_orth j hj g₁
    (horth hr), QuadraticMap.polar_add_right, QuadraticMap.polar_add_left, hr'', add_zero,
    polar_isometry]
  calc _ ≤ ‖QuadraticMap.polar Q₁ a' (specP Q₁ g₁ a)‖ + ‖QuadraticMap.polar Q (j a' + r') r‖ :=
        norm_add_le _ _
    _ ≤ _ := by linarith

end Bounded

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
`g t g⁻¹ ∈ M_{F_W}` and the weight-zero space of the splitting is `im j`, then `g t g⁻¹` lies in
the image of `GSpin(X) → GSpin(W)` (trivial `GL`-part; Waldspurger, arXiv 0904.0314, §7.2,
p. 119, for special orthogonal groups). -/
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
in the proof of Thesis Lemma 7.3.1; Waldspurger, arXiv 0904.0314, §7.2, p. 119, for special
orthogonal groups): for `t ∈ Γ(G,H)` and a flag Levi datum whose weight-zero spaces are the
images of isometric embeddings `jW : X_W → W`, `jV : X_V → V`, every element of `M(F)` that is
`G(F)`-conjugate to `(t, t)` is `(C(jW) a, C(jV) b)` for some `a ∈ GSpin(X_W)`, `b ∈ GSpin(X_V)`. -/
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

end GGPData

end GSpinGGP
