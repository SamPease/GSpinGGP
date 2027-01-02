/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GSpinIsomAut
import GSpinGGP.GGP.LeviDiagConj

/-!
# Isomorphisms of GGP triples from isometries

Let `d = (W, V)` and `d' = (W', V')` be GGP data, `V = W ⊥ Z_{r,ν}`, `V' = W' ⊥ Z_{r',ν'}`.

* `GGPIso.ofIsometry`: isometries `a : W ≅ W'`, `b : V ≅ V'` with `b|_W = a` and
  `b(z_i) = c_i z'_i`, `c_{-i-1} c_i = 1` for `0 ≤ i < r`, give an isomorphism of GGP triples: the
  last condition is the one for `λ' ∘ b = λ`.
* `exists_ggpIso_conj_of_isometryEquiv`: **two arbitrary isometries** `a : W ≅ W'`, `b : V ≅ V'`
  give the same isomorphism `G(F) ≅ G'(F)` as an isomorphism of GGP triples, up to conjugation in
  `G'(F)` (Thesis §9.3: the triple of a Levi subgroup is "well-defined up to conjugation").

The argument is algebraic, and the same for every local field; the binder `[PAdicField F]` is that
of `GGPIso`.
-/

noncomputable section

open Module QuadraticMap CliffordAlgebra

namespace GSpinGGP

open LeviAux

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- `GSpin.map e` for an isometry `e` is onto the units of `C(V')` that lie in `GSpin(V')`. -/
private theorem unitsMap_mem_GSpin_iff {V V' : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] [AddCommGroup V'] [Module F V'] [Module.Finite F V']
    {Q : QuadraticForm F V} {Q' : QuadraticForm F V'} (hQ : IsNondeg Q) (hQ' : IsNondeg Q')
    (e : Q.IsometryEquiv Q') {u : (CliffordAlgebra Q)ˣ} {u' : (CliffordAlgebra Q')ˣ}
    (h : (u' : CliffordAlgebra Q') = equivOfIsometry e u) : u ∈ GSpin Q ↔ u' ∈ GSpin Q' := by
  constructor
  · intro hu
    convert (GSpin.mapEquiv hQ hQ' e ⟨u, hu⟩).2
    exact Units.ext h
  · intro hu
    convert (GSpin.mapEquiv hQ' hQ e.symm ⟨u', hu⟩).2
    refine Units.ext ?_
    change _ = (equivOfIsometry e).symm (u' : CliffordAlgebra Q')
    rw [h, AlgEquiv.symm_apply_apply]

namespace GGPIso

variable {d d' : GGPData F} (a : d.QW.IsometryEquiv d'.QW) (b : d.QV.IsometryEquiv d'.QV)
  {c : ℤ → F}

/-- `b` carries the flag of `d` to that of `d'`. -/
private theorem map_flag_eq (hr : d.r = d'.r) (hc0 : ∀ i, c i ≠ 0)
    (hc : ∀ i : ℤ, |i| ≤ d.r → b (d.zV i) = c i • d'.zV i) : d.flag.map b = d'.flag := by
  obtain ⟨m, q, hq, r, ν⟩ := d
  obtain ⟨m', q', hq', r', ν'⟩ := d'
  obtain rfl : r = r' := hr
  have h : ∀ i : Fin (r + 1), (Submodule.span F (Set.range fun j : Fin (i : ℕ) =>
      (⟨m, q, hq, r, ν⟩ : GGPData F).zV ((r : ℤ) - (j : ℕ)))).map
        b.toLinearEquiv.toLinearMap = Submodule.span F (Set.range fun j : Fin (i : ℕ) =>
      (⟨m', q', hq', r, ν'⟩ : GGPData F).zV ((r : ℤ) - (j : ℕ))) := fun i => by
    have hz : ∀ j : Fin (i : ℕ), b ((⟨m, q, hq, r, ν⟩ : GGPData F).zV ((r : ℤ) - (j : ℕ))) =
        c ((r : ℤ) - (j : ℕ)) • (⟨m', q', hq', r, ν'⟩ : GGPData F).zV ((r : ℤ) - (j : ℕ)) :=
      fun j => hc _ (by have := j.2; have := i.2; change _ ≤ (r : ℤ); rw [abs_le]; omega)
    rw [Submodule.map_span, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩
      change b _ ∈ _
      rw [hz]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      have h1 := Submodule.smul_mem _ (c ((r : ℤ) - (j : ℕ)))⁻¹
        (Submodule.subset_span (R := F) (Set.mem_range_self (f := b.toLinearEquiv.toLinearMap ∘
          fun j : Fin (i : ℕ) => (⟨m, q, hq, r, ν⟩ : GGPData F).zV ((r : ℤ) - (j : ℕ))) j))
      have h2 : (b.toLinearEquiv.toLinearMap ∘ fun j : Fin (i : ℕ) =>
          (⟨m, q, hq, r, ν⟩ : GGPData F).zV ((r : ℤ) - (j : ℕ))) j = _ := hz j
      rwa [h2, smul_smul, inv_mul_cancel₀ (hc0 _), one_smul] at h1
  simp only [IsotropicFlag.map, GGPData.flag]
  congr 1
  exact funext h

/-- `GSpin(b)` extends `GSpin(a)`. -/
private theorem mapEquiv_incl (hb : ∀ w, b (w, 0) = (a w, 0)) (x : GSpin d.QW) :
    GSpin.mapEquiv d.nondeg_QV d'.nondeg_QV b (d.incl x) =
      d'.incl (GSpin.mapEquiv d.nondeg d'.nondeg a x) := by
  change GSpin.map b.toIsometry d.nondeg_QV (GSpin.map _ d.nondeg x) =
    GSpin.map _ d'.nondeg (GSpin.map a.toIsometry d.nondeg x)
  rw [← GSpin.map_comp _ _ d.nondeg d.nondeg_QV, ← GSpin.map_comp _ _ d.nondeg d'.nondeg]
  have h : b.toIsometry.comp (QuadraticMap.Isometry.inl d.QW d.QZ) =
      (QuadraticMap.Isometry.inl d'.QW d'.QZ).comp a.toIsometry :=
    QuadraticMap.Isometry.ext fun w => hb w
  exact congrArg (fun f => GSpin.map f d.nondeg x) h

/-- **An isomorphism of GGP triples from isometries** `a : W ≅ W'`, `b : V ≅ V'` with `b|_W = a` and
`b(z_i) = c_i z'_i`, where `c_{-i-1} c_i = 1` for `0 ≤ i < r`. -/
def ofIsometry (hb : ∀ w, b (w, 0) = (a w, 0)) (hr : d.r = d'.r) (hc0 : ∀ i, c i ≠ 0)
    (hc : ∀ i : ℤ, |i| ≤ d.r → b (d.zV i) = c i • d'.zV i)
    (hc1 : ∀ i : ℕ, i < d.r → c (-(i : ℤ) - 1) * c i = 1) : GGPIso d d' :=
  have hG : ∀ u : d.ambientˣ, u ∈ d.G ↔ GGPData.unitsOf
      (AlgEquiv.prodCongr (equivOfIsometry a) (equivOfIsometry b)) u ∈ d'.G := fun u =>
    and_congr (unitsMap_mem_GSpin_iff d.nondeg d'.nondeg a rfl)
      (unitsMap_mem_GSpin_iff d.nondeg_QV d'.nondeg_QV b rfl)
  have hn : ∀ g : ↥d.G, d'.nPart (GGPData.isoG _ hG g) =
      GSpin.mapEquiv d.nondeg_QV d'.nondeg_QV b (d.nPart g) := fun g => by
    rw [GGPData.nPart, GGPData.nPart, map_mul, map_inv, mapEquiv_incl a b hb]
    rfl
  { alg := AlgEquiv.prodCongr (equivOfIsometry a) (equivOfIsometry b)
    mem_G := hG
    mem_H := fun g => by
      change d.nPart g ∈ flagUnip d.flag ↔ d'.nPart _ ∈ flagUnip d'.flag
      rw [hn, ← map_flag_eq b hr hc0 hc, mapEquiv_mem_flagUnip_map_iff]
    mem_lie := fun X => and_congr (equivOfIsometry_mem_gspin_iff a X.1).symm
      (equivOfIsometry_mem_gspin_iff b X.2).symm
    lam_eq := fun h hh => by
      have hz : ∀ i : ℤ, |i| ≤ d.r → d'.zV i = (c i)⁻¹ • b (d.zV i) := fun i hi => by
        rw [hc i hi, smul_smul, inv_mul_cancel₀ (hc0 i), one_smul]
      have hs : ∀ i : ℕ, i < d.r →
          bform d'.QV (d'.zV (-(i : ℤ) - 1))
            (specP d'.QV (d'.nPart (GGPData.isoG _ hG h)) (d'.zV (i : ℕ))) =
          bform d.QV (d.zV (-(i : ℤ) - 1)) (specP d.QV (d.nPart h) (d.zV (i : ℕ))) := fun i hi => by
        rw [hz _ (by rw [abs_le]; omega), hz _ (by rw [abs_le]; omega), hn, map_smul (specP _ _),
          specP_mapEquiv, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, ← mul_inv, mul_comm (c (i : ℤ)), hc1 i hi, inv_one, one_mul]
        exact bform_isometry b.toIsometry _ _
      change ∑ i : Fin d'.r, _ = ∑ i : Fin d.r, _
      rw [← (finCongr hr).sum_comp]
      exact Finset.sum_congr rfl fun i _ => hs i i.2 }

theorem ofIsometry_e (hb : ∀ w, b (w, 0) = (a w, 0)) (hr : d.r = d'.r) (hc0 : ∀ i, c i ≠ 0)
    (hc : ∀ i : ℤ, |i| ≤ d.r → b (d.zV i) = c i • d'.zV i)
    (hc1 : ∀ i : ℕ, i < d.r → c (-(i : ℤ) - 1) * c i = 1) (g : ↥d.G) :
    (ofIsometry a b hb hr hc0 hc hc1).e g = d'.pair (GSpin.map a.toIsometry d.nondeg (d.fst g),
      GSpin.map b.toIsometry d.nondeg_QV (d.snd g)) := rfl

end GGPIso

/-! ## Arbitrary isometries -/

section Arbitrary

/-- `splitOddForm r ν ≅ splitOddForm r ν'` only if `ν ν'` is a square. -/
private theorem exists_sq_mul_eq {r : ℕ} {ν ν' : F} (hν : ν ≠ 0) (hν' : ν' ≠ 0)
    (h : Nonempty ((splitOddForm r ν).IsometryEquiv (splitOddForm r ν'))) :
    ∃ t : F, t ≠ 0 ∧ ν = t ^ 2 * ν' := by
  obtain ⟨e⟩ := h
  obtain ⟨e₀⟩ := witt_cancellation (hypForm F r) (splitOddForm 0 ν) (splitOddForm 0 ν')
    ⟨(splitOddIso r hν).trans (e.trans (splitOddIso r hν').symm)⟩
  have h1 := e₀.map_app (fun _ => 1)
  rw [splitOddForm_zero_apply', splitOddForm_zero_apply'] at h1
  refine ⟨e₀ (fun _ => 1) 0, fun h0 => hν ?_, ?_⟩
  · have h2 : e₀ (fun _ => 1) = e₀ 0 := by
      refine Eq.trans ?_ (map_zero e₀.toLinearEquiv).symm
      funext i
      rw [Subsingleton.elim (α := Fin 1) i 0]
      exact h0
    exact absurd (congrFun (e₀.toLinearEquiv.injective h2) 0) one_ne_zero
  · linear_combination -h1

/-- The isometry `z_i ↦ t^{2i+1} z'_i` of `splitOddForm r (t² ν')` with `splitOddForm r ν'`. -/
private def zScale (r : ℕ) {ν ν' t : F} (ht : t ≠ 0) (h : ν = t ^ 2 * ν') :
    (splitOddForm r ν).IsometryEquiv (splitOddForm r ν') where
  toLinearEquiv := LinearEquiv.piCongrRight (R := F) (φ := fun _ : Fin (2 * r + 1) => F)
    (ψ := fun _ => F) fun i =>
      LinearEquiv.smulOfNeZero F F _ (zpow_ne_zero (2 * (((i : ℕ) : ℤ) - r) + 1) ht)
  map_app' v := by
    change splitOddForm r ν'
      (fun i : Fin (2 * r + 1) => t ^ (2 * (((i : ℕ) : ℤ) - r) + 1) * v i) = _
    rw [splitOddForm_apply, splitOddForm_apply, h, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : t ^ (2 * (((i : ℕ) : ℤ) - r) + 1) * t ^ (2 * (((i.rev : ℕ) : ℤ) - r) + 1) =
        t ^ 2 := by
      rw [← zpow_add₀ ht, ← zpow_natCast]
      congr 1
      rw [Fin.val_rev]
      omega
    rw [mul_mul_mul_comm, h1, mul_left_comm, mul_assoc]

omit [PAdicField F] in
private theorem zScale_zvec (r : ℕ) {ν ν' t : F} (ht : t ≠ 0) (h : ν = t ^ 2 * ν') (k : ℤ) :
    zScale r ht h (zvec (K := F) r k) = t ^ (2 * k + 1) • zvec (K := F) r k := by
  funext i
  change t ^ (2 * (((i : ℕ) : ℤ) - r) + 1) • zvec (K := F) r k i =
    t ^ (2 * k + 1) • zvec (K := F) r k i
  simp only [zvec]
  split_ifs with hi
  · rw [hi]
  · rw [smul_zero, smul_zero]

omit [PAdicField F] in
private theorem zScale_neg (r : ℕ) {ν ν' t : F} (ht : t ≠ 0) (h : ν = t ^ 2 * ν')
    (h' : ν = (-t) ^ 2 * ν') (x : Fin (2 * r + 1) → F) :
    zScale r ht h x = -zScale r (neg_ne_zero.2 ht) h' x := by
  funext i
  change t ^ (2 * (((i : ℕ) : ℤ) - r) + 1) • x i = -((-t) ^ (2 * (((i : ℕ) : ℤ) - r) + 1) • x i)
  rw [Odd.neg_zpow ⟨_, rfl⟩, neg_smul, neg_neg]

/-- The isomorphism of triples given by `a : W ≅ W'` and the scaling `zScale` of the odd split
space. -/
private theorem exists_ggpIso_zScale {m m' r : ℕ} {q : QuadraticForm F (Fin m → F)}
    {q' : QuadraticForm F (Fin m' → F)} {hq : IsNondeg q}
    {hq' : IsNondeg q'} {ν ν' : Fˣ} (a : q.IsometryEquiv q')
    {s : F} (hs : s ≠ 0) (h : (ν : F) = s ^ 2 * ν') :
    ∃ Φ : GGPIso (⟨m, q, hq, r, ν⟩ : GGPData F) ⟨m', q', hq', r, ν'⟩, ∀ g,
      Φ.e g = (⟨m', q', hq', r, ν'⟩ : GGPData F).pair
        (GSpin.map a.toIsometry hq (GGPData.fst _ g),
          GSpin.map (a.prod (zScale r hs h)).toIsometry
            (GGPData.nondeg_QV (⟨m, q, hq, r, ν⟩ : GGPData F)) (GGPData.snd _ g)) :=
  ⟨GGPIso.ofIsometry (d := ⟨m, q, hq, r, ν⟩) (d' := ⟨m', q', hq', r, ν'⟩) a
    (a.prod (zScale r hs h)) (c := fun k => s ^ (2 * k + 1))
    (fun w => Prod.ext rfl (map_zero (zScale r hs h).toLinearEquiv)) rfl
    (fun i => zpow_ne_zero _ hs)
    (fun i _ => Prod.ext ((map_zero a.toLinearEquiv).trans (smul_zero _).symm)
      (zScale_zvec r hs h i))
    (fun i _ => by rw [← zpow_add₀ hs]; convert zpow_zero s using 2; ring), fun _ => rfl⟩

omit [PAdicField F] in
/-- Replacing the scalar `t` by `-t` changes the determinant by the sign of `(1, -1)` on
`W' ⊥ Z'`, with `Z'` of odd dimension. -/
private theorem det_zScale_neg {m m' r : ℕ} {q : QuadraticForm F (Fin m → F)}
    {q' : QuadraticForm F (Fin m' → F)} {ν ν' t : F} (a : q.IsometryEquiv q')
    (b : (q.prod (splitOddForm r ν)).IsometryEquiv (q'.prod (splitOddForm r ν')))
    (ht : t ≠ 0) (hνt : ν = t ^ 2 * ν') (hνt' : ν = (-t) ^ 2 * ν')
    (h1 : LinearMap.det (((a.prod (zScale r ht hνt)).symm.trans b).toLinearEquiv.toLinearMap) =
      -1) :
    LinearMap.det (((a.prod (zScale r (neg_ne_zero.2 ht) hνt')).symm.trans
      b).toLinearEquiv.toLinearMap) = 1 := by
  set b₁ := a.prod (zScale r ht hνt) with hb₁
  set b₂ := a.prod (zScale r (neg_ne_zero.2 ht) hνt') with hb₂
  let J : ((Fin m' → F) × (Fin (2 * r + 1) → F)) →ₗ[F] (Fin m' → F) × (Fin (2 * r + 1) → F) :=
    LinearMap.prodMap LinearMap.id ((-1 : F) • LinearMap.id)
  have hJ : LinearMap.det J = -1 := by
    rw [LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id,
      finrank_fin_fun, one_mul, mul_one, Odd.neg_one_pow ⟨r, rfl⟩]
  have hJb : ((b₂.symm.trans b).toLinearEquiv.toLinearMap :) =
      (b₁.symm.trans b).toLinearEquiv.toLinearMap ∘ₗ J := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨x, rfl⟩ := b₂.toLinearEquiv.surjective v
    have h2 : J (b₂ x) = b₁ x := Prod.ext rfl (by
      change (-1 : F) • zScale r (neg_ne_zero.2 ht) hνt' x.2 = zScale r ht hνt x.2
      rw [zScale_neg r ht hνt hνt', neg_one_smul])
    change b (b₂.symm (b₂ x)) = b (b₁.symm (J (b₂ x)))
    rw [h2, QuadraticMap.IsometryEquiv.symm_apply_apply,
      QuadraticMap.IsometryEquiv.symm_apply_apply]
  rw [hJb]
  refine (LinearMap.det_comp _ J).trans ?_
  rw [h1, hJ, neg_one_mul, neg_neg]

variable {d d' : GGPData F}

/-- An isomorphism of triples given by `a : W ≅ W'` and an isometry `V ≅ V'` extending `a`, which
can be chosen with `b₀⁻¹ b` of determinant `1` for a given isometry `b : V ≅ V'`. -/
private theorem exists_ggpIso_det_eq_one (a : d.QW.IsometryEquiv d'.QW)
    (b : d.QV.IsometryEquiv d'.QV) :
    ∃ (b₀ : d.QV.IsometryEquiv d'.QV) (Φ : GGPIso d d'),
      (∀ g, Φ.e g = d'.pair (GSpin.map a.toIsometry d.nondeg (d.fst g),
        GSpin.map b₀.toIsometry d.nondeg_QV (d.snd g))) ∧
      LinearMap.det ((b₀.symm.trans b).toLinearEquiv : d'.V →ₗ[F] d'.V) = 1 := by
  obtain ⟨m, q, hq, r, ν⟩ := d
  obtain ⟨m', q', hq', r', ν'⟩ := d'
  have hm : m = m' := by simpa using a.toLinearEquiv.finrank_eq
  have hr : r = r' := by
    have := b.toLinearEquiv.finrank_eq
    change finrank F ((Fin m → F) × (Fin (2 * r + 1) → F)) =
      finrank F ((Fin m' → F) × (Fin (2 * r' + 1) → F)) at this
    simp only [finrank_prod, finrank_fin_fun] at this
    omega
  subst hr
  -- `ν = t² ν'`
  obtain ⟨t, ht, hνt⟩ : ∃ t : F, t ≠ 0 ∧ (ν : F) = t ^ 2 * ν' := by
    refine exists_sq_mul_eq (r := r) ν.ne_zero ν'.ne_zero
      (witt_cancellation q' (splitOddForm r ν) (splitOddForm r ν') ⟨?_⟩)
    exact (a.symm.prod (QuadraticMap.IsometryEquiv.refl (splitOddForm r (ν : F)))).trans b
  have hνt' : (ν : F) = (-t) ^ 2 * ν' := by rw [neg_sq]; exact hνt
  obtain ⟨Φ, hΦ⟩ := exists_ggpIso_zScale a ht hνt
  obtain ⟨Φ', hΦ'⟩ := exists_ggpIso_zScale a (neg_ne_zero.2 ht) hνt'
  rcases det_isometryEquiv_eq_one_or
    (GGPData.nondeg_QV (⟨m', q', hq', r, ν'⟩ : GGPData F)) ((a.prod (zScale r ht hνt)).symm.trans b) with h1 | h1
  · exact ⟨_, Φ, hΦ, h1⟩
  exact ⟨_, Φ', hΦ', det_zScale_neg a b ht hνt hνt' h1⟩

/-- **Isometries of `W` and of `V`, not assumed compatible, come from an isomorphism of GGP triples
and conjugation in `G'(F)`** (Thesis §9.3: the triple of a Levi subgroup is well defined up to
conjugation). -/
theorem exists_ggpIso_conj_of_isometryEquiv (a : d.QW.IsometryEquiv d'.QW)
    (b : d.QV.IsometryEquiv d'.QV) :
    ∃ (Φ : GGPIso d d') (x : ↥d'.G), ∀ g : ↥d.G,
      d'.pair (GSpin.map a.toIsometry d.nondeg (d.fst g),
        GSpin.map b.toIsometry d.nondeg_QV (d.snd g)) = x * Φ.e g * x⁻¹ := by
  obtain ⟨b₀, Φ, hΦ, hdet⟩ := exists_ggpIso_det_eq_one a b
  obtain ⟨x, hx⟩ := gspin_specP_surjective_SO d'.QV d'.nondeg_QV
    (b₀.symm.trans b).toLinearEquiv (b₀.symm.trans b).map_app hdet
  refine ⟨Φ, d'.pair (1, x), fun g => ?_⟩
  have hb : b.toIsometry = (specPIso x).toIsometry.comp b₀.toIsometry :=
    QuadraticMap.Isometry.ext fun v => by
      change b v = specP d'.QV x (b₀ v)
      rw [hx]
      change b v = b (b₀.symm (b₀ v))
      rw [QuadraticMap.IsometryEquiv.symm_apply_apply]
  rw [hΦ, ← map_inv, ← map_mul, ← map_mul, hb, GSpin.map_specPIso_comp]
  simp only [Prod.mk_mul_mk, Prod.inv_mk, one_mul, inv_one, mul_one]

end Arbitrary

end GSpinGGP
