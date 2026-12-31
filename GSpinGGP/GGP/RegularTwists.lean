/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CircleDense
import GSpinGGP.GGP.GSpinIsomAut
import GSpinGGP.GGP.LeviPresentation
import GSpinGGP.GGP.TwistSlice
import GSpinGGP.Foundations.IsotropicFlagMap

/-!
# Density of `G`-regular unramified twists in each central-character slice

For a reduced Levi datum `L` of `G = GSpin(W) × GSpin(V)` and a nonzero unitary representation `ω`
of `M = L.M` with a unitary central character on `A_M(F)` (in particular any square-integrable
representation `L.IsSquareIntegrable ω`), this file proves that the `G`-regular twists
`{x : ↥L.aMGDual | IsGRegular L.M (L.unramTwist ω (ν₀ + x))}` are dense in every translate
`ν₀ + (a_M^G)^*` (`ReducedLeviDatum.dense_isGRegular_unramTwist_shift`,
`ParIndData.dense_isGRegular_unramTwist_shift`).

Proof outline (standard Lean axioms only):
1. `mem_flagLevi_of_norm_det_conj_eq` (single factor, any normed field `K` with `Invertible (2:K)`):
   if `T` lifts `λ(τ)` with `0 < ‖τ‖ < 1` and `n T n⁻¹ ∈ wtScalar Q b wt` has the same `‖det‖`
   as `T` on all positive-weight spaces, then `n ∈ flagLevi b wt`.
2. For `n ∈ N_G(M)`, transporting `L` by `(specPIso (fst n), specPIso (snd n))` via
   `ReducedLeviDatum.mapIsom` gives a reduced datum with the same `M`, hence the same weight
   spaces (`sameWtSpaces_of_M_eq`) and the same `A_M(F)` (`AMF_eq_of_sameWtSpaces`).  Thus
   `N_G(M)` normalizes `A_M(F)` and `N_G(M)/M` is finite (it acts faithfully on the finite set of
   weight spaces).
3. For each coset `n M ≠ M`, applying (1) to a lift of `λ(τ)` (`0 < ‖τ‖ < 1`) yields a non-central
   coordinate `c` and `a ∈ A_M(F)` with `H_M(n a n⁻¹)_c ≠ H_M(a)_c`.  On `ν₀ + (a_M^G)^*`, an
   equivalence `ω_{i(ν₀+x)} ∘ Ad(n) ≃ ω_{i(ν₀+x)}` pins `Circle.exp ⟨x, H_M(n a n⁻¹) - H_M(a)⟩`
   to a fixed constant; by `isOpen_and_dense_circleExp_ne` (`Foundations/CircleDense.lean`), the
   complement is open and dense.  Intersecting over the finitely many nontrivial cosets of
   `N_G(M)/M` (`dense_iInter_of_isOpen`) gives density of `G`-regular twists.

**Three cases.**
* `mem_flagLevi_of_norm_det_conj_eq` is unified over any normed field `K` with `[Invertible (2:K)]`
  (covering `p`-adic fields, `ℝ`, and `ℂ`).
* `ReducedLeviDatum.dense_isGRegular_unramTwist_shift` and
  `ParIndData.dense_isGRegular_unramTwist_shift` inherit `[PAdicField F]` from `ReducedLeviDatum`
  (`GGP/Unramified.lean`, `GGP/TwistSlice.lean`).  Over `ℝ` and `ℂ`, the same argument on the
  split component `A_M(F)°` gives density of `G`-regular twists on `i (a_M^G)^*`.
-/

noncomputable section

open Topology MeasureTheory Module
open scoped Real

namespace GSpinGGP

/-! ## 1. Single-factor criterion for `n ∈ flagLevi b wt` -/

section Factor

variable {K : Type*} [NormedField K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι] {b : Basis ι K V}
  {wt : ι → ℤ}

/-- If `T` lifts `λ(τ)`, `0 < ‖τ‖ < 1`, and `n T n⁻¹` acts on each weight space by a scalar with
the same `‖det‖` as `T` on the weight spaces of positive weight, then `n` lies in the Levi
subgroup. -/
private theorem mem_flagLevi_of_norm_det_conj_eq (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt)
    {τ : K} (hτ0 : 0 < ‖τ‖) (hτ1 : ‖τ‖ < 1) {T n : GSpin Q}
    (hT : ∀ i, specP Q T (b i) = τ ^ wt i • b i) (hn : n * T * n⁻¹ ∈ wtScalar Q b wt)
    (hdet : ∀ w : ℤ, 0 < w → w ≤ Fl.len →
      ‖LinearMap.det (wtBlock b wt w (specP Q (n * T * n⁻¹) : V →ₗ[K] V))‖ =
        ‖LinearMap.det (wtBlock b wt w (specP Q T : V →ₗ[K] V))‖) :
    n ∈ flagLevi (Q := Q) b wt := by
  classical
  have hinj : Function.Injective fun k : ℤ => ‖τ‖ ^ k := zpow_right_injective₀ hτ0 hτ1.ne
  have hτ : τ ≠ 0 := norm_pos_iff.1 hτ0
  obtain ⟨t, ht0, ht⟩ := hn
  -- Step 1: eigenvalues of `n T n⁻¹` are eigenvalues of `T`, hence powers of `τ`.
  have hpow (j : ι) : ∃ k : ℤ, t (wt j) = τ ^ k := by
    obtain ⟨i, hi⟩ : ∃ i, b.repr (specP Q n⁻¹ (b j)) i ≠ 0 := by
      by_contra! h
      exact b.ne_zero j ((specP Q n⁻¹).map_eq_zero_iff.1
        (b.repr.map_eq_zero_iff.1 (Finsupp.ext h)))
    have h1 : specP Q T (specP Q n⁻¹ (b j)) = t (wt j) • specP Q n⁻¹ (b j) := by
      rw [← map_smul, ← ht j, ← specP_mul_apply, ← specP_mul_apply]; congr 2; group
    have hTc : (specP Q T : V →ₗ[K] V) = cochar b wt τ :=
      b.ext fun i => by rw [cochar_basis]; exact hT i
    have h2 := congr(b.repr $h1 i)
    rw [show specP Q T (specP Q n⁻¹ (b j)) = cochar b wt τ (specP Q n⁻¹ (b j)) from
      congr($hTc _), repr_cochar, map_smul, _root_.smul_apply, smul_eq_mul] at h2
    exact ⟨wt i, (mul_right_cancel₀ hi h2).symm⟩
  -- Step 2: on positive weights, the exponent is read off from `‖det‖`.
  have hpos (j : ι) (hj : 0 < wt j) : t (wt j) = τ ^ wt j := by
    obtain ⟨k, hk⟩ := hpow j
    have h := hdet (wt j) hj (hs.wt_le j)
    rw [det_wtBlock_of_diag ht, det_wtBlock_of_diag hT] at h
    have hcard (c : ℤ → K) : ∏ i, (if wt i = wt j then c (wt i) else 1) =
        c (wt j) ^ (Finset.univ.filter fun i => wt i = wt j).card := by
      rw [← Finset.prod_filter,
        Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.prod_const]
    rw [hcard t, hcard (τ ^ ·), norm_pow, norm_pow] at h
    have h' := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (Finset.card_pos.2
      ⟨j, by simp⟩).ne').1 h
    rw [hk, norm_zpow, norm_zpow] at h'
    rw [hk, hinj h']
  -- Step 3: on negative weights by duality, hence `specP (n T n⁻¹) = specP T` and `n ∈ flagLevi`.
  have hall (j : ι) : t (wt j) = τ ^ wt j := by
    rcases lt_trichotomy (wt j) 0 with hj | hj | hj
    · obtain ⟨k, hk, hjk⟩ := exists_bform_ne_of_orth hQ hs.orth j
      have h := bform_specP (Q := Q) (n * T * n⁻¹) (b j) (b k)
      rw [ht, ht, hpos k (by omega), hk] at h
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
      have h' : t (wt j) * τ ^ (-wt j) = 1 := mul_right_cancel₀ hjk (by linear_combination h)
      rw [zpow_neg] at h'
      exact (mul_inv_eq_one₀ (zpow_ne_zero _ hτ)).1 h'
    · rw [hj, ht0, zpow_zero]
    · exact hpos j hj
  refine mem_flagLevi_iff.2 (isHomog_of_comp_cochar (τ := τ)
    (fun k l h => hinj (by simpa using congr(‖$h‖))) (b.ext fun j => ?_))
  have h1 : specP Q (n * T * n⁻¹) = specP Q T := b.ext' fun i => by rw [ht, hT, hall]
  have hTc : (specP Q T : V →ₗ[K] V) = cochar b wt τ :=
    b.ext fun i => by rw [cochar_basis]; exact hT i
  rw [← hTc]
  change specP Q n (specP Q T (b j)) = specP Q T (specP Q n (b j))
  rw [← congr($h1 (specP Q n (b j))), ← specP_mul_apply, ← specP_mul_apply, inv_mul_cancel_right]

end Factor

/-! ## 2. Action of `N_G(M)` on `A_M(F)` and density of `G`-regular twists -/

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace ReducedLeviDatum

variable (L : d.ReducedLeviDatum)

/-- The datum `n · L` transported by `specPIso n`. -/
private def conjDatum (n : ↥d.G) : d.ReducedLeviDatum :=
  L.mapIsom (specPIso (d.fst n)) (specPIso (d.snd n))

private theorem isomAut_specPIso_eq (n g : ↥d.G) :
    d.isomAut (specPIso (d.fst n)) (specPIso (d.snd n)) g = n * g * n⁻¹ := by
  rw [← d.pair_fst_snd (d.isomAut _ _ g), ← d.pair_fst_snd (n * g * n⁻¹)]
  simp only [fst_isomAut, snd_isomAut, map_mul, map_inv]
  exact congrArg d.pair (Prod.ext (GSpin.isomMulEquiv_specPIso d.nondeg _ _)
    (GSpin.isomMulEquiv_specPIso d.nondeg_QV _ _))

private theorem sameWtSpaces_conjDatum {n : ↥d.G}
    (hn : n ∈ Subgroup.normalizer (L.M : Set ↥d.G)) :
    SameWtSpacesW L (L.conjDatum n) ∧ SameWtSpacesV L (L.conjDatum n) :=
  sameWtSpaces_of_M_eq <| Subgroup.ext fun g => by
    have h := L.isomAut_mem_M_mapIsom_iff (specPIso (d.fst n)) (specPIso (d.snd n)) (n⁻¹ * g * n)
    rw [isomAut_specPIso_eq, show n * (n⁻¹ * g * n) * n⁻¹ = g by group] at h
    have h' := hn (n⁻¹ * g * n)
    rw [show n * (n⁻¹ * g * n) * n⁻¹ = g by group] at h'
    exact h.trans h'

/-- `N_G(M)` normalizes `A_M(F)`. -/
private theorem normalizerConj_mem_AMF {n : ↥d.G} (hn : n ∈ Subgroup.normalizer (L.M : Set ↥d.G))
    {a : ↥d.G} (ha : a ∈ L.AMF) : n * a * n⁻¹ ∈ L.AMF := by
  obtain ⟨hW, hV⟩ := L.sameWtSpaces_conjDatum hn
  rw [← AMF_eq_of_sameWtSpaces hW hV, ← isomAut_specPIso_eq, mem_AMF_iff, fst_isomAut, snd_isomAut]
  exact ((L.mem_AMF_iff).1 ha).imp
    (isomMulEquiv_mem_wtScalar_map_iff d.nondeg (specPIso (d.fst n)) L.bW L.wtW _).2
    (isomMulEquiv_mem_wtScalar_map_iff d.nondeg_QV (specPIso (d.snd n)) L.bV L.wtV _).2

/-- **`N_G(M)/M` is finite**: it acts faithfully on the finite set of weight spaces. -/
private theorem finite_normalizer_quotient :
    Finite (↥(Subgroup.normalizer (L.M : Set ↥d.G)) ⧸ L.M.subgroupOf (Subgroup.normalizer _)) := by
  classical
  have hfin {ι V : Type} [Fintype ι] [AddCommGroup V] [Module F V] (b : Basis ι F V)
      (wt : ι → ℤ) : Finite (Set.range (wtSpan b wt)) :=
    ((Set.finite_range fun j => wtSpan b wt (wt j)).insert ⊥).subset (by
      rintro _ ⟨w, rfl⟩
      by_cases h : wtSpan b wt w = ⊥
      · exact .inl h
      · obtain ⟨j, rfl⟩ := exists_wt_eq_of_wtSpan_ne_bot h; exact .inr ⟨j, rfl⟩)
  have := hfin L.bW L.wtW
  have := hfin L.bV L.wtV
  have key (n : ↥(Subgroup.normalizer (L.M : Set ↥d.G))) := L.sameWtSpaces_conjDatum n.property
  let φ (n : ↥(Subgroup.normalizer (L.M : Set ↥d.G))) :
      (L.ιW → Set.range (wtSpan L.bW L.wtW)) × (L.ιV → Set.range (wtSpan L.bV L.wtV)) :=
    (fun j => ⟨wtSpan (L.conjDatum n).bW L.wtW (L.wtW j), Eq.subset (key n).1 ⟨_, rfl⟩⟩,
      fun j => ⟨wtSpan (L.conjDatum n).bV L.wtV (L.wtV j), Eq.subset (key n).2 ⟨_, rfl⟩⟩)
  have hstab {ι V : Type} [Fintype ι] [AddCommGroup V] [Module F V] {Q : QuadraticForm F V}
      {b : Basis ι F V} {wt : ι → ℤ} {x y : GSpin Q}
      (h : ∀ j, wtSpan (b.map (specP Q x)) wt (wt j) = wtSpan (b.map (specP Q y)) wt (wt j)) :
      x⁻¹ * y ∈ flagLevi (Q := Q) b wt :=
    mem_flagLevi_iff.2 fun j => isHomog_iff_mem_wtSpan.2 <| by
      have hj : specP Q y (b j) ∈ wtSpan (b.map (specP Q x)) wt (wt j) := by
        rw [h, wtSpan_map]; exact Submodule.mem_map_of_mem (basis_mem_wtSpan j)
      rw [wtSpan_map] at hj
      obtain ⟨u, hu, hu'⟩ := hj
      rw [specP_mul_apply, ← hu', LinearEquiv.coe_toLinearMap, ← specP_mul_apply, inv_mul_cancel]
      simpa using hu
  refine Finite.of_injective (fun q => φ q.out) fun p q h => ?_
  rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' q]
  have h1 := hstab fun j => congr(($h).1 j |>.val)
  have h2 := hstab fun j => congr(($h).2 j |>.val)
  refine QuotientGroup.eq.2 ⟨?_, ?_⟩
  · simpa using h1
  · simpa using h2

/-- For `n ∈ N_G(M) ∖ M`, `Ad(n)` moves a non-central coordinate of `H_M` on `A_M(F)`. -/
private theorem exists_HM_conj_ne (n : ↥(Subgroup.normalizer (L.M : Set ↥d.G)))
    (hn : (n : ↥d.G) ∉ L.M) :
    ∃ (c : L.Coord) (a : ↥L.M), ¬ L.IsCentralCoord c ∧ (a : ↥d.G) ∈ L.AMF ∧
      L.HM (L.M.normalizerConj n a) c ≠ L.HM a c := by
  by_contra! h
  obtain ⟨τ, hτ0, hτ1⟩ := NormedField.exists_norm_lt_one F
  obtain ⟨S, hS⟩ := L.hsW.exists_cochar_lift d.nondeg (norm_pos_iff.1 hτ0)
  obtain ⟨T, hT⟩ := L.hsV.exists_cochar_lift d.nondeg_QV (norm_pos_iff.1 hτ0)
  have ha : d.pair (S, T) ∈ L.AMF := L.mem_AMF_iff.2
    ⟨⟨fun w => τ ^ w, zpow_zero _, by simpa [d.fst_pair] using hS⟩,
      ⟨fun w => τ ^ w, zpow_zero _, by simpa [d.snd_pair] using hT⟩⟩
  let a : ↥L.M := ⟨_, L.AMF_le_M ha⟩
  have hconj := L.mem_AMF_iff.1 (L.normalizerConj_mem_AMF n.property ha)
  simp only [map_mul, map_inv, d.fst_pair, d.snd_pair] at hconj
  have hcen {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] {Q : QuadraticForm F V}
      (hH : IsHypPlane Q) (x y : GSpin Q) : x * y * x⁻¹ = y := by
    rw [isComm_GSpin_of_isHypPlane hH x y, mul_inv_cancel_right]
  have hlog {x y : Fˣ} (h : Real.log ‖(x : F)‖ = Real.log ‖(y : F)‖) : ‖(x : F)‖ = ‖(y : F)‖ :=
    Real.log_injOn_pos (norm_pos_iff.2 x.ne_zero) (norm_pos_iff.2 y.ne_zero) h
  refine hn ⟨mem_flagLevi_of_norm_det_conj_eq d.nondeg L.hsW hτ0 hτ1 hS hconj.1
      fun w hw hwl => ?_, mem_flagLevi_of_norm_det_conj_eq d.nondeg_QV L.hsV hτ0 hτ1 hT hconj.2
      fun w hw hwl => ?_⟩
  · by_cases hH : IsHypPlane d.QW
    · rw [hcen hH]
    · obtain ⟨i, rfl⟩ : ∃ i : Fin L.FW.len, (i : ℤ) + 1 = w :=
        ⟨⟨(w - 1).toNat, by omega⟩, by simp; omega⟩
      have := hlog (h (.inl (.inl i)) a hH ha)
      have e1 : d.fst n * S * (d.fst n)⁻¹ = d.fst (L.M.normalizerConj n a : ↥L.M) := by
        simp [a, d.fst_pair]
      rw [e1, ← show d.fst a = S from d.fst_pair _]
      exact this
  · by_cases hH : IsHypPlane d.QV
    · rw [hcen hH]
    · obtain ⟨i, rfl⟩ : ∃ i : Fin L.FV.len, (i : ℤ) + 1 = w :=
        ⟨⟨(w - 1).toNat, by omega⟩, by simp; omega⟩
      have := hlog (h (.inr (.inl i)) a hH ha)
      have e1 : d.snd n * T * (d.snd n)⁻¹ = d.snd (L.M.normalizerConj n a : ↥L.M) := by
        simp [a, d.snd_pair]
      rw [e1, ← show d.snd a = T from d.snd_pair _]
      exact this

/-- An equivalence `ω_{i(ν₀+x)} ∘ Ad(n) ≃ ω_{i(ν₀+x)}` pins down
`Circle.exp ⟨x, H_M(n a n⁻¹) - H_M(a)⟩`. -/
private theorem circleExp_eq_of_unramTwist_equiv {ω : UnitaryRep ↥L.M} [Nontrivial ω.H]
    {ψ : ↥(L.AMF.subgroupOf L.M) →* unitary ℂ}
    (hψ : ∀ (z : ↥(L.AMF.subgroupOf L.M)) (v : ω.H), ω.ρ z.val v = (ψ z : ℂ) • v)
    (ν₀ x : L.aMDual) (n : ↥(Subgroup.normalizer (L.M : Set ↥d.G)))
    {a : ↥L.M} (ha : (a : ↥d.G) ∈ L.AMF)
    (heq : ((L.unramTwist ω (ν₀ + x)).comap (L.M.normalizerConj n).toMonoidHom
      (L.M.normalizerConj n).continuous).IsEquivalent (L.unramTwist ω (ν₀ + x))) :
    (Circle.exp (L.dualPair x (L.HM (L.M.normalizerConj n a) - L.HM a)) : ℂ) =
      (Circle.exp (L.dualPair ν₀ (L.HM (L.M.normalizerConj n a) - L.HM a)) : ℂ)⁻¹ *
        ((ψ ⟨L.M.normalizerConj n a, L.normalizerConj_mem_AMF n.property ha⟩ : ℂ)⁻¹ *
          ψ ⟨a, ha⟩) := by
  obtain ⟨E, hE⟩ := heq
  obtain ⟨v, hv⟩ := exists_ne (0 : ω.H)
  set a' := L.M.normalizerConj n a
  have hact (z : ↥(L.AMF.subgroupOf L.M)) (w : ω.H) : (L.unramTwist ω (ν₀ + x)).ρ z.val w =
      ((Circle.exp (L.dualPair (ν₀ + x) (L.HM z.val)) : ℂ) * ψ z) • w := by
    change (L.unitaryUnramChar (ν₀ + x) z.val : ℂ) • ω.ρ z.val w = _
    rw [hψ, smul_smul]; rfl
  have h := hE a v
  change E ((L.unramTwist ω (ν₀ + x)).ρ a' v) = _ at h
  rw [hact ⟨a', L.normalizerConj_mem_AMF n.property ha⟩ v, hact ⟨a, ha⟩ (E v)] at h
  have h' := smul_left_injective ℂ (E.map_ne_zero_iff.2 hv) ((E.map_smul _ v).symm.trans h)
  have hne : (ψ ⟨a', L.normalizerConj_mem_AMF n.property ha⟩ : ℂ) ≠ 0 := fun h0 => by
    simpa [h0] using (ψ ⟨a', L.normalizerConj_mem_AMF n.property ha⟩).property.2
  have hsub (μ : L.aMDual) : L.dualPair μ (L.HM a') =
      L.dualPair μ (L.HM a' - L.HM a) + L.dualPair μ (L.HM a) := by
    rw [← dualPair_add_right, sub_add_cancel]
  simp only [hsub (ν₀ + x), Circle.exp_add, Circle.coe_mul] at h'
  rw [L.dualPair_add_left ν₀ x (L.HM a' - L.HM a), Circle.exp_add, Circle.coe_mul] at h'
  have h1 := Circle.coe_ne_zero (Circle.exp (L.dualPair (ν₀ + x) (L.HM a)))
  have h2 := Circle.coe_ne_zero (Circle.exp (L.dualPair ν₀ (L.HM a' - L.HM a)))
  rw [eq_inv_mul_iff_mul_eq₀ h2, eq_inv_mul_iff_mul_eq₀ hne]
  exact mul_left_cancel₀ h1 (by linear_combination h')

/-- **Density of `G`-regular twists in every translate `ν₀ + (a_M^G)^*`**: for any nonzero unitary
representation `ω` of `M = L.M` with a unitary central character on `A_M(F)` (in particular any
square-integrable representation `L.IsSquareIntegrable ω`), the set of `x ∈ (a_M^G)^*` such that
`ω_{i(ν₀ + x)}` is `G`-regular is dense in `(a_M^G)^*`. -/
theorem dense_isGRegular_unramTwist_shift {ω : UnitaryRep ↥L.M} [Nontrivial ω.H]
    (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter (L.AMF.subgroupOf L.M))
    (ν₀ : L.aMDual) :
    Dense {x : ↥L.aMGDual | IsGRegular L.M (L.unramTwist ω (ν₀ + x.val))} := by
  classical
  obtain ⟨ψ, hψ⟩ := hχ
  have := L.finite_normalizer_quotient
  -- Step 1: open dense set avoiding equivalence for a single normalizer element `n ∉ M`.
  have hgood (n : ↥(Subgroup.normalizer (L.M : Set ↥d.G))) (hn : (n : ↥d.G) ∉ L.M) :
      ∃ U : Set ↥L.aMGDual, IsOpen U ∧ Dense U ∧ ∀ x ∈ U,
        ¬ ((L.unramTwist ω (ν₀ + x.val)).comap (L.M.normalizerConj n).toMonoidHom
          (L.M.normalizerConj n).continuous).IsEquivalent (L.unramTwist ω (ν₀ + x.val)) := by
    obtain ⟨c, a, hc, ha, hne⟩ := L.exists_HM_conj_ne n hn
    set H := L.HM (L.M.normalizerConj n a) - L.HM a
    let ℓ : ↥L.aMGDual →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun x => L.dualPair x.val H
        map_add' := fun x y => L.dualPair_add_left x.val y.val H
        map_smul' := fun r x => by
          simp only [Submodule.coe_smul, RingHom.id_apply, dualPair, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum, mul_assoc] }
    have hx₀ : (Pi.single c 1 : L.aMDual) ∈ L.aMGDual := L.mem_aMGDual_iff.2 fun c' hc' =>
      Pi.single_eq_of_ne (by rintro rfl; exact hc hc') _
    have hℓ : ℓ ≠ 0 := fun h0 => hne <| sub_eq_zero.1 <| by
      simpa [ℓ, dualPair, H, Pi.single_apply, -Fintype.sum_sum_type] using congr($h0 ⟨_, hx₀⟩)
    obtain ⟨hUo, hUd⟩ := isOpen_and_dense_circleExp_ne ℓ hℓ _
    exact ⟨_, hUo, hUd, fun x hx heq =>
      hx (L.circleExp_eq_of_unramTwist_equiv hψ ν₀ x.val n ha heq)⟩
  choose! U hUo hUd hU using hgood
  -- Step 2: intersect over the finitely many nontrivial cosets of `N_G(M)/M`.
  let s : Set (↥(Subgroup.normalizer (L.M : Set ↥d.G)) ⧸ L.M.subgroupOf (Subgroup.normalizer _)) :=
    {q | (q.out : ↥d.G) ∉ L.M}
  have : CompleteSpace ↥L.aMGDual := FiniteDimensional.completeSpace ℝ _
  refine (dense_iInter_of_isOpen (f := fun q : s => U q.val.out) (fun q => hUo _ q.property)
    fun q => hUd _ q.property).mono fun x hx n hn heq => ?_
  -- Step 3: reduce `n = n₀ m` (`m ∈ M`) to the coset representative `n₀`.
  set q : _ ⧸ L.M.subgroupOf (Subgroup.normalizer (L.M : Set ↥d.G)) := QuotientGroup.mk n
  have hm : ((q.out⁻¹ * n : ↥(Subgroup.normalizer (L.M : Set ↥d.G))) : ↥d.G) ∈ L.M :=
    (QuotientGroup.eq (s := L.M.subgroupOf _)).1 (QuotientGroup.out_eq' q)
  have hq : q ∈ s := fun h => hn (by simpa using L.M.mul_mem h hm)
  refine hU _ hq x (Set.mem_iInter.1 hx ⟨q, hq⟩) (.trans ?_ heq)
  have h := ((L.unramTwist ω (ν₀ + x.val)).comap (L.M.normalizerConj q.out).toMonoidHom
    (L.M.normalizerConj q.out).continuous).isEquivalent_comap_conj ⟨_, hm⟩
  have hg (g : ↥L.M) : L.M.normalizerConj q.out (TauCeti.ContinuousAut.conj ⟨_, hm⟩ g) =
      L.M.normalizerConj n g := Subtype.ext <| by
    simp only [Subgroup.coe_normalizerConj_apply, TauCeti.ContinuousAut.conj_apply,
      Subgroup.coe_mul, Subgroup.coe_inv]
    group
  obtain ⟨E, hE⟩ := h
  exact ⟨E, fun g v => (hE g v).trans congr((L.unramTwist ω (ν₀ + x.val)).ρ $(hg g) (E v))⟩

end ReducedLeviDatum

/-- **Density of `G`-regular twists for `ParIndData`**: if `D.leviRep hL` is square-integrable
modulo `A_M(F)`, then in every translate `ν₀ + (a_M^G)^*` the set of `x ∈ (a_M^G)^*` such that
`(D.unramTwist L hL (ν₀ + x)).leviRep hL` is `G`-regular is dense. -/
theorem ParIndData.dense_isGRegular_unramTwist_shift (D : d.ParIndData) (L : d.ReducedLeviDatum)
    (hL : d.IsLevi D.FW D.FV L.M) (hsq : L.IsSquareIntegrable (D.leviRep hL)) (ν₀ : L.aMDual) :
    Dense {x : ↥L.aMGDual |
      IsGRegular L.M ((D.unramTwist L hL (ν₀ + x.val)).leviRep hL)} := by
  have : Nontrivial (D.leviRep hL).H := hsq.1.1
  refine (L.dense_isGRegular_unramTwist_shift hsq.2.1 ν₀).mono fun x hx => ?_
  exact (isGRegular_congr (D.isEquivalent_comap_unramTwist L hL (ν₀ + x.val))).2 hx

end GGPData

end GSpinGGP
