/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.MirabolicTriple
import GSpinGGP.Foundations.JointCentralizer
import GSpinGGP.Foundations.IsometryGrading

/-!
# Every isotropic subspace not contained in `W` comes from a mirabolic triple

`GGPData.auxData` attaches to a GGP datum `d = (W̃, Ṽ)` the datum `(Ṽ, V₁)` of codimension one and
the totally isotropic subspace `Z' = ⟨auxE⟩` of `V₁`.  Here is the converse, which is the reduction
step of Thesis §9.3 (between (9.3.13) and (9.3.14)): if `d₁ = (W₁, V₁)` has codimension one and
`Z'` is a totally isotropic subspace of `V₁` not contained in `W₁`, then `(d₁, Z')` is isometric to
`(d.auxData, ⟨auxE⟩)` for a datum `d = (W̃, Ṽ)` with `Ṽ = W₁` and `dim Z' = d.r + 1`.

## Main results

* `exists_frame_of_orthogonal`: a totally isotropic subspace orthogonal to an anisotropic vector
  has a hyperbolic frame orthogonal to that vector.
* `exists_isometryEquiv_prod_splitOddForm`, `exists_isometryEquiv_of_frame`: vectors with the Gram
  matrix of `z_{-r}, …, z_r` split off as an orthogonal summand.
* `GGPData.exists_auxData`: the converse described above.

Everything here holds over any field with `2` invertible, so in the non-archimedean, real and
complex cases alike.
-/

noncomputable section

open Module QuadraticMap

namespace GSpinGGP

open LeviAux

variable {K : Type*} [Field K] [Invertible (2 : K)]

section Splitting

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- **A frame orthogonal to a nondegenerate subspace**: a totally isotropic subspace `A` of a
nondegenerate space, orthogonal to `B` with `V = B + B^⊥`, has a basis `e` that is half of a
hyperbolic frame `e, f` orthogonal to `B`.  Unified: any field with `2` invertible. -/
theorem exists_frame_of_sup_orthogonal (hQ : IsNondeg Q) {A B : Submodule K V}
    (hA : IsTotallyIsotropic Q A) (hsup : B ⊔ (bform Q).orthogonal B = ⊤)
    (hBA : ∀ b ∈ B, ∀ a ∈ A, polar Q b a = 0) :
    ∃ e f : Fin (finrank K A) → V, IsHypFrame Q (orthFrame Q e f) e f ∧
      Submodule.span K (Set.range e) = A ∧ B ≤ orthFrame Q e f := by
  set N := (bform Q).orthogonal B
  have hN : ∀ {x : V}, x ∈ N ↔ ∀ b ∈ B, polar Q b x = 0 := fun {x} =>
    LinearMap.BilinForm.mem_orthogonal_iff.trans
      (forall₂_congr fun _ _ => bform_eq_zero_iff_polar)
  have hNd : IsNondeg (Q.comp N.subtype) :=
    isNondeg_comp_of_sup (U := ⊤) (B := B)
      (fun x _ hx => (isNondeg_iff Q).1 hQ x fun y => hx y trivial) (sup_comm N _ ▸ hsup)
      fun a ha b hb => by rw [bform_comm]; exact bform_eq_zero_iff_polar.2 (hN.1 ha b hb)
  obtain ⟨A', hA'N, -, hA', h1, h1', -⟩ := exists_isotropic_dual (s := LinearMap.id)
    Function.injective_id (fun _ => rfl) Module.End.isSemisimple_id (fun _ h => h)
    hNd (fun a ha => hN.2 fun b hb => hBA b hb a ha) (fun _ h => h) hA
  obtain ⟨-, e, f, he, hf, hfe⟩ := IsomCent.exists_dual_family (B := polarBilin Q)
    (E := A) (E' := A')
    (fun x hx hx0 => by
      by_contra! h
      exact hx0 (h1 x hx fun y hy => bform_eq_zero_iff_polar.2 (by rw [polar_comm]; exact h y hy)))
    (fun y hy hy0 => by
      by_contra! h
      exact hy0 (h1' y hy fun x hx => bform_eq_zero_iff_polar.2 (by rw [polar_comm]; exact h x hx)))
  have hF : IsHypFrame Q (orthFrame Q e f) e f := isHypFrame_orthFrame
    (fun i j => QuadraticMap.IsTotallyIsotropic.polar_eq_zero hA (he i) (he j))
    (fun i j => QuadraticMap.IsTotallyIsotropic.polar_eq_zero hA' (hf i) (hf j))
    fun i j => by rw [polar_comm]; simpa [eq_comm] using hfe j i
  refine ⟨e, f, hF, ?_, fun b hb i => ⟨hBA b hb _ (he i), hN.1 (hA'N (hf i)) b hb⟩⟩
  exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (Set.range_subset_iff.2 he))
    (by rw [finrank_span_eq_card hF.linearIndependent_e, Fintype.card_fin])

/-- **A frame orthogonal to an anisotropic vector** `w`: the case `B = K w` of
`exists_frame_of_sup_orthogonal`.  Unified: any field with `2` invertible. -/
theorem exists_frame_of_orthogonal (hQ : IsNondeg Q) {A : Submodule K V}
    (hA : IsTotallyIsotropic Q A) {w : V} (hw : Q w ≠ 0) (hAw : ∀ a ∈ A, polar Q w a = 0) :
    ∃ e f : Fin (finrank K A) → V, IsHypFrame Q (orthFrame Q e f) e f ∧
      Submodule.span K (Set.range e) = A ∧ w ∈ orthFrame Q e f := by
  have hsup := (span_sup_inf_orthogonal (Q := Q) (Submodule.mem_top (x := w)) hw).1
  rw [top_inf_eq] at hsup
  obtain ⟨e, f, hF, he, hB⟩ := exists_frame_of_sup_orthogonal hQ hA hsup fun b hb a ha => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rw [polar_smul_left, hAw a ha, smul_zero]
  exact ⟨e, f, hF, he, hB (Submodule.mem_span_singleton_self w)⟩

/-- **Splitting off `Z`**: vectors `b` with the Gram matrix of `z_{-r}, …, z_r` in a nondegenerate
space give an isometry with an orthogonal sum `Q' ⊥ splitOddForm r ν` in coordinates.
Unified: any field with `2` invertible. -/
theorem exists_isometryEquiv_prod_splitOddForm (hQ : IsNondeg Q) {r : ℕ} {ν : K} (hν : ν ≠ 0)
    {b : Fin (2 * r + 1) → V}
    (hb : ∀ i j, bform Q (b i) (b j) = splitOddMatrix r ν i j) :
    ∃ (m : ℕ) (Q' : QuadraticForm K (Fin m → K)) (φ : (Q'.prod (splitOddForm r ν)).IsometryEquiv Q),
      IsNondeg Q' ∧ ∀ i, φ (0, Pi.single i 1) = b i := by
  -- the isometric embedding `z_{i-r} ↦ b i` and its image
  let j : splitOddForm r ν →qᵢ Q :=
    { toLinearMap := Fintype.linearCombination K b
      map_app' := fun x => by
        have hx : x = ∑ i, x i • (Pi.single i 1 : Fin (2 * r + 1) → K) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hx]
        change Q (∑ i, x i • b i) = _
        refine quadForm_sum_eq_of_polar_eq (fun i k => ?_) x
        rw [polar_eq_two_mul_bform, polar_eq_two_mul_bform, hb, bform_splitOddForm]
        simp }
  have hj : Function.Injective j := injective_of_isNondeg j (isNondeg_splitOddForm r hν)
  set S := LinearMap.range j.toLinearMap
  let e : (splitOddForm r ν).IsometryEquiv (Q.restrict S) :=
    { toLinearEquiv := LinearEquiv.ofInjective j.toLinearMap hj
      map_app' := fun x => j.map_app x }
  have hS : (Q.restrict S).Nondegenerate := e.nondegenerate_iff.mp
    ((isNondeg_iff_nondegenerate _).mp (isNondeg_splitOddForm r hν))
  -- its orthogonal complement in coordinates
  set P := LinearMap.BilinForm.orthogonal Q.polarBilin S
  let E := IsometryEquiv.prodRestrictOrthogonal Q S hS.isCompl_orthogonal
  let c := transportIso (Q.restrict P) (Module.finBasis K P).equivFun
  let φ := ((c.symm.prod e).trans (IsometryEquiv.prodComm _ _)).trans E
  refine ⟨_, _, φ, ?_, fun i => ?_⟩
  · have h : IsNondeg ((splitOddForm r ν).prod (Q.restrict P)) :=
      isNondeg_of_isometryEquiv
        ((e.prod (QuadraticMap.IsometryEquiv.refl (Q.restrict P))).trans E).symm hQ
    exact isNondeg_of_isometryEquiv c (isNondeg_prod_right h)
  · change E (e (Pi.single i 1), c.symm 0) = b i
    rw [IsometryEquiv.prodRestrictOrthogonal_apply]
    have h0 : c.symm 0 = 0 := map_zero c.symm.toLinearEquiv
    rw [h0, Submodule.coe_zero, add_zero]
    change Fintype.linearCombination K b (Pi.single i 1) = b i
    simp

/-- **Splitting off `Z` along a frame**: a hyperbolic frame `e, f` of a nondegenerate space and a
vector `w` orthogonal to it with `Q w = ν ≠ 0` give an isometry `Q' ⊥ splitOddForm r ν ≅ Q` with
`z₀ ↦ w` and `(z_r, …, z₁) ↦ e`.  Unified: any field with `2` invertible. -/
theorem exists_isometryEquiv_of_frame (hQ : IsNondeg Q) {r : ℕ} {e f : Fin r → V}
    (hF : IsHypFrame Q (orthFrame Q e f) e f) {w : V} (hw : w ∈ orthFrame Q e f) {ν : K}
    (hν : ν ≠ 0) (hQw : Q w = ν) :
    ∃ (m : ℕ) (Q' : QuadraticForm K (Fin m → K)) (φ : (Q'.prod (splitOddForm r ν)).IsometryEquiv Q),
      IsNondeg Q' ∧ φ (0, zvec r 0) = w ∧ ∀ k : Fin r, φ (0, zvec r ((r : ℤ) - (k : ℕ))) = e k := by
  -- the family `z_{-r}, …, z_r`
  let b : Fin (2 * r + 1) → V := fun i =>
    if h : (i : ℕ) < r then (2 * ν) • f ⟨i, h⟩
    else if h' : r < (i : ℕ) then e ⟨2 * r - i, by omega⟩ else w
  have hb : ∀ i j, bform Q (b i) (b j) = splitOddMatrix r ν i j := fun i j => by
    refine mul_left_cancel₀ (Invertible.ne_zero (2 : K)) ?_
    rw [← polar_eq_two_mul_bform, splitOddMatrix]
    have hwe : ∀ k, polar Q w (e k) = 0 := fun k => (hw k).1
    have hwf : ∀ k, polar Q w (f k) = 0 := fun k => (hw k).2
    have hew : ∀ k, polar Q (e k) w = 0 := fun k => by rw [polar_comm]; exact hwe k
    have hfw : ∀ k, polar Q (f k) w = 0 := fun k => by rw [polar_comm]; exact hwf k
    simp only [b]
    split_ifs <;> simp [polar_smul_left, polar_smul_right, hF.polar_ee, hF.polar_ff, hF.polar_ef,
      hF.polar_fe, hwe, hwf, hew, hfw, hQw, Fin.ext_iff] <;> omega
  obtain ⟨m, Q', φ, hQ', hφ⟩ := exists_isometryEquiv_prod_splitOddForm hQ hν hb
  have hφz : ∀ {k : ℤ} (hk : |k| ≤ (r : ℤ)),
      φ (0, zvec r k) = b ⟨(k + r).toNat, by have := abs_le.1 hk; omega⟩ := fun {k} hk => by
    rw [← hφ, ← zvec_eq_single r hk]
  refine ⟨m, Q', φ, hQ', ?_, fun k => ?_⟩
  · rw [hφz (by simp)]; simp [b]
  · rw [hφz (by rw [abs_le]; omega)]
    simp only [b]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1; ext; simp only; omega

end Splitting

namespace GGPData

/-- **Every isotropic subspace not contained in `W₁` comes from a mirabolic triple** (Thesis §9.3
(between (9.3.13) and (9.3.14))): let `d₁ = (W₁, V₁)` have codimension one and let `Z'` be a
totally isotropic subspace of `V₁` not contained in `W₁`.  There are a datum `d = (W̃, Ṽ)` with
`ν = −ν₁`, `d.r + 1 = dim Z'`, and isometries `Ṽ ≅ W₁` and `V₁(d) ≅ V₁`, compatible with the
embeddings and the vectors `z₀'`, that carry `⟨z_r, …, z₁, z₀ + z₀'⟩` to `Z'`.
Unified: any field with `2` invertible. -/
theorem exists_auxData (d₁ : GGPData K) (hr : d₁.r = 0) {Z' : Submodule K d₁.V}
    (hZ : IsTotallyIsotropic d₁.QV Z') {u₀ : d₁.V} (hu₀ : u₀ ∈ Z') (hu₀W : u₀.2 ≠ 0) :
    ∃ (d : GGPData K) (φ : d.QV.IsometryEquiv d₁.QW) (Φ : d.auxData.QV.IsometryEquiv d₁.QV),
      d.ν = -d₁.ν ∧ d.r + 1 = finrank K Z' ∧ (∀ v, Φ (d.auxEmb v) = (φ v, 0)) ∧
      Φ d.auxVec = d₁.zV 0 ∧
      (Submodule.span K (Set.range d.auxE)).map (Φ.toLinearEquiv : d.auxData.V →ₗ[K] d₁.V) =
        Z' := by
  obtain ⟨m₁, QW₁, hQW₁, r₁, ν₁⟩ := d₁
  obtain rfl : r₁ = 0 := hr
  revert Z' u₀
  set d₁ : GGPData K := ⟨m₁, QW₁, hQW₁, 0, ν₁⟩
  intro Z' hZ u₀ hu₀ hu₀W
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have hν₁ : (ν₁ : K) ≠ 0 := ν₁.ne_zero
  have hzz : polar d₁.QV (d₁.zV 0) (d₁.zV 0) = 2 * (ν₁ : K) := by
    rw [d₁.polar_QV_zV (by simp) (by simp)]; simp [d₁]
  have hinl : ∀ x y : Fin m₁ → K, polar d₁.QV (x, 0) (y, 0) = polar QW₁ x y := fun x y =>
    polar_isometry (QuadraticMap.Isometry.inl d₁.QW d₁.QZ) x y
  -- `u = w₀ + z₀' ∈ Z'`
  have hc : u₀.2 0 ≠ 0 := fun h => hu₀W (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    exact h)
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Fin m₁ → K, ((w₀, 0) + d₁.zV 0 : d₁.V) ∈ Z' := by
    refine ⟨(u₀.2 0)⁻¹ • u₀.1, ?_⟩
    have h := congrArg ((u₀.2 0)⁻¹ • ·) (eq_inl_add_smul_zV u₀)
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul] at h
    rw [show ((u₀.2 0)⁻¹ • (u₀.1, 0) : d₁.V) = ((u₀.2 0)⁻¹ • u₀.1, 0) from
      Prod.ext rfl (smul_zero _)] at h
    exact h ▸ Z'.smul_mem _ hu₀
  have hQw₀ : QW₁ w₀ = -(ν₁ : K) := by
    have h := QuadraticMap.IsTotallyIsotropic.polar_eq_zero hZ hw₀ hw₀
    rw [polar_add_left, polar_add_right, polar_add_right, hinl, hzz, d₁.polar_QV_inl_zV,
      polar_comm _ (d₁.zV 0), d₁.polar_QV_inl_zV, polar_self, nsmul_eq_mul, Nat.cast_ofNat] at h
    refine mul_left_cancel₀ h2 ?_
    linear_combination h
  -- `A = Z' ∩ W₁` and a frame of `A` orthogonal to `w₀`
  set A : Submodule K (Fin m₁ → K) := Z'.comap (LinearMap.inl K _ _)
  have hA : ∀ {a}, a ∈ A ↔ ((a, 0) : d₁.V) ∈ Z' := Iff.rfl
  have hAi : IsTotallyIsotropic QW₁ A := fun a ha => by
    have h := hZ _ (hA.1 ha)
    rwa [show d₁.QV (a, 0) = QW₁ a from
      (QuadraticMap.Isometry.inl d₁.QW d₁.QZ).map_app a] at h
  have hAw : ∀ a ∈ A, polar QW₁ w₀ a = 0 := fun a ha => by
    have h := QuadraticMap.IsTotallyIsotropic.polar_eq_zero hZ hw₀ (hA.1 ha)
    rwa [polar_add_left, hinl, polar_comm _ (d₁.zV 0), d₁.polar_QV_inl_zV, add_zero] at h
  obtain ⟨r, e, f, hF, hspan, hwF⟩ : ∃ (r : ℕ) (e f : Fin r → Fin m₁ → K),
      IsHypFrame QW₁ (orthFrame QW₁ e f) e f ∧ Submodule.span K (Set.range e) = A ∧
        w₀ ∈ orthFrame QW₁ e f :=
    ⟨_, exists_frame_of_orthogonal hQW₁ hAi (by rw [hQw₀]; exact neg_ne_zero.2 hν₁) hAw⟩
  -- the splitting `W₁ = W̃ ⊥ Z` with `z₀ ↦ w₀` and `⟨z_r, …, z₁⟩ ↦ A`
  obtain ⟨m, Q', φ, hQ', hφ₀, hφe⟩ := exists_isometryEquiv_of_frame hQW₁ hF hwF
    (neg_ne_zero.2 hν₁) hQw₀
  -- the datum, and the isometry `V₁(d) ≅ V₁`
  let d : GGPData K := ⟨m, Q', hQ', r, -ν₁⟩
  let φ' : d.QV.IsometryEquiv d₁.QW := φ
  let ζ : d.auxData.QZ.IsometryEquiv d₁.QZ :=
    { toLinearEquiv := LinearEquiv.refl K _
      map_app' := fun x => by
        change splitOddForm 0 (ν₁ : K) x = splitOddForm 0 ((- -ν₁ : Kˣ) : K) x
        rw [neg_neg] }
  let Φ : d.auxData.QV.IsometryEquiv d₁.QV := (d.auxIso.symm.trans φ').prod ζ
  have hΦ : ∀ v, Φ (d.auxEmb v) = (φ' v, 0) := fun v =>
    Prod.ext (congrArg φ' (d.auxIso.toLinearEquiv.symm_apply_apply v)) rfl
  have hΦ₀ : Φ d.auxVec = d₁.zV 0 :=
    Prod.ext (map_zero (d.auxIso.symm.trans φ').toLinearEquiv) rfl
  have hE : ∀ k : Fin r, Φ (d.auxE k.castSucc) = (e k, 0) := fun k => by
    rw [auxE_castSucc, hΦ]
    exact Prod.ext (hφe k) rfl
  have hE₀ : Φ (d.auxE (Fin.last r)) = (w₀, 0) + d₁.zV 0 := by
    rw [show d.auxE (Fin.last r) = _ from d.auxE_last]
    refine (map_add Φ.toLinearEquiv _ _).trans ?_
    exact congrArg₂ _ ((hΦ _).trans (Prod.ext hφ₀ rfl)) hΦ₀
  -- the image of `⟨auxE⟩` is `Z'`
  have hmap : (Submodule.span K (Set.range d.auxE)).map
      (Φ.toLinearEquiv : d.auxData.V →ₗ[K] d₁.V) = Z' := by
    rw [Submodule.map_span]
    set S := Submodule.span K ((Φ.toLinearEquiv : d.auxData.V →ₗ[K] d₁.V) '' Set.range d.auxE)
    have hS : ∀ k, Φ (d.auxE k) ∈ S := fun k =>
      Submodule.subset_span ⟨_, ⟨k, rfl⟩, rfl⟩
    refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      change Φ (d.auxE k) ∈ Z'
      induction k using Fin.lastCases with
      | last => exact hE₀ ▸ hw₀
      | cast k =>
        exact (hE k).symm ▸ hA.1 (hspan ▸ Submodule.subset_span (Set.mem_range_self k))
    · -- `v − t u ∈ Z' ∩ W₁ = ⟨e⟩`
      have hv' : v = (v.1 - v.2 0 • w₀, 0) + v.2 0 • ((w₀, 0) + d₁.zV 0) := by
        conv_lhs => rw [eq_inl_add_smul_zV v]
        rw [smul_add, ← add_assoc]
        congr 1
        exact Prod.ext (sub_add_cancel _ _).symm (by simp)
      have hsub : v.1 - v.2 0 • w₀ ∈ A := by
        rw [hA, ← sub_eq_iff_eq_add.2 hv']
        exact Z'.sub_mem hv (Z'.smul_mem _ hw₀)
      have hle : A ≤ S.comap (LinearMap.inl K _ _) := by
        rw [← hspan, Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        change ((e k, 0) : d₁.V) ∈ S
        exact hE k ▸ hS k.castSucc
      rw [hv']
      exact S.add_mem (hle hsub) (S.smul_mem _ (hE₀ ▸ hS (Fin.last r)))
  refine ⟨d, φ', Φ, rfl, ?_, hΦ, hΦ₀, hmap⟩
  rw [← hmap, LinearEquiv.finrank_map_eq,
    finrank_span_eq_card d.isHypFrame_aux.linearIndependent_e, Fintype.card_fin]

end GGPData

end GSpinGGP
