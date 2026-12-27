/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.Determinant
import TauCeti.LinearAlgebra.Determinant.Quotient
import TauCeti.LinearAlgebra.Pi

/-!
# The determinant of `T` on `im D`, for commuting endomorphisms `D`, `T`

For commuting endomorphisms `D`, `T` of a finite-dimensional space `M`, `detOnRange D T` is the
determinant of `T` on `im D`; it is also the determinant of `T` on `M/ker D`
(`det_mapQ_eq_detOnRange`).  It is multiplicative in short exact sequences on which
`ker D ∩ im D = 0`, e.g. `D` semisimple (`detOnRange_eq_mul_of_exact`), it does not see a quotient
on which `D` vanishes (`detOnRange_eq_of_range_le`), and on a power `M^ι` it is the power
(`detOnRange_piMap`).

With `D = Ad x − 1` and `T = 1 − Ad y` this computes the Jacobians `det(1 − Ad y)|_{𝔤/𝔤_x}` of
semisimple descent along filtrations of `𝔤`.
-/

open Module

noncomputable section

namespace GSpinGGP

variable {K : Type*} [Field K] {M M' M'' : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup M'] [Module K M'] [AddCommGroup M''] [Module K M'']

theorem mapsTo_range_of_commute {D T : Module.End K M} (h : Commute D T) :
    ∀ v ∈ LinearMap.range D, T v ∈ LinearMap.range D := by
  rintro _ ⟨w, rfl⟩
  exact ⟨T w, LinearMap.congr_fun h.eq w⟩

/-- The determinant of `T` on `im D`, for commuting endomorphisms `D` and `T`. -/
def detOnRange (D T : Module.End K M) (h : Commute D T) : K :=
  LinearMap.det (T.restrict (mapsTo_range_of_commute h))

/-- `detOnRange D T` depends only on the maps. -/
theorem detOnRange_congr {D D' T T' : Module.End K M} (h : Commute D T) (h' : Commute D' T')
    (hD : D = D') (hT : T = T') : detOnRange D T h = detOnRange D' T' h' := by
  subst hD hT; rfl

/-- `det(T on M/ker D) = det(T on im D)`. -/
theorem det_mapQ_eq_detOnRange {D T : Module.End K M} (h : Commute D T) {N : Submodule K M}
    (hN : N = LinearMap.ker D) (hT : N ≤ N.comap T) :
    LinearMap.det (N.mapQ N T hT) = detOnRange D T h := by
  subst hN
  rw [← LinearMap.det_conj _ D.quotKerEquivRange, detOnRange]
  congr 1
  refine LinearMap.ext fun v => ?_
  obtain ⟨q, rfl⟩ := D.quotKerEquivRange.surjective v
  induction q using Submodule.Quotient.induction_on with
  | H m =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact Subtype.ext (LinearMap.congr_fun h.eq m)

theorem detOnRange_zero_left {T : Module.End K M} (h : Commute 0 T) : detOnRange 0 T h = 1 := by
  have : Subsingleton ↥(LinearMap.range (0 : Module.End K M)) := by
    rw [LinearMap.range_zero]; infer_instance
  exact LinearMap.det_eq_one_of_subsingleton _

/-- `ker D ∩ im D = 0` passes to a space that embeds compatibly with `D`. -/
theorem disjoint_ker_range_of_injective {D' : Module.End K M'} {D : Module.End K M}
    {i : M' →ₗ[K] M} (hi : Function.Injective i) (hD : D ∘ₗ i = i ∘ₗ D')
    (h : Disjoint (LinearMap.ker D) (LinearMap.range D)) :
    Disjoint (LinearMap.ker D') (LinearMap.range D') := by
  have hD' : ∀ m, D (i m) = i (D' m) := LinearMap.congr_fun hD
  rw [Submodule.disjoint_def] at h ⊢
  rintro _ hk ⟨m, rfl⟩
  refine hi ((h _ ?_ ⟨i m, hD' m⟩).trans (map_zero i).symm)
  rw [LinearMap.mem_ker, hD', LinearMap.mem_ker.1 hk, map_zero]

section Exact

variable [FiniteDimensional K M] {i : M' →ₗ[K] M} {p : M →ₗ[K] M''}
  {D' T' : Module.End K M'} {D T : Module.End K M} {D'' T'' : Module.End K M''}

/-- **`det(T on im D)` is multiplicative in short exact sequences** `0 → M' → M → M'' → 0` when
`ker D ∩ im D = 0` on `M`. -/
theorem detOnRange_eq_mul_of_exact (hi : Function.Injective i) (hip : Function.Exact i p)
    (hp : Function.Surjective p) (h' : Commute D' T') (h : Commute D T) (h'' : Commute D'' T'')
    (hD' : D ∘ₗ i = i ∘ₗ D') (hT' : T ∘ₗ i = i ∘ₗ T') (hD'' : p ∘ₗ D = D'' ∘ₗ p)
    (hT'' : p ∘ₗ T = T'' ∘ₗ p) (hdisj : Disjoint (LinearMap.ker D) (LinearMap.range D)) :
    detOnRange D T h = detOnRange D' T' h' * detOnRange D'' T'' h'' := by
  have eD' : ∀ m, D (i m) = i (D' m) := LinearMap.congr_fun hD'
  have eD'' : ∀ m, p (D m) = D'' (p m) := LinearMap.congr_fun hD''
  have : FiniteDimensional K M' := .of_injective i hi
  have h₁ : ∀ v ∈ LinearMap.range D', i v ∈ LinearMap.range D := by
    rintro _ ⟨m, rfl⟩; exact ⟨i m, eD' m⟩
  have h₂ : ∀ v ∈ LinearMap.range D, p v ∈ LinearMap.range D'' := by
    rintro _ ⟨m, rfl⟩; exact ⟨p m, (eD'' m).symm⟩
  refine LinearMap.det_eq_det_mul_det_of_exact (i := i.restrict h₁) (p := p.restrict h₂)
    (fun a b hab => Subtype.ext (hi (congrArg Subtype.val hab))) ?_ ?_
    (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hT' v))
    (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hT'' v))
  · -- exactness: an element `i m'` of `im D` comes from `im D'`, as `M' = ker D' ⊕ im D'`
    rintro ⟨y, hy⟩
    refine ⟨fun h0 => ?_, ?_⟩
    · obtain ⟨m, rfl⟩ := (hip y).1 (congrArg Subtype.val h0)
      have hc : IsCompl (LinearMap.ker D') (LinearMap.range D') := by
        refine (Submodule.isCompl_iff_disjoint _ _ ?_).2
          (disjoint_ker_range_of_injective hi hD' hdisj)
        have := LinearMap.finrank_range_add_finrank_ker D'
        omega
      obtain ⟨a, ha, b, hb, rfl⟩ :=
        Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : m ∈ LinearMap.ker D' ⊔ _)
      have ha0 : i a = 0 := by
        refine Submodule.disjoint_def.1 hdisj _ ?_ ?_
        · rw [LinearMap.mem_ker, eD', LinearMap.mem_ker.1 ha, map_zero]
        · have := Submodule.sub_mem _ hy (h₁ b hb)
          rwa [map_add, add_sub_cancel_right] at this
      exact ⟨⟨b, hb⟩, Subtype.ext (by simp [ha0])⟩
    · rintro ⟨m, hm⟩
      rw [← hm]
      exact Subtype.ext (hip.apply_apply_eq_zero (m : M'))
  · rintro ⟨_, m, rfl⟩
    obtain ⟨m, rfl⟩ := hp m
    exact ⟨⟨D m, m, rfl⟩, Subtype.ext (eD'' m)⟩

/-- **`det(T on im D)` on a subspace containing `im D`**: if `i : M' → M` is injective and `im D` is
contained in its image, the two determinants agree. -/
theorem detOnRange_eq_of_range_le (hi : Function.Injective i) (h' : Commute D' T')
    (h : Commute D T) (hD' : D ∘ₗ i = i ∘ₗ D') (hT' : T ∘ₗ i = i ∘ₗ T')
    (hle : ∀ m, D m ∈ LinearMap.range i)
    (hdisj : Disjoint (LinearMap.ker D) (LinearMap.range D)) :
    detOnRange D T h = detOnRange D' T' h' := by
  have hT : LinearMap.range i ≤ (LinearMap.range i).comap T := by
    rintro _ ⟨m, rfl⟩; exact ⟨T' m, (LinearMap.congr_fun hT' m).symm⟩
  rw [detOnRange_eq_mul_of_exact (D'' := 0) (T'' := (LinearMap.range i).mapQ _ T hT) hi
    (LinearMap.exact_map_mkQ_range i) (Submodule.mkQ_surjective _) h' h (Commute.zero_left _)
    hD' hT' (LinearMap.ext fun m => (Submodule.Quotient.mk_eq_zero _).2 (hle m)) rfl hdisj,
    detOnRange_zero_left, mul_one]

end Exact

/-- `det(T on im D)` on a power `M^ι` is the power of the one on `M`. -/
theorem detOnRange_piMap {ι : Type*} [Fintype ι] [FiniteDimensional K M] {D T : Module.End K M}
    (h : Commute D T) (hpi : Commute (LinearMap.piMap fun _ : ι => D)
      (LinearMap.piMap fun _ : ι => T)) :
    detOnRange (LinearMap.piMap fun _ : ι => D) (LinearMap.piMap fun _ : ι => T) hpi =
      detOnRange D T h ^ Fintype.card ι := by
  let f : (ι → ↥(LinearMap.range D)) →ₗ[K] (ι → M) :=
    LinearMap.piMap fun _ => (LinearMap.range D).subtype
  have hf : Function.Injective f := fun a b hab =>
    funext fun j => Subtype.ext (congrFun hab j)
  have hr : LinearMap.range f = LinearMap.range (LinearMap.piMap fun _ : ι => D) := by
    ext v
    constructor
    · rintro ⟨a, rfl⟩
      choose b hb using fun j => (a j).2
      exact ⟨b, funext hb⟩
    · rintro ⟨a, rfl⟩
      exact ⟨fun j => ⟨D (a j), a j, rfl⟩, rfl⟩
  let e := (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr)
  rw [detOnRange, detOnRange, ← Finset.card_univ, ← Finset.prod_const, ← LinearMap.det_piMap,
    ← LinearMap.det_conj _ e]
  congr 1
  refine LinearMap.ext fun v => ?_
  obtain ⟨a, rfl⟩ := e.surjective v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rfl

/-! ### The Jacobian `det(1 − Y)` on `M/M^X` -/

/-- `det(1 − Y)` on `im(X − 1) ≅ M/M^X`, for commuting endomorphisms `X`, `Y` of `M`. -/
def jacDet (X Y : Module.End K M) (h : Commute X Y) : K :=
  detOnRange (X - 1) (1 - Y)
    ((Commute.one_right _).sub_right (h.sub_left (Commute.one_left _)))

section Exact

variable [FiniteDimensional K M] {i : M' →ₗ[K] M} {p : M →ₗ[K] M''}
  {X' Y' : Module.End K M'} {X Y : Module.End K M} {X'' Y'' : Module.End K M''}

/-- `det(1 − Y)|_{M/M^X}` is multiplicative in equivariant short exact sequences. -/
theorem jacDet_eq_mul_of_exact (hi : Function.Injective i) (hip : Function.Exact i p)
    (hp : Function.Surjective p) (h' : Commute X' Y') (h : Commute X Y) (h'' : Commute X'' Y'')
    (hX' : ∀ m, X (i m) = i (X' m)) (hY' : ∀ m, Y (i m) = i (Y' m))
    (hX'' : ∀ m, p (X m) = X'' (p m)) (hY'' : ∀ m, p (Y m) = Y'' (p m))
    (hdisj : Disjoint (LinearMap.ker (X - 1)) (LinearMap.range (X - 1))) :
    jacDet X Y h = jacDet X' Y' h' * jacDet X'' Y'' h'' :=
  detOnRange_eq_mul_of_exact hi hip hp _ _ _ (LinearMap.ext fun m => by simp [hX'])
    (LinearMap.ext fun m => by simp [hY']) (LinearMap.ext fun m => by simp [hX''])
    (LinearMap.ext fun m => by simp [hY'']) hdisj

/-- `det(1 − Y)|_{M/M^X}` may be computed on an equivariantly embedded `M'` containing
`(X − 1)M`. -/
theorem jacDet_eq_of_range_le (hi : Function.Injective i) (h' : Commute X' Y')
    (h : Commute X Y) (hX' : ∀ m, X (i m) = i (X' m)) (hY' : ∀ m, Y (i m) = i (Y' m))
    (hle : ∀ m, X m - m ∈ LinearMap.range i)
    (hdisj : Disjoint (LinearMap.ker (X - 1)) (LinearMap.range (X - 1))) :
    jacDet X Y h = jacDet X' Y' h' :=
  detOnRange_eq_of_range_le hi _ _ (LinearMap.ext fun m => by simp [hX'])
    (LinearMap.ext fun m => by simp [hY']) hle hdisj

end Exact

/-- `det(1 − Y)|_{M/M^X} = 1` when `X` is the identity. -/
theorem jacDet_eq_one {X Y : Module.End K M} (h : Commute X Y) (hX : ∀ m, X m = m) :
    jacDet X Y h = 1 := by
  obtain rfl : X = 1 := LinearMap.ext hX
  exact (detOnRange_congr _ (Commute.zero_left _) (sub_self 1) rfl).trans
    (detOnRange_zero_left _)

/-- `det(1 − Y)|_{M/M^X}` on a power of `M`. -/
theorem jacDet_piMap {ι : Type*} [Fintype ι] [FiniteDimensional K M] {X Y : Module.End K M}
    (h : Commute X Y) (hpi : Commute (LinearMap.piMap fun _ : ι => X)
      (LinearMap.piMap fun _ : ι => Y)) :
    jacDet (LinearMap.piMap fun _ : ι => X) (LinearMap.piMap fun _ : ι => Y) hpi =
      jacDet X Y h ^ Fintype.card ι := by
  have h₁ : Commute (X - 1) (1 - Y) :=
    (Commute.one_right _).sub_right (h.sub_left (Commute.one_left _))
  have hpi' : Commute (LinearMap.piMap fun _ : ι => X - 1) (LinearMap.piMap fun _ : ι => 1 - Y) :=
    LinearMap.ext fun v => funext fun j => LinearMap.congr_fun h₁.eq (v j)
  have e : jacDet X Y h = detOnRange (X - 1) (1 - Y) h₁ := rfl
  rw [e, ← detOnRange_piMap h₁ hpi']
  exact detOnRange_congr _ _ (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)

end GSpinGGP
