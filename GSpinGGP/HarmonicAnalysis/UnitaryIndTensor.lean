/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OuterTensorRep
import GSpinGGP.HarmonicAnalysis.UnitaryInd

/-!
# Unitary induction of an outer tensor product

For locally compact, second countable, unimodular groups `A` and `C`, and `P ≤ C` with an Iwasawa
decomposition `C = P K`, normalized induction from `A × P` to `A × C` only affects the second
factor: `i(μ ⊠ σ) = μ ⊠ i(σ)` (`exists_isOuterTensor_unitaryInd`).  On continuous sections the
tensor of `w` and `f` is `(a, c) ↦ μ(a) w ⊗ f(c)`, up to a constant which depends on the measures
of the compact subgroups.
-/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Topology

open scoped InnerProductSpace

namespace GSpinGGP

universe u

/-! ## Slices -/

section Slices

variable {A C L : Type*} [Group A] [TopologicalSpace A] [Group C] [TopologicalSpace C]
  [Group L] [TopologicalSpace L] {j : A × C →* L} {μ : UnitaryRep A} {π : UnitaryRep C}
  {σ : UnitaryRep L} {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H}

namespace IsOuterTensor

/-- The slice `σ.H → π.H` at `w`, adjoint to `v ↦ w ⊗ v`. -/
private def slice (hB : IsOuterTensor j μ π σ B) (w : μ.H) : σ.H →L[ℂ] π.H :=
  ContinuousLinearMap.adjoint (hB.left w)

private theorem inner_slice (hB : IsOuterTensor j μ π σ B) (w : μ.H) (v : π.H) (x : σ.H) :
    ⟪v, hB.slice w x⟫_ℂ = ⟪B w v, x⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

private theorem slice_tmul (hB : IsOuterTensor j μ π σ B) (w w' : μ.H) (v : π.H) :
    hB.slice w (B w' v) = ⟪w, w'⟫_ℂ • v :=
  ext_inner_left ℂ fun v' => by rw [inner_slice, hB.inner_map, inner_smul_right]

private theorem slice_rho (hB : IsOuterTensor j μ π σ B) (w : μ.H) (c : C) (x : σ.H) :
    hB.slice w (σ.ρ (j (1, c)) x) = π.ρ c (hB.slice w x) :=
  DFunLike.congr_fun (((hB.leftInt w).adjoint π.isUnitary
    (σ.isUnitary.restrict _)).isIntertwining' c) x

variable {ι : Type*} (b : HilbertBasis ι ℂ μ.H)

/-- The partial sums `∑_{i ∈ s} e_i ⊗ (slice at e_i)` for a Hilbert basis `e` of `μ.H`. -/
private def partialSum (hB : IsOuterTensor j μ π σ B) (s : Finset ι) : σ.H →L[ℂ] σ.H :=
  ∑ i ∈ s, hB.left (b i) ∘L hB.slice (b i)

private theorem partialSum_apply (hB : IsOuterTensor j μ π σ B) (s : Finset ι) (x : σ.H) :
    hB.partialSum b s x = ∑ i ∈ s, B (b i) (hB.slice (b i) x) := by
  simp [partialSum]

private theorem norm_partialSum_le (hB : IsOuterTensor j μ π σ B) (s : Finset ι) :
    ‖hB.partialSum b s‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h1 : ∀ i ∈ s, hB.slice (b i) (hB.partialSum b s x) = hB.slice (b i) x := fun i hi => by
    rw [partialSum_apply, _root_.map_sum, Finset.sum_eq_single i]
    · rw [slice_tmul, orthonormal_iff_ite.1 b.orthonormal, ite_eq_left rfl, one_smul]
    · exact fun k _ hk => by
        rw [slice_tmul, orthonormal_iff_ite.1 b.orthonormal, ite_eq_right hk.symm, zero_smul]
    · exact fun h => (h hi).elim
  rw [one_mul]
  refine norm_le_of_inner_self_eq ?_
  conv_lhs => rw [partialSum_apply, sum_inner, ← partialSum_apply]
  conv_rhs => rw [partialSum_apply, sum_inner]
  exact Finset.sum_congr rfl fun i hi => by
    rw [← hB.inner_slice, ← hB.inner_slice, h1 i hi]

private theorem tendsto_partialSum (hB : IsOuterTensor j μ π σ B) {x : σ.H}
    (hx : x ∈ Submodule.span ℂ {x | ∃ w v, x = B w v}) :
    Tendsto (fun s => hB.partialSum b s x) atTop (𝓝 x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, v, rfl⟩ := hx
    have h := ((b.hasSum_repr w).mapL (hB.right v))
    refine h.congr fun s => ?_
    rw [partialSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [slice_tmul, map_smul, ← b.repr_apply_apply]
    exact (hB.right v).map_smul (b.repr w i) (b i)
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
  | smul c x _ hx => simpa only [map_smul] using hx.const_smul c

end IsOuterTensor

end Slices

/-! ## Induction -/

section Induction

variable {A C : Type u} [Group A] [TopologicalSpace A] [Group C] [TopologicalSpace C]
  [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A] [IsTopologicalGroup C] [LocallyCompactSpace C] [T2Space C]
  [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]

omit [SecondCountableTopology A] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C] in
/-- `δ_{A × P}(a, p) = δ_P(p)` for `A` unimodular. -/
private theorem delta_prod [(haar : Measure A).IsMulRightInvariant] (I : IwasawaDecomp C)
    (J : IwasawaDecomp (A × C)) (hJ : J.P = (⊤ : Subgroup A).prod I.P) (q : ↥J.P) (p : ↥I.P)
    (h : (q : A × C).2 = p) : J.delta q = I.delta p := by
  let e : A × ↥I.P ≃ₜ* ↥J.P :=
    { toFun := fun x => ⟨(x.1, x.2), hJ ▸ ⟨trivial, x.2.property⟩⟩
      invFun := fun y => ((y : A × C).1, ⟨(y : A × C).2, (hJ ▸ y.property :
        (y : A × C) ∈ (⊤ : Subgroup A).prod I.P).2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hq : e ((q : A × C).1, p) = q := Subtype.ext (Prod.ext rfl h.symm)
  have h1 : modularCharacter (q : A × C).1 = 1 := DFunLike.congr_fun
    (modularCharacter_eq_one_of_isMulRightInvariant (haar : Measure A)) _
  have h2 : modularCharacter (e ((q : A × C).1, p)) =
      modularCharacter ((q : A × C).1, p) := e.modularCharacter_apply _
  unfold IwasawaDecomp.delta
  rw [← hq, h2, modularCharacter_prod, h1, one_mul]

variable [(haar : Measure A).IsMulRightInvariant] [(haar : Measure C).IsMulRightInvariant]
  [(haar : Measure (A × C)).IsMulRightInvariant]

omit [SecondCountableTopology A] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  [(haar : Measure C).IsMulRightInvariant] [(haar : Measure (A × C)).IsMulRightInvariant] in
/-- `(a, c) ↦ μ(a) w ⊗ f(c)` is a section of the representation induced from `A × P`. -/
private theorem tensorPre_mem {I : IwasawaDecomp C} {J : IwasawaDecomp (A × C)}
    (hJ : J.P = (⊤ : Subgroup A).prod I.P)
    {μ : UnitaryRep A} {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P} {j : A × ↥I.P →* ↥J.P}
    (hj : ∀ a p, (j (a, p) : A × C) = (a, (p : C))) {B : μ.H →ₗ[ℂ] σ.H →ₗ[ℂ] τ.H}
    (hB : IsOuterTensor j μ σ τ B) (w : μ.H) (f : UnitaryInd.Pre I σ) :
    (fun x : A × C => B (μ.ρ x.1 w) (UnitaryInd.toFun I σ f x.2)) ∈ UnitaryInd.contSpace J τ := by
  refine ⟨fun q x => ?_, ?_⟩
  · have hqP : (q : A × C).2 ∈ I.P :=
      (hJ ▸ q.property : (q : A × C) ∈ (⊤ : Subgroup A).prod I.P).2
    have hq : j ((q : A × C).1, ⟨(q : A × C).2, hqP⟩) = q := Subtype.ext (hj _ _)
    have h1 : UnitaryInd.toFun I σ f (((q : A × C) * x).2) = _ :=
      UnitaryInd.apply_mul_of_mem I σ (UnitaryInd.toFun_mem I σ f) ⟨_, hqP⟩ x.2
    have h2 : μ.ρ (((q : A × C) * x).1) w = μ.ρ (q : A × C).1 (μ.ρ x.1 w) := by
      rw [Prod.fst_mul, map_mul]; rfl
    have h3 := hB.map_rho (q : A × C).1 ⟨(q : A × C).2, hqP⟩ (μ.ρ x.1 w)
      (UnitaryInd.toFun I σ f x.2)
    rw [hq] at h3
    change B (μ.ρ (((q : A × C) * x).1) w) (UnitaryInd.toFun I σ f (((q : A × C) * x).2)) = _
    rw [h1, h2, map_smul, ← h3, delta_prod I J hJ q ⟨_, hqP⟩ rfl]
  · have hc : Continuous fun p : μ.H × σ.H => B p.1 p.2 :=
      (B.mkContinuous₂ 1 fun w v => by rw [hB.norm_map, one_mul]).continuous₂
    exact hc.comp (((μ.strongCont w).comp continuous_fst).prodMk
      ((UnitaryInd.continuous_toFun I σ f).comp continuous_snd))

/-- The section `(a, c) ↦ μ(a) w ⊗ f(c)`. -/
private def tensorPre {I : IwasawaDecomp C} {J : IwasawaDecomp (A × C)}
    (hJ : J.P = (⊤ : Subgroup A).prod I.P)
    {μ : UnitaryRep A} {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P} {j : A × ↥I.P →* ↥J.P}
    (hj : ∀ a p, (j (a, p) : A × C) = (a, (p : C))) {B : μ.H →ₗ[ℂ] σ.H →ₗ[ℂ] τ.H}
    (hB : IsOuterTensor j μ σ τ B) :
    μ.H →ₗ[ℂ] UnitaryInd.Pre I σ →ₗ[ℂ] UnitaryInd.Pre J τ :=
  LinearMap.mk₂ ℂ (fun w f => UnitaryInd.mkPre J τ _ (tensorPre_mem hJ hj hB w f))
    (fun w w' f => Subtype.ext (funext fun x => by
      change B (μ.ρ x.1 (w + w')) _ = B (μ.ρ x.1 w) _ + B (μ.ρ x.1 w') _
      rw [map_add, map_add]; rfl))
    (fun c w f => Subtype.ext (funext fun x => by
      change B (μ.ρ x.1 (c • w)) _ = c • B (μ.ρ x.1 w) _
      rw [map_smul, map_smul]; rfl))
    (fun w f f' => Subtype.ext (funext fun x => map_add (B (μ.ρ x.1 w)) _ _))
    (fun c w f => Subtype.ext (funext fun x => map_smul (B (μ.ρ x.1 w)) _ _))

omit [SecondCountableTopology A] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  [(haar : Measure C).IsMulRightInvariant] [(haar : Measure (A × C)).IsMulRightInvariant] in
/-- The tensor of two translates is the translate of the tensor. -/
private theorem tensorPre_rho {I : IwasawaDecomp C} {J : IwasawaDecomp (A × C)}
    (hJ : J.P = (⊤ : Subgroup A).prod I.P)
    {μ : UnitaryRep A} {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P} {j : A × ↥I.P →* ↥J.P}
    (hj : ∀ a p, (j (a, p) : A × C) = (a, (p : C))) {B : μ.H →ₗ[ℂ] σ.H →ₗ[ℂ] τ.H}
    (hB : IsOuterTensor j μ σ τ B) (g : A × C) (w : μ.H) (f : UnitaryInd.Pre I σ) :
    tensorPre hJ hj hB (μ.ρ g.1 w) (UnitaryInd.rightTransLin I σ g.2 f) =
      UnitaryInd.rightTransLin J τ g (tensorPre hJ hj hB w f) :=
  Subtype.ext (funext fun x => by
    change B (μ.ρ x.1 (μ.ρ g.1 w)) _ = B (μ.ρ (x.1 * g.1) w) _
    rw [map_mul]; rfl)

omit [(haar : Measure C).IsMulRightInvariant] [(haar : Measure (A × C)).IsMulRightInvariant] in
/-- The inner products of the sections `μ(a) w ⊗ f(c)`, if the compact subgroup is `1 × K`. -/
private theorem inner_tensorPre {I : IwasawaDecomp C} {J : IwasawaDecomp (A × C)}
    (hJ : J.P = (⊤ : Subgroup A).prod I.P) (hK : J.K = I.K.map (MonoidHom.inr A C))
    {μ : UnitaryRep A} {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P} {j : A × ↥I.P →* ↥J.P}
    (hj : ∀ a p, (j (a, p) : A × C) = (a, (p : C))) {B : μ.H →ₗ[ℂ] σ.H →ₗ[ℂ] τ.H}
    (hB : IsOuterTensor j μ σ τ B) (w w' : μ.H) (f f' : UnitaryInd.Pre I σ) :
    ((haar : Measure ↥J.K) Set.univ).toReal⁻¹ •
        ⟪tensorPre hJ hj hB w f, tensorPre hJ hj hB w' f'⟫_ℂ =
      ((haar : Measure ↥I.K) Set.univ).toReal⁻¹ • (⟪w, w'⟫_ℂ * ⟪f, f'⟫_ℂ) := by
  have h1 : ∀ x : A × C, ⟪UnitaryInd.toFun J τ (tensorPre hJ hj hB w f) x,
      UnitaryInd.toFun J τ (tensorPre hJ hj hB w' f') x⟫_ℂ =
      ⟪w, w'⟫_ℂ * ⟪UnitaryInd.toFun I σ f x.2, UnitaryInd.toFun I σ f' x.2⟫_ℂ := fun x =>
    (hB.inner_map _ _ _ _).trans
      (congrArg (· * _) (μ.isUnitary.inner_map_map x.1 w w'))
  have hc : Continuous fun x : A × C =>
      ⟪w, w'⟫_ℂ * ⟪UnitaryInd.toFun I σ f x.2, UnitaryInd.toFun I σ f' x.2⟫_ℂ :=
    continuous_const.mul (((UnitaryInd.continuous_toFun I σ f).comp continuous_snd).inner
      ((UnitaryInd.continuous_toFun I σ f').comp continuous_snd))
  have h2 := I.average_K_comp_smul J (MonoidHom.inr A C) (continuous_const.prodMk continuous_id)
    hK hc
  have h3 : ⟪tensorPre hJ hj hB w f, tensorPre hJ hj hB w' f'⟫_ℂ =
      ∫ k : ↥J.K, ⟪w, w'⟫_ℂ * ⟪UnitaryInd.toFun I σ f (k : A × C).2,
        UnitaryInd.toFun I σ f' (k : A × C).2⟫_ℂ ∂haar :=
    integral_congr_ae (.of_forall fun k => h1 k)
  have h4 : ⟪w, w'⟫_ℂ * ⟪f, f'⟫_ℂ = ∫ k : ↥I.K, ⟪w, w'⟫_ℂ * ⟪UnitaryInd.toFun I σ f k,
      UnitaryInd.toFun I σ f' k⟫_ℂ ∂haar := (integral_const_mul _ _).symm
  rw [h3, h4]
  exact h2

omit [(haar : Measure C).IsMulRightInvariant] [(haar : Measure (A × C)).IsMulRightInvariant] in
/-- After multiplication by a constant, the sections `μ(a) w ⊗ f(c)` have the inner products of an
outer tensor product. -/
private theorem exists_inner_smul_tensorPre {I : IwasawaDecomp C} {J : IwasawaDecomp (A × C)}
    (hJ : J.P = (⊤ : Subgroup A).prod I.P) (hK : J.K = I.K.map (MonoidHom.inr A C))
    {μ : UnitaryRep A} {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P} {j : A × ↥I.P →* ↥J.P}
    (hj : ∀ a p, (j (a, p) : A × C) = (a, (p : C))) {B : μ.H →ₗ[ℂ] σ.H →ₗ[ℂ] τ.H}
    (hB : IsOuterTensor j μ σ τ B) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ w w' f f', ⟪r • tensorPre hJ hj hB w f, r • tensorPre hJ hj hB w' f'⟫_ℂ =
      ⟪w, w'⟫_ℂ * ⟪f, f'⟫_ℂ := by
  have hm : 0 < ((haar : Measure ↥I.K) Set.univ).toReal := I.haar_K_toReal_pos
  have hm' : 0 < ((haar : Measure ↥J.K) Set.univ).toReal := J.haar_K_toReal_pos
  have h0 := inner_tensorPre hJ hK hj hB
  set m := ((haar : Measure ↥I.K) Set.univ).toReal
  set m' := ((haar : Measure ↥J.K) Set.univ).toReal
  refine ⟨(√(m / m') : ℂ), Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (div_pos hm hm')).ne',
    fun w w' f f' => ?_⟩
  have h3 := h0 w w' f f'
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity)]
  rw [Complex.real_smul, Complex.real_smul] at h3
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  push_cast at h3 ⊢
  rw [div_eq_mul_inv, mul_assoc, h3, mul_inv_cancel_left₀ hmC]

/-- The slices `c ↦ (slice at w) Φ(1, c)` of a section `Φ` on `A × C` are sections on `C`. -/
private def slicePre {I : IwasawaDecomp C} {J : IwasawaDecomp (A × C)}
    (hJ : J.P = (⊤ : Subgroup A).prod I.P)
    {μ : UnitaryRep A} {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P} {j : A × ↥I.P →* ↥J.P}
    (hj : ∀ a p, (j (a, p) : A × C) = (a, (p : C))) {B : μ.H →ₗ[ℂ] σ.H →ₗ[ℂ] τ.H}
    (hB : IsOuterTensor j μ σ τ B) (Φ : UnitaryInd.Pre J τ) (w : μ.H) : UnitaryInd.Pre I σ :=
  UnitaryInd.mkPre I σ (fun c => hB.slice w (UnitaryInd.toFun J τ Φ (1, c))) ⟨fun p c => by
      have h1 : UnitaryInd.toFun J τ Φ (1, (p : C) * c) = ((√(J.delta (j (1, p))) : ℝ) : ℂ) •
          τ.ρ (j (1, p)) (UnitaryInd.toFun J τ Φ (1, c)) := by
        have h := UnitaryInd.apply_mul_of_mem J τ (UnitaryInd.toFun_mem J τ Φ) (j (1, p)) (1, c)
        rw [hj, Prod.mk_mul_mk, one_mul] at h
        exact h
      refine (congrArg (hB.slice w) h1).trans ?_
      rw [map_smul, hB.slice_rho, delta_prod I J hJ (j (1, p)) p (by rw [hj])],
    (hB.slice w).continuous.comp ((UnitaryInd.continuous_toFun J τ Φ).comp
      (continuous_const.prodMk continuous_id))⟩

omit [SecondCountableTopology A] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  [(haar : Measure C).IsMulRightInvariant] [(haar : Measure (A × C)).IsMulRightInvariant] in
/-- At the points `(1, c)`, the sum of the tensors of `e_i` and the slices of `Φ` at `e_i` is a
partial sum of `Φ(1, c)`. -/
private theorem toFun_sum_tensorPre_slicePre {I : IwasawaDecomp C} {J : IwasawaDecomp (A × C)}
    (hJ : J.P = (⊤ : Subgroup A).prod I.P)
    {μ : UnitaryRep A} {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P} {j : A × ↥I.P →* ↥J.P}
    (hj : ∀ a p, (j (a, p) : A × C) = (a, (p : C))) {B : μ.H →ₗ[ℂ] σ.H →ₗ[ℂ] τ.H}
    (hB : IsOuterTensor j μ σ τ B) {ι : Type*} (b : HilbertBasis ι ℂ μ.H) (s : Finset ι)
    (Φ : UnitaryInd.Pre J τ) (c : C) :
    UnitaryInd.toFun J τ (∑ i ∈ s, tensorPre hJ hj hB (b i) (slicePre hJ hj hB Φ (b i))) (1, c) =
      hB.partialSum b s (UnitaryInd.toFun J τ Φ (1, c)) := by
  let ev : UnitaryInd.Pre J τ →ₗ[ℂ] τ.H :=
    { toFun := fun Ψ => UnitaryInd.toFun J τ Ψ (1, c)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine (_root_.map_sum ev _ _).trans ?_
  rw [hB.partialSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change B (μ.ρ 1 (b i)) (hB.slice (b i) (UnitaryInd.toFun J τ Φ (1, c))) = _
  rw [map_one]; rfl

omit [SecondCountableTopology A] [(haar : Measure C).IsMulRightInvariant]
  [(haar : Measure (A × C)).IsMulRightInvariant] in
/-- The sections `μ(a) w ⊗ f(c)` span a dense subspace, if the compact subgroup is `1 × K`. -/
private theorem dense_span_tensorPre {I : IwasawaDecomp C} {J : IwasawaDecomp (A × C)}
    (hJ : J.P = (⊤ : Subgroup A).prod I.P) (hK : J.K = I.K.map (MonoidHom.inr A C))
    {μ : UnitaryRep A} {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P} {j : A × ↥I.P →* ↥J.P}
    (hj : ∀ a p, (j (a, p) : A × C) = (a, (p : C))) {B : μ.H →ₗ[ℂ] σ.H →ₗ[ℂ] τ.H}
    (hB : IsOuterTensor j μ σ τ B) :
    Dense (Submodule.span ℂ {x | ∃ w f, x = tensorPre hJ hj hB w f} :
      Set (UnitaryInd.Pre J τ)) := by
  refine Metric.dense_iff.2 fun Φ ε hε => ?_
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ μ.H
  -- on `1 × K` the partial sums are close to `Φ`
  set M : ℝ := √((haar : Measure ↥J.K).real Set.univ)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hS : IsCompact (UnitaryInd.toFun J τ Φ '' (J.K : Set (A × C))) :=
    J.isCompact_K.image (UnitaryInd.continuous_toFun J τ Φ)
  obtain ⟨s, hs⟩ := (Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_id_of_dense
    (hB.norm_partialSum_le b) hB.dense (fun x hx => hB.tendsto_partialSum b hx) hS)
    (ε / (M + 1)) (by positivity)).exists
  refine ⟨∑ i ∈ s, tensorPre hJ hj hB (b i) (slicePre hJ hj hB Φ (b i)), ?_,
    Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, _, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine (UnitaryInd.norm_le_of_forall_mem_K J τ (δ := ε / (M + 1)) (by positivity)
    fun k => ?_).trans_lt ?_
  · obtain ⟨c, -, hc⟩ := (hK ▸ k.property : (k : A × C) ∈ I.K.map (MonoidHom.inr A C))
    have hc' : (k : A × C) = (1, c) := hc.symm
    have h := hs _ ⟨k, k.property, rfl⟩
    rw [dist_comm, dist_eq_norm] at h
    rw [UnitaryInd.toFun_sub, Pi.sub_apply, hc', toFun_sum_tensorPre_slicePre, ← hc']
    exact h.le
  · change ε / (M + 1) * M < ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith

/-- `i(μ ⊠ σ) = μ ⊠ i(σ)`, if the compact subgroup of `A × C` is `1 × K`. -/
private theorem exists_isOuterTensor_unitaryInd_aux {I : IwasawaDecomp C}
    {J : IwasawaDecomp (A × C)}
    (hJ : J.P = (⊤ : Subgroup A).prod I.P) (hK : J.K = I.K.map (MonoidHom.inr A C))
    {μ : UnitaryRep A} {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P} {j : A × ↥I.P →* ↥J.P}
    (hj : ∀ a p, (j (a, p) : A × C) = (a, (p : C))) {B : μ.H →ₗ[ℂ] σ.H →ₗ[ℂ] τ.H}
    (hB : IsOuterTensor j μ σ τ B) :
    ∃ B' : μ.H →ₗ[ℂ] (unitaryInd I σ).H →ₗ[ℂ] (unitaryInd J τ).H,
      IsOuterTensor (MonoidHom.id (A × C)) μ (unitaryInd I σ) (unitaryInd J τ) B' := by
  obtain ⟨σ₀, B₀, hB₀⟩ : ∃ (σ₀ : UnitaryRep (A × C)) (B₀ : μ.H →ₗ[ℂ] (unitaryInd I σ).H →ₗ[ℂ] σ₀.H),
      IsOuterTensor (MonoidHom.id (A × C)) μ (unitaryInd I σ) σ₀ B₀ :=
    ⟨_, _, isOuterTensor_outerTensor μ (unitaryInd I σ)⟩
  obtain ⟨r, hr, hinn⟩ := exists_inner_smul_tensorPre hJ hK hj hB
  -- the two bilinear maps on `μ.H × Pre I σ`
  let ιC : UnitaryInd.Pre I σ →ₗ[ℂ] (unitaryInd I σ).H :=
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := UnitaryInd.Pre I σ)).toLinearMap
  let ιJ : UnitaryInd.Pre J τ →ₗ[ℂ] (unitaryInd J τ).H :=
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := UnitaryInd.Pre J τ)).toLinearMap
  let Φ₀ : μ.H →ₗ[ℂ] UnitaryInd.Pre I σ →ₗ[ℂ] σ₀.H := B₀.compl₂ ιC
  let Φ : μ.H →ₗ[ℂ] UnitaryInd.Pre I σ →ₗ[ℂ] (unitaryInd J τ).H :=
    (r • tensorPre hJ hj hB).compr₂ ιJ
  have hinner : ∀ w w' f f', ⟪Φ₀ w f, Φ₀ w' f'⟫_ℂ = ⟪Φ w f, Φ w' f'⟫_ℂ := fun w w' f f' =>
    ((hB₀.inner_map _ _ _ _).trans
      (congrArg (⟪w, w'⟫_ℂ * ·) (UniformSpace.Completion.inner_coe f f'))).trans
    ((UniformSpace.Completion.inner_coe _ _).trans (hinn w w' f f')).symm
  have hd₀ : Dense (Submodule.span ℂ {x | ∃ w f, x = Φ₀ w f} : Set σ₀.H) :=
    dense_span_comp (S := ιC) (fun w => (hB₀.left w).continuous) hB₀.dense
      UniformSpace.Completion.denseRange_coe
  have hd : Dense (Submodule.span ℂ {x | ∃ w f, x = Φ w f} : Set (unitaryInd J τ).H) := by
    refine dense_span_of_image_subset (T := ιJ) (UniformSpace.Completion.continuous_coe _)
      UniformSpace.Completion.denseRange_coe (dense_span_tensorPre hJ hK hj hB) ?_
    rintro _ ⟨w, f, rfl⟩
    refine (Submodule.smul_mem_iff _ hr).1 (Submodule.subset_span ⟨w, f, ?_⟩)
    exact (map_smul ιJ r _).symm
  -- the unitary map between the two closed spans intertwines the actions
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_inner_eq hinner hd₀ hd
  refine ⟨_, hB₀.congr_right U fun g v => ?_⟩
  refine DFunLike.congr_fun (ContinuousLinearMap.ext_on hd₀ (f := (U : σ₀.H →L[ℂ] _) ∘L σ₀.ρ g)
    (g := (unitaryInd J τ).ρ g ∘L (U : σ₀.H →L[ℂ] _)) ?_) v
  rintro _ ⟨w, f, rfl⟩
  have h1 : σ₀.ρ g (Φ₀ w f) = Φ₀ (μ.ρ g.1 w) (UnitaryInd.rightTransLin I σ g.2 f) :=
    (hB₀.map_rho g.1 g.2 w (ιC f)).trans
      (congrArg (B₀ (μ.ρ g.1 w)) (UnitaryInd.rho_coe I σ g.2 f))
  change U (σ₀.ρ g (Φ₀ w f)) = (unitaryInd J τ).ρ g (U (Φ₀ w f))
  rw [h1, hU, hU]
  change ιJ (r • tensorPre hJ hj hB _ _) = (unitaryInd J τ).ρ g (ιJ (r • tensorPre hJ hj hB w f))
  rw [tensorPre_rho, ← map_smul]
  exact (UnitaryInd.rho_coe J τ g _).symm

/-- **`i(μ ⊠ σ) = μ ⊠ i(σ)`**: induction from `A × P` to `A × C`. -/
theorem exists_isOuterTensor_unitaryInd
    (I : IwasawaDecomp C) (J : IwasawaDecomp (A × C)) (hJ : J.P = (⊤ : Subgroup A).prod I.P)
    {μ : UnitaryRep A} {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P} {j : A × ↥I.P →* ↥J.P}
    (hj : ∀ a p, (j (a, p) : A × C) = (a, (p : C))) {B : μ.H →ₗ[ℂ] σ.H →ₗ[ℂ] τ.H}
    (hB : IsOuterTensor j μ σ τ B) :
    ∃ B' : μ.H →ₗ[ℂ] (unitaryInd I σ).H →ₗ[ℂ] (unitaryInd J τ).H,
      IsOuterTensor (MonoidHom.id (A × C)) μ (unitaryInd I σ) (unitaryInd J τ) B' := by
  have hK₀ : IsCompact ((I.K.map (MonoidHom.inr A C) : Subgroup (A × C)) : Set (A × C)) := by
    rw [Subgroup.coe_map]
    exact I.isCompact_K.image (continuous_const.prodMk continuous_id)
  have hPK : ∀ g : A × C, ∃ p ∈ J.P, ∃ k ∈ I.K.map (MonoidHom.inr A C), g = p * k := fun g => by
    obtain ⟨p, hp, k, hk, h⟩ := I.mul_eq g.2
    exact ⟨(g.1, p), hJ ▸ ⟨trivial, hp⟩, (1, k), ⟨k, hk, rfl⟩,
      Prod.ext (mul_one _).symm h⟩
  obtain ⟨B', hB'⟩ := exists_isOuterTensor_unitaryInd_aux (J := J.withK _ hK₀ hPK) hJ rfl hj hB
  refine ⟨_, hB'.congr_right (UnitaryInd.changeKEquiv J _ hK₀ hPK τ).symm fun g v => ?_⟩
  rw [LinearIsometryEquiv.symm_apply_eq, UnitaryInd.changeKEquiv_rho,
    LinearIsometryEquiv.apply_symm_apply]

end Induction

end GSpinGGP
