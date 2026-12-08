/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.JointRankDescent
import GSpinGGP.Foundations.CayleyTransform
import GSpinGGP.Foundations.JordanAlgebra
import GSpinGGP.Foundations.RankSemicontinuity
import TauCeti.LinearAlgebra.JordanChevalley.AdjointPair

/-!
# The regular semisimple set of a centralizer in `so(Q)` is open

Let `(U, Q)` be a nondegenerate quadratic space over a complete nontrivially normed field of
characteristic `0`, and `𝔤 ≅ so(Q)` (given inside an algebra `A ≃ End U`).  For every semisimple
`X ∈ 𝔤`, the regular semisimple elements of the centralizer `𝔤_X` form an open subset of `𝔤_X`
(`isOpen_setOf_isRegularSS_lieCentralizer_of_skew`).

The proof is the one of `isOpen_setOf_isRegularSS_lieCentralizer` (for the general spin group):
`𝔤_{X,Z}` is the joint centralizer `so(Q)_s ∩ so(Q)_Z` of an isometry `s` and of `Z`, where `s` is
a Cayley transform of `X` with the same commutant as `X`
(`LinearMap.BilinForm.exists_cayley_commute_iff`), and the joint clauses
(`jointClauses_of_charZero`) together with the semicontinuity of the kernel dimension give the
openness.
-/

noncomputable section

open Module Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## A Cayley transform with the same commutant -/

section Cayley

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]

/-- **A Cayley transform with the same commutant.**  Over an infinite field, a `B`-skew
endomorphism `X` has a Cayley transform `s = (μ + X)(μ − X)⁻¹`: a `B`-isometry in `K[X]` without
eigenvector of eigenvalue `−1`, such that an endomorphism commutes with `s` iff it commutes with `X`
(`(s + 1) X = μ (s − 1)` and `s + 1` is injective). -/
theorem _root_.LinearMap.BilinForm.exists_cayley_commute_iff [Infinite K] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} {X : Module.End K V} (hX : B.IsSkewAdjoint X) :
    ∃ s : Module.End K V, B.IsOrthogonal s ∧ s ∈ Algebra.adjoin K {X} ∧
      (∀ v, s v = -v → v = 0) ∧ ∀ h : Module.End K V, Commute h s ↔ Commute h X := by
  obtain ⟨μ, hμ⟩ := ((Module.End.finite_hasEigenvalue X).union
    (Set.finite_singleton (0 : K))).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    not_or] at hμ
  have hu : IsUnit (algebraMap K (Module.End K V) μ - X) :=
    spectrum.notMem_iff.mp fun h => hμ.1 (Module.End.hasEigenvalue_iff_mem_spectrum.mpr h)
  obtain ⟨hso, hadj, -, hneg⟩ := LinearMap.BilinForm.cayley_spec hX hμ.2 hu
  set m : Module.End K V := algebraMap K (Module.End K V) μ with hm
  set s : Module.End K V := (m + X) * Ring.inverse (m - X) with hs
  refine ⟨s, hso, hadj, hneg, fun h => ⟨fun hcs => ?_, fun hcx =>
    Algebra.commute_of_mem_adjoin_singleton_of_commute hadj hcx⟩⟩
  have hsu : s * (m - X) = m + X := by
    rw [hs, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  have hms : s * m = m * s := (Algebra.commutes μ s).symm
  have key : (s + 1) * X = m * (s - 1) := by
    have h1 : s * m - s * X = m + X := by rw [← mul_sub, hsu]
    rw [hms] at h1
    calc (s + 1) * X = s * X + X := by rw [add_mul, one_mul]
      _ = (m * s - (m * s - s * X)) + X := by abel
      _ = (m * s - (m + X)) + X := by rw [h1]
      _ = m * (s - 1) := by rw [mul_sub, mul_one]; abel
  have hinj : Function.Injective ⇑(s + 1 : Module.End K V) := fun v w hvw => by
    have h0 : s (v - w) = -(v - w) := by
      simp only [LinearMap.add_apply, one_apply_eq_self] at hvw
      rw [map_sub]
      linear_combination (norm := module) hvw
    exact sub_eq_zero.mp (hneg _ h0)
  have hc1 : Commute h (s + 1) := hcs.add_right (Commute.one_right h)
  have hc2 : Commute h (m * (s - 1)) :=
    (Algebra.commute_algebraMap_right μ h).mul_right (hcs.sub_right (Commute.one_right h))
  have e : (s + 1) * (h * X) = (s + 1) * (X * h) := by
    calc (s + 1) * (h * X) = h * ((s + 1) * X) := by
          rw [← mul_assoc, ← hc1.eq, mul_assoc]
      _ = (m * (s - 1)) * h := by rw [key, hc2.eq]
      _ = (s + 1) * (X * h) := by rw [← key, mul_assoc]
  refine LinearMap.ext fun v => hinj ?_
  have := congrArg (fun f : Module.End K V => f v) e
  simpa only [mul_apply_eq_comp] using this

end Cayley

/-! ## The clauses and the openness -/

section Open

variable {F : Type*} [NontriviallyNormedField F] [LocalField F]
  {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]

omit [FiniteDimensional F U] [Module.Finite F A] in
/-- Membership in the double centralizer `𝔤_{X,Z}`, read in `End U`: `M ∈ 𝔤_{X,Z}` iff `e M` lies
in the joint centralizer `so(Q)_s ∩ so(Q)_{e Z}`, for `s` with the same commutant as `e X`. -/
theorem mem_lieCentralizer_lieCentralizer_iff_soCent {Q : QuadraticForm F U}
    (e : A ≃ₐ[F] Module.End F U) {𝔤 : LieSubalgebra F A}
    (h𝔤 : ∀ Y, Y ∈ 𝔤 ↔ (bform Q).IsSkewAdjoint (e Y)) {X Z : A} {s : Module.End F U}
    (hcomm : ∀ h : Module.End F U, Commute h s ↔ Commute h (e X)) (M : A) :
    M ∈ lieCentralizer (lieCentralizer 𝔤 X) Z ↔ e M ∈ soCent Q s ⊓ soCent Q (e Z) := by
  rw [Submodule.mem_inf, mem_soCent, mem_soCent, mem_lieCentralizer, mem_lieCentralizer, h𝔤]
  have hsk : (bform Q).IsSkewAdjoint (e M) ↔
      ∀ u w, bform Q (e M u) w = -bform Q u (e M w) := by
    refine ⟨fun h u w => ?_, fun h u w => ?_⟩
    · rw [h u w, Pi.neg_apply, map_neg]
    · rw [h u w, Pi.neg_apply, map_neg]
  have hX : X * M = M * X ↔ e M * s = s * e M := by
    rw [← commute_iff_eq (e M) s, hcomm, commute_iff_eq, ← map_mul, ← map_mul,
      e.injective.eq_iff, eq_comm]
  have hZ : Z * M = M * Z ↔ e M * e Z = e Z * e M := by
    rw [← map_mul, ← map_mul, e.injective.eq_iff, eq_comm]
  rw [hsk, hX, hZ]
  tauto

/-- **The clauses for `𝔤_{X,Z}`**, `X ∈ 𝔤 ≅ so(Q)` and `Z ∈ 𝔤_X` semisimple:
`⌊dim U/2⌋ ≤ dim 𝔤_{X,Z}`; equality iff `𝔤_{X,Z}` is abelian; and then `0` is its only nilpotent
element (`jointClauses_of_charZero` for a Cayley transform `s` of `X` with the commutant of `X`
and for `Z`). -/
theorem lieCentralizer_clauses_of_skew {Q : QuadraticForm F U} (hQ : IsNondeg Q)
    (e : A ≃ₐ[F] Module.End F U) {𝔤 : LieSubalgebra F A}
    (h𝔤 : ∀ Y, Y ∈ 𝔤 ↔ (bform Q).IsSkewAdjoint (e Y)) {X : A} (hX : X ∈ 𝔤) (hssX : IsSS F X)
    {Z : A} (hZ : Z ∈ lieCentralizer 𝔤 X) (hs : IsSS F Z) :
    finrank F U / 2 ≤ finrank F ↥(lieCentralizer (lieCentralizer 𝔤 X) Z) ∧
    (finrank F ↥(lieCentralizer (lieCentralizer 𝔤 X) Z) = finrank F U / 2 ↔
      IsLieAbelian ↥(lieCentralizer (lieCentralizer 𝔤 X) Z)) ∧
    (finrank F ↥(lieCentralizer (lieCentralizer 𝔤 X) Z) = finrank F U / 2 →
      ∀ N ∈ lieCentralizer (lieCentralizer 𝔤 X) Z, IsNilpotent N → N = 0) := by
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  have hB : (bform Q).IsSymm := ⟨fun u v => bform_comm Q u v⟩
  obtain ⟨s, hso, hadj, hneg, hcomm⟩ :=
    LinearMap.BilinForm.exists_cayley_commute_iff ((h𝔤 X).mp hX)
  have hXss : (e X).IsSemisimple := isSS_iff_isSemisimple.mp (isSS_algHom e.toAlgHom hssX)
  have hsss : s.IsSemisimple := hXss.of_mem_adjoin_singleton hadj
  have hEm1 : Module.End.eigenspace s (-1) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hv
    exact hneg v hv
  have hdet : LinearMap.det s = 1 :=
    IsomCent.det_eq_one_of_eigenspace_neg_one_eq_bot hB hQ hso hsss hEm1
  obtain ⟨hZ𝔤, hXZ⟩ := mem_lieCentralizer.mp hZ
  have hZsk := (h𝔤 Z).mp hZ𝔤
  have hZss : (e Z).IsSemisimple := isSS_iff_isSemisimple.mp (isSS_algHom e.toAlgHom hs)
  have hcZ : Commute (e Z) s := (hcomm (e Z)).mpr (by
    rw [commute_iff_eq, ← map_mul, ← map_mul, hXZ])
  have hcl := jointClauses_of_charZero hQ hso hsss hZsk hZss hcZ hdet
  set C := soCent Q s ⊓ soCent Q (e Z)
  set 𝔩 := lieCentralizer (lieCentralizer 𝔤 X) Z
  have hmem := mem_lieCentralizer_lieCentralizer_iff_soCent e h𝔤 (Z := Z) hcomm
  have hmap : 𝔩.toSubmodule.map e.toLinearEquiv.toLinearMap = C := by
    ext M
    rw [Submodule.mem_map_equiv, LieSubalgebra.mem_toSubmodule, hmem]
    simp [C]
  have hfr : finrank F ↥𝔩 = finrank F ↥C := by
    rw [← hmap, LinearEquiv.finrank_map_eq]
    rfl
  unfold JointClauses at hcl
  obtain ⟨l, ab, nil, -⟩ := hcl
  rw [hfr]
  refine ⟨l, ⟨fun he => ?_, fun h => ab.2 fun M₁ h₁ M₂ h₂ => ?_⟩, fun he N hN hn => ?_⟩
  · rw [isLieAbelian_iff_forall_commute]
    intro M₁ h₁ M₂ h₂
    have h := ab.1 he _ ((hmem M₁).mp h₁) _ ((hmem M₂).mp h₂)
    rw [commute_iff_eq, ← map_mul, ← map_mul] at h
    exact e.injective h
  · rw [isLieAbelian_iff_forall_commute] at h
    have h₁' : e.symm M₁ ∈ 𝔩 := (hmem _).mpr (by rwa [AlgEquiv.apply_symm_apply])
    have h₂' : e.symm M₂ ∈ 𝔩 := (hmem _).mpr (by rwa [AlgEquiv.apply_symm_apply])
    have := congrArg e (h _ h₁' _ h₂')
    exact (commute_iff_eq _ _).mpr (by simpa using this)
  · have h0 := nil he _ ((hmem N).mp hN) (hn.map e)
    exact e.injective (by rw [h0, map_zero])

variable [TopologicalSpace A] [IsModuleTopology F A]

/-- **The regular semisimple set of `𝔤_X` is open**, for `𝔤 ≅ so(Q)` (`Q` nondegenerate) and
`X ∈ 𝔤` semisimple.  Near a regular semisimple `Z₀`,
`dim ker (ad Z)^D ≤ dim ker (ad Z₀)^D = dim 𝔤_{X,Z₀} = ⌊dim U/2⌋` (semicontinuity). For a Jordan
decomposition `Z = s + n` (`exists_jordan_algebra`; `s` is skew,
`LinearMap.IsSkewAdjoint.of_isSemisimple_of_add`), `𝔤_{X,s} ⊆ ker (ad Z)^D`, so
`dim 𝔤_{X,s} = ⌊dim U/2⌋` (`lieCentralizer_clauses_of_skew`): then `𝔤_{X,s}` is abelian and its
nilpotent element `n` is `0`, so `Z = s` is regular semisimple.  (As
`isOpen_setOf_isRegularSS_lieCentralizer`.) -/
theorem isOpen_setOf_isRegularSS_lieCentralizer_of_skew {Q : QuadraticForm F U} (hQ : IsNondeg Q)
    (e : A ≃ₐ[F] Module.End F U) {𝔤 : LieSubalgebra F A}
    (h𝔤 : ∀ Y, Y ∈ 𝔤 ↔ (bform Q).IsSkewAdjoint (e Y)) {X : A} (hX : X ∈ 𝔤) (hssX : IsSS F X) :
    IsOpen {Z : ↥(lieCentralizer 𝔤 X) | IsRegularSS (lieCentralizer 𝔤 X) (Z : A)} := by
  set 𝔩 := lieCentralizer 𝔤 X
  set D := finrank F A
  have : IsTopologicalRing A := isTopologicalRing_of_moduleTopology F A
  by_cases hA : Subsingleton A
  · have : Subsingleton ↥𝔩 := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    exact isOpen_discrete _
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
  let ad : A → Module.End F A := fun Y => LieAlgebra.ad F A Y
  let f : ↥𝔩 → (↥𝔩.toSubmodule →ₗ[F] A) := fun Z => (ad (Z : A) ^ D) ∘ₗ 𝔩.toSubmodule.subtype
  have hc : ∀ (k : ℕ) (w : A), Continuous fun Y : A => (ad Y ^ k) w := by
    intro k
    induction k with
    | zero => intro w; exact continuous_const
    | succ k ih =>
      intro w
      simp only [pow_succ', mul_apply_eq_comp, ad, LieAlgebra.ad_apply, Ring.lie_def]
      exact (continuous_id.mul (ih w)).sub ((ih w).mul continuous_id)
  have hf : ∀ v, Continuous fun Z : ↥𝔩 => f Z v := fun v => (hc D v).comp continuous_subtypeVal
  have hker : ∀ Z : ↥𝔩, finrank F (LinearMap.ker (f Z)) =
      finrank F ↥(𝔩.toSubmodule ⊓ LinearMap.ker (ad (Z : A) ^ D)) := by
    intro Z
    rw [← Submodule.finrank_map_subtype_eq 𝔩.toSubmodule, LinearMap.ker_comp,
      Submodule.map_comap_subtype]
  have hD : 0 < D := Module.finrank_pos
  have hlie : ∀ Y, finrank F (lieCentralizer 𝔩 Y) =
      finrank F ↥(𝔩.toSubmodule ⊓ LinearMap.ker (ad Y)) := fun Y => by
    rw [← lieCentralizer_toSubmodule_eq]; rfl
  rw [isOpen_iff_mem_nhds]
  intro Z₀ hZ₀
  obtain ⟨hss₀, hab₀⟩ := hZ₀
  have hcl₀ := lieCentralizer_clauses_of_skew hQ e h𝔤 hX hssX Z₀.property hss₀
  have h₀ : finrank F (LinearMap.ker (f Z₀)) = finrank F U / 2 := by
    rw [hker, ker_pow_eq_ker_of_isSemisimple
      (LieAlgebra.ad_isSemisimple_of_isSemisimple_mulLeft hss₀) hD, ← hlie]
    exact hcl₀.2.1.mpr hab₀
  filter_upwards [eventually_finrank_ker_le f hf Z₀] with Z hZ
  rw [h₀] at hZ
  -- a skew Jordan decomposition `Z = s + n` in `A`
  obtain ⟨hZ𝔤, hXZ⟩ := mem_lieCentralizer.mp Z.property
  have hZskew : (bform Q).IsSkewAdjoint (e Z) := (h𝔤 _).mp hZ𝔤
  obtain ⟨s, hs, n, hn, hss, hnil, hZsn⟩ := exists_jordan_algebra (F := F) (Z : A)
  have hns : Commute n s := Algebra.commute_of_mem_adjoin_singleton_of_commute hs
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hn (Commute.refl _)).symm
  have hss' : (e s).IsSemisimple := isSS_iff_isSemisimple.mp (isSS_algHom e.toAlgHom hss)
  have hsskew : (bform Q).IsSkewAdjoint (e s) :=
    LinearMap.IsSkewAdjoint.of_isSemisimple_of_add hQ.2 (hns.map e) (hnil.map e) hss'
      (by rw [← map_add, add_comm, ← hZsn]; exact hZskew)
  have hsZ : Commute (Z : A) s :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hs (Commute.refl _)
  have hsX : Commute X s := Algebra.commute_of_mem_adjoin_singleton_of_commute hs
    ((commute_iff_eq _ _).mpr hXZ.symm).symm
  have hsL : s ∈ 𝔩 := mem_lieCentralizer.mpr ⟨(h𝔤 s).mpr hsskew, hsX.eq⟩
  have hnL : n ∈ 𝔩 := by
    have : n = (Z : A) - s := by rw [hZsn]; abel
    rw [this]; exact 𝔩.sub_mem Z.property hsL
  have hsn : Commute s n := hns.symm
  -- `𝔤_{X,s} ⊆ ker (ad Z)^D`
  have hle : finrank F (lieCentralizer 𝔩 s) ≤ finrank F U / 2 := by
    refine le_trans ?_ ((hker Z).symm.trans_le hZ)
    rw [hlie]
    refine Submodule.finrank_mono (inf_le_inf_left _ ?_)
    have had : ad (Z : A) = ad s + ad n := by simp only [ad, hZsn, map_add]
    rw [had]
    exact ker_le_ker_pow_add (LieAlgebra.commute_ad_of_commute hsn)
      (LieAlgebra.ad_nilpotent_of_nilpotent hnil)
  have hcl := lieCentralizer_clauses_of_skew hQ e h𝔤 hX hssX hsL hss
  have heq : finrank F (lieCentralizer 𝔩 s) = finrank F U / 2 := le_antisymm hle hcl.1
  have hn0 : n = 0 := hcl.2.2 heq n (mem_lieCentralizer.mpr ⟨hnL, hsn.eq⟩) hnil
  change IsRegularSS 𝔩 (Z : A)
  rw [hZsn, hn0, add_zero]
  exact ⟨hss, hcl.2.1.mp heq⟩

end Open

end GSpinGGP
