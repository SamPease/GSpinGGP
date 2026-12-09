/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.JointRankDescent
import GSpinGGP.GGP.LieRank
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

`exists_isRegularSS_of_skew`: `𝔤 ≅ so(Q)` contains a regular semisimple element.
-/

noncomputable section

open Module Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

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

omit [TopologicalSpace A] [IsModuleTopology F A] in
/-- **A regular semisimple element exists in `𝔤 ≅ so(Q)`**, for every nondegenerate quadratic
space `(U, Q)` over a local field of characteristic `0`:
`exists_isSemisimple_skew_finrank_soCent_le` gives a semisimple skew endomorphism `Z₀` with
`dim so(Q)_{Z₀} ≤ ⌊dim U / 2⌋`, and `lieCentralizer_clauses_of_skew` at `X = 0` gives equality and
an abelian centralizer. -/
theorem exists_isRegularSS_of_skew {Q : QuadraticForm F U} (hQ : IsNondeg Q)
    (e : A ≃ₐ[F] Module.End F U) {𝔤 : LieSubalgebra F A}
    (h𝔤 : ∀ Y, Y ∈ 𝔤 ↔ (bform Q).IsSkewAdjoint (e Y)) :
    ∃ Z ∈ 𝔤, IsRegularSS 𝔤 Z := by
  obtain ⟨Z₀, hZ₀so, hZ₀ss, hZ₀dim⟩ := exists_isSemisimple_skew_finrank_soCent_le _ Q rfl hQ
  set Z : A := e.symm Z₀
  have hZskew : (bform Q).IsSkewAdjoint Z₀ := by
    intro u w
    rw [Pi.neg_apply, map_neg]
    exact (mem_soCent.mp hZ₀so).1 u w
  have hZ : Z ∈ 𝔤 := (h𝔤 Z).mpr (by simpa [Z] using hZskew)
  have hZss : IsSS F Z := isSS_algHom e.symm.toAlgHom (isSS_iff_isSemisimple.mpr hZ₀ss)
  have h0 : lieCentralizer 𝔤 (0 : A) = 𝔤 := by
    ext Y
    simp
  have hcl := lieCentralizer_clauses_of_skew hQ e h𝔤 (zero_mem 𝔤) (isSS_zero F)
    (by rw [h0]; exact hZ) hZss
  have hmem : ∀ M : A, M ∈ lieCentralizer (lieCentralizer 𝔤 0) Z ↔ e M ∈ soCent Q Z₀ := fun M => by
    have hcomm : ∀ h : Module.End F U, Commute h (1 : Module.End F U) ↔ Commute h (e 0) :=
      fun h => by simp [Commute.one_right, Commute.zero_right]
    rw [mem_lieCentralizer_lieCentralizer_iff_soCent e h𝔤 hcomm M, Submodule.mem_inf,
      AlgEquiv.apply_symm_apply]
    exact and_iff_right_of_imp fun h =>
      mem_soCent.mpr ⟨(mem_soCent.mp h).1, by rw [mul_one, one_mul]⟩
  have hdim : finrank F ↥(lieCentralizer (lieCentralizer 𝔤 0) Z) = finrank F ↥(soCent Q Z₀) := by
    have hmap : (lieCentralizer (lieCentralizer 𝔤 0) Z).toSubmodule.map e.toLinearEquiv.toLinearMap
        = soCent Q Z₀ := by
      ext Y
      simp only [Submodule.mem_map, LieSubalgebra.mem_toSubmodule, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨M, hM, rfl⟩; exact (hmem M).mp hM
      · intro hY; exact ⟨e.symm Y, (hmem _).mpr (by simpa using hY), e.apply_symm_apply Y⟩
    change finrank F ↥(lieCentralizer (lieCentralizer 𝔤 0) Z).toSubmodule = finrank F ↥(soCent Q Z₀)
    rw [← LinearEquiv.finrank_map_eq e.toLinearEquiv
      (lieCentralizer (lieCentralizer 𝔤 0) Z).toSubmodule, hmap]
  have heq : finrank F ↥(lieCentralizer (lieCentralizer 𝔤 0) Z) = finrank F U / 2 :=
    le_antisymm (hdim ▸ hZ₀dim) hcl.1
  have hab : IsLieAbelian ↥(lieCentralizer 𝔤 Z) := by
    have := hcl.2.1.mp heq
    rwa [h0] at this
  exact ⟨Z, hZ, hZss, hab⟩

end Open

end GSpinGGP
