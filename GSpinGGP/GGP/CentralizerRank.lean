/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LieRank
import GSpinGGP.GGP.Descent

/-!
# Centralizers in `so_Cliff(V)_X` along `V = ker X ⊥ (ker X)^⊥`

For `X ∈ so_Cliff(V)` with `A = ker (ad X)` and `V = A ⊥ A^⊥`, and `Z ∈ so_Cliff(V)_X`:

* `finrank_lieCentralizer_lieCentralizer_soSub_eq_add`:
  `dim so_Cliff(V)_{X,Z} = dim so(A)_{Z|A} + dim (so(V)_{ad X} ⊓ so(V)_{ad Z} ⊓ killSub A)`.
* `soCent_inf_killSub_le_soCent`: if the *kill part* `so(V)_{ad X} ⊓ killSub A` is abelian, it
  commutes with every element of `so(V)_{ad X}`.
* `le_finrank_lieCentralizer_soSub`, `exists_finrank_lieCentralizer_soSub_le`: hence, when the
  kill part is abelian, the minimum of `dim so_Cliff(V)_{X,Z}` over `Z ∈ so_Cliff(V)_X` is
  `⌊dim A/2⌋ + dim (so(V)_{ad X} ⊓ killSub A)`; it is attained by a lift of `M ⊕ 0` with `M` a
  skew endomorphism of `A` of minimal centralizer (`exists_skew_finrank_soCent_le`).
* `le_finrank_lieCentralizer_soSub_zero`, `exists_finrank_lieCentralizer_soSub_zero_le`: the case
  `X = 0`, `min_Z dim so_Cliff(V)_Z = ⌊dim V/2⌋`.
-/

noncomputable section

open Module LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {K : Type*} [Field K] [CharZero K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [CharZero K] in
/-- **`so_Cliff(V)_{X,Z} = so(A)_{Z|A} ⊕ (the part killing A)`** for `X ∈ so_Cliff(V)`,
`A = ker (ad X)` with `V = A ⊥ A^⊥`, and `Z ∈ so_Cliff(V)_X` (`finrank_soCent_inf_eq` for the
isometry `1 + ad X`, whose fixed space is `A`). -/
theorem finrank_lieCentralizer_lieCentralizer_soSub_eq_add {Q : QuadraticForm K V}
    (hQ : IsNondeg Q) {Xc Z : CliffordAlgebra Q} (hXc : Xc ∈ soSub Q)
    (hZ : Z ∈ lieCentralizer (soSub Q) Xc)
    (hc : IsCompl (ker (adV Q Xc)) ((bform Q).orthogonal (ker (adV Q Xc))))
    (hZA : ∀ a ∈ ker (adV Q Xc), adV Q Z a ∈ ker (adV Q Xc)) :
    finrank K ↥(lieCentralizer (lieCentralizer (soSub Q) Xc) Z) =
      finrank K ↥(soCent (Q.comp (ker (adV Q Xc)).subtype) ((adV Q Z).restrict hZA)) +
      finrank K ↥(soCent Q (adV Q Xc) ⊓ soCent Q (adV Q Z) ⊓ killSub (ker (adV Q Xc))) := by
  set A := ker (adV Q Xc)
  set B := (bform Q).orthogonal A
  set E := adV Q Xc
  have hE := bform_adV (Q := Q) hXc.1
  have hEA : Set.MapsTo E A A := fun a ha => by
    simp only [SetLike.mem_coe, A, E, LinearMap.mem_ker] at ha ⊢; rw [ha, map_zero]
  have hEB := mapsTo_orthogonal_of_skew hE hEA
  have hAg : ∀ v, v ∈ A ↔ (1 + E) v = v := fun v => by
    simp [A, E, LinearMap.mem_ker]
  have hgB : ∀ b ∈ B, (1 + E) b ∈ B := fun b hb => by
    rw [LinearMap.add_apply, one_apply_eq_self]; exact add_mem hb (hEB hb)
  obtain ⟨hZs, hZX⟩ := mem_lieCentralizer.mp hZ
  have hZE : adV Q Z * E = E * adV Q Z := adV_commute_of_commute hZs.1 hXc.1 hZX
  have hZg : adV Q Z * (1 + E) = (1 + E) * adV Q Z := by
    rw [mul_add, add_mul, mul_one, one_mul, hZE]
  rw [finrank_lieCentralizer_lieCentralizer_soSub hQ hXc hZs, ← soCent_one_add Q E,
    finrank_soCent_inf_eq hc hAg hgB (bform_adV hZs.1) hZg]

omit [CharZero K] [FiniteDimensional K V] in
/-- **An abelian kill part commutes with `so(V)_E`**: for `E` skew with `V = ker E ⊥ (ker E)^⊥`,
if `so(V)_E ⊓ killSub (ker E)` is abelian then it centralizes every `N ∈ so(V)_E` (`N` agrees on
`(ker E)^⊥` with `0 ⊕ N|_{(ker E)^⊥}`, which lies in the kill part). -/
theorem soCent_inf_killSub_le_soCent {Q : QuadraticForm K V} {E N : Module.End K V}
    (hE : ∀ u w, bform Q (E u) w = -bform Q u (E w))
    (hc : IsCompl (ker E) ((bform Q).orthogonal (ker E))) (hN : N ∈ soCent Q E)
    (hab : ∀ M ∈ soCent Q E ⊓ killSub (ker E), ∀ M' ∈ soCent Q E ⊓ killSub (ker E),
      M * M' = M' * M) :
    soCent Q E ⊓ killSub (ker E) ≤ soCent Q N := by
  set A := ker E
  set B := (bform Q).orthogonal A
  obtain ⟨hNs, hNE⟩ := mem_soCent.1 hN
  have horth : ∀ u ∈ A, ∀ w ∈ B, bform Q u w = 0 := fun u hu w hw => hw u hu
  obtain ⟨hEA, hEB, hNA⟩ := mapsTo_ker_of_skew hE hNE
  have hNB : Set.MapsTo N B B := mapsTo_orthogonal_of_skew hNs hNA
  have h0 : (0 : Module.End K A) ∈ soCent (Q.comp A.subtype) (E.restrict hEA) := zero_mem _
  set N' := sumEnd hc 0 (N.restrict hNB)
  have hN'K : N' ∈ soCent Q E ⊓ killSub A := by
    refine ⟨sumEnd_mem_soCent horth hc hEA hEB h0 (restrict_mem_soCent hEB hN hNB), fun a ha => ?_⟩
    have := sumEnd_left hc (0 : Module.End K A) (N.restrict hNB) ⟨a, ha⟩
    simpa using this
  have hN'B : ∀ b ∈ B, N' b = N b := fun b hb => by
    exact sumEnd_right hc (0 : Module.End K A) (N.restrict hNB) ⟨b, hb⟩
  rintro M ⟨hME, hMA⟩
  have hMs := (mem_soCent.1 hME).1
  have hMB : ∀ v, M v ∈ B := fun v a ha => by
    rw [bform_comm, hMs, show M a = 0 from hMA a ha, map_zero, neg_zero]
  have hcomm := hab M ⟨hME, hMA⟩ N' hN'K
  refine mem_soCent.2 ⟨hMs, LinearMap.ext fun v => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := v))
  have e1 : (M * N) (a + b) = (M * N') (a + b) := by
    simp only [mul_apply_eq_comp, map_add, hMA _ (hNA ha), hN'B b hb, zero_add]
    rw [show N' a = 0 from hN'K.2 a ha, hMA _ (zero_mem _), zero_add]
  have e2 : (N * M) (a + b) = (N' * M) (a + b) := by
    simp only [mul_apply_eq_comp]
    rw [hN'B _ (hMB _)]
  rw [e1, e2, hcomm]

/-- **Lower bound for `dim so_Cliff(V)_{X,Z}`** when the kill part is abelian:
`⌊dim A/2⌋ + dim (so(V)_{ad X} ⊓ killSub A) ≤ dim so_Cliff(V)_{X,Z}` for `Z ∈ so_Cliff(V)_X`,
`A = ker (ad X)` (`le_finrank_soCent` on `A`). -/
theorem le_finrank_lieCentralizer_soSub {Q : QuadraticForm K V} (hQ : IsNondeg Q)
    {Xc : CliffordAlgebra Q} (hXc : Xc ∈ soSub Q)
    (hc : IsCompl (ker (adV Q Xc)) ((bform Q).orthogonal (ker (adV Q Xc))))
    (hab : ∀ M ∈ soCent Q (adV Q Xc) ⊓ killSub (ker (adV Q Xc)),
      ∀ M' ∈ soCent Q (adV Q Xc) ⊓ killSub (ker (adV Q Xc)), M * M' = M' * M)
    {Z : CliffordAlgebra Q} (hZ : Z ∈ lieCentralizer (soSub Q) Xc) :
    finrank K ↥(ker (adV Q Xc)) / 2 +
        finrank K ↥(soCent Q (adV Q Xc) ⊓ killSub (ker (adV Q Xc))) ≤
      finrank K ↥(lieCentralizer (lieCentralizer (soSub Q) Xc) Z) := by
  obtain ⟨hZs, hZX⟩ := mem_lieCentralizer.mp hZ
  have hE := bform_adV (Q := Q) hXc.1
  have hZE : adV Q Z * adV Q Xc = adV Q Xc * adV Q Z := adV_commute_of_commute hZs.1 hXc.1 hZX
  have hZA := (mapsTo_ker_of_skew hE hZE).2.2
  rw [finrank_lieCentralizer_lieCentralizer_soSub_eq_add hQ hXc hZ hc hZA]
  have hle := soCent_inf_killSub_le_soCent hE hc (mem_soCent.2 ⟨bform_adV hZs.1, hZE⟩) hab
  have heq : soCent Q (adV Q Xc) ⊓ soCent Q (adV Q Z) ⊓ killSub (ker (adV Q Xc)) =
      soCent Q (adV Q Xc) ⊓ killSub (ker (adV Q Xc)) :=
    le_antisymm (inf_le_inf_right _ inf_le_left) fun M hM => ⟨⟨hM.1, hle hM⟩, hM.2⟩
  rw [heq]
  refine Nat.add_le_add_right (le_finrank_soCent (isNondeg_comp_subtype_of_isCompl hc)
    fun u w => ?_) _
  simp only [bform_comp_subtype]
  exact bform_adV hZs.1 _ _

/-- **The bound is attained**: some `Z ∈ so_Cliff(V)_X` has
`dim so_Cliff(V)_{X,Z} ≤ ⌊dim A/2⌋ + dim (so(V)_{ad X} ⊓ killSub A)`, `A = ker (ad X)`: lift
`M ⊕ 0` with `M ∈ so(A)` of minimal centralizer (`exists_skew_finrank_soCent_le`). -/
theorem exists_finrank_lieCentralizer_soSub_le {Q : QuadraticForm K V} (hQ : IsNondeg Q)
    {Xc : CliffordAlgebra Q} (hXc : Xc ∈ soSub Q)
    (hc : IsCompl (ker (adV Q Xc)) ((bform Q).orthogonal (ker (adV Q Xc)))) :
    ∃ Z ∈ lieCentralizer (soSub Q) Xc,
      finrank K ↥(lieCentralizer (lieCentralizer (soSub Q) Xc) Z) ≤
        finrank K ↥(ker (adV Q Xc)) / 2 +
          finrank K ↥(soCent Q (adV Q Xc) ⊓ killSub (ker (adV Q Xc))) := by
  set A := ker (adV Q Xc)
  set B := (bform Q).orthogonal A
  set E := adV Q Xc
  have hE := bform_adV (Q := Q) hXc.1
  have horth : ∀ u ∈ A, ∀ w ∈ B, bform Q u w = 0 := fun u hu w hw => hw u hu
  have hEA : Set.MapsTo E A A := fun a ha => by
    simp only [SetLike.mem_coe, A, E, LinearMap.mem_ker] at ha ⊢; rw [ha, map_zero]
  have hEB := mapsTo_orthogonal_of_skew hE hEA
  have hQA := isNondeg_comp_subtype_of_isCompl hc
  obtain ⟨M, hM, hMle⟩ := exists_skew_finrank_soCent_le _ (Q.comp A.subtype) rfl hQA
  have hM0 : M ∈ soCent (Q.comp A.subtype) (E.restrict hEA) := by
    have hr : E.restrict hEA = 0 := LinearMap.ext fun a => Subtype.ext a.2
    exact mem_soCent.2 ⟨(mem_soCent.1 hM).1, by rw [hr, mul_zero, zero_mul]⟩
  have h0 : (0 : Module.End K B) ∈ soCent (Q.comp B.subtype) (E.restrict hEB) := zero_mem _
  have hmem := sumEnd_mem_soCent horth hc hEA hEB hM0 h0
  obtain ⟨Z, hZs, hZ⟩ := exists_mem_soSub_adV_eq hQ _ (mem_soCent.1 hmem).1
  have hZ' : Z ∈ lieCentralizer (soSub Q) Xc := mem_lieCentralizer.mpr
    ⟨hZs, (commute_of_adV_commute hQ hZs.1 hXc.1 (by rw [hZ]; exact (mem_soCent.1 hmem).2)).symm⟩
  have hZA : ∀ a ∈ A, adV Q Z a ∈ A := fun a ha => by
    rw [hZ, show a = ((⟨a, ha⟩ : A) : V) from rfl, sumEnd_left]; exact (M ⟨a, ha⟩).2
  have hres : (adV Q Z).restrict hZA = M := by
    ext a
    simp only [LinearMap.coe_restrict_apply, hZ]
    exact sumEnd_left hc M 0 a
  refine ⟨Z, hZ', ?_⟩
  rw [finrank_lieCentralizer_lieCentralizer_soSub_eq_add hQ hXc hZ' hc hZA, hres]
  exact Nat.add_le_add hMle (Submodule.finrank_mono (inf_le_inf_right _ inf_le_left))

omit [CharZero K] [FiniteDimensional K V] in
/-- The facts used at `X = 0`: `ker (ad 0) = V`, `V = V ⊥ 0`, and the kill part is `0`. -/
private theorem soSub_zero_facts {Q : QuadraticForm K V} (hQ : IsNondeg Q) :
    IsCompl (ker (adV Q 0)) ((bform Q).orthogonal (ker (adV Q 0))) ∧
      soCent Q (adV Q 0) ⊓ killSub (ker (adV Q 0)) = ⊥ ∧ ker (adV Q 0) = ⊤ := by
  have hk : ker (adV Q 0) = ⊤ := by rw [map_zero]; exact LinearMap.ker_zero
  refine ⟨?_, ?_, hk⟩
  · rw [hk, LinearMap.BilinForm.orthogonal_top_eq_bot hQ]; exact isCompl_top_bot
  · rw [eq_bot_iff]
    rintro M ⟨-, hM⟩
    exact (Submodule.mem_bot K).2 (LinearMap.ext fun v => hM v (by rw [hk]; trivial))

/-- `⌊dim V/2⌋ ≤ dim so_Cliff(V)_Z` (`le_finrank_lieCentralizer_soSub` at `X = 0`). -/
theorem le_finrank_lieCentralizer_soSub_zero {Q : QuadraticForm K V} (hQ : IsNondeg Q)
    {Z : CliffordAlgebra Q} (hZ : Z ∈ lieCentralizer (soSub Q) 0) :
    finrank K V / 2 ≤ finrank K ↥(lieCentralizer (lieCentralizer (soSub Q) 0) Z) := by
  obtain ⟨hc, hK, hk⟩ := soSub_zero_facts hQ
  have h := le_finrank_lieCentralizer_soSub hQ (zero_mem _) hc (fun M hM M' _ => by
    rw [hK] at hM; rw [(Submodule.mem_bot K).1 hM, zero_mul, mul_zero]) hZ
  rwa [hK, finrank_bot, add_zero, hk, finrank_top] at h

/-- Some `Z ∈ so_Cliff(V)` has `dim so_Cliff(V)_Z ≤ ⌊dim V/2⌋`
(`exists_finrank_lieCentralizer_soSub_le` at `X = 0`). -/
theorem exists_finrank_lieCentralizer_soSub_zero_le {Q : QuadraticForm K V} (hQ : IsNondeg Q) :
    ∃ Z ∈ lieCentralizer (soSub Q) 0,
      finrank K ↥(lieCentralizer (lieCentralizer (soSub Q) 0) Z) ≤ finrank K V / 2 := by
  obtain ⟨hc, hK, hk⟩ := soSub_zero_facts hQ
  obtain ⟨Z, hZ, h⟩ := exists_finrank_lieCentralizer_soSub_le hQ (zero_mem _) hc
  rw [hK, finrank_bot, add_zero, hk, finrank_top] at h
  exact ⟨Z, hZ, h⟩

end GSpinGGP
