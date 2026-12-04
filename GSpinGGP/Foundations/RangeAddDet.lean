/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.Determinant

/-!
# The image and determinant of a sum of two endomorphisms that annihilate each other

For endomorphisms `A, B` of a finite-dimensional space with `A B = B A = 0` and
`ker A ∩ im A = ker B ∩ im B = 0`:

* `range_add_eq_sup_of_mul_eq_zero`: `im (A + B) = im A ⊕ im B`;
* `det_restrict_range_add_of_mul_eq_zero`:
  `det((A + B)|_{im (A+B)}) = det(A|_{im A}) det(B|_{im B})`.

Applied with `A = P(a) − 1`, `B = P(b) − 1` for two isometries moving complementary pieces
(`P(ab) − 1 = A + B + A B`), this gives the multiplicativity of `Δ` used in the descent of
`m_{geom,s}` (Thesis (6.5.9), (12.1.7)).
-/

noncomputable section

namespace GSpinGGP

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The determinant of a restriction depends only on the map and the subspace. -/
theorem det_restrict_congr {f f' : Module.End K V} {E E' : Submodule K V} (hf : f = f')
    (hE : E = E') (h : ∀ v ∈ E, f v ∈ E) (h' : ∀ v ∈ E', f' v ∈ E') :
    LinearMap.det (f.restrict h) = LinearMap.det (f'.restrict h') := by
  subst hf hE; rfl

/-- `B` vanishes on `im A` when `B A = 0`. -/
theorem apply_eq_zero_of_mem_range_of_mul_eq_zero {A B : Module.End K V} (hBA : B * A = 0)
    {v : V} (hv : v ∈ LinearMap.range A) : B v = 0 := by
  obtain ⟨w, rfl⟩ := hv
  rw [← mul_apply_eq_comp, hBA, LinearMap.zero_apply]

/-- `im A ∩ im B = 0` when `A` vanishes on `im B` and `ker A ∩ im A = 0`. -/
theorem range_inf_range_eq_bot_of_mul_eq_zero {A B : Module.End K V} (hAB : A * B = 0)
    (hA : LinearMap.ker A ⊓ LinearMap.range A = ⊥) :
    LinearMap.range A ⊓ LinearMap.range B = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hvA, hvB⟩
  rw [← hA]
  exact ⟨LinearMap.mem_ker.mpr (apply_eq_zero_of_mem_range_of_mul_eq_zero hAB hvB), hvA⟩

/-- `im A ⊆ A(im A)` when `ker A ∩ im A = 0` (finite dimension). -/
theorem exists_mem_range_apply_eq [FiniteDimensional K V] {A : Module.End K V}
    (hA : LinearMap.ker A ⊓ LinearMap.range A = ⊥) {v : V} (hv : v ∈ LinearMap.range A) :
    ∃ w ∈ LinearMap.range A, A w = v := by
  have hinj : Function.Injective (A.restrict (p := LinearMap.range A) (q := LinearMap.range A)
      (fun u _ => LinearMap.mem_range_self A u)) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    have h0 : A w = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hw)
    have : (w : V) ∈ LinearMap.ker A ⊓ LinearMap.range A := ⟨h0, w.2⟩
    rw [hA] at this
    exact (Submodule.mem_bot K).mpr (Subtype.ext ((Submodule.mem_bot K).mp this))
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨v, hv⟩
  exact ⟨w, w.2, congrArg Subtype.val hw⟩

/-- **`im (A + B) = im A ⊔ im B`** for `A B = B A = 0` and `ker ∩ im = 0` for both. -/
theorem range_add_eq_sup_of_mul_eq_zero [FiniteDimensional K V] {A B : Module.End K V}
    (hAB : A * B = 0) (hBA : B * A = 0) (hA : LinearMap.ker A ⊓ LinearMap.range A = ⊥)
    (hB : LinearMap.ker B ⊓ LinearMap.range B = ⊥) :
    LinearMap.range (A + B) = LinearMap.range A ⊔ LinearMap.range B := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    exact Submodule.add_mem_sup (LinearMap.mem_range_self A w) (LinearMap.mem_range_self B w)
  · refine sup_le ?_ ?_
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := exists_mem_range_apply_eq hA hv
      refine ⟨w, ?_⟩
      rw [LinearMap.add_apply, apply_eq_zero_of_mem_range_of_mul_eq_zero hBA hw, add_zero]
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := exists_mem_range_apply_eq hB hv
      refine ⟨w, ?_⟩
      rw [LinearMap.add_apply, apply_eq_zero_of_mem_range_of_mul_eq_zero hAB hw, zero_add]

/-- The restrictions of `A + B` and `A` to `im A` agree when `B A = 0`. -/
theorem det_restrict_add_eq_of_mul_eq_zero {A B : Module.End K V} (hBA : B * A = 0)
    (h₁ : ∀ v ∈ LinearMap.range A, (A + B) v ∈ LinearMap.range A) :
    LinearMap.det ((A + B).restrict h₁) =
      LinearMap.det (A.restrict (p := LinearMap.range A) (q := LinearMap.range A)
        (fun u _ => LinearMap.mem_range_self A u)) := by
  congr 1
  refine LinearMap.ext fun v => Subtype.ext ?_
  simp [apply_eq_zero_of_mem_range_of_mul_eq_zero hBA v.2]

/-- The restrictions of `A + B` and `B` to `im B` agree when `A B = 0`. -/
theorem det_restrict_add_eq_of_mul_eq_zero' {A B : Module.End K V} (hAB : A * B = 0)
    (h₁ : ∀ v ∈ LinearMap.range B, (A + B) v ∈ LinearMap.range B) :
    LinearMap.det ((A + B).restrict h₁) =
      LinearMap.det (B.restrict (p := LinearMap.range B) (q := LinearMap.range B)
        (fun u _ => LinearMap.mem_range_self B u)) := by
  congr 1
  refine LinearMap.ext fun v => Subtype.ext ?_
  simp [apply_eq_zero_of_mem_range_of_mul_eq_zero hAB v.2]

/-- **`det((A + B)|_{im (A+B)}) = det(A|_{im A}) · det(B|_{im B})`** for `A B = B A = 0` and
`ker ∩ im = 0` for both. -/
theorem det_restrict_range_add_of_mul_eq_zero [FiniteDimensional K V] {A B : Module.End K V}
    (hAB : A * B = 0) (hBA : B * A = 0) (hA : LinearMap.ker A ⊓ LinearMap.range A = ⊥)
    (hB : LinearMap.ker B ⊓ LinearMap.range B = ⊥) :
    LinearMap.det ((A + B).restrict (p := LinearMap.range (A + B)) (q := LinearMap.range (A + B))
        (fun u _ => LinearMap.mem_range_self (A + B) u)) =
      LinearMap.det (A.restrict (p := LinearMap.range A) (q := LinearMap.range A)
        (fun u _ => LinearMap.mem_range_self A u)) *
      LinearMap.det (B.restrict (p := LinearMap.range B) (q := LinearMap.range B)
        (fun u _ => LinearMap.mem_range_self B u)) := by
  set S : Submodule K V := LinearMap.range A ⊔ LinearMap.range B with hSdef
  have hS : LinearMap.range (A + B) = S := range_add_eq_sup_of_mul_eq_zero hAB hBA hA hB
  have hSm : ∀ v ∈ S, (A + B) v ∈ S := fun v _ => hS ▸ LinearMap.mem_range_self (A + B) v
  rw [det_restrict_congr rfl hS _ hSm]
  set M := (A + B).restrict hSm
  set P : Submodule K S := (LinearMap.range A).comap S.subtype
  set R : Submodule K S := (LinearMap.range B).comap S.subtype
  have hAS : LinearMap.range A ≤ S := le_sup_left
  have hBS : LinearMap.range B ≤ S := le_sup_right
  have hPmap : P.map S.subtype = LinearMap.range A := by
    rw [Submodule.map_comap_subtype]; exact inf_eq_right.mpr hAS
  have hRmap : R.map S.subtype = LinearMap.range B := by
    rw [Submodule.map_comap_subtype]; exact inf_eq_right.mpr hBS
  have hcompl : IsCompl P R := by
    constructor
    · rw [Submodule.disjoint_def]
      intro w hwP hwR
      have : (w : V) ∈ LinearMap.range A ⊓ LinearMap.range B := ⟨hwP, hwR⟩
      rw [range_inf_range_eq_bot_of_mul_eq_zero hAB hA] at this
      exact Subtype.ext ((Submodule.mem_bot K).mp this)
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨w, hw⟩ -
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
      have : (⟨a + b, hw⟩ : S) = ⟨a, hAS ha⟩ + ⟨b, hBS hb⟩ := rfl
      rw [this]
      exact Submodule.add_mem_sup (show (⟨a, hAS ha⟩ : S) ∈ P from ha)
        (show (⟨b, hBS hb⟩ : S) ∈ R from hb)
  have hPM : ∀ v ∈ P, M v ∈ P := fun v hv => by
    show A v + B v ∈ LinearMap.range A
    rw [apply_eq_zero_of_mem_range_of_mul_eq_zero hBA (show (v : V) ∈ _ from hv), add_zero]
    exact LinearMap.mem_range_self A _
  have hRM : ∀ v ∈ R, M v ∈ R := fun v hv => by
    show A v + B v ∈ LinearMap.range B
    rw [apply_eq_zero_of_mem_range_of_mul_eq_zero hAB (show (v : V) ∈ _ from hv), zero_add]
    exact LinearMap.mem_range_self B _
  rw [det_eq_det_restrict_mul_det_restrict hcompl hPM hRM]
  have hA' : ∀ v ∈ P.map S.subtype, (A + B) v ∈ P.map S.subtype := fun v hv => by
    rw [hPmap] at hv ⊢
    rw [LinearMap.add_apply, apply_eq_zero_of_mem_range_of_mul_eq_zero hBA hv, add_zero]
    exact LinearMap.mem_range_self A _
  have hB' : ∀ v ∈ R.map S.subtype, (A + B) v ∈ R.map S.subtype := fun v hv => by
    rw [hRmap] at hv ⊢
    rw [LinearMap.add_apply, apply_eq_zero_of_mem_range_of_mul_eq_zero hAB hv, zero_add]
    exact LinearMap.mem_range_self B _
  have hA'' : ∀ v ∈ LinearMap.range A, (A + B) v ∈ LinearMap.range A := hPmap ▸ hA'
  have hB'' : ∀ v ∈ LinearMap.range B, (A + B) v ∈ LinearMap.range B := hRmap ▸ hB'
  rw [det_restrict_restrict hSm hPM hA', det_restrict_restrict hSm hRM hB',
    det_restrict_congr rfl hPmap hA' hA'', det_restrict_congr rfl hRmap hB' hB'',
    det_restrict_add_eq_of_mul_eq_zero hBA hA'', det_restrict_add_eq_of_mul_eq_zero' hAB hB'']

end GSpinGGP
