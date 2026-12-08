/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups

/-!
# Conjugating a nilpotent orbit of a centralizer

For `x ∈ G(F)` and `g ∈ Γ_{x′} = {g ∈ G(F) | g x g⁻¹ = x′}`, Waldspurger (arXiv 0904.0314,
§2.3, p. 15) writes `O ↦ gO` for the map `Nil(𝔤_x) → Nil(𝔤_{x′})` induced by conjugation by `g`,
and notes that `Γ_{x′}` is a principal homogeneous space under `Z_G(x)(F)`.  As sets of elements,
`gO` does not depend on the choice of `g ∈ Γ_{x′}`: two choices differ by an element of the
centralizer `G_x(F)`, which preserves every orbit of `G_x(F)`.

## Main results

* `conjAd_image_nilOrbitSet`: conjugation by an element of `G` preserves the elements of a
  `G`-orbit in `Nil(𝔤)`.
* `conjAd_image_nilOrbitSet_eq_of_conj_eq`: for `g, g′ ∈ G` with `g x g⁻¹ = g′ x g′⁻¹` and
  `O ∈ Nil(𝔤_x)`, `g O g⁻¹ = g′ O g′⁻¹` as sets.
-/

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] {A : Type*} [Ring A] [Algebra F A]

/-- **Conjugation by `G` preserves the elements of a `G`-orbit** of nilpotent elements of `𝔤`,
when conjugation by `G` preserves `𝔤`. -/
theorem conjAd_image_nilOrbitSet {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) (O : NilOrbit G 𝔤) {h : Aˣ}
    (hh : h ∈ G) :
    conjAd F h '' (Subtype.val '' nilOrbitSet O) = Subtype.val '' nilOrbitSet O := by
  -- one inclusion, for any element of `G`
  have hsub : ∀ k ∈ G,
      conjAd F k '' (Subtype.val '' nilOrbitSet O) ⊆ Subtype.val '' nilOrbitSet O := by
    rintro k hk _ ⟨_, ⟨Y, ⟨hYn, hYO⟩, rfl⟩, rfl⟩
    have hmem : (k : A) * (Y : A) * (↑k⁻¹ : A) ∈ 𝔤 := hG k hk Y Y.property
    have hnil : IsNilpotent ((k : A) * (Y : A) * (↑k⁻¹ : A)) := by
      obtain ⟨n, hn⟩ := hYn
      refine ⟨n, ?_⟩
      have hc : ∀ m : ℕ, ((k : A) * (Y : A) * (↑k⁻¹ : A)) ^ m =
          (k : A) * (Y : A) ^ m * (↑k⁻¹ : A) := fun m => by
        simpa using ((conjAd F k).toRingHom.map_pow (Y : A) m).symm
      rw [hc, hn, mul_zero, zero_mul]
    refine ⟨⟨_, hmem⟩, ⟨hnil, ?_⟩, rfl⟩
    rw [← hYO]
    exact Quotient.sound ⟨k⁻¹, G.inv_mem hk, by simp [mul_assoc]⟩
  refine (hsub h hh).antisymm fun Y hY => ⟨conjAd F h⁻¹ Y, hsub h⁻¹ (G.inv_mem hh) ⟨Y, hY, rfl⟩,
    by simp [mul_assoc]⟩

/-- **`gO` does not depend on the choice of `g ∈ Γ_{x′}`** (Waldspurger, arXiv 0904.0314, §2.3,
p. 15): for `g, g′ ∈ G` with `g x g⁻¹ = g′ x g′⁻¹` and `O` a `G_x(F)`-orbit in `Nil(𝔤_x)`, the
conjugates `g O g⁻¹` and `g′ O g′⁻¹` are the same set (`g′⁻¹ g ∈ G_x(F)`,
`conjAd_image_nilOrbitSet`). -/
theorem conjAd_image_nilOrbitSet_eq_of_conj_eq {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) {x g g' : Aˣ} (hg : g ∈ G)
    (hg' : g' ∈ G) (hgg' : g * x * g⁻¹ = g' * x * g'⁻¹)
    (O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 (x : A))) :
    conjAd F g '' (Subtype.val '' nilOrbitSet O) =
      conjAd F g' '' (Subtype.val '' nilOrbitSet O) := by
  have hk : g'⁻¹ * g ∈ grpCentralizer G x := by
    refine ⟨G.mul_mem (G.inv_mem hg') hg, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    calc g'⁻¹ * g * x = g'⁻¹ * (g * x * g⁻¹) * g := by group
      _ = g'⁻¹ * (g' * x * g'⁻¹) * g := by rw [hgg']
      _ = x * (g'⁻¹ * g) := by group
  have hcomp : (conjAd F g : A → A) = conjAd F g' ∘ conjAd F (g'⁻¹ * g) := by
    ext Y
    simp [mul_assoc]
  rw [hcomp, Set.image_comp, conjAd_image_nilOrbitSet
    (fun k hk Y hY => conj_mem_lieCentralizer hG hk hY) O hk]

/-- **Conjugating an element of a centralizer**: if `Y ∈ 𝔤′_x` and `u Y u⁻¹ ∈ 𝔤`, then
`u Y u⁻¹ ∈ 𝔤_{u x u⁻¹}`. -/
theorem conjAd_mem_lieCentralizer {𝔤 𝔤' : LieSubalgebra F A} {u x : Aˣ} {Y : A}
    (hY : Y ∈ lieCentralizer 𝔤' (x : A)) (h : conjAd F u Y ∈ 𝔤) :
    conjAd F u Y ∈ lieCentralizer 𝔤 ((u * x * u⁻¹ : Aˣ) : A) := by
  refine mem_lieCentralizer.mpr ⟨h, ?_⟩
  have hx : ((u * x * u⁻¹ : Aˣ) : A) = conjAd F u (x : A) := by simp
  rw [hx, ← map_mul, ← map_mul, (mem_lieCentralizer.mp hY).2]

end GSpinGGP
