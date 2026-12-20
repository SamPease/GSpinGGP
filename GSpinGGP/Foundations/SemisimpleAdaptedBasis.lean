/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpin

/-!
# Adapted bases compatible with a semisimple endomorphism

For a finite decreasing filtration `Vf` of a finite-dimensional vector space, stable under a
semisimple injective endomorphism `A`, there is an adapted basis (as in `exists_adapted_basis`)
whose weight-`w` vectors span an `A`-stable complement of `Vf (w + 1)` in `Vf w`
(`exists_adapted_basis_of_isSemisimple`).
-/

noncomputable section

open Module

namespace GSpinGGP

section AdaptedBasis

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **An adapted basis compatible with a semisimple endomorphism**: for a finite filtration `Vf`
stable under a semisimple injective `A`, there is an adapted basis (as in `exists_adapted_basis`)
such that the span `S_w` of the basis vectors of each weight `w` satisfies `A v ∈ S_w ↔ v ∈ S_w`.
`S_w` is an `A`-stable complement of `Vf (w + 1)` in `Vf w`: take such complements
(`Module.End.isSemisimple_iff`) and replace each vector of an adapted basis by its component in
the complement of its weight. -/
theorem exists_adapted_basis_of_isSemisimple {Vf : ℤ → Submodule K V} (hanti : Antitone Vf)
    (N : ℕ) (htop : Vf (-N) = ⊤) (hbot : Vf N = ⊥) {A : V →ₗ[K] V}
    (hA : Module.End.IsSemisimple A)
    (hinj : Function.Injective A) (hAVf : ∀ w, ∀ v ∈ Vf w, A v ∈ Vf w) :
    ∃ (s : Set V) (b : Basis s K V) (wt : s → ℤ), (∀ i, b i ∈ Vf (wt i)) ∧
      (∀ i a, wt i < a → ∀ v ∈ Vf a, b.coord i v = 0) ∧
      ∀ w v, A v ∈ Submodule.span K (b '' {i | wt i = w}) ↔
        v ∈ Submodule.span K (b '' {i | wt i = w}) := by
  classical
  obtain ⟨s, e, wt, he, hcoord⟩ := exists_adapted_basis hanti N htop hbot
  have : Fintype s := FiniteDimensional.fintypeBasisIndex e
  -- `A`-stable complements `X w` of `Vf (w + 1)` in `Vf w`
  have hcompl : ∀ w, ∃ X : Submodule K V, (∀ v ∈ X, A v ∈ X) ∧ X ⊓ Vf (w + 1) = ⊥ ∧
      X ⊔ Vf (w + 1) = Vf w := by
    intro w
    obtain ⟨q, hq, hqc⟩ := Module.End.isSemisimple_iff.1 hA (Vf (w + 1))
      ((Module.End.mem_invtSubmodule A).2 fun v hv => hAVf _ v hv)
    have hle : Vf (w + 1) ≤ Vf w := hanti (by omega)
    refine ⟨q ⊓ Vf w, fun v hv => ⟨(Module.End.mem_invtSubmodule A).1 hq hv.1, hAVf w v hv.2⟩,
      eq_bot_iff.2 fun v hv => ?_, le_antisymm (sup_le inf_le_right hle) fun v hv => ?_⟩
    · exact (Submodule.disjoint_def.1 hqc.disjoint) v hv.2 hv.1.1
    · obtain ⟨a, c, ha, hc, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hqc.codisjoint v
      have hcw : c ∈ Vf w := by
        have := sub_mem hv (hle ha)
        rwa [add_sub_cancel_left] at this
      exact add_mem (Submodule.mem_sup_right ha) (Submodule.mem_sup_left ⟨hc, hcw⟩)
  choose X hXA hXinf hXsup using hcompl
  have hXle : ∀ w, X w ≤ Vf w := fun w => (hXsup w).symm ▸ le_sup_left
  -- the components `y i ∈ X (wt i)` of the `e i`
  have hdec : ∀ i, ∃ y ∈ X (wt i), e i - y ∈ Vf (wt i + 1) := fun i => by
    have : e i ∈ X (wt i) ⊔ Vf (wt i + 1) := (hXsup _).symm ▸ he i
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 this
    exact ⟨y, hy, by rw [← hyz, add_sub_cancel_left]; exact hz⟩
  choose y hyX hyr using hdec
  -- `Vf a` is spanned by the `y i` of weight `≥ a`
  have hspan_e : ∀ a, Vf a ≤ Submodule.span K (e '' {i | a ≤ wt i}) := fun a v hv =>
    e.mem_span_image.2 fun i hi => by
      by_contra h
      refine Finsupp.mem_support_iff.1 hi ?_
      rw [← Basis.coord_apply]
      exact hcoord i a (by simpa using h) v hv
  have hspan : ∀ a, Vf a ≤ Submodule.span K (y '' {i | a ≤ wt i}) := by
    have key : ∀ n : ℕ, ∀ a : ℤ, (N : ℤ) - n ≤ a →
        Vf a ≤ Submodule.span K (y '' {i | a ≤ wt i}) := by
      intro n
      induction n with
      | zero =>
        intro a ha
        have : Vf a = ⊥ := eq_bot_iff.2 (hbot ▸ hanti (by push_cast at ha; omega))
        rw [this]
        exact bot_le
      | succ n ih =>
        intro a ha
        by_cases han : (N : ℤ) - n ≤ a
        · exact ih a han
        refine (hspan_e a).trans (Submodule.span_le.2 ?_)
        rintro _ ⟨i, hi, rfl⟩
        have hi : a ≤ wt i := hi
        have h1 : y i ∈ Submodule.span K (y '' {i | a ≤ wt i}) :=
          Submodule.subset_span ⟨i, hi, rfl⟩
        have h2 : e i - y i ∈ Submodule.span K (y '' {i | a ≤ wt i}) :=
          Submodule.span_mono (Set.image_mono (show {j | a + 1 ≤ wt j} ⊆ {j | a ≤ wt j} from
              fun j (hj : a + 1 ≤ wt j) => (by omega : a ≤ wt j)))
            (ih (a + 1) (by push_cast at ha ⊢; omega) (hanti (by omega) (hyr i)))
        simpa using add_mem h2 h1
    intro a
    by_cases ha : (-N : ℤ) ≤ a
    · exact key (2 * N) a (by push_cast; omega)
    · intro v hv
      have := key (2 * N) (-N) (by push_cast; omega) (show v ∈ Vf (-N) by rw [htop]; trivial)
      exact Submodule.span_mono (Set.image_mono (show {j | (-N : ℤ) ≤ wt j} ⊆ {j | a ≤ wt j} from
        fun j (hj : (-N : ℤ) ≤ wt j) => (by omega : a ≤ wt j))) this
  have htop' : ⊤ ≤ Submodule.span K (Set.range y) := fun v _ =>
    Submodule.span_mono (Set.image_subset_range _ _)
      (hspan (-N) (show v ∈ Vf (-N) by rw [htop]; trivial))
  let b := basisOfTopLeSpanOfCardEqFinrank y htop' (finrank_eq_card_basis e).symm
  have hb : ∀ i, b i = y i := fun i => by
    simp [b, coe_basisOfTopLeSpanOfCardEqFinrank]
  have hbimg : ∀ S : Set s, b '' S = y '' S := fun S => Set.image_congr fun i _ => hb i
  -- the weight spans are the complements
  have hSle : ∀ w, Submodule.span K (b '' {i | wt i = w}) ≤ X w := fun w =>
    Submodule.span_le.2 (by
      rintro _ ⟨i, hi, rfl⟩
      rw [hb]
      exact (show wt i = w from hi) ▸ hyX i)
  have hSX : ∀ w, Submodule.span K (b '' {i | wt i = w}) = X w := by
    intro w
    refine le_antisymm (hSle w) fun v hv => ?_
    have hv' := hspan w (hXle w hv)
    rw [← hbimg, show {i | w ≤ wt i} = {i | wt i = w} ∪ {i | w + 1 ≤ wt i} by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega, Set.image_union,
      Submodule.span_union] at hv'
    obtain ⟨u, hu, r, hr, rfl⟩ := Submodule.mem_sup.1 hv'
    have hr' : r ∈ Vf (w + 1) := Submodule.span_le.2 (by
      rintro _ ⟨i, hi, rfl⟩
      rw [hb]
      exact hanti (show w + 1 ≤ wt i from hi) (hXle _ (hyX i))) hr
    have hrX : r ∈ X w := by
      have := sub_mem hv (hSle w hu)
      rwa [add_sub_cancel_left] at this
    have hr0 : r = 0 := by
      have : r ∈ X w ⊓ Vf (w + 1) := ⟨hrX, hr'⟩
      rwa [hXinf, Submodule.mem_bot] at this
    rw [hr0, add_zero]
    exact hu
  refine ⟨s, b, wt, fun i => by rw [hb]; exact hXle _ (hyX i), fun i a ha v hv => ?_,
    fun w v => ?_⟩
  · have hv' : v ∈ Submodule.span K (b '' {i | a ≤ wt i}) := by rw [hbimg]; exact hspan a hv
    rw [b.mem_span_image] at hv'
    rw [Basis.coord_apply]
    by_contra h
    exact absurd (hv' (Finsupp.mem_support_iff.2 h)) (by simp only [Set.mem_ofPred_eq]; omega)
  · rw [hSX]
    refine ⟨fun h => ?_, hXA w v⟩
    -- `A` maps `X w` onto itself
    have hsurj : Function.Surjective ((A.restrict (hXA w)) : X w →ₗ[K] X w) :=
      LinearMap.injective_iff_surjective.1 fun u u' huu' =>
        Subtype.ext (hinj (congrArg Subtype.val huu'))
    obtain ⟨u, hu⟩ := hsurj ⟨A v, h⟩
    have : (u : V) = v := hinj (congrArg Subtype.val hu)
    exact this ▸ u.property

end AdaptedBasis

end GSpinGGP
