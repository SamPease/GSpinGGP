/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.RegularRestriction
import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous
import TauCeti.RepresentationTheory.Continuous.Unitary.WeakContainment.Basic

/-!
# Limits of sums of diagonal coefficients

`IsCoeffLimit σ θ` says that the function `θ` on `G` is a limit, uniformly on compact sets, of
finite sums of diagonal coefficients `⟪σ(g) w, w⟫`; `π` is weakly contained in `σ` if and only if
all its diagonal coefficients are of this kind.  Tau Ceti's `ContRepresentation.WeaklyContainedIn`
uses the complex conjugates `⟪w, σ(g) w⟫`; this file translates between the two:

* `weaklyContainedIn_iff_contRepresentation` for weak containment;
* `isCoeffLimit_iff_mem_closureOnCompacts` for `IsCoeffLimit`, from which its closure properties
  follow;
* `weaklyContainedIn_of_dense_span`: weak containment can be tested on vectors with dense span.
-/

open MeasureTheory ContRepresentation
open scoped InnerProductSpace

namespace GSpinGGP

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The action of a unitary representation is jointly continuous. -/
theorem UnitaryRep.continuous_rho_comp {X : Type*} [TopologicalSpace X] (σ : UnitaryRep G)
    {a : X → G} {v : X → σ.H} (ha : Continuous a) (hv : Continuous v) :
    Continuous fun x => σ.ρ (a x) (v x) :=
  (IsUnitary.continuous_apply_prod σ.isUnitary σ.strongCont).comp (ha.prodMk hv)

/-- `θ : G → ℂ` is a limit, uniformly on compact sets, of finite sums of diagonal coefficients of
`σ`.  So `π` is weakly contained in `σ` if and only if every diagonal coefficient of `π` is such a
limit (`weaklyContainedIn_iff_isCoeffLimit`). -/
def IsCoeffLimit (σ : UnitaryRep G) (θ : G → ℂ) : Prop :=
  ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (w : Fin n → σ.H), ∀ g ∈ K, ‖θ g - ∑ i, ⟪σ.ρ g (w i), w i⟫_ℂ‖ < ε

theorem weaklyContainedIn_iff_isCoeffLimit {π σ : UnitaryRep G} :
    WeaklyContainedIn π σ ↔ ∀ v : π.H, IsCoeffLimit σ fun g => ⟪π.ρ g v, v⟫_ℂ := Iff.rfl

variable {π σ : UnitaryRep G} {θ : G → ℂ}

/-- `IsCoeffLimit` is membership in Tau Ceti's closure on compact sets of the sums of
coefficients. -/
theorem isCoeffLimit_iff_mem_closureOnCompacts : IsCoeffLimit σ θ ↔ star θ ∈
    (diagonalCoeffSums fun _ : Unit => σ.toContRepresentation).closureOnCompacts := by
  have key : ∀ (n : ℕ) (w : Fin n → σ.H) (g : G), ‖θ g - ∑ i, ⟪σ.ρ g (w i), w i⟫_ℂ‖ =
      dist (star θ g) (∑ i, ⟪w i, σ.toContRepresentation g (w i)⟫_ℂ) := fun n w g => by
    rw [← RCLike.norm_conj, map_sub, map_sum, dist_eq_norm]
    simp only [inner_conj_symm]
    rfl
  rw [AddSubmonoid.mem_closureOnCompacts, TauCeti.mem_closureOnCompacts_iff]
  refine forall₄_congr fun K _ ε _ => ⟨fun ⟨n, w, h⟩ => ⟨_, mem_diagonalCoeffSums_iff.2
    ⟨n, fun i => ⟨(), w i⟩, fun _ => rfl⟩, fun g hg => (key n w g).symm.trans_lt (h g hg)⟩, ?_⟩
  rintro ⟨ψ, hψ, h⟩
  obtain ⟨n, w, hw⟩ := mem_diagonalCoeffSums_iff.1 hψ
  exact ⟨n, fun i => (w i).2, fun g hg => (key n _ g).trans_lt (by simpa only [← hw] using h g hg)⟩

/-- `WeaklyContainedIn` is Tau Ceti's `ContRepresentation.WeaklyContainedIn` (the coefficients
there are the complex conjugates `⟪v, π g v⟫`). -/
theorem weaklyContainedIn_iff_contRepresentation :
    WeaklyContainedIn π σ ↔
      π.toContRepresentation.WeaklyContainedIn σ.toContRepresentation := by
  rw [ContRepresentation.weaklyContainedIn_iff]
  refine forall₅_congr fun v K _ ε _ => exists₂_congr fun n w => forall₂_congr fun g _ => ?_
  rw [← RCLike.norm_conj, map_sub, map_sum]
  simp only [inner_conj_symm]
  rfl

/-- Weak containment can be tested on a set of vectors with dense span
(`ContRepresentation.weaklyContainedIn_of_dense_span`). -/
theorem weaklyContainedIn_of_dense_span [IsTopologicalGroup G] {S : Set π.H}
    (hS : Dense (Submodule.span ℂ S : Set π.H))
    (h : ∀ v ∈ S, IsCoeffLimit σ fun g => ⟪π.ρ g v, v⟫_ℂ) : WeaklyContainedIn π σ := by
  refine weaklyContainedIn_iff_contRepresentation.2 <|
    ContRepresentation.weaklyContainedIn_of_dense_span π.isUnitary σ.isUnitary (S := S)
      (hS.mono <| Submodule.span_mono fun v hv => Set.mem_biUnion hv ⟨1, by simp⟩)
      fun v hv K hK ε hε => ?_
  obtain ⟨n, w, hw⟩ := h v hv K hK ε hε
  refine ⟨n, w, fun g hg => ?_⟩
  rw [← RCLike.norm_conj, map_sub, map_sum]
  simp only [inner_conj_symm]
  exact hw g hg

namespace IsCoeffLimit

theorem smul (h : IsCoeffLimit σ θ) {t : ℝ} (ht : 0 ≤ t) : IsCoeffLimit σ (t • θ) := by
  intro K hK ε hε
  obtain ⟨n, w, hw⟩ := h K hK (ε / (t + 1)) (by positivity)
  refine ⟨n, fun i => (√t : ℂ) • w i, fun g hg => ?_⟩
  simp only [inner_sqrt_smul σ ht, Pi.smul_apply, ← Finset.smul_sum, ← smul_sub, norm_smul,
    Real.norm_of_nonneg ht]
  calc t * _ ≤ t * (ε / (t + 1)) := by gcongr; exact (hw g hg).le
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

theorem sum {ι : Type*} (s : Finset ι) {θ : ι → G → ℂ} (h : ∀ i ∈ s, IsCoeffLimit σ (θ i)) :
    IsCoeffLimit σ (∑ i ∈ s, θ i) := by
  simp only [isCoeffLimit_iff_mem_closureOnCompacts] at *
  simpa only [star_sum] using sum_mem h

/-- Limits, uniform on compact sets, of such limits. -/
theorem of_forall_exists (h : ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ θ',
    IsCoeffLimit σ θ' ∧ ∀ g ∈ K, ‖θ g - θ' g‖ ≤ ε) : IsCoeffLimit σ θ := by
  simp only [isCoeffLimit_iff_mem_closureOnCompacts] at *
  rw [← AddSubmonoid.closureOnCompacts_closureOnCompacts, AddSubmonoid.mem_closureOnCompacts,
    TauCeti.mem_closureOnCompacts_iff]
  intro K hK ε hε
  obtain ⟨θ', h1, h2⟩ := h K hK _ (half_pos hε)
  exact ⟨_, h1, fun g hg => (dist_star_star _ _).trans_lt
    (((dist_eq_norm _ _).trans_le (h2 g hg)).trans_lt (half_lt_self hε))⟩

end IsCoeffLimit

/-- Diagonal coefficients of the regular representation are such limits. -/
theorem isCoeffLimit_regCoeff [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {f : G → ℂ} (hf : MemLp f 2 (Measure.haar : Measure G)) :
    IsCoeffLimit (leftRegular G) (regCoeff f) := fun _ _ ε hε =>
  ⟨1, fun _ => hf.toLp f, fun g _ => by
    rw [Fin.sum_univ_one, show ⟪(leftRegular G).ρ g (hf.toLp f), hf.toLp f⟫_ℂ = regCoeff f g from
      inner_leftRegular_toLp hf g, sub_self, norm_zero]
    exact hε⟩

end GSpinGGP
