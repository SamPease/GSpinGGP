/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Polynomial
import GSpinGGP.Foundations.Determinant
import TauCeti.Topology.Algebra.Algebra.Norm.Basic

/-!
# A Taylor argument at a root of a separable polynomial

Let `A` be a finite-dimensional algebra over a topological field `F`, with its module topology,
and let `p ∈ F[X]` with `p(s) = 0` and `p'(s)` a unit of `A`.  Then no element `s + h` with
`h ≠ 0` small and commuting with `s` is a root of `p` (`eventually_eq_zero_of_aeval_add_eq_zero`):
writing `p(s + h) − p(s) = D(h) h` with `D(h) = Σ_i a_i Σ_{j < i} (s + h)^j s^{i-1-j}`
(`Commute.geom_sum₂_mul`),
`D` is continuous and `D(0) = p'(s)`, so `D(h)` is invertible for `h` small.

The multiplicative form (`eventually_eq_one_of_aeval_mul_eq_zero`): for `s` a unit, `p(s u) = 0`
with `u` near `1` commuting with `s` forces `u = 1`.  The hypotheses hold when `p` is squarefree,
`F` has characteristic `0` and `p(s) = 0` (`isUnit_aeval_derivative_of_squarefree`), e.g. for the
minimal polynomial of a semisimple element.

This is the uniqueness step used to show that two semisimple elements of a `G`-domain
`(x exp ω)^{G(F)}` with the same minimal polynomial are conjugate (Beuzart-Plessis, Astérisque 418,
§11.1, closedness of `Γ(H) → Γ(G)`).  Two consequences on conjugation: a polynomial killing
`u X u⁻¹` kills `X` (`aeval_eq_zero_of_aeval_conj`), and a semisimple endomorphism with conjugates
arbitrarily close to `1` is `1` (`eq_one_of_isSemisimple_of_conj_near_one`).
-/

open Polynomial Topology Filter

set_option linter.unusedSectionVars false

namespace GSpinGGP

section Conj

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]

/-- A polynomial vanishing at a conjugate `u X u⁻¹` vanishes at `X`. -/
theorem aeval_eq_zero_of_aeval_conj (u : Aˣ) {X : A} {q : Polynomial K}
    (h : Polynomial.aeval ((u : A) * X * ((u⁻¹ : Aˣ) : A)) q = 0) :
    Polynomial.aeval X q = 0 := by
  let c : A ≃ₐ[K] A := MulSemiringAction.toAlgEquiv K A (ConjAct.toConjAct u)
  have e := Polynomial.aeval_algHom_apply c.toAlgHom X q
  have e' : c.toAlgHom X = (u : A) * X * ((u⁻¹ : Aˣ) : A) := rfl
  rw [e', h] at e
  exact c.injective (by rw [map_zero]; exact e.symm)

end Conj

section Taylor

variable {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]

/-- The divided difference `D(h) = Σ_i a_i Σ_{j < i} (s + h)^j s^{i-1-j}` of `p` at `s`, `s + h`. -/
noncomputable def divDiff (p : F[X]) (s h : A) : A :=
  p.sum fun n a => a • ∑ j ∈ Finset.range n, (s + h) ^ j * s ^ (n - 1 - j)

theorem divDiff_mul (p : F[X]) {s h : A} (hsh : Commute s h) :
    divDiff p s h * h = aeval (s + h) p - aeval s p := by
  have hc : Commute (s + h) s := (Commute.refl s).add_left hsh.symm
  have key : ∀ n : ℕ, (∑ j ∈ Finset.range n, (s + h) ^ j * s ^ (n - 1 - j)) * h =
      (s + h) ^ n - s ^ n := fun n => by
    have := hc.geom_sum₂_mul n
    rwa [add_sub_cancel_left] at this
  unfold divDiff Polynomial.sum
  rw [Finset.sum_mul]
  simp only [smul_mul_assoc, key, aeval_def, eval₂_eq_sum, Polynomial.sum,
    ← Finset.sum_sub_distrib, Algebra.algebraMap_eq_smul_one, ← smul_sub, one_mul]

theorem divDiff_zero (p : F[X]) (s : A) : divDiff p s 0 = aeval s (derivative p) := by
  rw [derivative_apply, Polynomial.sum, map_sum]
  unfold divDiff Polynomial.sum
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only
  have h : ∀ j ∈ Finset.range n, (s + 0) ^ j * s ^ (n - 1 - j) = s ^ (n - 1) := fun j hj => by
    rw [add_zero, ← pow_add]; congr 1; have := Finset.mem_range.1 hj; omega
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, map_mul, aeval_C, aeval_X_pow,
    Algebra.algebraMap_eq_smul_one, smul_one_mul, mul_smul, Nat.cast_smul_eq_nsmul]

variable [TopologicalSpace F] [IsTopologicalRing F] [TopologicalSpace A] [IsTopologicalRing A]
  [ContinuousSMul F A]

theorem continuous_divDiff (p : F[X]) (s : A) : Continuous (divDiff p s) := by
  unfold divDiff Polynomial.sum
  fun_prop

variable [Module.Finite F A] [IsModuleTopology F A]

/-- An element with nonzero norm is not a left zero divisor. -/
theorem eq_zero_of_mul_eq_zero_of_norm_ne_zero {x h : A} (hx : Algebra.norm F x ≠ 0)
    (hxh : x * h = 0) : h = 0 := by
  have hu : IsUnit (LinearMap.det (Algebra.lmul F A x)) := isUnit_iff_ne_zero.2 hx
  rw [← LinearMap.isUnit_iff_isUnit_det] at hu
  have hinj : Function.Injective (Algebra.lmul F A x) :=
    (Module.End.isUnit_iff _).1 hu |>.1
  exact hinj (by simpa using hxh)

variable [T1Space F]

/-- **Taylor at a simple root**: if `p(s) = 0` and `p'(s)` is a unit, then for `h` small commuting
with `s`, `p(s + h) = 0` forces `h = 0`. -/
theorem eventually_eq_zero_of_aeval_add_eq_zero (p : F[X]) {s : A} (hp : aeval s p = 0)
    (hp' : IsUnit (aeval s (derivative p))) :
    ∀ᶠ h in 𝓝 (0 : A), Commute s h → aeval (s + h) p = 0 → h = 0 := by
  have h0 : Algebra.norm F (divDiff p s 0) ≠ 0 := by
    rw [divDiff_zero]; exact (hp'.map (Algebra.norm F)).ne_zero
  have hev : ∀ᶠ h in 𝓝 (0 : A), Algebra.norm F (divDiff p s h) ≠ 0 :=
    ((TauCeti.continuous_algebraNorm F A).comp
      (continuous_divDiff p s)).continuousAt.eventually_ne h0
  filter_upwards [hev] with h hh hsh hroot
  refine eq_zero_of_mul_eq_zero_of_norm_ne_zero hh ?_
  rw [divDiff_mul p hsh, hroot, hp, sub_zero]

/-- **Taylor at a simple root, multiplicative form**: if `s` is a unit, `p(s) = 0` and `p'(s)` is a
unit, then for `u` near `1` commuting with `s`, `p(s u) = 0` forces `u = 1`. -/
theorem eventually_eq_one_of_aeval_mul_eq_zero (p : F[X]) {s : A} (hs : IsUnit s)
    (hp : aeval s p = 0) (hp' : IsUnit (aeval s (derivative p))) :
    ∀ᶠ u in 𝓝 (1 : A), Commute s u → aeval (s * u) p = 0 → u = 1 := by
  have ht : Tendsto (fun u : A => s * (u - 1)) (𝓝 1) (𝓝 0) := by
    have : Continuous fun u : A => s * (u - 1) := by fun_prop
    simpa using this.tendsto 1
  filter_upwards [ht.eventually (eventually_eq_zero_of_aeval_add_eq_zero p hp hp')] with u hu hsu
    hroot
  have hsh : Commute s (s * (u - 1)) :=
    (Commute.refl s).mul_right (hsu.sub_right (Commute.one_right s))
  have e : s + s * (u - 1) = s * u := by noncomm_ring
  have h0 := hu hsh (by rw [e]; exact hroot)
  obtain ⟨v, rfl⟩ := hs
  have : u - 1 = 0 := by
    have := congrArg (fun y => ((v⁻¹ : Aˣ) : A) * y) h0
    simpa [← mul_assoc] using this
  exact sub_eq_zero.1 this

end Taylor

section Squarefree

variable {F : Type*} [Field F] [CharZero F] {A : Type*} [Ring A] [Algebra F A]

/-- A squarefree polynomial over a field of characteristic `0` has `p'(s)` invertible at every
root `s` (`p` is separable, so `a p + b p' = 1`). -/
theorem isUnit_aeval_derivative_of_squarefree {p : F[X]} (hsq : Squarefree p) {s : A}
    (hp : aeval s p = 0) : IsUnit (aeval s (derivative p)) := by
  have hsep : p.Separable := (PerfectField.separable_iff_squarefree).2 hsq
  obtain ⟨a, b, hab⟩ := hsep
  have h1 : aeval s b * aeval s (derivative p) = 1 := by
    have := congrArg (aeval s) hab
    rwa [map_add, map_mul, map_mul, hp, mul_zero, zero_add, map_one] at this
  have h2 : aeval s (derivative p) * aeval s b = 1 := by
    rw [← map_mul, mul_comm, map_mul, h1]
  exact ⟨⟨_, _, h2, h1⟩, rfl⟩

end Squarefree

section Frequently

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [IsTopologicalRing F] [T1Space F]
variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A]
  [ContinuousSMul F A] [Module.Finite F A] [IsModuleTopology F A] [T2Space A]

/-- **Taylor at a limit of roots**: if `M` is a unit and `q` is squarefree, and there are `N`
arbitrarily close to `1`, commuting with `M`, with `q(M N) = 0`, then `q(M) = 0`, and every `N`
close enough to `1` commuting with `M` with `q(M N) = 0` is `1`. -/
theorem eventually_eq_one_of_frequently {q : F[X]} (hq : Squarefree q) {M : A} (hM : IsUnit M)
    (hfreq : ∃ᶠ N in 𝓝 (1 : A), Commute M N ∧ aeval (M * N) q = 0) :
    ∀ᶠ N in 𝓝 (1 : A), Commute M N → aeval (M * N) q = 0 → N = 1 := by
  have hc : Continuous fun N : A => aeval (M * N) q :=
    (Polynomial.continuous_aeval q).comp (continuous_const.mul continuous_id)
  have hcl : IsClosed {N : A | aeval (M * N) q = 0} := isClosed_eq hc continuous_const
  have h1 : (1 : A) ∈ closure {N : A | aeval (M * N) q = 0} :=
    mem_closure_iff_frequently.2 (hfreq.mono fun _ h => h.2)
  rw [hcl.closure_eq] at h1
  have hM0 : aeval M q = 0 := by simpa using h1
  exact eventually_eq_one_of_aeval_mul_eq_zero q hM hM0
    (isUnit_aeval_derivative_of_squarefree hq hM0)

end Frequently

section ConjNearOne

/-- **A semisimple endomorphism with conjugates arbitrarily close to `1` is `1`**: its minimal
polynomial `q` is squarefree and kills those conjugates, so `q(1) = 0` and, by the Taylor
argument at the simple root `1` (`eventually_eq_one_of_frequently`), a conjugate close enough to
`1` is `1`. -/
theorem eq_one_of_isSemisimple_of_conj_near_one {F : Type*} [Field F] [CharZero F]
    [TopologicalSpace F] [IsTopologicalRing F] [T1Space F] {U : Type*} [AddCommGroup U]
    [Module F U] [FiniteDimensional F U] [TopologicalSpace (Module.End F U)]
    [IsModuleTopology F (Module.End F U)] [T2Space (Module.End F U)]
    {M : Module.End F U} (hM : M.IsSemisimple)
    (hnear : ∀ 𝒩 ∈ 𝓝 (1 : Module.End F U), ∃ u : (Module.End F U)ˣ,
      (u : Module.End F U) * M * ((u⁻¹ : (Module.End F U)ˣ) : Module.End F U) ∈ 𝒩) :
    M = 1 := by
  have : IsTopologicalRing (Module.End F U) := IsModuleTopology.isTopologicalRing F _
  have : ContinuousSMul F (Module.End F U) := IsModuleTopology.toContinuousSMul F _
  set q := minpoly F M
  have hq : Squarefree q := hM.minpoly_squarefree
  have hconj : ∀ u : (Module.End F U)ˣ,
      Polynomial.aeval ((u : Module.End F U) * M * ((u⁻¹ : (Module.End F U)ˣ) : Module.End F U))
        q = 0 := fun u => by
    have := Polynomial.aeval_algHom_apply
      (MulSemiringAction.toAlgEquiv F (Module.End F U) (ConjAct.toConjAct u)).toAlgHom M q
    rw [minpoly.aeval, map_zero] at this
    exact this
  have hfreq : ∃ᶠ N in 𝓝 (1 : Module.End F U), Commute 1 N ∧ Polynomial.aeval (1 * N) q = 0 := by
    rw [Filter.frequently_iff]
    intro 𝒩 h𝒩
    obtain ⟨u, hu⟩ := hnear 𝒩 h𝒩
    exact ⟨_, hu, Commute.one_left _, by rw [one_mul]; exact hconj u⟩
  have hev := eventually_eq_one_of_frequently hq isUnit_one hfreq
  obtain ⟨u, hu⟩ := hnear _ hev
  have h1 := hu (Commute.one_left _) (by rw [one_mul]; exact hconj u)
  calc M = ((u⁻¹ : (Module.End F U)ˣ) : Module.End F U) *
        ((u : Module.End F U) * M * ((u⁻¹ : (Module.End F U)ˣ) : Module.End F U)) *
        (u : Module.End F U) := by simp [mul_assoc]
    _ = 1 := by rw [h1]; simp

end ConjNearOne

section RangeNear

variable {K V : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [TopologicalSpace (Module.End K V)]
  [IsModuleTopology K (Module.End K V)]

/-- **The image of `M − 1` does not shrink under small commuting perturbations**: if
`ker(M − 1) ∩ im(M − 1) = 0` (e.g. `M` semisimple), then for `N` near `1` commuting with `M`,
`im(M − 1) ⊆ im(M N − 1)`.  With `S = im(M − 1)` and `π` the projection onto `S` along
`ker(M − 1)`, `det(π (M N − 1)|_S)` is continuous in `N` and nonzero at `N = 1`; for `N`
commuting with `M` it is the determinant of `(M N − 1)|_S`, which is then onto `S`. -/
theorem eventually_range_sub_one_le_range_mul_sub_one {M : Module.End K V}
    (hM : Disjoint (LinearMap.ker (M - 1)) (LinearMap.range (M - 1))) :
    ∀ᶠ N in 𝓝 (1 : Module.End K V), Commute M N →
      LinearMap.range (M - 1) ≤ LinearMap.range (M * N - 1) := by
  classical
  have := IsModuleTopology.isTopologicalAddGroup K (Module.End K V)
  have hc : IsCompl (LinearMap.range (M - 1)) (LinearMap.ker (M - 1)) := by
    refine ((Submodule.isCompl_iff_disjoint _ _ ?_).2 hM).symm
    have := LinearMap.finrank_range_add_finrank_ker (M - 1)
    omega
  set S := LinearMap.range (M - 1)
  set π := Submodule.projectionOnto S (LinearMap.ker (M - 1)) hc
  have hπ : ∀ w : S, π w = w := Submodule.projectionOnto_apply_left hc
  have hcont : Continuous fun N : Module.End K V =>
      LinearMap.det (π ∘ₗ (M * N - 1) ∘ₗ S.subtype) :=
    (continuous_det_comp_comp_subtype S π).comp
      ((IsModuleTopology.continuous_of_linearMap (LinearMap.mulLeft K M)).sub continuous_const)
  have hmaps : ∀ {N : Module.End K V}, Commute M N → ∀ v ∈ S, (M * N - 1) v ∈ S := fun hN =>
    mapsTo_range_sub_one_of_commute ((Commute.mul_right (Commute.refl M) hN).sub_right
      (Commute.one_right M))
  have h1 : LinearMap.det (π ∘ₗ (M * 1 - 1) ∘ₗ S.subtype) ≠ 0 := by
    rw [comp_comp_subtype_eq_restrict hπ (hmaps (Commute.one_right M)), Ne,
      LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hw' : (M - 1) (w : V) = 0 := by
      have := congrArg Subtype.val hw
      simpa [LinearMap.coe_restrict_apply] using this
    have : (w : V) ∈ LinearMap.ker (M - 1) ⊓ S := ⟨LinearMap.mem_ker.mpr hw', w.property⟩
    rw [hM.eq_bot, Submodule.mem_bot] at this
    exact (Submodule.mem_bot K).mpr (Subtype.ext this)
  filter_upwards [hcont.continuousAt.eventually_ne h1] with N hN hcomm
  rw [comp_comp_subtype_eq_restrict hπ (hmaps hcomm)] at hN
  have hsurj : Function.Surjective ((M * N - 1).restrict (hmaps hcomm)) :=
    (LinearMap.injective_iff_surjective).mp (LinearMap.ker_eq_bot.mp (by
      by_contra hne
      exact hN (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)))
  intro v hv
  obtain ⟨u, hu⟩ := hsurj ⟨v, hv⟩
  exact ⟨u, congrArg Subtype.val hu⟩

end RangeNear

end GSpinGGP
