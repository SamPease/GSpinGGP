/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import GSpinGGP.Literature.Parabolic

/-!
# Harish-Chandra's function `Ξ` for an Iwasawa decomposition

Harish-Chandra's function is defined (Waldspurger, *La formule de Plancherel pour les groupes
`p`-adiques*, J. Inst. Math. Jussieu 2 (2003), §II.1, pp. 250–251; BP §1.5) from a minimal
parabolic subgroup `P₀` and a compact subgroup `K` with `G = P₀ K`:

  `Ξ(g) = ∫_K δ₀(p₀(kg))^{1/2} dk`,   `dk` the probability Haar measure of `K`,

where `g = p₀(g) k₀(g)` with `p₀(g) ∈ P₀`, `k₀(g) ∈ K`.  Only the decomposition `G = P₀ K`
enters the definition, so this file works for any locally compact group `G`, closed subgroup
`P`, and compact subgroup `K` with `G = P K` (an `IwasawaDecomp`).  `K` need not be open, so that
real and complex groups are covered as well as `p`-adic ones.  Harish-Chandra's `Ξ^G` of
`G = GSpin(W) × GSpin(V)` (`GGPData.IwasawaDatum.xiHC`, `TraceFormula/Analytic.lean`) is the `Ξ`
of such a pair; `Ξ^M` for a Levi subgroup `M` and `Ξ^H` for `H = GSpin(W)` would be the `Ξ` of
pairs of `M` and `H` (not built here).

## Main definitions

* `IwasawaDecomp G`: closed `P`, compact `K`, `G = P K`; the choice of components `iwP`, `iwK`
  and the extension `extend` of functions on `P` along `G = P K`.
* `IwasawaDecomp.delta`: the modular character `δ_P` of `P` (Mathlib's `modularCharacter`,
  `μ(E p⁻¹) = δ_P(p) μ(E)`, which is `|det Ad(p)|_{𝔲}|` for `P = M U`, as in Waldspurger 2003
  §I.1); `IwasawaDecomp.rho g = δ_P(p(g))` (independent of the choice of `p(g)`).
* `IwasawaDecomp.xi`: `Ξ(g) = ∫_K δ_P(p(kg))^{1/2} dk` (normalized Haar measure on `K`).
* `IwasawaPair G`: an `IwasawaDecomp` with `K` open (the `p`-adic case).

## Main results

* Modular characters: locally constant when there is a compact open subgroup, bounded below on
  compact sets (`isLocallyConstant_modularCharacter`, `exists_lowerBound_modularCharacter`).
* `IwasawaDecomp.continuous_extend`: the extension along `G = P K` of a continuous function is
  continuous (`K` is compact); hence `ρ` (`continuous_rho`) and `Ξ` (`continuous_xi`) are.
* `IwasawaDecomp.rho_mul`: the cocycle relation `δ(p(xy)) = δ(p(x)) δ(p(k(x) y))`.
* `IwasawaDecomp.xi_mul_left_mem_K`, `xi_mul_right_mem_K`: `Ξ` is bi-`K`-invariant
  (Waldspurger 2003, Lemme II.1.1, first assertion); `IwasawaDecomp.xi_pos`: `Ξ > 0`.
* **Doubling principle** `IwasawaDecomp.integral_xi_mul_mul`: `∫_K Ξ(g₁ k g₂) dk = Ξ(g₁) Ξ(g₂)`
  (Waldspurger 2003, Lemme II.1.3; BP Prop 1.5.1(vi)).  Proved for every Iwasawa decomposition,
  not only for a special maximal compact `K`: the printed proof uses only that the `K`-fixed
  vectors of `i_{P}^G 1` form a line, i.e. `G = P K`; the proof here is a direct computation with
  the cocycle relation and the left invariance of `dk`.
* **Independence of `K`** `IwasawaDecomp.exists_xi_equiv`: for two decompositions `G = P K = P K'`
  with the same `P`, `c Ξ_{K'} ≤ Ξ_K ≤ C Ξ_{K'}` for constants `c, C > 0`, for any compact
  `K`, `K'` (BP §1.5, p. 24, remarks without proof that other choices, with `K` special maximal
  compact, give equivalent functions).
  Ingredients: `ρ_K ≤ C ρ_{K'}` (`rho_le_mul_rho`: the ratio is left `P`-invariant, hence
  determined by its values on the compact `K`), and the proportionality of the `K`- and
  `K'`-integrals on `δ_P`-equivariant functions (`exists_integral_K_eq_mul`).
* `IwasawaDecomp.integral_cutoff_mul`: integration along `P` of a
  `δ_P`-equivariant function cut off by a continuous, compactly supported, right `K`-invariant
  function (the indicator of `K` when `K` is open, `IwasawaPair.integral_indicator_K_mul`).
* `IwasawaDecomp.integral_K_mul_right`: for continuous `φ` with `φ(p x) = δ_P(p) φ(x)` and `G`
  unimodular, `∫_K φ(k g) dk = ∫_K φ(k) dk`, and its corollary `IwasawaDecomp.xi_le_one`
  (`Ξ(g) ≤ 1`).
* `IwasawaDecomp.xi_inv`: `Ξ(g⁻¹) = Ξ(g)` on a unimodular group (Waldspurger 2003, Lemme II.1.4,
  p. 252).
* `IwasawaDecomp.exists_xi_mul_le`, `IwasawaDecomp.exists_xi_mul_mul_le`: comparability of `Ξ` under
  bounded translates (sharper form of Waldspurger 2003, Lemme II.1.2, p. 251: no factor
  `(1 + σ(g))^d`, constant uniform on compact sets).

`exists_xi_equiv`, `integral_K_mul_right`, `xi_inv`, and `exists_xi_mul_mul_le` use the integration
formula for `G = P K` (Bourbaki, the literature axiom
`integral_eq_mul_integral_compact_integral`, `Literature/Parabolic.lean`), hence assume `G`
Hausdorff and second countable.  The rest of the file needs only Mathlib and Tau Ceti.

## Not here

The estimates of Waldspurger 2003 Lemme II.1.1 (second assertion), II.1.5, II.1.6, II.4.4 and
Prop II.4.5 are stated by Waldspurger for `K` the fixer of a special point of the apartment of a
maximal split torus `A₀ ⊆ P₀`, `σ` the log-norm of an embedding `τ : G → GL_n` with
`τ(K) ⊆ GL_n(𝒪)`, and `M̄₀⁺` defined through `H₀` and the simple roots.  They are not stated here.
The comparison `Ξ_K ≤ C Ξ_{K'}` (`exists_xi_le_mul_xi`) transfers such estimates from one `K` to
another with the same `P`.
-/

open MeasureTheory Topology Filter

noncomputable section

namespace GSpinGGP

/-! ## 0. Modular characters -/

section ModularCharacter

variable {G₀ : Type*} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
  [LocallyCompactSpace G₀]

/-- A function on a topological group that is invariant under right translation by an open
subgroup `K` is locally constant (it is constant on each open coset `xK`). -/
theorem isLocallyConstant_of_mul_right_invariant {G A : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] {K : Subgroup G} (hK : IsOpen (K : Set G)) {f : G → A}
    (hf : ∀ x, ∀ k ∈ K, f (x * k) = f x) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (K : Set G),
    hK.preimage (continuous_const.mul continuous_id), by simp, fun y hy => ?_⟩
  have e : y = x * (x⁻¹ * y) := by group
  rw [e, hf x _ hy]

/-- The modular character is locally constant if there is a compact open subgroup. -/
theorem isLocallyConstant_modularCharacter (E : Subgroup G₀) (hEo : IsOpen (E : Set G₀))
    (hEc : IsCompact (E : Set G₀)) :
    IsLocallyConstant (fun p : G₀ => (Measure.modularCharacter p : ℝ)) := by
  refine isLocallyConstant_of_mul_right_invariant hEo fun x k hk => ?_
  rw [map_mul, TauCeti.modularCharacter_eq_one_of_mem_of_isCompact hEc hk, mul_one]

/-- On a compact set, the modular character is bounded below by a positive constant (it is
continuous, `TauCeti.continuous_modularCharacter`, and positive). -/
theorem exists_lowerBound_modularCharacter (S : Set G₀) (hS : IsCompact S) :
    ∃ m : ℝ, 0 < m ∧ ∀ p ∈ S, m ≤ (Measure.modularCharacter p : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨p0, -, hmin⟩ :=
    hS.exists_isMinOn hne
      (NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).continuousOn
  exact ⟨_, by exact_mod_cast Measure.modularCharacterFun_pos p0, fun p hp => hmin hp⟩

end ModularCharacter


/-! ## 1. Iwasawa decompositions and `Ξ` -/

/-- An **Iwasawa decomposition** `G = P K` in a topological group `G`: a closed subgroup `P` and a
compact subgroup `K` with `G = P K` (Waldspurger 2003 §I.1: `G = P K` for every semi-standard
parabolic `P`, with `K` special maximal compact).  No openness of `K` is assumed, so the notion
covers the archimedean case (`K` maximal compact, not open; BP §1.5, p. 24) as well as the
`p`-adic one; the refinement with `K` open is `IwasawaPair`. -/
structure IwasawaDecomp (G : Type*) [Group G] [TopologicalSpace G] where
  /-- the parabolic subgroup -/
  P : Subgroup G
  /-- the compact subgroup -/
  K : Subgroup G
  isClosed_P : IsClosed (P : Set G)
  isCompact_K : IsCompact (K : Set G)
  /-- the Iwasawa decomposition `G = P K` -/
  mul_eq : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k

/-- An **Iwasawa pair** in a topological group `G`: an Iwasawa decomposition `G = P K`
(`IwasawaDecomp`) with `K` open, i.e. a closed subgroup `P` and a compact open subgroup `K` with
`G = P K` (Waldspurger 2003 §I.1: `G = P K` for every semi-standard parabolic `P`, with `K`
special maximal compact; here `K` is any compact open subgroup). -/
structure IwasawaPair (G : Type*) [Group G] [TopologicalSpace G] extends IwasawaDecomp G where
  isOpen_K : IsOpen (K : Set G)

namespace IwasawaDecomp

variable {G : Type*} [Group G] [TopologicalSpace G] (I : IwasawaDecomp G)

instance locallyCompactSpace_P [IsTopologicalGroup G] [LocallyCompactSpace G] :
    LocallyCompactSpace ↥I.P :=
  I.isClosed_P.locallyCompactSpace

instance compactSpace_K : CompactSpace ↥I.K :=
  isCompact_iff_compactSpace.mp I.isCompact_K

/-- `P ∩ K`, as a subgroup of `P`: a compact subgroup (open when `K` is). -/
abbrev KP : Subgroup ↥I.P := I.K.subgroupOf I.P

theorem isCompact_KP : IsCompact (I.KP : Set ↥I.P) :=
  I.isClosed_P.isClosedEmbedding_subtypeVal.isCompact_preimage I.isCompact_K

/-- A choice of `P`-component of `g = p k`. -/
def iwP (g : G) : ↥I.P := ⟨(I.mul_eq g).choose, (I.mul_eq g).choose_spec.1⟩

/-- A choice of `K`-component of `g = p k`. -/
def iwK (g : G) : ↥I.K := ⟨(I.iwP g : G)⁻¹ * g, by
  obtain ⟨k, hk, hg⟩ := (I.mul_eq g).choose_spec.2
  have e : ((I.mul_eq g).choose)⁻¹ * g = k := by rw [inv_mul_eq_iff_eq_mul]; exact hg
  change ((I.mul_eq g).choose)⁻¹ * g ∈ I.K
  rw [e]
  exact hk⟩

theorem iwP_mul_iwK (g : G) : ((I.iwP g : G)) * (I.iwK g : G) = g := by
  simp [iwK]

/-- **Extension along `G = P K`**: `extend h g = h (p(g))` for the chosen decomposition
`g = p(g) k(g)`.  It is independent of the choice when `h` is right invariant under `P ∩ K`
(`extend_mul`); this is how `H_P(g) = H_M(m_P(g))` is defined (Thesis §2.1). -/
def extend {E : Type*} (h : ↥I.P → E) (g : G) : E := h (I.iwP g)

/-- `extend h (p k) = h p`, for `h` right invariant under `P ∩ K`. -/
theorem extend_mul {E : Type*} {h : ↥I.P → E}
    (hh : ∀ (p q : ↥I.P), (q : G) ∈ I.K → h (p * q) = h p) (p : ↥I.P) {k : G} (hk : k ∈ I.K) :
    I.extend h ((p : G) * k) = h p := by
  set p' := I.iwP ((p : G) * k)
  have hmem : ((p'⁻¹ * p : ↥I.P) : G) ∈ I.K := by
    have e : ((p'⁻¹ * p : ↥I.P) : G) = (I.iwK ((p : G) * k) : G) * k⁻¹ := by
      have := I.iwP_mul_iwK ((p : G) * k)
      push_cast
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, this]
      group
    rw [e]
    exact I.K.mul_mem (I.iwK _).property (I.K.inv_mem hk)
  have := hh p' _ hmem
  rw [mul_inv_cancel_left] at this
  exact this.symm

/-- `extend h (g k) = extend h g` for `k ∈ K`, `h` right invariant under `P ∩ K`. -/
theorem extend_mul_right {E : Type*} {h : ↥I.P → E}
    (hh : ∀ (p q : ↥I.P), (q : G) ∈ I.K → h (p * q) = h p) (g : G) {k : G} (hk : k ∈ I.K) :
    I.extend h (g * k) = I.extend h g := by
  conv_lhs => rw [← I.iwP_mul_iwK g, mul_assoc]
  exact I.extend_mul hh _ (I.K.mul_mem (I.iwK g).2 hk)

/-- `extend h (p g) = h p + extend h g` for additive `h`, right invariant under `P ∩ K`. -/
theorem extend_mul_left {E : Type*} [Add E] {h : ↥I.P → E}
    (hh : ∀ (p q : ↥I.P), (q : G) ∈ I.K → h (p * q) = h p)
    (hadd : ∀ p q : ↥I.P, h (p * q) = h p + h q) (p : ↥I.P) (g : G) :
    I.extend h ((p : G) * g) = h p + I.extend h g := by
  conv_lhs => rw [← I.iwP_mul_iwK g, ← mul_assoc]
  rw [show (p : G) * (I.iwP g : G) = ((p * I.iwP g : ↥I.P) : G) from rfl,
    I.extend_mul hh _ (I.iwK g).2, hadd]
  rfl

open scoped Pointwise in
/-- The extension of a continuous function along `G = P K` is continuous: the preimage of a closed
set `s` is `h⁻¹(s) K`, the product of a closed set and a compact set.  (The chosen components
`p(g)`, `k(g)` need not depend continuously on `g`.) -/
theorem continuous_extend [IsTopologicalGroup G] {E : Type*} [TopologicalSpace E] {h : ↥I.P → E}
    (hc : Continuous h) (hh : ∀ (p q : ↥I.P), (q : G) ∈ I.K → h (p * q) = h p) :
    Continuous (I.extend h) := by
  refine continuous_iff_isClosed.2 fun s hs => ?_
  have e : I.extend h ⁻¹' s = (Subtype.val '' (h ⁻¹' s)) * (I.K : Set G) := by
    ext g
    rw [Set.mem_mul]
    constructor
    · exact fun hg => ⟨_, ⟨I.iwP g, hg, rfl⟩, _, (I.iwK g).property, I.iwP_mul_iwK g⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, k, hk, rfl⟩
      rwa [Set.mem_preimage, I.extend_mul hh p hk]
  rw [e]
  exact (I.isClosed_P.isClosedMap_subtypeVal _ (hs.preimage hc)).mul_right_of_isCompact
    I.isCompact_K

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The modular character `δ_P` of `P` (Mathlib's `modularCharacter`: `μ(E p⁻¹) = δ_P(p) μ(E)`
for a left Haar measure `μ`; for `P = M U` this is `|det Ad(p)|_{𝔲}|`, Waldspurger's `δ_P`). -/
def delta (p : ↥I.P) : ℝ := (Measure.modularCharacter p : ℝ)

theorem delta_pos (p : ↥I.P) : 0 < I.delta p := by
  unfold delta
  exact_mod_cast Measure.modularCharacterFun_pos p

theorem delta_mul (p q : ↥I.P) : I.delta (p * q) = I.delta p * I.delta q := by
  unfold delta
  rw [map_mul, NNReal.coe_mul]

theorem delta_inv (p : ↥I.P) : I.delta p⁻¹ = (I.delta p)⁻¹ := by
  unfold delta
  rw [map_inv, NNReal.coe_inv]

theorem continuous_delta : Continuous I.delta :=
  NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter

/-- `δ_P` is trivial on `P ∩ K`. -/
theorem delta_eq_one_of_mem (k : ↥I.P) (hk : (k : G) ∈ I.K) : I.delta k = 1 := by
  unfold delta
  rw [TauCeti.modularCharacter_eq_one_of_mem_of_isCompact (K := I.KP) I.isCompact_KP hk,
    NNReal.coe_one]

/-- `δ_P(p)` depends only on the coset `p K`: if `p k = p' k'` then `δ_P(p) = δ_P(p')`. -/
theorem delta_eq_of_mul_eq {p p' : ↥I.P} {k k' : G} (hk : k ∈ I.K) (hk' : k' ∈ I.K)
    (h : (p : G) * k = p' * k') : I.delta p = I.delta p' := by
  have hmem : ((p'⁻¹ * p : ↥I.P) : G) ∈ I.K := by
    have e : ((p'⁻¹ * p : ↥I.P) : G) = k' * k⁻¹ := by
      push_cast
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h]
      group
    rw [e]
    exact I.K.mul_mem hk' (I.K.inv_mem hk)
  have := I.delta_eq_one_of_mem _ hmem
  rw [delta_mul, delta_inv] at this
  have hp' := (I.delta_pos p').ne'
  field_simp at this
  exact this

/-- `δ_P` is trivial on central elements of `P`. -/
theorem delta_eq_one_of_central (a : ↥I.P) (ha : ∀ y : ↥I.P, y * a = a * y) : I.delta a = 1 := by
  unfold delta
  rw [TauCeti.modularCharacter_eq_one_of_mem_center (Subgroup.mem_center_iff.2 ha), NNReal.coe_one]

/-- On a compact subset of `P`, `δ_P` is bounded below by a positive constant. -/
theorem exists_lowerBound_delta (S : Set ↥I.P) (hS : IsCompact S) :
    ∃ m : ℝ, 0 < m ∧ ∀ p ∈ S, m ≤ I.delta p :=
  exists_lowerBound_modularCharacter S hS

/-- `ρ(g) = δ_P(p(g))`, for `g = p(g) k(g)`. -/
def rho (g : G) : ℝ := I.delta (I.iwP g)

theorem rho_pos (g : G) : 0 < I.rho g := I.delta_pos _

theorem rho_eq_delta {p : ↥I.P} {k g : G} (hk : k ∈ I.K) (hg : g = p * k) :
    I.rho g = I.delta p :=
  I.delta_eq_of_mul_eq (I.iwK g).property hk (by rw [iwP_mul_iwK, hg])

/-- `ρ(p) = δ_P(p)` on `P`. -/
theorem rho_of_mem (p : ↥I.P) : I.rho p = I.delta p :=
  I.rho_eq_delta I.K.one_mem (mul_one _).symm

theorem rho_mul_right {g k : G} (hk : k ∈ I.K) : I.rho (g * k) = I.rho g :=
  I.rho_eq_delta (I.K.mul_mem (I.iwK g).property hk)
    (by rw [← mul_assoc, iwP_mul_iwK])

theorem rho_mul_left (p : ↥I.P) (g : G) : I.rho (p * g) = I.delta p * I.rho g := by
  change _ = I.delta p * I.delta (I.iwP g)
  rw [← I.delta_mul]
  exact I.rho_eq_delta (I.iwK g).property
    (by rw [Subgroup.coe_mul, mul_assoc, iwP_mul_iwK])

/-- **The cocycle relation** `δ(p(xy)) = δ(p(x)) δ(p(k(x) y))`. -/
theorem rho_mul (x y : G) : I.rho (x * y) = I.rho x * I.rho ((I.iwK x : G) * y) := by
  conv_lhs => rw [← I.iwP_mul_iwK x, mul_assoc]
  rw [rho_mul_left]
  rfl

/-- `ρ` is continuous: it is the extension of the continuous function `δ_P` along `G = P K`. -/
theorem continuous_rho : Continuous I.rho :=
  I.continuous_extend I.continuous_delta fun p q hq => by
    rw [I.delta_mul, I.delta_eq_one_of_mem q hq, mul_one]

variable [MeasurableSpace G] [BorelSpace G]

/-- **Harish-Chandra's function** `Ξ(g) = ∫_K δ_P(p(kg))^{1/2} dk`, `dk` the probability Haar
measure on `K` (Waldspurger 2003 §II.1, p. 251; BP §1.5). -/
def xi (g : G) : ℝ :=
  ((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ *
    ∫ k : ↥I.K, Real.sqrt (I.rho ((k : G) * g)) ∂Measure.haar

omit [LocallyCompactSpace G] in
/-- The total mass of the Haar measure of `K`, as a positive real. -/
theorem haar_K_toReal_pos : 0 < ((Measure.haar : Measure ↥I.K) Set.univ).toReal :=
  ENNReal.toReal_pos (Measure.measure_univ_pos.2 (NeZero.ne _)).ne'
    (measure_ne_top _ _)

omit [MeasurableSpace G] [BorelSpace G] in
theorem continuous_sqrt_rho_mul (g : G) :
    Continuous fun k : ↥I.K => Real.sqrt (I.rho ((k : G) * g)) :=
  Real.continuous_sqrt.comp (I.continuous_rho.comp (continuous_subtypeVal.mul continuous_const))

theorem integrable_sqrt_rho_mul (g : G) :
    Integrable (fun k : ↥I.K => Real.sqrt (I.rho ((k : G) * g))) Measure.haar :=
  (I.continuous_sqrt_rho_mul g).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem xi_nonneg (g : G) : 0 ≤ I.xi g :=
  mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun _ => Real.sqrt_nonneg _)

/-- `Ξ > 0`: the integrand is continuous and positive on the compact group `K`. -/
theorem xi_pos (g : G) : 0 < I.xi g := by
  refine mul_pos (inv_pos.2 I.haar_K_toReal_pos) ?_
  have hcont := I.continuous_sqrt_rho_mul g
  refine (integral_pos_iff_support_of_nonneg (fun _ => Real.sqrt_nonneg _)
    (I.integrable_sqrt_rho_mul g)).2 ?_
  have hsupp : Function.support (fun k : ↥I.K => Real.sqrt (I.rho ((k : G) * g))) = Set.univ :=
    Set.eq_univ_of_forall fun k => (Real.sqrt_pos.2 (I.rho_pos _)).ne'
  rw [hsupp]
  exact Measure.measure_univ_pos.2 (NeZero.ne _)

/-- For commutative `G`, `Ξ ≡ 1`: `δ_P` is trivial on the central elements of `P`. -/
theorem xi_eq_one_of_comm (hc : ∀ x y : G, x * y = y * x) (g : G) : I.xi g = 1 := by
  have hρ : ∀ x : G, I.rho x = 1 := fun x =>
    I.delta_eq_one_of_central _ fun y => Subtype.ext (hc _ _)
  unfold xi
  simp only [hρ, Real.sqrt_one, integral_const, smul_eq_mul, mul_one, Measure.real]
  exact inv_mul_cancel₀ I.haar_K_toReal_pos.ne'

/-- `Ξ` is right `K`-invariant (Waldspurger 2003, Lemme II.1.1, first assertion). -/
theorem xi_mul_right_mem_K (g : G) {k : G} (hk : k ∈ I.K) : I.xi (g * k) = I.xi g := by
  unfold xi
  congr 2
  funext k'
  rw [← mul_assoc, I.rho_mul_right hk]

/-- `Ξ` is continuous: it is the integral over the compact group `K` of a function that is
continuous in both variables. -/
theorem continuous_xi : Continuous I.xi :=
  continuous_const.mul (TauCeti.continuous_parametric_integral_of_compactSpace _
    (f := fun g (k : ↥I.K) => Real.sqrt (I.rho ((k : G) * g)))
    (Real.continuous_sqrt.comp (I.continuous_rho.comp
      ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst))))

/-- The inner step of the doubling principle: for `k' ∈ K`,
`∫_K δ(p(k' g₁ k g₂))^{1/2} dk = δ(p(k' g₁))^{1/2} ∫_K δ(p(k g₂))^{1/2} dk`. -/
theorem integral_sqrt_rho_mul_mul (x g₂ : G) :
    ∫ k : ↥I.K, Real.sqrt (I.rho (x * (k : G) * g₂)) ∂Measure.haar =
      Real.sqrt (I.rho x) * ∫ k : ↥I.K, Real.sqrt (I.rho ((k : G) * g₂)) ∂Measure.haar := by
  have h1 : ∀ k : ↥I.K, Real.sqrt (I.rho (x * (k : G) * g₂)) =
      Real.sqrt (I.rho x) * Real.sqrt (I.rho (((I.iwK x * k : ↥I.K) : G) * g₂)) := by
    intro k
    rw [mul_assoc, I.rho_mul, Real.sqrt_mul (I.rho_pos x).le, Subgroup.coe_mul, mul_assoc]
  simp_rw [h1]
  rw [integral_const_mul]
  congr 1
  exact integral_mul_left_eq_self (μ := (Measure.haar : Measure ↥I.K))
    (fun k : ↥I.K => Real.sqrt (I.rho ((k : G) * g₂))) (I.iwK x)

/-- `Ξ` is left `K`-invariant (Waldspurger 2003, Lemme II.1.1, first assertion): the finite Haar
measure of the compact group `K` is right invariant. -/
theorem xi_mul_left_mem_K {k : G} (hk : k ∈ I.K) (g : G) : I.xi (k * g) = I.xi g := by
  have := Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure
    (Measure.haar : Measure ↥I.K)
  unfold xi
  congr 1
  have := integral_mul_right_eq_self (μ := (Measure.haar : Measure ↥I.K))
    (fun k' : ↥I.K => Real.sqrt (I.rho ((k' : G) * g))) (⟨k, hk⟩ : ↥I.K)
  simpa [mul_assoc] using this

/-- **The doubling principle** (Waldspurger 2003, Lemme II.1.3, p. 252; BP Prop 1.5.1(vi)):
`∫_K Ξ(g₁ k g₂) dk = Ξ(g₁) Ξ(g₂)`, `dk` the probability Haar measure on `K`.

Proved for every Iwasawa decomposition: by Fubini (the integrand is continuous on the compact
`K × K`), the left side is `∫_K ∫_K δ(p(k' g₁ k g₂))^{1/2} dk dk'`, and the inner integral is
`δ(p(k' g₁))^{1/2} Ξ(g₂)` by the cocycle relation and left invariance of `dk`
(`integral_sqrt_rho_mul_mul`). -/
theorem integral_xi_mul_mul (g₁ g₂ : G) :
    ((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ *
        ∫ k : ↥I.K, I.xi (g₁ * (k : G) * g₂) ∂Measure.haar = I.xi g₁ * I.xi g₂ := by
  set μ : Measure ↥I.K := Measure.haar
  -- Fubini on `K × K`
  have hcont : Continuous (Function.uncurry fun (k k' : ↥I.K) =>
      Real.sqrt (I.rho ((k' : G) * (g₁ * (k : G) * g₂)))) :=
    Real.continuous_sqrt.comp (I.continuous_rho.comp
      ((continuous_subtypeVal.comp continuous_snd).mul
        ((continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).mul
          continuous_const)))
  have hswap := integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := μ) hcont
    (HasCompactSupport.of_compactSpace _)
  unfold xi
  simp_rw [integral_const_mul]
  rw [hswap]
  have hin : ∀ k' : ↥I.K, ∫ k : ↥I.K, Real.sqrt (I.rho ((k' : G) * (g₁ * (k : G) * g₂))) ∂μ =
      Real.sqrt (I.rho ((k' : G) * g₁)) * ∫ k : ↥I.K, Real.sqrt (I.rho ((k : G) * g₂)) ∂μ := by
    intro k'
    rw [← I.integral_sqrt_rho_mul_mul]
    simp only [mul_assoc]
    rfl
  simp_rw [hin]
  rw [integral_mul_const]
  ring

/-! ## 2. Integrals of `δ_P`-equivariant functions and independence of `K` -/

omit [MeasurableSpace G] [BorelSpace G] in
/-- `ρ = 1` on `K`. -/
theorem rho_eq_one_of_mem {k : G} (hk : k ∈ I.K) : I.rho k = 1 := by
  rw [I.rho_eq_delta (p := 1) hk (by simp)]
  simp [delta]

/-- **The fibre integral**: for `φ` with `φ(p x) = δ_P(p) φ(x)` and `χ` continuous with compact
support and right `K`-invariant,
`∫_P χ(p x) φ(p x) dp = (∫_P χ(p) δ_P(p) dp) φ(x)` (write `x = q k₀`; then
`χ(p q k₀) φ(p q k₀) = χ(p q) δ_P(p q) φ(k₀)`, and right translation by `q` multiplies `μ_P` by
`δ_P(q)`). -/
theorem integral_cutoff_mul {χ φ : G → ℂ} (hχ : Continuous χ) (hχs : HasCompactSupport χ)
    (hχK : ∀ x, ∀ k ∈ I.K, χ (x * k) = χ x)
    (hφP : ∀ (p : ↥I.P) (x : G), φ ((p : G) * x) = (I.delta p : ℂ) * φ x) (x : G) :
    ∫ p : ↥I.P, χ ((p : G) * x) * φ ((p : G) * x) ∂Measure.haar =
      (∫ p : ↥I.P, χ p * (I.delta p : ℂ) ∂Measure.haar) * φ x := by
  obtain ⟨q, hq, k₀, hk₀, rfl⟩ := I.mul_eq x
  set e : ↥I.P → ℂ := fun p => χ p * (I.delta p : ℂ) with he
  have h1 : ∀ p : ↥I.P, χ ((p : G) * (q * k₀)) * φ ((p : G) * (q * k₀)) =
      e (p * ⟨q, hq⟩) * φ k₀ := fun p => by
    have h := hφP (p * ⟨q, hq⟩) k₀
    rw [Subgroup.coe_mul] at h
    rw [← mul_assoc, hχK _ k₀ hk₀, h, ← mul_assoc]
    rfl
  have hec : Continuous e := (hχ.comp continuous_subtypeVal).mul
    (Complex.continuous_ofReal.comp I.continuous_delta)
  have hes : HasCompactSupport e :=
    (hχs.comp_isClosedEmbedding I.isClosed_P.isClosedEmbedding_subtypeVal).mul_right
  simp_rw [h1]
  rw [integral_mul_const, TauCeti.integral_mul_right_eq_modularCharacter_smul hec hes ⟨q, hq⟩,
    hφP ⟨q, hq⟩ k₀, Complex.real_smul]
  simp only [delta]
  ring

/-- A **cutoff along `P`**: a continuous function `χ` with compact support on `G` such that
`∫_P χ(p x) φ(p x) dp = φ(x)` for every `φ` with `φ(p x) = δ_P(p) φ(x)`.  It is a multiple of the
pullback of a function on `G ⧸ K`, to which `integral_cutoff_mul` applies.  For `K` open,
`μ_P(P ∩ K)⁻¹ 1_K` is such a function (`IwasawaPair.integral_indicator_K_mul`). -/
private theorem exists_cutoff : ∃ χ : G → ℂ, Continuous χ ∧ HasCompactSupport χ ∧
    ∀ φ : G → ℂ, (∀ (p : ↥I.P) (x : G), φ ((p : G) * x) = (I.delta p : ℂ) * φ x) →
      ∀ x : G, ∫ p : ↥I.P, χ ((p : G) * x) * φ ((p : G) * x) ∂Measure.haar = φ x := by
  -- `χ₀` is the pullback of a nonnegative bump function on `G ⧸ K`
  obtain ⟨f, hfs, hf0, hf1⟩ := exists_continuous_nonneg_pos ((1 : G) : G ⧸ I.K)
  set χ₀ : G → ℝ := fun x => f (x : G ⧸ I.K) with hχ₀
  have hc : Continuous χ₀ := f.continuous.comp continuous_quotient_mk'
  have hs : HasCompactSupport χ₀ := by
    have hp := QuotientGroup.isProperMap_mk_of_isCompact I.isCompact_K
    exact HasCompactSupport.intro' (hp.isCompact_preimage hfs)
      ((isClosed_tsupport f).preimage hp.continuous) fun x hx =>
        image_eq_zero_of_notMem_tsupport (f := f) hx
  have hK : ∀ x, ∀ k ∈ I.K, χ₀ (x * k) = χ₀ x := fun x k hk =>
    congrArg f (QuotientGroup.mk_mul_of_mem x hk)
  -- its integral against `δ_P` over `P` is positive
  set c : ℝ := ∫ p : ↥I.P, χ₀ p * I.delta p ∂Measure.haar with hcdef
  have hcpos : 0 < c := by
    refine ((hc.comp continuous_subtypeVal).mul I.continuous_delta
      ).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hs.comp_isClosedEmbedding I.isClosed_P.isClosedEmbedding_subtypeVal).mul_right
      (fun p => mul_nonneg (hf0 _) (I.delta_pos p).le) (x := 1) ?_
    exact mul_ne_zero hf1 (I.delta_pos 1).ne'
  refine ⟨fun x => (c : ℂ)⁻¹ * (χ₀ x : ℂ),
    continuous_const.mul (Complex.continuous_ofReal.comp hc),
    (hs.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).mul_left, fun φ hφP x => ?_⟩
  simp_rw [mul_assoc]
  rw [integral_const_mul, I.integral_cutoff_mul (χ := fun x => (χ₀ x : ℂ))
    (Complex.continuous_ofReal.comp hc) (hs.comp_left Complex.ofReal_zero)
    (fun x k hk => congrArg _ (hK x k hk)) hφP x]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, ← hcdef, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hcpos.ne')]

/-- **`G = P K` invariance** (`G` unimodular): for continuous `φ` with `φ(p x) = δ_P(p) φ(x)`,
`∫_K φ(k g) dk = ∫_K φ(k) dk`.  Proof: let `χ` be a cutoff along `P` (`exists_cutoff`) and
`β = χ φ`, so that `∫_P β(p x) dp = φ(x)`; the integration formula for `G = P K`
(`integral_eq_mul_integral_compact_integral`) and the right invariance of `dx` give
`c ∫_K φ(k g) dk = ∫_G β(x g) dx = ∫_G β(x) dx = c ∫_K φ(k) dk`. -/
theorem integral_K_mul_right [T2Space G] [SecondCountableTopology G]
    [(Measure.haar : Measure G).IsMulRightInvariant] {φ : G → ℂ} (hφ : Continuous φ)
    (hφP : ∀ (p : ↥I.P) (x : G), φ ((p : G) * x) = (I.delta p : ℂ) * φ x) (g : G) :
    ∫ k : ↥I.K, φ ((k : G) * g) ∂(Measure.haar : Measure ↥I.K) =
      ∫ k : ↥I.K, φ k ∂(Measure.haar : Measure ↥I.K) := by
  obtain ⟨χ, hχ, hχs, hfib⟩ := I.exists_cutoff
  obtain ⟨c, hc, hformula⟩ := integral_eq_mul_integral_compact_integral I.P I.K I.isClosed_P
    I.mul_eq
  set β : G → ℂ := fun x => χ x * φ x
  have hβc : Continuous β := hχ.mul hφ
  have hβs : HasCompactSupport β := hχs.mul_right
  have h1 := hformula (fun x => β (x * g)) (hβc.comp (continuous_mul_const g))
    (hβs.comp_homeomorph (Homeomorph.mulRight g))
  have h2 := hformula _ hβc hβs
  have e1 : ∀ k : ↥I.K, ∫ p : ↥I.P, β ((p : G) * (k : G) * g)
      ∂(Measure.haar : Measure ↥I.P) = φ ((k : G) * g) := fun k => by
    simp only [mul_assoc]
    exact hfib φ hφP _
  have e2 : ∀ k : ↥I.K, ∫ p : ↥I.P, β ((p : G) * (k : G))
      ∂(Measure.haar : Measure ↥I.P) = φ k := fun k => hfib φ hφP _
  simp only [integral_mul_right_eq_self β g, e1] at h1
  simp only [e2] at h2
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne') (h1.symm.trans h2)

/-- **`Ξ(g) ≤ 1`** for any Iwasawa decomposition of a unimodular T2 second-countable group:
`2 √(ρ(kg)) ≤ ρ(kg) + 1`, and `∫_K ρ(kg) dk = ∫_K ρ(k) dk = μ_K(K)` by
`IwasawaDecomp.integral_K_mul_right` (which uses `integral_eq_mul_integral_compact_integral`). -/
theorem xi_le_one [T2Space G] [SecondCountableTopology G]
    [(Measure.haar : Measure G).IsMulRightInvariant] (g : G) :
    I.xi g ≤ 1 := by
  set μ : Measure ↥I.K := Measure.haar
  have hρ_int : ∫ k : ↥I.K, I.rho ((k : G) * g) ∂μ = (μ Set.univ).toReal := by
    have hC := I.integral_K_mul_right (φ := fun x : G => (I.rho x : ℂ))
      (Complex.continuous_ofReal.comp I.continuous_rho)
      (fun p x => by rw [I.rho_mul_left, Complex.ofReal_mul]) g
    have hL : (∫ k : ↥I.K, (I.rho ((k : G) * g) : ℂ) ∂μ) =
        ((∫ k : ↥I.K, I.rho ((k : G) * g) ∂μ : ℝ) : ℂ) := integral_ofReal
    have hR : (∫ k : ↥I.K, (I.rho (k : G) : ℂ) ∂μ) = (((μ Set.univ).toReal : ℝ) : ℂ) := by
      have h1 : ∀ k : ↥I.K, (I.rho (k : G) : ℂ) = 1 := fun k => by
        rw [I.rho_eq_one_of_mem k.property, Complex.ofReal_one]
      simp_rw [h1]
      rw [integral_const, Complex.real_smul, mul_one, Measure.real]
    rw [hL, hR] at hC
    exact Complex.ofReal_injective hC
  have hint_rho : Integrable (fun k : ↥I.K => I.rho ((k : G) * g)) μ :=
    (I.continuous_rho.comp
      (continuous_subtypeVal.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : ∫ k : ↥I.K, (2 * Real.sqrt (I.rho ((k : G) * g))) ∂μ ≤
      ∫ k : ↥I.K, (I.rho ((k : G) * g) + 1) ∂μ := by
    refine integral_mono ((I.integrable_sqrt_rho_mul g).const_mul 2)
      (hint_rho.add (integrable_const 1)) fun k => ?_
    have h0 : 0 ≤ I.rho ((k : G) * g) := (I.rho_pos _).le
    nlinarith [Real.sq_sqrt h0, sq_nonneg (Real.sqrt (I.rho ((k : G) * g)) - 1)]
  rw [integral_const_mul, integral_add hint_rho (integrable_const 1), hρ_int, integral_const,
    smul_eq_mul, mul_one, Measure.real] at hle
  have hμ := I.haar_K_toReal_pos
  unfold xi
  rw [inv_mul_le_iff₀ hμ, mul_one]
  linarith

/-- **Inversion symmetry of `Ξ`** (Waldspurger 2003, Lemme II.1.4, p. 252): `Ξ(g⁻¹) = Ξ(g)` on a
unimodular locally compact Hausdorff second-countable group. -/
theorem xi_inv [T2Space G] [SecondCountableTopology G]
    [(Measure.haar : Measure G).IsMulRightInvariant] (g : G) :
    I.xi g⁻¹ = I.xi g := by
  set ψ : G → ℝ := fun x => Real.sqrt (I.rho (x * g⁻¹)) * Real.sqrt (I.rho x) with hψ
  have hψc : Continuous ψ :=
    (Real.continuous_sqrt.comp (I.continuous_rho.comp (continuous_id.mul continuous_const))).mul
      (Real.continuous_sqrt.comp I.continuous_rho)
  have hψP : ∀ (p : ↥I.P) (x : G), ((ψ ((p : G) * x) : ℝ) : ℂ) = (I.delta p : ℂ) * (ψ x : ℂ) := by
    intro p x
    have hd := (I.delta_pos p).le
    simp only [hψ, mul_assoc, I.rho_mul_left, Real.sqrt_mul hd]
    rw [← Complex.ofReal_mul]
    congr 1
    linear_combination (Real.sqrt (I.rho (x * g⁻¹)) * Real.sqrt (I.rho x)) * Real.mul_self_sqrt hd
  have hC := I.integral_K_mul_right (φ := fun x => (ψ x : ℂ))
    (Complex.continuous_ofReal.comp hψc) hψP g
  rw [integral_complex_ofReal, integral_complex_ofReal] at hC
  have hR := Complex.ofReal_injective hC
  have hL_eq : (fun k : ↥I.K => ψ ((k : G) * g)) =
      fun k : ↥I.K => Real.sqrt (I.rho ((k : G) * g)) := funext fun k => by
    simp only [hψ, mul_inv_cancel_right, I.rho_eq_one_of_mem k.property, Real.sqrt_one, one_mul]
  have hR_eq : (fun k : ↥I.K => ψ (k : G)) =
      fun k : ↥I.K => Real.sqrt (I.rho ((k : G) * g⁻¹)) := funext fun k => by
    simp only [hψ, I.rho_eq_one_of_mem k.property, Real.sqrt_one, mul_one]
  rw [hL_eq, hR_eq] at hR
  unfold xi
  rw [hR]

/-- **Right translates of `Ξ` on a compact set** (sharper form of Waldspurger 2003, Lemme II.1.2,
p. 251: no factor `(1 + σ(g))^d`, constant uniform on compact sets): for every compact `S ⊆ G`,
there exists `C > 0` such that `Ξ(g s) ≤ C Ξ(g)` for all `g ∈ G` and `s ∈ S`. -/
theorem exists_xi_mul_le {S : Set G} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ g s : G, s ∈ S → I.xi (g * s) ≤ C * I.xi g := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨1, one_pos, fun _ _ h => False.elim h⟩
  have hKS : IsCompact ((I.K : Set G) ×ˢ S) := I.isCompact_K.prod hS
  have hKS_ne : ((I.K : Set G) ×ˢ S).Nonempty := ⟨(1, hSne.some), I.K.one_mem, hSne.some_mem⟩
  have hcont : Continuous fun p : G × G => Real.sqrt (I.rho (p.1 * p.2)) :=
    Real.continuous_sqrt.comp (I.continuous_rho.comp continuous_mul)
  obtain ⟨p₀, hp₀, hmax⟩ := hKS.exists_isMaxOn hKS_ne hcont.continuousOn
  set C : ℝ := Real.sqrt (I.rho (p₀.1 * p₀.2))
  have hC : 0 < C := Real.sqrt_pos.2 (I.rho_pos _)
  refine ⟨C, hC, fun g s hs => ?_⟩
  have hpt : ∀ k : ↥I.K,
      Real.sqrt (I.rho ((k : G) * (g * s))) ≤ C * Real.sqrt (I.rho ((k : G) * g)) := fun k => by
    rw [← mul_assoc, I.rho_mul, Real.sqrt_mul (I.rho_pos _).le, mul_comm]
    have hmem : ((I.iwK ((k : G) * g) : G), s) ∈ (I.K : Set G) ×ˢ S :=
      ⟨(I.iwK _).property, hs⟩
    have hle : Real.sqrt (I.rho ((I.iwK ((k : G) * g) : G) * s)) ≤ C :=
      isMaxOn_iff.1 hmax ((I.iwK ((k : G) * g) : G), s) hmem
    exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
  unfold xi
  have hμ : 0 ≤ ((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ :=
    inv_nonneg.2 ENNReal.toReal_nonneg
  have hint := integral_mono (I.integrable_sqrt_rho_mul (g * s))
    ((I.integrable_sqrt_rho_mul g).const_mul C) hpt
  rw [integral_const_mul] at hint
  calc ((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ *
          ∫ k : ↥I.K, Real.sqrt (I.rho ((k : G) * (g * s))) ∂Measure.haar
      ≤ ((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ *
          (C * ∫ k : ↥I.K, Real.sqrt (I.rho ((k : G) * g)) ∂Measure.haar) :=
        mul_le_mul_of_nonneg_left hint hμ
    _ = C * (((Measure.haar : Measure ↥I.K) Set.univ).toReal⁻¹ *
          ∫ k : ↥I.K, Real.sqrt (I.rho ((k : G) * g)) ∂Measure.haar) := by ring

/-- **Two-sided translates of `Ξ` on compact sets** (sharper form of Waldspurger 2003,
Lemme II.1.2, p. 251: no factor `(1 + σ(g))^d`, constant uniform on compact sets): on a unimodular
locally compact Hausdorff second-countable group, for compact `S₁, S₂ ⊆ G` there exists `C > 0`
such that `Ξ(s₁ g s₂) ≤ C Ξ(g)` for all `g ∈ G`, `s₁ ∈ S₁`, `s₂ ∈ S₂`. -/
theorem exists_xi_mul_mul_le [T2Space G] [SecondCountableTopology G]
    [(Measure.haar : Measure G).IsMulRightInvariant] {S₁ S₂ : Set G}
    (hS₁ : IsCompact S₁) (hS₂ : IsCompact S₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ g s₁, s₁ ∈ S₁ → ∀ s₂ ∈ S₂, I.xi (s₁ * g * s₂) ≤ C * I.xi g := by
  obtain ⟨C₂, hC₂, h₂⟩ := I.exists_xi_mul_le hS₂
  obtain ⟨C₁, hC₁, h₁⟩ := I.exists_xi_mul_le hS₁.inv
  refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun g s₁ hs₁ s₂ hs₂ => ?_⟩
  have hstep1 : I.xi (s₁ * g * s₂) ≤ C₂ * I.xi (s₁ * g) := h₂ (s₁ * g) s₂ hs₂
  have hstep2 : I.xi (s₁ * g) ≤ C₁ * I.xi g := by
    rw [← I.xi_inv (s₁ * g), mul_inv_rev, ← I.xi_inv g]
    exact h₁ g⁻¹ s₁⁻¹ (Set.inv_mem_inv.2 hs₁)
  calc I.xi (s₁ * g * s₂) ≤ C₂ * I.xi (s₁ * g) := hstep1
    _ ≤ C₂ * (C₁ * I.xi g) := mul_le_mul_of_nonneg_left hstep2 hC₂.le
    _ = (C₂ * C₁) * I.xi g := by ring

/-- **The `K`- and `K'`-integrals are proportional on `δ_P`-equivariant functions.** For two
decompositions `G = P K = P K'` with the same `P` there is `c > 0` with
`∫_K φ(k) dk = c ∫_{K'} φ(k') dk'` for every continuous `φ` with `φ(p x) = δ_P(p) φ(x)`
(both are multiples of the integral over `P\G`).  Proof: with `χ` a cutoff along `P`
(`exists_cutoff`), so that `∫_P (χ φ)(p x) dp = φ(x)`, the integration formula for `G = P K` and
for `G = P K'` gives `c_K ∫_K φ = ∫_G χ φ = c_{K'} ∫_{K'} φ`. -/
theorem exists_integral_K_eq_mul [T2Space G] [SecondCountableTopology G] (J : IwasawaDecomp G)
    (hP : I.P = J.P) :
    ∃ c : ℝ, 0 < c ∧ ∀ φ : G → ℂ, Continuous φ →
      (∀ (p : ↥I.P) (x : G), φ ((p : G) * x) = (I.delta p : ℂ) * φ x) →
      ∫ k : ↥I.K, φ k ∂(Measure.haar : Measure ↥I.K) =
        c * ∫ k : ↥J.K, φ k ∂(Measure.haar : Measure ↥J.K) := by
  obtain ⟨P, K, hPc, hKc, hmul⟩ := I
  obtain ⟨P', K', hPc', hKc', hmul'⟩ := J
  obtain rfl : P = P' := hP
  have : LocallyCompactSpace ↥P := hPc.locallyCompactSpace
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hKc
  have : CompactSpace ↥K' := isCompact_iff_compactSpace.mp hKc'
  obtain ⟨cI, hcI, hI⟩ := integral_eq_mul_integral_compact_integral (G := G) P K hPc hmul
  obtain ⟨cJ, hcJ, hJ⟩ := integral_eq_mul_integral_compact_integral (G := G) P K' hPc hmul'
  obtain ⟨χ, hχ, hχs, hfib⟩ := exists_cutoff ⟨P, K, hPc, hKc, hmul⟩
  refine ⟨cJ / cI, div_pos hcJ hcI, fun φ hφ hφP => ?_⟩
  have h1 := hI _ (hχ.mul hφ) hχs.mul_right
  have h2 := hJ _ (hχ.mul hφ) hχs.mul_right
  have hfib' := hfib φ hφP
  dsimp only at hfib'
  simp only [Pi.mul_apply, hfib'] at h1 h2
  have hcI' : (cI : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcI.ne'
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hcI', mul_comm]
  exact h1.symm.trans h2

omit [MeasurableSpace G] [BorelSpace G] in
/-- **`ρ_K ≤ C ρ_{K'}`** for two decompositions with the same `P`: write `g = p k` with `k ∈ K`;
then `ρ_K(g) = δ_P(p)` and `ρ_{K'}(g) = δ_P(p) ρ_{K'}(k)`, and the continuous positive function
`ρ_{K'}` is bounded below on the compact `K`. -/
theorem rho_le_mul_rho (J : IwasawaDecomp G) (hP : I.P = J.P) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, I.rho g ≤ C * J.rho g := by
  obtain ⟨P, K, hPc, hKc, hmul⟩ := I
  obtain ⟨P', K', hPc', hKc', hmul'⟩ := J
  obtain rfl : P = P' := hP
  set I : IwasawaDecomp G := ⟨P, K, hPc, hKc, hmul⟩
  set J : IwasawaDecomp G := ⟨P, K', hPc', hKc', hmul'⟩
  obtain ⟨k₀, -, hmin⟩ := hKc.exists_isMinOn ⟨1, K.one_mem⟩ J.continuous_rho.continuousOn
  have hm := J.rho_pos k₀
  refine ⟨(J.rho k₀)⁻¹, inv_pos.2 hm, fun g => ?_⟩
  have hg := I.iwP_mul_iwK g
  have hJ : J.rho g = I.delta (I.iwP g) * J.rho (I.iwK g) := by
    conv_lhs => rw [← hg]
    exact J.rho_mul_left (I.iwP g) _
  have hk : J.rho k₀ ≤ J.rho (I.iwK g) := hmin (I.iwK g).property
  change I.delta (I.iwP g) ≤ _
  rw [hJ, ← mul_assoc, mul_comm _ (I.delta _), mul_assoc]
  refine le_mul_of_one_le_right (I.delta_pos _).le ?_
  rw [inv_mul_eq_div, one_le_div hm]
  exact hk

/-- **`Ξ_K ≤ C Ξ_{K'}`** for two decompositions `G = P K = P K'` with the same `P`.  Proof:
`ψ_K(x) = ρ_K(x g)^{1/2} ρ_K(x)^{1/2}` is `δ_P`-equivariant and `Ξ_K(g)` is its normalized
`K`-integral (`ρ_K = 1` on `K`); by `exists_integral_K_eq_mul` this is a constant times its
`K'`-integral, and `ψ_K ≤ C ψ_{K'}` pointwise (`rho_le_mul_rho`). -/
theorem exists_xi_le_mul_xi [T2Space G] [SecondCountableTopology G] (J : IwasawaDecomp G)
    (hP : I.P = J.P) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, I.xi g ≤ C * J.xi g := by
  obtain ⟨c, hc, hint⟩ := I.exists_integral_K_eq_mul J hP
  obtain ⟨C, hC, hρ⟩ := I.rho_le_mul_rho J hP
  set μI : ℝ := ((Measure.haar : Measure ↥I.K) Set.univ).toReal
  set μJ : ℝ := ((Measure.haar : Measure ↥J.K) Set.univ).toReal
  refine ⟨μI⁻¹ * c * C * μJ, by
    have := I.haar_K_toReal_pos; have := J.haar_K_toReal_pos; positivity, fun g => ?_⟩
  -- `ψ_I(x) = √ρ_I(x g) √ρ_I(x)`
  set ψ : G → ℝ := fun x => Real.sqrt (I.rho (x * g)) * Real.sqrt (I.rho x) with hψ
  have hψc : Continuous ψ :=
    (Real.continuous_sqrt.comp (I.continuous_rho.comp (continuous_id.mul continuous_const))).mul
      (Real.continuous_sqrt.comp I.continuous_rho)
  have hψP : ∀ (p : ↥I.P) (x : G), ((ψ ((p : G) * x) : ℝ) : ℂ) = (I.delta p : ℂ) * (ψ x : ℂ) := by
    intro p x
    have hd := (I.delta_pos p).le
    simp only [hψ, mul_assoc, I.rho_mul_left, Real.sqrt_mul hd]
    rw [← Complex.ofReal_mul]
    congr 1
    linear_combination (Real.sqrt (I.rho (x * g)) * Real.sqrt (I.rho x)) * Real.mul_self_sqrt hd
  have hint' := hint (fun x => (ψ x : ℂ)) (Complex.continuous_ofReal.comp hψc) hψP
  rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_mul] at hint'
  have hintR := Complex.ofReal_injective hint'
  -- `Ξ_I(g) = μ_I⁻¹ ∫_K ψ`
  have hxiI : I.xi g = μI⁻¹ * ∫ k : ↥I.K, ψ k ∂Measure.haar := by
    unfold xi
    congr 2
    funext k
    simp [hψ, I.rho_eq_one_of_mem k.property]
  -- `ψ_I ≤ C ψ_J`
  have hle : ∀ x : G, ψ x ≤ C * (Real.sqrt (J.rho (x * g)) * Real.sqrt (J.rho x)) := by
    intro x
    have h1 : Real.sqrt (I.rho (x * g)) ≤ Real.sqrt C * Real.sqrt (J.rho (x * g)) := by
      rw [← Real.sqrt_mul hC.le]; exact Real.sqrt_le_sqrt (hρ _)
    have h2 : Real.sqrt (I.rho x) ≤ Real.sqrt C * Real.sqrt (J.rho x) := by
      rw [← Real.sqrt_mul hC.le]; exact Real.sqrt_le_sqrt (hρ _)
    calc ψ x ≤ (Real.sqrt C * Real.sqrt (J.rho (x * g))) * (Real.sqrt C * Real.sqrt (J.rho x)) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt C * Real.sqrt C) * (Real.sqrt (J.rho (x * g)) * Real.sqrt (J.rho x)) := by
          ring
      _ = _ := by rw [Real.mul_self_sqrt hC.le]
  have hJint : ∫ k : ↥J.K, C * (Real.sqrt (J.rho ((k : G) * g)) * Real.sqrt (J.rho k))
      ∂Measure.haar = C * (μJ * J.xi g) := by
    rw [integral_const_mul]
    congr 1
    unfold xi
    rw [← mul_assoc, mul_inv_cancel₀ J.haar_K_toReal_pos.ne', one_mul]
    congr 1
    funext k
    simp [J.rho_eq_one_of_mem k.property]
  have hmono : ∫ k : ↥J.K, ψ k ∂Measure.haar ≤
      ∫ k : ↥J.K, C * (Real.sqrt (J.rho ((k : G) * g)) * Real.sqrt (J.rho k)) ∂Measure.haar := by
    refine integral_mono ((hψc.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ?_ fun k => hle k
    exact (continuous_const.mul ((Real.continuous_sqrt.comp (J.continuous_rho.comp
      (continuous_subtypeVal.mul continuous_const))).mul (Real.continuous_sqrt.comp
        (J.continuous_rho.comp continuous_subtypeVal)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  rw [hxiI, hintR]
  have hμI := inv_pos.2 I.haar_K_toReal_pos
  calc μI⁻¹ * (c * ∫ k : ↥J.K, ψ k ∂Measure.haar) ≤ μI⁻¹ * (c * (C * (μJ * J.xi g))) := by
        gcongr
        exact hmono.trans_eq hJint
    _ = μI⁻¹ * c * C * μJ * J.xi g := by ring

/-- **Independence of `K`** (BP §1.5, p. 24, remark for special `K`; here any compact `K`):
for two decompositions `G = P K = P K'` with the same `P`, `Ξ_K` and `Ξ_{K'}` are
equivalent: `c Ξ_{K'} ≤ Ξ_K ≤ C Ξ_{K'}`. -/
theorem exists_xi_equiv [T2Space G] [SecondCountableTopology G] (J : IwasawaDecomp G)
    (hP : I.P = J.P) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g : G, c * J.xi g ≤ I.xi g ∧ I.xi g ≤ C * J.xi g := by
  obtain ⟨C, hC, h⟩ := I.exists_xi_le_mul_xi J hP
  obtain ⟨C', hC', h'⟩ := J.exists_xi_le_mul_xi I hP.symm
  refine ⟨C'⁻¹, C, inv_pos.2 hC', hC, fun g => ⟨?_, h g⟩⟩
  rw [inv_mul_le_iff₀ hC']
  exact h' g

end IwasawaDecomp

/-! ## 3. The case of an open subgroup `K` -/

namespace IwasawaPair

variable {G : Type*} [Group G] [TopologicalSpace G] (I : IwasawaPair G)

theorem isOpen_KP : IsOpen (I.KP : Set ↥I.P) :=
  I.isOpen_K.preimage continuous_subtypeVal

variable [IsTopologicalGroup G]

theorem isClopen_KP : IsClopen (I.KP : Set ↥I.P) :=
  ⟨Subgroup.isClosed_of_isOpen _ I.isOpen_KP, I.isOpen_KP⟩

variable [LocallyCompactSpace G]

theorem isLocallyConstant_rho : IsLocallyConstant I.rho :=
  isLocallyConstant_of_mul_right_invariant I.isOpen_K fun _ _ hk => I.rho_mul_right hk

variable [MeasurableSpace G] [BorelSpace G]

/-- `0 < μ_P(P ∩ K)` (`P ∩ K` is open, nonempty and compact in `P`). -/
theorem haar_KP_real_pos : 0 < (Measure.haar : Measure ↥I.P).real (I.KP : Set ↥I.P) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (I.isOpen_KP.measure_pos _ ⟨1, I.KP.one_mem⟩).ne'
    I.isCompact_KP.measure_lt_top.ne

/-- **The fibre integral for the indicator of `K`**: for `φ` with `φ(p x) = δ_P(p) φ(x)`,
`∫_P (1_K φ)(p x) dp = μ_P(P ∩ K) φ(x)` (`IwasawaDecomp.integral_cutoff_mul` for `χ = 1_K`;
`δ_P = 1` on `P ∩ K`). -/
theorem integral_indicator_K_mul {φ : G → ℂ}
    (hφP : ∀ (p : ↥I.P) (x : G), φ ((p : G) * x) = (I.delta p : ℂ) * φ x) (x : G) :
    ∫ p : ↥I.P, (I.K : Set G).indicator φ ((p : G) * x) ∂Measure.haar =
      ((Measure.haar : Measure ↥I.P).real (I.KP : Set ↥I.P) : ℂ) * φ x := by
  classical
  set χ : G → ℂ := (I.K : Set G).indicator 1 with hχdef
  have hK : IsClopen (I.K : Set G) := ⟨I.K.isClosed_of_isOpen I.isOpen_K, I.isOpen_K⟩
  have hχ : Continuous χ :=
    continuous_indicator (by simp [hK.frontier_eq]) continuous_one.continuousOn
  have hχs : HasCompactSupport χ :=
    HasCompactSupport.intro I.isCompact_K fun x hx => Set.indicator_of_notMem hx _
  have hχK : ∀ x, ∀ k ∈ I.K, χ (x * k) = χ x := fun x k hk => by
    simp only [hχdef, Set.indicator_apply, SetLike.mem_coe, I.K.mul_mem_cancel_right hk,
      Pi.one_apply]
  have h1 : ∀ y, (I.K : Set G).indicator φ y = χ y * φ y := fun y => by
    simp only [hχdef, Set.indicator_apply, Pi.one_apply, ite_mul, one_mul, zero_mul]
  have h2 : (fun p : ↥I.P => χ p * (I.delta p : ℂ)) =
      (I.KP : Set ↥I.P).indicator fun _ => (1 : ℂ) := by
    ext p
    by_cases hp : (p : G) ∈ I.K
    · simp [hχdef, Subgroup.mem_subgroupOf, hp, I.delta_eq_one_of_mem p hp]
    · simp [hχdef, Subgroup.mem_subgroupOf, hp]
  simp_rw [h1]
  rw [I.integral_cutoff_mul hχ hχs hχK hφP x, h2,
    integral_indicator_const _ I.isOpen_KP.measurableSet, Complex.real_smul, mul_one]

end IwasawaPair


end GSpinGGP
