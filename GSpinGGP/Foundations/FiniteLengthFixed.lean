/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.SmoothRepresentations
import Mathlib.RingTheory.FiniteLength

/-!
# A compact open subgroup seeing every subrepresentation of a smooth representation of finite length

For a smooth representation `ρ` of a group with small compact open subgroups which has a
composition series (finite length, in Mathlib's sense `IsFiniteLength k[G] ρ.asModule`), there is
one compact open subgroup `K` such that every nonzero subrepresentation has a nonzero `K`-fixed
vector (`Representation.exists_compactOpen_fixed_of_isFiniteLength`).

Proof: for each step `V_i ⋖ V_{i+1}` of the composition series pick `x_i ∈ V_{i+1} \ V_i`, fixed by
a compact open `K_i`, and let `K = ⋂ K_i`. If `W ≠ 0` and `i` is least with `W ∩ V_{i+1} ≠ 0`, then
`V_{i+1} = V_i ⊕ (W ∩ V_{i+1})`, and the second component of `x_i` is a nonzero `K`-fixed vector of
`W` (`Representation.exists_fixed_of_covBy`).

* `GSpinGGP.isAdmissible_iff_isAdmissible_smoothRep`: a unitary representation is admissible
  (`π^K` finite-dimensional for every compact open `K`) iff its smooth part `π^∞` is an admissible
  representation.
* `GSpinGGP.UnitaryRep.exists_fixed_of_isFiniteLength`: the statement above for `π^∞`, in the
  form used by `exists_decomp_of_admissible_finLength`.
-/

open Topology


namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- The key step: `A ⋖ B`, `x ∈ B \ A` fixed by `K`, `W ⊓ A = ⊥`, `W ⊓ B ≠ ⊥` ⇒ `W` has a nonzero
`K`-fixed vector (the `W`-component of `x` in `B = A ⊕ (W ⊓ B)`). -/
theorem exists_fixed_of_covBy {ρ : Representation k G V} {A B W : Subrepresentation ρ}
    (hAB : A ⋖ B) {x : V} (hxB : x ∈ B) (hxA : x ∉ A) {K : Subgroup G} (hx : ∀ g ∈ K, ρ g x = x)
    (hWA : W ⊓ A = ⊥) (hWB : W ⊓ B ≠ ⊥) : ∃ w ∈ W, w ≠ 0 ∧ ∀ g ∈ K, ρ g w = w := by
  have hle : A ≤ A ⊔ (W ⊓ B) := le_sup_left
  have hle' : A ⊔ (W ⊓ B) ≤ B := sup_le hAB.le inf_le_right
  have hne : A ⊔ (W ⊓ B) ≠ A := by
    intro h
    apply hWB
    have h1 : W ⊓ B ≤ A := h ▸ le_sup_right
    exact le_bot_iff.1 (hWA ▸ le_inf inf_le_left h1)
  have hEq : A ⊔ (W ⊓ B) = B := (hAB.eq_or_eq hle hle').resolve_left hne
  have hx' : x ∈ (A ⊔ (W ⊓ B)).toSubmodule := by rw [hEq]; exact hxB
  obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.1 hx'
  have hwW : w ∈ W := hw.1
  refine ⟨w, hwW, fun h0 => hxA ?_, fun g hg => ?_⟩
  · subst h0
    simpa using ha
  have hgx := hx g hg
  rw [map_add] at hgx
  have hd : ρ g w - w ∈ (W ⊓ A).toSubmodule := by
    refine ⟨W.toSubmodule.sub_mem (W.apply_mem_toSubmodule g hwW) hwW, ?_⟩
    have : ρ g w - w = a - ρ g a := by
      rw [sub_eq_sub_iff_add_eq_add]
      rw [add_comm (ρ g w), hgx, add_comm]
    rw [this]
    exact A.toSubmodule.sub_mem ha (A.apply_mem_toSubmodule g ha)
  rw [hWA] at hd
  exact sub_eq_zero.1 ((Submodule.mem_bot k).1 hd)

/-- An irreducible representation has finite length (the composition series `0 ⊂ V`). -/
theorem IsIrreducible.isFiniteLength {ρ : Representation k G V} (h : ρ.IsIrreducible) :
    IsFiniteLength (MonoidAlgebra k G) ρ.asModule := by
  have := (irreducible_iff_isSimpleModule_asModule ρ).1 h
  have : IsSimpleModule (MonoidAlgebra k G) (ρ.asModule ⧸ (⊥ : Submodule (MonoidAlgebra k G) ρ.asModule)) :=
    IsSimpleModule.congr (Submodule.quotEquivOfEqBot ⊥ rfl)
  exact .of_simple_quotient (N := ⊥) (.of_subsingleton)

variable [TopologicalSpace G]

/-- For a smooth `ρ` with a composition series `s` (`s 0 = ⊥`, `s n = ⊤`, consecutive terms
covering each other in the lattice of subrepresentations), some compact open `K` is such that
every nonzero subrepresentation has a nonzero `K`-fixed vector. -/
theorem exists_compactOpen_fixed_of_covBy_chain [IsTopologicalGroup G]
    (hG : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U)
    (ρ : Representation k G V) [ρ.IsSmooth] {n : ℕ} (s : Fin (n + 1) → Subrepresentation ρ)
    (h0 : s 0 = ⊥) (hl : s (Fin.last n) = ⊤) (hs : ∀ i : Fin n, s i.castSucc ⋖ s i.succ) :
    ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧
      ∀ W : Subrepresentation ρ, W ≠ ⊥ → ∃ w ∈ W, w ≠ 0 ∧ ∀ g ∈ K, ρ g w = w := by
  have hx : ∀ i : Fin n, ∃ x, x ∈ s i.succ ∧ x ∉ s i.castSucc := fun i =>
    IsConcreteLE.exists_of_lt (hs i).lt
  choose x hxB hxA using hx
  have hK : ∀ i, ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧
      (K : Set G) ⊆ ρ.stabilizer (x i) := fun i =>
    hG _ ((IsSmooth.isOpen_stabilizer (ρ := ρ) (x i)).mem_nhds (ρ.stabilizer (x i)).one_mem)
  choose K hKo hKc hKs using hK
  obtain ⟨K₀, hK₀o, hK₀c, -⟩ := hG Set.univ Filter.univ_mem
  refine ⟨K₀ ⊓ ⨅ i, K i, ?_, ?_, fun W hW => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hK₀o.inter (isOpen_iInter_of_finite fun i => hKo i)
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hK₀c.inter_right (isClosed_iInter fun i => Subgroup.isClosed_of_isOpen _ (hKo i))
  have key : ∀ m (hm : m ≤ n), W ⊓ s ⟨m, Nat.lt_succ_of_le hm⟩ ≠ ⊥ →
      ∃ w ∈ W, w ≠ 0 ∧ ∀ g ∈ K₀ ⊓ ⨅ i, K i, ρ g w = w := by
    intro m
    induction m with
    | zero =>
      intro _ h
      exact absurd (by rw [show (⟨0, _⟩ : Fin (n + 1)) = 0 from rfl, h0, inf_bot_eq]) h
    | succ m ih =>
      intro hm h
      by_cases h' : W ⊓ s ⟨m, by omega⟩ = ⊥
      · refine exists_fixed_of_covBy (hs ⟨m, hm⟩) (hxB ⟨m, hm⟩) (hxA ⟨m, hm⟩) (fun g hg => ?_) h' h
        have hg' : g ∈ K ⟨m, hm⟩ := (Subgroup.mem_iInf.1 hg.2) ⟨m, hm⟩
        exact Representation.mem_stabilizer.1 (hKs ⟨m, hm⟩ hg')
      · exact ih (by omega) h'
  refine key n le_rfl ?_
  rw [show (⟨n, _⟩ : Fin (n + 1)) = Fin.last n from rfl, hl, inf_top_eq]
  exact hW

/-- **A smooth representation of finite length** (`IsFiniteLength k[G] ρ.asModule`): some compact
open `K` is such that every nonzero subrepresentation has a nonzero `K`-fixed vector. -/
theorem exists_compactOpen_fixed_of_isFiniteLength [IsTopologicalGroup G]
    (hG : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U)
    (ρ : Representation k G V) [ρ.IsSmooth] (hfin : IsFiniteLength (MonoidAlgebra k G) ρ.asModule) :
    ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧
      ∀ W : Subrepresentation ρ, W ≠ ⊥ → ∃ w ∈ W, w ≠ 0 ∧ ∀ g ∈ K, ρ g w = w := by
  obtain ⟨c, hc0, hcl⟩ := isFiniteLength_iff_exists_compositionSeries.1 hfin
  let e := (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).symm
  refine exists_compactOpen_fixed_of_covBy_chain hG ρ (fun i => e (c i)) ?_ ?_ fun i => ?_
  · change e c.head = ⊥
    rw [hc0, map_bot]
  · change e c.last = ⊤
    rw [hcl, map_top]
  · exact (apply_covBy_apply_iff e).2 (c.step i)

end Representation

namespace GSpinGGP

variable {G : Type} [Group G] [TopologicalSpace G]

/-- `π^∞` is a smooth representation (Tau Ceti's instance for `Representation.smoothVectors`,
restated for `smoothRep`, whose carrier `smoothVectors π` instance search does not unfold). -/
instance isSmooth_smoothRep [SeparatelyContinuousMul G] (π : UnitaryRep G) :
    (smoothRep π).IsSmooth :=
  inferInstanceAs π.toRepresentation.smoothVectors.toRepresentation.IsSmooth

variable [IsTopologicalGroup G]

/-- `π` is admissible iff `π^∞` is an admissible representation (`(π^∞)^K = π^K` for `K` open,
`invariantsSmoothEquiv`). -/
theorem isAdmissible_iff_isAdmissible_smoothRep (π : UnitaryRep G) :
    IsAdmissible π ↔ (smoothRep π).IsAdmissible := by
  refine ⟨fun h => ⟨inferInstance, fun K hKo hKc => ?_⟩, fun h K hKo hKc => ?_⟩
  · have := h K hKo hKc
    exact (invariantsSmoothEquiv π hKo).symm.finiteDimensional
  · have := h.2 K hKo hKc
    exact (invariantsSmoothEquiv π hKo).finiteDimensional

/-- **If `π^∞` has finite length**, some compact open `K` is such that every nonzero invariant
subspace of `π^∞` meets `π^K`. -/
theorem UnitaryRep.exists_fixed_of_isFiniteLength
    (hG : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U)
    (τ : UnitaryRep G) (hfin : IsFiniteLength (MonoidAlgebra ℂ G) (smoothRep τ).asModule) :
    ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧
      ∀ X : Submodule ℂ τ.H, X ≤ smoothVectors τ → (∀ g, ∀ v ∈ X, τ.ρ g v ∈ X) →
        X ≠ ⊥ → X ⊓ fixedSpace τ K ≠ ⊥ := by
  obtain ⟨K, hKo, hKc, hK⟩ :=
    Representation.exists_compactOpen_fixed_of_isFiniteLength hG (smoothRep τ) hfin
  refine ⟨K, hKo, hKc, fun X hXs hXi hX0 h => ?_⟩
  let R : Subrepresentation (smoothRep τ) :=
    ⟨X.comap (smoothVectors τ).subtype, fun g x hx => hXi g x hx⟩
  have hR : R ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX0
    intro hR
    have : (⟨x, hXs hx⟩ : ↥(smoothVectors τ)) ∈ R.toSubmodule := hx
    rw [hR] at this
    exact hx0 (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 this))
  obtain ⟨w, hwR, hw0, hwK⟩ := hK R hR
  have hmem : (w : τ.H) ∈ X ⊓ fixedSpace τ K :=
    ⟨hwR, fun g hg => congrArg Subtype.val (hwK g hg)⟩
  rw [h] at hmem
  exact hw0 (Subtype.ext ((Submodule.mem_bot ℂ).1 hmem))

end GSpinGGP
