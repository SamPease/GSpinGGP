/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OrthDecomp
import GSpinGGP.TraceFormula.InducedMultiplicity

/-!
# The decomposition hypothesis of `hc_vMult_eq_mult_parInd_of_decomp`

For a unitary representation `τ` of `G(F)` which is admissible and such that, for some compact open
`K`, every nonzero invariant subspace of `τ^∞` has a nonzero `K`-fixed vector (which holds when
`τ^∞` is admissible of finite length, see `Foundations/OrthDecomp.lean`), `τ` decomposes into
finitely many irreducible unitary representations `π_i` with `θ_τ = Σ_i θ_{π_i}` on `G_reg(F)` and
`m(τ) = Σ_i m(π_i)` (`exists_decomp_of_admissible_finLength`).  Hence
`hc_vMult_eq_mult_parInd_of_admissible_finLength`: the conclusion of `hc_vMult_eq_mult_parInd`
from linear independence of characters (`CharLinIndep`) and that hypothesis for `i_P^G(σ)`.

For `i_P^G(σ)` the hypothesis follows from finite length of the smooth representation on its
smooth vectors (`UnitaryRep.exists_fixed_of_isFiniteLength`), and admissibility of `i_P^G(σ)` from
admissibility of `σ` (`GGPData.isAdmissible_parInd`); the assembled statement is
`hc_vMult_eq_mult_parInd_of_isAdmissible_isFiniteLength` (`TraceFormula/ParIndFiniteLength.lean`).
Finite length is printed for the smooth induction `i_P^G(σ^∞)` (W. Casselman, *Introduction to
the theory of admissible representations of p-adic reductive groups*, 1995 notes, Corollary of the
Corollary 6.3.8, p. 60), which is not identified here with the smooth vectors of `i_P^G(σ)`.
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- For `π` irreducible, `charG d π` is continuous on `G_reg(F)` (Harish-Chandra's theorem
`hc_character_exists_admissible` for the irreducible admissible `π^∞`). -/
theorem continuousOn_charG_of_isIrreducible (d : GGPData F) {π : UnitaryRep ↥d.G}
    (hπ : π.IsIrreducible) : ContinuousOn (charG d π) (regularSet d.G d.lie) := by
  have hS : {x : ↥d.G | hcDisc d x ≠ 0} = regularSet d.G d.lie :=
    Set.ext fun x => hcDisc_ne_zero_iff_mem_regularSet d x
  obtain ⟨hirr, hadm⟩ := smoothRep_isIrreducible_isAdmissible d hπ
  obtain ⟨θ, hθ, hcont⟩ := hc_character_exists_admissible d (smoothRep π) hirr hadm
  rw [isCharacterOf_smoothRep] at hθ
  rw [charG_eq_characterOn]
  exact (characterOn_spec π _ ⟨θ, hθ, hS ▸ hcont⟩).2

/-- **Characters add on `G_reg(F)` when traces add.**  If `tr τ(f) = Σ_i tr σ_i(f)` for every
test function and the `σ_i` are irreducible, then `θ_τ = Σ_i θ_{σ_i}` on `G_reg(F)`: the sum is a
character of `τ` continuous on `G_reg(F)`, so `charG d τ` is one too, and two such agree on the
open set `G_reg(F)` (`eqOn_of_integral_mul_eq`). -/
theorem charG_eqOn_sum_of_traceOf (d : GGPData F) (τ : UnitaryRep ↥d.G) {ι : Type} [Fintype ι]
    (σ : ι → UnitaryRep ↥d.G) (hσ : ∀ i, (σ i).IsIrreducible)
    (htr : ∀ f ∈ testFunctions ↥d.G, traceOf τ f = ∑ i, traceOf (σ i) f) :
    Set.EqOn (charG d τ) (∑ i, charG d (σ i)) (regularSet d.G d.lie) := by
  have hS : {x : ↥d.G | hcDisc d x ≠ 0} = regularSet d.G d.lie :=
    Set.ext fun x => hcDisc_ne_zero_iff_mem_regularSet d x
  have hopen : IsOpen (regularSet d.G d.lie) := hS ▸ (hc_regular_open_dense_conull d).1
  set θ : ↥d.G → ℂ := ∑ i, charG d (σ i)
  have hchar : ∀ i, IsCharacterOf (σ i) (charG d (σ i)) := fun i =>
    isCharacterOf_charG_of_isIrreducible d (hσ i)
  have hli : LocallyIntegrable θ (Measure.haar : Measure ↥d.G) :=
    locallyIntegrable_finsetSum' _ fun i _ => (hchar i).1
  have hθc : ContinuousOn θ (regularSet d.G d.lie) := by
    have : θ = fun x => ∑ i, charG d (σ i) x := by
      funext x
      simp [θ, Finset.sum_apply]
    rw [this]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_charG_of_isIrreducible d (hσ i)
  have hθ : IsCharacterOf τ θ := by
    refine ⟨hli, fun f hf => ?_⟩
    have hint : ∀ i, Integrable (fun x => charG d (σ i) x * f x)
        (Measure.haar : Measure ↥d.G) := fun i =>
      (hchar i).1.integrable_smul_right_of_hasCompactSupport hf.1.continuous hf.2
    simp_rw [θ, Finset.sum_apply, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => hint i, htr f hf]
    exact Finset.sum_congr rfl fun i _ => (hchar i).2 f hf
  have hτ := characterOn_spec τ (regularSet d.G d.lie) ⟨θ, hθ, hθc⟩
  rw [← charG_eq_characterOn] at hτ
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have := subgroup_sigmaCompactSpace_of_isClosed F d.ambient d.G d.isClosed_G
  have := subgroup_secondCountableTopology F d.ambient d.G
  refine eqOn_of_integral_mul_eq hτ.1.1 hli (fun f hf hcs => ?_) hopen hτ.2 hθc
  rw [hτ.1.2 f ⟨hf, hcs⟩, hθ.2 f ⟨hf, hcs⟩]

/-- **The decomposition hypothesis for an admissible `τ` of finite length**, in the form: some
compact open `K` such that every nonzero invariant subspace of `τ^∞` has a nonzero `K`-fixed
vector. -/
theorem exists_decomp_of_admissible_finLength (ψ : NontrivialAddChar F) (d : GGPData F)
    (τ : UnitaryRep ↥d.G) (hadm : IsAdmissible τ)
    (hK : ∃ K : Subgroup ↥d.G, IsOpen (K : Set ↥d.G) ∧ IsCompact (K : Set ↥d.G) ∧
      ∀ X : Submodule ℂ τ.H, X ≤ smoothVectors τ → (∀ g, ∀ v ∈ X, τ.ρ g v ∈ X) →
        X ≠ ⊥ → X ⊓ fixedSpace τ K ≠ ⊥) :
    ∃ (n : ℕ) (π : Fin n → UnitaryRep ↥d.G), (∀ i, (π i).IsIrreducible) ∧
      Set.EqOn (charG d τ) (∑ i, charG d (π i)) (regularSet d.G d.lie) ∧
      mult ψ d τ = ∑ i, mult ψ d (π i) := by
  obtain ⟨K, hKo, hKc, hK⟩ := hK
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have hG := exists_compactOpenSubgroup_subset (G₀ := ↥d.G)
  have hvd : ∀ N ∈ 𝓝 (1 : ↥d.G), ∃ K : Subgroup ↥d.G, IsOpen (K : Set ↥d.G) ∧ (K : Set ↥d.G) ⊆ N :=
    fun N hN => (hG N hN).imp fun _ h => ⟨h.1, h.2.2⟩
  obtain ⟨n, π, hπ, htr, hmult⟩ := τ.exists_decomp_traceOf_multiplicity hG hadm hKo hKc
    (τ.inf_fixedSpace_ne_bot_of_smooth hvd K hK) d.H (d.xi ψ.toAddChar)
  refine ⟨n, π, hπ, charG_eqOn_sum_of_traceOf d τ π hπ htr, ?_⟩
  simp only [mult_eq_multiplicity]
  exact hmult

/-- **`hc_vMult_eq_mult_parInd` from two inputs**: linear independence of characters
(`CharLinIndep`), and admissibility of `i_P^G(σ)` together with a compact open `K` such that every
nonzero invariant subspace of the smooth vectors of `i_P^G(σ)` has a nonzero `K`-fixed vector
(a consequence of finite length, see the module docstring). -/
theorem hc_vMult_eq_mult_parInd_of_admissible_finLength (ψ : NontrivialAddChar F)
    (d : GGPData F) (η : CentralCharOn d) (D : d.ParIndData) (hlin : CharLinIndep d)
    (hadm : IsAdmissible (d.parInd D))
    (hK : ∃ K : Subgroup ↥d.G, IsOpen (K : Set ↥d.G) ∧ IsCompact (K : Set ↥d.G) ∧
      ∀ X : Submodule ℂ (d.parInd D).H, X ≤ smoothVectors (d.parInd D) →
        (∀ g, ∀ v ∈ X, (d.parInd D).ρ g v ∈ X) → X ≠ ⊥ → X ⊓ fixedSpace (d.parInd D) K ≠ ⊥)
    (P : VirtualTemp d η)
    (hP : Set.EqOn (vChar d P) (charG d (d.parInd D)) (regularSet d.G d.lie)) :
    vMult ψ d P = ((mult ψ d (d.parInd D)).toNat : ℂ) := by
  exact hc_vMult_eq_mult_parInd_of_decomp ψ d η D hlin
    (exists_decomp_of_admissible_finLength ψ d (d.parInd D) hadm hK) P hP

/-- **The finiteness hypothesis holds for irreducible representations**: an irreducible unitary
`τ` is admissible (Cartier's Corollary 2.3), and for any compact open `K` with `τ^K ≠ 0`, every
nonzero invariant subspace of `τ^∞` meets `τ^K` (`τ^∞` is irreducible). -/
theorem isAdmissible_finLength_of_isIrreducible (d : GGPData F) {τ : UnitaryRep ↥d.G}
    (hτ : τ.IsIrreducible) :
    IsAdmissible τ ∧ ∃ K : Subgroup ↥d.G, IsOpen (K : Set ↥d.G) ∧ IsCompact (K : Set ↥d.G) ∧
      ∀ X : Submodule ℂ τ.H, X ≤ smoothVectors τ → (∀ g, ∀ v ∈ X, τ.ρ g v ∈ X) →
        X ≠ ⊥ → X ⊓ fixedSpace τ K ≠ ⊥ := by
  obtain ⟨hdense, hadm⟩ := cartier_smoothVectors_dense_admissible d τ hτ
  have hirr := (smoothRep_isIrreducible_isAdmissible d hτ).1
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have := hτ.1
  refine ⟨fun K hKo hKc => ?_, ?_⟩
  · have := hadm.2 K hKo hKc
    exact (invariantsSmoothEquiv τ hKo).finiteDimensional
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (smoothVectors_ne_bot_of_dense hdense)
  obtain ⟨U, hUo, hU⟩ := (mem_smoothVectors_iff τ).1 hv
  obtain ⟨K, hKo, hKc, hKU⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _
    (hUo.mem_nhds U.one_mem)
  refine ⟨K, hKo, hKc, fun X hXs hXi hX0 h => hv0 ?_⟩
  let R : Subrepresentation (smoothRep τ) :=
    ⟨X.comap (smoothVectors τ).subtype, fun g x hx => hXi g x hx⟩
  have hR : R ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX0
    intro hR
    have : (⟨x, hXs hx⟩ : ↥(smoothVectors τ)) ∈ R.toSubmodule := hx
    rw [hR] at this
    exact hx0 (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 this))
  have hRtop : R = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top R).resolve_left hR
  have hvX : v ∈ X := by
    have : (⟨v, hv⟩ : ↥(smoothVectors τ)) ∈ R.toSubmodule := by
      rw [hRtop]
      exact Submodule.mem_top
    exact this
  have : v ∈ X ⊓ fixedSpace τ K := ⟨hvX, fun k hk => hU k (hKU hk)⟩
  rw [h] at this
  exact (Submodule.mem_bot ℂ).1 this

end GSpinGGP
