/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.EllipticRepresentations
import GSpinGGP.GGP.UnitaryCharacters
import GSpinGGP.GGP.MultOne
import GSpinGGP.Foundations.CharacterIndependence

/-!
# The multiplicity of an induced representation from a decomposition

A reduction of `hc_vMult_eq_mult_parInd` (`TraceFormula/ParIndSmoothFiniteLength.lean`) to two
inputs, both stated as explicit hypotheses (the first is proved, `charLinIndep`; the reduction
with only the second as hypothesis is `hc_vMult_eq_mult_parInd_of_decomp'`):

* `CharLinIndep d`: the linear independence of the characters of inequivalent
  irreducible admissible representations (Casselman, *Introduction to the theory of admissible
  representations of `p`-adic reductive groups*, 1995 notes, Prop. 2.3.1, p. 25; Renard III.1.13),
  in the form "a vanishing linear relation between traces has vanishing coefficient sums on every
  isomorphism class of smooth parts";
* a finite decomposition of `τ` (for `hc_vMult_eq_mult_parInd`: of `i_P^G(σ)`) into irreducible
  unitary representations `π_i` at the level of characters on `G_reg(F)` and of multiplicities.

Main result, `vMult_eq_toNat_mult_of_decomp`: if `θ_Π = θ_τ = Σ_i θ_{π_i}` on `G_reg(F)` and
`m(τ) = Σ_i m(π_i)`, then `m(Π) = m(τ)` (through `ℕ∞.toNat`).  Proof: integrating against test
functions (`G_reg(F)` is conull, `hc_regular_open_dense_conull`; characters of irreducible
representations exist, `hc_character_exists_admissible`) gives `Σ_c a_c tr π_c = Σ_i tr π_i`;
linear independence then matches every `π_i` with some `π_c` of the same smooth class, so
`m(π_i) = m(π_c) ≤ 1` (`emoryTakeda_mult_le_one`), and the coefficients of `Π` sum, class by class,
to the number of `π_i` in that class (`sum_mul_toNat_mult_eq_zero`).  The constituents `π_i` are
only assumed irreducible, not tempered: their temperedness is not needed.
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

open Classical in
/-- **Linear independence of characters, grouped by isomorphism classes** (Casselman 1995 notes,
Prop. 2.3.1, p. 25, citing Jacquet–Langlands, Lemma 7.1: "If {π1, π2, . . . , πn} is a set of
inequivalent irreducible admissible representations of G, then the functionals
{chπ1, . . . , chπn} are linearly independent"; Renard III.1.13, for any totally disconnected
group).  For a finite family `(ρ_j)` of irreducible unitary representations of `G(F)` and
coefficients `b_j` with `Σ_j b_j tr ρ_j(f) = 0` for every test function `f`, the coefficients add
up to `0` on every isomorphism class of the smooth parts `ρ_j^∞`.
It follows from Casselman's statement applied to one representative of each class, since
`ρ_j^∞` is irreducible admissible (`smoothRep_isIrreducible_isAdmissible`) and
`tr ρ_j(f) = tr ρ_j^∞(f)` (`traceOf_smoothRep`), together with the invariance of the trace under
isomorphisms of smooth representations (`Representation.traceOf_eq_of_equiv`).
Proved below (`charLinIndep`), from `sum_filter_equiv_eq_zero_of_sum_traceOf`
(`Foundations/CharacterIndependence`); no literature assumption beyond Cartier's theorem (through
`smoothRep_isIrreducible_isAdmissible`) is used. -/
def CharLinIndep (d : GGPData F) : Prop :=
  ∀ (J : Type) [Fintype J] (ρ : J → UnitaryRep ↥d.G), (∀ j, (ρ j).IsIrreducible) →
    ∀ b : J → ℂ, (∀ f ∈ testFunctions ↥d.G, ∑ j, b j * traceOf (ρ j) f = 0) →
    ∀ j₀, ∑ j ∈ Finset.univ.filter
      (fun j => Nonempty (Representation.Equiv (smoothRep (ρ j)) (smoothRep (ρ j₀)))), b j = 0

/-- For `π` irreducible, `charG d π` is a character of `π` (`hc_character_of_isIrreducible`:
Harish-Chandra's theorem for the irreducible admissible `π^∞`, whose characters are those of
`π`). -/
theorem isCharacterOf_charG_of_isIrreducible (d : GGPData F) {π : UnitaryRep ↥d.G}
    (hπ : π.IsIrreducible) : IsCharacterOf π (charG d π) := by
  rw [charG_eq_characterOn]
  exact (hc_character_of_isIrreducible d π hπ).1

/-- For `π` irreducible, `charG d π` is continuous on `G_reg(F)` (`hc_character_of_isIrreducible`).
-/
theorem continuousOn_charG_of_isIrreducible (d : GGPData F) {π : UnitaryRep ↥d.G}
    (hπ : π.IsIrreducible) : ContinuousOn (charG d π) (regularSet d.G d.lie) := by
  rw [charG_eq_characterOn]
  exact (hc_character_of_isIrreducible d π hπ).2

/-- `m(π)` depends only on the isomorphism class of the smooth representation `π^∞`. -/
theorem mult_eq_of_equiv_smoothRep (ψ : NontrivialAddChar F) (d : GGPData F)
    {π π' : UnitaryRep ↥d.G} (e : Representation.Equiv (smoothRep π) (smoothRep π')) :
    mult ψ d π = mult ψ d π' := by
  rw [mult_eq_multiplicity, mult_eq_multiplicity, ← multiplicity_smoothRep,
    ← multiplicity_smoothRep]
  exact Representation.formMultiplicity_eq_of_equiv e _ _

open Classical in
/-- **Grouping by classes.** If the coefficients `b_j` add up to `0` on every isomorphism class of
the smooth parts `ρ_j^∞`, then `Σ_j b_j m(ρ_j) = 0`, since `m(ρ_j)` is constant on each class
(`mult_eq_of_equiv_smoothRep`). -/
theorem sum_mul_toNat_mult_eq_zero (ψ : NontrivialAddChar F) (d : GGPData F) {J : Type}
    [Fintype J] (ρ : J → UnitaryRep ↥d.G) (b : J → ℂ)
    (hE : ∀ j₀, ∑ j ∈ Finset.univ.filter
      (fun j => Nonempty (Representation.Equiv (smoothRep (ρ j)) (smoothRep (ρ j₀)))), b j = 0) :
    ∑ j, b j * ((mult ψ d (ρ j)).toNat : ℂ) = 0 := by
  have hr : Equivalence fun j j₀ : J =>
      Nonempty (Representation.Equiv (smoothRep (ρ j)) (smoothRep (ρ j₀))) :=
    ⟨fun j => ⟨Representation.Equiv.refl (smoothRep (ρ j))⟩,
      fun {x y} h => h.elim fun φ => ⟨Representation.Equiv.symm (ρ := smoothRep (ρ x))
        (σ := smoothRep (ρ y)) φ⟩,
      fun {x y z} h₁ h₂ => h₁.elim fun φ => h₂.elim fun φ' =>
        ⟨Representation.Equiv.trans (ρ := smoothRep (ρ x)) (σ := smoothRep (ρ y))
          (τ := smoothRep (ρ z)) φ φ'⟩⟩
  let s : Setoid J := ⟨_, hr⟩
  rw [← Finset.sum_fiberwise Finset.univ (Quotient.mk s)]
  refine Finset.sum_eq_zero fun x _ => ?_
  have hfil : Finset.univ.filter (fun j => Quotient.mk s j = x) = Finset.univ.filter
      (fun j => Nonempty (Representation.Equiv (smoothRep (ρ j)) (smoothRep (ρ x.out)))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    conv_lhs => rw [← Quotient.out_eq x]
    exact Quotient.eq (r := s)
  rw [hfil]
  have hc : ∀ j ∈ Finset.univ.filter
      (fun j => Nonempty (Representation.Equiv (smoothRep (ρ j)) (smoothRep (ρ x.out)))),
      b j * ((mult ψ d (ρ j)).toNat : ℂ) = b j * ((mult ψ d (ρ x.out)).toNat : ℂ) := by
    intro j hj
    obtain ⟨φ⟩ : Nonempty (Representation.Equiv (smoothRep (ρ j)) (smoothRep (ρ x.out))) :=
      (Finset.mem_filter.1 hj).2
    have h : mult ψ d (ρ j) = mult ψ d (ρ x.out) := mult_eq_of_equiv_smoothRep ψ d φ
    rw [h]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, hE x.out, zero_mul]

/-- **`m(Π) = m(τ)` from a finite decomposition of `τ`** (the argument of
`hc_vMult_eq_mult_parInd`, for any unitary `τ`).  Let `π_1, …, π_k` be irreducible unitary
representations with `θ_τ = Σ_i θ_{π_i}` on `G_reg(F)` and `m(τ) = Σ_i m(π_i)`.  If a virtual
tempered representation `Π` has `θ_Π = θ_τ` on `G_reg(F)`, then `m(Π) = m(τ)`, given linear
independence of characters (`CharLinIndep`).  No finiteness of `m(τ)` is assumed: it follows,
since every `π_i` has the smooth class of a tempered constituent of `Π`, whose multiplicity is
at most one (`emoryTakeda_mult_le_one`). -/
theorem vMult_eq_toNat_mult_of_decomp (ψ : NontrivialAddChar F) (d : GGPData F)
    {η : CentralCharOn d} (hlin : CharLinIndep d) (τ : UnitaryRep ↥d.G) {ι : Type} [Fintype ι]
    (π : ι → UnitaryRep ↥d.G) (hπ : ∀ i, (π i).IsIrreducible)
    (hchar : Set.EqOn (charG d τ) (∑ i, charG d (π i)) (regularSet d.G d.lie))
    (hmult : mult ψ d τ = ∑ i, mult ψ d (π i)) (P : VirtualTemp d η)
    (hP : Set.EqOn (vChar d P) (charG d τ) (regularSet d.G d.lie)) :
    vMult ψ d P = ((mult ψ d τ).toNat : ℂ) := by
  classical
  -- `G_reg(F)` is conull
  have hS : {x : ↥d.G | hcDisc d x ≠ 0} = regularSet d.G d.lie :=
    Set.ext fun x => hcDisc_ne_zero_iff_mem_regularSet d x
  have hae : ∀ᵐ x ∂(Measure.haar : Measure ↥d.G), x ∈ regularSet d.G d.lie := by
    have h := (hc_regular_open_dense_conull d).2.2
    rw [hS] at h
    have h' := compl_mem_ae_iff.mpr h
    rwa [compl_compl] at h'
  -- the trace identity `Σ_c a_c tr π_c(f) = Σ_i tr π_i(f)`
  have hvChar : ∀ x, vChar d P x = ∑ c ∈ P.support, P c * charG d c.rep x := by
    intro x
    simp [vChar, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  have htr : ∀ f ∈ testFunctions ↥d.G,
      ∑ c ∈ P.support, P c * traceOf c.rep f = ∑ i, traceOf (π i) f := by
    intro f hf
    have hint : ∀ {σ : UnitaryRep ↥d.G}, σ.IsIrreducible →
        Integrable (fun x => charG d σ x * f x) (Measure.haar : Measure ↥d.G) := fun hσ =>
      (isCharacterOf_charG_of_isIrreducible d hσ).1.integrable_smul_right_of_hasCompactSupport
        hf.1.continuous hf.2
    have hL : ∑ c ∈ P.support, P c * traceOf c.rep f =
        ∫ x, vChar d P x * f x ∂(Measure.haar : Measure ↥d.G) := by
      simp_rw [hvChar, Finset.sum_mul]
      rw [integral_finsetSum _ fun c _ => ?_]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [← (isCharacterOf_charG_of_isIrreducible d c.isTempered_rep.1).2 f hf,
          ← integral_const_mul]
        simp_rw [mul_assoc]
      · simp_rw [mul_assoc]
        exact (hint c.isTempered_rep.1).const_mul _
    have hR : ∑ i, traceOf (π i) f =
        ∫ x, (∑ i, charG d (π i)) x * f x ∂(Measure.haar : Measure ↥d.G) := by
      simp_rw [Finset.sum_apply, Finset.sum_mul]
      rw [integral_finsetSum _ fun i _ => hint (hπ i)]
      exact Finset.sum_congr rfl fun i _ =>
        ((isCharacterOf_charG_of_isIrreducible d (hπ i)).2 f hf).symm
    rw [hL, hR]
    refine integral_congr_ae (hae.mono fun x hx => ?_)
    simp only
    rw [hP hx, hchar hx]
  -- linear independence, applied to the family `(π_c)_{c ∈ supp P} ⊔ (π_i)_i`
  let e := P.support.equivFin
  let cs : Fin P.support.card → TempClass d η := fun k => (e.symm k).1
  let J := Fin P.support.card ⊕ ι
  let ρ : J → UnitaryRep ↥d.G := Sum.elim (fun k => (cs k).rep) π
  let b : J → ℂ := Sum.elim (fun k => P (cs k)) (fun _ => -1)
  have hirr : ∀ j, (ρ j).IsIrreducible := by
    rintro (k | i)
    · exact (cs k).isTempered_rep.1
    · exact hπ i
  have hsupp : ∀ g : TempClass d η → ℂ, ∑ k, g (cs k) = ∑ c ∈ P.support, g c := by
    intro g
    rw [← Finset.sum_coe_sort P.support g]
    exact e.symm.sum_comp (fun c => g c.1)
  have hb : ∀ f ∈ testFunctions ↥d.G, ∑ j, b j * traceOf (ρ j) f = 0 := by
    intro f hf
    rw [Fintype.sum_sum_type]
    simp only [ρ, b, Sum.elim_inl, Sum.elim_inr, neg_one_mul, Finset.sum_neg_distrib]
    rw [hsupp (fun c => P c * traceOf c.rep f), htr f hf, add_neg_cancel]
  have hE := hlin J ρ hirr b hb
  have hρl : ∀ k, ρ (Sum.inl k) = (cs k).rep := fun _ => rfl
  have hρr : ∀ i, ρ (Sum.inr i) = π i := fun _ => rfl
  have hbl : ∀ k, b (Sum.inl k) = P (cs k) := fun _ => rfl
  have hbr : ∀ i, b (Sum.inr i) = -1 := fun _ => rfl
  clear_value ρ b
  have hA := sum_mul_toNat_mult_eq_zero ψ d ρ b hE
  -- (B) every constituent is smooth-equivalent to some `π_c`, so `m(π_i) ≤ 1`
  have hB : ∀ i, mult ψ d (π i) ≤ 1 := by
    intro i
    by_cases h : ∃ k, Nonempty (Representation.Equiv (smoothRep (ρ (Sum.inl k)))
      (smoothRep (ρ (Sum.inr i))))
    · obtain ⟨k, ⟨φ⟩⟩ := h
      have h1 : mult ψ d (ρ (Sum.inl k)) = mult ψ d (ρ (Sum.inr i)) :=
        mult_eq_of_equiv_smoothRep ψ d φ
      rw [hρl, hρr] at h1
      have h2 := emoryTakeda_mult_le_one d ψ _ (cs k).isTempered_rep
      rw [← h1, mult_eq_multiplicity]
      exact h2
    · exfalso
      have h' := not_exists.mp h
      have h0 := hE (Sum.inr i)
      rw [Finset.sum_filter, Fintype.sum_sum_type] at h0
      have hl : ∑ k, (if Nonempty (Representation.Equiv (smoothRep (ρ (Sum.inl k)))
          (smoothRep (ρ (Sum.inr i)))) then b (Sum.inl k) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => ite_eq_right (h' k)
      rw [hl, zero_add] at h0
      simp only [hbr] at h0
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_neg_one, neg_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero] at h0
      have hi : i ∈ Finset.univ.filter (fun i' => Nonempty (Representation.Equiv
          (smoothRep (ρ (Sum.inr i'))) (smoothRep (ρ (Sum.inr i))))) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨Representation.Equiv.refl _⟩⟩
      rw [h0] at hi
      exact Finset.notMem_empty _ hi
  -- (C) `m(τ) = Σ_i m(π_i)` with every term finite
  have hfin : ∀ i, mult ψ d (π i) ≠ ⊤ := fun i h => absurd (h ▸ hB i) (by decide)
  have hC : (mult ψ d τ).toNat = ∑ i, (mult ψ d (π i)).toNat := by
    rw [hmult, show (∑ i, mult ψ d (π i)) = ∑ i, ((mult ψ d (π i)).toNat : ℕ∞) from
      Finset.sum_congr rfl fun i _ => (ENat.natCast_toNat (hfin i)).symm, ← Nat.cast_sum,
      ENat.toNat_natCast]
  -- conclusion
  rw [Fintype.sum_sum_type] at hA
  simp only [hbl, hbr, hρl, hρr, neg_one_mul, Finset.sum_neg_distrib] at hA
  have h3 := hsupp (fun c => P c * ((mult ψ d c.rep).toNat : ℂ))
  rw [h3, add_neg_eq_zero] at hA
  have hv : vMult ψ d P = ∑ c ∈ P.support, P c * ((mult ψ d c.rep).toNat : ℂ) := by
    simp [vMult, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hv, hA, hC]
  push_cast
  rfl

/-- **`hc_vMult_eq_mult_parInd` from two inputs**: linear independence of characters
(`CharLinIndep`) and a decomposition of `i_P^G(σ)` into finitely many irreducible unitary
representations `π_i` with `θ_{i_P^G σ} = Σ_i θ_{π_i}` on `G_reg(F)` and
`m(i_P^G σ) = Σ_i m(π_i)`.  The decomposition is not proved in this file.  Its route: `σ` is
admissible (Cartier's Corollary 2.3 for `M(F)`); the smooth vectors of `i_P^G(σ)` are the smooth
induction of `σ^∞` (`ParIndData.smoothIndEquivParInd`), which has finite length (Casselman 1995
notes, Corollary of the Corollary 6.3.8, p. 60; the axiom `casselman_isFiniteLength_smoothInd`);
`i_P^G(σ)` is unitary, hence a finite orthogonal sum of irreducible representations, over which
characters and multiplicities add (`exists_decomp_of_admissible_finLength`; the assembled proof is
`hc_vMult_eq_mult_parInd` in `TraceFormula/ParIndSmoothFiniteLength.lean`).  The hypothesis
`IsTempIndData η D` of `hc_vMult_eq_mult_parInd` is not used here; it enters only through the
decomposition. -/
theorem hc_vMult_eq_mult_parInd_of_decomp (ψ : NontrivialAddChar F) (d : GGPData F)
    (η : CentralCharOn d) (D : d.ParIndData) (hlin : CharLinIndep d)
    (hdec : ∃ (n : ℕ) (π : Fin n → UnitaryRep ↥d.G), (∀ i, (π i).IsIrreducible) ∧
      Set.EqOn (charG d (d.parInd D)) (∑ i, charG d (π i)) (regularSet d.G d.lie) ∧
      mult ψ d (d.parInd D) = ∑ i, mult ψ d (π i))
    (P : VirtualTemp d η)
    (hP : Set.EqOn (vChar d P) (charG d (d.parInd D)) (regularSet d.G d.lie)) :
    vMult ψ d P = ((mult ψ d (d.parInd D)).toNat : ℂ) := by
  obtain ⟨n, π, hπ, hchar, hmult⟩ := hdec
  exact vMult_eq_toNat_mult_of_decomp ψ d hlin (d.parInd D) π hπ hchar hmult P hP

/-- **`CharLinIndep d` holds**: `ρ_j^∞` is irreducible admissible
(`smoothRep_isIrreducible_isAdmissible`), `tr ρ_j(f) = tr ρ_j^∞(f)` (`traceOf_smoothRep`), and
compact open subgroups form a basis at `1` in `G(F)` (`exists_compactOpenSubgroup_subset`), so
this is `sum_filter_equiv_eq_zero_of_sum_traceOf` (Casselman, Prop. 2.3.1, grouped by classes). -/
theorem charLinIndep (d : GGPData F) : CharLinIndep d := by
  intro J _ ρ hirr b hb j₀
  have := subgroup_t2Space F d.ambient d.G
  have := subgroup_locallyCompactSpace_of_isClosed F d.ambient d.G d.isClosed_G
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  refine sum_filter_equiv_eq_zero_of_sum_traceOf exists_compactOpenSubgroup_subset
    (fun j => smoothRep (ρ j)) (fun j => (smoothRep_isIrreducible_isAdmissible d (hirr j)).1)
    (fun j => (smoothRep_isIrreducible_isAdmissible d (hirr j)).2) b (fun f hf => ?_) j₀
  rw [← hb f hf]
  exact Finset.sum_congr rfl fun j _ => by rw [traceOf_smoothRep (ρ j) hf]

/-- `hc_vMult_eq_mult_parInd_of_decomp` with the linear independence of characters discharged
(`charLinIndep`): only the decomposition `hdec` of `i_P^G(σ)` remains as a hypothesis. -/
theorem hc_vMult_eq_mult_parInd_of_decomp' (ψ : NontrivialAddChar F) (d : GGPData F)
    (η : CentralCharOn d) (D : d.ParIndData)
    (hdec : ∃ (n : ℕ) (π : Fin n → UnitaryRep ↥d.G), (∀ i, (π i).IsIrreducible) ∧
      Set.EqOn (charG d (d.parInd D)) (∑ i, charG d (π i)) (regularSet d.G d.lie) ∧
      mult ψ d (d.parInd D) = ∑ i, mult ψ d (π i))
    (P : VirtualTemp d η)
    (hP : Set.EqOn (vChar d P) (charG d (d.parInd D)) (regularSet d.G d.lie)) :
    vMult ψ d P = ((mult ψ d (d.parInd D)).toNat : ℂ) :=
  hc_vMult_eq_mult_parInd_of_decomp ψ d η D (charLinIndep d) hdec P hP

end GSpinGGP
