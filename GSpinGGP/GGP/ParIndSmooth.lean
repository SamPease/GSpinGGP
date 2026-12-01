/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndAdmissible
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RingTheory.FiniteLength

/-!
# Smooth parabolic induction `i_P^G(σ^∞)` and the smooth vectors of `i_P^G(σ)`

W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups*, 1995 notes, §2.4, p. 25: for a closed subgroup `H` of `G` and a smooth representation
`(σ, U)` of `H`, `Ind_H^G σ` is the space of functions `f : G → U` with (i) `f(hg) = σ(h) f(g)` and
(ii) `R_k f = f` for `k` in some compact open subgroup, with `G` acting by right translation `R`;
§3.1, p. 32: for a parabolic `P = MN` and `σ` smooth on `M`, `i_P^G σ = Ind_P^G(σ δ_P^{1/2})`
(normalized induction).

* `ParIndData.normTwist τ`: `p ↦ δ_P(p)^{1/2} τ(pU)`, the representation `τ δ_P^{1/2}` of `P`
  inflated from `M = P/U`.
* `ParIndData.smoothIndOf τ`: Casselman's `i_P^G τ = Ind_P^G(τ δ_P^{1/2})`, i.e. the smooth vectors
  (`Representation.smoothVectors`: open stabilizer, equivalently a compact open stabilizing subgroup
  in the totally disconnected `G(F)`) of Mathlib's coinduction `Representation.coind` along
  `P → G`, whose space is `{f | f(pg) = (τ δ_P^{1/2})(p) f(g)}` with `G` acting by right
  translation.
* `ParIndData.smoothInd`: `i_P^G(σ^∞)` for the smooth part `σ^∞ = smoothRep D.σ` of `σ`.
* `ParIndData.smoothIndToParInd`: the intertwining map `i_P^G(σ^∞) → i_P^G(σ)^∞`, `f ↦ f`;
  `ParIndData.surjective_smoothIndToParInd`: it is surjective when `σ` is admissible (a smooth
  vector of the completion is fixed by a compact open `K₀`, hence lies in the image of the
  finite-dimensional space of `K₀`-fixed induced functions, whose values lie in `σ^∞`).
* `GGPData.isFiniteLength_smoothRep_parInd_of_smoothInd`: finite length of `i_P^G(σ^∞)` implies
  finite length of `i_P^G(σ)^∞`.
-/

open MeasureTheory Topology

noncomputable section

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace GGPData.ParIndData

variable (D : d.ParIndData)

/-- `τ δ_P^{1/2}` as a representation of `P`: `p ↦ δ_P(p)^{1/2} τ(pU)` (Casselman 1995, §3.1,
p. 32), with the same `δ_P` as in `ParIndData.smoothSpace`. -/
def normTwist {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (d.LeviQuot D.FW D.FV) V) : Representation ℂ ↥D.P V where
  toFun p := ((Real.sqrt (D.toIwasawaPair.delta p) : ℝ) : ℂ) • τ (QuotientGroup.mk p)
  map_one' := by
    have h1 : D.toIwasawaPair.delta (1 : ↥D.P) = 1 := by
      unfold IwasawaPair.delta
      exact (congrArg (fun x : NNReal => (x : ℝ)) (map_one _)).trans NNReal.coe_one
    rw [h1]
    simp
  map_mul' p q := by
    have hm : D.toIwasawaPair.delta (p * q : ↥D.P) =
        D.toIwasawaPair.delta p * D.toIwasawaPair.delta q := D.toIwasawaPair.delta_mul p q
    rw [hm, Real.sqrt_mul (D.toIwasawaPair.delta_pos p).le,
      Complex.ofReal_mul, QuotientGroup.mk_mul, map_mul, smul_mul_smul_comm]

/-- **Normalized smooth parabolic induction** `i_P^G τ = Ind_P^G(τ δ_P^{1/2})` of a
representation `τ` of `M = P/U` (Casselman 1995, §2.4, p. 25, and §3.1, p. 32): functions
`f : G → V` with `f(pg) = δ_P(p)^{1/2} τ(pU) f(g)` and open stabilizer under right translation. -/
abbrev smoothIndOf {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (d.LeviQuot D.FW D.FV) V) :=
  ((D.normTwist τ).coind D.P.subtype).smoothVectors.toRepresentation

/-- The space of `i_P^G(σ^∞)` (a type synonym, as for `ParIndData.Pre`). -/
def SmoothIndV : Type :=
  ↥((D.normTwist (smoothRep D.σ)).coind D.P.subtype).smoothVectors.toSubmodule

instance : AddCommGroup D.SmoothIndV := inferInstanceAs
  (AddCommGroup ↥((D.normTwist (smoothRep D.σ)).coind D.P.subtype).smoothVectors.toSubmodule)
instance : Module ℂ D.SmoothIndV := inferInstanceAs
  (Module ℂ ↥((D.normTwist (smoothRep D.σ)).coind D.P.subtype).smoothVectors.toSubmodule)

/-- `i_P^G(σ^∞)`: normalized smooth induction of the smooth part of `σ`. -/
def smoothInd : Representation ℂ ↥d.G D.SmoothIndV := D.smoothIndOf (smoothRep D.σ)

/-- The underlying smooth induced function with values in `H_σ`. -/
def smoothIndToPre : D.SmoothIndV →ₗ[ℂ] D.Pre where
  toFun f := (⟨fun g => ((f.val.val g : ↥(smoothVectors D.σ)) : D.σ.H), by
    refine ⟨fun p g => congrArg Subtype.val (f.val.property p g), ?_⟩
    refine ⟨(Representation.coind D.P.subtype (D.normTwist (smoothRep D.σ))).stabilizer f.val,
      f.property, fun g k hk => ?_⟩
    have := Representation.mem_stabilizer.1 hk
    exact congrArg (fun φ : ↥(Representation.coindV D.P.subtype (D.normTwist (smoothRep D.σ))) =>
      ((φ.val g : ↥(smoothVectors D.σ)) : D.σ.H)) this⟩ : ↥D.smoothSpace)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toFun_smoothIndToPre
    (f : D.SmoothIndV) (g : ↥d.G) :
    D.toFun (D.smoothIndToPre f) g = ((f.val.val g : ↥(smoothVectors D.σ)) : D.σ.H) := rfl

theorem smoothIndToPre_smoothInd (g : ↥d.G)
    (f : D.SmoothIndV) :
    D.smoothIndToPre (D.smoothInd g f) = D.rightTransLin g (D.smoothIndToPre f) := rfl

/-- The completion map `Pre → i_P^G(σ)`. -/
def preToParInd : D.Pre →ₗ[ℂ] (d.parInd D).H :=
  (UniformSpace.Completion.toComplL : D.Pre →L[ℂ] D.Hil).toLinearMap

theorem preToParInd_rightTransLin (g : ↥d.G) (f : D.Pre) :
    D.preToParInd (D.rightTransLin g f) = (d.parInd D).ρ g (D.preToParInd f) :=
  (D.rho_coe g f).symm

theorem smoothIndToPre_mem_smoothVectors
    (f : D.SmoothIndV) :
    D.preToParInd (D.smoothIndToPre f) ∈ smoothVectors (d.parInd D) := by
  rw [mem_smoothVectors_iff]
  refine ⟨(Representation.coind D.P.subtype (D.normTwist (smoothRep D.σ))).stabilizer f.val,
    f.property,
    fun k hk => ?_⟩
  rw [← preToParInd_rightTransLin, ← smoothIndToPre_smoothInd]
  exact congrArg (fun φ => D.preToParInd (D.smoothIndToPre φ))
    (Subtype.ext (Representation.mem_stabilizer.1 hk))

/-- The comparison map as a linear map. -/
def smoothIndToParIndLin : D.SmoothIndV →ₗ[ℂ] ↥(smoothVectors (d.parInd D)) :=
  (D.preToParInd ∘ₗ D.smoothIndToPre).codRestrict (smoothVectors (d.parInd D))
    D.smoothIndToPre_mem_smoothVectors

/-- **The comparison map** `i_P^G(σ^∞) → i_P^G(σ)^∞`, `f ↦ f` (a smooth induced function with
values in `σ^∞` is a smooth vector of the unitary induction). -/
def smoothIndToParInd : D.smoothInd.IntertwiningMap (smoothRep (d.parInd D)) :=
  ⟨D.smoothIndToParIndLin, fun g => by
    ext f
    exact D.preToParInd_rightTransLin g (D.smoothIndToPre f)⟩

theorem coe_smoothIndToParInd
    (f : D.SmoothIndV) :
    ((D.smoothIndToParInd f : ↥(smoothVectors (d.parInd D))) : (d.parInd D).H) =
      D.preToParInd (D.smoothIndToPre f) := rfl

/-- **Every smooth vector of `i_P^G(σ)` is a smooth induced function with values in `σ^∞`**
when `σ` is admissible. -/
theorem surjective_smoothIndToParInd (hσ : IsAdmissible D.σ) :
    Function.Surjective D.smoothIndToParInd := by
  rintro ⟨v, hv⟩
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨U, hUo, hU⟩ := (mem_smoothVectors_iff _).1 hv
  obtain ⟨K₀, hKo, hKc, hKU⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _
    (hUo.mem_nhds U.one_mem)
  have hvK : v ∈ fixedSpace (d.parInd D) K₀ := fun k hk => hU k (hKU hk)
  have := D.finiteDimensional_preFix hσ hKo hKc
  have hle := D.fixedSpace_parInd_le hKc
  rw [(Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq] at hle
  obtain ⟨f, hf, rfl⟩ := hle hvK
  have hval : ∀ g, D.toFun f g ∈ smoothVectors D.σ := fun g =>
    (mem_smoothVectors_iff _).2 ⟨D.leviFix K₀ g, D.isOpen_leviFix hKo g,
      D.toFun_mem_fixedSpace hKo hKc hf g⟩
  let φ : ↥(Representation.coindV D.P.subtype (D.normTwist (smoothRep D.σ))) :=
    ⟨fun g => ⟨D.toFun f g, hval g⟩,
      fun p g => Subtype.ext (D.apply_mul_of_mem (D.toFun_mem f) p g)⟩
  have hφ : φ ∈ ((D.normTwist (smoothRep D.σ)).coind D.P.subtype).smoothVectors := by
    refine Subgroup.isOpen_mono (H₁ := K₀) (fun k hk => ?_) hKo
    refine Representation.mem_stabilizer.2 (Subtype.ext ?_)
    funext g
    exact Subtype.ext (D.toFun_mul_of_mem_preFix hf g hk)
  exact ⟨⟨φ, hφ⟩, Subtype.ext rfl⟩

end GGPData.ParIndData

theorem GGPData.isFiniteLength_smoothRep_parInd_of_smoothInd (D : d.ParIndData)
    (hσ : IsAdmissible D.σ)
    (h : IsFiniteLength (MonoidAlgebra ℂ ↥d.G) D.smoothInd.asModule) :
    IsFiniteLength (MonoidAlgebra ℂ ↥d.G) (smoothRep (d.parInd D)).asModule :=
  h.of_surjective (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _
    D.smoothIndToParInd) (D.surjective_smoothIndToParInd hσ)

end GSpinGGP
