/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Semisimple

/-!
# Semisimplicity on two invariant subspaces that span

* `Module.End.isSemisimple_of_sup_eq_top`: an endomorphism that is semisimple on two invariant
  subspaces `P`, `P'` with `P ⊔ P' = ⊤` is semisimple.
* `Module.End.isSemisimple_of_comp_eq`: if `f ∘ φ = φ ∘ g` for an injective linear map
  `φ` and `f` is semisimple, then `g` is semisimple (over a field).
-/

namespace Module.End

open Polynomial

/-- **An endomorphism that is semisimple on two invariant subspaces whose join is `⊤` is
semisimple**: the corresponding `K[X]`-submodules of `AEval' f` are semisimple, and so is their
sum (`IsSemisimpleModule.sup`). -/
theorem isSemisimple_of_sup_eq_top {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] {f : Module.End K V} {P P' : Submodule K V}
    (hP : ∀ x ∈ P, f x ∈ P) (hP' : ∀ x ∈ P', f x ∈ P')
    (htop : P ⊔ P' = ⊤) (hfP : Module.End.IsSemisimple (f.restrict hP))
    (hfP' : Module.End.IsSemisimple (f.restrict hP')) : f.IsSemisimple := by
  have hPi : P ∈ Module.End.invtSubmodule ((Algebra.lsmul K K V) f) :=
    (Module.End.mem_invtSubmodule _).mpr hP
  have hP'i : P' ∈ Module.End.invtSubmodule ((Algebra.lsmul K K V) f) :=
    (Module.End.mem_invtSubmodule _).mpr hP'
  have : IsSemisimpleModule K[X] (Module.AEval K (↥P)
      (LinearMap.restrict ((Algebra.lsmul K K V) f) hPi)) := hfP
  have : IsSemisimpleModule K[X] (Module.AEval K (↥P')
      (LinearMap.restrict ((Algebra.lsmul K K V) f) hP'i)) := hfP'
  have h1 : IsSemisimpleModule K[X] (Module.AEval.mapSubmodule K V f ⟨P, hPi⟩) :=
    IsSemisimpleModule.congr (Module.AEval.restrict_equiv_mapSubmodule f P hPi).symm
  have h2 : IsSemisimpleModule K[X] (Module.AEval.mapSubmodule K V f ⟨P', hP'i⟩) :=
    IsSemisimpleModule.congr (Module.AEval.restrict_equiv_mapSubmodule f P' hP'i).symm
  have hsup : IsSemisimpleModule K[X]
      ↥(Module.AEval.mapSubmodule K V f ⟨P, hPi⟩ ⊔ Module.AEval.mapSubmodule K V f ⟨P', hP'i⟩) :=
    IsSemisimpleModule.sup h1 h2
  have heq : Module.AEval.mapSubmodule K V f ⟨P, hPi⟩ ⊔
      Module.AEval.mapSubmodule K V f ⟨P', hP'i⟩ = ⊤ := by
    rw [← map_sup]
    have : (⟨P, hPi⟩ ⊔ ⟨P', hP'i⟩ : Module.End.invtSubmodule ((Algebra.lsmul K K V) f)) = ⊤ :=
      Subtype.ext htop
    rw [this, map_top]
  rw [heq] at hsup
  exact IsSemisimpleModule.congr (M := ↥(⊤ : Submodule K[X] (Module.AEval' f)))
    Submodule.topEquiv.symm

/-- **Semisimplicity passes to an intertwined endomorphism along an injective map**: if
`f ∘ φ = φ ∘ g` with `φ` injective and `f` semisimple, then `g` is semisimple (the squarefree
minimal polynomial of `f` kills `g`). -/
theorem isSemisimple_of_comp_eq {K : Type*} [Field K] {V U : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup U] [Module K U]
    {f : Module.End K V} {g : Module.End K U} {φ : U →ₗ[K] V} (hφ : Function.Injective φ)
    (hfg : f ∘ₗ φ = φ ∘ₗ g) (hf : f.IsSemisimple) : g.IsSemisimple := by
  have hpow : ∀ n : ℕ, (f ^ n) ∘ₗ φ = φ ∘ₗ (g ^ n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_assoc, hfg, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]
  have haeval : ∀ p : K[X], (aeval f p) ∘ₗ φ = φ ∘ₗ (aeval g p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, aeval_monomial, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_assoc, hpow, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
      congr 1
      ext u
      simp
  refine isSemisimple_of_squarefree_aeval_eq_zero hf.minpoly_squarefree ?_
  refine LinearMap.ext fun u => hφ ?_
  have := LinearMap.congr_fun (haeval (minpoly K f)) u
  rw [LinearMap.comp_apply, minpoly.aeval, LinearMap.zero_apply] at this
  rw [← LinearMap.comp_apply, ← this, LinearMap.zero_apply, map_zero]

end Module.End
