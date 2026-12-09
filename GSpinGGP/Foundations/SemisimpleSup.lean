/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Semisimple

/-!
# Semisimplicity on two invariant subspaces that span

* `Module.End.isSemisimple_of_sup_eq_top`: an endomorphism that is semisimple on two invariant
  subspaces `P`, `P'` with `P ⊔ P' = ⊤` is semisimple.
-/

namespace Module.End

open Polynomial

/-- **An endomorphism that is semisimple on two invariant subspaces whose join is `⊤` is
semisimple**: the corresponding `K[X]`-submodules of `AEval' f` are semisimple, and so is their
sum (`IsSemisimpleModule.sup`). -/
theorem isSemisimple_of_sup_eq_top {K : Type*} [CommRing K] {V : Type*} [AddCommGroup V]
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

end Module.End
