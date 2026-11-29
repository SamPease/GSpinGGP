/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Ring

/-!
# The filtration of `End M` attached to a chain of submodules

For a chain of submodules `G : ℤ → Submodule R M`, `chainFil G k` is the set of endomorphisms `X`
with `X (G j) ⊆ G (j - k)` for every `j`.  For an increasing chain this is a decreasing
multiplicative filtration of `End M` with `1` in degree `0`; if `G 0 = 0` and `G m = M` it vanishes
in degree `m`.  For the full flag `0 ⊂ Z_1 ⊂ ⋯ ⊂ Z_r ⊆ Z_r^⊥ ⊂ ⋯ ⊂ V` of an isotropic flag, the
Lie algebra of the unipotent radical of the stabilizer lies in degree `1`.

Pure algebra; the statements do not depend on the rest of this project.
-/

namespace GSpinGGP

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The endomorphisms lowering the chain `G` by `k` steps: `X (G j) ⊆ G (j - k)` for all `j`. -/
def chainFil (G : ℤ → Submodule R M) (k : ℤ) : Submodule R (Module.End R M) where
  carrier := {X | ∀ j, ∀ v ∈ G j, X v ∈ G (j - k)}
  add_mem' hX hY j v hv := add_mem (hX j v hv) (hY j v hv)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' c _ hX j v hv := Submodule.smul_mem _ c (hX j v hv)

variable {G : ℤ → Submodule R M}

theorem mem_chainFil {k : ℤ} {X : Module.End R M} :
    X ∈ chainFil G k ↔ ∀ j, ∀ v ∈ G j, X v ∈ G (j - k) := Iff.rfl

/-- For an increasing chain the filtration is decreasing. -/
theorem chainFil_anti (hG : Monotone G) : Antitone (chainFil G) :=
  fun _ _ hab _ hX j v hv => hG (by omega) (hX j v hv)

/-- The filtration is multiplicative. -/
theorem mul_mem_chainFil {a b : ℤ} {X Y : Module.End R M} (hX : X ∈ chainFil G a)
    (hY : Y ∈ chainFil G b) : X * Y ∈ chainFil G (a + b) := fun j v hv => by
  have h := hX _ _ (hY j v hv)
  rwa [show j - b - a = j - (a + b) by ring] at h

theorem one_mem_chainFil : (1 : Module.End R M) ∈ chainFil G 0 := fun j v hv => by
  simpa using hv

/-- The filtration vanishes in degree `m` when `G 0 = 0` and `G m = M`. -/
theorem chainFil_eq_bot {m : ℤ} (h0 : G 0 = ⊥) (hm : G m = ⊤) : chainFil G m = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun X hX => LinearMap.ext fun v => ?_
  have h := hX m v (by rw [hm]; exact Submodule.mem_top)
  rw [sub_self, h0, Submodule.mem_bot] at h
  exact h

end GSpinGGP
