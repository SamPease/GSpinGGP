/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpin

/-!
# Isotropic flags along an isometry

`IsotropicFlag.map`: the image of an isotropic flag of `(V, Q)` under an isometry
`(V, Q) ≃ (V', Q')`, with its members (`mem_map_sub`) and largest member (`map_top`).
-/

namespace GSpinGGP

variable {K : Type*} [Field K]
  {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  {Q : QuadraticForm K V} {Q' : QuadraticForm K V'}

namespace IsotropicFlag

/-- **The image of an isotropic flag under an isometry** `e : (V, Q) ≃ (V', Q')`:
`e Z_0 ⊂ e Z_1 ⊂ ⋯ ⊂ e Z_len`. -/
def map (Fl : IsotropicFlag Q) (e : Q.IsometryEquiv Q') : IsotropicFlag Q' where
  len := Fl.len
  sub i := (Fl.sub i).map (e.toLinearEquiv : V →ₗ[K] V')
  sub_zero := by rw [Fl.sub_zero, Submodule.map_bot]
  strictMono _ _ hij := Submodule.map_strictMono_of_injective e.toLinearEquiv.injective
    (Fl.strictMono hij)
  isotropic i := by
    rintro _ ⟨u, hu, rfl⟩
    change Q' (e u) = 0
    rw [e.map_app]
    exact Fl.isotropic i u hu

@[simp] theorem map_len (Fl : IsotropicFlag Q) (e : Q.IsometryEquiv Q') : (Fl.map e).len = Fl.len :=
  rfl

theorem map_sub (Fl : IsotropicFlag Q) (e : Q.IsometryEquiv Q') (i : Fin ((Fl.map e).len + 1)) :
    (Fl.map e).sub i = (Fl.sub i).map (e.toLinearEquiv : V →ₗ[K] V') := rfl

theorem mem_map_sub {Fl : IsotropicFlag Q} {e : Q.IsometryEquiv Q'} {i : Fin (Fl.len + 1)}
    {v : V'} : v ∈ (Fl.map e).sub i ↔ e.symm v ∈ Fl.sub i := by
  change v ∈ (Fl.sub i).map (e.toLinearEquiv : V →ₗ[K] V') ↔ _
  rw [Submodule.mem_map_equiv]
  rfl

theorem map_top (Fl : IsotropicFlag Q) (e : Q.IsometryEquiv Q') :
    (Fl.map e).top = Fl.top.map (e.toLinearEquiv : V →ₗ[K] V') := rfl

end IsotropicFlag

end GSpinGGP
