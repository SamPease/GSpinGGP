/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FixLieCentralizer
import GSpinGGP.TraceFormula.GermExp
import GSpinGGP.TraceFormula.SelfDual

/-!
# The central summand of `𝔤_g` at `g = fixEmbed(h') · diag u`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `d' = d.restrictFix x hx`,
`Φ : C(W'_x) × C(V'_x) → C(W) × C(V)` the algebra map induced by the inclusions, and
`g = fixEmbed(h') · diag u` with `h' ∈ G'(F)` semisimple and `u ∈ T_x ∩ Γ(G,H)`, `W'_u = W'_x`,
`G_g ⊆ G_x`. Put `𝔥 = 𝔤_g` and `𝔪 = Φ(𝔤'_{h'})`.

* `restrictForm_map_fixAmb_nondegenerate`: the trace form is nondegenerate on `𝔪` (it is `2^k`
  times the trace form of `d'` there, `bilin_fixAmb`, nondegenerate on `𝔤'_{h'}`).
* `commute_of_mem_inf_orthogonal_fixAmb`: every element of `𝔥 ∩ 𝔪^⊥` commutes with `𝔥`
  (`commute_of_mem_inf_orthogonal`, with `[𝔥, 𝔥] ⊆ 𝔪` from `exists_commutator_eq_fixAmb`).

With `toSubmodule_eq_inf_orthogonal_sup`, these are the hypotheses `hsum`, `hdisj`, `horth`, `hcen`
and `hnd𝔪` of `jHat_eq_of_central_in` for `𝔷 = 𝔥 ∩ 𝔪^⊥` (Thesis §6.5 and Prop 12.1.1(i);
Beuzart-Plessis, Astérisque 418, §11.2).
-/

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

set_option quotPrecheck false in
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

/-- The trace form is reflexive (it is symmetric, `ggp_bilin_symm`). -/
theorem bilin_isRefl : d.bilin.IsRefl := fun X Y h => by rw [ggp_bilin_symm]; exact h

/-- **The trace form is nondegenerate on `Φ(𝔤'_{h'})`** for semisimple `h'`: on the image it is
`2^k` times the trace form of `d'` (`bilin_fixAmb`), which is nondegenerate on `𝔤'_{h'}`
(`restrictForm_lieCentralizer_nondegenerate`), and `Φ` is injective. -/
theorem restrictForm_map_fixAmb_nondegenerate (h' : ↥(d').G)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    (restrictForm ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient)).map (Φ).toLieHom) d.bilin).Nondegenerate := by
  have hrefl : (restrictForm ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient)).map (Φ).toLieHom) d.bilin).IsRefl := fun X Y h => by
    change d.bilin _ _ = 0
    rw [ggp_bilin_symm]; exact h
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl).mpr ?_
  rintro ⟨m, hm⟩ hzero
  obtain ⟨Y, hY, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hm
  have hnd' := restrictForm_lieCentralizer_nondegenerate (d') h' hss
  have h2 : (2 : F) ^ (d.m - d.fixDim x) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hY0 : (⟨Y, hY⟩ : ↥(lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient))) = 0 := hnd'.1 _ fun Y' => by
    have := hzero ⟨(Φ).toLieHom Y', (LieSubalgebra.mem_map _ _ _).mpr ⟨Y', Y'.property, rfl⟩⟩
    change d.bilin (Φ Y) (Φ (Y' : (d').ambient)) = 0 at this
    rw [d.bilin_fixAmb hx] at this
    exact (mul_eq_zero.mp this).resolve_left h2
  have hY0' : Y = 0 := congrArg Subtype.val hY0
  subst hY0'
  exact Subtype.ext (map_zero (Φ).toLieHom)

/-- **`hcen` at `g = fixEmbed(h') · diag u`**: every element of `𝔤_g ∩ Φ(𝔤'_{h'})^⊥` commutes with
`𝔤_g`. `commute_of_mem_inf_orthogonal` applies: the trace form is reflexive (`bilin_isRefl`) and
invariant (`bilin_lie_invariant`), nondegenerate on `Φ(𝔤'_{h'})`
(`restrictForm_map_fixAmb_nondegenerate`), `Φ(𝔤'_{h'}) ⊆ 𝔤_g`
(`map_mem_lieCentralizer_fixEmbed_mul`) and `[𝔤_g, 𝔤_g] ⊆ Φ(𝔤'_{h'})`
(`exists_commutator_eq_fixAmb`). -/
theorem commute_of_mem_inf_orthogonal_fixAmb (h' : ↥(d').G) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) {Z a : d.ambient}
    (hZ : Z ∈ (lieCentralizer d.lie
        (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule ⊓
      d.bilin.orthogonal ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom).toSubmodule)
    (ha : a ∈ lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) :
    Commute Z a := by
  refine commute_of_mem_inf_orthogonal d.bilin_isRefl d.bilin_lie_invariant ?_
    (d.restrictForm_map_fixAmb_nondegenerate hx h' hss) ?_ hZ ha
  · intro m hm
    obtain ⟨Y, hY, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hm
    exact d.map_mem_lieCentralizer_fixEmbed_mul hx h' hfu hY
  · intro b hb b' hb'
    obtain ⟨Y, hY, e⟩ := d.exists_commutator_eq_fixAmb hx h' hu hfu huΓ hcent hb hb'
    rw [e]
    exact (LieSubalgebra.mem_map _ _ _).mpr ⟨Y, hY, rfl⟩

end GGPData

end GSpinGGP
