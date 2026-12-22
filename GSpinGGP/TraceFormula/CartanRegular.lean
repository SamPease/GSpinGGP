/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FixCentralizerProduct

/-!
# The centralizer of a regular semisimple element

At a regular semisimple `g ∈ G(F)`, every element of the Cartan subalgebra `𝔤_g` is regular
semisimple in `𝔤_g` (`isRegularSS_lieCentralizer_of_mem_regularSet`).
-/

open CliffordAlgebra Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **At a regular semisimple `g`, every element of `𝔤_g` is regular semisimple in `𝔤_g`**: the
nilpotent Jordan part `n` of `X ∈ 𝔤_g` lies in `𝔤_g` (`exists_jordan_lie`), commutes with the
abelian `𝔤_g`, hence is orthogonal to it (`bilin_eq_zero_of_commute_of_isNilpotent`), so `n = 0`
(`restrictForm_lieCentralizer_nondegenerate`). -/
theorem isRegularSS_lieCentralizer_of_mem_regularSet (d : GGPData F) {g : ↥d.G}
    (hg : g ∈ regularSet d.G d.lie) {X : d.ambient}
    (hX : X ∈ lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient)) :
    IsRegularSS (lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient)) X := by
  obtain ⟨hgss, hab⟩ := hg
  have hnd := restrictForm_lieCentralizer_nondegenerate d g hgss
  have hcomm : ∀ a ∈ lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient),
      ∀ c ∈ lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient), Commute a c := by
    intro a ha c hc
    have h0 := congrArg Subtype.val (hab.trivial
      (⟨a, ha⟩ : ↥(lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient))) ⟨c, hc⟩)
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero] at h0
    exact sub_eq_zero.mp h0
  obtain ⟨hXl, hXg⟩ := mem_lieCentralizer.mp hX
  obtain ⟨s, -, n, hn, hss, hnil, rfl, hsn⟩ := d.exists_jordan_lie hXl
  have hng : n ∈ lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) :=
    mem_lieCentralizer.mpr ⟨hn, ((hsn _ (show Commute (s + n) _ from hXg.symm)).2).eq.symm⟩
  have hn0 : n = 0 := by
    have := hnd.2 ⟨n, hng⟩ fun Z => bilin_eq_zero_of_commute_of_isNilpotent d
      (hcomm _ Z.property _ hng) hnil
    exact congrArg Subtype.val this
  subst hn0
  rw [add_zero] at hX ⊢
  refine ⟨hss, ⟨fun a b => Subtype.ext ?_⟩⟩
  have ha := (mem_lieCentralizer.mp a.property).1
  have hb := (mem_lieCentralizer.mp b.property).1
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, (hcomm _ ha _ hb).eq, sub_self,
    ZeroMemClass.coe_zero]

end GGPData

end GSpinGGP
