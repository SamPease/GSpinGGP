/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentConjugation

/-!
# The orbit choice of a conjugate, as a set

For `s ∈ Γ(G,H)` and `k ∈ GSpin(W)(F)`, conjugation by `diag(k)` carries `O_s` to `O_{k s k⁻¹}`
(`nilOrbitEquiv_diagConj_orbitChoice`).  Here the same fact as an identity of subsets of the
ambient algebra, `O_{k s k⁻¹} = diag(k) O_s diag(k)⁻¹`, and its consequence for a further
conjugator `g`: `g O_{k s k⁻¹} g⁻¹ = (g diag(k)) O_s (g diag(k))⁻¹`.  This is the step, in the
proof of Thesis Lemma 7.3.1 (Waldspurger, arXiv 0904.0314, §2.3, p. 15 and §7.2), that replaces an
element `k s k⁻¹` of a torus of `Γ(G,H)` by the element `s` coming from the Levi subgroup, and a
conjugator `g` with `g · diag(k s k⁻¹) · g⁻¹ = y` by `g diag(k)`.

The identity needs `s ∈ Γ(G,H)`: there `O_s` is the unique regular orbit selected by Luo's recipe,
whereas off `Γ(G,H)` `orbitChoice` is an arbitrary choice.

## Main results

* `GGPData.image_val_nilOrbitSet_orbitChoice_conj`: `O_{k s k⁻¹} = diag(k) O_s diag(k)⁻¹`.
* `GGPData.conjAd_image_orbitChoice_conj`: `g O_{k s k⁻¹} g⁻¹ = (g diag(k)) O_s (g diag(k))⁻¹`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **`O_{k s k⁻¹} = diag(k) O_s diag(k)⁻¹` as sets**, for `s ∈ Γ(G,H)` and `k ∈ GSpin(W)(F)`
(`nilOrbitEquiv_diagConj_orbitChoice`). -/
theorem image_val_nilOrbitSet_orbitChoice_conj {s t : ↥(GSpin d.QW)} (hs : d.IsGammaElt s)
    (k : ↥(GSpin d.QW)) (hk : k * s * k⁻¹ = t) :
    Subtype.val '' nilOrbitSet (orbitChoice d t) =
      conjAd F ((d.diag k : d.G) : d.ambientˣ) ''
        (Subtype.val '' nilOrbitSet (orbitChoice d s)) := by
  subst hk
  rw [← d.nilOrbitEquiv_diagConj_orbitChoice k hs]
  have hlin : ∀ Y, (d.diagConjCentralizerIso k s).lin Y =
      conjAd F ((d.diag k : d.G) : d.ambientˣ) Y := fun _ => rfl
  ext Z
  have h := (d.diagConjCentralizerIso k s).exists_mem_nilOrbitSet_nilOrbitEquiv_iff
    d.conj_mem_lie_of_mem (orbitChoice d s) (· = Z)
  simp only [hlin] at h
  constructor
  · rintro ⟨Y', hY', rfl⟩
    obtain ⟨Y, hY, e⟩ := h.1 ⟨Y', hY', rfl⟩
    exact ⟨Y, ⟨Y, hY, rfl⟩, e⟩
  · rintro ⟨_, ⟨Y, hY, rfl⟩, e⟩
    obtain ⟨Y', hY', e'⟩ := h.2 ⟨Y, hY, e⟩
    exact ⟨Y', hY', e'⟩

/-- **`g O_{k s k⁻¹} g⁻¹ = (g diag(k)) O_s (g diag(k))⁻¹`**, for `s ∈ Γ(G,H)`,
`k ∈ GSpin(W)(F)` and any unit `g` of the ambient algebra.  With `g · diag(k s k⁻¹) · g⁻¹ = y`,
the conjugator `g diag(k)` carries `diag(s)` to `y`. -/
theorem conjAd_image_orbitChoice_conj {s t : ↥(GSpin d.QW)} (hs : d.IsGammaElt s)
    (k : ↥(GSpin d.QW)) (hk : k * s * k⁻¹ = t) (g : d.ambientˣ) :
    conjAd F g '' (Subtype.val '' nilOrbitSet (orbitChoice d t)) =
      conjAd F (g * ((d.diag k : d.G) : d.ambientˣ)) ''
        (Subtype.val '' nilOrbitSet (orbitChoice d s)) := by
  rw [d.image_val_nilOrbitSet_orbitChoice_conj hs k hk, Set.image_image]
  refine Set.image_congr fun Y _ => ?_
  simp [mul_assoc]

end GGPData

end GSpinGGP
