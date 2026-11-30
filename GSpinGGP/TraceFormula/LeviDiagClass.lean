/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviDiagConj
import GSpinGGP.TraceFormula.ParIndClass

/-!
# The diagonal of a Levi embedding and the class map

`GGPData.IsLeviEmbedding.exists_conj_diag_gammaClass`: for a Levi embedding `ι` and
`x ∈ Γ(G̃,H̃)`, `ι(diag' x)` is represented by an element of `P` that is `G(F)`-conjugate to
`diag (GSpin.map j x)`, with `GSpin.map j x ∈ Γ(G,H)` and the class of its torus equal to the image of
the class of `T_x` under `GGPData.gammaClassMap j` (the map of torus classes used for `m_geom` of an
induced character, Thesis Lemma 7.3.1).
-/

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- `exists_conj_diag` for `x ∈ Γ(G̃,H̃)`: then `GSpin.map j x ∈ Γ(G,H)`, and the class of its
torus is the image of the class of `T_x` under `gammaClassMap j`. -/
theorem IsLeviEmbedding.exists_conj_diag_gammaClass {FW : IsotropicFlag d.QW}
    {FV : IsotropicFlag d.QV} {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot FW FV}
    (h : d.IsLeviEmbedding FW FV d' ι) :
    ∃ (j : d'.QW →qᵢ d.QW) (v : ↥(GSpin d.QV)), ∀ (x : ↥(GSpin d'.QW)) (hx : d'.IsGammaElt x),
      ∃ (p : ↥(d.whittB FW FV)) (hx' : d.IsGammaElt (GSpin.map j d'.nondeg x)),
        ι (d'.diag x) = QuotientGroup.mk p ∧
        d.inr v * (p : ↥d.G) * (d.inr v)⁻¹ = d.diag (GSpin.map j d'.nondeg x) ∧
        gammaClassMap j (Quot.mk _ ⟨d'.torusOf x, x, hx, rfl⟩) =
          Quot.mk _ ⟨d.torusOf (GSpin.map j d'.nondeg x), GSpin.map j d'.nondeg x, hx', rfl⟩ := by
  obtain ⟨j, v, hjv⟩ := h.exists_conj_diag
  refine ⟨j, v, fun x hx => ?_⟩
  obtain ⟨p, h1, h2⟩ := hjv x
  exact ⟨p, (isGammaElt_map_iff j x).2 hx, h1, h2, gammaClassMap_mk_torusOf j hx⟩

end GGPData

end GSpinGGP
