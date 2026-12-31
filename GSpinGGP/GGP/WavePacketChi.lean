/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.TwistSlice
import GSpinGGP.TraceFormula.ChiProjSchwartz

/-!
# Wave packets with a fixed central character

Let `σ ∈ Π₂(M)`, `π_ν = i_P^G(σ_{iν})`, and suppose that `π_0` has central character `χ` on
`A_G(F)`.  The `π_ν` with central character `χ` are those with `ν ∈ L.chiSlice`.  For a smooth
section `T` of `ν ↦ End(π_ν)` over the slice, bi-invariant under an open subgroup and invariant under
intertwining operators, there is `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)` with `π_ν(f) = T_ν` for all `ν` in the
slice (`ParIndData.exists_wavePacketChi`).  This is the matrix Paley-Wiener theorem of Thesis §2.6
(Beuzart-Plessis, Theorem 2.6.1) for functions with a central character, on one orbit of
square-integrable data.

The proof reduces it to the theorem on `G(F)` (`ParIndData.exists_wavePacket`): `T` is extended to
all `ν ∈ a*_M` (`ParIndData.exists_extendSection`), and `f = c P_χ f_T̃`.

**Three cases.**  The statement is the same over `ℝ` and `ℂ`, with the bi-invariance replaced by the
condition described at `IsBiInvariantSection`; the slice is then `(a_M^G)^*`.
-/

noncomputable section

open Topology MeasureTheory
open scoped InnerProductSpace ContDiff

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace ParIndData

/-- **Wave packets with central character `χ`**: for a section `T` over the slice of the `π_ν` with
central character `χ`, smooth along `(a_M^G)^*`, bi-invariant under an open subgroup and invariant
under intertwining operators, there is `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)` with `π_ν(f) = T_ν` for all `ν` in
the slice, where `π_ν(f) = ∫_{A_G(F)\G(F)} f(g) π_ν(g) dm(g)`, `m` any Haar measure. -/
theorem exists_wavePacketChi {D : d.ParIndData} {L : d.ReducedLeviDatum}
    {hL : d.IsLevi D.FW D.FV L.M} (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (χ : UnitaryChar ↥d.AG)
    (hχ : HasCentralChar (d.parInd D) d.AG fun a => ((χ.toHom a : Circle) : ℂ))
    (m : Measure d.GmodAG) [m.IsHaarMeasure]
    {T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT : ∀ ν ∈ L.chiSlice, ContDiff ℝ ∞ fun x : ↥L.aMGDual => T (ν + x))
    (hK : ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
      D.IsBiInvariantSectionOn L hL L.chiSlice K' T)
    (hinv : D.IsIntertwiningInvariantOn L hL L.chiSlice T) :
    ∃ f : ↥d.G → ℂ, (∀ IW : d.IwasawaDatum, f ∈ d.HCSchwartzChi χ IW) ∧
      ∀ ν ∈ L.chiSlice, ∀ v ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
        ∀ w ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
        Integrable (fun q : d.GmodAG => f (Quotient.out q) *
          ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ (Quotient.out q) v⟫_ℂ) m ∧
        ∫ q : d.GmodAG, f (Quotient.out q) *
          ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ (Quotient.out q) v⟫_ℂ ∂m =
            ⟪w, D.twistConj L hL ν (T ν) v⟫_ℂ := by
  obtain ⟨T', hT', hK', hinv', heq⟩ := exists_extendSection hχ hT hK hinv
  obtain ⟨μ, -, -, -, h⟩ := D.exists_wavePacket L hL hsq
  obtain ⟨h1, h2⟩ := h T' hT' hK' hinv'
  obtain ⟨c, hc, hP⟩ := exists_integral_chiProj_mul_eq d χ m
  refine ⟨fun g => (c : ℂ) * chiProj d χ (D.wavePacket L hL μ T') g, fun IW =>
    const_mul_mem_HCSchwartzChi d χ (chiProj_mem_HCSchwartzChi d χ IW (h1 IW)) c, ?_⟩
  intro ν hν v hv w hw
  obtain ⟨h4, h5⟩ := h2 ν v hv w hw
  obtain ⟨h6, h7⟩ := hP _ (hasCentralChar_of_mem_chiSlice hχ hν) _ v w h4
  simp only [mul_assoc]
  refine ⟨h6.const_mul _, ?_⟩
  rw [integral_const_mul, ← h7, h5, heq ν hν]

end ParIndData

end GGPData

end GSpinGGP
