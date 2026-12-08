/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.SplitCartanOdd

/-!
# Vanishing of regular nilpotent Fourier transforms off the quasi-split Cartan (BP (3.4.6))

R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary groups:
the Archimedean case*, Astérisque 418 (2020), §3.4, equation (3.4.6), second branch, p. 71
(distributional form via §1.8, p. 34).

**Printed setting (§1.1, pp. 11–13; §1.6, pp. 29–30; §1.8, pp. 33–34; §3.4, pp. 70–71).**
Let `F` be a `p`-adic field (or `ℝ`), and let `G` be a connected reductive group over `F` with Lie
algebra `𝔤` and adjoint action `(g, X) ↦ g X g⁻¹` (§1.1, pp. 11–12). For any subset `A ⊆ 𝔤(F)`,
`A_reg = A ∩ 𝔤_reg(F)` (§1.1, p. 13). Fix a continuous nontrivial unitary additive character `ψ`
of `F` and a `G(F)`-invariant nondegenerate bilinear form `B` on `𝔤(F)` (§1.6, pp. 29–30), which
determine the autodual Haar measure `dX` on `𝔤(F)`, the Fourier transform `f̂`, and for each
nilpotent orbit `O ∈ Nil(𝔤)` the Kirillov symplectic measure `dX` and orbital integral
`J_O(f) = ∫_O f(X) dX` (§1.6, p. 30; §1.8, p. 33). By Harish-Chandra (§1.8, p. 34), for any
`O ∈ Nil(𝔤)` there exists a smooth function `ĵ(O, ·)` on `𝔤_reg(F)`, locally integrable on `𝔤(F)`,
such that `J_O(f̂) = ∫_{𝔤(F)} ĵ(O, X) f(X) dX` for all `f ∈ S(𝔤(F))`.

**Printed statement (§3.4, pp. 70–71; stated without proof).**
In §3.4, p. 70, for a Levi subgroup `M` of `G` and an invariant locally integrable function `F_M`
on `𝔪(F)`, the parabolically induced distribution `i_M^G(F_M)` is represented by an invariant
function `F_G` satisfying
`(3.4.4)  D^G(X)^{1/2} F_G(X) = ∑_{Y ∈ X^M(X)} D^M(Y)^{1/2} F_M(Y)`
for almost all `X ∈ 𝔤_sreg(F)`, where `X^M(X)` is a set of representatives for the
`M(F)`-conjugacy classes in `𝔪(F)` that are `G(F)`-conjugate to `X`. Then (p. 70):
"In particular, if `G` is quasi-split, `B` is a Borel subgroup of `G` and `T_qd ⊂ B` is a maximal
torus, it follows from 3.4.4 that we have (3.4.5) ..."
Continuing on p. 71:
"Still assuming that `G` is quasi-split, we have
  `i_{T_qd}^G(1) = ∑_{O ∈ Nil_reg(𝔤)} ĵ(O, .)`
from which it follows that
`(3.4.6)  D^G(X)^{1/2} ∑_{O ∈ Nil_reg(𝔤)} ĵ(O, X) = |W(G, T_qd)|` if `X ∈ 𝔱_{qd,reg}(F)`,
                                                  `= 0`           if `X ∉ 𝔱_{qd,reg}(F)^G`,
for all `X ∈ 𝔤_reg(F)`."

**Proof status in the source.** The identity `i_{T_qd}^G(1) = ∑_{O ∈ Nil_reg(𝔤)} ĵ(O, .)` on
p. 71 is **stated without proof and without citation** ("we have"), and (3.4.6) is deduced from it
in one phrase ("from which it follows that") via (3.4.4) (`D^{T_qd} ≡ 1`, `F_{T_qd} ≡ 1`, and
`X^{T_qd}(X) = ∅` when `X ∉ 𝔱_{qd,reg}(F)^G`).

**Identifications between print and Lean.**
We specialize the second branch of (3.4.6) (integrated against a test function `f` via §1.8, p. 34)
to the split odd general spin group `G = GSpin(U, Q)` over a `p`-adic field `F` (`PAdicField F`),
where `(U, Q)` is a nondegenerate quadratic space of odd dimension `2k + 1` equipped with a split
family `w_{-k..k}` (`IsSplitFamily Q w ν k`, `ν ≠ 0`):
1. *Group, Lie algebra, and quasi-split Cartan.* `G = GSpin(U, Q)` is a connected reductive group
   over `F` with `G(F) = GSpin Q` and Lie algebra `𝔤(F) = gspin Q`. The split family `w_{-k..k}`
   gives a Witt basis of `U` (`splitCartanBasis`) exhibiting `GSpin(U, Q)` as split (hence
   quasi-split). The stabilizer `B` of the maximal isotropic flag
   `⟨w_k⟩ ⊂ ⟨w_k, w_{k-1}⟩ ⊂ ⋯ ⊂ ⟨w_k, …, w_1⟩` is a Borel subgroup of `GSpin(U, Q)`, and the
   subgroup `T_qd ⊂ B` stabilizing every coordinate line `F · w_j` (`|j| ≤ k`) is a split maximal
   torus whose Lie algebra `𝔱_qd(F) ⊂ gspin Q` is `splitCartanGSpin Q w k` (abelian,
   `commute_of_mem_splitCartanGSpin`).
2. *Regular set and exclusion of `𝔱_{qd,reg}(F)^G`.* Semisimplicity `IsSS` in the faithful Clifford
   representation `C(U)` identifies `IsRegularSS (gspin Q)` with BP's `𝔤_reg(F)`. Since
   `G(F)`-conjugation preserves `𝔤_reg(F)`, for any `Y ∈ 𝔤_reg(F)` we have
   `Y ∉ 𝔱_{qd,reg}(F)^G ↔ ∀ g ∈ GSpin Q, g Y g⁻¹ ∉ splitCartanGSpin Q w k`.
3. *Bilinear form, measures, and Fourier transform.* `B = cliffTraceBilin Q` is a
   `GSpin Q`-invariant nondegenerate symmetric bilinear form on `gspin Q` (`cliffTraceBilin_symm`,
   `cliffTraceBilin_conj`, `restrictForm_cliffTraceBilin_gspin_nondegenerate`), fixing BP's
   autodual Haar measure (`selfDualHaar`), Fourier transform (`fourierLie`), and Kirillov orbit
   measures (`orbitMeasure`, unique by `isOrbitMeasure_unique_gspin` in
   `TraceFormula/OddFactorVanish.lean`).
4. *Integrated form.* For any test function `f ∈ C_c^∞(𝔤(F))` (`IsTestFn f`) vanishing off
   `𝔤_reg(F) \ 𝔱_{qd,reg}(F)^G`, `Nil_reg(𝔤)` is finite (in fact a singleton for split
   `GSpin(2k + 1)`), and summing Harish-Chandra's defining identity `J_O(f̂) = ∫ ĵ(O, Y) f(Y) dY`
   (BP §1.8, p. 34) over `O ∈ Nil_reg(𝔤)` yields
   `∑_{O ∈ Nil_reg(𝔤)} ∫ f̂ dμ_O = ∫ f(Y) (∑_{O ∈ Nil_reg(𝔤)} ĵ(O, Y)) dY = 0`,
   since for every `Y` with `f(Y) ≠ 0`, `Y ∈ 𝔤_reg(F) \ 𝔱_{qd,reg}(F)^G`, so `D^G(Y)^{1/2} > 0`
   and (3.4.6) gives `∑_{O ∈ Nil_reg(𝔤)} ĵ(O, Y) = 0` pointwise (no null-set argument is needed).
   If for some `O` no `IsOrbitMeasure` exists in Lean, `orbitMeasure` defaults to `0` and its
   integral is `0`, so the axiom encodes no hidden existence assumption.

The passage from `gspin Q` to `soSub Q`, the implication from non-splitting of `(adV Q Y).charpoly`
to non-conjugacy into `splitCartanGSpin Q w k`, and the deduction of a split family from
`(NilReg (GSpin Q) (soSub Q)).Nonempty` are proved outside `Literature/` (in
`GGP/SplitCartanOdd.lean` and `TraceFormula/OddFactorVanish.lean`).
-/

noncomputable section

open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **BP Astérisque 418, (3.4.6), second branch** (p. 71; **stated without proof and without
citation** via `i_{T_qd}^G(1) = ∑_{O ∈ Nil_reg(𝔤)} ĵ(O, ·)`), in distributional form (§1.8,
p. 34) for the split odd general spin group `GSpin(U, Q)` (`dim U = 2k + 1`, split family
`w_{-k..k}`) with split Cartan subalgebra `splitCartanGSpin Q w k`.

A *derived* axiom: BP's (3.4.6) (printed without proof) integrated against `f` via BP §1.8 (p. 34)
and specialized to `G = GSpin(U, Q)` on `𝔤 = gspin Q`; every identification step is written out in
the module docstring. Descent to `soSub Q` and the characteristic-polynomial criterion are proved
in `GGP/SplitCartanOdd.lean` and `TraceFormula/OddFactorVanish.lean`. -/
axiom bp_eq_3_4_6_gspin (ψ : NontrivialAddChar F)
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {Q : QuadraticForm F U} (hQ : IsNondeg Q)
    {w : ℤ → U} {ν : F} {k : ℕ} (hν : ν ≠ 0) (hw : IsSplitFamily Q w ν k)
    (hdim : Module.finrank F U = 2 * k + 1)
    (f : ↥(gspin Q) → ℂ) (hf : IsTestFn f)
    (hsupp : ∀ Y : ↥(gspin Q), f Y ≠ 0 →
      IsRegularSS (gspin Q) (Y : CliffordAlgebra Q) ∧
      ∀ g ∈ GSpin Q, (g : CliffordAlgebra Q) * (Y : CliffordAlgebra Q) *
        (↑g⁻¹ : CliffordAlgebra Q) ∉ splitCartanGSpin Q w k) :
    ∑ᶠ O ∈ NilReg (GSpin Q) (gspin Q),
      ∫ X, fourierLie (gspin Q) (cliffTraceBilin Q) ψ f X
        ∂(orbitMeasure (GSpin Q) (gspin Q) (cliffTraceBilin Q) ψ O) = 0

end GSpinGGP
