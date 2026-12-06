/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviLie
import GSpinGGP.Literature.HarishChandra

/-!
# Cited harmonic analysis on a Levi subgroup: uniqueness of germs

* `germ_unique_levi` — at a semisimple `x` of the Levi subgroup `M(F) = L.Mamb` of a flag Levi
  datum, the coefficients `c_O`, `O ∈ Nil_reg(𝔪_x)`, of a local expansion
  `θ(x e^X) = ∑_O c_O ĵ(O, X)` are unique (linear independence of the `ĵ(O, ·)`, Harish-Chandra).

This is the statement of `germ_unique` (`Literature/HarishChandra.lean`) for `M` in place of `G`.
Without it, `germ L.Mamb L.lie d.bilin ψ θ x O` would be the coefficient of an arbitrarily chosen
expansion (`germ` reads `Classical.choose`), and statements about germs on `M` — Waldspurger's
formula for the germs of an induced quasi-character (arXiv 0904.0314, §2.3, Lemme (ii)), the germ
of a product of quasi-characters — would not be about the germs of the source.  With it,
`germ_levi_eq_of_hasGermExpansion` (below) identifies `germ` with the coefficient of any expansion.
Used in the proof of Thesis Lemma 7.3.1.
-/

open MeasureTheory Topology

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **Linear independence of the `ĵ(O, ·)` on a Levi subgroup (Harish-Chandra).** At a
semisimple `x ∈ M(F)`, the coefficients of a local expansion `θ(x e^X) = ∑_O c_O ĵ(O, X)`,
`O ∈ Nil(𝔪_x)`, are unique on the regular orbits.

Source: Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups* (1999),
Cor 5.10 (Part I, p. 36; and Thm 5.11 = Theorem 4): for the Lie algebra `𝔤` of a connected
reductive group over a `p`-adic field of characteristic `0` and an open neighbourhood `V` of `0`,
"the functions `μ̂_O`, indexed by `O ∈ 𝒪(0)`, are linearly independent on `V ∩ 𝔤'`"; BP,
Astérisque 418, §4.5, p. 96: "It follows from the homogeneity property of the functions
`ĵ(O, .)` and their linear independence that the coefficients `c_θ,O(x)`, `O ∈ Nil_reg(g_x)`, are
uniquely defined".  Applied to `𝔪_x = lieCentralizer L.lie x`, the Lie
algebra of the centralizer `Z_M(x)` of the semisimple `x` in the connected reductive `M` (the
identifications 1, 2 and 4 of `Literature/HarishChandraLevi.lean`: `L.Mamb` is `M(F)`, `L.lie` is
`Lie(M)`, `ĵ` normalized by `d.bilin`).  `Z_M(x)` is connected reductive: it is the centralizer of
the split centre `A_M` of `M` in `Z_G(x)` (Waldspurger, arXiv 0904.0314, p. 16: "`Z_M(x′) ∩ G_{x′}
= M_{x′}` car ces deux ensembles sont égaux au commutant de `A_M` dans `G_{x′}`"), and `Z_G(x)` is
connected because the derived group `Spin(W) × Spin(V)` of `G` is simply connected (Steinberg,
Mem. AMS 80 (1968), Thm 8.1; `steinberg_centralizer_connected'`); so the nilpotent orbits of
`grpCentralizer L.Mamb x` are those of `M_x(F)`.  For small `X ∈ 𝔪_x(F)`, `x e^X` lies in
`M(F)` (`GGPData.FlagLeviDatum.eventually_mul_expA_mem_Mamb`, `GGP/LeviExp.lean`), so an expansion
determines `θ` on a neighbourhood of `x` in the regular set.  The consistency of the axiom depends
on this fact: if `x e^X ∉ M(F)` for small regular `X`, `HasGermExpansion` would be vacuous, every
`c` an expansion, and the axiom inconsistent.  As for `G`, homogeneity reduces linear independence
near `0` to Harish-Chandra's.

**The hypothesis `hnd`.**  The source's `μ̂_O` are normalized by a nondegenerate invariant form.
`jHat` is defined from the self-dual measure of the restricted form; for a degenerate restriction
that measure is `0`, `IsJHat` holds for every continuous function, and `jHat` is an arbitrary
choice, for which uniqueness can fail.  So the nondegeneracy of `d.bilin` on `𝔪_x` is assumed.  It
holds: `GGPData.FlagLeviDatum.restrictForm_lieCentralizer_nondegenerate` (`GGP/LeviNondeg.lean`);
for `G` it is the theorem `restrictForm_lieCentralizer_nondegenerate`, which is why
`germ_unique` has no such hypothesis.

Only uniqueness on `Nil_reg(𝔪_x)` is asserted (that is all `germ` reads).  As for `germ_unique`,
the axiom implies that `ĵ(O, ·)` is not eventually `0` near `0` for regular `O`, i.e. that an orbit
measure in the sense of `IsOrbitMeasure` exists for `O`: this is part of Harish-Chandra's theory,
whose statement presupposes `μ_O` and `μ̂_O`, and is not constructed here. -/
axiom germ_unique_levi (d : GGPData F) (L : d.FlagLeviDatum) (ψ : NontrivialAddChar F)
    (θ : ↥L.Mamb → ℂ) (x : ↥L.Mamb) (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (hnd : (restrictForm (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient)) d.bilin).Nondegenerate)
    (c c' : NilOrbit (grpCentralizer L.Mamb x) (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient))
      → ℂ)
    (hc : HasGermExpansion L.Mamb L.lie d.bilin ψ θ x c)
    (hc' : HasGermExpansion L.Mamb L.lie d.bilin ψ θ x c') :
    ∀ O ∈ NilReg (grpCentralizer L.Mamb x) (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient)),
      c O = c' O

/-- With uniqueness on the Levi (`germ_unique_levi`), the germ `c_{θ,O}(x)` on `M(F)` is the
coefficient of *any* local expansion. -/
theorem germ_levi_eq_of_hasGermExpansion {d : GGPData F} (L : d.FlagLeviDatum)
    (ψ : NontrivialAddChar F) {θ : ↥L.Mamb → ℂ} {x : ↥L.Mamb}
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (hnd : (restrictForm (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient)) d.bilin).Nondegenerate)
    {c : NilOrbit (grpCentralizer L.Mamb x) (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient))
      → ℂ}
    (hc : HasGermExpansion L.Mamb L.lie d.bilin ψ θ x c)
    {O : NilOrbit (grpCentralizer L.Mamb x) (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient))}
    (hO : O ∈ NilReg (grpCentralizer L.Mamb x) (lieCentralizer L.lie ((x : d.ambientˣ) :
      d.ambient))) :
    germ L.Mamb L.lie d.bilin ψ θ x O = c O := by
  have h : ∃ c, HasGermExpansion L.Mamb L.lie d.bilin ψ θ x c := ⟨c, hc⟩
  simp only [germ, hO, h, ↓reduceIte, ↓reduceDIte]
  exact germ_unique_levi d L ψ θ x hx hnd _ _ h.choose_spec hc O hO

end GSpinGGP
