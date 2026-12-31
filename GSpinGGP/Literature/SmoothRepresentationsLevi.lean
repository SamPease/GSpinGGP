/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.Levi

/-!
# Cited result on smooth representations of the Levi quotient: Cartier (Bernstein)

* `cartier_admissible_leviQuot` — Cartier, *Representations of p-adic groups: a survey*, §2.7,
  Corollary 2.3 (resting on Bernstein 1974, Thm 1), for the Levi quotient `M = P/U` of a flag
  stabilizer `P` of `G = GSpin(W) × GSpin(V)`: the smooth vectors of an irreducible unitary
  representation of `M` form an admissible representation.

The same corollary for `G(F)` itself is `cartier_smoothVectors_dense_admissible`
(`Literature/SmoothRepresentations.lean`). This file is separate because `LeviQuot`
(`GGP/Levi.lean`) is defined after that file. Only admissibility is assumed: the density of the
smooth vectors holds in every group with small open subgroups and is a theorem here
(`UnitaryRep.dense_smoothVectors`).
-/

noncomputable section

namespace GSpinGGP

/-- **Cartier, Corollary 2.3, for the Levi quotient `M = P/U`** (P. Cartier, *Representations of
p-adic groups: a survey*, PSPUM 33 Part 1 (1979), §2.7, p. 133): "Let `(π, V)` be any irreducible
unitary representation of `G`. Let `V_∞` be the space of vectors in `V` stable by `π(K)` for some
compact open subgroup `K` of `G`. Then `V_∞` is dense in `V` and stable under `G`, hence affords a
smooth representation `π_∞` of `G`. The representation `(π_∞, V_∞)` is admissible." Only the last
sentence is stated here; density is `UnitaryRep.dense_smoothVectors`. The corollary follows from
Bernstein's bound (Cartier Thm 2.8 and its proof via Thm 2.7, p. 132; I. N. Bernstein, *All
reductive p-adic groups are tame*, Funct. Anal. Appl. 8 (1974), 91–93, Thm 1).

**Cartier's hypotheses on `G`.** p. 113, convention 3: "By a local field we mean a
nonarchimedean local field with finite residue field." §2.1, p. 126: "As usual, `F` is a local
field. Let `n ≥ 1` be an integer and let `G` be an algebraic subgroup of `GL_n(F)`", that is
(§1.2(f), p. 115) the set of `F`-rational points of an algebraic group defined over `F`, with the
topology induced from `GL_n(F)`; p. 127: "From now on, we assume `G` is reductive and
connected." So the corollary applies to `G = M(F)` for a connected reductive `F`-group `M`, with
its `p`-adic topology. A `p`-adic field (`PAdicField F`) is such a local field.

**Specialization to `M = P/U` (`d.LeviQuot FW FV`).** Here `G = GSpin(W) × GSpin(V)` (`↥d.G`),
`P = P_{F_W} × P_{F_V}` is the stabilizer of the isotropic flags `F_W`, `F_V`
(`GGPData.whittB`) and `U = N_{F_W} × N_{F_V}` (`GGPData.whittU`). The steps from Cartier's
statement to this one:

1. *`P` is `P(F)` for a parabolic `F`-subgroup `P` of the connected reductive group
   `GSpin(W) × GSpin(V)`, and `U` is the group of `F`-points of its unipotent radical.*
   `whittB` is the preimage under `GSpin → SO` of the stabilizer of the flags in
   `SO(W) × SO(V)`, a parabolic subgroup (Thesis §5.1.2); the preimage of a parabolic subgroup
   under this central surjection (kernel the central torus `G_m × G_m`) is parabolic.
   `whittU` (`flagUnip`)
   consists of the `g ∈ P` acting trivially on the graded pieces of the flags (so `g` lies over
   the unipotent radical of the stabilizer in `SO`) with `g − 1` nilpotent in the Clifford
   algebra. The preimage in `G(F)` of the unipotent radical of the `SO`-stabilizer is
   `G_m(F) · U(F)`, and `z u − 1` (`z` a scalar, `u` unipotent) is nilpotent only for `z = 1`,
   so the nilpotency condition cuts out exactly `U(F)`. In the repository: `P` and `U` are
   closed (`GGPData.isClosed_whittB`, `GGPData.isClosed_whittU`), `U ≤ P` is normal
   (`GGPData.whittU_le_whittB`, `GGPData.whittU_normal`). That these are the `F`-points of
   algebraic groups is not formalized (there are no algebraic groups in the repository).
2. *`P/U` is isomorphic, as a topological group, to a closed subgroup `M'` of `G(F)`.* For
   splittings of the weight filtrations of the flags (`exists_flagSplitting`,
   `GGPData.exists_flagLeviDatum`), `M' = flagLeviG`, the elements whose image in
   `SO(W) × SO(V)` preserves every weight space of the splittings, is a closed complement of `U`
   in `P` (`GGPData.FlagLeviDatum.isLevi`), and `GGPData.IsLevi.leviQuotContinuousMulEquiv`
   gives `M' ≃ₜ* P/U` (the inverse is continuous by `GGPData.IsLevi.continuous_proj`); together
   `GGPData.exists_isLevi_continuousMulEquiv`. Since `M'` is closed in `G(F)`
   (`GGPData.IsLevi.isClosed`), its subspace topology is Cartier's topology (§1.2(f); for
   `G(F)` itself this is the identification already made for
   `cartier_smoothVectors_dense_admissible`), and `P/U` carries the quotient topology.
3. *`M'` is the group of `F`-points of a connected reductive `F`-group, namely the centralizer
   `Z_G(A)` of a split torus `A`.* Let `S ⊆ SO(W) × SO(V)` be the split torus acting on the
   weight-`w` space of the splittings by a scalar `t_w` (`t_0 = 1`, `t_{−w} = t_w⁻¹`), and `A`
   its preimage in `G`; `A` is a split torus (an extension of `S` by the central
   `G_m × G_m`, hence connected, and commutative, since its commutators lie in the kernel
   `G_m × G_m`, have spinor norm `1` in each factor, so lie in `μ₂ × μ₂`, and `A` is connected). Its
   group of `F`-points is `wtScalar`, which lies in `M'`
   (`wtScalar_le_flagLevi`).
   `M' ⊆ Z_G(A)(F)`: for `g ∈ M'` the image of `g a g⁻¹ a⁻¹` in `SO` is `1`, so
   `a ↦ g a g⁻¹ a⁻¹` is a homomorphism from `A` to the central `G_m × G_m` with values in
   `μ₂ × μ₂` (spinor norm), hence trivial since `A` is connected. Conversely, an element
   centralizing `A`
   has image commuting with `S`, so it preserves the eigenspaces of `S`, which are the weight
   spaces. Cartier, p. 127: "Any parabolic subgroup `P` can be embedded into a parabolic pair",
   where a parabolic pair `(P, A)` is subject to: "If `N` is the unipotent radical of
   `P` …, there exists a connected reductive algebraic subgroup `M` of `G` such that
   `P = M·N` (semidirect product) and `A` is the largest split torus contained in the center
   of `M`. … Given `(P, A)`, the group `M` is the centralizer of `A` in `G`." Here
   `P = Z_G(A) · U`, and that `Z_G(A)` is a connected reductive group (a Levi subgroup of `P`) is
   the identification accepted at this step; it is not formalized. (`A` can be smaller than the
   largest split torus `A_{M'}` in the centre of `M'`, when a weight-`0` space is a hyperbolic
   plane; then `A ⊆ A_{M'}` and `M'` centralizes `A_{M'}`, so `Z_G(A_{M'}) = Z_G(A) = M'` and
   `(P, A_{M'})` is Cartier's parabolic pair.)
4. *Representations.* `V_∞` is `smoothVectors π`, the vectors with open stabilizer; in `P/U`
   this is the same set, since every open subgroup contains a compact open one (van Dantzig,
   `GGPData.exists_compactOpenSubgroup_subset_leviQuot`). Stability under `M` is built into
   `smoothRep π` (a subrepresentation); admissibility is `Representation.IsAdmissible` (smooth,
   and `V^K` finite-dimensional for every compact open `K`); an irreducible unitary
   representation is `UnitaryRep.IsIrreducible`. These are the notions of the axiom for `G(F)`,
   `cartier_smoothVectors_dense_admissible`, and admissibility and smooth vectors transport along
   isomorphisms of topological groups (`Representation.isAdmissible_comp_continuousMulEquiv_iff`,
   `smoothVectors_comapCME`). -/
axiom cartier_admissible_leviQuot {F : Type} [NontriviallyNormedField F] [PAdicField F]
    (d : GGPData F) (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (π : UnitaryRep (d.LeviQuot FW FV)) (hπ : π.IsIrreducible) : (smoothRep π).IsAdmissible

end GSpinGGP
