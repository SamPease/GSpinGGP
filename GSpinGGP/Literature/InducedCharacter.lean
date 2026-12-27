/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParabolicLie
import GSpinGGP.TraceFormula.InducedCharacter

/-!
# Induced characters and their germs (cited)

Two derived literature axioms on the character and local germ expansion of a function parabolically
induced from a Levi subgroup `M(F) = L.Mamb` of `G(F) = GSpin(W) × GSpin(V)`:

* `bp_eq_3_4_3_parInd`: the distribution character of `i_P^G(σ)` for an irreducible tempered
  representation `σ` of `M(F) ≃ P(F)/U(F)` is given by `i_M^G(θ_σ)` (`GGPData.indFun`;
  Beuzart-Plessis (3.4.3), p. 70; van Dijk, Theorems 2–3 and Remark, pp. 233, 238).  Used in the
  proof of Thesis Prop. 7.4.1(i).
* `waldspurger2010_lemme_2_3`: the induced function `i_M^G(θ^M)` of a quasi-character `θ^M` of
  `M(F)` has a local expansion at every semisimple `x ∈ G(F)`, with regular nilpotent germs given
  by Waldspurger's formula (Waldspurger, arXiv:0904.0314, §2.3, Lemme, p. 15).  Used in the proof
  of Thesis Lemma 7.3.1 (and Prop. 7.4.1(i)).
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-- **The character of a parabolically induced representation is the induced function**
(Beuzart-Plessis (3.4.3); van Dijk).  For `σ` irreducible tempered on `M(F) ≃ P(F)/U(F)`, the
character of `i_P^G(σ)` is the distribution given by the function
`i_M^G(θ_σ)(x) = D^G(x)^{-1/2} ∑_{y ∈ X^M(x)} D^M(y)^{1/2} θ_σ(y)` (`GGPData.indFun`).

Sources (printed statements):
* R. Beuzart-Plessis, *A local trace formula for the Gan-Gross-Prasad conjecture for unitary
  groups: the archimedean case*, Astérisque 418 (2020), §3.4, p. 70, for `G` connected reductive
  over a local field of characteristic `0` and `M` a Levi subgroup:
  "If `σ ∈ Temp(M)` and `π = i_M^G(σ)`, then we have (3.4.3) `θ_π = i_M^G(θ_σ)`"; and for `F_M`
  an invariant and locally integrable function on `M(F)`, `i_M^G(F_M)` is "representable by an
  invariant locally integrable function `F_G` on `G(F)`" satisfying
  (3.4.2) `D^G(x)^{1/2} F_G(x) = ∑_{y ∈ X^M(x)} D^M(y)^{1/2} F_M(y)` "for almost all
  `x ∈ G_sreg(F)`", where `X^M(x)` is "a set of representatives for the `M(F)`-conjugacy classes
  of elements in `M(F)` that are `G(F)`-conjugate to `x`".  Also p. 70: for an invariant
  distribution `T` on `M(F)`, `T_P` "is also invariant and doesn't depend on the choices of `P` or
  `K`".  Both (3.4.2) and (3.4.3) are stated there without proof.
* G. van Dijk, *Computation of certain induced characters of `p`-adic groups*, Math. Ann. 199
  (1972), 229–240, Theorems 2 (p. 233) and 3 (p. 238), with proof, for supercuspidal `ρ` on a
  connected reductive `p`-adic group of characteristic `0`; the Remark on p. 238 extends Theorems 2
  and 3 to "every admissible representation `ρ` of `M`" whose character is a distribution given by
  a locally integrable function `Θ_ρ` on `M`, locally constant on the set of regular elements of
  `M`.  By Harish-Chandra (*Admissible invariant distributions on reductive p-adic groups*, AMS
  ULS 16, 1999, Thm 16.3, p. 75), every irreducible admissible `σ` has this property.  van Dijk's
  sum in Theorem 3 runs over `W(A, A_Γ)`, which he identifies (p. 237) with the union
  `⋃ W_G(Γ₀)/W_M(Γ₀)` over non-`M`-conjugate Cartan subgroups `Γ₀` of `M` that are `G`-conjugate
  to `Γ`; for `γ ∈ Γ` regular these index the classes of `X^M(γ)`.

Hypothesis and conclusion map:
* `hσ : IsTempered D.σ` corresponds to "`σ ∈ Temp(M)`" (Beuzart-Plessis, p. 70; §2.2, p. 43).
* `hLW : L.FW = D.FW`, `hLV : L.FV = D.FV` identify the Levi factor `L.Mamb` of `P = whittB D.FW
  D.FV` with the quotient `P(F)/U(F)` on which `D.σ` acts.
* Conclusion `(smoothRep (d.parInd D)).IsCharacterOf (d.indFun L (characterOn …))` corresponds to
  (3.4.3) with (3.4.2) (Beuzart-Plessis, p. 70) and Theorem 3 + Remark (van Dijk, p. 238).

Steps from the sources to this statement (identifications):
1. *Groups and Levi factor.* `G(F) = GSpin(W) × GSpin(V)` is the group of `F`-points of a
   connected reductive group over `F` (`PAdicField F`: non-archimedean local field of
   characteristic `0`), `P = whittB D.FW D.FV` is a parabolic subgroup, `L.Mamb` is a Levi factor
   of `P` (`hLW`, `hLV`), and `hLW ▸ hLV ▸ L.equivLeviQuot : L.Mamb ≃ₜ* P(F)/U(F)`.  The
   representation `σ` of `M(F)` is `D.σ.comapCME (hLW ▸ hLV ▸ L.equivLeviQuot)`, irreducible and
   tempered with `D.σ`.
2. *`Temp(M)`.* Beuzart-Plessis (§2.2, p. 43, (2.2.3)) defines temperedness by matrix-coefficient
   decay `|(σ(m)e, e')| ≪ Ξ^M(m)` for smooth vectors; our `IsTempered` is irreducible unitary and
   weakly contained in the left regular representation.  Only the forward implication (weak
   containment in `L²(M)` implies boundedness of matrix coefficients by `Ξ^M`) is needed here: for
   unimodular locally compact groups with an Iwasawa decomposition, this is proved in
   `IwasawaDecomp.exists_norm_coeff_le` (`HarmonicAnalysis/TemperedCoefficient.lean`), matching
   M. Cowling, U. Haagerup & R. Howe, *Almost `L²` matrix coefficients*, J. reine angew. Math. 387
   (1988), 97–110, Thm. 2, pp. 99–100 (eq. (8), stated there for semisimple algebraic groups and
   cited by Beuzart-Plessis p. 43 next to (2.2.3)–(2.2.4)).  Moreover, the van Dijk route does not
   need temperedness at all: `σ^∞` is irreducible and admissible
   (`smoothRep_isIrreducible_isAdmissible_Mamb`), so van Dijk's Remark (p. 238) applies via
   Harish-Chandra Thm. 16.3 (p. 75).
3. *The induced representation.* `d.parInd D` acts by right translation on functions satisfying
   `f(pg) = δ_P(p)^{1/2} σ(p) f(g)` (`ParIndData.smoothSpace`, `ParIndData.preInner_rightTrans`),
   matching Beuzart-Plessis §2.3, p. 45 (van Dijk uses the equivalent left-translation model via
   `g ↦ g⁻¹`).  For admissible `σ`, the smooth vectors of `d.parInd D` are identified with the
   smooth parabolic induction `i_P^G(σ^∞)` in `ParIndData.smoothIndEquivParInd`
   (`GGP/ParIndSmooth.lean`).  Beuzart-Plessis takes `K` special in the definition of `f^{(P)}`,
   and remarks (p. 70) that `T_P` does not depend on `P` or `K`; for any compact `D.K`
   satisfying `G = P K`, the `L²`-norm defined by integration over `D.K` is a positive multiple of
   Beuzart-Plessis's invariant norm on `P\G` (`IwasawaDecomp.exists_integral_K_eq_mul`, applied
   with Beuzart-Plessis's special maximal compact subgroup as the second compact subgroup), so the
   representation `d.parInd D` is unchanged up to unitary equivalence.
4. *Characters and invariance of the representative.* `Representation.IsCharacterOf` asserts local
   integrability and `∫ θ f = tr π^∞(f)` for test functions `f` (`isCharacterOf_smoothRep` equates
   this with `IsCharacterOf (d.parInd D)`).  Since this is an identity of distributions, equality
   "for almost all `x ∈ G_sreg(F)`" in (3.4.2) suffices.  (3.4.2) is printed for an *invariant*
   `F_M`, and `GGPData.indFun` evaluates `θM` at one chosen point of each class, so invariance is
   needed.  The function used here, `characterOn … (regularSet L.Mamb L.lie)`, is continuous on
   `M_reg(F)` (`hc_character_exists_admissible_levi`).  Its conjugate by any `m ∈ M(F)` is also a
   character function of `σ` continuous on `M_reg(F)`; the two agree a.e., hence everywhere on the
   open set `M_reg(F)`.  Thus it is conjugation-invariant on `M_reg(F)`, and coincides with
   Beuzart-Plessis's `θ_σ` there.  For `x ∈ G_reg(F)` the sum reads only points of `M_reg(F)`
   (`FlagLeviDatum.mem_regularSet_of_conj_mem_regularSet`).
5. *The right-hand side.* `GGPData.indFun` is (3.4.2) solved for `F_G(x)`; `X^M(x)` is finite at
   every semisimple `x` (`FlagLeviDatum.finite_relConjClasses_of_isSS`).  Its values at
   non-regular `x` lie on a null set and are not seen by `IsCharacterOf`.

Not literally printed in the sources:
* Beuzart-Plessis states (3.4.2)–(3.4.3) without proof; van Dijk proves Theorems 2–3 for
  supercuspidal `σ` and states the extension to admissible representations with locally integrable,
  locally constant character on `M'` as an unproved Remark (p. 238).
* The algebraic-group identifications of `GSpin(W) × GSpin(V)`, `whittB`, and `L.Mamb` are checked
  in the docstring rather than formalized via algebraic groups.

Used in the proof of Thesis Prop. 7.4.1(i).  No properness of `P` is assumed: for empty flags
(`M = G`) the statement is `θ_σ = θ_σ`. -/
axiom bp_eq_3_4_3_parInd {F : Type} [NontriviallyNormedField F] [PAdicField F]
    (d : GGPData F) (D : d.ParIndData) (L : d.FlagLeviDatum)
    (hLW : L.FW = D.FW) (hLV : L.FV = D.FV) (hσ : IsTempered D.σ) :
    (smoothRep (d.parInd D)).IsCharacterOf
      (d.indFun L (characterOn (D.σ.comapCME (hLW ▸ hLV ▸ L.equivLeviQuot))
        (regularSet L.Mamb L.lie)))

open Classical in
/-- **Germs of an induced quasi-character** (Waldspurger, *Une formule intégrale reliée à la
conjecture locale de Gross–Prasad, 2e partie : extension aux représentations tempérées*,
arXiv:0904.0314 (= Astérisque 346 (2012), 171–312), §2.3, Lemme, p. 15).  If `θ^M` is a
quasi-character of `M(F)`, then `θ = i_M^G(θ^M)` has a local expansion at every semisimple
`x ∈ G(F)`, whose coefficient at a regular nilpotent orbit `O` of `𝔤_x` is
`c_{θ,O}(x) = ∑_{x' ∈ X^M(x)} D^G(x)^{-1/2} D^M(x')^{1/2} ∑_{O'} [g O : O'] c_{θ^M,O'}(x')`,
where `g x g⁻¹ = x'` and `O'` runs over the regular nilpotent orbits of `𝔪_{x'}`.

Source (printed statement; page numbers are those of arXiv:0904.0314):
* Waldspurger, §1.1, p. 4: `F` is a non-archimedean local field of characteristic `0`, `G` a
  connected reductive group over `F`; §2.3, Lemme, p. 15, for a Levi subgroup `M` of `G`:
  "Soit `θ^M` un quasi-caractère de `M(F)` et `θ = Ind_M^G(θ^M)`. Alors (i) `θ` est un
  quasi-caractère de `G(F)` ; (ii) soient `x` un élément semi-simple de `G(F)` et
  `O ∈ Nil(𝔤_x)` une orbite régulière ; on a l'égalité
  `c_{θ,O}(x) = ∑_{x' ∈ X^M(x)} ∑_{g ∈ Γ_{x'}/G_x(F)} ∑_{O' ∈ Nil(𝔪_{x'})}
  D^G(x)^{-1/2} D^M(x')^{1/2} [Z_M(x')(F) : M_{x'}(F)]^{-1} [gO : O'] c_{θ^M,O'}(x')`."
  Here `Γ_{x'} = {g ∈ G(F) : g x g⁻¹ = x'}` (p. 15), `X^M(x)` is any fixed set of representatives
  of the `M(F)`-conjugacy classes of elements of `M(F)` that are `G(F)`-conjugate to `x` (p. 14),
  and `[O : O^M] = 1` if `O ∩ (O^M + 𝔲(F))` contains a nonempty open subset of `O^M + 𝔲(F)`, `0`
  otherwise (pp. 14–15).  See also Beuzart-Plessis, Astérisque 418 (2020), Prop. 4.7.1, p. 100
  (for the average `c_θ(x)` over regular `O`).

Hypothesis and conclusion map:
* `hθ : IsQuasiCharacter L.Mamb L.lie d.bilin ψ θM` corresponds to "`θ^M` un quasi-caractère de
  `M(F)`" (Lemme, p. 15).
* `hx : IsSS F ((x : d.ambientˣ) : d.ambient)` corresponds to "`x` un élément semi-simple de
  `G(F)`" (Lemme (ii), p. 15).
* `r`, `g`, `hr`, `hg` select an arbitrary set of representatives `X^M(x)` ("fixons un ensemble
  `𝒳^M(x)` de représentants", p. 14) together with conjugating elements `g c ∈ Γ_{r c}` (p. 15).
* First conjunct `HasGermExpansion … (d.indFun L θM) x cx` gives the local expansion half of (i)
  (conjugation invariance of `d.indFun L θM` is proved in `GGPData.indFun_conj`).
* Second conjunct gives (ii) for every regular nilpotent orbit `O ∈ Nil_reg(𝔤_x)`.

Steps from the source to this statement (identifications and hypothesis checks):
1. *The sum over `Γ_{x'}/G_x(F)` has one term and the index is `1`.*  `Γ_{x'}` is a principal
   homogeneous space under `Z_G(x)(F)` (p. 15).  The derived group of `G` is `Spin(W) × Spin(V)`,
   a factor of dimension `≤ 2` contributing the trivial group; it is simply connected, so `Z_G(x)`
   is connected for every semisimple `x` (Steinberg's theorem: G. Malle & D. Testerman, *Linear
   Algebraic Groups and Finite Groups of Lie Type*, Cambridge UP, 2011, Thm. 14.16(a), p. 117,
   over an algebraically closed field; concrete description proved without literature axioms in
   `steinberg_centralizer_connected'`, `GGP/Centralizers.lean`), i.e. `Z_G(x) = G_x`, and
   `Γ_{x'}/G_x(F)` is a singleton represented by `g c`.  Likewise `Z_G(x') = G_{x'}`, and
   `Z_M(x') ∩ G_{x'} = M_{x'}` (Waldspurger, p. 16: "ces deux ensembles sont égaux au commutant de
   `A_M` dans `G_{x'}`"), so `Z_M(x') = M_{x'}` and `[Z_M(x')(F) : M_{x'}(F)] = 1`.
2. *Only regular `O'`.*  Waldspurger (p. 15) remarks: "si `[O : O^M] = 1` et si l'une des deux
   orbites est régulière, l'autre l'est aussi"; thus for `O` regular the sum over `Nil(𝔪_{x'})`
   restricts to `Nil_reg(𝔪_{x'})`.
3. *The parabolic subgroup of `G_{x'}`.*  `[g O : O']` is taken in `𝔤_{x'}` for a parabolic
   subgroup with Levi `M_{x'}`; any choice is allowed ("Fixons `P = MU ∈ 𝒫(M)`", p. 14).  We take
   `P ∩ G_{x'}`, which is an `F`-parabolic subgroup of `G_{x'}` with Levi `M_{x'}` and nilradical
   `lieCentralizer (d.unipLie L.FW L.FV) (r c)` (by the cocharacter argument written in
   identifications 2–3 of `waldspurger_regular_isInducedFrom`, `Literature/InducedOrbit.lean`).
   `IsInducedFrom` is verbatim the printed condition on `O ∩ (O' + 𝔲(F))` for the module topology
   of `d.ambient`.
4. *Finite sums.*  `X^M(x)` is finite for semisimple `x`
   (`FlagLeviDatum.finite_relConjClasses_of_isSS`), and for a given regular `O` at most one regular
   `O'` has `[g O : O'] = 1` (p. 17; `waldspurger_regular_isInducedFrom`).
5. *Normalization of `ĵ`.*  Both sides use the normalization of Waldspurger, Compositio Math. 146
   (2010), §1.2: a nondegenerate invariant symmetric bilinear form on `𝔤` (`d.bilin`), its
   restrictions to `𝔤_x` and `𝔪_{x'}`, and self-dual measures.  Nondegeneracy on `𝔤_x` and
   `𝔪_{x'}` holds unconditionally (`restrictForm_lieCentralizer_nondegenerate`,
   `FlagLeviDatum.restrictForm_lieCentralizer_nondegenerate`).  The coefficients also depend on the
   measure on each nilpotent orbit.  Compositio Math. 146 (2010), §1.2, p. 1186, gives an orbit
   `O` the self-dual ("autoduale") measure of the symplectic form induced at `X ∈ O` by
   `(Y, Z) ↦ ⟨X, [Y, Z]⟩` on `𝔤/𝔤_X`.  `LocalGroups.IsOrbitMeasure` uses `(Y, Z) ↦ ⟨Y, [X, Z]⟩`,
   which by invariance is the same form up to sign, and the sign does not change the self-dual
   measure.  This normalization is used on both `G_x` and `M_{x'}`, with the same `ψ`.
6. *(i) and (ii) together.*  The coefficients `c_{θ^M,O'}(x')` at regular `O'` are uniquely
   determined (`germ_unique_levi`), so `germ L.Mamb L.lie d.bilin ψ θM (r c) O'` reads
   `c_{θ^M,O'}(x')`.
7. *The function, and a.e. versus everywhere.*  `GGPData.indFun` equals Waldspurger's (1), p. 14,
   at every point of `G_reg(F)`, and `x e^X` is regular in `G` for `X ∈ 𝔤_x` regular and small.
   Here `IsQuasiCharacter` gives the invariance of `θM` only on `M_reg(F)`.  Replace `θM` by its
   product with the indicator function of `M_reg(F)`, which is stable under conjugation and has
   null complement: the product is invariant on `M(F)` and has the same local expansions, hence
   the same germs.  For `x ∈ G_reg(F)` every element of `M(F)` conjugate to `x` in `G(F)` lies in
   `M_reg(F)` (`FlagLeviDatum.mem_regularSet_of_conj_mem_regularSet`), so `indFun` at `x` is the
   same for both functions and does not depend on the representatives chosen in `X^M(x)`.
   His expansion (2) holds for almost all `X`; `HasGermExpansion` asks for all regular `X` near
   `0`.  Both sides are continuous there: `ĵ(O, ·)` is continuous on the regular set; `θM` is
   locally constant on `M_reg(F)` (at a regular point only `O = 0` occurs), and near a regular
   `x₀` every element is conjugate to some `t ∈ G_{x₀}(F)` near `x₀` with `G_t = G_{x₀}`, for
   which `X^M(t)` is given by the same conjugating elements as `X^M(x₀)`, so `indFun` is locally
   constant on `G_reg(F)` (cf. Compositio Math. 146 (2010), §4.1, p. 1194: a quasi-character is
   "localement constant sur `G_reg(F)`").  An a.e. equality of continuous functions on an open set
   holds everywhere.

Not literally printed in the source:
* At the end of his proof (pp. 17–18), Waldspurger cites his earlier Lemme 11.4 of Compositio
  Math. 146 (2010), proved there for special orthogonal groups, noting "la démonstration de cette
  propriété n'utilisait pas cette particularité", and on p. 17 states the existence of a regular
  inducing orbit without proof; the Lemme itself is stated in full generality for connected
  reductive groups.
* The algebraic-group identifications of `G`, `M`, `G_x`, `M_{x'}`, `P ∩ G_{x'}`, and the
  connectedness of `Z_G(x)` for `GSpin` (dropping the `Γ_{x'}/G_x(F)` sum and index factor) are
  checked in the docstring rather than formalized via algebraic groups.

Used in the proof of Thesis Lemma 7.3.1 (and Prop. 7.4.1(i)). -/
axiom waldspurger2010_lemme_2_3 {F : Type} [NontriviallyNormedField F] [PAdicField F]
    (d : GGPData F) (ψ : NontrivialAddChar F) (L : d.FlagLeviDatum)
    (θM : ↥L.Mamb → ℂ) (hθ : IsQuasiCharacter L.Mamb L.lie d.bilin ψ θM)
    (x : ↥d.G) (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (r : ConjClasses ↥L.Mamb → ↥L.Mamb) (g : ConjClasses ↥L.Mamb → d.ambientˣ)
    (hr : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ), ConjClasses.mk (r c) = c)
    (hg : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
      g c ∈ d.G ∧ g c * (x : d.ambientˣ) * (g c)⁻¹ = (r c : d.ambientˣ)) :
    ∃ cx, HasGermExpansion d.G d.lie d.bilin ψ (d.indFun L θM) x cx ∧
      ∀ O ∈ NilReg (grpCentralizer d.G (x : d.ambientˣ))
          (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)),
        cx O = ((Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ))⁻¹ *
          ∑ᶠ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
            (Real.sqrt (weylDisc L.lie (r c : d.ambientˣ)) : ℂ) *
            ∑ᶠ O' ∈ NilReg (grpCentralizer L.Mamb (r c : d.ambientˣ))
                (lieCentralizer L.lie ((r c : d.ambientˣ) : d.ambient)),
              if IsInducedFrom
                  (lieCentralizer (d.unipLie L.FW L.FV) ((r c : d.ambientˣ) : d.ambient) :
                    Set d.ambient)
                  (conjAd F (g c) '' (Subtype.val '' nilOrbitSet O)) (Subtype.val '' nilOrbitSet O')
              then germ L.Mamb L.lie d.bilin ψ θM (r c) O' else 0

end GSpinGGP
