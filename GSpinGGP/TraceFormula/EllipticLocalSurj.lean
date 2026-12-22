/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.NontrivialAddChar
import GSpinGGP.TraceFormula.EllipticLieDescent
import GSpinGGP.TraceFormula.EllipticSemisimple
import GSpinGGP.TraceFormula.InvariantSets
import GSpinGGP.TraceFormula.ScuspBasic

/-!
# Local surjectivity of `f ↦ θ_f` near an elliptic point

Every point `g` of the closure of the elliptic regular set of `G(F)` has an invariant, open and
closed, `A_G(F)`-stable neighbourhood `U`, compact modulo conjugation and `A_G(F)`, on which
`f ↦ θ_f` is onto `QC_c(U)` (`LitTF.exists_scuspSurjOn_nhd_ell`): the local step in the proof of
Beuzart-Plessis, Astérisque 418, Cor 5.7.2(i), p. 125 (proof p. 126) = Thesis Cor 4.8.3(i), p. 71,
without the hypothesis that the centre of `G(F)` is compact.

* `exists_scusp_lift_ell` (`sorry`): near an elliptic `x`, a quasi-character of `𝔤_x(F)` supported
  in a good neighbourhood `ω` of `0` is `X ↦ θ_f(x e^X)` on `ω` for a strongly cuspidal
  `f ∈ C_c^∞(G(F))` (Waldspurger 2010, §3.1, Prop. 6.4 and Lemme 6.2).
* `LitTF.scuspSurjOn_of_forall_exists_thetaF_eq`: matching `θ₀` by `θ_f` on `Ω ∩ G_reg(F)` is enough
  for `ScuspSurjOn d Ω`.
* `LitTF.exists_scuspSurjOn_nhd_ell`: the theorem, from `exists_scusp_lift_ell`, the descent of
  quasi-characters to `𝔤_x(F)` (`GGPData.exists_nhds_isLieQuasiCharacter_descendLie`), translation
  by `A_G(F)` (`LitTF.ScuspSurjOn.preimage_AG_mul`) and gluing (`LitTF.scuspSurjOn_iUnion`).
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-- **Lift of quasi-characters of `𝔤_x(F)` to strongly cuspidal functions on `G(F)`, near an
elliptic `x`** (Waldspurger, *Une formule intégrale reliée à la conjecture locale de Gross–Prasad*,
Compositio Math. 146 (2010), = W1, printed pages; for `G` connected reductive over `F`, §1.1,
p. 1184, applied to `G = GSpin(W) × GSpin(V)` and to `G_x`).  There are arbitrarily small good
neighbourhoods `ω` of `0` in `𝔤_x(F)`, with `G`-domain `Ω = (x exp ω)^{G(F)}`, such that every
quasi-character `θ'` of `𝔤_x(F)` vanishing off `ω` is `X ↦ θ_f(x e^X)` on `ω` (at regular `x e^X`)
for a strongly cuspidal `f ∈ C_c^∞(G(F))`.

**Printed sources.**
* §3.1, p. 1192, for `x ∈ G_ss(F)`: a good neighbourhood `ω ⊂ 𝔤_x(F)` satisfies "(1) L'ensemble `ω`
  est un `G_x`-domaine compact modulo conjugaison, invariant par `Z_G(x)(F)` et contenant `0`", "(2)
  L'exponentielle est définie sur `ω` ; c'est un homéomorphisme équivariant pour la conjugaison par
  `Z_G(x)(F)` de `ω` sur un `G_x`-domaine `exp(ω)` de `G_x(F)`", and (3)–(7).  "De bons voisinages
  de `0` existent, aussi petits que l'on veut en ce sens que, si `ω_0` est un voisinage de `0` dans
  `𝔤_x(F)`, il existe un bon voisinage `ω` de `0` tel que `ω ⊂ ω_0^{G_x}`" (stated without proof),
  and "`Ω = (x exp(ω))^G` est un `G`-domaine dans `G(F)`, compact modulo conjugaison".
* Prop. 6.4, p. 1209: "Soit `θ` un quasi-caractère de `𝔤(F)` à support compact modulo conjugaison.
  Alors il existe une fonction `f ∈ C_c^∞(𝔤(F))` très cuspidale telle que `θ = θ_f`."
* §5.1, p. 1195: "Si `Ω` est un `G`-domaine dans `G(F)` et si `f` est très cuspidale, alors `f 1_Ω`
  est très cuspidale", and §6.1, p. 1205, for `𝔤(F)`: "Les propriétés énoncées dans les §§ 5.1 et
  5.2 restent vraies" (asserted without written proof).
* Lemme 6.2, p. 1205: "Soient `x ∈ G_ss(F)`, `ω` un bon voisinage de `0` dans `𝔤_x(F)` et
  `ϕ ∈ C_c^∞(𝔤_x(F))`.  On suppose `ϕ` très cuspidale et à support dans `ω`.  On suppose que `θ_ϕ`
  est invariant par `Z_G(x)(F)` et que `x` est elliptique, c'est-à-dire que `A_{G_x} = A_G`.  Alors
  il existe `f ∈ C_c^∞(G(F))` telle que `f` soit très cuspidale et `θ_{f,x,ω} = θ_ϕ`", where
  `θ_{f,x,ω}(X) = θ_f(x exp(X))` for `X ∈ ω` (§5.6, p. 1199).

**Proof sketch.**
1. `x` is elliptic in W1's sense.  `IsEllipticSS` gives an elliptic regular `y` commuting with `x`.
   `Z_G(y)` is connected (Steinberg, `steinberg_centralizer_connected`), so it is a maximal torus
   `T` with `A_T = A_G`, and it contains `x`; as `T` is commutative, `T ⊆ G_x`.  `A_{G_x}` is
   central in `G_x`, so it commutes with `T` and lies in `T`.  Hence `A_G ⊆ A_{G_x} ⊆ A_T = A_G`.
2. Take `ω` good with `ω ⊂ (ω₀ ∩ U ∩ 𝔤_x(F))^{G_x}`, where `U` is a neighbourhood of `0` on which
   the exponential of `G` is the series `expA F` in the faithful representation `C(W) × C(V)`; both
   are equivariant, so they agree on `ω`.  This gives the clauses on `ω` and `Ω`.
3. `Z_G(x) = G_x` (Steinberg; the derived group of `G` is simply connected,
   `steinberg_centralizer_connected`), so `grpCentralizer d.G x` is `G_x(F)`.  Fix one `ψ`
   (`nonempty_nontrivialAddChar`).  Then `θ'` is a quasi-character of `𝔤_x(F)` in the sense of W1
   §4.2, p. 1194, for `ψ` and the form `d.bilin`.  Indeed, for semisimple `X ∈ 𝔤_x(F)`,
   `Z_{G_x}(X) = (G_x)_X` is connected (W1 §6.4, p. 1209; Beuzart-Plessis, Astérisque 418, §1.1,
   p. 13), so `NilOrbit` is `Nil((𝔤_x)_X)`, and `d.bilin` is nondegenerate on `𝔤_x` and on `(𝔤_x)_X`
   (centralizers of semisimple elements).  The pointwise expansion of `IsLieQuasiCharacter` at
   regular points near `0` extends to a `(G_x)_X`-domaine by invariance, and gives W1's expansion
   almost everywhere there.  `IsLieQuasiCharacter` is a hypothesis, so each `jHat` is W1's `ĵ(O, ·)`
   up to a positive constant absorbed into `c_O`, or the fallback `0` (then take `c_O = 0`): no
   existence of `orbitMeasure` or `jHat` is assumed.  The support of `θ'` is compact modulo
   conjugation by (1).
4. Prop. 6.4 for `G_x` gives `ϕ₀ ∈ C_c^∞(𝔤_x(F))` very cuspidal with `θ_{ϕ₀} = θ'`, on
   `𝔤_{x,reg}(F)` since both sides are locally constant there (§6.1 with §5.3 Lemme, p. 1197).  Then
   `ϕ = 1_ω ϕ₀` is very cuspidal, supported in `ω`, and `θ_ϕ = 1_ω θ_{ϕ₀} = θ'`.
5. Lemme 6.2 gives `f` with `θ_f(x exp X) = θ'(X)` for `X ∈ ω ∩ 𝔤_{x,reg}(F)`, and `X` is regular in
   `𝔤_x` when `x exp X` is regular in `G` (`G_{x exp(X)} = (G_x)_X`, §3.1, p. 1192).
6. `thetaF d f = c · θ_f` on `G_reg(F)`, where `θ_f` is W1's function and `Measure.haar = c · dg`
   for W1's `dg`, `0 < c < ∞`; so `c⁻¹ f` is the function wanted.  W1 defines (§5.3, p. 1196)
   `θ_f(z) = (−1)^{a_{M(z)} − a_G} ν(G_z)⁻¹ D^G(z)^{−1/2} J_{M(z)}(z, f)`, computed with a special
   compact subgroup in good position relative to `M(z)`.  `thetaF d f z` is `L.thetaFBP K f z` for a
   special presentation `(L, K)` of `M(z)`, which exists for every `z ∈ G_reg(F)`
   (`GGPData.hasThetaPres_centG`), and this is W1's formula term by term for `Measure.haar`:
   (I1)–(I5) of `Literature/BPThetaF.lean`.  The constant `c` depends neither on `z` nor on the
   torus `G_z`, because the measure `d_c t = ν(G_z) dt` on `G_z(F)` is canonical (I2).  The value
   does not depend on `K` (§5.2 Lemme (i), p. 1195), and both sides are invariant by conjugation and
   locally constant on `G_reg(F)` (§5.3 Lemme, p. 1197).

Step 6 has the caveats of `Literature/BPThetaF.lean`: that `thetaF` is W1's formula and not a junk
value rests on the unproved `FlagLeviDatum.finite_parabolics` (`𝒫(M)` is finite, for `v_M`) and
`exists_isCompact_conj_mem` (convergence of the orbital integrals), and that presentations with the
same `M(z)` give the same value on `ReducedLeviDatum.sameWtSpaces_of_M_eq`.

**Status: `sorry`.**  Very cuspidal functions on `𝔤_x(F)`, their `θ_ϕ` and the parabolic subgroups
of `G_x` are not defined in this development, so W1's statements are combined here instead of being
stated one by one.  The statement is weaker than the print: condition (2) appears only through `Ω`,
conditions (3)–(7) are omitted, values are asserted only at regular points, and `θ'` is assumed to
be a quasi-character for every `ψ`.  It says nothing on the support of `f`. -/
theorem exists_scusp_lift_ell {F : Type} [NontriviallyNormedField F] [LocalField F]
    [IsUltrametricDist F] (d : GGPData F) (x : ↥d.G) (hx : d.IsEllipticSS x)
    {ω₀ : Set d.ambient} (hω₀ : ω₀ ∈ 𝓝 (0 : d.ambient)) :
    ∃ (ω : Set d.ambient) (Ω : Set ↥d.G),
      ω ⊆ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient) ∧ (0 : d.ambient) ∈ ω ∧
      IsOpen (Subtype.val ⁻¹' ω : Set ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) ∧
      IsClosed (Subtype.val ⁻¹' ω : Set ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) ∧
      (∀ g : ↥d.G, g * x = x * g → ∀ X ∈ ω,
        ((g : d.ambientˣ) : d.ambient) * X * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈ ω) ∧
      (∀ X ∈ ω, ∃ g : ↥d.G, g * x = x * g ∧ ∃ Y ∈ ω₀,
        X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) ∧
      IsOpen Ω ∧ IsClosed Ω ∧
      Ω = {g | ∃ y z : ↥d.G, ∃ X ∈ ω, ((z : d.ambientˣ) : d.ambient) =
        ((x : d.ambientˣ) : d.ambient) * expA F X ∧ g = y * z * y⁻¹} ∧
      (∃ K : Set ↥d.G, IsCompact K ∧ ∀ g ∈ Ω, ∃ (y k : ↥d.G), k ∈ K ∧ g = y * k * y⁻¹) ∧
      ∀ θ' : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) → ℂ,
        (∀ ψ : NontrivialAddChar F, IsLieQuasiCharacter (grpCentralizer d.G (x : d.ambientˣ))
          (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) d.bilin ψ θ') →
        (∀ X : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)),
          (X : d.ambient) ∉ ω → θ' X = 0) →
        ∃ f ∈ testFunctions ↥d.G, IsStronglyCuspidalInline d f ∧
          ∀ (X : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) (z : ↥d.G),
            (X : d.ambient) ∈ ω →
            ((z : d.ambientˣ) : d.ambient) =
              ((x : d.ambientˣ) : d.ambient) * expA F (X : d.ambient) →
            z ∈ regularSet d.G d.lie → thetaF d f z = θ' X := by
  sorry

namespace LitTF

variable {F : Type} [NontriviallyNormedField F]

/-- **Matching on `Ω` is enough**: let `Ω` be open, closed and conjugation invariant.  If every
quasi-character `θ₀` agrees on `Ω ∩ G_reg(F)` with `θ_f` for some strongly cuspidal
`f ∈ C_c^∞(G(F))`, then `f ↦ θ_f` is onto `QC_c(Ω)`: `1_Ω f` is strongly cuspidal
(`IsStronglyCuspidalInline.indicator`) and `θ_{1_Ω f} = 1_Ω θ_f` (`thetaF_mul_invariant`), which is
`θ₀` on `G_reg(F)` when `θ₀` is supported in `Ω`. -/
theorem scuspSurjOn_of_forall_exists_thetaF_eq [LocalField F] [IsUltrametricDist F]
    (d : GGPData F) {Ω : Set ↥d.G} (hΩ : IsClopen Ω)
    (hconj : ∀ x g : ↥d.G, g ∈ Ω → x * g * x⁻¹ ∈ Ω)
    (h : ∀ θ₀ : ↥d.G → ℂ,
      (∀ ψ : NontrivialAddChar F, IsQuasiCharacter d.G d.lie d.bilin ψ θ₀) →
      ∃ f ∈ testFunctions ↥d.G, IsStronglyCuspidalInline d f ∧
        ∀ g ∈ Ω, g ∈ regularSet d.G d.lie → thetaF d f g = θ₀ g) :
    ScuspSurjOn d Ω := by
  rintro θ₀ hq ⟨C₀, -, hC₀Ω, hsupp⟩
  obtain ⟨f, hf, hcusp, hθ⟩ := h θ₀ hq
  have hf₁ := indicator_mem_testFunctions_of_isClopen hΩ hf
  have hcusp₁ := hcusp.indicator hΩ hconj
  have heq : ∀ g ∈ regularSet d.G d.lie, thetaF d (Ω.indicator f) g = θ₀ g := fun g hg => by
    have e : Ω.indicator f = Ω.indicator (fun _ => (1 : ℂ)) * f := by
      funext y; by_cases hy : y ∈ Ω <;> simp [hy]
    rw [e, thetaF_mul_invariant fun y g => by
      simpa using indicator_one_conj_of_forall_conj_mem hconj y⁻¹ g]
    by_cases hgΩ : g ∈ Ω
    · simp [hgΩ, hθ g hgΩ hg]
    · have h0 : θ₀ g = 0 := by
        by_contra hne
        obtain ⟨y, c, hc, rfl⟩ := hsupp g hg hne
        exact hgΩ (hconj y c (hC₀Ω hc))
      simp [hgΩ, h0]
  -- `θ_f` is normalized by `measGmodAG`; rescale `f` to pass to `Measure.haar`
  set c : ℂ := (d.dcScaleAG.toReal : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 d.dcScaleAG_toReal_pos.ne'
  obtain ⟨hrep, -⟩ := isThetaF_thetaF_of_cusp hf₁ hcusp₁
  have hpair := haar_pairing_of_isThetaF d (isThetaF_smul d c hrep)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hpair
  refine ⟨c • Ω.indicator f, (testFunctions ↥d.G).smul_mem _ hf₁, fun FW FV hP p hp => ?_,
    (Function.support_const_smul_subset _ _).trans
      (Set.support_indicator.trans_subset Set.inter_subset_left),
    thetaF d (Ω.indicator f), hrep.1, hrep.2.1, heq, hpair⟩
  simp only [Pi.smul_apply]
  rw [integral_smul, hcusp₁ FW FV hP p hp, smul_zero]

/-- **Local surjectivity on a good `G`-domain at an elliptic point `x`**: some `G`-domain
`Ω = (x exp ω)^{G(F)}`, compact modulo conjugation, contains every `x e^N` with `N ∈ 𝔤_x(F)`
nilpotent, and `f ↦ θ_f` is onto `QC_c(Ω)`.  A quasi-character `θ₀` descends to the quasi-character
`θ₀(x e^X) 1_ω(X)` of `𝔤_x(F)` (Waldspurger 2010, §4.3, p. 1195), which `exists_scusp_lift_ell`
lifts to `f`; then `θ_f = θ₀` on `Ω ∩ G_reg(F)`, both being invariant by conjugation. -/
theorem exists_goodDomain_scuspSurjOn [LocalField F] [IsUltrametricDist F] (d : GGPData F)
    (x : ↥d.G) (hx : d.IsEllipticSS x) :
    ∃ Ω : Set ↥d.G, IsClopen Ω ∧ (∀ y g : ↥d.G, g ∈ Ω → y * g * y⁻¹ ∈ Ω) ∧
      (∃ K : Set ↥d.G, IsCompact K ∧ ∀ g ∈ Ω, ∃ (y k : ↥d.G), k ∈ K ∧ g = y * k * y⁻¹) ∧
      (∀ N ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient), IsNilpotent N → ∀ g : ↥d.G,
        ((g : d.ambientˣ) : d.ambient) = ((x : d.ambientˣ) : d.ambient) * expA F N → g ∈ Ω) ∧
      ScuspSurjOn d Ω := by
  obtain ⟨ω₀, hω₀, hdesc⟩ := d.exists_nhds_isLieQuasiCharacter_descendLie x hx.isSS
  obtain ⟨ω, Ω, hωlie, h0, hωo, hωc, hωinv, hsmall, hΩo, hΩc, hΩeq, hK, hlift⟩ :=
    exists_scusp_lift_ell d x hx hω₀
  have hconj : ∀ y g : ↥d.G, g ∈ Ω → y * g * y⁻¹ ∈ Ω := by
    rw [hΩeq]
    rintro y _ ⟨y', z, X, hX, hz, rfl⟩
    exact ⟨y * y', z, X, hX, hz, by group⟩
  refine ⟨Ω, ⟨hΩc, hΩo⟩, hconj, hK, fun N hN hNnil g hg =>
    mem_of_eq_mul_expA_of_isNilpotent d hx.isSS hN hNnil hg h0 hωo hconj fun X hX z hz => ?_,
    scuspSurjOn_of_forall_exists_thetaF_eq d ⟨hΩc, hΩo⟩ hconj fun θ₀ hq => ?_⟩
  · rw [hΩeq]
    exact ⟨1, z, X, hX, hz, by group⟩
  · obtain ⟨f, hf, hcusp, hθ⟩ := hlift (d.descendLie x ω θ₀)
      (fun ψ => hdesc ω hωo hωc hωinv hsmall ψ θ₀ (hq ψ))
      (fun X hX => GGPData.descendLie_of_notMem θ₀ hX)
    refine ⟨f, hf, hcusp, fun g hg hreg => ?_⟩
    rw [hΩeq] at hg
    obtain ⟨y, z, X, hX, hz, rfl⟩ := hg
    have hzr : z ∈ regularSet d.G d.lie := by
      simpa [mul_assoc] using conj_mem_regularSet d y⁻¹ _ hreg
    obtain ⟨ψ⟩ := nonempty_nontrivialAddChar (F := F)
    have hv : thetaF d f z = θ₀ z := (hθ ⟨X, hωlie hX⟩ z hX hz hzr).trans
      (GGPData.descendLie_eq θ₀ (X := ⟨X, hωlie hX⟩) hX hz)
    rw [thetaF_conj_of_cusp hf hcusp y z hzr, hv, (hq ψ).1 y z hzr]

/-- **Local surjectivity near an elliptic point** (`p`-adic): every `g` in the closure of
`G(F)_{ell,reg}` lies in a set `U` that is open and closed, conjugation invariant and
`A_G(F)`-stable, compact modulo conjugation and `A_G(F)`, and on which `f ↦ θ_f` is onto the
quasi-characters with support compact modulo conjugation inside `U` (`ScuspSurjOn`).

This is the local step in the proof of Beuzart-Plessis, Astérisque 418, Cor 5.7.2(i), p. 125
(proof p. 126; Thesis Cor 4.8.3(i), p. 71), carried out with Waldspurger's results on `𝔤_x(F)`,
which are printed for every connected reductive group and do not need a compact centre.

**Proof.**  Let `g = x e^N` be the Jordan decomposition.  Then `x` is elliptic
(`GGPData.isEllipticSS_of_mem_closure`), and `g` lies in a `G`-domain `Ω = (x exp ω)^{G(F)}`,
compact modulo conjugation, on which `f ↦ θ_f` is onto (`exists_goodDomain_scuspSurjOn`, from
`exists_scusp_lift_ell`).  Take `U = A_G(F) · Ω`; it is open and closed
(`GGPData.isInvariantClopen_AG_mul`).  It is the union of the translates `a Ω`, on each of which
`f ↦ θ_f` is onto (`ScuspSurjOn.preimage_AG_mul`), and a compact subset of `U` meets finitely many
of them, so the translates glue (`scuspSurjOn_iUnion`).

With `exists_isCompact_ellRegSet_modConjAG` it gives `bp_scusp_surj_ell`
(`TraceFormula/Scusp.lean`). -/
theorem exists_scuspSurjOn_nhd_ell [PAdicField F] (d : GGPData F) {g : ↥d.G}
    (hg : g ∈ closure (ellipticRegularSet d.G d.lie d.AG)) :
    ∃ U : Set ↥d.G, IsOpen U ∧ IsClosed U ∧ (∀ x y : ↥d.G, y ∈ U → x * y * x⁻¹ ∈ U) ∧
      (∀ (a : ↥d.AG) (y : ↥d.G), y ∈ U → (a : ↥d.G) * y ∈ U) ∧ g ∈ U ∧
      (∃ C : Set ↥d.G, IsCompact C ∧
        ∀ y ∈ U, ∃ (a : ↥d.AG) (x c : ↥d.G), c ∈ C ∧ y = (a : ↥d.G) * (x * c * x⁻¹)) ∧
      ScuspSurjOn d U := by
  obtain ⟨x, hxss, N, hN, hNnil, hgx⟩ := exists_eq_mul_expA_nilpotent d g
  obtain ⟨Ω, hΩ, hconj, ⟨K, hK, hKΩ⟩, hmem, hsurj⟩ :=
    exists_goodDomain_scuspSurjOn d x (d.isEllipticSS_of_mem_closure hg hxss hN hNnil hgx)
  obtain ⟨hUo, hUc, hUconj, hUAG⟩ :=
    d.isInvariantClopen_AG_mul hΩ.isOpen hΩ.isClosed hconj hK hKΩ
  refine ⟨(d.AG : Set ↥d.G) * Ω, hUo, hUc, hUconj, hUAG,
    ⟨1, d.AG.one_mem, g, hmem N hN hNnil g hgx, one_mul g⟩, ⟨K, hK, ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, w, hw, rfl⟩
    obtain ⟨y, k, hk, rfl⟩ := hKΩ w hw
    exact ⟨⟨a, ha⟩, y, k, hk, rfl⟩
  · -- `A_G(F) Ω = ⋃_a {g | a g ∈ Ω}`
    have hU : (d.AG : Set ↥d.G) * Ω = ⋃ a : ↥d.AG, (fun g => (a : ↥d.G) * g) ⁻¹' Ω := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_preimage]
      constructor
      · rintro ⟨a, ha, w, hw, rfl⟩
        exact ⟨⟨a, ha⟩⁻¹, by simpa using hw⟩
      · rintro ⟨a, ha⟩
        exact ⟨((a⁻¹ : ↥d.AG) : ↥d.G), (a⁻¹).2, _, ha, by simp⟩
    rw [hU]
    refine scuspSurjOn_iUnion d (fun a => hΩ.preimage (continuous_const.mul continuous_id))
      (fun a y w hw => ?_) fun a => hsurj.preimage_AG_mul a
    have hc := Subgroup.mem_center_iff.mp (d.AG_le_center a.2) y
    have := hconj y _ hw
    rwa [show y * ((a : ↥d.G) * w) * y⁻¹ = (a : ↥d.G) * (y * w * y⁻¹) by
      simp only [← mul_assoc, hc]] at this

end LitTF

end GSpinGGP
