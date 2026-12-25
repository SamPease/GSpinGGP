/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.NontrivialAddChar
import GSpinGGP.Literature.WaldspurgerLift
import GSpinGGP.TraceFormula.EllipticLieDescent
import GSpinGGP.TraceFormula.EllipticSemisimple
import GSpinGGP.TraceFormula.InvariantSets
import GSpinGGP.TraceFormula.RegularCentralizer
import GSpinGGP.TraceFormula.ScuspBasic
import GSpinGGP.TraceFormula.ThetaFGlobal

/-!
# Local surjectivity of `f ↦ θ_f` near an elliptic point

Every point `g` of the closure of the elliptic regular set of `G(F)` has an invariant, open and
closed, `A_G(F)`-stable neighbourhood `U`, compact modulo conjugation and `A_G(F)`, on which
`f ↦ θ_f` is onto `QC_c(U)` (`LitTF.exists_scuspSurjOn_nhd_ell`): the local step in the proof of
Beuzart-Plessis, Astérisque 418, Cor 5.7.2(i), p. 125 (proof p. 126) = Thesis Cor 4.8.3(i), p. 71,
without the hypothesis that the centre of `G(F)` is compact.

* `exists_scusp_lift_ell`: near an elliptic `x`, a quasi-character of `𝔤_x(F)` supported in a good
  neighbourhood `ω` of `0` is `X ↦ θ_f(x e^X)` on `ω` for a strongly cuspidal `f ∈ C_c^∞(G(F))`
  (Waldspurger 2010, §3.1, Prop. 6.4 and Lemme 6.2: from the axiom `waldspurger2010_lift_ell`).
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
Compositio Math. 146 (2010), §3.1, p. 1192, Prop. 6.4, p. 1209, and Lemme 6.2, p. 1205).  There are
arbitrarily small good neighbourhoods `ω` of `0` in `𝔤_x(F)`, with `G`-domain
`Ω = (x exp ω)^{G(F)}`, such that every quasi-character `θ'` of `𝔤_x(F)` vanishing off `ω` is
`X ↦ θ_f(x e^X)` on `ω` (at regular `x e^X`) for a strongly cuspidal `f ∈ C_c^∞(G(F))`.

**Proof.**  This is the literature axiom `waldspurger2010_lift_ell`, printed for every connected
reductive group, with two facts about `G = GSpin(W) × GSpin(V)`.
* `IsEllipticSS` gives an elliptic regular `y` commuting with `x`.  As `y` is regular, `Z_G(y)(F)` is
  commutative (the derived group of `G` is simply connected), and it contains `x`, so
  `Z_G(y)(F) ⊆ Z_G(x)(F)` (`GGPData.centG_le_centG_of_mem`).
* `thetaF d f` satisfies `IsBPThetaF f` (`isBPThetaF_thetaF`). -/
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
  obtain ⟨hss, y, hy, hxy⟩ := hx
  obtain ⟨ω, Ω, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hlift⟩ :=
    waldspurger2010_lift_ell d x y hss hy (GGPData.centG_le_centG_of_mem hy.1
      (Subgroup.mem_centralizer_singleton_iff.2 hxy.symm)) hω₀
  refine ⟨ω, Ω, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun θ' hqc hsupp => ?_⟩
  obtain ⟨f, hf, hcusp, hθ⟩ := hlift θ' hqc hsupp
  exact ⟨f, hf, hcusp, hθ (thetaF d f) (isBPThetaF_thetaF hf hcusp)⟩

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
