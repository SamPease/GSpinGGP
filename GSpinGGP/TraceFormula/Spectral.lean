/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.Interface
import GSpinGGP.TraceFormula.MGeom
import GSpinGGP.GGP.Levi
import GSpinGGP.TraceFormula.EllipticRepresentations
import GSpinGGP.TraceFormula.GammaG
import GSpinGGP.Foundations.IrreducibleSubrep
import GSpinGGP.GGP.LeviStructure
import GSpinGGP.Foundations.RegularRestriction
import GSpinGGP.GGP.LeviEmbeddingTopology
import GSpinGGP.Foundations.DenseSmoothVectors
import GSpinGGP.Foundations.TemperedSubfactor
import GSpinGGP.Literature.SmoothRepresentationsLevi
import GSpinGGP.TraceFormula.ParIndSmoothFiniteLength
import GSpinGGP.TraceFormula.ParIndRegroup
import GSpinGGP.TraceFormula.ParIndPointwise

/-!
# The spectral side: Thesis Prop 7.4.1(ii) in elliptic form

The two statements below are the interface consumed by
`Spine.lean`, which proves `prop_11_5_1_ii_ell` from them (the second, which uses the linearity
of `m_geom` and hence the limit of Thesis Prop 12.1.1(i), is stated and proved in
`TraceFormula/MGeomLinear.lean`, with `defect_eq_zero_of_mem_Rind` and `vMGeom_eq_mGeom_vChar`):
`defect(P) = defect(P_f) + defect(P − P_f)`, where `P_f` comes from
`exists_virtual_spectral_ell` and `θ_{P − P_f} = 0` on `G_ell,reg(F)`.

* `exists_virtual_spectral_ell` (Thesis Thm 10.2.1 + Prop 7.4.1(ii), elliptic form): the virtual
  representation `P_f = Σ_{π ∈ 𝒳_ell(G,χ)} D(π) θ̂_f(π) π̄`.
* `defect_eq_zero_of_vChar_eq_zero_ell`: the defect vanishes on virtual representations whose
  character vanishes on `G_ell,reg(F)`, i.e. on `R_ind(G, χ)` (Thesis Prop 7.4.1(i), with
  Arthur's orthogonality and van Dijk's formula).

How the two are proved here:

* **Parabolic induction and `R_ind`** are real definitions in `GGP/Levi.lean` §6–§7
  (`GGPData.parInd`, `GGPData.IsTempIndData`, `GGPData.Rind`, at the level of characters).
* **Thesis Prop 7.4.1(i)** (`defect_eq_zero_of_mem_Rind`, proved in `MGeomLinear.lean`): the defect vanishes on `R_ind(G, η)` under
  (HYP), from the statement at a single induced representation, `mult_parInd_eq_mGeom` (Thesis
  Prop 7.4.1(i)), `hc_vMult_eq_mult_parInd` (proved in `TraceFormula/ParIndSmoothFiniteLength.lean`
  from Casselman's finite length of parabolic induction, the axiom
  `casselman_isFiniteLength_smoothInd`), and the linearity of `m_geom`
  on `QCfin` (`MGeomLinear.lean`; `vMGeom_eq_mGeom_vChar`).  `mult_parInd_eq_mGeom` is proved from (HYP)
  at the Levi datum, the `G̃`-factor `σ̃` of `σ` (`exists_leviFactor`, proved from Cartier's
  Corollary 2.3 for the Levi, the axiom `cartier_admissible_leviQuot`), the `m_geom` identity
  (`mGeom_charG_parInd_eq`, proved via `exists_hasInducedGammaIntegrand_charG_parInd` and
  `mGeom_charG_parInd_eq_of_pointwise`), and Thesis Cor 9.5.1(i)
  (`mult_parInd_eq_mult_leviFactor`, SORRY, stated for `F` `p`-adic, `ℝ` or `ℂ`), with the Levi
  embedding of `GGP/Levi.lean` (`exists_isLeviEmbedding`).
* **The characterization** `R_ind(G, η) = {Π : θ_Π = 0 on G_ell,reg(F)}` (`mem_Rind_iff`, proved
  from van Dijk (`TraceFormula/ParIndCharacter.lean`) and Arthur
  (`TraceFormula/EllipticRepresentations.lean`)).
* **The spectral side**: `ellVirtual d η f`, a virtual representation with `θ = θ_f` on the
  elliptic set (BP Prop 5.6.1(ii) + Lemma 5.4.2(i), axiom), and Thesis Thm 10.2.1 + Prop 7.4.1(ii)
  in elliptic form for it (`thm_9_1_1_ell`, SORRY).
* **The elliptic inner product** `ellInner` (Arthur 1993; BP §2.7) is defined in §5 and its
  sesquilinearity is proved; it is not used by the two statements (only vanishing on the elliptic
  set is used, so the unchecked normalization of Arthur's orthogonality relations, the "A93
  constant", plays no role).
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.unusedSectionVars false

namespace GSpinGGP

/-! ## 1. The multiplicity of an induced representation (Thesis Cor 9.5.1(i))

Stated over every local field of characteristic zero; the rest of the file is for `F` `p`-adic. -/

section LocalField

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (ψ : NontrivialAddChar F) (d : GGPData F)

/-- **Thesis Cor 9.5.1(i)**: `m(i_Q^G σ) = m(σ̃)` for `σ` irreducible tempered on the Levi of a
proper parabolic and `σ̃` its `G̃`-factor (`IsLeviFactor`), the multiplicity of `σ̃` being taken for
the GGP triple `(G̃, H̃, ξ̃)` of the Levi pair.

One statement for every local field of characteristic zero.  Both sides are
`dim Hom_H(π^∞, ξ)`: all equivariant linear forms on the vectors with open stabilizer if `F` is
`p`-adic, and the continuous ones on the vectors with smooth orbit map if `F = ℝ, ℂ` (`mult`).
* `F` `p`-adic or `ℝ`: this is the dissertation's statement; Beuzart-Plessis, Astérisque 418,
  Cor. 7.6.1(i), is the same statement for unitary groups, over the same fields.
* `F = ℂ`: not in the dissertation, which takes `F` `p`-adic or `ℝ`, and not in
  Beuzart-Plessis, who excludes `ℂ`; no printed source for general spin groups is known.  For
  special orthogonal groups over every local field of characteristic zero the statement is
  Z. Luo, arXiv:2009.13947, Cor. 3.0.7(1).  It is included here as the same statement, to be
  proved by the same argument.

Proof (thesis, own: the unitary-group argument of BP Ch. 7 redone for `GSpin`):
`m(π) ≠ 0 ⇔ 𝓛_π ≠ 0` (Thesis Thm 9.2.1, for `π` and for `σ̃`), `𝓛_π ≠ 0 ⇔ 𝓛_σ̃ ≠ 0` (Thesis
Prop 9.3.7, by induction in stages and the codimension-one computation),
`m(σ̃) ≤ 1` (`emoryTakeda_mult_le_one` if `F` is `p`-adic), and `m(π) ≤ 1` (Thesis Lemma
9.2.3(ii): two orthogonal irreducible subrepresentations with nonzero multiplicity would give
`𝓛_π(T₁)𝓛_π(T₂) = 0`).
For special orthogonal groups over `p`-adic `F` this is Waldspurger, *Une formule intégrale reliée
à la conjecture locale de Gross–Prasad, 2e partie* (arXiv 0904.0314), §7.7, Lemme.
Differs from the dissertation in one degenerate case: a hyperbolic-plane factor with a one-line
flag is treated as `GL₁ × GSpin(0)` (`W̃ = 0`), where the thesis may keep `W̃ = W`; both give the
same answer.
Status: SORRY. -/
theorem mult_parInd_eq_mult_leviFactor {η : CentralCharOn d} {D : d.ParIndData}
    (hD : d.IsTempIndData η D) {d' : GGPData F} {σ' : UnitaryRep ↥d'.G} (hσ' : IsTempered σ')
    (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ') :
    mult ψ d (d.parInd D) = mult ψ d' σ' := by
  sorry

end LocalField

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (ψ : NontrivialAddChar F) (d : GGPData F)

/-! ## 2. The defect vanishes on `R_ind(G, η)` (Thesis Prop 7.4.1(i)) -/

/-! ### The `G̃`-factor of an irreducible tempered representation of the Levi -/

/-- **The `G̃`-factor of an irreducible tempered representation of the Levi** (Thesis §9.3
(9.3.4)–(9.3.6): `σ = σ^{GL} ⊠ σ̃`, with `σ̃` tempered).  Let `i_P^G(σ)` be properly induced with
`σ` irreducible tempered on `M = P/U`, and let `ι : G̃(F) → M` be a Levi embedding.  Then some
irreducible tempered `σ̃` of `G̃(F)` embeds isometrically and equivariantly into `σ ∘ ι`.

Proved by `exists_tempered_subfactor_of_commute_mul` (`Foundations/TemperedSubfactor.lean`), from
`M(F) = C · ι(G̃(F))` (`GGPData.IsLeviEmbedding.exists_commute_mul`), properness of `ι`
(`GGPData.IsLeviEmbedding.isProperMap`), van Dantzig on `G̃(F)` and `M(F)`
(`exists_compactOpenSubgroup_subset`, `GGPData.exists_compactOpenSubgroup_subset_leviQuot`), and
Cartier's Corollary 2.3 for `M` (`cartier_admissible_leviQuot`). -/
theorem exists_leviFactor {η : CentralCharOn d} {D : d.ParIndData} (hD : d.IsTempIndData η D)
    {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot D.FW D.FV}
    (hι : d.IsLeviEmbedding D.FW D.FV d' ι) :
    ∃ σ' : UnitaryRep ↥d'.G, IsTempered σ' ∧
      ∃ T : σ'.H →ₗᵢ[ℂ] D.σ.H, ∀ g v, T (σ'.ρ g v) = D.σ.ρ (ι g) (T v) := by
  have : T2Space (d.LeviQuot D.FW D.FV) := d.t2Space_leviQuot D.FW D.FV
  have := subgroup_secondCountableTopology F d'.ambient d'.G
  have := subgroup_secondCountableTopology F d.ambient d.G
  obtain ⟨σ', hσ', -, h⟩ := exists_tempered_subfactor_of_commute_mul
    exists_compactOpenSubgroup_subset
    (d.exists_compactOpenSubgroup_subset_leviQuot D.FW D.FV) (hι.isProperMap d)
    (GGPData.IsLeviEmbedding.exists_commute_mul d hι) hD.tempered
    (cartier_admissible_leviQuot d D.FW D.FV D.σ hD.tempered.1)
  exact ⟨σ', hσ', h⟩

/-! ### `m_geom` of an induced character

`mGeom_eq_of_mGeomS_eq` and `mGeomS_eq_of_fiber` live in `TraceFormula/MGeom.lean`, the
torus-by-torus regrouping `mGeom_charG_parInd_eq_of_pointwise` lives in
`TraceFormula/ParIndRegroup.lean`, and the pointwise integrand identity
`exists_hasInducedGammaIntegrand_charG_parInd` lives in `TraceFormula/ParIndPointwise.lean`. -/

/-- **`m_geom` of an induced character** (Thesis Prop 7.4.1(i), second step):
`m_geom(θ_{i_Q^G σ}) = m_geom^{G̃}(θ_σ̃)` for `σ` irreducible tempered on the Levi of a proper
parabolic and `σ̃` its `G̃`-factor.

Proved from the pointwise induced-character integrand identity
(`GGPData.exists_hasInducedGammaIntegrand_charG_parInd`, combining `bp_eq_3_4_3_parInd`,
`waldspurger2010_lemme_2_3`, `waldspurger_regular_isInducedFrom`, `characterOn_levi_eq_mul`,
`germ_levi_prod`, and `rodier_germ_one_glPart`) and torus-by-torus regrouping
(`mGeom_charG_parInd_eq_of_pointwise`; Thesis Lemma 7.3.1, Prop. 7.4.1(i); Waldspurger,
*Une formule intégrale reliée à la conjecture locale de Gross–Prasad, 2e partie*,
arXiv:0904.0314, §7.2, Lemme, p. 118; Beuzart-Plessis, Astérisque 418, Prop. 4.8.1(i), p. 103,
§11.3, Lemma 11.3.1, and proof of Prop. 11.5.1(i), p. 249).
Differs from the dissertation in one degenerate case: a hyperbolic-plane factor with a one-line
flag is treated as `GL₁ × GSpin(0)` (`W̃ = 0`), where the thesis may keep `W̃ = W`; both give the
same answer. -/
theorem mGeom_charG_parInd_eq {η : CentralCharOn d} {D : d.ParIndData}
    (hD : d.IsTempIndData η D) {d' : GGPData F} {σ' : UnitaryRep ↥d'.G} (hσ' : IsTempered σ')
    (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ') :
    mGeom ψ d (charG d (d.parInd D)) = mGeom ψ d' (charG d' σ') := by
  obtain ⟨j, hj⟩ := d.exists_hasInducedGammaIntegrand_charG_parInd ψ hD.tempered hσ' hf
  exact mGeom_charG_parInd_eq_of_pointwise ψ d hD hσ' hf j fun s _ => hj s

/-- **Thesis Prop 7.4.1(i) at one induced representation**.  Assume (HYP).
For `π = i_Q^G(σ)` with `Q` proper and `σ` tempered with central character `η`,
`m(π) = m_geom(θ_π)`.

Proof (thesis): with `(G̃, H̃, ξ̃)` the GGP triple of the Levi pair (`GGPData.leviSmall`) and `σ̃`
the `G̃`-factor of `σ` (`exists_isLeviEmbedding`, `exists_leviFactor`),
1. `m(i_Q^G σ) = m(σ̃)` (`mult_parInd_eq_mult_leviFactor`, Thesis Cor 9.5.1(i));
2. `m_geom(θ_{i_Q^G σ}) = m_geom^{G̃}(θ_σ̃)` (`mGeom_charG_parInd_eq`: BP (3.4.3), Thesis
   Lemma 7.3.1, BP Prop 4.8.1(i) and Zelevinsky 1980 Thm 9.7);
3. `m(σ̃) = m_geom^{G̃}(θ_σ̃)` by (HYP) at `G̃`, since `dim G̃ < dim G` (`dimG_leviSmall_lt`) and
   `σ̃` is trivial on `A_{G̃,H̃}` (`IsLeviFactor.isTrivialOn_AGH`). -/
theorem mult_parInd_eq_mGeom (h : HYP ψ d) (η : CentralCharOn d) (D : d.ParIndData)
    (hD : d.IsTempIndData η D) :
    ((mult ψ d (d.parInd D)).toNat : ℂ) = mGeom ψ d (charG d (d.parInd D)) := by
  obtain ⟨ι, hι⟩ := d.exists_isLeviEmbedding D.FW D.FV (d.leviSmall_spec D.FW D.FV)
  obtain ⟨σ', hσ', T, hT⟩ := exists_leviFactor d hD hι
  have hf : d.IsLeviFactor D.FW D.FV (d.leviSmall D.FW D.FV) D.σ σ' := ⟨ι, hι, T, hT⟩
  obtain ⟨-, hmult⟩ := (h _ (d.dimG_leviSmall_lt hD.proper)).2 σ' hσ'
    (GGPData.IsLeviFactor.isTrivialOn_AGH d hD hf)
  rw [mult_parInd_eq_mult_leviFactor ψ d hD hσ' hf, hmult, mGeom_charG_parInd_eq ψ d hD hσ' hf]

/-! ## 3. `R_ind(G, η)` is the space of virtual representations with vanishing elliptic
character -/

/-- Characters of properly induced virtual representations vanish on `G_ell,reg(F)` (van Dijk,
`vanDijk_charG_parInd_ell`). -/
theorem vChar_eq_zero_of_mem_Rind {η : CentralCharOn d} {P : VirtualTemp d η}
    (hP : P ∈ d.Rind η) : ∀ x ∈ d.ellRegSet, vChar d P x = 0 := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨D, hD, hPD⟩ := hP
    intro x hx
    rw [hPD (d.ellRegSet_subset_regularSet hx), vanDijk_charG_parInd_ell d η D hD x hx]
  | zero => intro x _; simp
  | add P Q _ _ hP hQ => intro x hx; rw [map_add, Pi.add_apply, hP x hx, hQ x hx, add_zero]
  | smul a P _ hP => intro x hx; rw [map_smul, Pi.smul_apply, hP x hx, smul_zero]

/-- **`R_ind(G, η) = {Π ∈ R_temp(G, η) : θ_Π = 0 on G_ell,reg(F)}`** (BP §2.7, (2.7.1); Arthur
1993; van Dijk 1972): "⊆" is van Dijk's formula,
"⊇" Arthur's orthogonality relations. -/
theorem mem_Rind_iff {η : CentralCharOn d} (P : VirtualTemp d η) :
    P ∈ d.Rind η ↔ ∀ x ∈ d.ellRegSet, vChar d P x = 0 :=
  ⟨vChar_eq_zero_of_mem_Rind d, arthur_mem_Rind_of_vChar_ell d η P⟩

/-! ## 4. The spectral side in elliptic form (Thesis Thm 10.2.1, Prop 7.4.1(ii)) -/

open scoped Classical in
/-- **The elliptic part of `θ_f`** as a virtual representation: some `P_f ∈ R_temp(G, η)` with
`θ_{P_f} = θ_f` on `G_ell,reg(F)` (it exists for `f ∈ ScuspTestFn d η⁻¹` by BP Prop 5.6.1(ii) and
Lemma 5.4.2(i), `ellVirtual_spec`; junk value `0` otherwise).  The thesis's
`P_f = Σ_{π ∈ 𝒳_ell(G,χ)} D(π) θ̂_f(π) π̄` is one such choice; any two differ by an element of
`R_ind(G, η)` (`mem_Rind_iff`), on which the defect vanishes (`defect_eq_zero_of_mem_Rind`). -/
def ellVirtual (η : CentralCharOn d) (f : ↥d.G → ℂ) : VirtualTemp d η :=
  if h : ∃ P : VirtualTemp d η, ∀ x ∈ d.ellRegSet, vChar d P x = thetaF d f x then h.choose
  else 0

theorem ellVirtual_spec (η : CentralCharOn d) {f : ↥d.G → ℂ} (hf : f ∈ ScuspTestFn d η.inv) :
    ∀ x ∈ d.ellRegSet, vChar d (ellVirtual d η f) x = thetaF d f x := by
  have h := bp_exists_vChar_eq_thetaF_ell d η hf
  unfold ellVirtual
  split
  · rename_i h'; exact h'.choose_spec
  · rename_i h'; exact absurd h h'

/-- **Thesis Thm 10.2.1 and Prop 7.4.1(ii), elliptic form**.
Assume (HYP).  For `f ∈ ScuspTestFn d η⁻¹`,
`J(f) − m_geom(θ_f) = m(P_f) − m_geom(P_f)` with `P_f = ellVirtual d η f`.

Derivation (thesis): the spectral expansion `J(f) = ∫_{𝒳(G,χ)} D(π) θ̂_f(π) m(π̄) dπ` (Thm 10.2.1,
own: BP §9.2–9.3 in the `χ`-equivariant setting, from Thm 10.1.1, Arthur's local trace formula,
the matricial Paley–Wiener theorem, Thesis Thm 9.2.1, and Cor 9.5.1); split
`𝒳(G,χ) = 𝒳_ind ⊔ 𝒳_ell`; on `𝒳_ind`, `m = m_geom` by Prop 7.4.1(i) (under (HYP));
`J_geom(f) = ∫ D(π) θ̂_f(π) m_geom(π̄) dπ` by BP Prop 5.6.1(ii); this leaves
`Σ_{π ∈ 𝒳_ell} D(π) θ̂_f(π) (m − m_geom)(π̄) = defect(Σ D(π) θ̂_f(π) π̄)`.  That virtual
representation has the same elliptic character as `ellVirtual d η f`, so the two defects agree
(`mem_Rind_iff`, `defect_eq_zero_of_mem_Rind`).  Weighted characters `θ̂_f` and the Plancherel
measure on `𝒳(G,χ)` are not formalized, so the statement is made for `ellVirtual`.
Status: SORRY (the analytic heart of the spectral side). -/
theorem thm_9_1_1_ell (h : HYP ψ d) (η : CentralCharOn d) {f : ↥d.G → ℂ}
    (hf : f ∈ ScuspTestFn d η.inv) :
    distribJ d ψ f - mGeom ψ d (thetaF d f) = defect ψ d (ellVirtual d η f) := by
  sorry

/-! ## 5. The elliptic inner product (Arthur, Acta Math. 171 (1993); BP §2.7; Thesis §3.4)

`⟨Θ, Θ'⟩_ell = Σ_{T} |W(G,T)|⁻¹ ∫_{T(F)/A_G(F)} D^G(t) Θ(t) \overline{Θ'(t)} dt`, the sum over the
`G(F)`-conjugacy classes of elliptic maximal tori, `dt` the probability Haar measure on the compact
group `T(F)/A_G(F)`.  Real definition; only conjugate symmetry and homogeneity are proved
(additivity needs integrability and summability, i.e. Harish-Chandra's bounds on characters).  It
is **not used**
by the two interface statements: they only need the vanishing statements of Arthur's theory
(`arthur_mem_Rind_of_vChar_ell`), so the normalization of the orthogonality relations (the "A93
constant") is never relied on.  `𝒳_ell(G, χ)` (Arthur's elliptic representations, built from
`R`-groups) is not defined: `ellVirtual` replaces the thesis's `Σ_{π ∈ 𝒳_ell} D(π) θ̂_f(π) π̄`. -/

/-- The elliptic maximal tori `T_x = Z_G(x)`, `x ∈ G_ell,reg(F)` (connected by Steinberg, since the
derived group `Spin` is simply connected; `T_x(F)/A_G(F)` is compact by ellipticity). -/
def EllTorus : Type _ :=
  {T : Subgroup ↥d.G // ∃ x ∈ d.ellRegSet, T = Subgroup.centralizer {x}}

/-- `G(F)`-conjugacy of elliptic maximal tori. -/
def EllTorus.Conj (T T' : EllTorus d) : Prop :=
  ∃ g : ↥d.G, T'.1 = T.1.map (MulAut.conj g).toMonoidHom

/-- The `G(F)`-conjugacy classes of elliptic maximal tori. -/
def EllTorusClass : Type _ := Quot (EllTorus.Conj (d := d))

/-- An elliptic maximal torus is a maximal torus (`MaxTorus`, `TraceFormula/GammaG.lean`). -/
def GGPData.EllTorus.toMaxTorus (T : EllTorus d) : d.MaxTorus :=
  ⟨T.1, by
    obtain ⟨x, hx, hT⟩ := T.2
    exact ⟨x, d.ellRegSet_subset_regularSet hx, hT⟩⟩

theorem AG_le_ellTorus (T : EllTorus d) : d.AG ≤ T.1 := by
  obtain ⟨x, -, hT⟩ := T.2
  rw [hT]
  intro a ha
  rw [Subgroup.mem_centralizer_iff]
  rintro y rfl
  exact Subgroup.mem_center_iff.mp (d.AG_le_center ha) y

instance normal_AG_subgroupOf (T : Subgroup ↥d.G) : (d.AG.subgroupOf T).Normal :=
  ⟨fun a ha t => by
    have hc : (t : ↥d.G) * (a : ↥d.G) = (a : ↥d.G) * t :=
      Subgroup.mem_center_iff.mp (d.AG_le_center ha) _
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hc,
      mul_inv_cancel_right]
    exact ha⟩

/-- `T(F)/A_G(F)`. -/
abbrev EllTorusQuot (T : Subgroup ↥d.G) : Type _ := ↥T ⧸ d.AG.subgroupOf T

/-- `∫_{T(F)/A_G(F)} D^G(t) Θ(t) \overline{Θ'(t)} dt` for the probability Haar measure (evaluated on
representatives; for `Θ`, `Θ'` with the same unitary central character the integrand is
`A_G(F)`-invariant). -/
def ellTorusIntegral (Θ Θ' : ↥d.G → ℂ) (T : Subgroup ↥d.G) : ℂ :=
  letI : MeasurableSpace (EllTorusQuot d T) := borel _
  haveI : BorelSpace (EllTorusQuot d T) := ⟨rfl⟩
  ∫ q, ((weylDisc d.lie (((Quotient.out q : ↥T) : ↥d.G) : d.ambientˣ) : ℝ) : ℂ) *
      Θ (Quotient.out q : ↥T) * (starRingEnd ℂ) (Θ' (Quotient.out q : ↥T))
    ∂(probHaar (EllTorusQuot d T))

/-- **The elliptic inner product** `⟨Θ, Θ'⟩_ell` (Arthur 1993, §1–§6; BP §2.7; Thesis §3.4). -/
def ellInner (Θ Θ' : ↥d.G → ℂ) : ℂ :=
  ∑' c : EllTorusClass d, ((weylCardG d (Quot.out c).1 : ℂ))⁻¹ *
    ellTorusIntegral d Θ Θ' (Quot.out c).1

theorem ellTorusIntegral_conj (Θ Θ' : ↥d.G → ℂ) (T : Subgroup ↥d.G) :
    (starRingEnd ℂ) (ellTorusIntegral d Θ Θ' T) = ellTorusIntegral d Θ' Θ T := by
  let _ : MeasurableSpace (EllTorusQuot d T) := borel _
  have _ : BorelSpace (EllTorusQuot d T) := ⟨rfl⟩
  unfold ellTorusIntegral
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [map_mul, Complex.conj_ofReal, RCLike.conj_conj]
  ring

theorem ellTorusIntegral_smul_left (c : ℂ) (Θ Θ' : ↥d.G → ℂ) (T : Subgroup ↥d.G) :
    ellTorusIntegral d (c • Θ) Θ' T = c * ellTorusIntegral d Θ Θ' T := by
  let _ : MeasurableSpace (EllTorusQuot d T) := borel _
  have _ : BorelSpace (EllTorusQuot d T) := ⟨rfl⟩
  unfold ellTorusIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem ellInner_conj_symm (Θ Θ' : ↥d.G → ℂ) :
    (starRingEnd ℂ) (ellInner d Θ Θ') = ellInner d Θ' Θ := by
  unfold ellInner
  rw [Complex.conj_tsum]
  refine tsum_congr fun c => ?_
  rw [map_mul, map_inv₀, Complex.conj_natCast, ellTorusIntegral_conj]

theorem ellInner_smul_left (c : ℂ) (Θ Θ' : ↥d.G → ℂ) :
    ellInner d (c • Θ) Θ' = c * ellInner d Θ Θ' := by
  unfold ellInner
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [ellTorusIntegral_smul_left]
  ring

/-! ## Interface statements -/

/-- **The spectral expansion in elliptic form** (Thesis Thm 10.2.1 and Prop 7.4.1(ii)).
Assume (HYP).  For
`f ∈ ScuspTestFn d η⁻¹` (so `θ_f` transforms by `η`) there is a virtual tempered representation
`P_f` with central character `η` such that `θ_{P_f} = θ_f` on `G_ell,reg(F)` and
`J(f) − m_geom(θ_f) = m(P_f) − m_geom(P_f)`.

Derivation: `P_f = Σ_{π ∈ 𝒳_ell(G,χ)} D(π) θ̂_f(π) π̄`, a finite sum (BP Lemma 5.4.2(i));
`θ_{P_f} = θ_f` on the elliptic set by BP Prop 5.6.1(ii) and van Dijk's formula; the identity is
Thesis Prop 7.4.1(ii), which rests on Thm 10.2.1 and Prop 7.4.1(i).  Status: **proved** from
`bp_exists_vChar_eq_thetaF_ell` (ASSUME) and `thm_9_1_1_ell` (SORRY). -/
theorem exists_virtual_spectral_ell (h : HYP ψ d) (η : CentralCharOn d) {f : ↥d.G → ℂ}
    (hf : f ∈ ScuspTestFn d η.inv) :
    ∃ P : VirtualTemp d η, (∀ x ∈ d.ellRegSet, vChar d P x = thetaF d f x) ∧
      distribJ d ψ f - mGeom ψ d (thetaF d f) = defect ψ d P :=
  ⟨ellVirtual d η f, ellVirtual_spec d η hf, thm_9_1_1_ell ψ d h η hf⟩

end GSpinGGP
