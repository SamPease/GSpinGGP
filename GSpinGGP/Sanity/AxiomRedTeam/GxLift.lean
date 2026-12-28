/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.GxLift
import GSpinGGP.TraceFormula.GxThetaLinkEq
import GSpinGGP.Sanity.GxThetaBP
import GSpinGGP.Sanity.LieAudit
import GSpinGGP.Sanity.AxiomRedTeam.TxHarmonic
import GSpinGGP.Sanity.ToyThetaF

/-!
# Checks of `bp_prop_5_7_1_diag`

The axiom of `Literature/GxLift.lean` (Beuzart-Plessis Prop. 5.7.1 at `diag x`).

* **`φ = 0`**: `0` is strongly cuspidal on `G_x` (`isGxStronglyCuspidal_zero`) and
  `θ^{G_x}_0 = 0` (`thetaGxBP_zero`), so `f̃ = 0` satisfies every clause on `f̃`; the only content
  left at `φ = 0` is the function `α` on `G_x(F)\G(F)` with `∫ α = 1`.
* **(V) at `diag x` central (e.g. `x = 1`), `φ = 0`, on every datum and for every Haar measure
  `μ`** (`bp_prop_5_7_1_diag_check_central_zero`, `bp_prop_5_7_1_diag_check_one_zero`):
  `G_x = G`, the quotient `G_x(F)\G(F)` is a point, and `α` is the constant `1 / m(pt)` for the
  Weil measure `m` of `Measure.haar` and `μ`.  The statement is the axiom's instance
  (`type_of%`), proved without the axiom, under the extra hypothesis that `μ` is right invariant
  (true, as `G_x = G` is unimodular, but not formalized for `G_x`).
* **(V) on the toy datum at `x = 1`, for every `φ`** (`bp_prop_5_7_1_diag_check_toyD`, and
  `bp_prop_5_7_1_diag_check_toyD_indicator` at `φ = 1_U`): for `Ω_x = U` a compact open subgroup,
  every locally constant `φ` with compact support in `U`, every Haar measure `μ` on `G_1(F)` and,
  in (i), every presentation `(L, K_x)`, the statement is the axiom's instance, proved without
  using it (`f̃ = s φ`, `α ≡ s` for `μ = s μ₀`; `η_1^G ≡ 1`, `toyD_descentJac_one`; the weight is
  `1` for every `K_x`, `toyD_vMGx_eq_one`).
* **`x = 1`, `φ ≠ 0`**: at the presentations `K_x = K` coming from an Iwasawa subgroup of `G`
  and `μ` the Haar measure of `G(F)` carried to `G_1(F)`, the right side of (i) is `θ_φ`
  (`GxThetaBPCheck.thetaGxBP_one_eq_thetaF`, in `Sanity/GxThetaBP.lean`).
* **Hypotheses satisfiable** (`toyD_hyps`): on the toy datum (`G ≅ F^× × F^×`), at `x = 1` with
  `Ω_x` a compact open subgroup of `G(F)`, every hypothesis of the axiom holds, with `φ = 0`.  So
  the axiom is not vacuous.
* **Presentations in (i)** (`toyD_exists_isMx_isSpecialVia`): on the toy datum, at `x = y = 1`, a
  reduced Levi datum `L` with `L.IsMx 1` and a `K_x` with `IsSpecialVia` (the image of a special
  `K'` of `G'_1` built without the Iwasawa axiom, `exists_specialK_of_eq_top`), axiom-free.  So
  the hypotheses of (i) are satisfiable.
* **Presentation independence forced by the axiom, and axiom-free checks**
  (`bp_prop_5_7_1_diag_forces_thetaGxBP_eq`, `thetaGxBP_eq_of_M_eq_of_K_le`,
  `toyD_thetaGxBP_indep`, `toyD_exists_two_distinct_isSpecialVia`): conclusion (i) holds for
  every admissible pair `(L, K_x)`, `K_x` a compact subgroup contained in a special one
  (`IsSpecialVia`), so the axiom forces `L.thetaGxBP Kx μ φ y = L'.thetaGxBP Kx' μ φ y` for any
  two such pairs.  Two easy cases hold without the axiom: `L'.M = L.M` and `Kx.K ≤ Kx'.K`, on
  every datum and at every `x`, where the two weights are equal pointwise (e.g. `L' = L.opp`;
  for maximal compact subgroups this is only `Kx.K = Kx'.K`), and all pairs on `toyD` at
  `x = 1`, where the weight is `1` (with two distinct subgroups `⊥ ≠ fixEmbed(K')` satisfying
  `IsSpecialVia`).  The independence of the special subgroup itself (Beuzart-Plessis,
  Astérisque 418, Lemma 5.2.1(ii)), where the weights differ and strong cuspidality is used, is
  not checked.
* **Measure scaling** (`bp_prop_5_7_1_diag_smul_measure`): if `(f̃, α)` witness the conclusion
  for `μ`, then `(c f̃, c α)` witness it for `c μ` (`0 < c < ∞`), for `μ` right invariant.  So
  the statement for one Haar measure `μ` gives it for all, and is homogeneous of the right
  degree: `θ^{G_x}` is linear in `μ` and the Weil measure of `Measure.haar` and `c μ` is
  `c⁻¹` times that of `μ`.
* **Automation probes** (`automation_probe`, `automation_probe_with_siblings`,
  `bp_prop_5_7_1_diag_link_gxThetaRead`, `automation_probe_with_gxThetaRead_and_siblings`):
  instantiations of the axiom on the toy datum at `x = 1`, `φ = 0`, with the conclusion
  destructured and specialized ((i) at the presentation of `toyD_exists_isMx_isSpecialVia`, (ii),
  and `∫ α = 1`), alone, together with the three axioms of `Literature/TxHarmonic.lean` applied at
  `x = 1`, and together with `thetaGxBP_eq_gxThetaRead` (`TraceFormula/GxThetaLinkEq.lean`) at
  `μ = gxFactorMeasure`; `simp_all` does not prove `False`, and does with one planted false fact
  (checked outside the library).

Consistency with the axioms of `Literature/TxHarmonic.lean`: `thetaGxBP_eq_gxThetaRead`
(`TraceFormula/GxThetaLinkEq.lean`) now links `bp_prop_5_7_1_diag` at `μ = gxFactorMeasure` to
`gxThetaRead`, yielding `√(descentJac) · thetaF d ft y = gxThetaRead φ y` at every regular read
point `y ∈ Ω_x` (`bp_prop_5_7_1_diag_link_gxThetaRead`), and `txPartialOrbital_prodFn`
(`TraceFormula/GxThetaRead.lean`) expresses `gxThetaRead` of product functions through `txThetaEll`,
which the `TxHarmonic` axioms concern.  Both sets of axioms express the sources' statements under
matching normalizations; `automation_probe_with_gxThetaRead_and_siblings` puts `bp_prop_5_7_1_diag`
at `μ = gxFactorMeasure`, `thetaGxBP_eq_gxThetaRead`, and the three `TxHarmonic` axioms in one
context on the toy datum at `x = y = 1`.

Not covered: `diag x` not central (the content of the axiom: a lift from a proper subgroup
`G_x`, and the existence of `α` on the non-trivial quotient `G_x(F)\G(F)`); `K_x`-independence
for incomparable `K_x`, `K_x'` when `M ≠ G` and `v^{G_x}_{M_x}` differs pointwise (which needs
the `(G,M)`-family weight identity and cuspidal vanishing along unipotent radicals);
`IsSpecialVia` for the `K_x` of `GxThetaBPCheck.gxIwasawaKOne` on a datum with `M ≠ G`; and (i)
at `x = 1` for `K_x` other than those of `GxThetaBPCheck.gxIwasawaKOne` on a datum with `M ≠ G`.
-/

noncomputable section

open MeasureTheory Topology Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP.AxiomRedTeam.GxLiftCheck

open GGPData GGPData.ReducedLeviDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **Presentation independence forced by `bp_prop_5_7_1_diag`**: conclusion (i) holds for every
admissible pair `(L, K_x)` (`L.IsMx y` and `Kx.IsSpecialVia hx`), so the axiom forces
`L.thetaGxBP Kx μ φ y = L'.thetaGxBP Kx' μ φ y` for any two such pairs. -/
theorem bp_prop_5_7_1_diag_forces_thetaGxBP_eq (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet)
    {Ωx : Set ↥d.G} (hgood : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hxΩ : d.diag x ∈ Ωx)
    (hrc : ∃ K : Set ↥d.G, IsCompact K ∧
      ∀ y ∈ Ωx, ∃ g : ↥d.G, g * d.diag x = d.diag x * g ∧ ∃ k ∈ K, y = g * k * g⁻¹)
    {φ : ↥d.G → ℂ} (hφΩ : ∀ g, φ g ≠ 0 → g ∈ Ωx) (hφc : HasCompactSupport φ)
    (hφlc : IsLocallyConstant fun z : ↥(Subgroup.centralizer {d.diag x}) => φ z)
    (hφsc : d.IsGxStronglyCuspidal x φ)
    (μ : Measure ↥(Subgroup.centralizer {d.diag x})) [μ.IsHaarMeasure]
    {y : ↥d.G} (hyΩ : y ∈ Ωx) (hyreg : y ∈ regularSet d.G d.lie)
    {L L' : d.ReducedLeviDatum} (Kx : d.GxIwasawaK x L.M) (Kx' : d.GxIwasawaK x L'.M)
    (hL : L.IsMx y) (hKx : Kx.IsSpecialVia hx)
    (hL' : L'.IsMx y) (hKx' : Kx'.IsSpecialVia hx) :
    L.thetaGxBP Kx μ φ y = L'.thetaGxBP Kx' μ φ y := by
  obtain ⟨ft, -, -, -, hi, -⟩ :=
    bp_prop_5_7_1_diag d hx hW hV hxss hell hgood hxΩ hrc hφΩ hφc hφlc hφsc μ
  exact (hi y hyΩ hyreg L Kx hL hKx).symm.trans (hi y hyΩ hyreg L' Kx' hL' hKx')

private theorem proj_val_eq_of_M_eq {d : GGPData F} {M M' : Subgroup ↥d.G} (hM : M' = M)
    (P : ↥(d.parabolics M)) {p : ↥d.G} (hp : p ∈ P.val) :
    let P' : ↥(d.parabolics M') := ⟨P.val, hM.symm ▸ P.property⟩
    (P'.property.choose_spec.choose_spec.2.proj
        ⟨p, P'.property.choose_spec.choose_spec.1 ▸ hp⟩ : ↥d.G) =
      (P.property.choose_spec.choose_spec.2.proj
        ⟨p, P.property.choose_spec.choose_spec.1 ▸ hp⟩ : ↥d.G) := by
  subst hM; rfl

/-- **Axiom-free presentation independence for `L'.M = L.M` and `Kx.K ≤ Kx'.K`**, on every datum
`d` and at every `x` (central or not, including `M ≠ G` and `v^{G_x}_{M_x} ≠ 1`, e.g. `L' = L.opp`
or a smaller Iwasawa subgroup `Kx.K ≤ Kx'.K`): every Iwasawa decomposition `g = p k` for `Kx` is
one for `Kx'`, so `v^{G_x}_{M_x}` is carried by the canonical isomorphism `a_M^L ≃ a_M^{L'}`.

The weights agree pointwise, so no hypothesis on `φ` is needed.  Two maximal compact subgroups
with `Kx.K ≤ Kx'.K` are equal; the inclusion is proper only for a non-maximal `Kx.K`, which
`IsSpecialVia` allows.  This is not Beuzart-Plessis' Lemma 5.2.1(ii), which compares different
special subgroups. -/
theorem thetaGxBP_eq_of_M_eq_of_K_le {d : GGPData F} {x : ↥(GSpin d.QW)}
    {L L' : d.ReducedLeviDatum} (hM : L'.M = L.M)
    (Kx : d.GxIwasawaK x L.M) (Kx' : d.GxIwasawaK x L'.M) (hK : Kx.K ≤ Kx'.K)
    (μ : Measure ↥(Subgroup.centralizer {d.diag x})) (φ : ↥d.G → ℂ) (y : ↥d.G) :
    L'.thetaGxBP Kx' μ φ y = L.thetaGxBP Kx μ φ y := by
  have hsw := sameWtSpaces_of_M_eq hM
  obtain ⟨ψ, hψ⟩ := exists_aMEquiv_of_sameWtSpaces hsw.1 hsw.2
  have hA := AMF_eq_of_sameWtSpaces hsw.1 hsw.2
  have hv (g : ↥d.G) (hg : g ∈ Subgroup.centralizer {d.diag x}) :
      L'.vMGx Kx' g = L.vMGx Kx g := by
    let eQ := aMGEquiv ψ hM hψ
    have hhPar (P : ↥(d.parabolics L.M)) :
        L'.aG.mkQ (L'.hParGx Kx' ⟨P.val, hM.symm ▸ P.property⟩ g) =
          eQ (L.aG.mkQ (L.hParGx Kx P g)) := by
      obtain ⟨p, hp, k, hk, rfl⟩ := Kx.mul_eq P.val P.property g hg
      let P' : ↥(d.parabolics L'.M) := ⟨P.val, hM.symm ▸ P.property⟩
      have h1 := L.hParGx_mul Kx P ⟨p, P.property.choose_spec.choose_spec.1 ▸ hp⟩ hk
      have h2 := L'.hParGx_mul Kx' P' ⟨p, P'.property.choose_spec.choose_spec.1 ▸ hp⟩ (hK hk)
      change L'.aG.mkQ (L'.hParGx Kx' P' (p * k)) = eQ (L.aG.mkQ (L.hParGx Kx P (p * k)))
      rw [h1, h2, hψ _ _ (proj_val_eq_of_M_eq hM P hp)]
      rfl
    have hS : (Set.range fun P' : ↥(d.parabolics L'.M) => L'.aG.mkQ (L'.hParGx Kx' P' g)) =
        eQ '' Set.range fun P : ↥(d.parabolics L.M) => L.aG.mkQ (L.hParGx Kx P g) := by
      ext v; constructor
      · rintro ⟨P', rfl⟩
        exact ⟨_, ⟨⟨P'.val, hM ▸ P'.property⟩, rfl⟩, (hhPar ⟨P'.val, hM ▸ P'.property⟩).symm⟩
      · rintro ⟨_, ⟨P, rfl⟩, rfl⟩
        exact ⟨⟨P.val, hM.symm ▸ P.property⟩, hhPar P⟩
    obtain ⟨D, hD, -⟩ := L'.exists_isAddFundamentalDomain_latticeHaar_eq_one
    have hcount : Countable ↥(L'.latticeMG.toIntSubmodule) := by
      obtain ⟨h1, h2⟩ := L'.latticeMG_isLattice
      have : IsZLattice ℝ L'.latticeMG.toIntSubmodule := ⟨h2⟩
      infer_instance
    simp only [ReducedLeviDatum.vMGx]
    rw [hS]
    have hlat := latticeMG_eq_map ψ hM hA hψ
    have : Countable ↥(L.latticeMG.map (eQ : L.aMG →+ L'.aMG)) := by rw [← hlat]; exact hcount
    rw [hlat] at hD ⊢
    exact Measure.hullVolume_map eQ hD _
  unfold ReducedLeviDatum.thetaGxBP
  split_ifs with h
  · rw [finrank_aMG_eq ψ hM hψ, dcMeasure_eq_of_equiv ψ hM hA hψ]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    rw [hv _ (CosetSpace.out _ q).property]
  · rfl

/-! ## `φ = 0` -/

/-- `0` is strongly cuspidal on `G_x`. -/
theorem isGxStronglyCuspidal_zero (d : GGPData F) (x : ↥(GSpin d.QW)) :
    d.IsGxStronglyCuspidal x 0 := by
  intro FW FV _ _ p _
  simp only [Pi.zero_apply, integral_zero, and_true]
  exact integrable_zero _ _ _

/-- `0` is strongly cuspidal on `G`. -/
theorem isStronglyCuspidal_zero (d : GGPData F) : IsStronglyCuspidal d 0 := by
  intro FW FV _ p _
  simp only [Pi.zero_apply, integral_zero, and_true]
  exact integrable_zero _ _ _

/-- `θ^{G_x}_0 = 0`. -/
theorem thetaGxBP_zero {d : GGPData F} {x : ↥(GSpin d.QW)} (L : d.ReducedLeviDatum)
    (Kx : d.GxIwasawaK x L.M) (μ : Measure ↥(Subgroup.centralizer {d.diag x})) (y : ↥d.G) :
    L.thetaGxBP Kx μ 0 y = 0 := by
  unfold ReducedLeviDatum.thetaGxBP
  split_ifs <;> simp

/-- `x = 1` satisfies the hypothesis `hx`: the fixed space of `1` is `W`. -/
theorem isNondeg_fixedSub_one (d : GGPData F) :
    IsNondeg (d.QW.comp (fixedSub (1 : ↥(GSpin d.QW))).subtype) := by
  unfold IsNondeg
  have key : ∀ v : ↥(fixedSub (1 : ↥(GSpin d.QW))),
      (∀ w, bform (d.QW.comp (fixedSub (1 : ↥(GSpin d.QW))).subtype) v w = 0) → v = 0 :=
    fun v hv => Subtype.ext (d.nondeg.1 _ fun w => by
      have := hv ⟨w, by rw [fixedSub_one_eq_top]; trivial⟩
      rwa [bform_comp_subtype] at this)
  refine ⟨key, fun w hw => key w fun v => ?_⟩
  rw [bform_comp_subtype, QuadraticMap.associated_isSymm]
  have := hw v
  rwa [bform_comp_subtype] at this

/-! ## (V) at `x = 1`, `φ = 0`, on every datum -/

/-- For `diag x` central, `G_x = G`. -/
theorem mem_centralizer_of_central {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hcen : ∀ g : ↥d.G, g * d.diag x = d.diag x * g) (g : ↥d.G) :
    g ∈ Subgroup.centralizer {d.diag x} := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact hcen g

/-- For `diag x` central, the coset space `G_x(F)\G(F)` is a point. -/
theorem subsingleton_cosetSpace_of_central {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hcen : ∀ g : ↥d.G, g * d.diag x = d.diag x * g) :
    Subsingleton (CosetSpace (Subgroup.centralizer {d.diag x}).subtype) := by
  refine ⟨fun a b => ?_⟩
  induction a using CosetSpace.ind with | h g => ?_
  induction b using CosetSpace.ind with | h g' => ?_
  rw [CosetSpace.mk_eq_mk_iff, CosetSpace.rel_iff]
  exact ⟨⟨g' * g⁻¹, mem_centralizer_of_central hcen _⟩, by simp⟩

/-- **(V) for `bp_prop_5_7_1_diag` at `diag x` central and `φ = 0`** (e.g. `x = 1`,
`GxThetaBPCheck.centralizer_diag_one`), on every datum, for every `Ω_x` satisfying the hypotheses
and every right invariant Haar measure `μ` on `G_x(F)`: the statement is the axiom's instance,
proved without the axiom (`f̃ = 0`, `α` the constant `1 / m(pt)`). -/
theorem bp_prop_5_7_1_diag_check_central_zero (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hcen : ∀ g : ↥d.G, g * d.diag x = d.diag x * g)
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet)
    {Ωx : Set ↥d.G} (hgood : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hxΩ : d.diag x ∈ Ωx)
    (hrc : ∃ K : Set ↥d.G, IsCompact K ∧ ∀ y ∈ Ωx, ∃ g : ↥d.G, g * d.diag x = d.diag x * g ∧
        ∃ k ∈ K, y = g * k * g⁻¹)
    (μ : Measure ↥(Subgroup.centralizer {d.diag x})) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    type_of% (bp_prop_5_7_1_diag d hx hW hV hxss hell hgood hxΩ hrc (φ := 0)
      (fun _ h => (h rfl).elim) HasCompactSupport.zero
      (by simp only [Pi.zero_apply]; exact IsLocallyConstant.const (0 : ℂ))
      (isGxStronglyCuspidal_zero d x) μ) := by
  set ι := (Subgroup.centralizer {d.diag x}).subtype
  have hcl : IsClosedEmbedding ι :=
    (Set.isClosed_centralizer {d.diag x}).isClosedEmbedding_subtypeVal
  obtain ⟨m₀, hm₀, -⟩ := weil_quotient ι continuous_subtypeVal hcl Measure.haar μ
  have := subsingleton_cosetSpace_of_central hcen
  have hfin : IsFiniteMeasureOnCompacts m₀ :=
    hm₀.isFiniteMeasureOnCompacts continuous_subtypeVal hcl
  have hlt : m₀ Set.univ < ⊤ := (Set.subsingleton_of_subsingleton).isCompact.measure_lt_top
  have hne : m₀ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.2 (hm₀.ne_zero)
  have hr : (m₀ Set.univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hne, hlt.ne⟩
  refine ⟨0, zero_mem _, isStronglyCuspidal_zero d, fun _ h => (h rfl).elim, ?_,
    fun _ => (((m₀ Set.univ).toReal)⁻¹ : ℂ), IsLocallyConstant.const _, fun _ _ _ => rfl,
    ⟨{1}, isCompact_singleton, fun g _ => ⟨g, mem_centralizer_of_central hcen g, 1,
      rfl, mul_one g⟩⟩, ?_, fun g => ⟨1, one_mem _, fun y _ => by simp⟩⟩
  · intro y _ _ L Kx _ _
    rw [thetaF_zero_fun, thetaGxBP_zero]
    simp
  · intro m hm
    rw [IsWeilMeasure.unique continuous_subtypeVal hcl hm hm₀, integral_const, measureReal_def,
      Complex.real_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hr,
      Complex.ofReal_one]

/-- The instance at `x = 1`. -/
theorem bp_prop_5_7_1_diag_check_one_zero (d : GGPData F)
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hell : d.diag 1 ∈ closure d.ellRegSet)
    {Ωx : Set ↥d.G} (hgood : IsGoodDomain d.G d.lie (d.diag 1) Ωx) (hxΩ : d.diag 1 ∈ Ωx)
    (hrc : ∃ K : Set ↥d.G, IsCompact K ∧ ∀ y ∈ Ωx, ∃ g : ↥d.G, g * d.diag 1 = d.diag 1 * g ∧
        ∃ k ∈ K, y = g * k * g⁻¹)
    (μ : Measure ↥(Subgroup.centralizer {d.diag 1})) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    type_of% (bp_prop_5_7_1_diag d (isNondeg_fixedSub_one d) hW hV (isSS_one_W d) hell hgood
      hxΩ hrc (φ := 0) (fun _ h => (h rfl).elim) HasCompactSupport.zero
      (by simp only [Pi.zero_apply]; exact IsLocallyConstant.const (0 : ℂ))
      (isGxStronglyCuspidal_zero d 1) μ) :=
  bp_prop_5_7_1_diag_check_central_zero d (fun g => by rw [map_one, one_mul, mul_one])
    (isNondeg_fixedSub_one d) hW hV (isSS_one_W d) hell hgood hxΩ hrc μ

/-! ## Measure scaling -/

theorem isStronglyCuspidal_const_smul {d : GGPData F} (a : ℂ) {f : ↥d.G → ℂ}
    (hf : IsStronglyCuspidal d f) : IsStronglyCuspidal d (a • f) := by
  intro FW FV hp p hpP
  obtain ⟨h1, h2⟩ := hf FW FV hp p hpP
  simp only [Pi.smul_apply, smul_eq_mul]
  exact ⟨h1.const_mul a, by rw [integral_const_mul, h2, mul_zero]⟩

/-- **Measure scaling**: the conclusion of `bp_prop_5_7_1_diag` for `μ` gives it for `c μ`,
`0 < c < ∞`, with `(f̃, α)` replaced by `(c f̃, c α)` (for `μ` right invariant). -/
theorem bp_prop_5_7_1_diag_smul_measure (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet)
    {Ωx : Set ↥d.G} (hgood : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hxΩ : d.diag x ∈ Ωx)
    (hrc : ∃ K : Set ↥d.G, IsCompact K ∧ ∀ y ∈ Ωx, ∃ g : ↥d.G, g * d.diag x = d.diag x * g ∧
        ∃ k ∈ K, y = g * k * g⁻¹)
    {φ : ↥d.G → ℂ} (hφΩ : ∀ g, φ g ≠ 0 → g ∈ Ωx) (hφc : HasCompactSupport φ)
    (hφlc : IsLocallyConstant fun z : ↥(Subgroup.centralizer {d.diag x}) => φ z)
    (hφsc : d.IsGxStronglyCuspidal x φ)
    (μ : Measure ↥(Subgroup.centralizer {d.diag x})) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {c : ENNReal} (hc0 : c ≠ 0) (hc : c ≠ ⊤) [(c • μ).IsHaarMeasure]
    (h : type_of% (bp_prop_5_7_1_diag d hx hW hV hxss hell hgood hxΩ hrc hφΩ hφc hφlc hφsc μ)) :
    type_of% (bp_prop_5_7_1_diag d hx hW hV hxss hell hgood hxΩ hrc hφΩ hφc hφlc hφsc
      (c • μ)) := by
  obtain ⟨ft, hft, hsc, hsupp, hi, α, hαlc, hαinv, hαC, hαint, hii⟩ := h
  set a : ℂ := (c.toReal : ℂ)
  have hr : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hc0, hc⟩
  refine ⟨a • ft, Submodule.smul_mem _ a hft, isStronglyCuspidal_const_smul a hsc,
    fun g hg => hsupp g (fun h0 => hg (by simp [h0])), ?_, a • α, hαlc.comp (a • ·),
    fun z hz g => by simp only [Pi.smul_apply, hαinv z hz g],
    hαC.imp fun C hC => ⟨hC.1, (Function.support_const_smul_subset a α).trans hC.2⟩, ?_, ?_⟩
  · intro y hy hreg L Kx hMx hsp
    have hdc := L.isDcMeasure_dcMeasure hMx.exists_isDcMeasure
    have : (L.dcMeasure y).IsHaarMeasure := hdc.1
    have : (L.dcMeasure y).IsMulRightInvariant :=
      isMulRightInvariant_of_mem_regularSet hMx.regular _
    rw [thetaF_const_smul, L.thetaGxBP_smul_measure Kx μ φ hc0 hc, ← hi y hy hreg L Kx hMx hsp]
    ring
  · intro m hm
    have hm' : IsWeilMeasure (Subgroup.centralizer {d.diag x}).subtype Measure.haar μ (c • m) := by
      have := hm.smul_right (ENNReal.inv_ne_zero.2 hc) (ENNReal.inv_ne_top.2 hc0)
      rwa [smul_smul, ENNReal.inv_mul_cancel hc0 hc, one_smul, inv_inv] at this
    have h1 := hαint _ hm'
    rw [integral_smul_measure] at h1
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [← h1, Complex.real_smul]
  · intro g
    obtain ⟨z, hz, hzy⟩ := hii g
    refine ⟨z, hz, fun y hy => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm, hzy y hy]
    ring

/-! ## Presentations `(L, K_x)` in (i) -/

/-- **A special `GoodK` for the empty flags, on every datum, without the Iwasawa axiom**: for the
flag Levi datum of the empty flags (`M = G`), the stabilizer of special lattices adapted to its
weight bases (`SpecialLattice.exists_isAdapted`) is open, compact and in good position
(as in `exists_goodK_eq_specialStab`), and `G = P K` is trivial (`GoodK.ofEqTop`). -/
theorem exists_specialK_of_eq_top (d : GGPData F) :
    ∃ (L : d.FlagLeviDatum) (K : d.GoodK L), K.IsSpecial ∧ L.M = ⊤ := by
  obtain ⟨L, hFW, hFV⟩ := d.exists_flagLeviDatum (IsotropicFlag.bot d.QW) (IsotropicFlag.bot d.QV)
  have hW0 (j : L.ιW) : L.wtW j = 0 := by
    have h1 := L.hsW.wt_le j
    have h2 := L.hsW.neg_len_le j
    rw [hFW] at h1 h2
    change L.wtW j ≤ ((0 : ℕ) : ℤ) at h1
    change -((0 : ℕ) : ℤ) ≤ L.wtW j at h2
    omega
  have hV0 (j : L.ιV) : L.wtV j = 0 := by
    have h1 := L.hsV.wt_le j
    have h2 := L.hsV.neg_len_le j
    rw [hFV] at h1 h2
    change L.wtV j ≤ ((0 : ℕ) : ℤ) at h1
    change -((0 : ℕ) : ℤ) ≤ L.wtV j at h2
    omega
  have hM : L.M = ⊤ := eq_top_iff.2 fun g _ => ⟨mem_flagLevi_iff.2 fun j i hi => ?_,
      mem_flagLevi_iff.2 fun j i hi => ?_⟩
  rotate_left
  · exact absurd (by rw [hW0 i, hW0 j]) hi
  · exact absurd (by rw [hV0 i, hV0 j]) hi
  obtain ⟨SW, hSW⟩ := SpecialLattice.exists_isAdapted d.nondeg L.bW L.wtW L.hsW.orth
  obtain ⟨SV, hSV⟩ := SpecialLattice.exists_isAdapted d.nondeg_QV L.bV L.wtV L.hsV.orth
  obtain ⟨nW, eW, heW, hRW⟩ := SW.exists_basis_R_eq hSW
  obtain ⟨nV, eV, heV, hRV⟩ := SV.exists_basis_R_eq hSV
  refine ⟨L, GoodK.ofEqTop hM (d.specialStab SW SV) (d.isOpen_specialStab eW eV SW SV hRW hRV)
    (d.isCompact_specialStab eW eV SW SV hRW hRV) ⟨Fin nW, inferInstance, eW, heW, ?_⟩
    ⟨Fin nV, inferInstance, eV, heV, ?_⟩, ⟨SW, SV, hSW, hSV, rfl⟩, hM⟩
  · rintro _ ⟨g, hg, rfl⟩
    have h := (d.mem_specialStab.1 hg).2.1
    rw [hRW, mem_latticeStab_coord] at h
    exact h.1
  · rintro _ ⟨g, hg, rfl⟩
    have h := (d.mem_specialStab.1 hg).2.2
    rw [hRV, mem_latticeStab_coord] at h
    exact h.1

/-- The image `fixEmbed(K')` of a compact `K'` of `G'_1(F)`, as a `GxIwasawaK` at `x = 1` for a
reduced Levi datum `L` with `L.M = G` (then `G = P K_x` is trivial). -/
def gxIwasawaKOfEqTop (d : GGPData F) {L : d.ReducedLeviDatum} (hM : L.M = ⊤)
    (K' : Subgroup ↥(d.restrictFix 1 (isNondeg_fixedSub_one d)).G)
    (hK' : IsCompact (K' : Set ↥(d.restrictFix 1 (isNondeg_fixedSub_one d)).G)) :
    d.GxIwasawaK 1 L.M where
  K := K'.map (d.fixEmbed (isNondeg_fixedSub_one d))
  le_centralizer g _ := GxThetaBPCheck.mem_centralizer_diag_one d g
  isCompact := by
    rw [Subgroup.coe_map]
    exact hK'.image (d.continuous_fixEmbed _)
  mul_eq P hP g _ := by
    obtain ⟨FW, FV, rfl, hL⟩ := hP
    exact ⟨g, hL.le (hM ▸ Subgroup.mem_top g), 1, Subgroup.one_mem _, (mul_one g).symm⟩

/-- **The hypotheses of (i) are satisfiable**: on the toy datum, at `x = 1` and `y = 1`, a
reduced Levi datum `L` with `L.IsMx 1` and a `K_x` with `IsSpecialVia` (the image of a special
`K'` of `G'_1`), without any axiom. -/
theorem toyD_exists_isMx_isSpecialVia :
    ∃ (L : (Sanity.toyD (F := F)).ReducedLeviDatum)
      (Kx : (Sanity.toyD (F := F)).GxIwasawaK 1 L.M),
      L.IsMx 1 ∧ Kx.IsSpecialVia (isNondeg_fixedSub_one _) := by
  obtain ⟨L0, -, -⟩ := (Sanity.toyD (F := F)).exists_flagLeviDatum
    (IsotropicFlag.bot _) (IsotropicFlag.bot _)
  have hW1 : Module.finrank F (Fin (Sanity.toyD (F := F)).m → F) ≤ 1 := by
    rw [Module.finrank_fin_fun]; simp [Sanity.toyD]
  have hV1 : Module.finrank F (Sanity.toyD (F := F)).V ≤ 1 := by
    simp only [GGPData.V]
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]; simp [Sanity.toyD]
  let L : (Sanity.toyD (F := F)).ReducedLeviDatum :=
    { L0 with
      reducedW := not_isHypPlane_comp_of_finrank_le _ _ hW1
      reducedV := not_isHypPlane_comp_of_finrank_le _ _ hV1 }
  obtain ⟨L', K', hK', -⟩ := exists_specialK_of_eq_top
    ((Sanity.toyD (F := F)).restrictFix 1 (isNondeg_fixedSub_one _))
  refine ⟨L, gxIwasawaKOfEqTop _ (toyD_M_eq_top L) K'.K K'.isCompact, toyD_isMx_all L 1,
    L', K', hK', ?_, le_rfl⟩
  rw [toyD_M_eq_top L]
  exact le_top

/-! ## The hypotheses hold on the toy datum -/

section Toy

local notation "𝕋" => (Sanity.toyD (F := F))

/-- A compact open subgroup of the toy `G(F)` (van Dantzig). -/
theorem toyD_exists_compactOpen :
    ∃ U : Subgroup ↥(𝕋).G, IsOpen (U : Set ↥(𝕋).G) ∧ IsCompact (U : Set ↥(𝕋).G) := by
  have : TotallyDisconnectedSpace ↥(𝕋).G := totallyDisconnectedSpace_subgroup F _ _
  obtain ⟨U, h1, h2, -⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥(𝕋).G) Set.univ
    Filter.univ_mem
  exact ⟨U, h1, h2⟩

theorem toyD_diag_one : (𝕋).diag 1 = 1 := map_one _

/-- **`hgood`** on the toy datum at `x = 1`, for `Ω_x` an open subgroup of `G(F)`: conjugation
is trivial (`G` is abelian) and `η_1^G ≡ 1` (`𝔤_1 = 𝔤`). -/
theorem toyD_isGoodDomain (U : Subgroup ↥(𝕋).G) (hU : IsOpen (U : Set ↥(𝕋).G)) :
    IsGoodDomain (𝕋).G (𝕋).lie ((𝕋).diag 1) (U : Set ↥(𝕋).G) where
  commute y _ := by rw [toyD_diag_one, one_mul, mul_one]
  isOpen := hU.preimage continuous_subtypeVal
  isClosed := (U.isClosed_of_isOpen hU).preimage continuous_subtypeVal
  conj_mem g _ y hy := by rw [Sanity.toyD_G_comm g y, mul_inv_cancel_right]; exact hy
  descentJac_ne_zero y _ := by
    have hconj : ∀ X ∈ (𝕋).lie.toSubmodule, conjAd F ((y : ↥(𝕋).G) : (𝕋).ambientˣ) X ∈
        (𝕋).lie.toSubmodule := fun X hX => by
      have : conjAd F ((y : ↥(𝕋).G) : (𝕋).ambientˣ) X = X := by
        show ((y : (𝕋).ambientˣ) : (𝕋).ambient) * X * (((y : (𝕋).ambientˣ)⁻¹ : _) : _) = X
        rw [Sanity.toyD_ambient_comm _ X, mul_assoc, Units.mul_inv, mul_one]
      rwa [this]
    rw [toyD_diag_one, descentJac_ne_zero_iff hconj (by simp)]
    intro Y _ _
    simp
  commute_of_conj_mem g _ _ _ := by rw [toyD_diag_one, one_mul, mul_one]

theorem toyD_one_mem (U : Subgroup ↥(𝕋).G) : (𝕋).diag 1 ∈ (U : Set ↥(𝕋).G) := by
  rw [toyD_diag_one]; exact U.one_mem

/-- **`hrc`** on the toy datum, for `Ω_x` compact. -/
theorem toyD_hrc (U : Subgroup ↥(𝕋).G) (hU : IsCompact (U : Set ↥(𝕋).G)) :
    ∃ K : Set ↥(𝕋).G, IsCompact K ∧ ∀ y ∈ (U : Set ↥(𝕋).G), ∃ g : ↥(𝕋).G,
      g * (𝕋).diag 1 = (𝕋).diag 1 * g ∧ ∃ k ∈ K, y = g * k * g⁻¹ :=
  ⟨U, hU, fun y hy => ⟨1, by simp, y, hy, by simp⟩⟩

/-- **`hell`** on the toy datum at `x = 1`: the elliptic regular set is all of `G(F)`. -/
theorem toyD_hell : (𝕋).diag 1 ∈ closure (𝕋).ellRegSet := by
  rw [Sanity.toyD_ellRegSet, closure_univ]; trivial

theorem isLocallyConstant_zero (d : GGPData F) (x : ↥(GSpin d.QW)) :
    IsLocallyConstant fun z : ↥(Subgroup.centralizer {d.diag x}) => (0 : ↥d.G → ℂ) z := by
  simp only [Pi.zero_apply]; exact IsLocallyConstant.const (0 : ℂ)

/-- **The hypotheses of `bp_prop_5_7_1_diag` hold together** on the toy datum, at `x = 1`, with
`Ω_x` a compact open subgroup of `G(F)` and `φ = 0`: the axiom is not vacuous. -/
theorem toyD_hyps :
    IsNondeg ((𝕋).QW.comp (fixedSub (1 : ↥(GSpin (𝕋).QW))).subtype) ∧
      ¬ IsHypPlane (𝕋).QW ∧ ¬ IsHypPlane (𝕋).QV ∧
      IsSS F (((1 : ↥(GSpin (𝕋).QW)) : (CliffordAlgebra (𝕋).QW)ˣ) : CliffordAlgebra (𝕋).QW) ∧
      (𝕋).diag 1 ∈ closure (𝕋).ellRegSet ∧
      ∃ Ωx : Set ↥(𝕋).G, IsGoodDomain (𝕋).G (𝕋).lie ((𝕋).diag 1) Ωx ∧ (𝕋).diag 1 ∈ Ωx ∧
        (∃ K : Set ↥(𝕋).G, IsCompact K ∧ ∀ y ∈ Ωx, ∃ g : ↥(𝕋).G,
          g * (𝕋).diag 1 = (𝕋).diag 1 * g ∧ ∃ k ∈ K, y = g * k * g⁻¹) ∧
        (∀ g, (0 : ↥(𝕋).G → ℂ) g ≠ 0 → g ∈ Ωx) ∧ HasCompactSupport (0 : ↥(𝕋).G → ℂ) ∧
        IsLocallyConstant (fun z : ↥(Subgroup.centralizer {(𝕋).diag 1}) => (0 : ↥(𝕋).G → ℂ) z) ∧
        (𝕋).IsGxStronglyCuspidal 1 0 := by
  obtain ⟨U, hUo, hUc⟩ := toyD_exists_compactOpen (F := F)
  exact ⟨isNondeg_fixedSub_one _, Sanity.toyD_not_isHypPlane_QW, Sanity.toyD_not_isHypPlane_QV,
    isSS_one_W _, toyD_hell, U, toyD_isGoodDomain U hUo, toyD_one_mem U, toyD_hrc U hUc,
    fun _ h => (h rfl).elim, HasCompactSupport.zero, isLocallyConstant_zero _ 1,
    isGxStronglyCuspidal_zero _ 1⟩

/-- Haar measure on the toy `G_1(F)` is right invariant (`G` is commutative). -/
theorem toyD_haar_isMulRightInvariant :
    (Measure.haar : Measure ↥(Subgroup.centralizer {(𝕋).diag 1})).IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  rw [show (fun x => x * g) = (fun x => g * x) from
    funext fun x => Subtype.ext (Sanity.toyD_G_comm _ _)]
  exact map_mul_left_eq_self _ g

/-! ## (V) on the toy datum at `x = 1`, for every `φ`, `K_x` and `μ` -/

/-- A left invariant measure on the toy `G_1(F)` is right invariant (`G` is commutative). -/
theorem toyD_isMulRightInvariant (μ : Measure ↥(Subgroup.centralizer {(𝕋).diag 1}))
    [μ.IsMulLeftInvariant] : μ.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  rw [show (fun x => x * g) = (fun x => g * x) from
    funext fun x => Subtype.ext (Sanity.toyD_G_comm _ _)]
  exact map_mul_left_eq_self _ g

/-- `η_1^G ≡ 1` on the toy datum (`𝔤_1 = 𝔤`, so `𝔤/𝔤_1 = 0`). -/
theorem toyD_descentJac_one (y : ↥(𝕋).G) :
    descentJac (𝕋).lie (((𝕋).diag 1 : ↥(𝕋).G) : (𝕋).ambientˣ) (y : (𝕋).ambientˣ) = 1 := by
  have hconj : ∀ X ∈ (𝕋).lie.toSubmodule, conjAd F ((y : ↥(𝕋).G) : (𝕋).ambientˣ) X ∈
      (𝕋).lie.toSubmodule := fun X hX => by
    have : conjAd F ((y : ↥(𝕋).G) : (𝕋).ambientˣ) X = X := by
      change ((y : (𝕋).ambientˣ) : (𝕋).ambient) * X * (((y : (𝕋).ambientˣ)⁻¹ : _) : _) = X
      rw [Sanity.toyD_ambient_comm _ X, mul_assoc, Units.mul_inv, mul_one]
    rwa [this]
  have key : ∀ (N : Submodule F (𝕋).lie.toSubmodule), N = ⊤ →
      ∀ f : ((𝕋).lie.toSubmodule ⧸ N) →ₗ[F] ((𝕋).lie.toSubmodule ⧸ N),
        absF (LinearMap.det f) = 1 := fun N hN f => by
    have := Submodule.Quotient.subsingleton_iff.2 hN
    rw [LinearMap.det_eq_one_of_subsingleton, absF_one]
  rw [toyD_diag_one]
  unfold descentJac
  rw [dite_eq_left_of_eq_true (eq_true ⟨hconj, by simp⟩)]
  exact key _ (eq_top_iff.2 fun Y _ => mem_lieCentralizerIn.2 (by simp)) _

/-- Every `whittB FW FV` of the toy datum is `G` (all isotropic flags are empty). -/
theorem toyD_whittB_eq_top (FW : IsotropicFlag (𝕋).QW) (FV : IsotropicFlag (𝕋).QV) :
    (𝕋).whittB FW FV = ⊤ := by
  unfold whittB
  rw [flagStab_eq_top_of_len_eq_zero _ (toyD_flag_len_eq_zero_W FW),
    flagStab_eq_top_of_len_eq_zero _ (toyD_flag_len_eq_zero_V FV)]
  simp

/-- Every `φ` is strongly cuspidal on the toy `G_1` (`toyD_whittB_eq_top`). -/
theorem toyD_isGxStronglyCuspidal (φ : ↥(𝕋).G → ℂ) : (𝕋).IsGxStronglyCuspidal 1 φ := by
  intro FW FV _ hnle
  exact absurd (by rw [toyD_whittB_eq_top]; exact le_top) hnle

/-- Every `f` is strongly cuspidal on the toy `G` (no flag pair is proper). -/
theorem toyD_isStronglyCuspidal (f : ↥(𝕋).G → ℂ) : IsStronglyCuspidal (𝕋) f := by
  intro FW FV hprop
  exact absurd (toyD_whittB_eq_top FW FV) hprop

/-- **`v^{G_1}_{M_1} ≡ 1` on the toy datum, for every `K_x`** (`M = G`, `a_M^G = 0`). -/
theorem toyD_vMGx_eq_one (L : (𝕋).ReducedLeviDatum) (Kx : (𝕋).GxIwasawaK 1 L.M) (g : ↥(𝕋).G) :
    L.vMGx Kx g = 1 := by
  let K : (𝕋).IwasawaK L.toFlagLeviDatum :=
    { K := Kx.K
      isCompact := Kx.isCompact
      mul_eq := fun P hP g => by
        obtain ⟨FW, FV, rfl, hL⟩ := hP
        exact ⟨g, hL.le (toyD_M_eq_top L ▸ Subgroup.mem_top g), 1, Subgroup.one_mem _,
          (mul_one g).symm⟩ }
  rw [vMGx_eq_vM Kx K le_rfl (GxThetaBPCheck.mem_centralizer_diag_one _ g),
    L.vM_eq_one_of_aG_eq_top
      (L.aG_eq_top_of_len_eq_zero (toyD_flag_len_eq_zero_W _) (toyD_flag_len_eq_zero_V _)) K g]

/-- On the toy datum `thetaGxBP` does not depend on `K_x`. -/
theorem toyD_thetaGxBP_congr (L : (𝕋).ReducedLeviDatum) (Kx Kx' : (𝕋).GxIwasawaK 1 L.M)
    (μ : Measure ↥(Subgroup.centralizer {(𝕋).diag 1})) (φ : ↥(𝕋).G → ℂ) (y : ↥(𝕋).G) :
    L.thetaGxBP Kx μ φ y = L.thetaGxBP Kx' μ φ y := by
  unfold thetaGxBP
  simp only [toyD_vMGx_eq_one]

/-- On the toy datum at `x = 1`, `thetaGxBP` does not depend on the pair `(L, K_x)`, proved
without `bp_prop_5_7_1_diag` (all reduced Levi data have `M = G` and `v^{G_1}_{M_1} ≡ 1`). -/
theorem toyD_thetaGxBP_indep (L L' : (𝕋).ReducedLeviDatum) (Kx : (𝕋).GxIwasawaK 1 L.M)
    (Kx' : (𝕋).GxIwasawaK 1 L'.M) (μ : Measure ↥(Subgroup.centralizer {(𝕋).diag 1}))
    (φ : ↥(𝕋).G → ℂ) (y : ↥(𝕋).G) :
    L.thetaGxBP Kx μ φ y = L'.thetaGxBP Kx' μ φ y := by
  have hM : L'.M = L.M := (toyD_M_eq_top L').trans (toyD_M_eq_top L).symm
  have hsw := sameWtSpaces_of_M_eq hM
  obtain ⟨ψ, hψ⟩ := exists_aMEquiv_of_sameWtSpaces hsw.1 hsw.2
  have hA := AMF_eq_of_sameWtSpaces hsw.1 hsw.2
  unfold thetaGxBP
  simp only [toyD_vMGx_eq_one, finrank_aMG_eq ψ hM hψ, dcMeasure_eq_of_equiv ψ hM hA hψ]

/-- On the toy datum at `x = 1`, there are two distinct `GxIwasawaK` (`⊥` and `fixEmbed(K')`),
both satisfying `IsSpecialVia` (though `v^{G_1}_{M_1} ≡ 1` for both, as `G` is a torus). -/
theorem toyD_exists_two_distinct_isSpecialVia :
    ∃ (L : (𝕋).ReducedLeviDatum) (Kx₁ Kx₂ : (𝕋).GxIwasawaK 1 L.M),
      L.IsMx 1 ∧ Kx₁.IsSpecialVia (isNondeg_fixedSub_one _) ∧
      Kx₂.IsSpecialVia (isNondeg_fixedSub_one _) ∧ Kx₁.K ≠ Kx₂.K := by
  obtain ⟨L, -, hMx, L', K', hK', hM', -⟩ := toyD_exists_isMx_isSpecialVia (F := F)
  let hx := isNondeg_fixedSub_one (𝕋)
  let d' := (𝕋).restrictFix 1 hx
  let Kx₁ := gxIwasawaKOfEqTop (𝕋) (toyD_M_eq_top L) ⊥ (by
    rw [Subgroup.coe_bot]; exact isCompact_singleton)
  let Kx₂ := gxIwasawaKOfEqTop (𝕋) (toyD_M_eq_top L) K'.K K'.isCompact
  refine ⟨L, Kx₁, Kx₂, hMx, ⟨L', K', hK', hM', ?_⟩, ⟨L', K', hK', hM', le_rfl⟩, ?_⟩
  · change (⊥ : Subgroup _).map _ ≤ _
    rw [Subgroup.map_bot]
    exact bot_le
  · intro heq
    have hmem : d'.pair (scalarGSpin d'.QW (-1), 1) ∈ K'.K :=
      hK'.pair_scalarGSpin_mem (u := -1) (by simp)
    have h1 : (𝕋).fixEmbed hx (d'.pair (scalarGSpin d'.QW (-1), 1)) ∈ Kx₁.K :=
      heq ▸ Subgroup.mem_map_of_mem _ hmem
    change _ ∈ (⊥ : Subgroup _).map _ at h1
    rw [Subgroup.map_bot, Subgroup.mem_bot] at h1
    have h2 : d'.pair (scalarGSpin d'.QW (-1), 1) = 1 :=
      (𝕋).fixEmbed_injective hx (h1.trans (map_one _).symm)
    have h3 := congrArg (fun g => ((detChar d'.QW (d'.fst g) : Fˣ) : F)) h2
    rw [fst_pair, detChar_scalarGSpin, finrank_cliffordAlgebra, Module.finrank_fin_fun,
      map_one, map_one] at h3
    have hm' : d'.m = 0 := Module.finrank_eq_zero_of_subsingleton F _
    rw [hm', pow_zero, pow_one] at h3
    norm_num at h3

/-- The Weil measure on the point `G_1(F)\G(F)` for `Measure.haar` and the Haar measure of `G(F)`
carried to `G_1(F)` has mass `1` (`isWeilMeasure_id_dirac`, transported). -/
theorem toyD_exists_weil_one :
    ∃ m : Measure (CosetSpace (Subgroup.centralizer {(𝕋).diag 1}).subtype),
      IsWeilMeasure (Subgroup.centralizer {(𝕋).diag 1}).subtype Measure.haar
        ((Measure.haar : Measure ↥(𝕋).G).map (GxThetaBPCheck.gxOneEquiv (𝕋)).symm) m ∧
      m Set.univ = 1 := by
  have : (Measure.haar : Measure ↥(𝕋).G).IsMulRightInvariant := by
    refine ⟨fun g => ?_⟩
    rw [show (fun x => x * g) = (fun x => g * x) from funext fun x => Sanity.toyD_G_comm _ _]
    exact map_mul_left_eq_self _ g
  have h := (isWeilMeasure_id_dirac (Measure.haar : Measure ↥(𝕋).G)).map
    (ι' := (Subgroup.centralizer {(𝕋).diag 1}).subtype)
    (GxThetaBPCheck.gxOneEquiv (𝕋)).symm (ContinuousMulEquiv.refl _) fun _ => rfl
  have hid : (Measure.haar : Measure ↥(𝕋).G).map (ContinuousMulEquiv.refl ↥(𝕋).G) =
      Measure.haar := Measure.map_id
  rw [hid] at h
  refine ⟨_, h, ?_⟩
  rw [Measure.map_apply (Homeomorph.measurable _) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

/-- **(V) for `bp_prop_5_7_1_diag` on the toy datum at `x = 1`, for every `φ`**: for `Ω_x` a
compact open subgroup, every locally constant `φ` with compact support in `Ω_x`, every Haar
measure `μ` on `G_1(F)` and (in (i)) every presentation `(L, K_x)`, the statement is the axiom's
instance, proved without the axiom: with `μ = s μ₀` (`μ₀` the Haar measure of `G(F)` carried to
`G_1(F)`), `f̃ = s φ` and `α ≡ s`.  (i) is `thetaGxBP_one_eq_thetaF` with `η_1^G ≡ 1`, and the
Weil measure of `Measure.haar` and `μ` has mass `s⁻¹`. -/
theorem bp_prop_5_7_1_diag_check_toyD (U : Subgroup ↥(𝕋).G) (hUo : IsOpen (U : Set ↥(𝕋).G))
    (hUc : IsCompact (U : Set ↥(𝕋).G)) {φ : ↥(𝕋).G → ℂ}
    (hφΩ : ∀ g, φ g ≠ 0 → g ∈ (U : Set ↥(𝕋).G)) (hφc : HasCompactSupport φ)
    (hφlc : IsLocallyConstant fun z : ↥(Subgroup.centralizer {(𝕋).diag 1}) => φ z)
    (μ : Measure ↥(Subgroup.centralizer {(𝕋).diag 1})) [μ.IsHaarMeasure] :
    type_of% (bp_prop_5_7_1_diag (𝕋) (isNondeg_fixedSub_one _) Sanity.toyD_not_isHypPlane_QW
      Sanity.toyD_not_isHypPlane_QV (isSS_one_W _) toyD_hell (toyD_isGoodDomain U hUo)
      (toyD_one_mem U) (toyD_hrc U hUc) hφΩ hφc hφlc (toyD_isGxStronglyCuspidal φ) μ) := by
  have := toyD_isMulRightInvariant μ
  set e := GxThetaBPCheck.gxOneEquiv (𝕋)
  set μ₀ := (Measure.haar : Measure ↥(𝕋).G).map e.symm
  have : μ₀.IsHaarMeasure := e.symm.isHaarMeasure_map _
  have := toyD_isMulRightInvariant μ₀
  set s := Measure.haarScalarFactor μ μ₀
  have hs : 0 < s := Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₀
  have hμ : μ = (s : ENNReal) • μ₀ := by
    conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul μ μ₀]
    rfl
  have hs0 : (s : ENNReal) ≠ 0 := by exact_mod_cast hs.ne'
  have hst : (s : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
  -- `φ` as a test function on `G(F)`
  have hφt : φ ∈ testFunctions ↥(𝕋).G := by
    refine ⟨?_, hφc⟩
    have : φ = (fun z : ↥(Subgroup.centralizer {(𝕋).diag 1}) => φ z) ∘ e.symm := rfl
    rw [this]
    exact hφlc.comp_continuous e.symm.continuous
  set a : ℂ := ((s : ℝ) : ℂ)
  obtain ⟨m₁, hm₁, hm₁1⟩ := toyD_exists_weil_one (F := F)
  refine ⟨a • φ, Submodule.smul_mem _ a hφt, toyD_isStronglyCuspidal _,
    fun g hg => ⟨1, g, hφΩ g (fun h0 => hg (by simp [h0])), by simp⟩, ?_, fun _ => a,
    IsLocallyConstant.const _, fun _ _ _ => rfl,
    ⟨{1}, isCompact_singleton, fun g _ => ⟨g, GxThetaBPCheck.mem_centralizer_diag_one _ g, 1,
      rfl, mul_one g⟩⟩, ?_, fun g => ⟨1, Subgroup.one_mem _, fun y _ => ?_⟩⟩
  · intro y _ _ L Kx hMx _
    have hdc := L.isDcMeasure_dcMeasure hMx.exists_isDcMeasure
    have : (L.dcMeasure y).IsHaarMeasure := hdc.1
    have : (L.dcMeasure y).IsMulRightInvariant :=
      isMulRightInvariant_of_mem_regularSet hMx.regular _
    rw [toyD_descentJac_one, Real.sqrt_one, Complex.ofReal_one, one_mul, thetaF_const_smul,
      Sanity.toyD_thetaF_eq,
      toyD_thetaGxBP_congr L Kx (GxThetaBPCheck.gxIwasawaKOne (𝕋) L (toyD_specialK L).toIwasawaK),
      hμ, L.thetaGxBP_smul_measure _ μ₀ φ hs0 hst,
      GxThetaBPCheck.thetaGxBP_one_eq_thetaFBP (𝕋) L _ φ hMx, toyD_thetaFBP_eq,
      GGPData.toyD_dcScaleAG, Pi.smul_apply, smul_eq_mul, ENNReal.coe_toReal, Measure.real]
  · intro m hm
    have hm' := hm₁.smul_right hs0 hst
    rw [← hμ] at hm'
    rw [IsWeilMeasure.unique continuous_subtypeVal
      (Set.isClosed_centralizer _).isClosedEmbedding_subtypeVal hm hm', integral_const,
      measureReal_def, smul_apply, hm₁1, smul_eq_mul, mul_one, Complex.real_smul,
      ENNReal.toReal_inv, ENNReal.coe_toReal, Complex.ofReal_inv, inv_mul_cancel₀]
    exact_mod_cast hs.ne'
  · rw [toyD_descentJac_one, Real.sqrt_one, Complex.ofReal_one, one_mul, one_mul,
      mul_assoc, Sanity.toyD_G_comm y g, inv_mul_cancel_left]
    rfl

/-- The instance at `φ = 1_U` (so `φ(1) = 1 ≠ 0`). -/
theorem bp_prop_5_7_1_diag_check_toyD_indicator (U : Subgroup ↥(𝕋).G)
    (hUo : IsOpen (U : Set ↥(𝕋).G)) (hUc : IsCompact (U : Set ↥(𝕋).G))
    (μ : Measure ↥(Subgroup.centralizer {(𝕋).diag 1})) [μ.IsHaarMeasure] :
    type_of% (bp_prop_5_7_1_diag (𝕋) (isNondeg_fixedSub_one _) Sanity.toyD_not_isHypPlane_QW
      Sanity.toyD_not_isHypPlane_QV (isSS_one_W _) toyD_hell (toyD_isGoodDomain U hUo)
      (toyD_one_mem U) (toyD_hrc U hUc) (φ := (U : Set ↥(𝕋).G).indicator 1)
      (fun g hg => by by_contra h; exact hg (Set.indicator_of_notMem h _))
      (HasCompactSupport.intro hUc fun g hg => Set.indicator_of_notMem hg _)
      ((LocallyConstant.indicator (LocallyConstant.const _ (1 : ℂ))
        ⟨U.isClosed_of_isOpen hUo, hUo⟩).isLocallyConstant.comp_continuous continuous_subtypeVal)
      (toyD_isGxStronglyCuspidal _) μ) :=
  bp_prop_5_7_1_diag_check_toyD U hUo hUc
    (fun g hg => by by_contra h; exact hg (Set.indicator_of_notMem h _))
    (HasCompactSupport.intro hUc fun g hg => Set.indicator_of_notMem hg _)
    ((LocallyConstant.indicator (LocallyConstant.const _ (1 : ℂ))
      ⟨U.isClosed_of_isOpen hUo, hUo⟩).isLocallyConstant.comp_continuous continuous_subtypeVal) μ

end Toy

/-! ## Automation probes

Each probe instantiates the axiom on the toy datum at `x = 1`, `Ω_x` a compact open subgroup,
`φ = 0`, `μ = Measure.haar`, destructures the conclusion, specializes (i) at `y = 1` and the
presentation `(L, K_x)` of `toyD_exists_isMx_isSpecialVia`, (ii) at `g = 1` and `y = 1`, and
`∫ α = 1` at a Weil measure (`weil_quotient`), and checks that `simp_all` does not prove
`False`.  Both probes are live: the same context plus one planted false fact
(`¬ IsStronglyCuspidal d f̃` for the lift `f̃` the axiom provides) lets `simp_all` prove `False`
(checked outside the library). -/

/-- **Automation probe on `bp_prop_5_7_1_diag`**. -/
theorem automation_probe {F : Type} [NontriviallyNormedField F] [PAdicField F] : True := by
  obtain ⟨U, hUo, hUc⟩ := toyD_exists_compactOpen (F := F)
  obtain ⟨ft, hft, hsc, hsupp, hi, α, hαlc, hαinv, hαC, hαint, hii⟩ :=
    bp_prop_5_7_1_diag (Sanity.toyD (F := F)) (isNondeg_fixedSub_one _)
      Sanity.toyD_not_isHypPlane_QW Sanity.toyD_not_isHypPlane_QV (isSS_one_W _) toyD_hell
      (toyD_isGoodDomain U hUo) (toyD_one_mem U) (toyD_hrc U hUc) (φ := 0)
      (fun _ h => (h rfl).elim) HasCompactSupport.zero (isLocallyConstant_zero _ 1)
      (isGxStronglyCuspidal_zero _ 1) Measure.haar
  obtain ⟨z, hz, hzy⟩ := hii 1
  have h1 := hzy 1 U.one_mem
  obtain ⟨L, Kx, hMx, hsp⟩ := toyD_exists_isMx_isSpecialVia (F := F)
  have hi1 := hi 1 U.one_mem (by rw [Sanity.toy_regularSet_eq_univ]; trivial) L Kx hMx hsp
  have := toyD_haar_isMulRightInvariant (F := F)
  obtain ⟨m₀, hm₀, -⟩ := weil_quotient
    (Subgroup.centralizer {(Sanity.toyD (F := F)).diag 1}).subtype continuous_subtypeVal
    (Set.isClosed_centralizer _).isClosedEmbedding_subtypeVal Measure.haar Measure.haar
  have hα1 := hαint m₀ hm₀
  fail_if_success (exfalso; simp_all; done)
  trivial

set_option maxHeartbeats 400000 in
-- `simp_all` works through the integral hypotheses of the instantiated axioms.
set_option synthInstance.maxHeartbeats 40000 in
/-- **Automation probe on `bp_prop_5_7_1_diag` with the axioms of `Literature/TxHarmonic.lean`**,
all applied at `x = 1` on the toy datum (the latter at `f = f' = 0`, `ω₀ = univ`). -/
theorem automation_probe_with_siblings {F : Type} [NontriviallyNormedField F] [PAdicField F] :
    True := by
  obtain ⟨U, hUo, hUc⟩ := toyD_exists_compactOpen (F := F)
  obtain ⟨ft, hft, hsc, hsupp, hi, α, hαlc, hαinv, hαC, hαint, hii⟩ :=
    bp_prop_5_7_1_diag (Sanity.toyD (F := F)) (isNondeg_fixedSub_one _)
      Sanity.toyD_not_isHypPlane_QW Sanity.toyD_not_isHypPlane_QV (isSS_one_W _) toyD_hell
      (toyD_isGoodDomain U hUo) (toyD_one_mem U) (toyD_hrc U hUc) (φ := 0)
      (fun _ h => (h rfl).elim) HasCompactSupport.zero (isLocallyConstant_zero _ 1)
      (isGxStronglyCuspidal_zero _ 1) Measure.haar
  obtain ⟨z, hz, hzy⟩ := hii 1
  have h1 := hzy 1 U.one_mem
  obtain ⟨L, Kx, hMx, hsp⟩ := toyD_exists_isMx_isSpecialVia (F := F)
  have hi1 := hi 1 U.one_mem (by rw [Sanity.toy_regularSet_eq_univ]; trivial) L Kx hMx hsp
  have := toyD_haar_isMulRightInvariant (F := F)
  obtain ⟨m₀, hm₀, -⟩ := weil_quotient
    (Subgroup.centralizer {(Sanity.toyD (F := F)).diag 1}).subtype continuous_subtypeVal
    (Set.isClosed_centralizer _).isClosedEmbedding_subtypeVal Measure.haar Measure.haar
  have hα1 := hαint m₀ hm₀
  have hss := isSS_one_W (Sanity.toyD (F := F))
  have hell := TxHarmonicCheck.hell_one (Sanity.toyD (F := F))
  have h2 := bp_thm_5_5_1_ii_tx (Sanity.toyD (F := F)) 1 hss hell 0 0 (zero_mem _) (zero_mem _)
    isTxStronglyCuspidal_zero
  obtain ⟨h3a, h3b, h3c⟩ := bp_thm_5_5_1_iv_tx_ell (Sanity.toyD (F := F)) 1 hss hell 0 0
    (zero_mem _) (zero_mem _) isTxStronglyCuspidal_zero isTxStronglyCuspidal_zero
  obtain ⟨ω, h4a, h4b, h4c, h4d⟩ :=
    waldspurger2010_lift_tx_ell (Sanity.toyD (F := F)) 1 hss hell Filter.univ_mem
  let : ∀ S : Subgroup ↥(GSpin (Sanity.toyD (F := F)).QW),
      MeasurableSpace ((Sanity.toyD (F := F)).TorusQuot S) := fun _ => borel _
  have : ∀ S : Subgroup ↥(GSpin (Sanity.toyD (F := F)).QW),
      BorelSpace ((Sanity.toyD (F := F)).TorusQuot S) := fun _ => ⟨rfl⟩
  fail_if_success (exfalso; simp_all; done)
  trivial

/-- **Link with `gxThetaRead`**: combining `bp_prop_5_7_1_diag` at `μ = gxFactorMeasure` with
`thetaGxBP_eq_gxThetaRead` produces a strongly cuspidal `ft` satisfying
`√(descentJac) · thetaF d ft y = gxThetaRead φ y` at every regular read point `y ∈ Ω_x`. -/
theorem bp_prop_5_7_1_diag_link_gxThetaRead (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet)
    {Ωx : Set ↥d.G} (hgood : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hxΩ : d.diag x ∈ Ωx)
    (hrc : ∃ K : Set ↥d.G, IsCompact K ∧ ∀ y ∈ Ωx, ∃ g : ↥d.G, g * d.diag x = d.diag x * g ∧
        ∃ k ∈ K, y = g * k * g⁻¹)
    {φ : ↥d.G → ℂ} (hφΩ : ∀ g, φ g ≠ 0 → g ∈ Ωx) (hφc : HasCompactSupport φ)
    (hφlc : IsLocallyConstant fun z : ↥(Subgroup.centralizer {d.diag x}) => φ z)
    (hφsc : d.IsGxStronglyCuspidal x φ) :
    ∃ ft ∈ testFunctions ↥d.G, IsStronglyCuspidal d ft ∧
      ∀ y ∈ Ωx, y ∈ regularSet d.G d.lie → d.IsReadPoint hx y →
        (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ) *
          thetaF d ft y = d.gxThetaRead hx φ y := by
  obtain ⟨ft, hft, hsc, -, hi, -⟩ :=
    bp_prop_5_7_1_diag d hx hW hV hxss hell hgood hxΩ hrc hφΩ hφc hφlc hφsc
      (d.gxFactorMeasure hx hxss)
  refine ⟨ft, hft, hsc, fun y hyΩ hyreg hyread => ?_⟩
  obtain ⟨L, Kx, hL, hKx, heq⟩ :=
    thetaGxBP_eq_gxThetaRead d hx hW hV hxss hell hφc hφlc hyreg hyread
  exact (hi y hyΩ hyreg L Kx hL hKx).trans heq

/-- On the toy datum at `x = 1`, `y = 1` is a regular read point (`1 = centProd (1, (1, 1))`,
`1 ∈ txEllRegSet 1`, `1` regular in `G'_1`). -/
theorem toyD_isReadPoint_one {F : Type} [NontriviallyNormedField F] [PAdicField F] :
    (Sanity.toyD (F := F)).IsReadPoint (isNondeg_fixedSub_one (Sanity.toyD (F := F))) 1 := by
  let d := Sanity.toyD (F := F)
  let hx := isNondeg_fixedSub_one d
  let d' := d.restrictFix 1 hx
  refine ⟨(1, (1, 1)), map_one _, ?_, TxHarmonicCheck.one_mem_txEllRegSet_one d,
    TxHarmonicCheck.one_mem_txEllRegSet_one d⟩
  -- `1` is semisimple (`(1, 1)`) and `d'.ambient ≃ₐ[F] d.ambient` is commutative.
  have h1ss : IsSS F (((1 : ↥d'.G) : d'.ambientˣ) : d'.ambient) := by
    have : (((1 : ↥d'.G) : d'.ambientˣ) : d'.ambient) =
        (algebraMap F (CliffordAlgebra d'.QW) 1, algebraMap F (CliffordAlgebra d'.QV) 1) := by
      ext <;> simp
    rw [this]
    exact Sanity.isSS_pair_algebraMap 1 1
  have hW_bij : Function.Bijective (d.fixIsoW 1) :=
    ⟨fun a b h => (d.fixEquiv 1).injective (Subtype.ext h),
      fun w => ⟨(d.fixEquiv 1).symm ⟨w, by rw [fixedSub_one_eq_top]; trivial⟩,
        congrArg Subtype.val ((d.fixEquiv 1).apply_symm_apply _)⟩⟩
  have hV_bij : Function.Bijective (d.fixIsoV hx) :=
    ⟨fun a b h => Prod.ext ((d.fixEquiv 1).injective (Subtype.ext (Prod.ext_iff.1 h).1))
        (Prod.ext_iff.1 h).2,
      fun v => ⟨((d.fixEquiv 1).symm ⟨v.1, by rw [fixedSub_one_eq_top]; trivial⟩, v.2),
        Prod.ext (congrArg Subtype.val ((d.fixEquiv 1).apply_symm_apply _)) rfl⟩⟩
  let eW : CliffordAlgebra d'.QW ≃ₐ[F] CliffordAlgebra d.QW :=
    CliffordAlgebra.equivOfIsometry
      { toLinearEquiv := LinearEquiv.ofBijective (d.fixIsoW 1).toLinearMap hW_bij
        map_app' := (d.fixIsoW 1).map_app }
  let eV : CliffordAlgebra d'.QV ≃ₐ[F] CliffordAlgebra d.QV :=
    CliffordAlgebra.equivOfIsometry
      { toLinearEquiv := LinearEquiv.ofBijective (d.fixIsoV hx).toLinearMap hV_bij
        map_app' := (d.fixIsoV hx).map_app }
  have hcomm : ∀ a b : d'.ambient, a * b = b * a := fun a b => by
    refine Prod.ext (eW.injective ?_) (eV.injective ?_)
    · rw [Prod.fst_mul, Prod.fst_mul, map_mul, map_mul]
      exact (Prod.ext_iff.1 (Sanity.toyD_ambient_comm (eW a.1, 1) (eW b.1, 1))).1
    · rw [Prod.snd_mul, Prod.snd_mul, map_mul, map_mul]
      exact (Prod.ext_iff.1 (Sanity.toyD_ambient_comm (1, eV a.2) (1, eV b.2))).2
  refine ⟨h1ss, ⟨fun X Y => Subtype.ext ?_⟩⟩
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, hcomm, sub_self]
  rfl

set_option maxHeartbeats 325000 in
-- `simp_all` works through the integral hypotheses of the instantiated axioms and link theorem.
set_option synthInstance.maxHeartbeats 40000 in
/-- **Automation probe putting `bp_prop_5_7_1_diag` at `μ = gxFactorMeasure`,
`thetaGxBP_eq_gxThetaRead`, and the three axioms of `Literature/TxHarmonic.lean` in one context**
on the toy datum at `x = y = 1`, `φ = 0`. -/
theorem automation_probe_with_gxThetaRead_and_siblings {F : Type} [NontriviallyNormedField F]
    [PAdicField F] : True := by
  let d := Sanity.toyD (F := F)
  obtain ⟨U, hUo, hUc⟩ := toyD_exists_compactOpen (F := F)
  obtain ⟨ft, hft, hsc, hlink⟩ :=
    bp_prop_5_7_1_diag_link_gxThetaRead d (isNondeg_fixedSub_one d)
      Sanity.toyD_not_isHypPlane_QW Sanity.toyD_not_isHypPlane_QV (isSS_one_W d) toyD_hell
      (toyD_isGoodDomain U hUo) (toyD_one_mem U) (toyD_hrc U hUc) (φ := 0)
      (fun _ h => (h rfl).elim) HasCompactSupport.zero (isLocallyConstant_zero _ 1)
      (isGxStronglyCuspidal_zero _ 1)
  have hread1 := hlink 1 U.one_mem (by rw [Sanity.toy_regularSet_eq_univ]; trivial)
    (toyD_isReadPoint_one (F := F))
  have hss := isSS_one_W d
  have hell := TxHarmonicCheck.hell_one d
  have h2 := bp_thm_5_5_1_ii_tx d 1 hss hell 0 0 (zero_mem _) (zero_mem _) isTxStronglyCuspidal_zero
  obtain ⟨h3a, h3b, h3c⟩ := bp_thm_5_5_1_iv_tx_ell d 1 hss hell 0 0
    (zero_mem _) (zero_mem _) isTxStronglyCuspidal_zero isTxStronglyCuspidal_zero
  obtain ⟨ω, h4a, h4b, h4c, h4d⟩ := waldspurger2010_lift_tx_ell d 1 hss hell Filter.univ_mem
  let : ∀ S : Subgroup ↥(GSpin d.QW), MeasurableSpace (d.TorusQuot S) := fun _ => borel _
  have : ∀ S : Subgroup ↥(GSpin d.QW), BorelSpace (d.TorusQuot S) := fun _ => ⟨rfl⟩
  fail_if_success (exfalso; simp_all; done)
  trivial

end GSpinGGP.AxiomRedTeam.GxLiftCheck
