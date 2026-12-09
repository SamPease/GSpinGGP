/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.MGeomInduction
import GSpinGGP.TraceFormula.Geometric
import GSpinGGP.TraceFormula.TorusDescent
import GSpinGGP.TraceFormula.RegularSetAG
import GSpinGGP.GGP.GammaClassFinite

/-!
# Gluing step for the limit defining `m_geom` (Thesis Prop 3.5.1(ii) as used in §12.1)

The step (S3) of the induction skeleton `tendsto_mGeomS_of_mem_QC_of_steps`
(`TraceFormula/MGeomInduction.lean`), proved here as `tendsto_mGeomS_of_gluing`: if
`θ ∈ QC d χ` vanishes on the regular elements of `U₀` and every semisimple `x ∈ GSpin(W)(F)` that is
not `A_G(F)`-conjugate into the interior of `U₀` has a *good* invariant clopen neighbourhood (the
limit `lim_{s → 0⁺} m_{geom,s}` exists for every `θ' ∈ QC d χ` vanishing on the regular elements
outside it), then the limit exists for `θ`.  This is the invariant partition of unity of Thesis
Prop 3.5.1(ii) (BP Astérisque 418, Prop 3.1.1(ii)) as used in Thesis §12.1 (BP pp. 243–244), for
`p`-adic `F`, where the partition is a finite one by invariant clopen sets.

Proof: good invariant clopen sets are closed under finite unions
(`tendsto_mGeomS_of_vanishes_biUnion`; `θ = 1_Ω θ + 1_{Ωᶜ} θ`, both in `QC d χ`, and `m_{geom,s}`
is additive for `s > 0`).  For each of the finitely many classes of tori of `Γ(G,H)`
(`finite_gammaClass`), the compact `T(F)/A_{G,H}(F)` is covered by finitely many of the open sets
"good neighbourhood of `diag t`" and "`A_G(F)`-conjugate into the interior of `U₀`" (every
`t ∈ T(F)` is semisimple, `isSS_of_mem_torusOf`).  The union `Ω` of the good sets so obtained is
good, and `1_{Ωᶜ} θ` has zero germ at `diag t` for every `t ∈ Γ(G,H)` on a representative torus,
so its `m_{geom,s}` vanishes for every `s` (`mGeomS_eq_zero_of_germ_eq_zero`).
The statement needs no hypothesis excluding hyperbolic-plane factors.

Finally `tendsto_mGeomS_of_mem_QC_of_S1_S2` gives Thesis Prop 12.1.1(i) from the two remaining
steps (S1), (S2) of the skeleton.
-/

noncomputable section

open MeasureTheory Topology Filter

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (ψ : NontrivialAddChar F) (d : GGPData F)

variable {d} in
/-- A union of two invariant clopen sets is invariant clopen. -/
theorem IsInvariantClopen.union {Ω₁ Ω₂ : Set ↥d.G} (h₁ : IsInvariantClopen d Ω₁)
    (h₂ : IsInvariantClopen d Ω₂) : IsInvariantClopen d (Ω₁ ∪ Ω₂) :=
  ⟨h₁.1.union h₂.1, h₁.2.1.union h₂.2.1,
    fun x g hg => hg.imp (h₁.2.2.1 x g) (h₂.2.2.1 x g),
    fun a g hg => hg.imp (h₁.2.2.2 a g) (h₂.2.2.2 a g)⟩

/-- A finite intersection of invariant clopen sets is invariant clopen. -/
theorem IsInvariantClopen.iInter {ι : Type*} [Finite ι] {Ω : ι → Set ↥d.G}
    (h : ∀ i, IsInvariantClopen d (Ω i)) : IsInvariantClopen d (⋂ i, Ω i) :=
  ⟨isOpen_iInter_of_finite fun i => (h i).1, isClosed_iInter fun i => (h i).2.1,
    fun k g hg => Set.mem_iInter.2 fun i => (h i).2.2.1 k g (Set.mem_iInter.1 hg i),
    fun a g hg => Set.mem_iInter.2 fun i => (h i).2.2.2 a g (Set.mem_iInter.1 hg i)⟩

/-- The empty set is invariant clopen. -/
theorem isInvariantClopen_empty : IsInvariantClopen d ∅ :=
  ⟨isOpen_empty, isClosed_empty, fun _ _ h => h.elim, fun _ _ h => h.elim⟩

/-- The empty set is good: `θ ∈ QC d χ` vanishing on `G_reg(F)` has `m_{geom,s}(θ) = 0`. -/
theorem tendsto_mGeomS_of_vanishes_empty {χ : CentralCharOn d} :
    ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ (∅ : Set ↥d.G) → θ g = 0) →
      ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  intro θ _ hv
  refine ⟨0, ?_⟩
  have h0 : mGeomS ψ d θ = mGeomS ψ d 0 :=
    mGeomS_congr_regularSet ψ d fun g hg => hv g hg (Set.notMem_empty g)
  rw [h0, show mGeomS ψ d 0 = fun _ => 0 from funext (mGeomS_zero ψ d)]
  exact tendsto_const_nhds

/-- **Good sets are closed under union**: if the limit of `m_{geom,s}` exists for every
`θ ∈ QC d χ` vanishing on the regular elements outside `Ω₁` (an invariant clopen set), and likewise
for `Ω₂`, then it exists for every `θ ∈ QC d χ` vanishing on the regular elements outside
`Ω₁ ∪ Ω₂`: write `θ = 1_{Ω₁} θ + 1_{Ω₁ᶜ} θ` (`indicator_mem_QC`) and use additivity of
`m_{geom,s}` for `s > 0`. -/
theorem tendsto_mGeomS_of_vanishes_union {χ : CentralCharOn d} {Ω₁ Ω₂ : Set ↥d.G}
    (h₁ : IsInvariantClopen d Ω₁)
    (hg₁ : ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω₁ → θ g = 0) →
      ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hg₂ : ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω₂ → θ g = 0) →
      ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω₁ ∪ Ω₂ → θ g = 0) →
      ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  intro θ hθ hv
  have hA := indicator_mem_QC d χ h₁ hθ
  have hB := indicator_mem_QC d χ h₁.compl hθ
  obtain ⟨L₁, hL₁⟩ := hg₁ _ hA fun g _ hg => Set.indicator_of_notMem hg _
  obtain ⟨L₂, hL₂⟩ := hg₂ _ hB fun g hreg hg => by
    by_cases h : g ∈ Ω₁
    · exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 h) _
    · rw [Set.indicator_of_mem h]
      exact hv g hreg fun h' => h'.elim h hg
  refine ⟨L₁ + L₂, (hL₁.add hL₂).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← mGeomS_add_of_mem_qcGood ψ d (QCfin_le_qcGood ψ d (mem_QCfin_of_mem_QC d hA))
    (QCfin_le_qcGood ψ d (mem_QCfin_of_mem_QC d hB)) hs, Set.indicator_self_add_compl]

/-- A finite union of good invariant clopen sets is a good invariant clopen set. -/
theorem tendsto_mGeomS_of_vanishes_biUnion {χ : CentralCharOn d} {ι : Type*} (u : Finset ι)
    (Ω : ι → Set ↥d.G)
    (h : ∀ i ∈ u, IsInvariantClopen d (Ω i) ∧
      ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω i → θ g = 0) →
        ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    IsInvariantClopen d (⋃ i ∈ u, Ω i) ∧
      ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ ⋃ i ∈ u, Ω i → θ g = 0) →
        ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨isInvariantClopen_empty d, tendsto_mGeomS_of_vanishes_empty ψ d⟩
  | insert i u hi ih =>
    obtain ⟨hc, hg⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨hci, hgi⟩ := h i (Finset.mem_insert_self i u)
    rw [Finset.set_biUnion_insert]
    exact ⟨hci.union hc, tendsto_mGeomS_of_vanishes_union ψ d hci hgi hg⟩

/-- `m_{geom,s}(θ) = 0` for every `s` if the germ `c_{θ,O_t}(t)` vanishes at every `t ∈ Γ(G,H)`
whose torus `T_t` is the chosen representative of its class (only these enter `m_{geom,s}`). -/
theorem mGeomS_eq_zero_of_germ_eq_zero {θ : ↥d.G → ℂ}
    (h : ∀ (c : GammaClass d) (t : ↥(GSpin d.QW)), d.IsGammaElt t →
      d.torusOf t = (Quot.out c).1 →
      germ d.G d.lie d.bilin ψ θ (d.diag t) (orbitChoice d t) = 0) (s : ℝ) :
    mGeomS ψ d θ s = 0 := by
  have hz : ∀ (c : GammaClass d) (t : ↥(GSpin d.QW)),
      gammaIntegrand ψ d θ (Quot.out c).1 s t = 0 := by
    intro c t
    unfold gammaIntegrand
    split_ifs with ht
    · rw [h c t ht.1 ht.2]; ring
    · rfl
  unfold mGeomS torusIntegral
  simp only [hz, integral_zero, mul_zero, tsum_zero]

/-- **The gluing step (S3) of `tendsto_mGeomS_of_mem_QC_of_steps`** (Thesis Prop 3.5.1(ii) =
BP Astérisque 418, Prop 3.1.1(ii), as used in Thesis §12.1, BP pp. 243–244): if `θ ∈ QC d χ`
vanishes on the regular elements of `U₀` and every semisimple `x ∈ GSpin(W)(F)` that is not
`A_G(F)`-conjugate into the interior of `U₀` has a good invariant clopen neighbourhood, then
`lim_{s → 0⁺} m_{geom,s}(θ)` exists.  Valid for every GGP datum (no hyperbolic-plane exclusion). -/
theorem tendsto_mGeomS_of_gluing (χ : CentralCharOn d) {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    (U₀ : Set ↥d.G) (hU₀ : ∀ g ∈ U₀, g ∈ regularSet d.G d.lie → θ g = 0)
    (hgood : ∀ x : ↥(GSpin d.QW),
      IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) →
      (¬ ∃ (a : ↥d.AG) (y : ↥d.G), U₀ ∈ 𝓝 (((a : ↥d.G))⁻¹ * (y * d.diag x * y⁻¹))) →
      ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ d.diag x ∈ Ω ∧
        ∀ θ' ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ' g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  classical
  -- the open, `A_G(F)`-stable set of points `A_G(F)`-conjugate into the interior of `U₀`
  set V : Set ↥d.G := ⋃ (a : ↥d.AG) (y : ↥d.G),
    (fun g => ((a : ↥d.G))⁻¹ * (y * g * y⁻¹)) ⁻¹' interior U₀ with hVdef
  have hVmem : ∀ g, g ∈ V ↔ ∃ (a : ↥d.AG) (y : ↥d.G), U₀ ∈ 𝓝 (((a : ↥d.G))⁻¹ * (y * g * y⁻¹)) :=
    fun g => by simp [hVdef, mem_interior_iff_mem_nhds]
  have hVo : IsOpen V := isOpen_iUnion fun a => isOpen_iUnion fun y =>
    isOpen_interior.preimage (by fun_prop)
  have hcen : ∀ (b : ↥d.AG) (z : ↥d.G), z * (b : ↥d.G) = (b : ↥d.G) * z :=
    fun b z => Subgroup.mem_center_iff.mp (d.AG_le_center b.2) z
  have hVAG : ∀ (b : ↥d.AG) (g : ↥d.G), g ∈ V → (b : ↥d.G) * g ∈ V := by
    intro b g hg
    obtain ⟨a, y, hay⟩ := (hVmem g).1 hg
    refine (hVmem _).2 ⟨a * b, y, ?_⟩
    have : ((a * b : ↥d.AG) : ↥d.G)⁻¹ * (y * ((b : ↥d.G) * g) * y⁻¹) =
        ((a : ↥d.G))⁻¹ * (y * g * y⁻¹) := by
      have h1 : y * ((b : ↥d.G) * g) * y⁻¹ = (b : ↥d.G) * (y * g * y⁻¹) := by
        rw [← mul_assoc, hcen b y]; group
      rw [h1, Subgroup.coe_mul, mul_inv_rev, mul_assoc, ← mul_assoc (a : ↥d.G)⁻¹,
        hcen b (a : ↥d.G)⁻¹]
      group
    rwa [this]
  have hθV : ∀ g ∈ V, g ∈ regularSet d.G d.lie → θ g = 0 := by
    intro g hg hreg
    obtain ⟨a, y, hay⟩ := (hVmem g).1 hg
    have hq : y * g * y⁻¹ ∈ regularSet d.G d.lie := conj_mem_regularSet d y g hreg
    have hp : ((a⁻¹ : ↥d.AG) : ↥d.G) * (y * g * y⁻¹) ∈ regularSet d.G d.lie :=
      mul_mem_regularSet_of_mem_AG d a⁻¹ hq
    have hp0 : θ (((a : ↥d.G))⁻¹ * (y * g * y⁻¹)) = 0 :=
      hU₀ _ (mem_of_mem_nhds hay) (by simpa using hp)
    have h2 := hθ.2 a _ (by simpa using hp)
    rw [show (a : ↥d.G) * (((a : ↥d.G))⁻¹ * (y * g * y⁻¹)) = y * g * y⁻¹ by group, hp0,
      mul_zero] at h2
    rw [← (hθ.1 ψ).1 y g hreg, h2]
  have hdiag : Continuous d.diag :=
    d.continuous_pair.comp (continuous_id.prodMk d.continuous_incl)
  -- one class of tori
  have hclass : ∀ T : d.GammaTorus, ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧
      (∀ θ' ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ' g = 0) →
        ∃ L : ℂ, Tendsto (mGeomS ψ d θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) ∧
      ∀ t : ↥T.1, d.diag (t : ↥(GSpin d.QW)) ∈ V ∪ Ω := by
    intro T
    obtain ⟨x, hx, hxT⟩ := T.2
    have hcpt : CompactSpace (d.TorusQuot T.1) := by rw [← hxT]; exact hx.2.2
    have hpt : ∀ t : ↥T.1, ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧
        (∀ θ' ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ' g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) ∧
        d.diag (t : ↥(GSpin d.QW)) ∈ V ∪ Ω := by
      intro t
      by_cases htV : d.diag (t : ↥(GSpin d.QW)) ∈ V
      · exact ⟨∅, isInvariantClopen_empty d, tendsto_mGeomS_of_vanishes_empty ψ d, Or.inl htV⟩
      · have hss := isSS_of_mem_torusOf d hx (by rw [hxT]; exact t.2)
        obtain ⟨Ω, hΩ, hm, hg⟩ := hgood t hss fun h => htV ((hVmem _).2 h)
        exact ⟨Ω, hΩ, hg, Or.inr hm⟩
    choose Ωt hΩt hgt hmt using hpt
    let O : ↥T.1 → Set (d.TorusQuot T.1) := fun t =>
      (QuotientGroup.mk : ↥T.1 → d.TorusQuot T.1) ''
        {t' : ↥T.1 | d.diag (t' : ↥(GSpin d.QW)) ∈ V ∪ Ωt t}
    have hO : ∀ t, IsOpen (O t) := fun t =>
      QuotientGroup.isOpenMap_coe _ ((hVo.union (hΩt t).1).preimage
        (hdiag.comp continuous_subtypeVal))
    have hcov : (Set.univ : Set (d.TorusQuot T.1)) ⊆ ⋃ t, O t := by
      intro q _
      induction q using QuotientGroup.induction_on with
      | H t => exact Set.mem_iUnion.2 ⟨t, t, hmt t, rfl⟩
    obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subcover O hO hcov
    obtain ⟨hΩ, hg⟩ := tendsto_mGeomS_of_vanishes_biUnion ψ d u Ωt fun t _ => ⟨hΩt t, hgt t⟩
    refine ⟨⋃ t ∈ u, Ωt t, hΩ, hg, fun t' => ?_⟩
    obtain ⟨t, htu, t'', ht'', heq⟩ : ∃ t ∈ u, ∃ t'' : ↥T.1,
        d.diag (t'' : ↥(GSpin d.QW)) ∈ V ∪ Ωt t ∧
          (QuotientGroup.mk t'' : d.TorusQuot T.1) = QuotientGroup.mk t' := by
      simpa [O] using hu (Set.mem_univ (QuotientGroup.mk t' : d.TorusQuot T.1))
    rw [QuotientGroup.eq] at heq
    obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp heq
    have ht' : (t' : ↥(GSpin d.QW)) = (t'' : ↥(GSpin d.QW)) * scalarGSpin d.QW c := by
      rw [hc]; simp
    have hAc : d.diag (scalarGSpin d.QW c) ∈ d.AG := d.AGH_le_AG ⟨c, rfl⟩
    have hdt : d.diag (t' : ↥(GSpin d.QW)) =
        ((⟨_, hAc⟩ : ↥d.AG) : ↥d.G) * d.diag (t'' : ↥(GSpin d.QW)) := by
      rw [ht', map_mul, hcen ⟨_, hAc⟩]
    rw [hdt]
    rcases ht'' with h | h
    · exact Or.inl (hVAG _ _ h)
    · exact Or.inr (Set.mem_biUnion htu ((hΩt t).2.2.2 _ _ h))
  -- all classes
  have := finite_gammaClass d
  have := Fintype.ofFinite (GammaClass d)
  choose Ωc hΩc hgc hcovc using fun c : GammaClass d => hclass (Quot.out c)
  obtain ⟨hΩ, hg⟩ := tendsto_mGeomS_of_vanishes_biUnion ψ d Finset.univ Ωc
    fun c _ => ⟨hΩc c, hgc c⟩
  set Ω := ⋃ c ∈ (Finset.univ : Finset (GammaClass d)), Ωc c with hΩdef
  have hcovΩ : ∀ (c : GammaClass d) (t : ↥(Quot.out c).1),
      d.diag (t : ↥(GSpin d.QW)) ∈ V ∪ Ω := fun c t =>
    (hcovc c t).imp id fun h => Set.mem_biUnion (Finset.mem_univ c) h
  have hA := indicator_mem_QC d χ hΩ hθ
  have hB := indicator_mem_QC d χ hΩ.compl hθ
  obtain ⟨L, hL⟩ := hg _ hA fun g _ hg => Set.indicator_of_notMem hg _
  have hB0 : ∀ s, mGeomS ψ d (Ωᶜ.indicator θ) s = 0 := by
    refine mGeomS_eq_zero_of_germ_eq_zero ψ d fun c t ht hT => ?_
    have htT : t ∈ (Quot.out c).1 := hT ▸ d.self_mem_torusOf t
    have hss := isSS_diag_of_isGammaElt d ht
    rcases hcovΩ c ⟨t, htT⟩ with h | h
    · refine germ_eq_zero_of_eqOn_zero_of_mem ψ d hVo (fun g hg => ?_) h hss _
      exact Set.indicator_apply_eq_zero.2 fun _ => hθV g hg.1 hg.2
    · refine germ_eq_zero_of_eqOn_zero_of_mem ψ d hΩ.1 (fun g hg => ?_) h hss _
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hg.1) _
  refine ⟨L, hL.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← add_zero (mGeomS ψ d (Ω.indicator θ) s), ← hB0 s,
    ← mGeomS_add_of_mem_qcGood ψ d (QCfin_le_qcGood ψ d (mem_QCfin_of_mem_QC d hA))
    (QCfin_le_qcGood ψ d (mem_QCfin_of_mem_QC d hB)) hs, Set.indicator_self_add_compl]

/-- **Thesis Prop 12.1.1(i), (12.1.4), from the steps (S1) and (S2)** of
`tendsto_mGeomS_of_mem_QC_of_steps`: the gluing step (S3) is the theorem
`tendsto_mGeomS_of_gluing`. -/
theorem tendsto_mGeomS_of_mem_QC_of_S1_S2
    (S1 : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ (x : ↥(GSpin d.QW)) (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)),
      IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) →
      specP d.QW x ≠ 1 →
      (∀ (χ' : CentralCharOn (d.restrictFix x hx)) (θ' : ↥(d.restrictFix x hx).G → ℂ),
        θ' ∈ QC (d.restrictFix x hx) χ' →
        ∃ L : ℂ, Tendsto (mGeomS ψ (d.restrictFix x hx) θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∀ χ : CentralCharOn d, ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ d.diag x ∈ Ω ∧
        ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (S2 : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ χ : CentralCharOn d,
      (∀ θ ∈ QC d χ, VanishesNearOne d θ →
        ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
        ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (d : GGPData F) {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) :
    ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  tendsto_mGeomS_of_mem_QC_of_steps ψ S1 S2
    (fun d _ _ χ _ hθ U₀ hU₀ hgood => tendsto_mGeomS_of_gluing ψ d χ hθ U₀ hU₀ hgood) d hθ

end GSpinGGP
