/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.DescentJacobian
import GSpinGGP.TraceFormula.DescentDomain
import GSpinGGP.GGP.DiagCentralizer
import GSpinGGP.GGP.SemisimpleNbhd

/-!
# `G`-good neighbourhoods of `diag x` in `G_x(F)`

Let `x ∈ GSpin(W)(F)` be semisimple and `s = diag x ∈ G(F)`.  This file constructs `G`-good
neighbourhoods of `s` in `G_s(F) = Z_G(s)(F)` in the sense of Beuzart-Plessis, Astérisque 418,
§3.2, (3.2.3)–(3.2.4), p. 63 (`IsGoodDomain`): open, closed and `Z_G(s)(F)`-invariant, with
`η_s^G ≠ 0` and `g Ω_s g⁻¹ ∩ Ω_s ≠ ∅ ⇒ g ∈ Z_G(s)(F)`.  These are the neighbourhoods `Ω_x` of
Thesis Prop 12.3.1 and BP Prop 11.6.1.

* `centralizerModAG`, `mem_centralizerModAG_iff`: `Z̃_G(g₀) = {g : g g₀ g⁻¹ ∈ A_G(F) g₀}`, the
  centralizer of `g₀` modulo `A_G(F)`; on the `A_G(F)`-stable sets `A_G(F) Ω_s` the rigidity holds
  only modulo `A_G(F)`, with `Z̃_G(s)` in place of `Z_G(s)`.
* `exists_sign_of_mem_centralizerModAG`, `natCard_quot_centralizer_diag_le_four`: without
  hyperbolic planes, `Z̃_G(diag x)` moves `diag x` by signs `(±1, ±1)`, so
  `D_x = Z̃_G(diag x)/Z_G(diag x)` has at most four elements.
* `exists_domain_conj_small`: at any semisimple `s ∈ G(F)`, a domain `Ω₁ = s · exp(ω) ⊆ Z_G(s)(F)`
  from Waldspurger's good neighbourhoods (`waldspurger_goodNbhd`): open, closed, invariant, compact
  modulo `Z_G(s)(F)`-conjugation, with `Ω₁^{G(F)}` open and closed, and every point of `Ω₁`
  `Z_G(s)(F)`-conjugate into a given neighbourhood `M` of `s`.
* `exists_isGoodDomain_diag`: at `s = diag x`, such a domain inside any neighbourhood is `G`-good,
  and rigid modulo `A_G(F)`: `g y g⁻¹ = (c₁, c₂) z` with `y, z ∈ Ω_s` forces `g ∈ Z̃_G(s)`.
  Rigidity is `exists_nhds_commute_of_mul_eq_mul` at `s` in `C(W) × C(V)`, the version modulo
  scalars is `exists_nhds_conj_eq_pm_of_isSS` on each factor, and `η ≠ 0` is
  `exists_isOpen_descentJac_ne_zero`; the smallness of `Ω₁` carries the three from a
  neighbourhood of `s` to all of `Ω₁`.  Waldspurger's axiom gives neither rigidity nor `η ≠ 0`
  (its conditions (3)–(7) are not stated), so both are proved here.
-/

noncomputable section

open Filter Topology

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section CentralizerMod

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F)

/-- **The centralizer of `g₀` modulo `A_G(F)`**, `Z̃_G(g₀) = {g ∈ G(F) : g g₀ g⁻¹ ∈ A_G(F) g₀}`:
the preimage of the centralizer of the image of `g₀` in `G(F)/A_G(F)`. -/
def centralizerModAG (g₀ : ↥d.G) : Subgroup ↥d.G :=
  (Subgroup.centralizer {(QuotientGroup.mk g₀ : ↥d.G ⧸ d.AG)}).comap (QuotientGroup.mk' d.AG)

theorem mem_centralizerModAG_iff {g₀ g : ↥d.G} :
    g ∈ d.centralizerModAG g₀ ↔ ∃ a ∈ d.AG, g * g₀ * g⁻¹ = a * g₀ := by
  rw [centralizerModAG, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff,
    QuotientGroup.mk'_apply, commute_iff_eq, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    QuotientGroup.eq]
  constructor
  · intro hb
    exact ⟨((g * g₀) * ((g * g₀)⁻¹ * (g₀ * g)) * (g * g₀)⁻¹)⁻¹,
      d.AG.inv_mem (d.AG_normal.conj_mem _ hb _), by group⟩
  · rintro ⟨a, ha, h⟩
    have e : (g * g₀)⁻¹ * (g₀ * g) = (g * g₀)⁻¹ * a⁻¹ * (g * g₀)⁻¹⁻¹ := by
      have : a = g * g₀ * g⁻¹ * g₀⁻¹ := by rw [h]; group
      rw [this]; group
    rw [e]
    exact d.AG_normal.conj_mem _ (d.AG.inv_mem ha) _

theorem centralizer_le_centralizerModAG (g₀ : ↥d.G) :
    Subgroup.centralizer {g₀} ≤ d.centralizerModAG g₀ := fun g hg =>
  (d.mem_centralizerModAG_iff).mpr ⟨1, d.AG.one_mem, by
    rw [one_mul, Subgroup.mem_centralizer_singleton_iff.mp hg, mul_inv_cancel_right]⟩

end CentralizerMod

section Domain

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F)

/-- `exp` on a Waldspurger neighbourhood is equivariant: if `X = g Y g⁻¹` with `X, Y ∈ ω`, then
`e(X) = g e(Y) g⁻¹`. -/
theorem expHomeo_conj {ω : Set d.ambient} {E : Set ↥d.G} (e : ↥ω ≃ₜ ↥E)
    (he : ∀ X : ↥ω, ((((e X : ↥E) : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X : d.ambient))
    (X : ↥ω) (g : ↥d.G) {Y : d.ambient} (hY : Y ∈ ω)
    (hXY : (X : d.ambient) =
      ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) :
    (e X : ↥d.G) = g * (e ⟨Y, hY⟩ : ↥d.G) * g⁻¹ := by
  apply Subtype.ext; apply Units.ext
  rw [he, hXY, expA_conj_G, ← he ⟨Y, hY⟩]
  simp

/-- **A small domain at a semisimple point** (from `waldspurger_goodNbhd`).  For `s ∈ G(F)`
semisimple and `M` a neighbourhood of `s`, there is `Ω₁ = s · exp(ω) ⊆ Z_G(s)(F)` containing `s`,
open and closed in `Z_G(s)(F)`, invariant under `Z_G(s)(F)`, compact modulo
`Z_G(s)(F)`-conjugation (by a compact `K ⊆ Ω₁`), with every point `Z_G(s)(F)`-conjugate into `M`,
and with `Ω₁^{G(F)}` open and closed in `G(F)` (Waldspurger 2010, §3.1, conditions (1)–(2) and the
`G`-domain `(x exp ω)^G`). -/
theorem exists_domain_conj_small (s : ↥d.G) (hs : IsSS F ((s : d.ambientˣ) : d.ambient))
    {M : Set ↥d.G} (hM : M ∈ 𝓝 s) :
    ∃ Ω₁ : Set ↥d.G, s ∈ Ω₁ ∧ (∀ y ∈ Ω₁, y * s = s * y) ∧
      IsOpen (Subtype.val ⁻¹' Ω₁ : Set ↥(Subgroup.centralizer {s})) ∧
      IsClosed (Subtype.val ⁻¹' Ω₁ : Set ↥(Subgroup.centralizer {s})) ∧
      (∀ g : ↥d.G, g * s = s * g → ∀ y ∈ Ω₁, g * y * g⁻¹ ∈ Ω₁) ∧
      (∃ K ⊆ Ω₁, IsCompact K ∧
        ∀ y ∈ Ω₁, ∃ g : ↥d.G, g * s = s * g ∧ ∃ k ∈ K, y = g * k * g⁻¹) ∧
      (∀ y ∈ Ω₁, ∃ g : ↥d.G, g * s = s * g ∧ g * y * g⁻¹ ∈ M) ∧
      IsOpen {g : ↥d.G | ∃ h y, y ∈ Ω₁ ∧ g = h * y * h⁻¹} ∧
      IsClosed {g : ↥d.G | ∃ h y, y ∈ Ω₁ ∧ g = h * y * h⁻¹} := by
  classical
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have := t2Space_of_moduleTopology F d.ambient
  set ι : ↥d.G → d.ambient := fun g => ((g : d.ambientˣ) : d.ambient) with hι
  have hemb : Topology.IsEmbedding ι :=
    (isEmbedding_units_val F (A := d.ambient)).comp Topology.IsEmbedding.subtypeVal
  obtain ⟨t, ht, htM⟩ := Filter.mem_comap.mp (hemb.nhds_eq_comap s ▸ hM)
  have hω₀ : (fun Y : d.ambient => ι s * expA F Y) ⁻¹' t ∈ 𝓝 (0 : d.ambient) := by
    have hc : ContinuousAt (fun Y : d.ambient => ι s * expA F Y) 0 :=
      continuousAt_const.mul (continuousAt_expA_at_zero (F := F))
    refine hc.preimage_mem_nhds ?_
    simpa [expA_zero_eq_one] using ht
  obtain ⟨ω, E, Ω, hωlie, h0, -, hωc, hωinv, ⟨Γ, -, hΓ, hωΓ⟩, hEx, hEo, hEc, ⟨e, he⟩,
      hΩo, hΩc, -, hΩeq, -, hsmall⟩ := waldspurger_goodNbhd d s hs hω₀
  have hEinv : ∀ g : ↥d.G, g * s = s * g → ∀ z ∈ E, g * z * g⁻¹ ∈ E :=
    fun g hg z hz => conj_mem_of_expHomeo d e he hωinv hg hz
  have h1E : (1 : ↥d.G) ∈ E := one_mem_of_expHomeo e he h0
  have hωcl : IsClosed ω := isClosed_of_subset_lieSubalgebra d _ hωlie hωc
  -- every point of `E` is a `Z_G(s)`-conjugate of `e(Y)`, `Y ∈ ω` in a given set
  have hpres : ∀ z (hz : z ∈ E), ∀ (g : ↥d.G) (Y : d.ambient), g * s = s * g →
      ((e.symm ⟨z, hz⟩ : ↥ω) : d.ambient) =
        ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) →
      ∃ hY : Y ∈ ω, z = g * (e ⟨Y, hY⟩ : ↥d.G) * g⁻¹ := by
    intro z hz g Y hg hXY
    have hgi : g⁻¹ * s = s * g⁻¹ := by
      calc g⁻¹ * s = g⁻¹ * (s * g) * g⁻¹ := by group
        _ = g⁻¹ * (g * s) * g⁻¹ := by rw [hg]
        _ = s * g⁻¹ := by group
    have hYω : Y ∈ ω := by
      convert hωinv g⁻¹ hgi _ (e.symm ⟨z, hz⟩).property using 1
      rw [hXY]; simp [mul_assoc]
    refine ⟨hYω, ?_⟩
    have := expHomeo_conj d e he (e.symm ⟨z, hz⟩) g hYω hXY
    rw [Homeomorph.apply_symm_apply] at this
    exact this
  set Ω₁ : Set ↥d.G := {y | s⁻¹ * y ∈ E} with hΩ₁
  have hcomm : ∀ y ∈ Ω₁, y * s = s * y := by
    intro y hy
    have h := hEx _ hy
    calc y * s = s * ((s⁻¹ * y) * s) := by group
      _ = s * (s * (s⁻¹ * y)) := by rw [h]
      _ = s * y := by group
  -- the translation `c ↦ s⁻¹ c` of `Z_G(s)`
  set Z : Set ↥d.G := {g | g * s = s * g} with hZ
  have hφmem : ∀ c : ↥(Subgroup.centralizer {s}), s⁻¹ * (c : ↥d.G) ∈ Z := by
    intro c
    have hc : (c : ↥d.G) * s = s * c :=
      (Subgroup.mem_centralizer_singleton_iff.mp c.property)
    change s⁻¹ * c * s = s * (s⁻¹ * c)
    rw [mul_assoc, hc]; group
  set φ : ↥(Subgroup.centralizer {s}) → ↥Z := fun c => ⟨s⁻¹ * c, hφmem c⟩ with hφ
  have hφc : Continuous φ :=
    Continuous.subtype_mk (continuous_const.mul continuous_subtypeVal) _
  have hpre : (Subtype.val ⁻¹' Ω₁ : Set ↥(Subgroup.centralizer {s})) =
      φ ⁻¹' (Subtype.val ⁻¹' E : Set ↥Z) := rfl
  -- compactness modulo conjugation
  set K : Set ↥d.G := (fun Y : ↥ω => s * (e Y : ↥d.G)) '' {Y : ↥ω | (Y : d.ambient) ∈ Γ}
  have hK : IsCompact K :=
    (hωcl.isClosedEmbedding_subtypeVal.isCompact_preimage hΓ).image
      (continuous_const.mul (continuous_subtypeVal.comp e.continuous))
  have hKsub : K ⊆ Ω₁ := by
    rintro _ ⟨Y, -, rfl⟩
    change s⁻¹ * (s * (e Y : ↥d.G)) ∈ E
    rw [inv_mul_cancel_left]; exact (e Y).property
  -- conjugation by `Z_G(s)` commutes with left translation by `s`
  have hsconj : ∀ g : ↥d.G, g * s = s * g → ∀ k : ↥d.G, s * (g * k * g⁻¹) = g * (s * k) * g⁻¹ :=
    fun g hg k => by
      calc s * (g * k * g⁻¹) = (s * g) * k * g⁻¹ := by group
        _ = (g * s) * k * g⁻¹ := by rw [hg]
        _ = g * (s * k) * g⁻¹ := by group
  refine ⟨Ω₁, ?_, hcomm, ?_, ?_, ?_, ⟨K, hKsub, hK, ?_⟩, ?_, ?_, ?_⟩
  · change s⁻¹ * s ∈ E; rw [inv_mul_cancel]; exact h1E
  · rw [hpre]; exact hEo.preimage hφc
  · rw [hpre]; exact hEc.preimage hφc
  · intro g hg y hy
    change s⁻¹ * (g * y * g⁻¹) ∈ E
    have e1 : s⁻¹ * (g * y * g⁻¹) = g * (s⁻¹ * y) * g⁻¹ := by
      have := hsconj g hg (s⁻¹ * y)
      rw [mul_inv_cancel_left] at this
      rw [← this]; group
    rw [e1]; exact hEinv g hg _ hy
  · intro y hy
    obtain ⟨g, hg, Y, hY, hXY⟩ := hωΓ _ (e.symm ⟨s⁻¹ * y, hy⟩).property
    obtain ⟨hYω, hz⟩ := hpres _ hy g Y hg hXY
    refine ⟨g, hg, s * (e ⟨Y, hYω⟩ : ↥d.G), ⟨⟨Y, hYω⟩, hY, rfl⟩, ?_⟩
    rw [← hsconj g hg, ← hz, mul_inv_cancel_left]
  · intro y hy
    obtain ⟨g, hg, Y, hY, hXY⟩ := hsmall _ (e.symm ⟨s⁻¹ * y, hy⟩).property
    obtain ⟨hYω, hz⟩ := hpres _ hy g Y hg hXY
    have hgi : g⁻¹ * s = s * g⁻¹ := by
      calc g⁻¹ * s = g⁻¹ * (s * g) * g⁻¹ := by group
        _ = g⁻¹ * (g * s) * g⁻¹ := by rw [hg]
        _ = s * g⁻¹ := by group
    refine ⟨g⁻¹, hgi, htM ?_⟩
    have e1 : g⁻¹ * y * g⁻¹⁻¹ = s * (e ⟨Y, hYω⟩ : ↥d.G) := by
      have hy' : y = s * (g * (e ⟨Y, hYω⟩ : ↥d.G) * g⁻¹) := by rw [← hz, mul_inv_cancel_left]
      rw [hy', hsconj g hg]; group
    change ι (g⁻¹ * y * g⁻¹⁻¹) ∈ t
    rw [e1]
    have := he ⟨Y, hYω⟩
    change ((((s * (e ⟨Y, hYω⟩ : ↥d.G) : ↥d.G) : d.ambientˣ) : d.ambient)) ∈ t
    rw [Subgroup.coe_mul, Units.val_mul, this]
    exact hY
  all_goals
    have hset : {g : ↥d.G | ∃ h y, y ∈ Ω₁ ∧ g = h * y * h⁻¹} = Ω := by
      rw [hΩeq]
      ext g
      constructor
      · rintro ⟨h, y, hy, rfl⟩
        exact ⟨h, s⁻¹ * y, hy, by rw [mul_inv_cancel_left]⟩
      · rintro ⟨h, z, hz, rfl⟩
        refine ⟨h, s * z, ?_, rfl⟩
        change s⁻¹ * (s * z) ∈ E
        rwa [inv_mul_cancel_left]
    rw [hset]
  · exact hΩo
  · exact hΩc

end Domain

section Diag

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F)

omit [LocalField F] in
/-- `GSpin(W)`-sign of a conjugation: `g x g⁻¹ = x` or `-x` as `g x g⁻¹ = x · c`, `c = ±1`. -/
private theorem exists_sq_eq_one_of_pm {V : Type*} [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V}
    {g x : GSpin Q} (h : g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin Q (-1)) :
    ∃ c : Fˣ, c ^ 2 = 1 ∧ g * x * g⁻¹ = x * scalarGSpin Q c := by
  rcases h with h | h
  · exact ⟨1, one_pow 2, by rw [map_one, mul_one, h]⟩
  · exact ⟨-1, by simp, h⟩

/-- On one factor: conjugating `y` to `z · a`, `a` in the split centre, near a semisimple `x`,
conjugates `x` to `±x` (`exists_nhds_conj_eq_pm_of_isSS`; on a hyperbolic plane `GSpin` is
commutative, `isComm_GSpin_of_isHypPlane`). -/
private theorem exists_nhds_conj_eq_pm_of_splitCentral {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V]
    {Q : QuadraticForm F V} (hQ : IsNondeg Q) (x : GSpin Q)
    (hss : IsSS F ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, y * x = x * y → z * x = x * z →
      ∀ (g a : GSpin Q), a ∈ splitCentralGSpin Q → g * y * g⁻¹ = z * a →
        g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin Q (-1) := by
  classical
  obtain ⟨U, hU, hpm⟩ := exists_nhds_conj_eq_pm_of_isSS hQ x hss
  refine ⟨U, hU, fun y hy z hz hyx hzx g a ha h => ?_⟩
  by_cases hP : IsHypPlane Q
  · exact Or.inl (by rw [isComm_GSpin_of_isHypPlane hP g x, mul_inv_cancel_right])
  · have ha' : a ∈ (scalarGSpin Q).range := by
      unfold splitCentralGSpin at ha; rwa [ite_eq_right_of_eq_false _ _ (eq_false hP)] at ha
    obtain ⟨c, rfl⟩ := ha'
    exact hpm y hy z hz hyx hzx g c h

/-- **Conjugation of `diag x` modulo `A_G(F)` near `diag x`**: for `x` semisimple there is a
neighbourhood `U` of `s = diag x` such that if `y, z ∈ U` commute with `s` and `g y g⁻¹ = a z`
for some `a ∈ A_G(F)`, then `g s g⁻¹ = (ε₁, ε₂) s` with `ε_i² = 1`.  This is
`exists_nhds_conj_eq_pm_of_isSS` on each factor (`x` in `GSpin(W)` and `incl x` in `GSpin(V)`); on
a factor that is a hyperbolic plane, `GSpin` is commutative and the sign is `1`. -/
theorem exists_nhds_conj_diag_eq_AG_mul
    {x : ↥(GSpin d.QW)} (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ U ∈ 𝓝 (d.diag x), ∀ y ∈ U, ∀ z ∈ U, y * d.diag x = d.diag x * y →
      z * d.diag x = d.diag x * z → ∀ g : ↥d.G, ∀ a ∈ d.AG,
        g * y * g⁻¹ = a * z →
        ∃ ε₁ ε₂ : Fˣ, ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
          g * d.diag x * g⁻¹ = d.scalarPair ε₁ ε₂ * d.diag x := by
  obtain ⟨UW, hUW, hpmW⟩ := exists_nhds_conj_eq_pm_of_splitCentral d.nondeg x hss
  obtain ⟨UV, hUV, hpmV⟩ :=
    exists_nhds_conj_eq_pm_of_splitCentral d.nondeg_QV (d.incl x) (d.isSS_incl hss)
  refine ⟨d.fst ⁻¹' UW ∩ d.snd ⁻¹' UV,
    inter_mem (d.continuous_fst.continuousAt.preimage_mem_nhds hUW)
      (d.continuous_snd.continuousAt.preimage_mem_nhds hUV),
    fun y hy z hz hys hzs g a ha h => ?_⟩
  obtain ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, rfl⟩ := ha
  have hf := congrArg d.fst h
  have hs := congrArg d.snd h
  have hys1 := congrArg d.fst hys
  have hys2 := congrArg d.snd hys
  have hzs1 := congrArg d.fst hzs
  have hzs2 := congrArg d.snd hzs
  simp only [map_mul, map_inv, fst_pair, snd_pair] at hf hs hys1 hys2 hzs1 hzs2
  rw [← Subgroup.mem_center_iff.mp (splitCentralGSpin_le_center d.QW ha₁)] at hf
  rw [← Subgroup.mem_center_iff.mp (splitCentralGSpin_le_center d.QV ha₂)] at hs
  obtain ⟨ε₁, hε₁, h1⟩ := exists_sq_eq_one_of_pm (hpmW _ hy.1 _ hz.1 hys1 hzs1 _ _ ha₁ hf)
  obtain ⟨ε₂, hε₂, h2⟩ := exists_sq_eq_one_of_pm (hpmV _ hy.2 _ hz.2 hys2 hzs2 _ _ ha₂ hs)
  refine ⟨ε₁, ε₂, hε₁, hε₂, d.G_ext ?_ ?_⟩
  · simp only [map_mul, map_inv]
    change _ = scalarGSpin d.QW ε₁ * x
    rw [(scalarGSpin_commute d.QW ε₁ _).eq]
    exact h1
  · simp only [map_mul, map_inv]
    change _ = scalarGSpin d.QV ε₂ * d.incl x
    rw [(scalarGSpin_commute d.QV ε₂ _).eq]
    exact h2

/-- **Conjugation of `diag x` modulo scalar pairs near `diag x`**: the case `a = (c₁, c₂)` of
`exists_nhds_conj_diag_eq_AG_mul`. -/
theorem exists_nhds_conj_diag_eq_scalarPair_mul
    {x : ↥(GSpin d.QW)} (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ U ∈ 𝓝 (d.diag x), ∀ y ∈ U, ∀ z ∈ U, y * d.diag x = d.diag x * y →
      z * d.diag x = d.diag x * z → ∀ (g : ↥d.G) (c₁ c₂ : Fˣ),
        g * y * g⁻¹ = d.scalarPair c₁ c₂ * z →
        ∃ ε₁ ε₂ : Fˣ, ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
          g * d.diag x * g⁻¹ = d.scalarPair ε₁ ε₂ * d.diag x := by
  obtain ⟨U, hU, h⟩ := d.exists_nhds_conj_diag_eq_AG_mul hss
  exact ⟨U, hU, fun y hy z hz hys hzs g c₁ c₂ =>
    h y hy z hz hys hzs g _ (d.scalarPair_mem_AG c₁ c₂)⟩

end Diag

section DiagQuot

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F)

/-- **`Z̃_G(diag x)` acts on `diag x` by signs**: `g ∈ Z̃_G(diag x)` gives
`g (diag x) g⁻¹ = (ε₁, ε₂) diag x` with `ε_i = ±1` (on each factor, a conjugate of `u ∈ GSpin`
equal to `a u` with `a` in the split centre is `±u`, `exists_sign_of_conj_eq_splitCentral_mul`). -/
theorem exists_sign_of_mem_centralizerModAG_diag {x : ↥(GSpin d.QW)} {g : ↥d.G}
    (hg : g ∈ d.centralizerModAG (d.diag x)) :
    ∃ ε₁ ε₂ : Fˣ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      g * d.diag x * g⁻¹ = d.scalarPair ε₁ ε₂ * d.diag x := by
  obtain ⟨a, ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, rfl⟩, h⟩ := d.mem_centralizerModAG_iff.mp hg
  have hf := congrArg d.fst h
  have hs := congrArg d.snd h
  simp only [map_mul, map_inv, fst_pair, snd_pair] at hf hs
  obtain ⟨ε₁, h1, e1⟩ := exists_sign_of_conj_eq_splitCentral_mul d.nondeg ha₁ hf
  obtain ⟨ε₂, h2, e2⟩ := exists_sign_of_conj_eq_splitCentral_mul d.nondeg_QV ha₂ hs
  refine ⟨ε₁, ε₂, h1, h2, d.G_ext ?_ ?_⟩
  · simp only [map_mul, map_inv]
    exact e1
  · simp only [map_mul, map_inv]
    exact e2

set_option linter.unusedVariables false in
/-- **`Z̃_G(diag x)` acts on `diag x` by signs** (stated with no hyperbolic planes; the hypotheses
are not needed, `exists_sign_of_mem_centralizerModAG_diag`). -/
theorem exists_sign_of_mem_centralizerModAG (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {x : ↥(GSpin d.QW)} {g : ↥d.G} (hg : g ∈ d.centralizerModAG (d.diag x)) :
    ∃ ε₁ ε₂ : Fˣ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      g * d.diag x * g⁻¹ = d.scalarPair ε₁ ε₂ * d.diag x :=
  d.exists_sign_of_mem_centralizerModAG_diag hg

/-- **`D_x = Z̃_G(diag x)/G_x` has at most four elements**: the coset of `g` is determined by
`g (diag x) g⁻¹ ∈ {(±1, ±1) diag x}` (`exists_sign_of_mem_centralizerModAG_diag`).  (`D_x` is the
group of signs of Thesis Prop 12.3.1 in the `A_G(F)`-equivariant setting; its subgroup `C_x` of
classes meeting `H` is `pmQuot x`.) -/
theorem natCard_quot_centralizerModAG_diag_le_four (x : ↥(GSpin d.QW)) :
    Nat.card (↥(d.centralizerModAG (d.diag x)) ⧸
      (Subgroup.centralizer {d.diag x}).subgroupOf (d.centralizerModAG (d.diag x))) ≤ 4 := by
  classical
  set Z := d.centralizerModAG (d.diag x)
  set s := d.diag x
  set T : Finset ↥d.G := (({1, -1} : Finset Fˣ) ×ˢ ({1, -1} : Finset Fˣ)).image
    (fun ε => d.scalarPair ε.1 ε.2 * s) with hT
  have hT4 : T.card ≤ 4 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h2 : ({1, -1} : Finset Fˣ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    exact (Nat.mul_le_mul h2 h2).trans (by norm_num)
  have hmem : ∀ g : ↥Z, (g : ↥d.G) * s * (g : ↥d.G)⁻¹ ∈ (T : Set ↥d.G) := by
    intro g
    obtain ⟨ε₁, ε₂, h1, h2, h⟩ := d.exists_sign_of_mem_centralizerModAG_diag g.property
    rw [h, Finset.mem_coe, hT, Finset.mem_image]
    refine ⟨(ε₁, ε₂), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · rcases h1 with rfl | rfl <;> simp
    · rcases h2 with rfl | rfl <;> simp
  have hconj : ∀ a b : ↥Z, a⁻¹ * b ∈ (Subgroup.centralizer {s}).subgroupOf Z ↔
      (a : ↥d.G) * s * (a : ↥d.G)⁻¹ = (b : ↥d.G) * s * (b : ↥d.G)⁻¹ := by
    intro a b
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    constructor
    · intro h
      calc (a : ↥d.G) * s * (a : ↥d.G)⁻¹ =
          (a : ↥d.G) * (s * ((a : ↥d.G)⁻¹ * b)) * (b : ↥d.G)⁻¹ := by group
        _ = (a : ↥d.G) * (((a : ↥d.G)⁻¹ * b) * s) * (b : ↥d.G)⁻¹ := by rw [h.eq]
        _ = _ := by group
    · intro h
      have e : s * ((a : ↥d.G)⁻¹ * b) = ((a : ↥d.G)⁻¹ * b) * s :=
        calc s * ((a : ↥d.G)⁻¹ * b) =
            (a : ↥d.G)⁻¹ * ((a : ↥d.G) * s * (a : ↥d.G)⁻¹) * b := by group
          _ = (a : ↥d.G)⁻¹ * ((b : ↥d.G) * s * (b : ↥d.G)⁻¹) * b := by rw [h]
          _ = _ := by group
      exact e.symm
  let f : ↥Z ⧸ (Subgroup.centralizer {s}).subgroupOf Z → ↥(T : Set ↥d.G) :=
    Quotient.lift (fun g : ↥Z => (⟨(g : ↥d.G) * s * (g : ↥d.G)⁻¹, hmem g⟩ : ↥(T : Set ↥d.G)))
      (fun a b hab => Subtype.ext ((hconj a b).mp (QuotientGroup.leftRel_apply.mp hab)))
  have hf : Function.Injective f := by
    intro p q hpq
    induction p using Quotient.inductionOn with | h a => ?_
    induction q using Quotient.inductionOn with | h b => ?_
    exact Quotient.sound (QuotientGroup.leftRel_apply.mpr
      ((hconj a b).mpr (congrArg Subtype.val hpq)))
  calc Nat.card _ ≤ Nat.card ↥(T : Set ↥d.G) := Nat.card_le_card_of_injective f hf
    _ = T.card := by simp
    _ ≤ 4 := hT4

set_option linter.unusedVariables false in
/-- **`D_x = Z̃_G(diag x)/G_x` has at most four elements** (stated with no hyperbolic planes; the
hypotheses are not needed, `natCard_quot_centralizerModAG_diag_le_four`). -/
theorem natCard_quot_centralizer_diag_le_four (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) (x : ↥(GSpin d.QW)) :
    Nat.card (↥(d.centralizerModAG (d.diag x)) ⧸
      (Subgroup.centralizer {d.diag x}).subgroupOf (d.centralizerModAG (d.diag x))) ≤ 4 :=
  d.natCard_quot_centralizerModAG_diag_le_four x

end DiagQuot

section GoodDiag

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F)

/-- **`G`-good neighbourhoods of `diag x`** (Thesis Prop 12.3.1, "some `G`-good open neighborhood
`Ω_x ⊆ G_x(F)` of `x`", which "we may take as small as we want" and "relatively compact modulo
conjugation"; Beuzart-Plessis, Astérisque 418, §3.2, (3.2.3)–(3.2.4), p. 63, and Prop 11.6.1).
For `x ∈ GSpin(W)(F)` semisimple, `s = diag x` and any neighbourhood `N` of `s`, there is
`Ω_x ⊆ Z_G(s)(F)` such that

* `Ω_x` is a `G`-good domain at `s` (`IsGoodDomain`: open, closed, `Z_G(s)(F)`-invariant,
  `η_s^G ≠ 0`, and `g y g⁻¹ ∈ Ω_x` for some `y ∈ Ω_x` only if `g ∈ Z_G(s)(F)`), and `s ∈ Ω_x`;
* `Ω_x` is compact modulo `Z_G(s)(F)`-conjugation, by a compact `K ⊆ Ω_x`;
* every point of `Ω_x` is `Z_G(s)(F)`-conjugate into `N` (smallness);
* rigidity modulo the centre: `g y g⁻¹ = a z` with `y, z ∈ Ω_x` and `a ∈ A_G(F)` forces
  `g ∈ Z̃_G(s)` (`centralizerModAG`): the rigidity of `A_G(F) Ω_x`;
* `Ω = Ω_x^{G(F)}` is open and closed in `G(F)`.

`Ω_x = s · exp(ω)` is the domain of `exists_domain_conj_small` with `M` the intersection of `N`
and the neighbourhoods of `s` on which rigidity (`exists_nhds_commute_of_mul_eq_mul` in
`C(W) × C(V)`), rigidity modulo `A_G(F)` (`exists_nhds_conj_diag_eq_AG_mul`) and
`η ≠ 0` (`exists_isOpen_descentJac_ne_zero`) hold; each property passes from `M` to `Ω_x` by
`Z_G(s)(F)`-conjugation. -/
theorem exists_isGoodDomain_diag_modAG {x : ↥(GSpin d.QW)}
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {N : Set ↥d.G} (hN : N ∈ 𝓝 (d.diag x)) :
    ∃ Ωx : Set ↥d.G, IsGoodDomain d.G d.lie (d.diag x) Ωx ∧ d.diag x ∈ Ωx ∧
      (∃ K ⊆ Ωx, IsCompact K ∧
        ∀ y ∈ Ωx, ∃ g : ↥d.G, g * d.diag x = d.diag x * g ∧ ∃ k ∈ K, y = g * k * g⁻¹) ∧
      (∀ y ∈ Ωx, ∃ g : ↥d.G, g * d.diag x = d.diag x * g ∧ g * y * g⁻¹ ∈ N) ∧
      (∀ g : ↥d.G, ∀ a ∈ d.AG, ∀ y ∈ Ωx, ∀ z ∈ Ωx, g * y * g⁻¹ = a * z →
        g ∈ d.centralizerModAG (d.diag x)) ∧
      IsOpen {g : ↥d.G | ∃ h y, y ∈ Ωx ∧ g = h * y * h⁻¹} ∧
      IsClosed {g : ↥d.G | ∃ h y, y ∈ Ωx ∧ g = h * y * h⁻¹} := by
  classical
  set s : ↥d.G := d.diag x with hsdef
  have hs : IsSS F ((s : d.ambientˣ) : d.ambient) := isSS_diag_of_isSS d hss
  set ι : ↥d.G →* d.ambient := (Units.coeHom d.ambient).comp d.G.subtype with hι
  have hιc : Continuous ι := Units.continuous_val.comp continuous_subtypeVal
  have hιinj : ∀ a b : ↥d.G, ι a = ι b → a = b := fun a b h => Subtype.ext (Units.ext h)
  obtain ⟨U₁, hU₁, hrig⟩ := exists_nhds_commute_of_mul_eq_mul (𝕜 := F) hs
  obtain ⟨S, hSo, hsS, hSconj, hSjac⟩ := exists_isOpen_descentJac_ne_zero d.lie hs
  obtain ⟨U₂, hU₂, hpm⟩ := d.exists_nhds_conj_diag_eq_AG_mul hss
  set M : Set ↥d.G := ι ⁻¹' (U₁ ∩ S) ∩ U₂ ∩ N with hM
  have hMn : M ∈ 𝓝 s :=
    inter_mem (inter_mem (hιc.continuousAt.preimage_mem_nhds
      (inter_mem hU₁ (hSo.mem_nhds hsS))) hU₂) hN
  obtain ⟨Ω₁, hsΩ, hcomm, hop, hcl, hinv, hK, hsmall, hGo, hGc⟩ :=
    d.exists_domain_conj_small s hs hMn
  -- conjugates of elements commuting with `s` by elements commuting with `s`
  have hcc : ∀ a b : ↥d.G, Commute a s → Commute b s → Commute (a * b * a⁻¹) s :=
    fun a b ha hb => (ha.mul_left hb).mul_left ha.inv_left
  -- the reduction: `g` with `g y g⁻¹ = c z` becomes `g' = h₂ g h₁⁻¹` with `g' y' g'⁻¹ = c z'`
  have hred : ∀ (g y z : ↥d.G) (c : ↥d.G), y ∈ Ω₁ → z ∈ Ω₁ → c ∈ Subgroup.center ↥d.G →
      g * y * g⁻¹ = c * z →
      ∃ (h₁ h₂ y' z' : ↥d.G), Commute h₁ s ∧ Commute h₂ s ∧ y' ∈ M ∧ z' ∈ M ∧
        Commute y' s ∧ Commute z' s ∧
        (h₂ * g * h₁⁻¹) * y' * (h₂ * g * h₁⁻¹)⁻¹ = c * z' := by
    intro g y z c hy hz hc h
    obtain ⟨h₁, hh₁, hy₁⟩ := hsmall y hy
    obtain ⟨h₂, hh₂, hz₂⟩ := hsmall z hz
    refine ⟨h₁, h₂, h₁ * y * h₁⁻¹, h₂ * z * h₂⁻¹, hh₁, hh₂, hy₁, hz₂,
      hcc _ _ hh₁ (hcomm y hy), hcc _ _ hh₂ (hcomm z hz), ?_⟩
    have hc' : c * h₂ = h₂ * c := Subgroup.mem_center_iff.mp hc h₂ |>.symm
    calc (h₂ * g * h₁⁻¹) * (h₁ * y * h₁⁻¹) * (h₂ * g * h₁⁻¹)⁻¹ = h₂ * (g * y * g⁻¹) * h₂⁻¹ := by
          group
      _ = (h₂ * c) * z * h₂⁻¹ := by rw [h]; group
      _ = c * (h₂ * z * h₂⁻¹) := by rw [← hc']; group
  have hgood : IsGoodDomain d.G d.lie s Ω₁ := by
    refine ⟨hcomm, hop, hcl, hinv, ?_, ?_⟩
    · intro y hy
      obtain ⟨h, hh, hyM⟩ := hsmall y hy
      have hyS : ι y ∈ S := by
        have e : ι y = ι h⁻¹ * ι (h * y * h⁻¹) * ι h := by
          rw [← map_mul, ← map_mul]; congr 1; group
        rw [e]
        refine hSconj _ hyM.1.1.2 _ _ ?_ ?_ ((Commute.inv_left hh).map ι)
        · rw [← map_mul, mul_inv_cancel, map_one]
        · rw [← map_mul, inv_mul_cancel, map_one]
      exact hSjac (y : d.ambientˣ) hyS ((show Commute y s from hcomm y hy).map ι)
        (fun X hX => ⟨conj_mem_gspin d.QW (d.fst y) hX.1, conj_mem_gspin d.QV (d.snd y) hX.2⟩)
    · intro g y hy hgy
      have h1 : (1 : ↥d.G) ∈ Subgroup.center ↥d.G := Subgroup.one_mem _
      obtain ⟨h₁, h₂, y', z', hh₁, hh₂, hy', hz', hy's, hz's, heq⟩ :=
        hred g y _ 1 hy hgy h1 (one_mul _).symm
      rw [one_mul] at heq
      have hg'A : Commute (ι (h₂ * g * h₁⁻¹)) (ι s) := by
        refine hrig (ι y') hy'.1.1.1 (ι z') hz'.1.1.1 (hy's.map ι) (hz's.map ι) _ ?_
        rw [← map_mul, ← map_mul, ← heq, inv_mul_cancel_right]
      have hg' : Commute (h₂ * g * h₁⁻¹) s := hιinj _ _ (by rw [map_mul, map_mul]; exact hg'A.eq)
      have hg : g = h₂⁻¹ * (h₂ * g * h₁⁻¹) * h₁ := by group
      rw [hg]
      exact ((hh₂.inv_left.mul_left hg').mul_left hh₁).eq
  refine ⟨Ω₁, hgood, hsΩ, hK, fun y hy => ?_, ?_, hGo, hGc⟩
  · obtain ⟨g, hg, hgy⟩ := hsmall y hy
    exact ⟨g, hg, hgy.2⟩
  · intro g a₀ ha₀ y hy z hz h
    have hc : a₀ ∈ Subgroup.center ↥d.G := d.AG_le_center ha₀
    obtain ⟨h₁, h₂, y', z', hh₁, hh₂, hy', hz', hy's, hz's, heq⟩ := hred g y z _ hy hz hc h
    obtain ⟨ε₁, ε₂, -, -, hε⟩ := hpm y' hy'.1.2 z' hz'.1.2 hy's.eq hz's.eq _ a₀ ha₀ heq
    set a := d.scalarPair ε₁ ε₂
    have ha : a ∈ Subgroup.center ↥d.G := d.AG_le_center (d.scalarPair_mem_AG ε₁ ε₂)
    have hh₁' : h₁ * s * h₁⁻¹ = s := by rw [hh₁.eq, mul_inv_cancel_right]
    have hh₂' : h₂⁻¹ * s * h₂ = s := by
      rw [hh₂.inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]
    refine (d.mem_centralizerModAG_iff).mpr ⟨a, d.scalarPair_mem_AG ε₁ ε₂, ?_⟩
    have hg : g = h₂⁻¹ * (h₂ * g * h₁⁻¹) * h₁ := by group
    calc g * s * g⁻¹ = h₂⁻¹ * ((h₂ * g * h₁⁻¹) * (h₁ * s * h₁⁻¹) * (h₂ * g * h₁⁻¹)⁻¹) * h₂ := by
          conv_lhs => rw [hg]
          group
      _ = h₂⁻¹ * (a * s) * h₂ := by rw [hh₁', hε]
      _ = (h₂⁻¹ * a) * s * h₂ := by group
      _ = (a * h₂⁻¹) * s * h₂ := by
          rw [show h₂⁻¹ * a = a * h₂⁻¹ from (Subgroup.mem_center_iff.mp ha h₂⁻¹)]
      _ = a * (h₂⁻¹ * s * h₂) := by group
      _ = a * s := by rw [hh₂']

/-- **`G`-good neighbourhoods of `diag x`**, with rigidity stated modulo scalar pairs: the case
`a = (c₁, c₂)` of `exists_isGoodDomain_diag_modAG`. -/
theorem exists_isGoodDomain_diag {x : ↥(GSpin d.QW)}
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {N : Set ↥d.G} (hN : N ∈ 𝓝 (d.diag x)) :
    ∃ Ωx : Set ↥d.G, IsGoodDomain d.G d.lie (d.diag x) Ωx ∧ d.diag x ∈ Ωx ∧
      (∃ K ⊆ Ωx, IsCompact K ∧
        ∀ y ∈ Ωx, ∃ g : ↥d.G, g * d.diag x = d.diag x * g ∧ ∃ k ∈ K, y = g * k * g⁻¹) ∧
      (∀ y ∈ Ωx, ∃ g : ↥d.G, g * d.diag x = d.diag x * g ∧ g * y * g⁻¹ ∈ N) ∧
      (∀ (g : ↥d.G) (c₁ c₂ : Fˣ), ∀ y ∈ Ωx, ∀ z ∈ Ωx, g * y * g⁻¹ = d.scalarPair c₁ c₂ * z →
        g ∈ d.centralizerModAG (d.diag x)) ∧
      IsOpen {g : ↥d.G | ∃ h y, y ∈ Ωx ∧ g = h * y * h⁻¹} ∧
      IsClosed {g : ↥d.G | ∃ h y, y ∈ Ωx ∧ g = h * y * h⁻¹} := by
  obtain ⟨Ωx, h1, h2, h3, h4, h5, h6, h7⟩ := d.exists_isGoodDomain_diag_modAG hss hN
  exact ⟨Ωx, h1, h2, h3, h4, fun g c₁ c₂ => h5 g _ (d.scalarPair_mem_AG c₁ c₂), h6, h7⟩

end GoodDiag

end GGPData

end GSpinGGP
