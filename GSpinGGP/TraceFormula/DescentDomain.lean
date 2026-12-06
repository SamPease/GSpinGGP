/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.FixMulTorus
import GSpinGGP.TraceFormula.TorusDescent
import GSpinGGP.TraceFormula.InvariantSets
import GSpinGGP.Literature.Waldspurger
import GSpinGGP.Foundations.ExpHaar
import GSpinGGP.Foundations.GSpinExp

/-!
# A descent domain near a semisimple element of `GSpin(W)`

Ingredients for the semisimple descent of Thesis Prop 12.1.1(i) (BP Astérisque 418, Prop 11.2.1,
§11.1–11.2, pp. 233–243, with the `G`-good neighbourhoods of BP §3.2, pp. 61–62).

* `exists_nhds_fixedSub_eq`: `W'_u = W'_x` for `u ∈ T_x` near `x`.
* `isGammaElt_of_isGammaElt_fixMap_mul`, `isGammaElt_of_conj_fixMap_mul`: if `μ(y') u` (or a
  conjugate of it modulo scalars) is in `Γ(G,H)`, with `u ∈ T_x`, `W'_u = W'_x` and
  `Z(μ(y') u) ⊆ Z(x)`, then `u` is in `Γ(G,H)`.
* `exists_isClosed_centralizerDomain`: for `W` not a hyperbolic plane, a closed set `U ∋ x`, open in
  `Z(x)`, stable under the scalars and under conjugation by every `g` with `g x g⁻¹ = ± x`, whose
  points are `Z(x)`-conjugate, modulo scalars, to points of a given neighbourhood of `x` in `Z(x)`
  (from the good neighbourhoods of Waldspurger 2010, §3.1, `waldspurger_goodNbhd`).
* `inv_conj_eq_mul_of_conj_eq_mul`, `commute_inv_mul_of_conj_eq_mul`,
  `commute_inv_conj_of_conj_eq_mul`: group identities for `n x n⁻¹ = x s`, `s` a central involution.
-/

noncomputable section

open Filter Topology Module CliffordAlgebra
open scoped Pointwise

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F)

/-- **`W'_u = W'_x` for `u ∈ T_x` near `x`** (`x` semisimple).  For `u ∈ T_x`, `P(u) − 1` kills
`W'_x` and preserves `W''_x`; its restriction to `W''_x` depends continuously on `u` and is
invertible at `x`, hence near `x`, and then `ker(P(u) − 1) = W'_x`. -/
theorem exists_nhds_fixedSub_eq {x : ↥(GSpin d.QW)}
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW)) :
    ∃ U ∈ 𝓝 x, ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x := by
  set P : ↥(GSpin d.QW) → Module.End F (Fin d.m → F) :=
    fun g => (specP d.QW g : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) with hPdef
  set M := movedSub x with hM
  have hdisj : fixedSub x ⊓ M = ⊥ := fixedSub_inf_movedSub_of_isSS x hss
  have hcompl : IsCompl (fixedSub x) M := isCompl_fixedSub_movedSub x hdisj
  set π : (Fin d.m → F) →ₗ[F] M := M.projectionOnto (fixedSub x) hcompl.symm
  have hπ : ∀ w : M, π w = w := Submodule.projectionOnto_apply_left hcompl.symm
  set δ : ↥(GSpin d.QW) → F := fun u => LinearMap.det (π ∘ₗ (P u - 1) ∘ₗ M.subtype)
    with hδdef
  have hδc : Continuous δ :=
    (continuous_det_comp_comp_subtype M π).comp
      ((continuous_specP_toEnd continuous_id).sub continuous_const)
  have hmaps : ∀ u ∈ d.torusOf x, ∀ v ∈ M, (P u - 1) v ∈ M := fun u hu v hv => by
    have := d.movedSub_le_of_mem_torusOf hss hu ⟨v, rfl⟩
    exact this
  have hδ : ∀ (u) (hu : u ∈ d.torusOf x), δ u = LinearMap.det ((P u - 1).restrict (hmaps u hu)) :=
    fun u hu => by rw [hδdef]; exact congrArg _ (comp_comp_subtype_eq_restrict hπ _)
  have hx0 : δ x ≠ 0 := by
    rw [hδ x (d.self_mem_torusOf x), Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
      eq_bot_iff]
    intro w hw
    have hw' : (P x - 1) (w : Fin d.m → F) = 0 := congrArg Subtype.val hw
    have : (w : Fin d.m → F) ∈ fixedSub x ⊓ M := ⟨hw', w.property⟩
    rw [hdisj, Submodule.mem_bot] at this
    exact (Submodule.mem_bot F).mpr (Subtype.ext this)
  refine ⟨_, hδc.continuousAt.eventually_ne hx0, fun u hu0 hu => ?_⟩
  have hu0' : δ u ≠ 0 := hu0
  rw [hδ u hu] at hu0'
  have hinj : Function.Injective ((P u - 1).restrict (hmaps u hu)) := by
    rw [← LinearMap.ker_eq_bot, ← not_not (a := _ = ⊥), ← Ne,
      ← LinearMap.det_eq_zero_iff_ker_ne_bot]
    exact hu0'
  have hfix : ∀ a ∈ fixedSub x, (P u - 1) a = 0 := fun a ha => by
    have : specP d.QW u a = a := hu.2 a ha
    simp [hPdef, this]
  refine le_antisymm (fun v hv => ?_) (fun a ha => ?_)
  · have hv0 : (P u - 1) v = 0 := by
      have : specP d.QW u v = v := by simpa [fixedSub, sub_eq_zero] using hv
      simp [hPdef, this]
    have hvs : v ∈ fixedSub x ⊔ M := hcompl.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, m, hm, rfl⟩ := Submodule.mem_sup.mp hvs
    have hm0 : (P u - 1) m = 0 := by
      rw [map_add, hfix a ha, zero_add] at hv0; exact hv0
    have : (⟨m, hm⟩ : M) = 0 := hinj (by
      apply Subtype.ext
      simp only [LinearMap.restrict_apply, map_zero, Submodule.coe_zero]
      exact hm0)
    have hm' : m = 0 := congrArg Subtype.val this
    rw [hm', add_zero]; exact ha
  · have : specP d.QW u a = a := hu.2 a ha
    simpa [fixedSub, sub_eq_zero] using this

variable {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

set_option quotPrecheck false in
local notation "μ" => GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg

/-- **`u ∈ Γ(G,H)` if `μ(y') u ∈ Γ(G,H)`**, for `u ∈ T_x` with `W'_u = W'_x` and
`Z(μ(y') u) ⊆ Z(x)` (cf. BP Astérisque 418, Lemma 11.1.1, p. 235).  `T_u ⊆ T_{μ(y') u}`: an
element of `T_u` fixes `W'_x`, so commutes with `μ(y')`, and fixes
`W'_{μ(y') u} = μ(W'_{y'}) ⊆ W'_x`.  Hence `u` is semisimple (`isSS_of_mem_torusOf`) and `T_u` is
commutative; then `T_{μ(y') u} = μ(T'_{y'}) · T_u` (`torusOf_fixMap_mul_gen`), and
`T'_{y'}/A' × T_u/A → T_{μ(y') u}/A` is a continuous bijective homomorphism from a σ-compact group
onto a compact one, hence a homeomorphism, so `T_u/A` is compact. -/
theorem isGammaElt_of_isGammaElt_fixMap_mul
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (y' : ↥(GSpin (d.restrictFix x hx).QW)) {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x)
    (hcent : ∀ g : ↥(GSpin d.QW), g * (μ y' * u) = (μ y' * u) * g → g * x = x * g)
    (hΓ : d.IsGammaElt (μ y' * u)) : d.IsGammaElt u := by
  have hTut : d.torusOf u ≤ d.torusOf (μ y' * u) := by
    intro s hs
    have hsfix : ∀ v ∈ fixedSub x, specP d.QW s v = v := fun v hv => hs.2 v (hfu ▸ hv)
    have hsμ : Commute s (μ y') :=
      GSpin.commute_map_of_specP_eq _ _ (fun w => hsfix _ (d.fixIsoW_mem x w)) y'
    have hsu : Commute s u := Subgroup.mem_centralizer_singleton_iff.mp hs.1
    refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr (hsμ.mul_right hsu), fun v hv => ?_⟩
    obtain ⟨w, -, rfl⟩ := d.exists_eq_fixIsoW_of_mem_fixedSub_fixMap_mul hx y' hu hfu hv
    exact hsfix _ (d.fixIsoW_mem x w)
  have hus : IsSS F (((u : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) :=
    isSS_of_mem_torusOf d hΓ (hTut (d.self_mem_torusOf u))
  have hTuc : ∀ a ∈ d.torusOf u, ∀ b ∈ d.torusOf u, Commute a b := fun a ha b hb =>
    hΓ.2.1 a (hTut ha) b (hTut hb)
  refine ⟨hus, hTuc, ?_⟩
  have hT := d.torusOf_fixMap_mul_gen hx hss y' hu hfu hus hTuc hcent
  have hTu : d.torusOf u ≤ d.torusOf x := by
    intro t ht
    have hxu : x ∈ d.torusOf u := ⟨Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_centralizer_singleton_iff.mp hu.1).symm, fun v hv => by
        rw [hfu] at hv; exact (_root_.GSpinGGP.mem_fixedSub_iff x v).mp hv⟩
    refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr (hTuc t ht x hxu).symm.eq.symm, ?_⟩
    rw [← hfu]
    exact ht.2
  obtain ⟨Φ, hc, hbij, -⟩ :=
    d.exists_torusQuotHom_fixMap_sup hx ((d.restrictFix x hx).torusOf y') hTu
  have : CompactSpace
      (d.TorusQuot (((d.restrictFix x hx).torusOf y').map μ ⊔ d.torusOf u)) := by
    rw [← hT]; exact hΓ.2.2
  have := d.t2Space_torusQuot (((d.restrictFix x hx).torusOf y').map μ ⊔ d.torusOf u)
  have : SigmaCompactSpace ↥((d.restrictFix x hx).torusOf y') :=
    sigmaCompactSpace_torusOf (d := d.restrictFix x hx) y'
  have : SigmaCompactSpace ↥(d.torusOf u) := sigmaCompactSpace_torusOf u
  have : SigmaCompactSpace ((d.restrictFix x hx).TorusQuot ((d.restrictFix x hx).torusOf y')) :=
    isSigmaCompact_univ_iff.mp (by
      rw [← Set.range_eq_univ.mpr (QuotientGroup.mk_surjective
        (s := (d.restrictFix x hx).scalarsIn ((d.restrictFix x hx).torusOf y')))]
      exact isSigmaCompact_range QuotientGroup.continuous_mk)
  have : SigmaCompactSpace (d.TorusQuot (d.torusOf u)) :=
    isSigmaCompact_univ_iff.mp (by
      rw [← Set.range_eq_univ.mpr (QuotientGroup.mk_surjective (s := d.scalarsIn (d.torusOf u)))]
      exact isSigmaCompact_range QuotientGroup.continuous_mk)
  have hopen : IsOpenMap Φ := Φ.isOpenMap_of_sigmaCompact hbij.2 hc
  let h := (Equiv.ofBijective Φ hbij).toHomeomorphOfContinuousOpen hc hopen
  have := h.symm.compactSpace
  exact Function.Surjective.compactSpace _root_.continuous_snd
    (Prod.snd_surjective (α := (d.restrictFix x hx).TorusQuot ((d.restrictFix x hx).torusOf y')))

/-- **`u ∈ Γ(G,H)` if a conjugate of `μ(y') u` modulo scalars is in `Γ(G,H)`**: the form of
`isGammaElt_of_isGammaElt_fixMap_mul` used for class sums. -/
theorem isGammaElt_of_conj_fixMap_mul
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (y' : ↥(GSpin (d.restrictFix x hx).QW)) {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x)
    (hcent : ∀ g : ↥(GSpin d.QW), g * (μ y' * u) = (μ y' * u) * g → g * x = x * g)
    {t : ↥(GSpin d.QW)} (ht : d.IsGammaElt t) (g : ↥(GSpin d.QW)) (c : Fˣ)
    (hgt : g * t * g⁻¹ = μ y' * u * scalarGSpin d.QW c) : d.IsGammaElt u := by
  refine d.isGammaElt_of_isGammaElt_fixMap_mul hx hss y' hu hfu hcent ?_
  have h1 := d.isGammaElt_conj ht g
  rw [hgt, ← (scalarGSpin_commute d.QW c _).eq] at h1
  exact (isGammaElt_scalar_mul_iff d c _).mp h1

/-! ### A closed domain in the centralizer, stable under `N^±(x)` -/

section SignConj

variable {G : Type*} [Group G] {s x : G}

/-- If `n x n⁻¹ = x s` with `s` central of order dividing `2`, then `n⁻¹ x n = x s`. -/
theorem inv_conj_eq_mul_of_conj_eq_mul (hs : ∀ g, s * g = g * s) (hs2 : s * s = 1) {n : G}
    (h : n * x * n⁻¹ = x * s) : n⁻¹ * x * n = x * s := by
  have h1 : n⁻¹ * x * n * s = x := by
    calc n⁻¹ * x * n * s = n⁻¹ * x * (s * n) := by rw [hs n]; group
      _ = n⁻¹ * (x * s) * n := by group
      _ = n⁻¹ * (n * x * n⁻¹) * n := by rw [h]
      _ = x := by group
  calc n⁻¹ * x * n = n⁻¹ * x * n * (s * s) := by rw [hs2, mul_one]
    _ = (n⁻¹ * x * n * s) * s := by group
    _ = x * s := by rw [h1]

/-- Two elements conjugating `x` to `x s` differ by an element commuting with `x`. -/
theorem commute_inv_mul_of_conj_eq_mul (hs : ∀ g, s * g = g * s) (hs2 : s * s = 1) {n m : G}
    (hn : n * x * n⁻¹ = x * s) (hm : m * x * m⁻¹ = x * s) :
    n⁻¹ * m * x = x * (n⁻¹ * m) := by
  have hn' := inv_conj_eq_mul_of_conj_eq_mul hs hs2 hn
  have hsgs : ∀ g, s * g * s = g := fun g => by rw [hs g, mul_assoc, hs2, mul_one]
  calc n⁻¹ * m * x = n⁻¹ * (m * x * m⁻¹) * m := by group
    _ = n⁻¹ * (x * s) * m := by rw [hm]
    _ = (n⁻¹ * x * n) * (n⁻¹ * s * m) := by group
    _ = (x * s) * (n⁻¹ * s * m) := by rw [hn']
    _ = x * ((s * n⁻¹ * s) * m) := by group
    _ = x * (n⁻¹ * m) := by rw [hsgs]

/-- Conjugating an element of the centralizer of `x` by an `n` with `n x n⁻¹ = x s` stays in the
centralizer. -/
theorem commute_inv_conj_of_conj_eq_mul (hs : ∀ g, s * g = g * s) (hs2 : s * s = 1) {n g : G}
    (hn : n * x * n⁻¹ = x * s) (hg : g * x = x * g) :
    n⁻¹ * g * n * x = x * (n⁻¹ * g * n) := by
  have hn' := inv_conj_eq_mul_of_conj_eq_mul hs hs2 hn
  have hsgs : ∀ g, s * g * s = g := fun g => by rw [hs g, mul_assoc, hs2, mul_one]
  calc n⁻¹ * g * n * x = n⁻¹ * g * (n * x * n⁻¹) * n := by group
    _ = n⁻¹ * g * (x * s) * n := by rw [hn]
    _ = n⁻¹ * (g * x) * s * n := by group
    _ = n⁻¹ * (x * g) * s * n := by rw [hg]
    _ = (n⁻¹ * x * n) * (n⁻¹ * g * s * n) := by group
    _ = (x * s) * (n⁻¹ * g * s * n) := by rw [hn']
    _ = x * (s * (n⁻¹ * g) * s * n) := by group
    _ = x * (n⁻¹ * g * n) := by rw [hsgs]

end SignConj

/-- Conjugation by `Z_G(x)(F)` preserves `E = exp(ω)` when `ω` is `Z_G(x)(F)`-invariant and
`exp : ω ≃ E` is the exponential (equivariance of `exp`, `expA_conj_G`). -/
theorem conj_mem_of_expHomeo {x : ↥d.G} {ω : Set d.ambient} {E : Set ↥d.G} (e : ↥ω ≃ₜ ↥E)
    (he : ∀ X : ↥ω, ((((e X : ↥E) : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X : d.ambient))
    (hωinv : ∀ g : ↥d.G, g * x = x * g → ∀ X ∈ ω,
      ((g : d.ambientˣ) : d.ambient) * X * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈ ω)
    {g : ↥d.G} (hg : g * x = x * g) {z : ↥d.G} (hz : z ∈ E) : g * z * g⁻¹ ∈ E := by
  set X := e.symm ⟨z, hz⟩
  have hX := hωinv g hg X X.property
  convert (e ⟨_, hX⟩).property using 1
  apply Subtype.ext; apply Units.ext
  have h1 : (((z : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X : d.ambient) := by
    rw [← he X]; simp [X]
  rw [he, expA_conj_G, ← h1]
  simp

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- The set `U₀ = diag⁻¹(A_G · diag x · exp(ω))` behind `exists_isClosed_centralizerDomain`, for a
good neighbourhood `ω` of `0` in `𝔤_{diag x}` (`waldspurger_goodNbhd`) with `ω ⊆ ω₀^{Z(diag x)}`,
`ω₀` small: closed, containing `x`, stable under the scalars and under `Z(x)`, locally open in
`Z(x)`, and every point is `h k h⁻¹ c` with `h ∈ Z(x)`, `k ∈ N ∩ Z(x)`, `c ∈ F^×`. -/
theorem exists_isClosed_centralizerDomain_aux {x : ↥(GSpin d.QW)}
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hW : ¬ IsHypPlane d.QW) {N : Set ↥(GSpin d.QW)} (hN : N ∈ 𝓝 x) :
    ∃ U₀ : Set ↥(GSpin d.QW), x ∈ U₀ ∧ IsClosed U₀ ∧
      (∀ u ∈ U₀, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U₀) ∧
      (∀ g : ↥(GSpin d.QW), g * x = x * g → ∀ u ∈ U₀, g * u * g⁻¹ ∈ U₀) ∧
      (∀ u ∈ U₀, ∃ O : Set ↥(GSpin d.QW), IsOpen O ∧ u ∈ O ∧
        ∀ v ∈ O, v * x = x * v → v ∈ U₀) ∧
      ∀ u ∈ U₀, ∃ (h k : ↥(GSpin d.QW)) (c : Fˣ), h * x = x * h ∧ k ∈ N ∧ k * x = x * k ∧
        u = h * k * h⁻¹ * scalarGSpin d.QW c := by
  classical
  have := isTopologicalRing_of_moduleTopology F (CliffordAlgebra d.QW)
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have := t2Space_of_moduleTopology F d.ambient
  set dx : ↥d.G := d.diag x with hdx
  -- (1) a neighbourhood of `x` in `C(W)` whose preimage lies in `N`
  set ι : ↥(GSpin d.QW) → CliffordAlgebra d.QW :=
    fun g => ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) with hι
  have hemb : Topology.IsEmbedding ι :=
    (isEmbedding_units_val F (A := CliffordAlgebra d.QW)).comp Topology.IsEmbedding.subtypeVal
  obtain ⟨t, ht, htN⟩ := Filter.mem_comap.mp (hemb.nhds_eq_comap x ▸ hN)
  have hV₁ : (fun Y : CliffordAlgebra d.QW => ι x * expA F Y) ⁻¹' t ∈
      𝓝 (0 : CliffordAlgebra d.QW) := by
    have hc : ContinuousAt (fun Y : CliffordAlgebra d.QW => ι x * expA F Y) 0 :=
      continuousAt_const.mul (continuousAt_expA_at_zero (F := F))
    refine hc.preimage_mem_nhds ?_
    simpa [expA_zero_eq_one] using ht
  set ω₀ : Set d.ambient := (fun Y : d.ambient => Y.1) ⁻¹'
      ((fun Y : CliffordAlgebra d.QW => ι x * expA F Y) ⁻¹' t) ∩
    {Y | (expA F Y).1 = expA F Y.1 ∧ (expA F Y).2 = expA F Y.2} with hω₀
  have hω₀n : ω₀ ∈ 𝓝 (0 : d.ambient) :=
    inter_mem (_root_.continuous_fst.continuousAt.preimage_mem_nhds hV₁) (eventually_expA_ambient d)
  -- (2) the good neighbourhood at `diag x`
  obtain ⟨ω, E, Ω, hωlie, h0, -, hωc, hωinv, ⟨Γ, -, hΓ, hωΓ⟩, hEx, hEo, hEc, ⟨e, he⟩,
      -, -, -, -, -, hsmall⟩ := waldspurger_goodNbhd d dx (isSS_diag_of_isSS d hss) hω₀n
  have hEinv : ∀ g : ↥d.G, g * dx = dx * g → ∀ z ∈ E, g * z * g⁻¹ ∈ E :=
    fun g hg z hz => conj_mem_of_expHomeo d e he hωinv hg hz
  have h1E : (1 : ↥d.G) ∈ E := by
    have h := he ⟨0, h0⟩
    rw [show ((⟨0, h0⟩ : ↥ω) : d.ambient) = 0 from rfl, expA_zero_eq_one] at h
    have : ((e ⟨0, h0⟩ : ↥E) : ↥d.G) = 1 := Subtype.ext (Units.ext h)
    rw [← this]; exact (e ⟨0, h0⟩).property
  set Z : Set ↥d.G := {g | g * dx = dx * g} with hZ
  have hZc : IsClosed Z := isClosed_eq (continuous_id.mul continuous_const)
    (continuous_const.mul continuous_id)
  have hEcl : IsClosed E := by
    have := hZc.isClosedMap_subtypeVal _ hEc
    rwa [Subtype.image_preimage_coe, Set.inter_eq_right.mpr (fun z hz => hEx z hz)] at this
  obtain ⟨OE, hOEo, hOE⟩ := isOpen_induced_iff.mp hEo
  have hEO : ∀ z ∈ Z, z ∈ OE → z ∈ E := fun z hz hzO => by
    have : (⟨z, hz⟩ : ↥Z) ∈ (Subtype.val ⁻¹' OE : Set ↥Z) := hzO
    rw [hOE] at this; exact this
  have hOEE : ∀ z ∈ E, z ∈ OE := fun z hz => by
    have : (⟨z, hEx z hz⟩ : ↥Z) ∈ (Subtype.val ⁻¹' E : Set ↥Z) := hz
    rw [← hOE] at this; exact this
  -- (3) `Ω₁ = diag x · E`, closed and compact modulo conjugation
  set Ω₁ : Set ↥d.G := {g | dx⁻¹ * g ∈ E} with hΩ₁
  have hΩ₁c : IsClosed Ω₁ := hEcl.preimage (continuous_const.mul continuous_id)
  have hLc : IsClosed ((lieCentralizer d.lie ((dx : d.ambientˣ) : d.ambient) :
      LieSubalgebra F d.ambient) : Set d.ambient) :=
    Submodule.isClosed_of_finiteDimensional (LieSubalgebra.toSubmodule _)
  have hωcl : IsClosed ω := by
    have := hωc.trans hLc
    convert this using 1
    ext X
    constructor
    · intro hX; exact ⟨⟨X, hωlie hX⟩, hX, rfl⟩
    · rintro ⟨Y, hY, rfl⟩; exact hY
  have hK : IsCompact ((fun Y : ↥ω => dx * (e Y : ↥d.G)) '' {Y : ↥ω | (Y : d.ambient) ∈ Γ}) :=
    (hωcl.isClosedEmbedding_subtypeVal.isCompact_preimage hΓ).image
      (continuous_const.mul (continuous_subtypeVal.comp e.continuous))
  have hsub : ∀ g ∈ Ω₁, ∃ (y k : ↥d.G),
      k ∈ (fun Y : ↥ω => dx * (e Y : ↥d.G)) '' {Y : ↥ω | (Y : d.ambient) ∈ Γ} ∧
      g = y * k * y⁻¹ := by
    intro g hg
    set X := e.symm ⟨dx⁻¹ * g, hg⟩
    obtain ⟨h, hh, Y, hY, hXY⟩ := hωΓ X X.property
    have hhi : h⁻¹ * dx = dx * h⁻¹ := by
      calc h⁻¹ * dx = h⁻¹ * (dx * h) * h⁻¹ := by group
        _ = h⁻¹ * (h * dx) * h⁻¹ := by rw [hh]
        _ = dx * h⁻¹ := by group
    have hYω : Y ∈ ω := by
      convert hωinv h⁻¹ hhi X X.property using 1
      rw [hXY]; simp [mul_assoc]
    refine ⟨h, dx * (e ⟨Y, hYω⟩ : ↥d.G), ⟨⟨Y, hYω⟩, hY, rfl⟩, ?_⟩
    have h1 : (((dx⁻¹ * g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X : d.ambient) := by
      rw [← he X]; simp [X]
    have h2 : dx⁻¹ * g = h * (e ⟨Y, hYω⟩ : ↥d.G) * h⁻¹ := by
      apply Subtype.ext; apply Units.ext
      rw [h1, hXY, expA_conj_G, ← he ⟨Y, hYω⟩]
      simp
    calc g = dx * (dx⁻¹ * g) := by group
      _ = dx * (h * (e ⟨Y, hYω⟩ : ↥d.G) * h⁻¹) := by rw [h2]
      _ = (dx * h) * (e ⟨Y, hYω⟩ : ↥d.G) * h⁻¹ := by simp only [mul_assoc]
      _ = (h * dx) * (e ⟨Y, hYω⟩ : ↥d.G) * h⁻¹ := by rw [hh]
      _ = h * (dx * (e ⟨Y, hYω⟩ : ↥d.G)) * h⁻¹ := by simp only [mul_assoc]
  have hAGc : IsClosed ((d.AG : Set ↥d.G) * Ω₁) := d.isClosed_AG_mul_of_subset_conj hΩ₁c hK hsub
  -- (4) `U₀ = diag⁻¹(A_G · Ω₁)`
  set U₀ : Set ↥(GSpin d.QW) := d.diag ⁻¹' ((d.AG : Set ↥d.G) * Ω₁) with hU₀
  have hU₀c : IsClosed U₀ := hAGc.preimage (continuous_diag d)
  have hcent : ∀ a ∈ d.AG, ∀ g : ↥d.G, a * g = g * a := fun a ha g =>
    (Subgroup.mem_center_iff.mp (d.AG_le_center ha) g).symm
  have hdiagZ : ∀ g : ↥(GSpin d.QW), g * x = x * g → d.diag g * dx = dx * d.diag g :=
    fun g hg => by rw [hdx, ← map_mul, ← map_mul, hg]
  have hdsc : ∀ c : Fˣ, d.diag (scalarGSpin d.QW c) ∈ d.AG := fun c => by
    have : d.diag (scalarGSpin d.QW c) = d.scalarPair c c := by
      change d.pair (scalarGSpin d.QW c, d.incl (scalarGSpin d.QW c)) = _
      rw [incl_scalarGSpin]; rfl
    rw [this]; exact d.scalarPair_mem_AG c c
  have hU₀x : x ∈ U₀ := ⟨1, d.AG.one_mem, dx, by simp [hΩ₁, h1E], one_mul _⟩
  have hU₀sc : ∀ u ∈ U₀, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U₀ := by
    rintro u ⟨a, ha, w, hw, hu⟩ c
    have hu' : a * w = d.diag u := hu
    refine ⟨d.diag (scalarGSpin d.QW c) * a, d.AG.mul_mem (hdsc c) ha, w, hw, ?_⟩
    change d.diag (scalarGSpin d.QW c) * a * w = d.diag (u * scalarGSpin d.QW c)
    rw [map_mul, ← hu', mul_assoc]
    exact hcent _ (hdsc c) _
  have hU₀Z : ∀ g : ↥(GSpin d.QW), g * x = x * g → ∀ u ∈ U₀, g * u * g⁻¹ ∈ U₀ := by
    rintro g hg u ⟨a, ha, w, hw, hu⟩
    have hdg := hdiagZ g hg
    refine ⟨a, ha, d.diag g * w * (d.diag g)⁻¹, ?_, ?_⟩
    · change dx⁻¹ * (d.diag g * w * (d.diag g)⁻¹) ∈ E
      have h' : dx⁻¹ * d.diag g = d.diag g * dx⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hdg, mul_inv_cancel_right]
      have : dx⁻¹ * (d.diag g * w * (d.diag g)⁻¹) = d.diag g * (dx⁻¹ * w) * (d.diag g)⁻¹ := by
        calc dx⁻¹ * (d.diag g * w * (d.diag g)⁻¹) = (dx⁻¹ * d.diag g) * w * (d.diag g)⁻¹ := by
              simp only [mul_assoc]
          _ = (d.diag g * dx⁻¹) * w * (d.diag g)⁻¹ := by rw [h']
          _ = d.diag g * (dx⁻¹ * w) * (d.diag g)⁻¹ := by simp only [mul_assoc]
      rw [this]; exact hEinv _ hdg _ hw
    · rw [map_mul, map_mul, map_inv, ← hu]
      calc a * (d.diag g * w * (d.diag g)⁻¹) = (a * d.diag g) * w * (d.diag g)⁻¹ := by
            simp only [mul_assoc]
        _ = (d.diag g * a) * w * (d.diag g)⁻¹ := by rw [hcent a ha]
        _ = d.diag g * (a * w) * (d.diag g)⁻¹ := by simp only [mul_assoc]
  -- local openness of `U₀` inside `Z(x)`
  have hloc : ∀ u ∈ U₀, ∃ O : Set ↥(GSpin d.QW), IsOpen O ∧ u ∈ O ∧
      ∀ v ∈ O, v * x = x * v → v ∈ U₀ := by
    rintro u ⟨a, ha, w, hw, hu⟩
    refine ⟨(fun v => dx⁻¹ * (a⁻¹ * d.diag v)) ⁻¹' OE,
      hOEo.preimage (continuous_const.mul (continuous_const.mul (continuous_diag d))), ?_,
      fun v hv hvx => ?_⟩
    · change dx⁻¹ * (a⁻¹ * d.diag u) ∈ OE
      rw [← hu, inv_mul_cancel_left]; exact hOEE _ hw
    · have hdv := hdiagZ v hvx
      have hZv : dx⁻¹ * (a⁻¹ * d.diag v) ∈ Z := by
        change dx⁻¹ * (a⁻¹ * d.diag v) * dx = dx * (dx⁻¹ * (a⁻¹ * d.diag v))
        calc dx⁻¹ * (a⁻¹ * d.diag v) * dx = dx⁻¹ * (a⁻¹ * (d.diag v * dx)) := by group
          _ = dx⁻¹ * (a⁻¹ * (dx * d.diag v)) := by rw [hdv]
          _ = dx⁻¹ * ((a⁻¹ * dx) * d.diag v) := by group
          _ = dx⁻¹ * ((dx * a⁻¹) * d.diag v) := by rw [hcent _ (d.AG.inv_mem ha) dx]
          _ = dx * (dx⁻¹ * (a⁻¹ * d.diag v)) := by group
      exact ⟨a, ha, a⁻¹ * d.diag v, hEO _ hZv hv, by group⟩
  refine ⟨U₀, hU₀x, hU₀c, hU₀sc, hU₀Z, hloc, ?_⟩
  · rintro u ⟨a, ha, w, hw, hu⟩
    have hw' : dx⁻¹ * w ∈ E := hw
    set X := e.symm ⟨dx⁻¹ * w, hw'⟩
    obtain ⟨h, hh, Y, hY, hXY⟩ := hsmall X X.property
    have hhi : h⁻¹ * dx = dx * h⁻¹ := by
      calc h⁻¹ * dx = h⁻¹ * (dx * h) * h⁻¹ := by group
        _ = h⁻¹ * (h * dx) * h⁻¹ := by rw [hh]
        _ = dx * h⁻¹ := by group
    have hYω : Y ∈ ω := by
      convert hωinv h⁻¹ hhi X X.property using 1
      rw [hXY]; simp [mul_assoc]
    have hz0 : dx⁻¹ * w = h * (e ⟨Y, hYω⟩ : ↥d.G) * h⁻¹ := by
      apply Subtype.ext; apply Units.ext
      have h1 : (((dx⁻¹ * w : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X : d.ambient) := by
        rw [← he X]; simp [X]
      rw [h1, hXY, expA_conj_G, ← he ⟨Y, hYω⟩]
      simp
    obtain ⟨z, hzdef⟩ : ∃ z : ↥d.G, z = (e ⟨Y, hYω⟩ : ↥d.G) := ⟨_, rfl⟩
    have hz : dx⁻¹ * w = h * z * h⁻¹ := by rw [hzdef]; exact hz0
    have hzc : z * dx = dx * z := by rw [hzdef]; exact hEx _ (e ⟨Y, hYω⟩).property
    have hfd : ∀ g : ↥(GSpin d.QW), d.fst (d.diag g) = g := fun g => rfl
    have hh1 : d.fst h * x = x * d.fst h := by
      have := congrArg d.fst hh; rwa [map_mul, map_mul, hdx, hfd] at this
    have hz1 : d.fst z * x = x * d.fst z := by
      have := congrArg d.fst hzc; rwa [map_mul, map_mul, hdx, hfd] at this
    obtain ⟨⟨a₁, a₂⟩, ⟨ha₁, -⟩, rfl⟩ := ha
    have ha₁' : a₁ ∈ (scalarGSpin d.QW).range := by
      unfold splitCentralGSpin at ha₁; rwa [ite_eq_right_of_eq_false _ _ (eq_false hW)] at ha₁
    obtain ⟨c, rfl⟩ := ha₁'
    refine ⟨d.fst h, x * d.fst z, c, hh1, htN ?_, ?_, ?_⟩
    · change ι (x * d.fst z) ∈ t
      have hk : ι (x * d.fst z) = ι x * expA F Y.1 := by
        have h2 : ι (d.fst z) = (((z : ↥d.G) : d.ambientˣ) : d.ambient).1 := rfl
        simp only [hι, Subgroup.coe_mul, Units.val_mul] at h2 ⊢
        rw [h2, hzdef, he ⟨Y, hYω⟩]
        exact congrArg _ hY.2.1
      rw [hk]; exact hY.1
    · rw [mul_assoc, hz1, ← mul_assoc]
    · have hw2 : w = dx * (h * z * h⁻¹) := by rw [← hz]; group
      have hu1 : u = scalarGSpin d.QW c * (x * (d.fst h * d.fst z * (d.fst h)⁻¹)) := by
        have hu' : d.pair (scalarGSpin d.QW c, a₂) * w = d.diag u := hu
        have h3 : d.fst (d.pair (scalarGSpin d.QW c, a₂) * w) = u := by rw [hu']; rfl
        rw [map_mul, d.fst_pair, hw2, map_mul, map_mul, map_mul, map_inv] at h3
        exact h3.symm
      rw [hu1]
      calc scalarGSpin d.QW c * (x * (d.fst h * d.fst z * (d.fst h)⁻¹))
          = (x * (d.fst h * d.fst z * (d.fst h)⁻¹)) * scalarGSpin d.QW c :=
            (scalarGSpin_commute d.QW c (x * (d.fst h * d.fst z * (d.fst h)⁻¹))).eq
        _ = (x * d.fst h) * d.fst z * (d.fst h)⁻¹ * scalarGSpin d.QW c := by group
        _ = (d.fst h * x) * d.fst z * (d.fst h)⁻¹ * scalarGSpin d.QW c := by rw [hh1]
        _ = d.fst h * (x * d.fst z) * (d.fst h)⁻¹ * scalarGSpin d.QW c := by group


/-- **A closed domain in `F^× · Z(x)`, stable under `N^±(x)`** (`x` semisimple, `W` not a hyperbolic
plane): for every neighbourhood `N` of `x` there is a closed set `U ∋ x` of `GSpin(W)(F)`, open in
`Z(x)` (relative topology), stable under the scalars and under conjugation by every `g` with
`g x g⁻¹ = ± x`, each point of which is `h k h⁻¹ c` with `h ∈ Z(x)`, `k ∈ N ∩ Z(x)` and `c ∈ F^×`.

This is the `GSpin(W)`-part of BP Astérisque 418, §3.2, pp. 61–62 (a `G`-good open
neighbourhood `Ω_x` is completely `Z_G(x)(F)`-invariant), modulo scalars.  Construction: a good
neighbourhood `ω` of `0` in `𝔤_{diag x}` with `ω ⊆ ω₀^{Z(diag x)}`, `ω₀` small
(`waldspurger_goodNbhd`; `E = exp(ω)` is open and closed in `Z_G(diag x)(F)` and invariant under it,
`conj_mem_of_expHomeo`); `U₀ = diag⁻¹(A_G · diag x · E)`, closed as `A_G` times a closed set compact
modulo conjugation (`isClosed_AG_mul_of_subset_conj`); and `U = U₀ ∩ ⋂_n n U₀ n⁻¹` over the `n` with
`n x n⁻¹ = -x`.  The first component of `A_G` consists of scalars since `W` is not a hyperbolic
plane. -/
theorem exists_isClosed_centralizerDomain {x : ↥(GSpin d.QW)}
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hW : ¬ IsHypPlane d.QW) {N : Set ↥(GSpin d.QW)} (hN : N ∈ 𝓝 x) :
    ∃ U : Set ↥(GSpin d.QW), x ∈ U ∧ IsClosed U ∧
      IsOpen (Subtype.val ⁻¹' U : Set ↥(Subgroup.centralizer {x})) ∧
      (∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U) ∧
      (∀ g : ↥(GSpin d.QW), (g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)) →
        ∀ u ∈ U, g * u * g⁻¹ ∈ U) ∧
      ∀ u ∈ U, ∃ (h k : ↥(GSpin d.QW)) (c : Fˣ), h * x = x * h ∧ k ∈ N ∧ k * x = x * k ∧
        u = h * k * h⁻¹ * scalarGSpin d.QW c := by
  obtain ⟨U₀, hU₀x, hU₀c, hU₀sc, hU₀Z, hloc, hred⟩ :=
    d.exists_isClosed_centralizerDomain_aux hss hW hN
  -- (5) the sign `s = -1`
  set s : ↥(GSpin d.QW) := scalarGSpin d.QW (-1) with hs
  have hsc : ∀ g : ↥(GSpin d.QW), s * g = g * s := fun g => (scalarGSpin_commute d.QW (-1) g).eq
  have hs2 : s * s = 1 := by rw [hs, ← map_mul]; simp
  -- (6) `U = U₀ ∩ ⋂ₙ n U₀ n⁻¹`
  set U : Set ↥(GSpin d.QW) :=
    U₀ ∩ {u | ∀ n : ↥(GSpin d.QW), n * x * n⁻¹ = x * s → n⁻¹ * u * n ∈ U₀} with hUdef
  refine ⟨U, ⟨hU₀x, fun n hn => ?_⟩, ?_, ?_, ?_, ?_, fun u hu => hred u hu.1⟩
  · rw [inv_conj_eq_mul_of_conj_eq_mul hsc hs2 hn]; exact hU₀sc x hU₀x (-1)
  · refine hU₀c.inter ?_
    have : {u : ↥(GSpin d.QW) | ∀ n : ↥(GSpin d.QW), n * x * n⁻¹ = x * s → n⁻¹ * u * n ∈ U₀} =
        ⋂ n ∈ {n : ↥(GSpin d.QW) | n * x * n⁻¹ = x * s}, (fun u => n⁻¹ * u * n) ⁻¹' U₀ := by
      ext u; simp
    rw [this]
    exact isClosed_biInter fun n _ =>
      hU₀c.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  · rw [isOpen_iff_forall_mem_open]
    rintro ⟨v, hvZ⟩ ⟨hv₀, hvn⟩
    have hvx : v * x = x * v := Subgroup.mem_centralizer_singleton_iff.mp hvZ
    obtain ⟨O₁, hO₁o, hvO₁, hO₁⟩ := hloc v hv₀
    by_cases hn₀ : ∃ n₀ : ↥(GSpin d.QW), n₀ * x * n₀⁻¹ = x * s
    · obtain ⟨n₀, hn₀⟩ := hn₀
      obtain ⟨O₂, hO₂o, hvO₂, hO₂⟩ := hloc _ (hvn n₀ hn₀)
      refine ⟨{w | (w : ↥(GSpin d.QW)) ∈ O₁ ∧ n₀⁻¹ * (w : ↥(GSpin d.QW)) * n₀ ∈ O₂},
        fun w hw => ?_, ?_, ⟨hvO₁, hvO₂⟩⟩
      · have hwx : (w : ↥(GSpin d.QW)) * x = x * w :=
          Subgroup.mem_centralizer_singleton_iff.mp w.property
        have hw₂ : n₀⁻¹ * (w : ↥(GSpin d.QW)) * n₀ ∈ U₀ :=
          hO₂ _ hw.2 (commute_inv_conj_of_conj_eq_mul hsc hs2 hn₀ hwx)
        refine ⟨hO₁ _ hw.1 hwx, fun n hn => ?_⟩
        have := hU₀Z (n⁻¹ * n₀) (commute_inv_mul_of_conj_eq_mul hsc hs2 hn hn₀) _ hw₂
        convert this using 1; group
      · exact (hO₁o.preimage continuous_subtypeVal).inter
          (hO₂o.preimage (((continuous_const.mul continuous_id).mul continuous_const).comp
            continuous_subtypeVal))
    · refine ⟨{w | (w : ↥(GSpin d.QW)) ∈ O₁}, fun w hw => ⟨hO₁ _ hw
        (Subgroup.mem_centralizer_singleton_iff.mp w.property), fun n hn => (hn₀ ⟨n, hn⟩).elim⟩,
        hO₁o.preimage continuous_subtypeVal, hvO₁⟩
  · rintro u ⟨hu₀, hun⟩ c
    refine ⟨hU₀sc u hu₀ c, fun n hn => ?_⟩
    have := hU₀sc _ (hun n hn) c
    convert this using 1
    calc n⁻¹ * (u * scalarGSpin d.QW c) * n = n⁻¹ * u * (scalarGSpin d.QW c * n) := by group
      _ = n⁻¹ * u * (n * scalarGSpin d.QW c) := by rw [(scalarGSpin_commute d.QW c n).eq]
      _ = n⁻¹ * u * n * scalarGSpin d.QW c := by group
  · rintro g hg u ⟨hu₀, hun⟩
    rcases hg with hg | hg
    · have hgc : g * x = x * g := by
        calc g * x = g * x * g⁻¹ * g := by group
          _ = x * g := by rw [hg]
      refine ⟨hU₀Z g hgc u hu₀, fun n hn => ?_⟩
      have := hU₀Z (n⁻¹ * g * n) (commute_inv_conj_of_conj_eq_mul hsc hs2 hn hgc) _ (hun n hn)
      convert this using 1; group
    · refine ⟨?_, fun n hn => ?_⟩
      · have h' : g⁻¹ * x * g⁻¹⁻¹ = x * s := by
          rw [inv_inv]; exact inv_conj_eq_mul_of_conj_eq_mul hsc hs2 hg
        have := hun g⁻¹ h'
        rwa [inv_inv] at this
      · have := hU₀Z (n⁻¹ * g) (commute_inv_mul_of_conj_eq_mul hsc hs2 hn hg) u hu₀
        convert this using 1; group

end GGPData

end GSpinGGP
