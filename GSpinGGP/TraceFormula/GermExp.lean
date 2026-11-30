/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.JHatCentral
import GSpinGGP.TraceFormula.CentreLie
import GSpinGGP.TraceFormula.CentralCharKer
import GSpinGGP.TraceFormula.DescentNbhd
import GSpinGGP.TraceFormula.TorusSliceExp
import GSpinGGP.TraceFormula.CThetaTransport

/-!
# Group germs at `e^X` and Lie germs at `X`

For `X ∈ 𝔤⁰(F)` semisimple and conjugate to a small element, `y = e^X ∈ G(F)`, `θ` on `G(F)`
`χ`-equivariant under `A_G(F)` and `θ'` on `𝔤⁰(F)` with `θ(e^{X'}) = θ'(X')` for `X'` regular near
`X`, the germs of `θ` at `y` and of `θ'` at `X` agree (Thesis §12.4; BP §4.1, §4.5;
Waldspurger 2010 §3.1, `𝔤 = 𝔷 ⊕ 𝔤⁰`):

* centralizers: `𝔤_y = 𝔤_X`, `𝔤⁰_y = 𝔤⁰_X` and `G_y = Z_G(X)`
  (`exists_nhds_commute_expA_conj_iff`);
* nilpotent elements of `𝔤_y` lie in `𝔤⁰` (they are orthogonal to the centre `𝔷`);
* `χ = 1` on `e^{𝔷}` near `0`;
* `hasGermExpansion_of_lie`: the local expansion of `θ'` at `X` gives one of `θ` at `y`;
* `germ_eq_germLie0`: the germs agree.
-/

noncomputable section

open MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

section General

variable {A : Type*} [Ring A] [Algebra F A]

/-- An idempotent is semisimple (it is killed by the squarefree `X (X − 1)`). -/
theorem isSS_of_isIdempotentElem {e : A} (he : IsIdempotentElem e) : IsSS F e := by
  unfold IsSS
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 1)) ?_ ?_
  · refine (Polynomial.Separable.mul (Polynomial.separable_X_sub_C)
      (Polynomial.separable_X_sub_C) ?_).squarefree
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (by simp)
  · ext w
    simp [mul_sub, he.eq, ← mul_assoc]

/-- Elements with the same commutant have the same centralizer in `𝔤`. -/
theorem lieCentralizer_eq_of_commute_iff {𝔤 : LieSubalgebra F A} {a b : A}
    (h : ∀ W : A, Commute W a ↔ Commute W b) : lieCentralizer 𝔤 a = lieCentralizer 𝔤 b := by
  ext W
  rw [mem_lieCentralizer, mem_lieCentralizer]
  exact and_congr_right fun _ => ⟨fun hW => ((h W).mp (Commute.symm hW)).symm.eq,
    fun hW => ((h W).mpr (Commute.symm hW)).symm.eq⟩

/-- `G_y = Z_G(X)` when `y` and `X` have the same commutant. -/
theorem grpCentralizer_eq_lieGrpCentralizer {G : Subgroup Aˣ} {y : Aˣ} {X : A}
    (h : ∀ W : A, Commute W (y : A) ↔ Commute W X) :
    grpCentralizer G y = lieGrpCentralizer G X := by
  ext u
  change u ∈ G ∧ u ∈ Subgroup.centralizer {y} ↔ u ∈ G ∧ (u : A) * X = X * u
  rw [Subgroup.mem_centralizer_singleton_iff]
  refine and_congr_right fun _ => ⟨fun hu => ((h u).mp ?_).eq, fun hu => ?_⟩
  · have := congrArg Units.val hu
    rw [Units.val_mul, Units.val_mul] at this
    exact this
  · have := ((h u).mpr hu).eq
    exact Units.ext (by rw [Units.val_mul, Units.val_mul]; exact this)

end General

namespace GGPData

variable (d : GGPData F)

/-- The elements `cenAlg w` of the centre `𝔷` are semisimple. -/
theorem isSS_cenAlg (w : F × F) : IsSS F (d.cenAlg w) := by
  have e : d.cenAlg w = algebraMap F d.ambient w.1 * ((1 : CliffordAlgebra d.QW), 0) +
      algebraMap F d.ambient w.2 * ((0 : CliffordAlgebra d.QW), 1) := by
    ext <;> simp
  have h1 : IsIdempotentElem (((1 : CliffordAlgebra d.QW), (0 : CliffordAlgebra d.QV)) :
      d.ambient) := by
    simp [IsIdempotentElem, Prod.ext_iff]
  have h2 : IsIdempotentElem (((0 : CliffordAlgebra d.QW), (1 : CliffordAlgebra d.QV)) :
      d.ambient) := by
    simp [IsIdempotentElem, Prod.ext_iff]
  have hs : ∀ (c : F) (e : d.ambient), IsSS F e → IsSS F (algebraMap F d.ambient c * e) := by
    intro c e he
    unfold IsSS at he ⊢
    have hL : LinearMap.mulLeft F (algebraMap F d.ambient c * e) = c • LinearMap.mulLeft F e :=
      LinearMap.ext fun v => by simp [Algebra.smul_def, mul_assoc]
    rw [hL]
    exact Module.End.IsSemisimple_smul c he
  rw [e]
  refine isSS_add_of_commute ?_ (hs _ _ (isSS_of_isIdempotentElem h1))
    (hs _ _ (isSS_of_isIdempotentElem h2))
  show _ * _ = _ * _
  ext <;> simp

/-- **Nilpotent elements of `𝔤` lie in `𝔤⁰`**: write `N = Z + N₀` with `Z ∈ 𝔷`, `N₀ ∈ 𝔤⁰`; for
`Z' ∈ 𝔷`, `b(N, Z') = 0` (`N Z'` is nilpotent) and `b(N₀, Z') = 0` (`𝔷 ⊥ 𝔤⁰`), so `Z ⊥ 𝔷`, hence
`Z = 0` (`b` is nondegenerate on `𝔷`). -/
theorem mem_lie0_of_isNilpotent {N : d.ambient} (hN : N ∈ d.lie) (hn : IsNilpotent N) :
    N ∈ d.lie0 := by
  have h0 := d.sub_cenAlg_cenCoord_mem_lie0 hN
  set Z := d.cenAlg (d.cenCoord N)
  have hZ : Z = 0 := by
    refine d.eq_zero_of_mem_lieCenter_of_bilin_eq_zero (d.cenAlg_mem_lieCenter _) fun Z' hZ' => ?_
    have h1 : d.bilin N Z' = 0 := by
      rw [GGPData.bilin_apply, ← d.commute_of_mem_lieCenter hZ' N, ← GGPData.bilin_apply]
      exact bilin_eq_zero_of_commute_of_isNilpotent d (d.commute_of_mem_lieCenter hZ' N) hn
    have h2 : d.bilin (N - Z) Z' = 0 := d.bilin_lie0_lieCenter h0 hZ'
    rw [map_sub, LinearMap.sub_apply, h1, zero_sub, neg_eq_zero] at h2
    exact h2
  rw [hZ, sub_zero] at h0
  exact h0

/-- **`χ = 1` on `e^{𝔷}` near `0`**: for `w` near `0`, every `a ∈ A_G(F)` with value `e^{cenAlg w}`
has `χ(a) = 1` (`ker χ` is open in `A_G(F)`, whose topology is induced from `(C(W) × C(V))^×`,
i.e. by `a ↦ (a, a⁻¹)`, and `a⁻¹ = e^{−cenAlg w}` is near `1` together with `a`). -/
theorem eventually_centralChar_expA_cenAlg (χ : CentralCharOn d) :
    ∀ᶠ w in 𝓝 (0 : F × F), ∀ a : ↥d.AG,
      (((a : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (d.cenAlg w) → χ.toHom a = 1 := by
  letI := isTopologicalRing_of_moduleTopology F d.ambient
  -- `ker χ` comes from an open set of units
  have hind : Topology.IsInducing (fun a : ↥d.AG => ((a : ↥d.G) : d.ambientˣ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  obtain ⟨V, hVo, hV⟩ := hind.isOpen_iff.mp χ.isOpen_ker
  have h1V : (1 : d.ambientˣ) ∈ V := by
    have : (1 : ↥d.AG) ∈ (fun a : ↥d.AG => ((a : ↥d.G) : d.ambientˣ)) ⁻¹' V := by
      rw [hV]; exact χ.toHom.ker.one_mem
    simpa using this
  have hVn : V ∈ 𝓝 (1 : d.ambientˣ) := hVo.mem_nhds h1V
  rw [Units.isEmbedding_embedProduct.isInducing.nhds_eq_comap] at hVn
  obtain ⟨T, hT, hTV⟩ := Filter.mem_comap.mp hVn
  -- `w ↦ (e^{cenAlg w}, op e^{−cenAlg w})` tends to `(1, op 1)`
  have hc : Tendsto (fun w : F × F => (expA F (d.cenAlg w), MulOpposite.op (expA F (-d.cenAlg w))))
      (𝓝 0) (𝓝 (Units.embedProduct d.ambient 1)) := by
    have he := continuousAt_expA_at_zero F (A := d.ambient)
    have hz : Tendsto (fun w : F × F => d.cenAlg w) (𝓝 0) (𝓝 0) := by
      have := d.continuous_cenAlg.tendsto (0 : F × F)
      rwa [map_zero] at this
    have hzn : Tendsto (fun w : F × F => -d.cenAlg w) (𝓝 0) (𝓝 0) := by
      have := hz.neg
      rwa [neg_zero] at this
    have h1 := he.tendsto.comp hz
    have h2 := he.tendsto.comp hzn
    rw [expA_zero_eq_one] at h2
    rw [expA_zero_eq_one] at h1
    simp only [Units.embedProduct_apply, Units.val_one, inv_one, MulOpposite.op_one]
    exact h1.prodMk_nhds (MulOpposite.continuous_op.tendsto 1 |>.comp h2)
  obtain ⟨U, hU, hinv⟩ := expA_mul_expA_neg F (A := d.ambient)
  have hz : Tendsto (fun w : F × F => d.cenAlg w) (𝓝 0) (𝓝 0) := by
    have := d.continuous_cenAlg.tendsto (0 : F × F)
    rwa [map_zero] at this
  filter_upwards [hc hT, hz hU] with w hwT hwU a ha
  have hai : (((a : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) = expA F (-d.cenAlg w) := by
    have h := hinv _ hwU
    rw [← ha] at h
    exact (Units.inv_eq_of_mul_eq_one_right h)
  have hmem : ((a : ↥d.G) : d.ambientˣ) ∈ V := by
    apply hTV
    simp only [Set.mem_preimage, Units.embedProduct_apply]
    rw [ha, hai]
    exact hwT
  have : a ∈ (fun a : ↥d.AG => ((a : ↥d.G) : d.ambientˣ)) ⁻¹' V := hmem
  rw [hV] at this
  exact this

end GGPData

end GSpinGGP
