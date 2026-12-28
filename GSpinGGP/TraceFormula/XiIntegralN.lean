/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.RealBounds
import GSpinGGP.GGP.CentralizerSign
import GSpinGGP.TraceFormula.XiBase
import GSpinGGP.GGP.MirabolicTopology

/-!
# The integral of `Ξ^G` over `N` at a point of `A(F) G₀(F)`

Let `P = M N` be the stabilizer of `Z_•`, with `M = G₀ A` (`GGPData.flagLeviZ`). For `a ∈ A(F)`
(an element of `G(F)` with image `(1, a(τ))` in `SO(W) × SO(V)`) and `g₀ ∈ G₀(F)`,

`δ_P(a)^{1/2} ∫_N Ξ^G(a g₀ n) σ_{A_G\G}(a g₀ n)^{-D'} dn ≤ C Ξ^{G₀}(g₀) σ_{A_G\G}(a g₀)^{-D}`

(`GGPData.exists_lintegral_N_xiHC_baseToG_le`; Beuzart-Plessis, Astérisque 418, Prop. 1.5.1(iv) and
the proof of Prop. 6.7.1(v)). The case `a = 1`, `g₀ ∈ GSpin(W)`, with `σ_G` for `σ_{A_G\G}`, is
`GGPData.exists_lintegral_N_xiHC_le`.

`A(F)` commutes with `M(F)` up to signs (`exists_conj_eq_scalar_mul_of_mem_flagLeviZ`), which is
enough for `Ξ^M(a m) = Ξ^M(m)`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology

namespace GSpinGGP

/-- If `a` is central up to central elements of square `1`, then `a²` is central. -/
theorem mul_self_mem_center_of_sign {G : Type*} [Group G] {a : G}
    (hc : ∀ g, ∃ z ∈ Subgroup.center G, z * z = 1 ∧ g * a = z * a * g) :
    a * a ∈ Subgroup.center G := Subgroup.mem_center_iff.2 fun g => by
  obtain ⟨z, hz, hzz, h⟩ := hc g
  have hz' := Subgroup.mem_center_iff.1 hz a
  calc g * (a * a) = z * a * (g * a) :=
        (mul_assoc _ _ _).symm.trans ((congrArg (· * a) h).trans (mul_assoc _ _ _))
    _ = z * a * (z * a * g) := congrArg (z * a * ·) h
    _ = z * (a * z) * a * g := by group
    _ = z * z * (a * a) * g := by rw [hz']; group
    _ = a * a * g := by rw [hzz, one_mul]

/-- `δ(a) = 1` if `a²` is central. -/
theorem modularCharacter_eq_one_of_mul_self_mem_center {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {a : G} (h : a * a ∈ Subgroup.center G) :
    modularCharacter a = 1 := by
  have h1 := TauCeti.modularCharacter_eq_one_of_mem_center h
  rw [map_mul, ← sq] at h1
  exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 h1

/-- **`Ξ(a g) = Ξ(g)` for `a ∈ P` central up to signs**: `g a = z a g` with `z = z(g)` a central
element of `P` of square `1`. Then `a²` is central, so `δ_P(a) = 1`. -/
theorem IwasawaDecomp.xi_mul_left_of_sign {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (I : IwasawaDecomp G) {a : G} (ha : a ∈ I.P)
    (hc : ∀ g, ∃ z ∈ I.P, z ∈ Subgroup.center G ∧ z * z = 1 ∧ g * a = z * a * g) (g : G) :
    I.xi (a * g) = I.xi g := by
  have hcen : ∀ {z : G}, z ∈ Subgroup.center G → ∀ (hz : z ∈ I.P), I.delta ⟨z, hz⟩ = 1 :=
    fun h hz => I.delta_eq_one_of_central _ fun y =>
      Subtype.ext (Subgroup.mem_center_iff.1 h y)
  have h2 : a * a ∈ Subgroup.center G :=
    mul_self_mem_center_of_sign fun g => (hc g).imp fun _ h => h.2
  have hδ : I.delta ⟨a, ha⟩ = 1 := congrArg NNReal.toReal
    (modularCharacter_eq_one_of_mul_self_mem_center (Subgroup.mem_center_iff.2 fun y =>
      Subtype.ext (Subgroup.mem_center_iff.1 h2 y)))
  have h : ∀ k : ↥I.K, I.rho ((k : G) * (a * g)) = I.rho ((k : G) * g) := fun k => by
    obtain ⟨z, hzP, hz, -, h⟩ := hc k
    rw [← mul_assoc, h, mul_assoc,
      show z * a = ((⟨z, hzP⟩ * ⟨a, ha⟩ : ↥I.P) : G) from rfl, I.rho_mul_left, I.delta_mul,
      hcen hz hzP, hδ, one_mul, one_mul]
  unfold IwasawaDecomp.xi
  simp only [h]

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-! ## 1. `A_G`, `A(F)` and the Levi subgroup `M` -/

/-- An element of `GSpin(V)` acting diagonally in the standard basis lies in the Levi subgroup of
the stabilizer of `Z_•`. -/
private theorem mem_flagLevi_of_apply_stdBasis {g : GSpin d.QV}
    (h : ∀ j, ∃ c : F, specP d.QV g (d.stdBasis j) = c • d.stdBasis j) :
    g ∈ flagLevi (Q := d.QV) d.stdBasis d.stdWt := by
  refine mem_flagLevi_iff.2 fun j i hij => ?_
  obtain ⟨c, hc⟩ := h j
  have hne : j ≠ i := fun h => hij (h ▸ rfl)
  rw [hc, map_smul, Module.Basis.repr_self, smul_apply, Finsupp.single_eq_of_ne' hne,
    smul_zero]

/-- `A_G ⊆ M`: if `V` is a hyperbolic plane then `r = 0` and `M = G`. -/
theorem AG_le_flagLeviZ_M : d.AG ≤ d.flagLeviZ.M := by
  intro z hz
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_comap.2 (d.mem_flagLeviZ_W _), Subgroup.mem_comap.2 ?_⟩
  by_cases hV : IsHypPlane d.QV
  · -- all weights are `0`
    have hr : d.r = 0 := by
      have h := hV.1
      simp only [Module.finrank_prod, Module.finrank_fin_fun] at h
      omega
    have h0 : ∀ i, d.stdWt i = 0 := by
      rintro (i | i)
      · rfl
      · have := i.2; simp only [stdWt, Sum.elim_inr]; omega
    exact mem_flagLevi_iff.2 fun j i hij => absurd ((h0 i).trans (h0 j).symm) hij
  · have h : specP d.QV (d.snd z) = 1 :=
      (congrArg Subtype.val (d.Pbar_snd_eq_one_of_mem_AG hV hz) :)
    exact d.mem_flagLevi_of_apply_stdBasis fun j => ⟨1, by rw [h, one_smul]; rfl⟩

theorem commute_torusZ (τ τ' : Fin d.r → Fˣ) : Commute (d.torusZ τ) (d.torusZ τ') :=
  LinearEquiv.ext fun _ => Prod.ext rfl (funext fun _ => mul_left_comm _ _ _)

theorem torusZ_one : d.torusZ 1 = 1 :=
  LinearEquiv.ext fun v => Prod.ext rfl (funext fun i => by
    have h : d.torusCoeff 1 i = 1 := by unfold torusCoeff; split_ifs <;> simp
    exact (congrArg (fun c : Fˣ => (c : F) * v.2 i) h).trans (one_mul _))

section Torus

variable {d} {a : ↥d.G} {τ : Fin d.r → Fˣ} (ha₁ : (d.Pbar a).1 = 1)
  (ha₂ : ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ)

include ha₁ in
private theorem fst_mem_center (w : GSpin d.QW) : Commute (d.fst a) w := by
  have h : d.fst a ∈ (specP d.QW).ker := congrArg Subtype.val ha₁
  rw [ker_specP d.nondeg] at h
  obtain ⟨c, hc⟩ := h
  rw [← hc]
  exact scalarGSpin_commute d.QW c w

include ha₁ ha₂ in
/-- `A(F)` commutes with `G₀(F)`. -/
theorem commute_baseToG (g : ↥d.base.G) : Commute a (d.baseToG g) := by
  refine d.G_ext ((map_mul d.fst _ _).trans ((fst_mem_center ha₁ _).eq.trans
    (map_mul d.fst _ _).symm)) (Subtype.ext (Units.ext ?_))
  exact commute_map_of_commute_ι d.iota0Isom (fun v => commute_ι_of_specP_eq (d.snd a) (by
    change specP d.QV (d.snd a) (d.iota0 v) = d.iota0 v
    rw [show specP d.QV (d.snd a) = d.torusZ τ from ha₂, torusZ_iota0])) _

include ha₂ in
/-- `A(F) ⊆ M(F)`. -/
theorem mem_flagLeviZ_of_torusZ : a ∈ d.flagLeviZ.M := by
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_comap.2 (d.mem_flagLeviZ_W _), Subgroup.mem_comap.2 ?_⟩
  refine d.mem_flagLevi_of_apply_stdBasis fun j => ?_
  rw [show specP d.QV (d.snd a) = d.torusZ τ from ha₂]
  rcases j with j | j
  · refine ⟨1, ?_⟩
    rw [one_smul, torusZ_apply, stdBasis]
    refine Prod.ext rfl ?_
    rw [Module.Basis.prod_apply_inl_snd]
    exact funext fun _ => mul_zero _
  · exact ⟨_, by rw [stdBasis_inr]; exact d.torusZ_zV_fin τ j⟩

include ha₁ ha₂ in
/-- **`A(F)` commutes with `M(F)` up to signs.** -/
theorem exists_mul_eq_scalarPair_mul {m : ↥d.G} (hm : m ∈ d.flagLeviZ.M) :
    ∃ c : Fˣ, c ^ 2 = 1 ∧ m * a = d.scalarPair 1 c * a * m := by
  obtain ⟨τ', y, h⟩ := d.exists_specP_snd_of_mem_flagLeviZ hm
  have hcomm : Commute (specP d.QV (d.snd m)) (specP d.QV (d.snd a)) := by
    rw [h, show specP d.QV (d.snd a) = d.torusZ τ from ha₂, specP_inclV0]
    exact ((d.commute_torusZ τ' τ).mul_left (d.torusZ_mul_extV0 τ _).symm)
  obtain ⟨c, hc, h⟩ := CentralizerSign.exists_conj_eq_smul d.nondeg_QV hcomm
  refine ⟨c, hc, d.G_ext ?_ ?_⟩
  · rw [map_mul, map_mul, map_mul,
      show d.fst (d.scalarPair 1 c) = 1 from map_one (scalarGSpin d.QW), one_mul]
    exact (fst_mem_center ha₁ (d.fst m)).symm.eq
  · rw [map_mul, map_mul, map_mul]
    exact mul_inv_eq_iff_eq_mul.1 h

section Parabolic

variable {n : ℕ} {W' : Submodule F d.V0} {e f : Fin n → d.V0}
  (hF : IsHypFrame d.Q0 W' e f) (FW : IsotropicFlag d.QW)

include ha₁ ha₂ in
/-- `A(F)` lies in the minimal parabolic subgroup of the joint frame. -/
theorem mem_jointP_of_torusZ : a ∈ jointP hF FW := by
  refine ⟨?_, (IsHypFrame.mem_flagStab_flag_iff _ _).2 fun i => ?_⟩
  · have h : d.fst a ∈ (specP d.QW).ker := congrArg Subtype.val ha₁
    rw [ker_specP d.nondeg] at h
    obtain ⟨c, hc⟩ := h
    change d.fst a ∈ flagStab FW
    rw [← hc]
    exact (d.AG_le_whittB FW d.flag (d.scalarPair_mem_AG c 1)).1
  · obtain ⟨c, hc⟩ := torusZ_jointE τ e i
    rw [show specP d.QV (d.snd a) = d.torusZ τ from ha₂, hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, le_refl i, rfl⟩)

include ha₁ ha₂ in
/-- **`Ξ^M(z a g₀) = Ξ^M(g₀)`** for `z ∈ A_G`, `a ∈ A(F)` and `g₀ ∈ G₀(F)`: `z` is central and `a`
is central up to signs. -/
theorem xi_eq_xi_baseToM (IM : IwasawaPair ↥d.flagLeviZ.M)
    (hIM : IM.P = (jointP hF FW).subgroupOf d.flagLeviZ.M) {z : ↥d.G} (hz : z ∈ d.AG)
    {m : ↥d.flagLeviZ.M} {g₀ : ↥d.base.G} (hm : (m : ↥d.G) = z * (a * d.baseToG g₀)) :
    IM.xi m = IM.xi (d.baseToM g₀) := by
  have hzM : z ∈ d.flagLeviZ.M := d.AG_le_flagLeviZ_M hz
  have haM : a ∈ d.flagLeviZ.M := mem_flagLeviZ_of_torusZ ha₂
  have hIMP : ∀ {g : ↥d.G} (hg : g ∈ d.flagLeviZ.M), g ∈ jointP hF FW →
      (⟨g, hg⟩ : ↥d.flagLeviZ.M) ∈ IM.P := fun hg h => by rw [hIM]; exact h
  have hc : ∀ {z : ↥d.G} (hz : z ∈ d.AG), (⟨z, d.AG_le_flagLeviZ_M hz⟩ : ↥d.flagLeviZ.M) ∈
      Subgroup.center ↥d.flagLeviZ.M := fun hz => Subgroup.mem_center_iff.2 fun g =>
    Subtype.ext (Subgroup.mem_center_iff.1 (d.AG_le_center hz) g)
  rw [show m = ⟨z, hzM⟩ * (⟨a, haM⟩ * d.baseToM g₀) from Subtype.ext hm]
  refine (IM.xi_mul_left_of_central (hIMP hzM (d.AG_le_whittB _ _ hz))
    (Subgroup.mem_center_iff.1 (hc hz)) _).trans
    (IM.xi_mul_left_of_sign (hIMP haM (mem_jointP_of_torusZ ha₁ ha₂ hF FW)) (fun g => ?_) _)
  obtain ⟨c, hc1, h⟩ := exists_mul_eq_scalarPair_mul ha₁ ha₂ g.2
  have hcA := d.scalarPair_mem_AG 1 c
  refine ⟨⟨_, d.AG_le_flagLeviZ_M hcA⟩, hIMP _ (d.AG_le_whittB _ _ hcA), hc hcA,
    Subtype.ext ?_, Subtype.ext h⟩
  change d.scalarPair 1 c * d.scalarPair 1 c = 1
  rw [scalarPair_mul_scalarPair, one_mul, ← sq, hc1, scalarPair_one_one]

end Parabolic

end Torus

/-! ## 2. The integral over `N` -/

instance locallyCompactSpace_N : LocallyCompactSpace ↥d.N :=
  (isClosed_flagUnip d.flag).locallyCompactSpace

instance secondCountableTopology_N : SecondCountableTopology ↥d.N :=
  TopologicalSpace.Subtype.secondCountableTopology (d.N : Set (GSpin d.QV))

/-- `N ≃ U`, the unipotent radical of `P = GSpin(W) × P_V`. -/
def equivU : ↥d.N ≃ₜ* ↥d.flagLeviZ.U where
  toFun n := ⟨d.inr n, one_mem (flagUnip d.flagLeviZ.FW), n.2⟩
  invFun u := ⟨d.snd u, u.2.2⟩
  left_inv _ := rfl
  right_inv u := by
    have h : d.fst (u : ↥d.G) ∈ flagLevi (Q := d.QW) d.flagLeviZ.bW d.flagLeviZ.wtW ⊓
        flagUnip d.flagLeviZ.FW := ⟨d.mem_flagLeviZ_W _, u.2.1⟩
    rw [d.flagLeviZ.hsW.flagLevi_inf_flagUnip d.nondeg, Subgroup.mem_bot] at h
    exact Subtype.ext (d.G_ext h.symm rfl)
  map_mul' a b := Subtype.ext (map_mul d.inr _ _)
  continuous_toFun := (d.continuous_inr.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (d.continuous_snd.comp continuous_subtypeVal).subtype_mk _

/-- Haar measure on `N ≃ U`. -/
theorem exists_lintegral_equivU : ∃ κ : ℝ, 0 < κ ∧ ∀ f : ↥d.flagLeviZ.U → ℝ≥0∞, Measurable f →
    ∫⁻ n : ↥d.N, f (d.equivU n) ∂haar = ENNReal.ofReal κ * ∫⁻ u, f u ∂haar := by
  have : SecondCountableTopology ↥d.flagLeviZ.U :=
    d.equivU.symm.toHomeomorph.secondCountableTopology
  refine ⟨haarFactor d.equivU, haarFactor_pos _, fun f hf => ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  refine Eq.trans ?_ (lintegral_smul_measure (haarFactor d.equivU : ℝ≥0∞) f)
  rw [← map_haar_eq d.equivU, lintegral_map hf (show Measurable d.equivU from
    d.equivU.continuous.measurable)]

/-- The integral of `Ξ^G` over the unipotent radical `U ≃ N` at `m = z a g₀`, for the compatible
minimal parabolic subgroups `jointP` and `baseP` of `G` and `G₀`. -/
private theorem exists_lintegral_U_xiHC_le {n : ℕ} {W' : Submodule F d.V0} {e f : Fin n → d.V0}
    (hF : IsHypFrame d.Q0 W' e f) (I : d.IwasawaDatum) (I₀ : d.base.IwasawaDatum)
    (hP : I.P0 = jointP hF I.FW) (hP₀ : I₀.P0 = baseP hF I.FW) (D : ℕ) :
    ∃ (D' : ℕ) (C : ℝ), 0 < C ∧ ∀ (m : ↥d.flagLeviZ.M) (z a : ↥d.G) (τ : Fin d.r → Fˣ)
      (g₀ : ↥d.base.G), z ∈ d.AG → (d.Pbar a).1 = 1 →
      ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ → (m : ↥d.G) = z * (a * d.baseToG g₀) →
      ∫⁻ u : ↥d.flagLeviZ.U, ENNReal.ofReal
        (I.xiHC (m * u) * (d.logNormG (m * u) ^ D')⁻¹) ∂haar ≤
      ENNReal.ofReal (C * (I₀.xiHC g₀ * (d.logNormG m ^ D)⁻¹ * (Real.sqrt
        (modularCharacter (⟨m, d.flagLeviZ.isLevi.le m.2⟩ : ↥d.flagLeviZ.P) : ℝ))⁻¹)) := by
  have hle : I.P0 ≤ d.flagLeviZ.opp.P := hP ▸ jointP_le (d := d) hF I.FW
  -- descent to the Levi subgroup, and from it to `G₀`
  have hIM : ∃ IM : IwasawaPair ↥d.flagLeviZ.M, IM.P = I.P0.subgroupOf d.flagLeviZ.M := by
    have h : ∃ IM : IwasawaPair ↥d.flagLeviZ.opp.M,
        IM.P = I.P0.subgroupOf d.flagLeviZ.opp.M := by
      obtain ⟨J, IM, hJ, hIM, -⟩ :=
        d.flagLeviZ.opp.exists_compatible_iwasawaPairs I.FW I.FV I.fullW I.fullV hle
      exact ⟨IM, by rw [hIM, hJ]⟩
    rwa [d.flagLeviZ.opp_M] at h
  obtain ⟨IM, hIM⟩ := hIM
  obtain ⟨D', C₃, hC₃, h₃⟩ := d.flagLeviZ.exists_integral_U_xiHC_le I hle IM hIM D
  replace hIM := hIM.trans (congrArg (Subgroup.subgroupOf · d.flagLeviZ.M) hP)
  obtain ⟨C₄, hC₄, h₄⟩ := d.exists_xi_baseToM_le hF I.FW IM hIM I₀.toIwasawaDecomp hP₀
  refine ⟨D', C₃ * C₄, by positivity, fun m z a τ g₀ hz ha₁ ha₂ hm => ?_⟩
  obtain ⟨hint, hle₃⟩ := h₃ m
  set δ : ℝ := Real.sqrt
    (modularCharacter (⟨m, d.flagLeviZ.isLevi.le m.2⟩ : ↥d.flagLeviZ.P) : ℝ)
  have hδ : 0 < δ := Real.sqrt_pos.2 (NNReal.coe_pos.2 (Measure.modularCharacterFun_pos _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ =>
    mul_nonneg (I.toIwasawaDecomp.xi_nonneg _) (d.inv_logNormG_pow_nonneg _ D'))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : IM.xi m ≤ C₄ * I₀.xiHC g₀ :=
    (xi_eq_xi_baseToM ha₁ ha₂ hF I.FW IM hIM hz hm).trans_le (h₄ g₀)
  have hσ := d.inv_logNormG_pow_nonneg (m : ↥d.G) D
  calc _ ≤ δ⁻¹ * (C₃ * IM.xi m * (d.logNormG m ^ D)⁻¹) := (le_inv_mul_iff₀ hδ).2 hle₃
    _ ≤ δ⁻¹ * (C₃ * (C₄ * I₀.xiHC g₀) * (d.logNormG m ^ D)⁻¹) := by gcongr
    _ = _ := by ring

/-- **The integral of `Ξ^G` over `N` at `m = z a g₀`**, `z ∈ A_G`, `a ∈ A(F)`, `g₀ ∈ G₀(F)`
(BP, Prop. 1.5.1(iv) and proof of Lemma 6.5.1(ii); Waldspurger 2003, Lemme II.4.3): for every `D`
there is `D'` with
`∫_N Ξ^G(m n) σ_G(m n)^{-D'} dn ≤ C Ξ^{G₀}(g₀) σ_G(m)^{-D} δ_P(m)^{-1/2}`. -/
theorem exists_lintegral_N_xiHC_torus_le (IW : d.IwasawaDatum) (IW₀ : d.base.IwasawaDatum)
    (D : ℕ) :
    ∃ (D' : ℕ) (C : ℝ), 0 < C ∧ ∀ (m : ↥d.flagLeviZ.M) (z a : ↥d.G) (τ : Fin d.r → Fˣ)
      (g₀ : ↥d.base.G), z ∈ d.AG → (d.Pbar a).1 = 1 →
      ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ → (m : ↥d.G) = z * (a * d.baseToG g₀) →
      ∫⁻ n : ↥d.N, ENNReal.ofReal
        (IW.xiHC (m * d.inr n) * (d.logNormG (m * d.inr n) ^ D')⁻¹) ∂haar ≤
      ENNReal.ofReal (C * (IW₀.xiHC g₀ * (d.logNormG m ^ D)⁻¹ * (Real.sqrt
        (modularCharacter (⟨m, d.flagLeviZ.isLevi.le m.2⟩ : ↥d.flagLeviZ.P) : ℝ))⁻¹)) := by
  -- compatible minimal parabolic subgroups of `G` and `G₀`
  obtain ⟨Fl, hFl⟩ := IsotropicFlag.exists_isFull d.base.QV
  obtain ⟨W', e, f, hF, hW', -⟩ := exists_hypFrame_of_isFull d.base.nondeg_QV hFl
  obtain ⟨I, hIW, hIV⟩ := exists_iwasawaDatum_of_isFull (d := d) IW.fullW
    ((isHypFrame_joint (d := d) hF).isFull_flag d.nondeg_QV
      (anisotropic_joint (d := d) hW'))
  obtain ⟨I₀, h₀W, h₀V⟩ := exists_iwasawaDatum_of_isFull (d := d.base) IW.fullW
    (hF.isFull_flag d.base.nondeg_QV hW')
  obtain ⟨_, C₁, _, hC₁, h₁⟩ := IW.exists_xiHC_equiv_of_isFull I
  obtain ⟨_, C₂, _, hC₂, h₂⟩ := I₀.exists_xiHC_equiv_of_isFull IW₀
  obtain ⟨D', C, hC, h⟩ := d.exists_lintegral_U_xiHC_le hF I I₀
    (congrArg₂ d.whittB rfl hIV) (congrArg₂ d.base.whittB (h₀W.trans hIW.symm) h₀V) D
  obtain ⟨κ, hκ, hκ'⟩ := d.exists_lintegral_equivU
  refine ⟨D', C₁ * κ * C * C₂, by positivity, fun m z a τ g₀ hz ha₁ ha₂ hm => ?_⟩
  have hσ := d.inv_logNormG_pow_nonneg
  have hmeas : Measurable fun u : ↥d.flagLeviZ.U => ENNReal.ofReal
      (I.xiHC (m * u) * (d.logNormG (m * u) ^ D')⁻¹) :=
    ((I.toIwasawaDecomp.continuous_xi.mul (d.continuous_inv_logNormG_pow D')).comp
      (continuous_const.mul continuous_subtypeVal)).measurable.ennreal_ofReal
  calc _ ≤ ∫⁻ n : ↥d.N, ENNReal.ofReal C₁ * ENNReal.ofReal (I.xiHC (m * d.equivU n) *
        (d.logNormG (m * d.equivU n) ^ D')⁻¹) ∂haar := lintegral_mono fun n => by
          rw [← ENNReal.ofReal_mul hC₁.le, ← mul_assoc]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h₁ _).2 (hσ _ D'))
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal κ * ENNReal.ofReal _) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hκ' _ hmeas]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (h m z a τ g₀ hz ha₁ ha₂ hm))
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hκ.le, ← ENNReal.ofReal_mul hC₁.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hσm := hσ m D
        calc _ ≤ C₁ * (κ * (C * (C₂ * IW₀.xiHC g₀ * (d.logNormG m ^ D)⁻¹ * _))) := by
              gcongr
              exact (h₂ g₀).2
          _ = _ := by ring

/-- **The integral of `Ξ^G` over `N`, modulo `A_G`** (BP, proof of Prop. 6.7.1(v)): for every `D`
there is `D'` with, for `a ∈ A(F)` and `g₀ ∈ G₀(F)`,
`∫_N Ξ^G(a g₀ n) σ_{A_G\G}(a g₀ n)^{-D'} dn ≤ C Ξ^{G₀}(g₀) σ_{A_G\G}(a g₀)^{-D} δ_P(a)^{-1/2}`. -/
theorem exists_lintegral_N_xiHC_baseToG_le (IW : d.IwasawaDatum) (IW₀ : d.base.IwasawaDatum)
    (D : ℕ) :
    ∃ (D' : ℕ) (C : ℝ), 0 < C ∧ ∀ (a : ↥d.flagLeviZ.M) (τ : Fin d.r → Fˣ) (g₀ : ↥d.base.G),
      (d.Pbar (a : ↥d.G)).1 = 1 → ((d.Pbar (a : ↥d.G)).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ →
      ∫⁻ n : ↥d.N, ENNReal.ofReal (IW.xiHC (a * d.baseToG g₀ * d.inr n) *
        (d.logNormModAG (a * d.baseToG g₀ * d.inr n) ^ D')⁻¹) ∂haar ≤
      ENNReal.ofReal (C * (IW₀.xiHC g₀ * (d.logNormModAG (a * d.baseToG g₀) ^ D)⁻¹ *
        (Real.sqrt (modularCharacter
          (⟨(a : ↥d.G), d.flagLeviZ.isLevi.le a.2⟩ : ↥d.flagLeviZ.P) : ℝ))⁻¹)) := by
  obtain ⟨D', C, hC, h⟩ := d.exists_lintegral_N_xiHC_torus_le IW IW₀ D
  obtain ⟨c₁, C₁, hc₁, hC₁, hσ⟩ := d.flagLeviZ.logNorm_mul_equiv
  set K : ℝ := C₁ * (2 * c₁⁻¹)
  have hK : 0 < K := by positivity
  refine ⟨D', K ^ D' * C, by positivity, fun a τ g₀ ha₁ ha₂ => ?_⟩
  set m : ↥d.G := a * d.baseToG g₀
  have hm : m ∈ d.flagLeviZ.M := mul_mem a.2 (d.baseToG_mem g₀)
  -- `z ∈ A_G` with `σ_G(z m) ≤ σ_{A_G\G}(m) + 1`
  obtain ⟨⟨z, hz⟩, hzm⟩ := exists_lt_of_ciInf_lt (lt_add_one (d.logNormModAG m))
  have hzc := Subgroup.mem_center_iff.1 (d.AG_le_center hz)
  have hzM : z * m ∈ d.flagLeviZ.M := mul_mem (d.AG_le_flagLeviZ_M hz) hm
  have hinf : ∀ s ∈ d.AG, ∀ g, d.logNormModAG g ≤ d.logNormG (s * g) := fun _ hs g =>
    d.isLogNorm_logNormG.infLeft_le_of_mem d.AG hs g
  -- `σ_G(z m n) ≤ K σ_{A_G\G}(m n)`
  have hlow : ∀ n : ↥d.N, d.logNormG (z * m * d.inr n) ≤ K * d.logNormModAG (m * d.inr n) := by
    intro n
    have hn : d.inr n ∈ d.flagLeviZ.U := (d.equivU n).2
    have h1 : c₁ * max (d.logNormModAG m) (d.logNormG (d.inr n)) ≤
        d.logNormModAG (m * d.inr n) := le_ciInf fun s => by
      have := (hσ (s * m) (mul_mem (d.AG_le_flagLeviZ_M s.2) hm) _ hn).1
      rw [← mul_assoc]
      refine le_trans ?_ this
      gcongr
      exact hinf _ s.2 m
    have h2 : max (d.logNormG (z * m)) (d.logNormG (d.inr n)) ≤
        2 * max (d.logNormModAG m) (d.logNormG (d.inr n)) := by
      have h3 := d.one_le_logNormG (d.inr n)
      have h4 := le_max_left (d.logNormModAG m) (d.logNormG (d.inr n))
      have h5 := le_max_right (d.logNormModAG m) (d.logNormG (d.inr n))
      exact max_le (by change d.logNormG (z * m) < _ at hzm; linarith) (by linarith)
    calc _ ≤ C₁ * max (d.logNormG (z * m)) (d.logNormG (d.inr n)) := (hσ _ hzM _ hn).2
      _ ≤ C₁ * (2 * (c₁⁻¹ * d.logNormModAG (m * d.inr n))) := by
          gcongr
          exact h2.trans (by gcongr; rwa [le_inv_mul_iff₀ hc₁])
      _ = _ := by simp only [K]; ring
  have hδz : modularCharacter (⟨z * m, d.flagLeviZ.isLevi.le hzM⟩ : ↥d.flagLeviZ.P) =
      modularCharacter (⟨(a : ↥d.G), d.flagLeviZ.isLevi.le a.2⟩ : ↥d.flagLeviZ.P) := by
    rw [show (⟨z * m, _⟩ : ↥d.flagLeviZ.P) = ⟨z, d.flagLeviZ.isLevi.le (d.AG_le_flagLeviZ_M hz)⟩ *
      (⟨a, d.flagLeviZ.isLevi.le a.2⟩ * ⟨d.baseToG g₀, d.flagLeviZ.isLevi.le (d.baseToG_mem g₀)⟩)
      from rfl, map_mul, map_mul, d.modularCharacter_flagLeviZ_baseToG, mul_one,
      TauCeti.modularCharacter_eq_one_of_mem_center (Subgroup.mem_center_iff.2 fun y =>
        Subtype.ext (hzc y.1)), one_mul]
  have hpt : ∀ n : ↥d.N, IW.xiHC (m * d.inr n) * (d.logNormModAG (m * d.inr n) ^ D')⁻¹ ≤
      K ^ D' * (IW.xiHC (z * m * d.inr n) * (d.logNormG (z * m * d.inr n) ^ D')⁻¹) := fun n => by
    have h1 : IW.xiHC (z * m * d.inr n) = IW.xiHC (m * d.inr n) := by
      rw [mul_assoc]
      exact IW.toIwasawaDecomp.xi_mul_left_of_central (IW.AG_le_P0 hz) hzc _
    rw [h1, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (inv_pow_le_of_le_mul
      (zero_lt_one.trans_le (d.isLogNorm_logNormModAG.one_le _))
      (zero_lt_one.trans_le (d.one_le_logNormG _)) (hlow n) D') (IW.toIwasawaDecomp.xi_nonneg _)
  calc _ ≤ ∫⁻ n : ↥d.N, ENNReal.ofReal (K ^ D') * ENNReal.ofReal
        (IW.xiHC (z * m * d.inr n) * (d.logNormG (z * m * d.inr n) ^ D')⁻¹) ∂haar :=
        lintegral_mono fun n => by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt n)
    _ ≤ ENNReal.ofReal (K ^ D') * ENNReal.ofReal _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (h ⟨z * m, hzM⟩ z a τ g₀ hz ha₁ ha₂ rfl)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), hδz, mul_assoc (K ^ D')]
        have h0 := IW₀.toIwasawaDecomp.xi_nonneg g₀
        have h1 := inv_anti₀ (pow_pos (zero_lt_one.trans_le (d.isLogNorm_logNormModAG.one_le m)) D)
          (pow_le_pow_left₀ (zero_le_one.trans (d.isLogNorm_logNormModAG.one_le m))
            (hinf z hz m) D)
        change 0 ≤ IW₀.xiHC g₀ at h0
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr

end GGPData

end GSpinGGP
