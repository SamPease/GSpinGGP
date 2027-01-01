/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.DiagCommute
import GSpinGGP.TraceFormula.CentralCharKer
import GSpinGGP.TraceFormula.KernelBound
import GSpinGGP.TraceFormula.SimpleRootChar

/-!
# The truncated cone

Let `𝒞 = A_G A₀⁺ A(F)` be the cone of the weak Cartan decomposition and `Δ_P` the simple roots of
`A_min` in `N`.

* `GGPData.exists_xiHC_le_xiHG_of_mem_cone`: `Ξ^G ≤ C Ξ^{H\G} σ_{H\G}^D` on `𝒞`.
* `GGPData.coneLE`: the set `𝒞_{≤ c}` of the `x ∈ 𝒞` with `|α(x)| ≤ c` for all `α ∈ Δ_P`.
* `GGPData.exists_subgroup_coneLE`: for `K'` open there is one compact open subgroup `K''` with
  `K'' x ⊆ ker(ξ) x K'` for all `x ∈ 𝒞_{≤ c}`.
* `GGPData.exists_xi_ne_one_of_mem_cone`: for `K'` open there is `c` such that for all
  `x ∈ 𝒞 ∖ 𝒞_{≤ c}` the character `ξ` is nontrivial on `H ∩ x K' x⁻¹`.

These are the steps of the proof of Beuzart-Plessis, Astérisque 418, Lemma 7.3.1, pp. 167-171, for
`F` non-archimedean.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology Module QuadraticMap
open scoped Pointwise

namespace GSpinGGP

namespace GGPData

open WeakCartan

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}
variable {n l : ℕ} {b : Module.Basis (Fin n) F d.V0} (hb : IsOrthoBasis d.Q0 b)
  (hf : IsFrame d.Q0 b (d.Q0 d.z00) l) (h0 : ∀ h, b ⟨0, h⟩ = d.z00)

/-! ## 1. `Ξ^G` on the cone -/

/-- The points of the cone lie in `P̄_min`. -/
theorem mem_jointP_of_mem_cone {x a : ↥d.G} {g₀ : ↥d.base.G} {τ : Fin d.r → Fˣ}
    (hx : x ∈ d.cone hb hf) (ha₁ : (d.Pbar a).1 = 1)
    (ha₂ : ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ) (hxa : x = a * d.baseToG g₀) :
    x ∈ jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0) := by
  obtain ⟨hg, -⟩ := inChamber_of_mem_cone h0 hx ha₁ ha₂ hxa
  exact hxa ▸ mul_mem (mem_jointP_of_torusZ ha₁ ha₂ _ _)
    ((baseToG_mem_jointP_iff _ _ _).2 (inv_mem_iff.1 ((coneLevi hb hf h0).isLevi.le hg)))

include h0 in
/-- **`Ξ^G ≤ C Ξ^{H\G} σ_{H\G}^D` on the cone** (Beuzart-Plessis, Astérisque 418, (7.3.2)): on
`P̄_min` the function `Ξ^G` is bounded by `δ^{-1/2}` up to logarithms, and `vol(H\H x C₀) ≤ c δ(x)`.
The real and complex case is the same statement. -/
theorem exists_xiHC_le_xiHG_of_mem_cone (IW : d.IwasawaDatum) {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ x ∈ d.cone hb hf,
      IW.xiHC x ≤ C * d.xiHG C₀ (d.mkHG x) * d.logNormHG (d.mkHG x) ^ D ∧
        d.logNormModAG x ≤ C * d.logNormHG (d.mkHG x) := by
  have : LocallyCompactSpace ↥(jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0)) :=
    (d.isClosed_whittB _ _).locallyCompactSpace
  obtain ⟨C₁, D, hC₁, h₁⟩ := exists_xiHC_le_sqrt_modularCharacter_inv IW
    (isFull_coneFW hb hf h0) ((isHypFrame_joint (isHypFrame_coneV hb hf)).isFull_flag d.nondeg_QV
      (anisotropic_joint (anisotropic_pairCompl hb hf)))
  obtain ⟨c, hc, h₂⟩ := exists_relVol_le_modularCharacter hb hf h0 hC₀
  obtain ⟨C₂, hC₂, h₃⟩ := d.logNormModAG_le_fiberInf_of_cone hb hf (fst_eq_zero_of_z00 h0)
  refine ⟨C₁ * (√c.toReal + 1) * (C₂ + 1) ^ D + C₂, D, by positivity, fun x hx => ?_⟩
  obtain ⟨a, g₀, τ, ha₁, ha₂, hxa⟩ := exists_eq_mul_baseToG_of_mem_cone hb hf hx
  have hxP := mem_jointP_of_mem_cone hb hf h0 hx ha₁ ha₂ hxa
  have hσ : d.logNormModAG x ≤ C₂ * d.logNormHG (d.mkHG x) := by
    obtain ⟨_, t, τ', -, ht, -, h'⟩ := hx
    rw [d.logNormHG_eq_fiberInf_logNormModAG]
    exact h₃ x τ' t ht h'
  have hσ₁ := d.one_le_logNormHG (d.mkHG x)
  have hσ₀ := d.isLogNorm_logNormModAG.nonneg x
  have hξ := d.xiHG_nonneg C₀ (d.mkHG x)
  -- `δ(x)^{-1/2} ≤ C Ξ^{H\G}(x)`
  have h₄ := sqrt_le_mul_xiHG hC₀' hc one_pos (modularCharacterFun_pos _)
    ((h₂ x hx a g₀ τ ha₁ ha₂ hxa hxP).trans_eq (by rw [inv_one, mul_one]; rfl))
  rw [NNReal.coe_one, Real.sqrt_one, mul_one] at h₄
  have hA : 0 ≤ C₁ * (√c.toReal + 1) * (C₂ + 1) ^ D := by positivity
  refine ⟨?_, hσ.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))⟩
  calc IW.xiHC x ≤ C₁ * √(modularCharacter
          (⟨x, hxP⟩ : ↥(jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0))) : ℝ)⁻¹ *
          d.logNormModAG x ^ D := h₁ ⟨x, hxP⟩
    _ ≤ C₁ * ((√c.toReal + 1) * d.xiHG C₀ (d.mkHG x)) *
          ((C₂ + 1) * d.logNormHG (d.mkHG x)) ^ D := by
        gcongr
        · exact h₄.trans (by gcongr; linarith)
        · exact hσ.trans (by gcongr; linarith)
    _ = C₁ * (√c.toReal + 1) * (C₂ + 1) ^ D *
          (d.xiHG C₀ (d.mkHG x) * d.logNormHG (d.mkHG x) ^ D) := by rw [mul_pow]; ring
    _ ≤ (C₁ * (√c.toReal + 1) * (C₂ + 1) ^ D + C₂) *
          (d.xiHG C₀ (d.mkHG x) * d.logNormHG (d.mkHG x) ^ D) := by gcongr; linarith
    _ = _ := by ring
/-! ## 2. The truncated cone -/

/-- The points `x` of the cone with `|α(x)| ≤ c` for all `α ∈ Δ_P`. -/
def coneLE (c : ℝ) : Set ↥d.G :=
  {x | ∃ (s t : List Fˣ) (τ : Fin d.r → Fˣ), InChamber n l 1 s ∧ InChamber n l 0 t ∧
    d.base.extZ ((d.Pbar x).1 : (Fin d.m → F) ≃ₗ[F] (Fin d.m → F)) = (multiTorus hb hf 1 s)⁻¹ ∧
    ((d.Pbar x).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ * d.extV0 (multiTorus hb hf 0 t)⁻¹ ∧
    NSimpleRootsLEWith c n τ t}

theorem coneLE_subset_cone (c : ℝ) : coneLE hb hf c ⊆ d.cone hb hf :=
  fun _ ⟨s, t, τ, hs, ht, h1, h2, _⟩ => ⟨s, t, τ, hs, ht, h1, h2⟩

/-- `𝒞_{≤ 1}` is the chamber `A_min⁺`. -/
theorem preimage_minConeSO : d.Pbar ⁻¹' d.minConeSO hb hf = coneLE hb hf 1 := by
  ext x
  refine (d.mem_minConeSO_iff hb hf).trans ?_
  simp only [coneLE, nSimpleRootsLEWith_one, Set.mem_ofPred_eq]

theorem coneLE_mono {c c' : ℝ} (h : c ≤ c') : coneLE hb hf c ⊆ coneLE hb hf c' := by
  rintro x ⟨s, t, τ, hs, ht, h1, h2, h3, h4⟩
  refine ⟨s, t, τ, hs, ht, h1, h2, fun i hi => (h3 i hi).trans (by gcongr), fun hr =>
    ⟨fun ht0 => ((h4 hr).1 ht0).trans h, fun ht0 => ⟨((h4 hr).2 ht0).1.trans (by gcongr),
      fun hn => (((h4 hr).2 ht0).2 hn).trans h⟩⟩⟩

/-- The Levi datum of `P̄_min` for the joint frame. -/
def jointLevi : d.FlagLeviDatum :=
  d.frameLevi (isHypFrame_coneW hb hf h0) (isHypFrame_joint (isHypFrame_coneV hb hf))

theorem jointLevi_P : (jointLevi hb hf h0).P =
    jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0) := rfl

theorem isFull_jointLevi_FV : (jointLevi hb hf h0).FV.IsFull :=
  (isHypFrame_joint (isHypFrame_coneV hb hf)).isFull_flag d.nondeg_QV
    (anisotropic_joint (anisotropic_pairCompl hb hf))

theorem isFull_jointLevi_FW : (jointLevi hb hf h0).FW.IsFull := isFull_coneFW hb hf h0

/-- `a(τ) z_{j+1} = τ_j z_{j+1}`. -/
private theorem torusZ_zV_add_one (τ : Fin d.r → Fˣ) (j : Fin d.r) :
    d.torusZ τ (d.zV ((j : ℤ) + 1)) = (τ j : F) • d.zV ((j : ℤ) + 1) := by
  rw [d.torusZ_zV τ (by rw [abs_le]; omega), ← d.torusCoeff_pos τ j]
  congr 3
  exact Fin.ext (by simp only; omega)

/-- `a(τ) z_{-(j+1)} = τ_j⁻¹ z_{-(j+1)}`. -/
private theorem torusZ_zV_neg (τ : Fin d.r → Fˣ) (j : Fin d.r) :
    d.torusZ τ (d.zV (-((j : ℤ) + 1))) = (τ j : F)⁻¹ • d.zV (-((j : ℤ) + 1)) := by
  rw [d.torusZ_zV τ (by rw [abs_le]; omega), ← Units.val_inv_eq_inv_val, ← d.torusCoeff_pos τ j,
    eq_inv_of_mul_eq_one_left (d.torusCoeff_mul_rev τ ⟨(-((j : ℤ) + 1) + d.r).toNat, by omega⟩)]
  congr 4
  exact Fin.ext (by simp only [Fin.val_rev]; omega)

/-- `(a(τ) (g ⊕ 1)) z_k = a(τ) z_k` for `k ≠ 0`. -/
private theorem torusZ_mul_extV0_zV (τ : Fin d.r → Fˣ) (g : d.V0 ≃ₗ[F] d.V0) {k : ℤ} (hk : k ≠ 0) :
    (d.torusZ τ * d.extV0 g) (d.zV k) = d.torusZ τ (d.zV k) := by
  rw [mul_apply_eq_comp, d.extV0_apply_of_fixed (by rw [d.pi0_zV hk, map_zero])]

private theorem torusZ_mul (τ τ' : Fin d.r → Fˣ) :
    d.torusZ τ * d.torusZ τ' = d.torusZ (τ * τ') := by
  refine LinearEquiv.ext fun v => Prod.ext rfl (funext fun i => ?_)
  have : d.torusCoeff (τ * τ') i = d.torusCoeff τ i * d.torusCoeff τ' i := by
    unfold torusCoeff; split_ifs <;> simp [mul_comm]
  simp only [mul_apply_eq_comp, torusZ_apply, this, Units.val_mul, mul_assoc]

/-- If `P(u) = a(τ) (m⁻¹ ⊕ 1)` with `m` in the split torus of the frame of `V₀`, then `u⁻¹` is
diagonal in the joint frame. -/
private theorem isDiag_inv_of_eq_torusZ_mul {u : GSpin d.QV} {t : List Fˣ} {τ : Fin d.r → Fˣ}
    (ht : t.length = numPairs l 0)
    (hu : specP d.QV u = d.torusZ τ * d.extV0 (multiTorus hb hf 0 t)⁻¹) :
    IsHypFrame.IsDiag d.QV ((pairCompl b l 0).map d.iota0Isom.toLinearMap)
      (jointE (pairE hf 0 ∘ Fin.rev)) (jointF (pairF hf 0 ∘ Fin.rev)) u⁻¹
      (Fin.append (revCoord ht) τ) := by
  have hu' : specP d.QV u⁻¹ = d.torusZ τ⁻¹ * d.extV0 (multiTorus hb hf 0 t) := by
    rw [map_inv, hu, mul_inv_rev, ← map_inv, inv_inv, torusZ_inv, torusZ_mul_extV0]
  have e0 : ∀ x : d.V0, specP d.QV u⁻¹ (d.iota0 x) = d.iota0 (multiTorus hb hf 0 t x) :=
    fun x => by rw [hu', mul_apply_eq_comp, extV0_iota0, torusZ_iota0]
  refine ⟨?_, fun i => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (e0 v).trans (congrArg d.iota0 ((multiTorus_mem_hypTorus hb hf 0 t).1 v hv))
  induction i using Fin.addCases with
  | left i =>
    rw [jointE_castAdd, jointF_castAdd, Fin.append_left, e0, e0, Units.val_inv_eq_inv_val]
    simp only [Function.comp_apply, multiTorus_apply_pairE hb hf ht,
      multiTorus_apply_pairF hb hf ht, map_smul]
    exact ⟨rfl, rfl⟩
  | right j =>
    rw [jointE_natAdd, jointF_natAdd, Fin.append_right, hu', map_smul,
      show -(j : ℤ) - 1 = -((j : ℤ) + 1) by ring, torusZ_mul_extV0_zV _ _ (by omega),
      torusZ_mul_extV0_zV _ _ (by omega), torusZ_zV_neg, torusZ_zV_add_one, Pi.inv_apply,
      Units.val_inv_eq_inv_val, inv_inv, smul_comm]
    exact ⟨rfl, rfl⟩

/-- The two components of `x⁻¹`, `x` in the cone, are diagonal in the frames of `W` and `V`. -/
private theorem isDiag_inv_of_mem_cone (h0 : ∀ h, b ⟨0, h⟩ = d.z00) {x : ↥d.G} {s t : List Fˣ}
    {τ : Fin d.r → Fˣ} (hs : s.length = numPairs l 1) (ht : t.length = numPairs l 0)
    (h1 : d.base.extZ ((d.Pbar x).1 : (Fin d.m → F) ≃ₗ[F] (Fin d.m → F)) =
      (multiTorus hb hf 1 s)⁻¹)
    (h2 : ((d.Pbar x).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ * d.extV0 (multiTorus hb hf 0 t)⁻¹) :
    IsHypFrame.IsDiag d.QW (orthFrame d.QW (eW hf) (fW hf)) (eW hf ∘ Fin.rev) (fW hf ∘ Fin.rev)
        (d.fst x⁻¹) (revCoord hs) ∧
      IsHypFrame.IsDiag d.QV ((pairCompl b l 0).map d.iota0Isom.toLinearMap)
        (jointE (pairE hf 0 ∘ Fin.rev)) (jointF (pairF hf 0 ∘ Fin.rev)) (d.snd x⁻¹)
        (Fin.append (revCoord ht) τ) :=
  ⟨map_inv d.fst x ▸ isDiag_inv_of_extZ_eq h0 hs h1,
    map_inv d.snd x ▸ isDiag_inv_of_eq_torusZ_mul hb hf ht h2⟩

include h0 in
/-- **The inverses of the points of `𝒞_{≤ 1}` lie in the closed positive chamber of `P̄_min`.** -/
theorem inChamber_of_mem_coneLE_one {x : ↥d.G} (hx : x ∈ coneLE hb hf 1) :
    ∃ hg : x⁻¹ ∈ (jointLevi hb hf h0).M, (jointLevi hb hf h0).InChamber ⟨x⁻¹, hg⟩ := by
  obtain ⟨s, t, τ, hs, ht, h1, h2, h3⟩ := hx
  obtain ⟨hW, hV⟩ := isDiag_inv_of_mem_cone hb hf h0 hs.1 ht.1 h1 h2
  obtain ⟨r1, r2, r3⟩ := (nRootsLE_iff hf.lt ht).2 ((nSimpleRootsLEWith_one τ t).1 h3)
  have hFV := isHypFrame_joint (isHypFrame_coneV hb hf)
  have hg : x⁻¹ ∈ (jointLevi hb hf h0).M := Subgroup.mem_inf.2
    ⟨Subgroup.mem_comap.2 (hW.mem_flagLevi (isHypFrame_coneW hb hf h0) _),
      Subgroup.mem_comap.2 (hV.mem_flagLevi hFV _)⟩
  refine ⟨hg, ?_, ?_⟩
  · exact (isHypFrame_coneW hb hf h0).inFactorChamber_of_rel d.nondeg ⟨_, hg.1⟩ hW
      (rel_revCoord hs) fun h i => hs.2.2 (hs.1 ▸ lt_of_orthFrame_ne_bot h0 hb h) _
        (List.getElem_mem _)
  refine hFV.inFactorChamber_of_rel d.nondeg_QV ⟨_, hg.2⟩ hV (fun i j hij => ?_) fun h i => ?_
  · -- the roots in `V₀`, the roots between `V₀` and the `z_k`, and those between the `z_k`
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_left]
        exact rel_revCoord ht i j (Fin.lt_def.2 (Fin.lt_def.1 hij))
      | right j =>
        rw [Fin.append_left, Fin.append_right, ← norm_mul]
        exact r2 j _ (List.getElem_mem _)
    | right i =>
      induction j using Fin.addCases with
      | left j => simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij; omega
      | right j =>
        rw [Fin.append_right, Fin.append_right, mul_comm, ← norm_mul]
        exact r1 i j (Fin.lt_def.2 (Nat.add_lt_add_iff_left.1 (Fin.lt_def.1 hij)))
  · have hn : 2 * numPairs l 0 < n := lt_of_pairCompl_ne_bot fun h' => h (by
      rw [h', Submodule.map_bot])
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact ht.2.2 (by rw [ht.1, zero_add]; exact hn) _ (List.getElem_mem _)
    | right i => rw [Fin.append_right]; exact r3 (by rw [ht.1]; exact hn) i

include h0 in
/-- **The elements of the Levi subgroup of `P̄_min` close to `1` commute with the whole cone.** -/
theorem exists_nhds_commute_of_mem_cone :
    ∃ V ∈ 𝓝 (1 : ↥d.G), ∀ x ∈ d.cone hb hf, ∀ m ∈ (jointLevi hb hf h0).M, m ∈ V →
      x⁻¹ * m * x = m := by
  obtain ⟨U₁, hU₁, H₁⟩ := (isHypFrame_coneW hb hf h0).exists_nhds_commute_of_isDiag d.nondeg
  obtain ⟨U₂, hU₂, H₂⟩ := (isHypFrame_joint (isHypFrame_coneV hb hf)).exists_nhds_commute_of_isDiag
    d.nondeg_QV
  refine ⟨d.fst ⁻¹' U₁ ∩ d.snd ⁻¹' U₂, Filter.inter_mem
    (d.continuous_fst.continuousAt.preimage_mem_nhds (by rwa [map_one]))
    (d.continuous_snd.continuousAt.preimage_mem_nhds (by rwa [map_one])), ?_⟩
  rintro x ⟨s, t, τ, hs, ht, h1, h2⟩ m hm ⟨hm₁, hm₂⟩
  obtain ⟨hW, hV⟩ := isDiag_inv_of_mem_cone hb hf h0 hs.1 ht.1 h1 h2
  have h3 : x⁻¹ * m = m * x⁻¹ := d.G_ext
    (by rw [map_mul, map_mul]; exact H₁ _ _ hW _ hm.1 hm₁)
    (by rw [map_mul, map_mul]; exact H₂ _ _ hV _ hm.2 hm₂)
  rw [h3, inv_mul_cancel_right]

/-- **A fixed element of `A(F)` carries `𝒞_{≤ c}` into `𝒞_{≤ 1}`.** -/
theorem exists_torus_mul_mem_coneLE_one {c : ℝ} (hc : 1 ≤ c) :
    ∃ a₀ : ↥d.G, ∀ x ∈ coneLE hb hf c, x * a₀ ∈ coneLE hb hf 1 := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨ϖ, hϖ0, hϖ⟩ := NormedField.exists_norm_lt F (inv_pos.2 hc0)
  have hcϖ : c * ‖ϖ‖ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hϖ.le hc0.le
    rwa [mul_inv_cancel₀ hc0.ne'] at this
  let p : Fˣ := Units.mk0 ϖ (norm_pos_iff.1 hϖ0)
  let τ₀ : Fin d.r → Fˣ := fun i => p ^ ((i : ℕ) + 1)
  obtain ⟨a₀, ha₀⟩ := d.Pbar_surjective (1, ⟨d.torusZ τ₀, d.torusZ_mem_SOGrp τ₀⟩)
  refine ⟨a₀, ?_⟩
  rintro x ⟨s, t, τ, hs, ht, h1, h2, h3, h4⟩
  refine ⟨s, t, τ * τ₀, hs, ht, ?_, ?_, fun i hi => ?_, fun hr => ?_⟩
  · rw [map_mul, ha₀, Prod.fst_mul, mul_one]; exact h1
  · rw [map_mul, ha₀, Prod.snd_mul, Subgroup.coe_mul, h2, mul_assoc, ← torusZ_mul_extV0,
      ← mul_assoc, torusZ_mul]
  · have h := h3 i hi
    simp only [Pi.mul_apply, Units.val_mul, norm_mul, τ₀, Units.val_pow_eq_pow_val, norm_pow, p,
      Units.val_mk0, one_mul]
    calc _ ≤ c * ‖(τ ⟨i, by omega⟩ : F)‖ * ‖ϖ‖ ^ (i + 1 + 1) := by gcongr
      _ = c * ‖ϖ‖ * (‖(τ ⟨i, by omega⟩ : F)‖ * ‖ϖ‖ ^ (i + 1)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hcϖ
  · have hτ : ((τ * τ₀) ⟨0, hr⟩ : F) = τ ⟨0, hr⟩ * ϖ := by simp [τ₀, p]
    have key : ∀ {A B : ℝ}, 0 ≤ B → A ≤ c * B → A * ‖ϖ‖ ≤ B := fun {A B} hB h => by
      calc A * ‖ϖ‖ ≤ c * B * ‖ϖ‖ := by gcongr
        _ = c * ‖ϖ‖ * B := by ring
        _ ≤ B := mul_le_of_le_one_left hB hcϖ
    simp only [hτ, norm_mul, one_mul]
    refine ⟨fun ht0 => key zero_le_one (by rw [mul_one]; exact (h4 hr).1 ht0), fun ht0 =>
      ⟨key (norm_nonneg _) ((h4 hr).2 ht0).1, fun hn => ?_⟩⟩
    have h := ((h4 hr).2 ht0).2 hn
    rw [norm_mul] at h
    rw [mul_right_comm]
    exact key zero_le_one (by rwa [mul_one])

include h0 in
/-- **Conjugation by `x⁻¹`, `x ∈ 𝒞_{≤ c}`, is equicontinuous at `1` on `P̄_min`**: it is trivial on
the small elements of the Levi subgroup, and contracting on the unipotent radical. -/
theorem exists_conj_inv_mem_nhds_of_mem_coneLE (c : ℝ) {V : Set ↥d.G} (hV : V ∈ 𝓝 1) :
    ∃ V' ∈ 𝓝 (1 : ↥d.G), ∀ x ∈ coneLE hb hf c,
      ∀ p ∈ jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0), p ∈ V' → x⁻¹ * p * x ∈ V := by
  set L := jointLevi hb hf h0
  obtain ⟨a₀, ha₀⟩ := exists_torus_mul_mem_coneLE_one hb hf (le_max_right c 1)
  have hV₁ : (fun g => a₀ * g * a₀⁻¹) ⁻¹' V ∈ 𝓝 (1 : ↥d.G) :=
    (show Continuous fun g => a₀ * g * a₀⁻¹ by fun_prop).continuousAt.preimage_mem_nhds
      (by simpa using hV)
  obtain ⟨B, hB, hBV⟩ := exists_nhds_one_split hV₁
  obtain ⟨V₁, hV₁', h₁⟩ := L.opp.exists_nhds_conj_mem_of_mem_chamber
    (L.isFull_opp_FW (isFull_jointLevi_FW hb hf h0))
    (L.isFull_opp_FV (isFull_jointLevi_FV hb hf h0)) hB
  obtain ⟨V₂, hV₂, h₂⟩ := exists_nhds_commute_of_mem_cone hb hf h0
  obtain ⟨V', hV', h₃⟩ := L.exists_nhds_eq_mul
    (Filter.inter_mem hB (Filter.inter_mem hV₁' hV₂))
  refine ⟨V', hV', fun x hx p hp hpV => ?_⟩
  have hy := ha₀ x (coneLE_mono hb hf (le_max_left c 1) hx)
  set y := x * a₀
  obtain ⟨m, hm, ⟨hmB, -, hmV⟩, u, hu, ⟨-, huV, -⟩, rfl⟩ := h₃ p hp hpV
  obtain ⟨hg, hch⟩ := inChamber_of_mem_coneLE_one hb hf h0 hy
  have h4 := h₁ ⟨_, L.opp_M.symm ▸ L.M.inv_mem hg⟩ (FlagLeviDatum.InChamber.opp_inv L hch) u
    (L.opp_opp_U.symm ▸ hu) huV
  simp only [inv_inv] at h4
  have h5 := hBV m hmB _ h4
  have h6 := h₂ y (coneLE_subset_cone hb hf 1 hy) m hm hmV
  have e : x⁻¹ * (m * u) * x = a₀ * (m * (y⁻¹ * u * y)) * a₀⁻¹ := by
    conv_rhs => rw [← h6]
    simp only [y]; group
  rw [e]
  exact h5

/-- `ξ` is trivial near `1`. -/
theorem isOpen_setOf_xi_eq_one (ψ : NontrivialAddChar F) :
    IsOpen {h : ↥d.H | d.xi ψ.toAddChar h = 1} := by
  have : T2Space ↥d.G := subgroup_t2Space F d.ambient d.G
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have : LocallyCompactSpace ↥d.H := d.isClosed_H_in_G.locallyCompactSpace
  let χ : ↥d.H →ₜ* Circle :=
    { toFun := fun h => ψ.toAddChar (d.lam h)
      map_one' := by rw [lam_one, AddChar.map_zero_eq_one]
      map_mul' := fun h h' => by rw [lam_mul, AddChar.map_add_eq_mul]
      continuous_toFun := ψ.continuous.comp d.continuous_lam }
  convert isOpen_ker_circle χ using 1
  ext h
  exact Circle.coe_eq_one

include h0 in
/-- **One compact open subgroup for the whole truncated cone**: `K'' x ⊆ ker(ξ) x K'` for all
`x ∈ 𝒞_{≤ c}` (Beuzart-Plessis, Astérisque 418, proof of Lemma 7.3.1, pp. 168-169). -/
theorem exists_subgroup_coneLE (ψ : NontrivialAddChar F) (c : ℝ) {K' : Subgroup ↥d.G}
    (hK' : IsOpen (K' : Set ↥d.G)) :
    ∃ K'' : Subgroup ↥d.G, IsOpen (K'' : Set ↥d.G) ∧ IsCompact (K'' : Set ↥d.G) ∧
      ∀ x ∈ coneLE hb hf c, ∀ k ∈ K'', ∃ h : ↥d.H, d.xi ψ.toAddChar h = 1 ∧
        ∃ k' ∈ K', k * x = h * x * k' := by
  have : T2Space ↥d.G := subgroup_t2Space F d.ambient d.G
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨V₁, hV₁, h₁⟩ := exists_conj_inv_mem_nhds_of_mem_coneLE hb hf h0 c
    (hK'.mem_nhds K'.one_mem)
  have h := (isOpen_setOf_xi_eq_one (d := d) ψ).mem_nhds (d.xi_one ψ.toAddChar)
  rw [nhds_subtype_eq_comap] at h
  obtain ⟨V₂, hV₂, h₂⟩ := Filter.mem_comap.1 h
  obtain ⟨K'', hK₁, hK₂, hK₃⟩ := exists_compactOpenSubgroup_subset _
    (Subgroup.inter_mul_inter_mem_nhds_one d.isClosed_H_in_G (d.isClosed_whittB _ _)
      (isOpen_H_mul_jointP hb hf h0) (Filter.inter_mem hV₁ hV₂))
  refine ⟨K'', hK₁, hK₂, fun x hx k hk => ?_⟩
  obtain ⟨y, ⟨hy, -, hyV⟩, p, ⟨hp, hpV, -⟩, rfl⟩ := hK₃ hk
  exact ⟨⟨y, hy⟩, h₂ (a := ⟨y, hy⟩) hyV, _, h₁ x hx p hp hpV, by group⟩

/-! ## 3. Points off the truncated cone -/

/-- For a root subgroup `u` in `N` with `λ(u(t)) = t`: if `x⁻¹ u(t) x = u(α⁻¹ t)` with `|α|` large
then `ξ` is nontrivial on `H ∩ x K' x⁻¹`. -/
private theorem exists_xi_ne_one_of_conj (ψ : NontrivialAddChar F) {K' : Subgroup ↥d.G}
    (hK' : IsOpen (K' : Set ↥d.G)) {u : F → d.N} (hu : Continuous u) (hu0 : u 0 = 1)
    (hlam : ∀ (t : F) (h : d.H), d.nPart h = u t → d.lam h = t) :
    ∃ c : ℝ, ∀ (x : ↥d.G) (α : F), c < ‖α‖ →
      (∀ t : F, (d.snd x)⁻¹ * (u t : GSpin d.QV) * d.snd x = u (α⁻¹ * t)) →
      ∃ h : ↥d.H, d.xi ψ.toAddChar h ≠ 1 ∧ x⁻¹ * (h : ↥d.G) * x ∈ K' := by
  obtain ⟨t, ht⟩ := d.exists_xi_ne_one hlam ψ.ne_one
  have h1 : Continuous fun s => d.inr (u s) :=
    d.continuous_inr.comp (continuous_subtypeVal.comp hu)
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.1 (h1.continuousAt.preimage_mem_nhds (x := 0)
    (hK'.mem_nhds (by rw [hu0, Subgroup.coe_one, map_one]; exact K'.one_mem)))
  refine ⟨‖t‖ / δ, fun x α hα hx => ⟨_, ht, ?_⟩⟩
  have hα0 : 0 < ‖α‖ := (div_nonneg (norm_nonneg t) hδ.le).trans_lt hα
  have h2 := hδK (show α⁻¹ * t ∈ Metric.ball 0 δ by
    rw [mem_ball_zero_iff, norm_mul, norm_inv, inv_mul_lt_iff₀ hα0]
    exact (div_lt_iff₀ hδ).1 hα)
  rw [Set.mem_preimage, ← hx t] at h2
  have e : x⁻¹ * d.inr (u t) * x = d.inr ((d.snd x)⁻¹ * (u t : GSpin d.QV) * d.snd x) :=
    d.G_ext (show (d.fst x)⁻¹ * 1 * d.fst x = 1 by rw [mul_one, inv_mul_cancel]) rfl
  exact e ▸ h2

section Roots

variable (d) (ψ : NontrivialAddChar F) {K' : Subgroup ↥d.G} (hK' : IsOpen (K' : Set ↥d.G))
include hK'

/-- The roots `z_i ↦ z_{i+1}` of `Δ_P`. -/
private theorem exists_xi_ne_one_step : ∃ c : ℝ, ∀ (i : ℕ) (hi : i + 1 < d.r) (x : ↥d.G)
    (τ : Fin d.r → Fˣ) (g : d.V0 ≃ₗ[F] d.V0), specP d.QV (d.snd x) = d.torusZ τ * d.extV0 g →
    c < ‖(τ ⟨i + 1, hi⟩ : F) / (τ ⟨i, by omega⟩ : F)‖ →
    ∃ h : ↥d.H, d.xi ψ.toAddChar h ≠ 1 ∧ x⁻¹ * (h : ↥d.G) * x ∈ K' := by
  have H : ∀ i : Fin (d.r - 1), ∃ c : ℝ, ∀ (x : ↥d.G) (τ : Fin d.r → Fˣ) (g : d.V0 ≃ₗ[F] d.V0),
      specP d.QV (d.snd x) = d.torusZ τ * d.extV0 g →
      c < ‖(τ ⟨i + 1, by omega⟩ : F) / (τ ⟨i, by omega⟩ : F)‖ →
      ∃ h : ↥d.H, d.xi ψ.toAddChar h ≠ 1 ∧ x⁻¹ * (h : ↥d.G) * x ∈ K' := fun i => by
    obtain ⟨u, hu, hu0, -, hlam, hconj⟩ := d.exists_rootSubgroup_step (i := i + 1) (by omega)
    obtain ⟨c, hc⟩ := exists_xi_ne_one_of_conj ψ hK' hu hu0 hlam
    refine ⟨c, fun x τ g hx hα => hc x _ hα fun t => ?_⟩
    rw [inv_div]
    refine hconj (d.snd x) (τ ⟨i, by omega⟩) (τ ⟨i + 1, by omega⟩) ?_ ?_ t
    · rw [hx, torusZ_mul_extV0_zV _ _ (by omega)]
      exact torusZ_zV_add_one τ ⟨i + 1, by omega⟩
    · rw [hx, torusZ_mul_extV0_zV _ _ (by omega)]
      exact torusZ_zV_neg τ ⟨i, by omega⟩
  choose c hc using H
  obtain ⟨C, hC⟩ := Finite.exists_le c
  exact ⟨C, fun i hi x τ g hx hα => hc ⟨i, by omega⟩ x τ g hx ((hC _).trans_lt hα)⟩

/-- The root of `Δ_P` at the junction with `V₀`, for `V₀` anisotropic. -/
private theorem exists_xi_ne_one_nil (hr : 0 < d.r) : ∃ c : ℝ, ∀ (x : ↥d.G) (τ : Fin d.r → Fˣ),
    specP d.QV (d.snd x) = d.torusZ τ * d.extV0 (multiTorus hb hf 0 [])⁻¹ →
    c < ‖(τ ⟨0, hr⟩ : F)‖ →
    ∃ h : ↥d.H, d.xi ψ.toAddChar h ≠ 1 ∧ x⁻¹ * (h : ↥d.G) * x ∈ K' := by
  obtain ⟨u, hu, hu0, -, hlam, hconj⟩ := d.exists_rootSubgroup_iota0 hr (x := d.z00) (by
    rw [← quad_eq_bform, d.Q0_z00]; exact d.ν.ne_zero)
  obtain ⟨c, hc⟩ := exists_xi_ne_one_of_conj ψ hK' hu hu0 hlam
  refine ⟨c, fun x τ hx hα => hc x _ hα fun t => ?_⟩
  simpa using hconj (d.snd x) τ _ 1 hx (by simp) t

include h0 in
/-- The roots of `Δ_P` at the junction with `V₀`, for `V₀` isotropic. -/
private theorem exists_xi_ne_one_cons (hr : 0 < d.r) (hl : 1 ≤ l) :
    ∃ c : ℝ, ∀ (x : ↥d.G) (τ : Fin d.r → Fˣ) (t₀ : Fˣ) (ts : List Fˣ),
      specP d.QV (d.snd x) = d.torusZ τ * d.extV0 (multiTorus hb hf 0 (t₀ :: ts))⁻¹ →
      (c < ‖(τ ⟨0, hr⟩ : F) * (t₀ : F)⁻¹‖ ∨ c < ‖(τ ⟨0, hr⟩ : F) * t₀‖) →
      ∃ h : ↥d.H, d.xi ψ.toAddChar h ≠ 1 ∧ x⁻¹ * (h : ↥d.G) * x ∈ K' := by
  obtain ⟨u, hu, hu0, -, hlam, hconj⟩ := d.exists_rootSubgroup_frame_add hb hf h0 hr hl
  obtain ⟨u', hu', hu0', -, hlam', hconj'⟩ := d.exists_rootSubgroup_frame_sub hb hf h0 hr hl
  obtain ⟨c, hc⟩ := exists_xi_ne_one_of_conj ψ hK' hu hu0 hlam
  obtain ⟨c', hc'⟩ := exists_xi_ne_one_of_conj ψ hK' hu' hu0' hlam'
  refine ⟨max c c', fun x τ t₀ ts hx hα => ?_⟩
  rcases hα with hα | hα
  · exact hc x _ ((le_max_left _ _).trans_lt hα) (hconj (d.snd x) τ t₀ ts hx)
  · exact hc' x _ ((le_max_right _ _).trans_lt hα) (hconj' (d.snd x) τ t₀ ts hx)

end Roots

include h0 in
/-- **Off the truncated cone `ξ` is nontrivial on `H ∩ x K' x⁻¹`** (Beuzart-Plessis, Astérisque 418,
proof of Lemma 7.3.1, p. 168). -/
theorem exists_xi_ne_one_of_mem_cone (ψ : NontrivialAddChar F) {K' : Subgroup ↥d.G}
    (hK' : IsOpen (K' : Set ↥d.G)) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ x ∈ d.cone hb hf, x ∉ coneLE hb hf c →
      ∃ h : ↥d.H, d.xi ψ.toAddChar h ≠ 1 ∧ x⁻¹ * (h : ↥d.G) * x ∈ K' := by
  obtain ⟨C₁, hC₁⟩ := exists_xi_ne_one_step d ψ hK'
  have key : ∀ {p : Prop} {P : ℝ → p → Prop}, (∀ h, ∃ c, P c h) → ∃ c, ∀ h, P c h :=
    fun {p P} H => by
      by_cases h : p
      · exact (H h).imp fun c hc _ => hc
      · exact ⟨0, fun h' => absurd h' h⟩
  obtain ⟨C₂, hC₂⟩ := key fun hr => exists_xi_ne_one_nil d hb hf ψ hK' hr
  obtain ⟨C₃, hC₃⟩ := key fun hr : 0 < d.r ∧ 1 ≤ l =>
    exists_xi_ne_one_cons d hb hf h0 ψ hK' hr.1 hr.2
  refine ⟨max 1 (max C₁ (max C₂ C₃)), le_max_left _ _, ?_⟩
  rintro x ⟨s, t, τ, hs, ht, h1, h2⟩ hx
  have hc₁' : C₁ ≤ max 1 (max C₁ (max C₂ C₃)) := by simp
  have hc₂' : C₂ ≤ max 1 (max C₁ (max C₂ C₃)) := by simp
  have hc₃' : C₃ ≤ max 1 (max C₁ (max C₂ C₃)) := by simp
  generalize max 1 (max C₁ (max C₂ C₃)) = c at hx hc₁' hc₂' hc₃'
  by_contra hne
  refine hx ⟨s, t, τ, hs, ht, h1, h2, fun i hi => ?_, fun hr => ⟨?_, fun ht0 => ?_⟩⟩
  · by_contra h
    refine hne (hC₁ i hi x τ _ h2 (hc₁'.trans_lt ?_))
    rw [norm_div, lt_div_iff₀ (norm_pos_iff.2 (Units.ne_zero _))]
    exact not_le.1 h
  · rintro rfl
    by_contra h
    exact hne (hC₂ hr x τ h2 (hc₂'.trans_lt (not_le.1 h)))
  · have hl : 1 ≤ l := by
      have := ht.1
      simp only [numPairs] at this
      omega
    obtain ⟨t₀, ts, rfl⟩ := List.exists_cons_of_length_pos ht0
    rw [List.getElem_cons_zero]
    refine ⟨?_, fun _ => ?_⟩
    · by_contra h
      refine hne (hC₃ ⟨hr, hl⟩ x τ t₀ ts h2 (.inl (hc₃'.trans_lt ?_)))
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, lt_div_iff₀ (norm_pos_iff.2 (Units.ne_zero _))]
      exact not_le.1 h
    · by_contra h
      exact hne (hC₃ ⟨hr, hl⟩ x τ t₀ ts h2 (.inr (hc₃'.trans_lt (not_le.1 h))))

end GGPData

end GSpinGGP
