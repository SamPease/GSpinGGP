/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.TxChiAudit
import GSpinGGP.Sanity.XiIntegral
import GSpinGGP.TraceFormula.ChiProjSchwartz

/-!
# Checks of the surjectivity of `P_χ : 𝒞(G(F)) → 𝒞(A_G(F)\G(F), χ⁻¹)`

* `exists_lt_logNormG_AG`: `σ_G` is unbounded on `A_G(F)`, for every GGP datum.
* `not_localIsSchwartz_of_mem_HCSchwartzChi`: a nonzero `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)` is not in
  `𝒞(G(F))`, so a preimage of `f` under `P_χ` is never `f` itself or a multiple of it.
* `exists_chiProj_testChi`: for the central character `testChi`, whose restriction to the scalars of
  `GSpin(W)` is a character `η` with `η(c₀) = i`, there are a compact open subgroup `K'` and a
  bi-`K'`-invariant `f₀ ∈ 𝒞(G(F))` with `P_χ f₀ ∈ 𝒞(A_G(F)\G(F), χ⁻¹)`, `P_χ f₀(1) = 1` and
  `P_χ f₀(c₀) = -i`.  So the theorem applies to a nonzero function with a nontrivial `χ`, on every
  datum.  In particular `P_χ f₀ ∉ 𝒞(G(F))`, so `P_χ f₀ ≠ f₀`.
-/

noncomputable section

open Topology

namespace GSpinGGP.ChiProjSchwartzAudit

open GGPData Sanity

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- `σ_G` is unbounded on `A_G(F)`. -/
theorem exists_lt_logNormG_AG (B : ℝ) : ∃ a : ↥d.AG, B < d.logNormG a := by
  by_contra! h
  -- `|det g_W|` is bounded on the compact set `{σ_G ≤ B}`, and is `|c|^N` at the scalar `(c, 1)`
  obtain ⟨M, hM⟩ := (isCompact_logNorm_le (F := F) d.isClosed_G B).exists_bound_of_continuousOn
    (f := fun g : ↥d.G => ((detChar d.QW (d.fst g) : Fˣ) : F))
    ((continuous_detChar d.QW).comp d.continuous_fst).continuousOn
  obtain ⟨x, hx⟩ := NormedField.exists_lt_norm F (max M 1)
  have hx1 : 1 < ‖x‖ := (le_max_right _ _).trans_lt hx
  let c : Fˣ := Units.mk0 x (norm_pos_iff.1 (one_pos.trans hx1))
  have h1 := hM (d.scalarPair c 1) (h ⟨_, d.scalarPair_mem_AG c 1⟩)
  rw [show d.fst (d.scalarPair c 1) = scalarGSpin d.QW c from rfl, detChar_scalarGSpin,
    norm_pow] at h1
  exact (((le_max_left M 1).trans_lt hx).trans_le
    (le_self_pow₀ hx1.le (finrank_cliffordAlgebra_ne_zero d.QW))).not_ge h1

/-- A nonzero function in `𝒞(A_G(F)\G(F), χ⁻¹)` is not in `𝒞(G(F))`. -/
theorem not_localIsSchwartz_of_mem_HCSchwartzChi {χ : CentralCharOn d} {IW : d.IwasawaDatum}
    {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) (hf0 : f ≠ 0) :
    ¬ LocalIsSchwartz F IW.xiHC d.logNormG f := by
  intro h
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hf0
  have hpos : 0 < ‖f g‖ * (IW.xiHC g)⁻¹ :=
    mul_pos (norm_pos_iff.2 hg) (inv_pos.2 (IW.toIwasawaDecomp.xi_pos g))
  obtain ⟨M, hM⟩ := (localIsSchwartz_iff.1 h).2 1
  obtain ⟨a, ha⟩ := exists_lt_logNormG_AG (d := d) (M / (‖f g‖ * (IW.xiHC g)⁻¹) + d.logNormG g)
  have h1 : ‖f (a * g)‖ * (IW.xiHC (a * g))⁻¹ * d.logNormG (a * g) ^ 1 ≤ M := hM ⟨a * g, rfl⟩
  rw [hf.1 a g, norm_mul, Circle.norm_coe, one_mul, pow_one,
    show IW.xiHC (a * g) = IW.xiHC g from IW.toIwasawaDecomp.xi_mul_left_of_central
      (IW.AG_le_P0 a.property) (Subgroup.mem_center_iff.1 (d.AG_le_center a.property)) g,
    mul_comm, ← le_div_iff₀ hpos] at h1
  linarith [d.isLogNorm_logNormG.le_mul_add (a : ↥d.G) g]

/-- A nonzero value of `P_χ` on `𝒞(G(F))`, for a nontrivial `χ`, on every datum.  The values of
`P_χ f₀` at `1` and `c₀` and its `χ⁻¹`-equivariance exclude `P_χ f₀ = f₀`, since a nonzero function
in `𝒞(A_G(F)\G(F), χ⁻¹)` is not in `𝒞(G(F))`.

The function `P_χ f₀` of the proof has compact support modulo `A_G(F)`. -/
theorem exists_chiProj_testChi (IW : d.IwasawaDatum) :
    ∃ (K' : Subgroup ↥d.G) (f₀ : ↥d.G → ℂ), IsOpen (K' : Set ↥d.G) ∧ IsCompact (K' : Set ↥d.G) ∧
      LocalIsSchwartz F IW.xiHC d.logNormG f₀ ∧ IsBiInvariant K' f₀ ∧
      chiProj d (testChi d) f₀ ∈ d.HCSchwartzChi (testChi d) IW ∧
      chiProj d (testChi d) f₀ 1 = 1 ∧
      chiProj d (testChi d) f₀ (d.scalarPair (testUnit F) 1) = -Complex.I ∧
      chiProj d (testChi d) f₀ ≠ f₀ := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨U, hU, hUχ⟩ := mem_nhds_subtype _ _ _ |>.1 (testChi d).eventually_eq_one
  obtain ⟨K₁, ho, hc, hsub⟩ := exists_compactOpenSubgroup_subset _ hU
  obtain ⟨f, hf, hfa, -⟩ := exists_hcSchwartzChi_on_AG_mul (testChi d) IW ho hc
    fun a ha => hUχ (hsub ha)
  obtain ⟨⟨K', hK'o, hK'c, hK'⟩, -⟩ := (d.mem_HCSchwartzChi_iff _).1 hf
  obtain ⟨f₀, h1, h2, h3⟩ := exists_chiProj_eq_of_isBiInvariant d _ hf hK'c hK'
  have hf1 : f 1 = 1 := by
    rw [hfa 1 1 (by simp)]
    simp
  refine ⟨K', f₀, hK'o, hK'c, h1, h2, h3 ▸ hf, h3 ▸ hf1, ?_, fun h => ?_⟩
  · rw [h3, hfa ⟨_, d.scalarPair_mem_AG (testUnit F) 1⟩ _ (by simp),
      ← CentralCharOn.chiW_apply, testChi_chiW, testEta_testUnit_inv]
  · refine not_localIsSchwartz_of_mem_HCSchwartzChi hf (fun h0 => ?_) (h3.symm.trans h ▸ h1)
    simp [h0] at hf1

end GSpinGGP.ChiProjSchwartzAudit
