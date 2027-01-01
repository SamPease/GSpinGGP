/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.InvariantForm
import GSpinGGP.HarmonicAnalysis.TemperedCoefficient
import GSpinGGP.TraceFormula.TruncatedCone

/-!
# Growth of tempered forms (Thesis Lemma 9.2.6)

Let `Ξ^{H\G}` and `σ_{H\G}` be the function `xiHG` and the log-norm of `H(F)\G(F)/A_G(F)`.

* `GGPData.exists_norm_form_le` (Thesis Lemma 9.2.6(i)): for `π` tempered and `ℓ ∈ Hom_H(π^∞, ξ)`,
  `|ℓ(π(x)e)| ≤ ν(e) Ξ^{H\G}(x) σ_{H\G}(x)^m` with a continuous seminorm `ν` on `π^∞`.

This file treats `F` non-archimedean.  A continuous seminorm on `π^∞` is then given by one constant
for each compact open subgroup `K'`, the bound on `π^{K'}` being linear in `‖e‖`; the exponent `m`
does not depend on `K'`.

The proof is that of Beuzart-Plessis, Astérisque 418, Lemma 7.3.1, pp. 167-171.  By the weak Cartan
decomposition `x` may be taken in the cone.  Off the truncated cone the value is `0`, because `ξ` is
nontrivial on the elements of `H` that fix `π(x)e`.  On the truncated cone `ℓ` may be replaced by
the inner product with a fixed smooth vector, and matrix coefficients are bounded by `Ξ^G`.

The real counterpart is the case `F = ℝ` of the same lemma, pp. 169-171: `ℓ` is continuous and `ν`
is a continuous seminorm, and vanishing and averaging are replaced by an element `u ∈ 𝒰(𝔫)` with
`dξ(u) = 1` and elliptic regularity.  Only `F = ℝ` is printed; the same argument is expected over
`ℂ`.
-/

noncomputable section

open MeasureTheory Topology Module QuadraticMap
open scoped InnerProductSpace Pointwise

namespace GSpinGGP

namespace GGPData

open WeakCartan

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-! ## 1. Reduction to the cone -/

/-- For `S` compact and `K'` open there is a compact open subgroup contained in all `k K' k⁻¹`,
`k ∈ S`. -/
private theorem exists_compactOpen_conj_mem {S : Set ↥d.G} (hS : IsCompact S) {K' : Subgroup ↥d.G}
    (hK' : IsOpen (K' : Set ↥d.G)) :
    ∃ K₁ : Subgroup ↥d.G, IsOpen (K₁ : Set ↥d.G) ∧ IsCompact (K₁ : Set ↥d.G) ∧
      ∀ κ ∈ K₁, ∀ k ∈ S, k⁻¹ * κ * k ∈ K' := by
  have : T2Space ↥d.G := subgroup_t2Space F d.ambient d.G
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have hc : Continuous fun p : ↥d.G × ↥d.G => p.2⁻¹ * p.1 * p.2 := by fun_prop
  have h : ∀ᶠ κ in 𝓝 (1 : ↥d.G), ∀ k ∈ S, k⁻¹ * κ * k ∈ K' :=
    hS.eventually_forall_of_forall_eventually fun k _ =>
      hc.continuousAt.eventually_mem (hK'.mem_nhds (by simp [K'.one_mem]))
  obtain ⟨K₁, ho, hcpt, hK₁⟩ := exists_compactOpenSubgroup_subset _ h
  exact ⟨K₁, ho, hcpt, fun κ hκ => hK₁ hκ⟩

section Cone

variable {n l : ℕ} {b : Module.Basis (Fin n) F d.V0} (hb : IsOrthoBasis d.Q0 b)
  (hf : IsFrame d.Q0 b (d.Q0 d.z00) l) (h0 : ∀ h, b ⟨0, h⟩ = d.z00)

include h0 in
/-- **Reduction to the cone**: `x = h y k` with `h ∈ H`, `k` in a compact set and `y` in the cone,
and `Ξ^G(y) σ(y)^N ≤ C Ξ^{H\G}(x) σ_{H\G}(x)^m`. -/
private theorem exists_cone_bound (IW : d.IwasawaDatum) {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (N : ℕ) :
    ∃ (S : Set ↥d.G) (C : ℝ) (m : ℕ), IsCompact S ∧ 0 ≤ C ∧ ∀ x : ↥d.G, ∃ h : ↥d.H,
      ∃ y ∈ d.cone hb hf, ∃ k ∈ S, x = h * y * k ∧
        IW.xiHC y * d.logNormModAG y ^ N ≤
          C * (d.xiHG C₀ (d.mkHG x) * d.logNormHG (d.mkHG x) ^ m) := by
  obtain ⟨S, hS, hdec⟩ := d.exists_weakCartan hb hf (fst_eq_zero_of_z00 h0)
  obtain ⟨C₁, D, hC₁, h₁⟩ := exists_xiHC_le_xiHG_of_mem_cone hb hf h0 IW hC₀ hC₀'
  obtain ⟨c, hc, h₂⟩ := d.prop_8_4_1_i_a C₀ hC₀ hC₀' hS
  obtain ⟨C₂, hC₂, h₃⟩ := d.exists_logNormHG_mul_le_add hS
  refine ⟨S, C₁ * c * C₁ ^ N * (1 + C₂) ^ (D + N), D + N, hS, by positivity, fun x => ?_⟩
  obtain ⟨h, hh, y, hy, k, hk, hx⟩ := hdec x
  refine ⟨⟨h, hh⟩, y, hy, k, hk, hx, ?_⟩
  have e : d.mkHG (y * k) = d.mkHG x :=
    (d.mkHG_eq_mkHG_iff _ _).2 ⟨h, hh, 1, one_mem _, by rw [hx, mul_one, mul_assoc]⟩
  have hσ₁ : 1 ≤ d.logNormHG (d.mkHG x) := d.one_le_logNormHG _
  have hσy : 1 ≤ d.logNormHG (d.mkHG y) := d.one_le_logNormHG _
  have hξ := d.xiHG_nonneg C₀ (d.mkHG x)
  have hξy := d.xiHG_nonneg C₀ (d.mkHG y)
  have h₄ : d.logNormHG (d.mkHG y) ≤ (1 + C₂) * d.logNormHG (d.mkHG x) := by
    have := (h₃ y k hk).2
    rw [e] at this
    nlinarith
  have h₅ := (h₂ y k hk).2
  rw [e] at h₅
  obtain ⟨h₆, h₇⟩ := h₁ y hy
  have hσ₀ := d.isLogNorm_logNormModAG.nonneg y
  have hx₀ := IW.toIwasawaDecomp.xi_nonneg y
  calc IW.xiHC y * d.logNormModAG y ^ N
      ≤ C₁ * d.xiHG C₀ (d.mkHG y) * d.logNormHG (d.mkHG y) ^ D *
          (C₁ * d.logNormHG (d.mkHG y)) ^ N := by gcongr
    _ = C₁ * C₁ ^ N * (d.xiHG C₀ (d.mkHG y) * d.logNormHG (d.mkHG y) ^ (D + N)) := by
        rw [mul_pow, pow_add]; ring
    _ ≤ C₁ * C₁ ^ N * (c * d.xiHG C₀ (d.mkHG x) *
          ((1 + C₂) * d.logNormHG (d.mkHG x)) ^ (D + N)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

end Cone

/-! ## 2. The bound for forms on tempered representations -/

/-- **Growth of tempered forms** (Thesis Lemma 9.2.6(i); Beuzart-Plessis, Astérisque 418,
Lemma 7.3.1(i), pp. 167-169): if `π` is admissible and weakly contained in the regular
representation and `ℓ ∈ Hom_H(π^∞, ξ)`, then
`|ℓ(π(x)e)| ≤ C ‖e‖ Ξ^{H\G}(x) σ_{H\G}(x)^m` for `e ∈ π^{K'}`, with `C` depending on `π`, `ℓ` and
`K'` and with `m` depending on none of them.  `π` need not be irreducible. -/
theorem exists_norm_form_le {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (ψ : NontrivialAddChar F) :
    ∃ m : ℕ, ∀ π : UnitaryRep ↥d.G, WeaklyContainedIn π (leftRegular ↥d.G) → IsAdmissible π →
      ∀ ℓ ∈ localEquivariantForms F π d.H (d.xi ψ.toAddChar), ∀ K' : Subgroup ↥d.G,
        IsOpen (K' : Set ↥d.G) → IsCompact (K' : Set ↥d.G) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ↥(localSmoothVectors F π), (e : π.H) ∈ fixedSpace π K' →
          ∀ x : ↥d.G, ‖ℓ (localSmoothAction F π x e)‖ ≤
            C * ‖(e : π.H)‖ * d.xiHG C₀ (d.mkHG x) * d.logNormHG (d.mkHG x) ^ m := by
  obtain ⟨n, l, b, hb, hf, h0⟩ := d.exists_isFrame_z00
  obtain ⟨IW, -, -⟩ := exists_iwasawaDatum_of_isFull (isFull_jointLevi_FW hb hf h0)
    (isFull_jointLevi_FV hb hf h0)
  obtain ⟨S, C₁, m, hS, hC₁, hdec⟩ := exists_cone_bound hb hf h0 IW hC₀ hC₀' 0
  refine ⟨m, fun π hπ hadm ℓ hℓ K' hK'o _ => ?_⟩
  rw [mem_localEquivariantForms_of_isUltrametricDist] at hℓ
  have hsm := localSmoothVectors_of_isUltrametricDist (F := F) π
  have hmul : ∀ (g g' : ↥d.G) (v : ↥(localSmoothVectors F π)),
      localSmoothAction F π g (localSmoothAction F π g' v) = localSmoothAction F π (g * g') v :=
    fun g g' v => Subtype.ext (by
      simp only [localSmoothAction_apply, map_mul]; rfl)
  -- the vectors `π(k)e`, `k ∈ S`, are fixed by one open subgroup `K₁`
  obtain ⟨K₁, hK₁o, -, hK₁⟩ := exists_compactOpen_conj_mem hS hK'o
  obtain ⟨c, -, hoff⟩ := exists_xi_ne_one_of_mem_cone hb hf h0 ψ hK₁o
  obtain ⟨K₂, hK₂o, hK₂c, hon⟩ := exists_subgroup_coneLE hb hf h0 ψ c hK₁o
  obtain ⟨w, hw, hℓw⟩ := exists_inner_eq_of_forall_rho π hadm hK₂o hK₂c
    (ℓ ∘ₗ (LinearEquiv.ofEq _ _ hsm.symm).toLinearMap)
  obtain ⟨C₂, hC₂, hcoeff⟩ := IW.toIwasawaDecomp.exists_norm_coeff_le (K' := K₁ ⊓ K₂)
    (hK₁o.inter hK₂o)
  -- the bound on the cone
  have hcone : ∀ v : ↥(localSmoothVectors F π), (v : π.H) ∈ fixedSpace π K₁ →
      ∀ y ∈ d.cone hb hf,
        ‖ℓ (localSmoothAction F π y v)‖ ≤ C₂ * ‖(v : π.H)‖ * ‖w‖ * IW.xiHC y := by
    intro v hv y hy
    have hfix : ∀ k ∈ K₁, localSmoothAction F π k v = v := fun k hk => Subtype.ext (hv k hk)
    by_cases hyc : y ∈ coneLE hb hf c
    · have h1 : ℓ (localSmoothAction F π y v) = ⟪w, π.ρ y (v : π.H)⟫_ℂ := by
        refine hℓw ⟨π.ρ y v, hsm ▸ (localSmoothAction F π y v).2⟩ fun k hk u hu => ?_
        obtain ⟨h, hh, k', hk', e⟩ := hon y hyc k hk
        have h2 : LinearEquiv.ofEq _ _ hsm.symm u =
            localSmoothAction F π h (localSmoothAction F π y v) := by
          refine Subtype.ext (hu.trans ?_)
          have h3 : localSmoothAction F π k (localSmoothAction F π y v) =
              localSmoothAction F π h (localSmoothAction F π y v) := by
            rw [hmul, e, ← hmul, hfix k' hk', ← hmul]
          exact congrArg Subtype.val h3
        change ℓ (LinearEquiv.ofEq _ _ hsm.symm u) = ℓ (localSmoothAction F π y v)
        rw [h2, hℓ, hh, one_mul]
      rw [h1, norm_inner_symm]
      exact hcoeff π hπ v (fun k hk => hv k hk.1) w (fun k hk => hw k hk.2) y
    · obtain ⟨h, hh, hk⟩ := hoff y hy hyc
      have h1 := hℓ h (localSmoothAction F π y v)
      rw [hmul, show (h : ↥d.G) * y = y * (y⁻¹ * h * y) by group, ← hmul, hfix _ hk] at h1
      have h2 : ℓ (localSmoothAction F π y v) = 0 := by
        by_contra hne
        exact hh (mul_right_cancel₀ hne (h1.symm.trans (one_mul _).symm))
      rw [h2, norm_zero]
      have := IW.toIwasawaDecomp.xi_nonneg y
      exact mul_nonneg (by positivity) this
  refine ⟨C₂ * ‖w‖ * C₁, by positivity, fun e he x => ?_⟩
  obtain ⟨h, y, hy, k, hk, hx, hle⟩ := hdec x
  have h1 := hcone (localSmoothAction F π k e) (fun κ hκ => by
    have h2 := he _ (hK₁ κ hκ k hk)
    have h3 : π.ρ (κ * k) (e : π.H) = π.ρ (k * (k⁻¹ * κ * k)) (e : π.H) := by
      congr 2; group
    rw [map_mul, map_mul π.ρ k] at h3
    exact h3.trans (congrArg (π.ρ k) h2)) y hy
  have h4 : ‖ℓ (localSmoothAction F π x e)‖ =
      ‖ℓ (localSmoothAction F π y (localSmoothAction F π k e))‖ := by
    rw [hx, mul_assoc, ← hmul, ← hmul, hℓ, norm_mul, xi, Circle.norm_coe, one_mul]
  have h5 : ‖((localSmoothAction F π k e : ↥(localSmoothVectors F π)) : π.H)‖ = ‖(e : π.H)‖ :=
    π.isUnitary.norm_map k _
  rw [pow_zero, mul_one] at hle
  rw [h4]
  calc _ ≤ C₂ * ‖(e : π.H)‖ * ‖w‖ * IW.xiHC y := h5 ▸ h1
    _ ≤ C₂ * ‖(e : π.H)‖ * ‖w‖ *
          (C₁ * (d.xiHG C₀ (d.mkHG x) * d.logNormHG (d.mkHG x) ^ m)) := by gcongr
    _ = _ := by ring

end GGPData

end GSpinGGP
