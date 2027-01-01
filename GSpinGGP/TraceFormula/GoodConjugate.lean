/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.FlagRefinement
import GSpinGGP.GGP.FrameFlag
import GSpinGGP.GGP.ParIndStages
import GSpinGGP.TraceFormula.ExplicitIntertwining
import GSpinGGP.TraceFormula.GoodLevi
import GSpinGGP.TraceFormula.XiQuotientBounds

/-!
# Conjugating a parabolic subgroup to a good one

A parabolic subgroup `Q̄` of `G = GSpin(W) × GSpin(V)` is *good* if `H Q̄` is open in `G` with null
complement. In the proof of Thesis Prop. 9.3.7 the parabolic subgroup is made good by a conjugation
(Beuzart-Plessis, Astérisque 418, proof of Prop. 7.4.1, p. 172).

* `GGPData.exists_conj_isOpen_and_haar_compl_eq_zero`: every parabolic subgroup is conjugate to a
  good one, for which moreover `H_Q̄ ∩ U_Q̄ = 1`. A conjugate contains the explicit good minimal
  parabolic subgroup of Thesis Prop. 8.1.1(i) (`GGPData.exists_whittB_flag_le_conj`).
* `GGPData.haar_compl_eq_zero_of_isOpen`: if `H Q̄` is open, then it has null complement.
* `GGPData.weaklyContainedIn_conj_σ_iff`, `GGPData.conj_σ_mk_center`: the conjugate of `σ` is
  tempered if and only if `σ` is, and central elements of `G` act on both in the same way.

With `GGPData.parInd_conj` and `GGPData.exists_Lpi_ne_zero_iff_of_isEquivalent`, the condition
`𝓛_{i_Q̄^G(σ)} ≠ 0` does not change under the conjugation.

These statements hold for every codimension `2r + 1` and are the same over `ℝ` and `ℂ`. The
first two are proved for non-archimedean `F` only, because the explicit flags `flagW`, `flagV` are
constructed for such `F`.
-/

open MeasureTheory Topology
open scoped Pointwise
noncomputable section

namespace GSpinGGP.GGPData

open WeakCartan

variable {F : Type} [NontriviallyNormedField F]

/-- If `H P` is open and `H g P g⁻¹` has null complement, then `H P` has null complement: the open
set `H P g⁻¹` meets `H g P g⁻¹`, so `H P = H g P`. -/
private theorem haar_compl_eq_zero_of_conj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [(Measure.haar : Measure G).IsMulRightInvariant] {H P P' : Subgroup G} {g : G}
    (hP : ∀ x, x ∈ P' ↔ g⁻¹ * x * g ∈ P)
    (ho : IsOpen ((H : Set G) * (P : Set G)))
    (hn : (Measure.haar : Measure G) ((H : Set G) * (P' : Set G))ᶜ = 0) :
    (Measure.haar : Measure G) ((H : Set G) * (P : Set G))ᶜ = 0 := by
  -- the translate `H P g⁻¹` is open and nonempty, so it meets `H P'`
  have h1 : (Measure.haar : Measure G) ((fun x => x * g) ⁻¹' ((H : Set G) * (P : Set G))) ≠ 0 :=
    (ho.preimage (continuous_mul_const g)).measure_ne_zero _ ⟨g⁻¹, by
      simpa using Set.mul_mem_mul H.one_mem P.one_mem⟩
  obtain ⟨x, hx, hx'⟩ : ∃ x, x * g ∈ (H : Set G) * (P : Set G) ∧
      x ∈ (H : Set G) * (P' : Set G) := by
    by_contra hcon
    refine h1 (measure_mono_null ?_ hn)
    exact fun x hx hx' => hcon ⟨x, hx, hx'⟩
  obtain ⟨a, ha, p, hp, e⟩ := hx
  obtain ⟨b, hb, q, hq, rfl⟩ := hx'
  have hg : ∀ y, y ∈ (H : Set G) * (P' : Set G) → y * g ∈ (H : Set G) * (P : Set G) := by
    rintro _ ⟨c, hc, r, hr, rfl⟩
    have hq' := (hP q).1 hq
    have hr' := (hP r).1 hr
    refine ⟨c * (b⁻¹ * a), H.mul_mem hc (H.mul_mem (H.inv_mem hb) ha),
      p * (g⁻¹ * q * g)⁻¹ * (g⁻¹ * r * g), P.mul_mem (P.mul_mem hp (P.inv_mem hq')) hr', ?_⟩
    have e' : a * p = b * q * g := e
    have : p = a⁻¹ * (b * q * g) := by rw [← e']; group
    simp only [this]; group
  have h2 : (Measure.haar : Measure G) ((fun x => x * g) ⁻¹' ((H : Set G) * (P : Set G))ᶜ) = 0 := by
    refine measure_mono_null ?_ hn
    exact fun x hx hx' => hx (hg x hx')
  rwa [measure_preimage_mul_right] at h2

section AnyLocalField

variable [LocalField F] {d : GGPData F}

/-- The conjugate `σ^g`, a representation of `gQ̄g⁻¹/gUg⁻¹`, is weakly contained in the regular
representation if and only if `σ` is. -/
theorem weaklyContainedIn_conj_σ_iff (D : d.ParIndData) (g : ↥d.G) :
    WeaklyContainedIn (D.conj g).σ (leftRegular (d.LeviQuot (D.conj g).FW (D.conj g).FV)) ↔
      WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)) :=
  weaklyContainedIn_comapCME_iff (d.leviQuotConjEquiv D.FW D.FV g).symm D.σ

/-- A central element of `G` acts in the same way on `σ` and on its conjugate `σ^g`. -/
theorem conj_σ_mk_center (D : d.ParIndData) (g : ↥d.G) {a : ↥d.G} (ha : a ∈ Subgroup.center ↥d.G)
    (haP : a ∈ D.P) (haP' : a ∈ (D.conj g).P) (v : D.σ.H) :
    (D.conj g).σ.ρ (QuotientGroup.mk ⟨a, haP'⟩) v = D.σ.ρ (QuotientGroup.mk ⟨a, haP⟩) v := by
  have h : (d.leviQuotConjEquiv D.FW D.FV g).symm (QuotientGroup.mk ⟨a, haP'⟩) =
      QuotientGroup.mk ⟨a, haP⟩ := by
    rw [ContinuousMulEquiv.symm_apply_eq, leviQuotConjEquiv_mk]
    refine congrArg _ (Subtype.ext ?_)
    change a = g * a * g⁻¹
    rw [Subgroup.mem_center_iff.1 ha g, mul_inv_cancel_right]
  exact congrArg (fun m => D.σ.ρ m v) h

end AnyLocalField

variable [LocalField F] [IsUltrametricDist F] {d : GGPData F}

/-- The central character of `σ` does not change under conjugation of `Q̄`. -/
theorem conj_σ_mk_eq_smul (D : d.ParIndData) (g : ↥d.G) {χ : CentralCharOn d}
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) = (χ.toHom a : ℂ) • 1)
    (a : ↥d.AG) : (D.conj g).σ.ρ (QuotientGroup.mk (⟨(a : ↥d.G),
      d.AG_le_whittB (D.conj g).FW (D.conj g).FV a.property⟩ : ↥(D.conj g).P)) =
        (χ.toHom a : ℂ) • 1 := by
  let S : D.σ.H →L[ℂ] D.σ.H := (D.conj g).σ.ρ (QuotientGroup.mk (⟨(a : ↥d.G),
    d.AG_le_whittB (D.conj g).FW (D.conj g).FV a.property⟩ : ↥(D.conj g).P))
  have h : S = D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) :=
    ContinuousLinearMap.ext fun v => conj_σ_mk_center D g (d.AG_le_center a.2) _ _ v
  exact h.trans (hχ a)

section Explicit

variable {n l : ℕ} {b : Module.Basis (Fin n) F d.V0} (hb : IsOrthoBasis d.Q0 b)
  (hf : IsFrame d.Q0 b (d.Q0 d.z00) l) (h0 : ∀ h, b ⟨0, h⟩ = d.z00)

/-- Every parabolic subgroup has a conjugate containing the explicit good minimal one. -/
theorem exists_whittB_flag_le_conj (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    ∃ g : ↥d.G, d.whittB (flagW hb hf h0) (flagV hb hf h0) ≤
      d.whittB (FW.conj (d.fst g)) (FV.conj (d.snd g)) := by
  obtain ⟨FW₀, hW₀, hW⟩ := FW.exists_isFull_flagStab_le d.nondeg
  obtain ⟨FV₀, hV₀, hV⟩ := FV.exists_isFull_flagStab_le d.nondeg_QV
  obtain ⟨y, hy⟩ := exists_conj_flagStab_eq d.nondeg hW₀ (isFull_flagW hb hf h0)
  obtain ⟨z, hz⟩ := exists_conj_flagStab_eq d.nondeg_QV hV₀ (isFull_flagV hb hf h0)
  refine ⟨d.pair (y, z), inf_le_inf (Subgroup.comap_mono ?_) (Subgroup.comap_mono ?_)⟩
  · rw [hy, d.fst_pair, flagStab_conj d.nondeg]
    exact Subgroup.map_mono hW
  · rw [hz, d.snd_pair, flagStab_conj d.nondeg_QV]
    exact Subgroup.map_mono hV

end Explicit

/-- **Every parabolic subgroup of `G` is conjugate to a good one**: some conjugate `Q̄'` has `H Q̄'`
open in `G` with null complement, and `H_Q̄' ∩ U_Q̄' = 1` (Thesis, proof of Prop. 9.3.7). -/
theorem exists_conj_isOpen_and_haar_compl_eq_zero (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) :
    ∃ g : ↥d.G,
      IsOpen ((d.H : Set ↥d.G) * (d.whittB (FW.conj (d.fst g)) (FV.conj (d.snd g)) : Set ↥d.G)) ∧
      (Measure.haar : Measure ↥d.G)
        ((d.H : Set ↥d.G) * (d.whittB (FW.conj (d.fst g)) (FV.conj (d.snd g)) : Set ↥d.G))ᶜ = 0 ∧
      d.HQ (FW.conj (d.fst g)) (FV.conj (d.snd g)) ⊓
        d.whittU (FW.conj (d.fst g)) (FV.conj (d.snd g)) = ⊥ := by
  obtain ⟨n, l, b, hb, hf, h0⟩ := d.exists_isFrame_z00
  obtain ⟨g, hg⟩ := exists_whittB_flag_le_conj hb hf h0 FW FV
  have h := isOpen_and_haar_compl_eq_zero_of_whittB_le hg (isOpen_H_mul_whittB hb hf h0)
    (haar_H_mul_whittB_compl_eq_zero hb hf h0)
  exact ⟨g, h.1, h.2, HQ_inf_whittU (isFull_flagW hb hf h0) (isFull_flagV hb hf h0) hg
    (H_inf_whittU_eq_bot hb hf h0)⟩

/-- **If `H Q̄` is open in `G`, then it has null complement.** -/
theorem haar_compl_eq_zero_of_isOpen {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (ho : IsOpen ((d.H : Set ↥d.G) * (d.whittB FW FV : Set ↥d.G))) :
    (Measure.haar : Measure ↥d.G) ((d.H : Set ↥d.G) * (d.whittB FW FV : Set ↥d.G))ᶜ = 0 := by
  obtain ⟨g, -, hn, -⟩ := d.exists_conj_isOpen_and_haar_compl_eq_zero FW FV
  refine haar_compl_eq_zero_of_conj (g := g) (fun x => ?_) ho hn
  rw [whittB_conj]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    change g⁻¹ * (g * y * g⁻¹) * g ∈ _
    rwa [e]
  · exact fun h => ⟨_, h, show g * (g⁻¹ * x * g) * g⁻¹ = x by group⟩

end GSpinGGP.GGPData
