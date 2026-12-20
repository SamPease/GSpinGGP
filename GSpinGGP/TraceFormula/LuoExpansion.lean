/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.SOLieStages
import GSpinGGP.TraceFormula.LuoExpansionPrep
import GSpinGGP.TraceFormula.LuoClass

/-!
# The geometric expansion of `J^Lie` on `so(W) ⊕ so(V)` and `𝔤⁰`

Assembles the geometric expansion of `J^Lie` for the special orthogonal GGP triple
(`luo_lie_geomExpansion_SO`, Luo Thm 7.3.3 with Prop 7.1.2(3), from Waldspurger 2010 Thm 7.9,
Compositio Math. 146, p. 1220) and transfers it to the general spin Lie algebra `𝔤⁰`
(`GGPData.distribJLie_eq_mGeomLie_of_luo`, Thesis Thm 12.2.2).

* `luo_lie_geomExpansion_SO`: splits a strongly cuspidal `f` into a finite sum of pure tensors
  `f_{W,i} ⊗ f_{V,i}` of very cuspidal functions (`LuoDatum.exists_tensor_isThetaF_lie_SO`), builds
  matched Waldspurger data `I` (`LuoDatum.exists_muTW_of_muT`, `LuoDatum.exists_w1Input`), matches
  each tensor's `J^Lie` with `I.Igeom` (`LuoDatum.distribJLie_pureTensorLie_eq_Igeom`) and with
  `lim_{s → 0⁺} m^Lie_{geom,s}` (`LuoDatum.tendsto_mGeomLieS_pureTensorLie_W1Input`), and sums over
  the finite decomposition (`LuoDatum.distribJLie_finsetSum`,
  `LuoDatum.eventually_mGeomLieS_finsetSum`).
* `GGPData.distribJLie_eq_mGeomLie_of_luo`: Thesis Thm 12.2.2 on `𝔤⁰`, transported from
  `luo_lie_geomExpansion_SO` by `TraceFormula/LuoTransfer.lean` and `TraceFormula/LuoClass.lean`.
-/

noncomputable section

open MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

namespace GSpinGGP

open LuoDatum

/-- **The geometric expansion of `J^Lie` for the special orthogonal GGP triple, with the
properties of `θ_f` it uses** (Luo Thm 7.3.3 with Prop 7.1.2(3); Waldspurger 2010 §5.3, §6.1,
Thm 7.9, Compositio Math. 146, p. 1220; Beuzart-Plessis Thm 5.5.2(ii) with the Weyl integration
formula).

For an admissible pair `(W, V)` with neither `W` nor `V` a hyperbolic plane and any strongly
cuspidal `f` on `𝔤 = so(W) ⊕ so(V)`, produces `θ = ∑ θ_{W,i} ⊗ θ_{V,i}` satisfying:
* local integrability, continuity on `𝔤_reg(F)`, and the orbital pairing identity;
* `IsLieQuasiCharacter` on `𝔤(F)`;
* `m^Lie_{geom,s}(θ) → J^Lie(f)` as `s → 0⁺`.

The hypotheses `hW`, `hV` are not in Luo Thm 7.3.3: if `W` or `V` is a hyperbolic plane, `Ḡ` has
a split central torus acting freely on `H̄(F)\Ḡ(F)` with non-compact orbits, so `J^Lie` (no
quotient by `A_G`) is `0` or divergent; with them `A_Ḡ = 1`.

Through `integrable_kernelLie_of_isScusp` (used for the per-tensor unfolding and additivity of
`J^Lie`), this inherits the dependency on `kernelK_bound_scusp`. -/
theorem luo_lie_geomExpansion_SO {F : Type} [NontriviallyNormedField F] [PAdicField F]
    (L : LuoDatum F) (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    (ψ : NontrivialAddChar F)
    (μG : Measure ↥L.Gbar) [μG.IsHaarMeasure]
    (μH : Measure ↥L.Hbar) [μH.IsHaarMeasure]
    (μ𝔥 : Measure ↥L.lieH) (h𝔥 : L.IsExpCompatH μH μ𝔥)
    (m : Measure (CosetSpace L.Hbar.subtype)) (hm : IsWeilMeasure L.Hbar.subtype μG μH m)
    (μT : ∀ T : L.GammaTorus, Measure ↥(L.lieTorus T.val))
    (hμT : ∀ T : L.GammaTorus, L.IsExpCompatT T.val (μT T))
    (f : ↥L.lie → ℂ) (hf : L.IsScusp f) :
    ∃ θ : ↥L.lie → ℂ,
      (LocallyIntegrable θ (L.measLie ψ) ∧
        ContinuousOn θ {X : ↥L.lie | IsRegularSS L.lie (X : L.Amb)} ∧
        ∀ f' : ↥L.lie → ℂ, IsTestFn f' →
          ∫ X, θ X * f' X ∂L.measLie ψ = L.orbitalPairing ψ μG f f') ∧
      IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ θ ∧
      Tendsto (L.mGeomLieS ψ μT θ) (𝓝[>] (0 : ℝ)) (𝓝 (L.distribJLie ψ μ𝔥 m f)) := by
  obtain ⟨μW, μV, n, fW, θW, fV, θV, hμW, hμV, hμG, hW_data, hV_data, hf_eq, hbc, hqc⟩ :=
    L.exists_tensor_isThetaF_lie_SO hW hV ψ μG f hf
  haveI := hμW
  haveI := hμV
  haveI := submodule_isTopologicalAddGroup L.lieH
  obtain ⟨_, _, _, _, _⟩ := submodule_topology L.lieH
  haveI : μ𝔥.IsAddHaarMeasure := h𝔥.1
  have hfW : ∀ i, L.IsVeryCuspidalW (fW i) := fun i => (hW_data i).1
  have hθW : ∀ i, L.IsThetaFW1W ψ μW (fW i) (θW i) := fun i => (hW_data i).2
  have hfV : ∀ i, L.IsVeryCuspidal (fV i) := fun i => (hV_data i).1
  have hθV : ∀ i, L.IsThetaFW1 ψ μV (fV i) (θV i) := fun i => (hV_data i).2
  refine ⟨∑ i, L.pureTensorLie (θW i) (θV i), hbc, hqc, ?_⟩
  -- build Waldspurger's input data with `I.μG = μV`, `I.μUH = μH.map hbarUHEquiv`, and `I.ξc = 1`
  obtain ⟨μTW, hμTW, -⟩ := L.exists_muTW_of_muT μT hμT
  obtain ⟨I, hξ, hIG, hIUH, -⟩ := exists_w1Input ψ μV μH μTW hμTW
  have hm' : IsWeilMeasure L.Hbar.subtype ((μW.prod I.μG).map L.gbarProdEquiv) μH m := by
    rwa [hIG, ← hμG]
  -- evaluate `J^Lie(f)` by finite additivity and per-tensor unfolding
  have hJ_sum : L.distribJLie ψ μ𝔥 m f =
      ∑ i : Fin n, L.distribJLie ψ μ𝔥 m (L.pureTensorLie (fW i) (fV i)) := by
    rw [hf_eq]
    exact L.distribJLie_finsetSum ψ Finset.univ
      (fun i _ => (L.isScusp_pureTensorLie (hfW i) (hfV i)).1)
      (fun i _ => L.integrable_kernelLie_of_isScusp hW hV ψ μG μH μ𝔥 m hm
        (L.isScusp_pureTensorLie (hfW i) (hfV i)))
  have hJ_i : ∀ i : Fin n,
      L.distribJLie ψ μ𝔥 m (L.pureTensorLie (fW i) (fV i)) = I.Igeom (θW i) (θV i) := fun i =>
    distribJLie_pureTensorLie_eq_Igeom hW hV I hξ hIUH h𝔥 hm'
      (hfW i) (hθW i) (hfV i) (by rw [hIG]; exact hθV i)
  have hJ_eq : L.distribJLie ψ μ𝔥 m f = ∑ i : Fin n, I.Igeom (θW i) (θV i) :=
    hJ_sum.trans (Finset.sum_congr rfl fun i _ => hJ_i i)
  -- pass to the `s → 0⁺` limit term by term and recombine via eventual additivity
  have hlim_sum : Tendsto
      (fun s => ∑ i : Fin n, L.mGeomLieS ψ μT (L.pureTensorLie (θW i) (θV i)) s)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : Fin n, I.Igeom (θW i) (θV i))) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      L.tendsto_mGeomLieS_pureTensorLie_W1Input ψ hW hV (hfW i).1 (hθW i) (hfV i) hμV (hθV i)
        μT hμT I
  have hev : (fun s => ∑ i : Fin n, L.mGeomLieS ψ μT (L.pureTensorLie (θW i) (θV i)) s)
      =ᶠ[𝓝[>] (0 : ℝ)] L.mGeomLieS ψ μT (∑ i, L.pureTensorLie (θW i) (θV i)) :=
    (L.eventually_mGeomLieS_finsetSum ψ hW hV hμV (fun i => (hfW i).1) hθW hfV hθV
      μT hμT).mono fun _ h => h.symm
  rw [hJ_eq]
  exact hlim_sum.congr' hev

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)
  (ψ : NontrivialAddChar F)

/-- **Thesis Thm 12.2.2 on `𝔤⁰`: `J^Lie(f) = m^Lie_geom(θ_f)`** for `f ∈ S_scusp(𝔤⁰(F))`, when
neither `W` nor `V` is a hyperbolic plane: Luo Thm 7.3.3 for the special orthogonal triple
(`luo_lie_geomExpansion_SO`), transported by (L1)–(L9). -/
theorem distribJLie_eq_mGeomLie_of_luo (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {f : ↥d.lieZero → ℂ} (hf : d.IsLieScusp f) :
    d.distribJLie ψ f = d.mGeomLie ψ (d.thetaFLie ψ f) := by
  have := d.muG_isHaarMeasure hW hV
  obtain ⟨μH, μ𝔥, m, hμH, h𝔥, hm, hJ⟩ :=
    d.exists_JLie_transfer ψ hW hV
  obtain ⟨e, hen, he⟩ := d.gammaClass_equiv hW hV
  obtain ⟨μT, hμT, hT⟩ := d.torusIntegralLie_toSO ψ hW hV e hen
  obtain ⟨θ, ⟨h1, h2, h3⟩, hqc, hlim⟩ :=
    luo_lie_geomExpansion_SO d.luoOf hW hV ψ d.muG μH μ𝔥 h𝔥 m hm μT hμT
      (f ∘ d.toSO.symm) (d.isScusp_toSO hf)
  have hθ : d.IsThetaFLie ψ f (θ ∘ d.toSO) := d.isThetaFLie_of_SO ψ hW hV hf h1 h2 h3
  have hreg := d.isThetaFLie_eqOn_regular ψ
    (d.isThetaFLie_thetaFLie_of_exists ψ ⟨_, hθ⟩) hθ
  rw [d.mGeomLie_congr_regularSet ψ hreg, hJ f hf]
  have hc := fun T X hX => d.cTheta_toSO ψ hW hV hqc T X hX
  have hev : d.luoOf.mGeomLieS ψ μT θ =ᶠ[𝓝[>] (0 : ℝ)] d.mGeomLieS ψ (θ ∘ d.toSO) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (d.mGeomLieS_toSO ψ e he μT (hT θ hqc hc) hs).symm
  exact ((hlim.congr' hev).limUnder_eq).symm

end GGPData

end GSpinGGP
