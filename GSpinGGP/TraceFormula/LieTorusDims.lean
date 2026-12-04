/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieTorusScale

/-!
# The exponents in the scaling of the Lie torus integrals

* `weylDiscLieExp_eq_of_isSS`: for `D ∈ 𝔤` semisimple, `ad D` is semisimple on `𝔤`, so the
  trailing degree of its characteristic polynomial is `dim ker (ad D) = dim 𝔤_D`, and
  `D(cD) = |c|^{dim 𝔤 − dim 𝔤_D} D(D)` (Lie analogue of `natTrailingDegree_charpoly_oneSubAd`).
* `nilOrbitDim_of_mem_nilReg`: a regular nilpotent orbit of `𝔤` has dimension
  `dim 𝔤 − rank 𝔤`.
* `weylDiscLieExp_add_nilOrbitDim`: hence, for `D ∈ 𝔤⁰` semisimple and `O` regular in `𝔤⁰_D`,
  `(dim 𝔤⁰ − dim 𝔤⁰_D) + dim O = δ(G)` as soon as `rank 𝔤⁰_D = rank 𝔤⁰`; this is the hypothesis
  of `torusIntegralLie_lieScale_sq`, reduced to the equality of ranks.
-/

noncomputable section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

section General

variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A]
  [IsModuleTopology F A]

theorem adPreserves_of_mem {𝔤 : LieSubalgebra F A} {D : A} (hD : D ∈ 𝔤) : AdPreserves 𝔤 D :=
  fun Y hY => by
    have := 𝔤.lie_mem hD hY
    simpa [Ring.lie_def] using this

/-- **The exponent of `D` under scaling at a semisimple point**: for `D ∈ 𝔤` semisimple,
`weylDiscLieExp 𝔤 D = dim 𝔤 − dim 𝔤_D` (BP Astérisque 418, §1.2, p. 12: `ad D` is semisimple, so
the order of vanishing of `det(T − ad D)` at `T = 0` is `dim ker (ad D)`). -/
theorem weylDiscLieExp_eq_of_isSS {𝔤 : LieSubalgebra F A} {D : A} (hD : D ∈ 𝔤)
    (hss : IsSS F D) :
    weylDiscLieExp 𝔤 D = finrank F ↥𝔤 - finrank F ↥(lieCentralizer 𝔤 D) := by
  classical
  have h := adPreserves_of_mem hD
  have hssA : Module.End.IsSemisimple (LinearMap.mulLeft F D - LinearMap.mulRight F D) :=
    Module.End.IsSemisimple.sub_of_commute (LinearMap.commute_mulLeft_right D D) hss
      (isSemisimple_mulRight_of_mulLeft hss)
  have hp : 𝔤.toSubmodule ∈ Module.End.invtSubmodule
      (LinearMap.mulLeft F D - LinearMap.mulRight F D) :=
    (Module.End.mem_invtSubmodule _).mpr h
  obtain ⟨N, hNdef⟩ : ∃ N, N = (LinearMap.mulLeft F D - LinearMap.mulRight F D).restrict h :=
    ⟨_, rfl⟩
  have hNss : Module.End.IsSemisimple N := hNdef ▸ hssA.restrict hp
  have hdeg : (LinearMap.charpoly N).natTrailingDegree = finrank F ↥(LinearMap.ker N) := by
    rw [← LinearMap.finrank_maxGenEigenspace_zero_eq,
      hNss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.eigenspace_zero]
  have hmap : (LinearMap.ker N).map 𝔤.toSubmodule.subtype = (lieCentralizer 𝔤 D).toSubmodule := by
    ext X
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply]
    change _ ↔ X ∈ lieCentralizer 𝔤 D
    rw [mem_lieCentralizer]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      have h0 := congrArg Subtype.val hY
      rw [hNdef] at h0
      simp only [LinearMap.coe_restrict_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, ZeroMemClass.coe_zero, sub_eq_zero] at h0
      exact ⟨Y.2, h0⟩
    · rintro ⟨hX, hXD⟩
      refine ⟨⟨X, hX⟩, Subtype.ext ?_, rfl⟩
      rw [hNdef]
      simp only [LinearMap.coe_restrict_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, ZeroMemClass.coe_zero, sub_eq_zero]
      exact hXD
  have hker : finrank F ↥(LinearMap.ker N) = finrank F ↥(lieCentralizer 𝔤 D) := by
    rw [(Submodule.equivMapOfInjective 𝔤.toSubmodule.subtype
      𝔤.toSubmodule.injective_subtype (LinearMap.ker N)).finrank_eq]
    change finrank F ↥((LinearMap.ker N).map 𝔤.toSubmodule.subtype) = _
    rw [hmap]
    rfl
  rw [weylDiscLieExp, dite_eq_left_of_eq_true (eq_true h), ← hNdef, hdeg, hker]
  rfl

/-- **A regular nilpotent orbit has dimension `dim 𝔤 − rank 𝔤`** (its representative `N` has
`dim 𝔤_N = rank 𝔤`). -/
theorem nilOrbitDim_of_mem_nilReg {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} {O : NilOrbit G 𝔤}
    (hO : O ∈ NilReg G 𝔤) : nilOrbitDim O = finrank F ↥𝔤 - lieRank 𝔤 := by
  unfold nilOrbitDim
  rw [hO.2.2]

/-- `rank 𝔤 ≤ dim 𝔤_X ≤ dim 𝔤` for `X ∈ 𝔤`. -/
theorem lieRank_le_finrank {𝔤 : LieSubalgebra F A} {X : A} (hX : X ∈ 𝔤) :
    lieRank 𝔤 ≤ finrank F ↥(lieCentralizer 𝔤 X) ∧
      finrank F ↥(lieCentralizer 𝔤 X) ≤ finrank F ↥𝔤 :=
  ⟨ciInf_le (OrderBot.bddBelow _) (⟨X, hX⟩ : ↥𝔤),
    Submodule.finrank_mono (show (lieCentralizer 𝔤 X).toSubmodule ≤ 𝔤.toSubmodule from
      fun _ h => h.1)⟩

end General

namespace GGPData

variable (d : GGPData F) (ψ : NontrivialAddChar F)

/-- **The exponent identity of `torusIntegralLie_lieScale_sq`, reduced to ranks**: for `D ∈ 𝔤⁰`
semisimple and `O` a regular nilpotent orbit of `𝔤⁰_D`, if `rank 𝔤⁰_D = rank 𝔤⁰` then
`weylDiscLieExp 𝔤⁰ D + dim O = δ(G)`. -/
theorem weylDiscLieExp_add_nilOrbitDim {D : d.ambient} (hD : D ∈ d.lieZero) (hss : IsSS F D)
    {O : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)} (hO : O ∈ NilReg _ _)
    (hrank : lieRank (lieCentralizer d.lieZero D) = lieRank d.lieZero) :
    weylDiscLieExp d.lieZero D + nilOrbitDim O = lieDelta d.lieZero := by
  rw [weylDiscLieExp_eq_of_isSS hD hss, nilOrbitDim_of_mem_nilReg hO, hrank, lieDelta]
  have h1 := (lieRank_le_finrank (𝔤 := d.lieZero) hD).2
  have hN : (Quotient.out O).1 ∈ lieCentralizer d.lieZero D := (Quotient.out O).2.1
  have h2 := hO.2.2
  have h3 := (lieRank_le_finrank (𝔤 := lieCentralizer d.lieZero D) hN).2
  have h4 : finrank F ↥(lieCentralizer (lieCentralizer d.lieZero D) (Quotient.out O).1) ≤
      finrank F ↥(lieCentralizer d.lieZero D) := h3
  rw [h2, hrank] at h4
  omega

/-- **Homogeneity of the Lie torus integrals with the exponent `2s dim 𝔱⁰`** (Thesis §12.1,
proof of (12.1.15); BP Astérisque 418, §11.2, proof of (11.2.19)): for `θ` a quasi-character on
`𝔤⁰`, `t ∈ F^×` and `T` a torus of `Γ^Lie(G,H)`,
`∫_{𝔱⁰} D^{1/2} c_{M_{t²}θ,O_X} Δ^{s−1/2} = |t²|^{2s dim 𝔱⁰} ∫_{𝔱⁰} D^{1/2} c_{θ,O_X} Δ^{s−1/2}`,
given `rank 𝔤⁰_{(X,X)} = rank 𝔤⁰` on `𝔱⁰_♮` and `dim W − dim W' = 2 dim 𝔱⁰`. -/
theorem torusIntegralLie_lieScale_sq_of_rank (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (T : d.GammaTorus) {t : F} (ht : t ≠ 0) {θ : ↥d.lieZero → ℂ}
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (s : ℝ)
    (hrank : ∀ X, d.IsGammaEltLie T.1 X →
      lieRank (lieCentralizer d.lieZero (d.diagLie X)) = lieRank d.lieZero)
    (hdim : d.m - finrank F ↥(commonFixed T.1) = 2 * finrank F ↥(d.lieTorus T.1)) :
    d.torusIntegralLie ψ (GSpinGGP.lieScale (t ^ 2) θ) T.1 s =
      ((absF (t ^ 2) ^ (2 * s * (finrank F ↥(d.lieTorus T.1) : ℝ)) : ℝ) : ℂ) *
        d.torusIntegralLie ψ θ T.1 s := by
  rw [d.torusIntegralLie_lieScale_sq ψ hW hV T ht hθ s fun X hX hO =>
    d.weylDiscLieExp_add_nilOrbitDim (d.diagLie_mem_lieZero hX.1.1)
      (d.isSS_diagLie (d.isSS_of_isGammaEltLie T hX)) hO (hrank X hX), hdim, absF_pow,
    ← Real.rpow_natCast (absF t) 2, ← Real.rpow_mul (absF_nonneg _)]
  congr 3
  push_cast
  ring

end GGPData

end GSpinGGP
