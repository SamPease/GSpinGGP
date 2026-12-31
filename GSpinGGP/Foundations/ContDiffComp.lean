/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Compositions of smooth families of operators

`ContDiff.clm_comp_restrictScalars`: if `x ↦ f x` and `x ↦ g x` are families of `𝕜'`-linear
operators, `C^n` over a subfield `𝕜`, then `x ↦ f x ∘L g x` is `C^n` over `𝕜`.
-/

/-- The composition of two families of `𝕜'`-linear operators that are `C^n` over `𝕜` is `C^n` over
`𝕜`. -/
theorem ContDiff.clm_comp_restrictScalars {𝕜 𝕜' E H₁ H₂ H₃ : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁] [NormedSpace 𝕜' H₁] [IsScalarTower 𝕜 𝕜' H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂] [NormedSpace 𝕜' H₂] [IsScalarTower 𝕜 𝕜' H₂]
    [NormedAddCommGroup H₃] [NormedSpace 𝕜 H₃] [NormedSpace 𝕜' H₃] [IsScalarTower 𝕜 𝕜' H₃]
    {n : WithTop ℕ∞} {f : E → H₂ →L[𝕜'] H₃} {g : E → H₁ →L[𝕜'] H₂} (hf : ContDiff 𝕜 n f)
    (hg : ContDiff 𝕜 n g) : ContDiff 𝕜 n fun x => f x ∘L g x :=
  (ContDiff.restrict_scalars 𝕜 (isBoundedBilinearMap_comp (𝕜 := 𝕜') (E := H₁) (F := H₂)
    (G := H₃)).contDiff).comp (hf.prodMk hg)
