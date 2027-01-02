/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.InducedRankOne
import GSpinGGP.TraceFormula.KernelOperator
import GSpinGGP.TraceFormula.SpectralPlancherel

/-!
# The double `ξ`-integral of the kernel `K^A_{f,f'}` (Thesis Lemma 9.2.3(v))

Let `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)`, `f' ∈ 𝒞(G(F))` and
`K^A_{f,f'}(g₁, g₂) = ∫_{G(F)} f(g₁⁻¹ g g₂) f'(g) dg` (`GGPData.kernelA`).

* `ChiPlancherel.xiIntegral_xiIntegral_kernelA_eq_spectralIntegral` (Thesis Lemma 9.2.3(v);
  Beuzart-Plessis, Astérisque 418, Lemma 7.2.2(v), p. 164):
  `∫ ∫ K^A_{f,f'}(h⁻¹, h') ξ(h') dh' ξ(h) dh = ∫ 𝓛_π(π(f)) conj 𝓛_π(π(\bar{f'})) μ(π) dπ`.
* `ChiPlancherel.xiIntegral_xiIntegral_kernelA_translate`: the same for `K^A_{f,f'}(h⁻¹ x, h' y)`,
  with `𝓛_π(π(x) π(f) π(y)⁻¹)`; this is the formula for `K²_{f,f'}(x, y)` in Thesis Prop.
  10.3.1(iii).
* `ChiPlancherel.integral_integral_kernelA_eq_spectralIntegral`: the same with the left side written
  as an iterated integral over `H(F)/A_{G,H}(F)`; both integrals and the right side converge
  absolutely.

**Proof** (Beuzart-Plessis, pp. 166–167).  The operator of `K^A_{f,f'}(g⁻¹, ·)` on `π` is
`π(\bar{f'})^* π(g⁻¹) π(f)` (`HasWeakOpChi.kernelA`), so by Lemma 9.2.3(iv) the inner integral is
`∫ 𝓛_π(π(\bar{f'})^* π(g⁻¹) π(f)) μ(π) dπ = ∫ Tr(π(g⁻¹) (π(f) L_π π(\bar{f'})^*)) μ(π) dπ`.  This is
a finite sum of wave packets in `g`.  A second application of Lemma 9.2.3(iv) gives
`∫ 𝓛_π(π(f) L_π π(\bar{f'})^*) μ(π) dπ`, and
`𝓛_π(π(f) L_π π(\bar{f'})^*) = 𝓛_π(π(f)) 𝓛_π(π(\bar{f'})^*) = 𝓛_π(π(f)) conj 𝓛_π(π(\bar{f'}))`.

**Three cases.**  `F` is `p`-adic, where the Fourier transform of every `f` has compact support.
Over `ℝ` and `ℂ` this is a hypothesis on `f`, and the statements and the proof are the same.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace GSpinGGP.GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}
  {χ : CentralCharOn d} {m : Measure d.GmodAG}

private theorem OrbitDatum.wavePacketChi_eq_sliceIntegral (X : d.OrbitDatum) (μ : X.L.aMDual → ℝ)
    (T : X.Section) (g : ↥d.G) : X.wavePacketChi μ T g = X.L.sliceIntegral fun ν =>
      (μ ν : ℂ) * hilbertTrace ((X.rep ν).ρ g⁻¹ ∘L X.op T ν) :=
  rfl

/-- **The section `π ↦ T_π L_π R_π`** of two smooth sections `T`, `R` over the slice of an orbit: a
smooth section `T₃` with `Tr(π(g⁻¹) T₃) = 𝓛_π(R π(g⁻¹) T)` and `𝓛_π(T₃) = 𝓛_π(T) 𝓛_π(R)`. -/
private theorem OrbitDatum.IsSmoothSectionChi.exists_sandwich {X : d.OrbitDatum} {T R : X.Section}
    (hT : X.IsSmoothSectionChi T) (hR : X.IsSmoothSectionChi R)
    (hχ : HasCentralChar (d.parInd X.D) d.AG fun a => ((χ.toHom a : Circle) : ℂ))
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) :
    ∃ T₃ : X.Section, X.IsSmoothSectionChi T₃ ∧ ∀ ν ∈ X.L.chiSlice,
      (∀ g, hilbertTrace ((X.rep ν).ρ g⁻¹ ∘L X.op T₃ ν) =
        d.LpiOp χ ψ IW (X.rep ν) (X.op R ν ∘L (X.rep ν).ρ g⁻¹ ∘L X.op T ν)) ∧
      d.LpiOp χ ψ IW (X.rep ν) (X.op T₃ ν) =
        d.LpiOp χ ψ IW (X.rep ν) (X.op T ν) * d.LpiOp χ ψ IW (X.rep ν) (X.op R ν) := by
  have hsq := X.isSquareIntegrable
  have hadm : IsAdmissible X.D.σ := ParIndData.isAdmissible_σ_of_isSquareIntegrable hsq
  have hσ := X.D.weaklyContainedIn_σ_of_isSquareIntegrable X.L X.hL hsq
  obtain ⟨K₁, hK₁o, hK₁⟩ := hT.isBiInvariant
  obtain ⟨K₂, hK₂o, hK₂⟩ := hR.isBiInvariant
  have hKo : IsOpen ((K₁ ⊓ K₂ : Subgroup ↥d.G) : Set ↥d.G) := hK₁o.inter hK₂o
  obtain ⟨K, hK, hKc, hle, T₃, h1, h2, h3, h4⟩ := X.D.exists_lpiSandwichSection X.L X.hL ψ IW
    hadm hσ hχ hKo hT.contDiff hR.contDiff (fun ν hν k hk => hK₁ ν hν k hk.1)
    (fun ν hν k hk => hK₂ ν hν k hk.2) hT.isIntertwiningInvariant hR.isIntertwiningInvariant
  refine ⟨T₃, ⟨h1, ⟨_, hKo, h2⟩, h3⟩, fun ν hν => ?_⟩
  obtain ⟨hfin, h5⟩ := h4 ν hν
  have hsm := (fixedSpace_le_smoothVectors (X.rep ν) hK).trans
    (localSmoothVectors_of_isUltrametricDist (F := F) (X.rep ν)).ge
  have hmem (v) (hv : v ∈ fixedSpace (X.rep ν) K) (w) (hw : w ∈ fixedSpace (X.rep ν) K) :=
    X.D.matCoeff_unramTwist_mem_weakSchwartzChi X.L X.hL IW hadm hσ hχ hν (hsm hv) (hsm hw)
  have h6 (k) (hk : k ∈ K) := hK₁ ν hν k (hle hk).1
  have h7 (k) (hk : k ∈ K) := hK₂ ν hν k (hle hk).2
  change X.op T₃ ν = _ at h5
  rw [h5]
  exact ⟨fun g => (d.LpiOp_comp_rho_inv_comp_eq_hilbertTrace χ ψ IW hmem (fun k hk => (h7 k hk).1)
      (fun k hk => (h6 k hk).2) g).symm,
    d.LpiOp_LpiSandwichOn χ ψ IW (fun _ ha _ hb _ hc _ he =>
      X.D.Lpi_mul_Lpi_of_isSquareIntegrable X.L X.hL hsq ψ IW hχ hν ha hb hc he) hK hmem h6 h7⟩

/-- If `Φ(g, ·)` and `g ↦ 𝒫_{H,ξ}(Φ(g, ·))` are in `𝒞(A_G(F)\G(F), χ⁻¹)`, then
`𝒫_{H,ξ}(g ↦ 𝒫_{H,ξ}(Φ(g, ·)))` is an iterated integral over `H(F)/A_{G,H}(F)`. -/
private theorem integral_integral_eq_xiIntegral (ψ : NontrivialAddChar F) {IW : d.IwasawaDatum}
    {Φ : ↥d.G → ↥d.G → ℂ} (h0 : ∀ g, Φ g ∈ d.HCSchwartzChi χ IW)
    (h1 : (fun g => d.xiIntegral χ ψ IW (Φ g)) ∈ d.HCSchwartzChi χ IW) :
    (∀ g, Integrable (fun q : d.HmodAGH => Φ g (Quotient.out q : ↥d.H) *
      d.xi ψ.toAddChar (Quotient.out q)) Measure.haar) ∧
    Integrable (fun q : d.HmodAGH => (∫ q' : d.HmodAGH, Φ (Quotient.out q : ↥d.H)
      (Quotient.out q' : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q') ∂Measure.haar) *
        d.xi ψ.toAddChar (Quotient.out q)) Measure.haar ∧
    ∫ q : d.HmodAGH, (∫ q' : d.HmodAGH, Φ (Quotient.out q : ↥d.H)
      (Quotient.out q' : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q') ∂Measure.haar) *
        d.xi ψ.toAddChar (Quotient.out q) ∂Measure.haar =
      d.xiIntegral χ ψ IW fun g => d.xiIntegral χ ψ IW (Φ g) := by
  have hE := (d.existsUnique_isXiExtension χ ψ IW).exists
  have hK (g) := d.xiIntegral_eq_integral_of_exists hE (h0 g)
  have h2 := d.xiIntegral_eq_integral_of_exists hE h1
  have h3 := integrable_of_mem_HCSchwartzChi ψ h1
  simp only [hK] at h2 h3 ⊢
  exact ⟨fun g => integrable_of_mem_HCSchwartzChi ψ (h0 g), h3, h2.symm⟩

namespace ChiPlancherel

variable (A : ChiPlancherel χ m) (ψ : NontrivialAddChar F) {IW : d.IwasawaDatum} {f f' : ↥d.G → ℂ}

/-- Lemma 9.2.3(iv) for a finite sum of wave packets of sections `T i`, `i ∈ S`: the integral of
`Φ(π)`, if `Φ(π_ν) = 𝓛_π(T i(ν))` on the slices of the orbits of `S` and `0` on the others. -/
private theorem xiIntegral_sum_wavePacketChi (IW : d.IwasawaDatum)
    {S : Finset A.ι} {T : ∀ i, (A.orbit i).Section}
    (hT : ∀ i ∈ S, (A.orbit i).IsSmoothSectionChi (T i)) {Φ : UnitaryRep ↥d.G → ℂ}
    (h1 : ∀ i ∈ S, ∀ ν ∈ (A.orbit i).L.chiSlice,
      d.LpiOp χ ψ IW ((A.orbit i).rep ν) ((A.orbit i).op (T i) ν) = Φ ((A.orbit i).rep ν))
    (h0 : ∀ i ∉ S, ∀ ν ∈ (A.orbit i).L.chiSlice, Φ ((A.orbit i).rep ν) = 0) :
    (fun g => ∑ i ∈ S, (A.orbit i).wavePacketChi (A.μ i) (T i) g) ∈ d.HCSchwartzChi χ IW ∧
    A.SpectralIntegrable Φ ∧
    d.xiIntegral χ ψ IW (fun g => ∑ i ∈ S, (A.orbit i).wavePacketChi (A.μ i) (T i) g) =
      A.spectralIntegral Φ := by
  have hmem := sum_mem_HCSchwartzChi d χ S fun i hi => A.wavePacketChi_mem i _ (hT i hi) IW
  obtain ⟨h2, h3⟩ := A.hasWeakOpChi_sum S hT
  have hL (i) (ν) (hν : ν ∈ (A.orbit i).L.chiSlice) :
      d.LpiOp χ ψ IW ((A.orbit i).rep ν) (opOfChi m ((A.orbit i).rep ν)
        fun g => ∑ i ∈ S, (A.orbit i).wavePacketChi (A.μ i) (T i) g) = Φ ((A.orbit i).rep ν) := by
    by_cases hi : i ∈ S
    · rw [(h2 i hi ν hν).opOfChi_eq, h1 i hi ν hν]
    · rw [(h3 i hi ν hν).opOfChi_eq, h0 i hi ν hν, LpiOp_zero]
  obtain ⟨h4, h5⟩ := A.xiIntegral_eq_spectralIntegral ψ hmem
  exact ⟨hmem, (spectralIntegrable_congr hL).1 h4, h5.trans (spectralIntegral_congr hL)⟩

/-- If `P = π(f)`, `Q = π(f'^∨)` with `f'^∨(g) = f'(g⁻¹)`, and `π` is a representation of the slice
of an orbit, then `Q^* = π(\bar{f'})` and the operator of `K^A_{f,f'}(g⁻¹, ·)` is `Q π(g⁻¹) P`. -/
private theorem opOfChi_kernelA_inv [m.IsHaarMeasure] (hf : f ∈ d.HCSchwartzChi χ IW)
    (hf' : LocalIsSchwartz F IW.xiHC d.logNormG f') {i : A.ι} {ν} (hν : ν ∈ (A.orbit i).L.chiSlice)
    {P Q} (hP : HasWeakOpChi m ((A.orbit i).rep ν) f P)
    (hQ : HasWeakOp ((A.orbit i).rep ν) (fun g => f' g⁻¹) Q) :
    opOfSchwartz ((A.orbit i).rep ν) (fun g => conj (f' g)) = ContinuousLinearMap.adjoint Q ∧
    ∀ g, opOfChi m ((A.orbit i).rep ν) (d.kernelA f f' g⁻¹) =
      Q ∘L ((A.orbit i).rep ν).ρ g⁻¹ ∘L P := by
  have hbar : HasWeakOp ((A.orbit i).rep ν) (fun g => star (f' g))
      (ContinuousLinearMap.adjoint Q) := by
    simpa only [inv_inv] using hQ.conj_inv
  have hπ := ParIndData.isTemperedChi_unramTwist (A.orbit i).isSquareIntegrable
    (A.hasCentralChar i) hν
  refine ⟨hbar.opOfSchwartz_eq, fun g => ?_⟩
  have h := (HasWeakOpChi.kernelA hπ hf hf' hP hbar g⁻¹).opOfChi_eq
  rwa [ContinuousLinearMap.adjoint_adjoint] at h

/-- **The sections `π(f) L_π π(\bar{f'})^*`**, which are `0` outside a finite set `S` of orbits. -/
private theorem exists_sections_kernelA [m.IsHaarMeasure] (hf : f ∈ d.HCSchwartzChi χ IW)
    (hf' : LocalIsSchwartz F IW.xiHC d.logNormG f') :
    ∃ (S : Finset A.ι) (T₃ : ∀ i, (A.orbit i).Section),
      (∀ i ∈ S, (A.orbit i).IsSmoothSectionChi (T₃ i)) ∧
      (∀ i ∈ S, ∀ ν ∈ (A.orbit i).L.chiSlice,
        (∀ g, hilbertTrace (((A.orbit i).rep ν).ρ g⁻¹ ∘L (A.orbit i).op (T₃ i) ν) =
          d.LpiOp χ ψ IW ((A.orbit i).rep ν)
            (opOfChi m ((A.orbit i).rep ν) (d.kernelA f f' g⁻¹))) ∧
        d.LpiOp χ ψ IW ((A.orbit i).rep ν) ((A.orbit i).op (T₃ i) ν) =
          d.LpiOp χ ψ IW ((A.orbit i).rep ν) (opOfChi m ((A.orbit i).rep ν) f) *
            conj (d.LpiOp χ ψ IW ((A.orbit i).rep ν)
              (opOfSchwartz ((A.orbit i).rep ν) fun g => conj (f' g)))) ∧
      ∀ i ∉ S, ∀ ν ∈ (A.orbit i).L.chiSlice,
        (∀ g, d.LpiOp χ ψ IW ((A.orbit i).rep ν)
          (opOfChi m ((A.orbit i).rep ν) (d.kernelA f f' g⁻¹)) = 0) ∧
        d.LpiOp χ ψ IW ((A.orbit i).rep ν) (opOfChi m ((A.orbit i).rep ν) f) *
          conj (d.LpiOp χ ψ IW ((A.orbit i).rep ν)
            (opOfSchwartz ((A.orbit i).rep ν) fun g => conj (f' g))) = 0 := by
  classical
  obtain ⟨S₁, T, hT, -, hT1, hT0⟩ := A.exists_eq_sum_opOfChi hf
  obtain ⟨S₂, R, hR, hR1, hR0⟩ := A.exists_hasWeakOp (localIsSchwartz_comp_inv hf')
  have hsand (i) (hi : i ∈ S₁ ∩ S₂) := (hT i (Finset.mem_inter.1 hi).1).exists_sandwich
    (hR i (Finset.mem_inter.1 hi).2) (A.hasCentralChar i) ψ IW
  -- one of the two operators is `0` if the orbit is not in `S₁ ∩ S₂`
  have hex (i) (hi : i ∉ S₁ ∩ S₂) (ν) (hν : ν ∈ (A.orbit i).L.chiSlice) :
      ∃ P Q, HasWeakOpChi m ((A.orbit i).rep ν) f P ∧
        HasWeakOp ((A.orbit i).rep ν) (fun g => f' g⁻¹) Q ∧ (P = 0 ∨ Q = 0) := by
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
    · exact (hi (Finset.mem_inter.2 ⟨h1, h2⟩)).elim
    · exact ⟨_, _, hT1 i h1 ν hν, hR0 i h2 ν hν, .inr rfl⟩
    · exact ⟨_, _, hT0 i h1 ν hν, hR1 i h2 ν hν, .inl rfl⟩
    · exact ⟨_, _, hT0 i h1 ν hν, hR0 i h2 ν hν, .inl rfl⟩
  choose! T₃ hT₃ using hsand
  refine ⟨S₁ ∩ S₂, T₃, fun i hi => (hT₃ i hi).1, fun i hi ν hν => ?_, fun i hi ν hν => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hi
    obtain ⟨h3, h4⟩ := A.opOfChi_kernelA_inv hf hf' hν (hT1 i h1 ν hν) (hR1 i h2 ν hν)
    obtain ⟨h5, h6⟩ := (hT₃ i hi).2 ν hν
    refine ⟨fun g => (h5 g).trans (by rw [h4]), ?_⟩
    rw [h6, (hT1 i h1 ν hν).opOfChi_eq, h3, LpiOp_adjoint, Complex.conj_conj]
  · obtain ⟨P, Q, hP, hQ, h⟩ := hex i hi ν hν
    obtain ⟨h3, h4⟩ := A.opOfChi_kernelA_inv hf hf' hν hP hQ
    simp only [h3, h4, hP.opOfChi_eq, LpiOp_adjoint, Complex.conj_conj]
    rcases h with rfl | rfl
    · simp only [ContinuousLinearMap.comp_zero, LpiOp_zero, zero_mul, implies_true, and_self]
    · simp only [ContinuousLinearMap.zero_comp, LpiOp_zero, mul_zero, implies_true, and_self]

/-- The first application of Lemma 9.2.3(iv): `𝒫_{H,ξ}(K^A_{f,f'}(g⁻¹, ·))` is, as a function of
`g`, the sum of the wave packets of the sections `T i` of `exists_sections_kernelA`. -/
private theorem xiIntegral_kernelA_eq_sum (hf : f ∈ d.HCSchwartzChi χ IW)
    (hf' : LocalIsSchwartz F IW.xiHC d.logNormG f') {S : Finset A.ι}
    {T : ∀ i, (A.orbit i).Section} (g : ↥d.G)
    (h1 : ∀ i ∈ S, ∀ ν ∈ (A.orbit i).L.chiSlice,
      hilbertTrace (((A.orbit i).rep ν).ρ g⁻¹ ∘L (A.orbit i).op (T i) ν) =
        d.LpiOp χ ψ IW ((A.orbit i).rep ν)
          (opOfChi m ((A.orbit i).rep ν) (d.kernelA f f' g⁻¹)))
    (h0 : ∀ i ∉ S, ∀ ν ∈ (A.orbit i).L.chiSlice, d.LpiOp χ ψ IW ((A.orbit i).rep ν)
      (opOfChi m ((A.orbit i).rep ν) (d.kernelA f f' g⁻¹)) = 0) :
    d.xiIntegral χ ψ IW (d.kernelA f f' g⁻¹) =
      ∑ i ∈ S, (A.orbit i).wavePacketChi (A.μ i) (T i) g := by
  have h2 := (A.xiIntegral_eq_spectralIntegral ψ (kernelA_mem_HCSchwartzChi hf hf' g⁻¹)).2
  refine h2.trans ((spectralIntegral_eq_sum S h0).trans ?_)
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [OrbitDatum.wavePacketChi_eq_sliceIntegral]
  exact ReducedLeviDatum.sliceIntegral_congr fun ν hν =>
    congrArg ((A.μ i ν : ℂ) * ·) (h1 i hi ν hν).symm

/-- **Thesis Lemma 9.2.3(v)** (Beuzart-Plessis, Astérisque 418, Lemma 7.2.2(v), pp. 164 and
166–167): for `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)` and `f' ∈ 𝒞(G(F))`,
`𝒫_{H,ξ}(h ↦ 𝒫_{H,ξ}(h' ↦ K^A_{f,f'}(h⁻¹, h')))
  = ∫_{𝒳_temp(G, χ)} 𝓛_π(π(f)) conj 𝓛_π(π(\bar{f'})) μ(π) dπ`.
The function of `h` on the left is in `𝒞(A_G(F)\G(F), χ⁻¹)`, and the right side converges
absolutely.  Here `π(f)` is an integral over `A_G(F)\G(F)` for the measure `m`, and
`π(\bar{f'}) = ∫_{G(F)} conj f'(g) π(g) dg`, with the same `dg` as in `K^A_{f,f'}`.

The function `f'` is in `𝒞(G(F))`, not equivariant: `K^A_{f,f'}` is an integral over `G(F)`, and
`conj f'` would otherwise transform by `χ`, not by `χ⁻¹`.

Three cases: `F` `p`-adic; over `ℝ` and `ℂ` for `f` with compactly supported Fourier transform. -/
theorem xiIntegral_xiIntegral_kernelA_eq_spectralIntegral [m.IsHaarMeasure]
    (hf : f ∈ d.HCSchwartzChi χ IW) (hf' : LocalIsSchwartz F IW.xiHC d.logNormG f') :
    (fun g => d.xiIntegral χ ψ IW (d.kernelA f f' g⁻¹)) ∈ d.HCSchwartzChi χ IW ∧
    A.SpectralIntegrable (fun π => d.LpiOp χ ψ IW π (opOfChi m π f) *
      conj (d.LpiOp χ ψ IW π (opOfSchwartz π fun g => conj (f' g)))) ∧
    d.xiIntegral χ ψ IW (fun h => d.xiIntegral χ ψ IW (d.kernelA f f' h⁻¹)) =
      A.spectralIntegral fun π => d.LpiOp χ ψ IW π (opOfChi m π f) *
        conj (d.LpiOp χ ψ IW π (opOfSchwartz π fun g => conj (f' g))) := by
  obtain ⟨S, T₃, hT₃, hS, h0⟩ := A.exists_sections_kernelA ψ hf hf'
  rw [funext fun g => A.xiIntegral_kernelA_eq_sum ψ hf hf' g
    (fun i hi ν hν => (hS i hi ν hν).1 g) fun i hi ν hν => (h0 i hi ν hν).1 g]
  exact A.xiIntegral_sum_wavePacketChi ψ IW hT₃ (Φ := fun π => d.LpiOp χ ψ IW π (opOfChi m π f) *
    conj (d.LpiOp χ ψ IW π (opOfSchwartz π fun g => conj (f' g))))
    (fun i hi ν hν => (hS i hi ν hν).2) fun i hi ν hν => (h0 i hi ν hν).2

/-- **Thesis Lemma 9.2.3(v) for the translates** `g ↦ f(x⁻¹ g y)` of `f`, which is the formula for
`K²_{f,f'}(x, y) = ∫ ∫ K^A_{f,f'}(h⁻¹ x, h' y) ξ(h') dh' ξ(h) dh` of Thesis Prop. 10.3.1(iii)
(Beuzart-Plessis, Astérisque 418, Prop. 9.2.1(iii), p. 198):
`K²_{f,f'}(x, y) = ∫_{𝒳_temp(G, χ)} 𝓛_π(π(x) π(f) π(y)⁻¹) conj 𝓛_π(π(\bar{f'})) μ(π) dπ`.

Three cases: `F` `p`-adic; over `ℝ` and `ℂ` for `f` with compactly supported Fourier transform. -/
theorem xiIntegral_xiIntegral_kernelA_translate [m.IsHaarMeasure]
    (hf : f ∈ d.HCSchwartzChi χ IW) (hf' : LocalIsSchwartz F IW.xiHC d.logNormG f') (x y : ↥d.G) :
    (fun g => d.xiIntegral χ ψ IW fun g' => d.kernelA f f' (g⁻¹ * x) (g' * y)) ∈
      d.HCSchwartzChi χ IW ∧
    A.SpectralIntegrable (fun π => d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi m π f ∘L π.ρ y⁻¹) *
      conj (d.LpiOp χ ψ IW π (opOfSchwartz π fun g => conj (f' g)))) ∧
    d.xiIntegral χ ψ IW (fun h => d.xiIntegral χ ψ IW fun h' =>
        d.kernelA f f' (h⁻¹ * x) (h' * y)) =
      A.spectralIntegral fun π => d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi m π f ∘L π.ρ y⁻¹) *
        conj (d.LpiOp χ ψ IW π (opOfSchwartz π fun g => conj (f' g))) := by
  have := isMulRightInvariant_of_haar m
  have hk (g) : (fun g' => d.kernelA f f' (g⁻¹ * x) (g' * y)) =
      d.kernelA (fun u => f (x⁻¹ * u * y)) f' g⁻¹ := funext fun g' =>
    integral_congr_ae (.of_forall fun u => congrArg (f · * f' u) (by group))
  simp only [hk]
  obtain ⟨h1, h2, h3⟩ := A.xiIntegral_xiIntegral_kernelA_eq_spectralIntegral ψ
    (translate_mem_HCSchwartzChi hf x y) hf'
  have hL (i) (ν) (hν : ν ∈ (A.orbit i).L.chiSlice) :=
    congrArg (fun T => d.LpiOp χ ψ IW ((A.orbit i).rep ν) T * conj (d.LpiOp χ ψ IW
      ((A.orbit i).rep ν) (opOfSchwartz ((A.orbit i).rep ν) fun g => conj (f' g))))
      (opOfChi_translate (m := m)
        (ParIndData.hasCentralChar_of_mem_chiSlice (A.hasCentralChar i) hν) hf.1 x y)
  exact ⟨h1, (spectralIntegrable_congr hL).1 h2, h3.trans (spectralIntegral_congr hL)⟩

/-- **The iterated integral of Thesis Prop. 10.3.1(iii)**, and of Lemma 9.2.3(v) at `x = y = 1`:
`∫ (∫ K^A_{f,f'}(h⁻¹ x, h' y) ξ(h') dh') ξ(h) dh
  = ∫_{𝒳_temp(G, χ)} 𝓛_π(π(x) π(f) π(y)⁻¹) conj 𝓛_π(π(\bar{f'})) μ(π) dπ`,
both integrals on the left being over `H(F)/A_{G,H}(F)` and absolutely convergent, in this order,
and the right side converging absolutely.  For `x = y = 1` the left side is
`∫ ∫ ∫_{G(F)} f(h g h') f'(g) dg ξ(h') dh' ξ(h) dh`.

Three cases: `F` `p`-adic; over `ℝ` and `ℂ` for `f` with compactly supported Fourier transform. -/
theorem integral_integral_kernelA_eq_spectralIntegral [m.IsHaarMeasure]
    (hf : f ∈ d.HCSchwartzChi χ IW) (hf' : LocalIsSchwartz F IW.xiHC d.logNormG f') (x y : ↥d.G) :
    let K₁ (h : ↥d.G) : ℂ := ∫ q : d.HmodAGH,
      d.kernelA f f' (h⁻¹ * x) ((Quotient.out q : ↥d.H) * y) *
        d.xi ψ.toAddChar (Quotient.out q) ∂Measure.haar
    (∀ h : ↥d.G, Integrable (fun q : d.HmodAGH => d.kernelA f f' (h⁻¹ * x)
      ((Quotient.out q : ↥d.H) * y) * d.xi ψ.toAddChar (Quotient.out q)) Measure.haar) ∧
    Integrable (fun q : d.HmodAGH => K₁ (Quotient.out q : ↥d.H) *
      d.xi ψ.toAddChar (Quotient.out q)) Measure.haar ∧
    A.SpectralIntegrable (fun π => d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi m π f ∘L π.ρ y⁻¹) *
      conj (d.LpiOp χ ψ IW π (opOfSchwartz π fun g => conj (f' g)))) ∧
    ∫ q : d.HmodAGH, K₁ (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q) ∂Measure.haar =
      A.spectralIntegral fun π => d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi m π f ∘L π.ρ y⁻¹) *
        conj (d.LpiOp χ ψ IW π (opOfSchwartz π fun g => conj (f' g))) := by
  intro K₁
  obtain ⟨h1, h2, h3⟩ := A.xiIntegral_xiIntegral_kernelA_translate ψ hf hf' x y
  have h0 (g : ↥d.G) : (fun g' => d.kernelA f f' (g⁻¹ * x) (g' * y)) ∈ d.HCSchwartzChi χ IW := by
    simpa only [inv_one, one_mul] using
      translate_mem_HCSchwartzChi (kernelA_mem_HCSchwartzChi hf hf' (g⁻¹ * x)) 1 y
  obtain ⟨h4, h5, h6⟩ := integral_integral_eq_xiIntegral ψ h0 h1
  exact ⟨h4, h5, h2, h6.trans h3⟩

end ChiPlancherel

end GSpinGGP.GGPData
