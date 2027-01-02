/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.PlancherelChi
import GSpinGGP.TraceFormula.WavePacketForm

/-!
# The spectral expansion of the `ξ`-integral (Thesis Lemma 9.2.3(iv))

Let `χ` be a unitary character of `A_G(F)`.  The measure `μ(π) dπ` on the set of tempered
representations with central character `χ` is given by a decomposition `A : ChiPlancherel χ m`: a
family of slices `π_ν`, `ν ∈ chiTorus`, with densities `μ_i(ν) dν`.

* `ChiPlancherel.spectralIntegral A Φ = ∑_i ∫_{chiTorus_i} μ_i(ν) Φ(π_ν) dν`, the integral
  `∫_{𝒳_temp(G, χ)} Φ(π) μ(π) dπ` of a function `Φ` of `π`, and `ChiPlancherel.SpectralIntegrable`,
  its absolute convergence.  It is a finite sum if `Φ` is `0` on almost all orbits
  (`spectralIntegral_eq_sum`), and depends only on the values of `Φ` on the slices
  (`spectralIntegral_congr`).
* `xiIntegral_eq_spectralIntegral` (Thesis Lemma 9.2.3(iv); Beuzart-Plessis, Astérisque 418,
  Lemma 7.2.2(iv), p. 164): for `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)`,
  `𝒫_{H,ξ}(f) = ∫ 𝓛_π(π(f)) μ(π) dπ`, and the right side converges absolutely.
* `xiIntegral_translate_eq_spectralIntegral`: the same for `g ↦ f(x⁻¹ g y)`, with
  `𝓛_π(π(x) π(f) π(y)⁻¹)`.
* `kernelK_eq_spectralIntegral`: `K(f, x) = ∫ 𝓛_π(π(x) π(f) π(x)⁻¹) μ(π) dπ`; at `x = 1` the left
  side is the convergent integral `∫_{H(F)/A_{G,H}(F)} f(h) ξ(h) dh`.

**Three cases.**  Everything here is for `F` `p`-adic, where the Fourier transform of every
`f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)` has compact support.  Over `ℝ` and `ℂ` the statement needs this as a
hypothesis on `f`; `spectralIntegral` has the same definition, with the compact group `chiTorus`
replaced by the vector space `i(a_M^G)^*`.
-/

open MeasureTheory

noncomputable section

namespace GSpinGGP.GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}
  {χ : CentralCharOn d} {m : Measure d.GmodAG}

/-! ## 1. Integrals over the tempered representations with central character `χ` -/

namespace OrbitDatum

variable (X : d.OrbitDatum) {E : Type*} [NormedAddCommGroup E]

/-- `∫_{chiTorus} φ(ν) dν` over the slice of an orbit, for a Haar measure `dν`; as in
`wavePacketChi`, the integrand is read off at the representative `q.out`. -/
def sliceIntegral [NormedSpace ℝ E] (φ : X.L.aMDual → E) : E :=
  letI : MeasurableSpace X.L.iaMF := borel X.L.iaMF
  haveI : BorelSpace X.L.iaMF := ⟨rfl⟩
  ∫ q : ↥X.L.chiTorus, φ (q : X.L.iaMF).out ∂(Measure.addHaar : Measure ↥X.L.chiTorus)

/-- The integral `sliceIntegral` converges absolutely. -/
def SliceIntegrable (φ : X.L.aMDual → E) : Prop :=
  letI : MeasurableSpace X.L.iaMF := borel X.L.iaMF
  haveI : BorelSpace X.L.iaMF := ⟨rfl⟩
  Integrable (fun q : ↥X.L.chiTorus => φ (q : X.L.iaMF).out)
    (Measure.addHaar : Measure ↥X.L.chiTorus)

variable {X}

/-- Only the values on the slice matter. -/
private theorem comp_out_congr {α : Type*} {φ φ' : X.L.aMDual → α}
    (h : ∀ ν ∈ X.L.chiSlice, φ ν = φ' ν) :
    (fun q : ↥X.L.chiTorus => φ (q : X.L.iaMF).out) =
      fun q : ↥X.L.chiTorus => φ' (q : X.L.iaMF).out :=
  funext fun q => h _ (X.L.mem_chiTorus_iff.1 q.property)

theorem sliceIntegral_congr [NormedSpace ℝ E] {φ φ' : X.L.aMDual → E}
    (h : ∀ ν ∈ X.L.chiSlice, φ ν = φ' ν) : X.sliceIntegral φ = X.sliceIntegral φ' := by
  unfold sliceIntegral
  rw [comp_out_congr h]

theorem sliceIntegrable_congr {φ φ' : X.L.aMDual → E} (h : ∀ ν ∈ X.L.chiSlice, φ ν = φ' ν) :
    X.SliceIntegrable φ ↔ X.SliceIntegrable φ' := by
  unfold SliceIntegrable
  rw [comp_out_congr h]

/-- **The `ξ`-integral of the wave packet of a smooth section over the slice**
(`ParIndData.xiIntegral_wavePacketChi` for an orbit). -/
theorem IsSmoothSectionChi.xiIntegral_wavePacketChi (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd X.D) d.AG fun a => ((χ.toHom a : Circle) : ℂ))
    {μ : X.L.aMDual → ℝ} (hμ : Continuous μ)
    (hμL : ∀ ν, ∀ γ ∈ X.L.dualLattice, μ (ν + γ) = μ ν) {T : X.Section}
    (hT : X.IsSmoothSectionChi T) :
    X.SliceIntegrable (fun ν => (μ ν : ℂ) * d.LpiOp χ ψ IW (X.rep ν) (X.op T ν)) ∧
      d.xiIntegral χ ψ IW (X.wavePacketChi μ T) =
        X.sliceIntegral fun ν => (μ ν : ℂ) * d.LpiOp χ ψ IW (X.rep ν) (X.op T ν) := by
  obtain ⟨K', hK'o, hK'⟩ := hT.isBiInvariant
  exact ParIndData.xiIntegral_wavePacketChi ψ IW X.isSquareIntegrable hχ hμ hμL hK'o
    (fun ν hν => (hT.contDiff ν hν).continuous) hK' fun ν hν γ hγ =>
      hT.isIntertwiningInvariant.map_add hν
        (X.L.chiSlice.add_mem hν (X.L.dualLattice_le_chiSlice hγ)) hγ

end OrbitDatum

namespace ChiPlancherel

variable (A : ChiPlancherel χ m)

/-- **The integral `∫_{𝒳_temp(G, χ)} Φ(π) μ(π) dπ`** (Thesis §2.6; Beuzart-Plessis, Astérisque 418,
§2.6, p. 51) over the tempered representations with central character `χ`:
`∑_i ∫_{chiTorus_i} μ_i(ν) Φ(π_ν) dν`, over the orbits `𝒪_i` of the decomposition.  The sum is
`∑'`; it is finite in the applications (`spectralIntegral_eq_sum`).

Three cases: over `ℝ` and `ℂ` the definition is the same, with `i(a_M^G)^*` for `chiTorus`. -/
def spectralIntegral (Φ : UnitaryRep ↥d.G → ℂ) : ℂ :=
  ∑' i, (A.orbit i).sliceIntegral fun ν => (A.μ i ν : ℂ) * Φ ((A.orbit i).rep ν)

/-- **Absolute convergence of `spectralIntegral`**: the integrals over the slices converge
absolutely, and so does the sum over the orbits, `∑_i ∫ |μ_i(ν) Φ(π_ν)| dν < ∞`. -/
def SpectralIntegrable (Φ : UnitaryRep ↥d.G → ℂ) : Prop :=
  (∀ i, (A.orbit i).SliceIntegrable fun ν => (A.μ i ν : ℂ) * Φ ((A.orbit i).rep ν)) ∧
    Summable fun i => (A.orbit i).sliceIntegral fun ν => ‖(A.μ i ν : ℂ) * Φ ((A.orbit i).rep ν)‖

variable {A}

/-- `spectralIntegral` depends only on the values of `Φ` on the slices. -/
theorem spectralIntegral_congr {Φ Φ' : UnitaryRep ↥d.G → ℂ}
    (h : ∀ i, ∀ ν ∈ (A.orbit i).L.chiSlice, Φ ((A.orbit i).rep ν) = Φ' ((A.orbit i).rep ν)) :
    A.spectralIntegral Φ = A.spectralIntegral Φ' :=
  tsum_congr fun i => OrbitDatum.sliceIntegral_congr fun ν hν => by rw [h i ν hν]

theorem spectralIntegrable_congr {Φ Φ' : UnitaryRep ↥d.G → ℂ}
    (h : ∀ i, ∀ ν ∈ (A.orbit i).L.chiSlice, Φ ((A.orbit i).rep ν) = Φ' ((A.orbit i).rep ν)) :
    A.SpectralIntegrable Φ ↔ A.SpectralIntegrable Φ' :=
  and_congr
    (forall_congr' fun i => OrbitDatum.sliceIntegrable_congr fun ν hν => by rw [h i ν hν])
    (summable_congr fun i => OrbitDatum.sliceIntegral_congr fun ν hν => by rw [h i ν hν])

/-- **`spectralIntegral` is a finite sum** if `Φ` is `0` on the slices of the orbits outside `S`. -/
theorem spectralIntegral_eq_sum {Φ : UnitaryRep ↥d.G → ℂ} (S : Finset A.ι)
    (h : ∀ i ∉ S, ∀ ν ∈ (A.orbit i).L.chiSlice, Φ ((A.orbit i).rep ν) = 0) :
    A.spectralIntegral Φ =
      ∑ i ∈ S, (A.orbit i).sliceIntegral fun ν => (A.μ i ν : ℂ) * Φ ((A.orbit i).rep ν) :=
  tsum_eq_sum fun i hi => (OrbitDatum.sliceIntegral_congr (φ' := fun _ => 0) fun ν hν => by
    rw [h i hi ν hν, mul_zero]).trans (integral_zero _ _)

/-- Absolute convergence, if `Φ` is `0` on the slices of the orbits outside `S`. -/
theorem spectralIntegrable_of_finset {Φ : UnitaryRep ↥d.G → ℂ} (S : Finset A.ι)
    (h : ∀ i ∉ S, ∀ ν ∈ (A.orbit i).L.chiSlice, Φ ((A.orbit i).rep ν) = 0)
    (hS : ∀ i ∈ S, (A.orbit i).SliceIntegrable fun ν => (A.μ i ν : ℂ) * Φ ((A.orbit i).rep ν)) :
    A.SpectralIntegrable Φ := by
  refine ⟨fun i => ?_, summable_of_ne_finset_zero (s := S) fun i hi => ?_⟩
  · by_cases hi : i ∈ S
    · exact hS i hi
    · refine (OrbitDatum.sliceIntegrable_congr (φ' := fun _ => 0) fun ν hν => ?_).2
        (integrable_zero _ _ _)
      rw [h i hi ν hν, mul_zero]
  · refine (OrbitDatum.sliceIntegral_congr (φ' := fun _ => 0) fun ν hν => ?_).trans
      (integral_zero _ _)
    rw [h i hi ν hν, mul_zero, norm_zero]

/-! ## 2. The spectral expansion -/

variable (A) (ψ : NontrivialAddChar F) {IW : d.IwasawaDatum} {f : ↥d.G → ℂ}

/-- **Thesis Lemma 9.2.3(iv)** (Beuzart-Plessis, Astérisque 418, Lemma 7.2.2(iv), pp. 164–165): for
`f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)`,
`𝒫_{H,ξ}(f) = ∫_{𝒳_temp(G, χ)} 𝓛_π(π(f)) μ(π) dπ`, and the right side converges absolutely.
Here `π(f) = ∫_{A_G(F)\G(F)} f(g) π(g) dm(g)`, and `μ(π) dπ` is the Plancherel measure for `m`.
The left side is the integral `∫_{H(F)/A_{G,H}(F)} f(h) ξ(h) dh` (`xiIntegral_eq_kernelK`), which
converges absolutely (`integrable_of_mem_HCSchwartzChi`).

Three cases: `F` `p`-adic, where the Fourier transform of `f` has compact support; over `ℝ` and `ℂ`
this is a hypothesis on `f`. -/
theorem xiIntegral_eq_spectralIntegral (hf : f ∈ d.HCSchwartzChi χ IW) :
    A.SpectralIntegrable (fun π => d.LpiOp χ ψ IW π (opOfChi m π f)) ∧
      d.xiIntegral χ ψ IW f = A.spectralIntegral fun π => d.LpiOp χ ψ IW π (opOfChi m π f) := by
  obtain ⟨S, T, hT, hfS, h1, h2⟩ := A.exists_eq_sum_opOfChi hf
  have h0 (i) (hi : i ∉ S) (ν) (hν : ν ∈ (A.orbit i).L.chiSlice) :
      d.LpiOp χ ψ IW ((A.orbit i).rep ν) (opOfChi m ((A.orbit i).rep ν) f) = 0 := by
    rw [(h2 i hi ν hν).opOfChi_eq, LpiOp_zero]
  have h3 (i) (hi : i ∈ S) := (hT i hi).xiIntegral_wavePacketChi ψ IW (A.hasCentralChar i)
    (A.contDiff_μ i).continuous (A.μ_add i)
  have h4 (i) (hi : i ∈ S) (ν) (hν : ν ∈ (A.orbit i).L.chiSlice) :
      (A.μ i ν : ℂ) * d.LpiOp χ ψ IW ((A.orbit i).rep ν) (opOfChi m ((A.orbit i).rep ν) f) =
        A.μ i ν * d.LpiOp χ ψ IW ((A.orbit i).rep ν) ((A.orbit i).op (T i) ν) := by
    rw [(h1 i hi ν hν).opOfChi_eq]
  refine ⟨spectralIntegrable_of_finset S h0 fun i hi =>
    (OrbitDatum.sliceIntegrable_congr (h4 i hi)).2 (h3 i hi).1, ?_⟩
  have h5 : f = ∑ i ∈ S, (A.orbit i).wavePacketChi (A.μ i) (T i) :=
    funext fun g => (hfS g).trans (Finset.sum_apply _ _ _).symm
  rw [spectralIntegral_eq_sum S h0, h5, xiIntegral_sum ψ S fun i hi =>
    HCSchwartzChi_subset_weakSchwartzChi d χ IW (A.wavePacketChi_mem i _ (hT i hi) IW), ← h5]
  exact Finset.sum_congr rfl fun i hi =>
    (h3 i hi).2.trans (OrbitDatum.sliceIntegral_congr (h4 i hi)).symm

/-- On the slices, `π(f^{x,y}) = π(x) π(f) π(y)⁻¹` for `f^{x,y}(g) = f(x⁻¹ g y)`. -/
theorem opOfChi_translate [m.IsMulLeftInvariant] [m.IsMulRightInvariant]
    (hf : f ∈ d.HCSchwartzChi χ IW) (x y : ↥d.G) (i : A.ι) {ν : (A.orbit i).L.aMDual}
    (hν : ν ∈ (A.orbit i).L.chiSlice) :
    opOfChi m ((A.orbit i).rep ν) (fun g => f (x⁻¹ * g * y)) =
      ((A.orbit i).rep ν).ρ x ∘L opOfChi m ((A.orbit i).rep ν) f ∘L ((A.orbit i).rep ν).ρ y⁻¹ := by
  obtain ⟨S, T, -, -, h1, h2⟩ := A.exists_eq_sum_opOfChi hf
  have h : ∃ R, HasWeakOpChi m ((A.orbit i).rep ν) f R := by
    by_cases hi : i ∈ S
    · exact ⟨_, h1 i hi ν hν⟩
    · exact ⟨_, h2 i hi ν hν⟩
  obtain ⟨R, hR⟩ := h
  rw [hR.opOfChi_eq]
  exact (hR.translate (ParIndData.hasCentralChar_of_mem_chiSlice (A.hasCentralChar i) hν) hf.1
    x y).opOfChi_eq

/-- **Thesis Lemma 9.2.3(iv) for the translates** `g ↦ f(x⁻¹ g y)` of
`f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)` (the form used in Thesis (9.4.5) and in Chapters 10 and 11;
Beuzart-Plessis, Astérisque 418, (7.5.5)):
`𝒫_{H,ξ}(L(x) R(y) f) = ∫_{𝒳_temp(G, χ)} 𝓛_π(π(x) π(f) π(y)⁻¹) μ(π) dπ`.

Three cases: `F` `p`-adic; over `ℝ` and `ℂ` for `f` with compactly supported Fourier transform. -/
theorem xiIntegral_translate_eq_spectralIntegral [m.IsMulLeftInvariant] [m.IsMulRightInvariant]
    (hf : f ∈ d.HCSchwartzChi χ IW) (x y : ↥d.G) :
    A.SpectralIntegrable (fun π => d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi m π f ∘L π.ρ y⁻¹)) ∧
      d.xiIntegral χ ψ IW (fun g => f (x⁻¹ * g * y)) =
        A.spectralIntegral fun π => d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi m π f ∘L π.ρ y⁻¹) := by
  obtain ⟨h1, h2⟩ := A.xiIntegral_eq_spectralIntegral ψ (translate_mem_HCSchwartzChi hf x y)
  have h (i) (ν) (hν : ν ∈ (A.orbit i).L.chiSlice) :=
    congrArg (d.LpiOp χ ψ IW ((A.orbit i).rep ν)) (A.opOfChi_translate hf x y i hν)
  exact ⟨(spectralIntegrable_congr h).1 h1, h2.trans (spectralIntegral_congr h)⟩

/-- **The spectral expansion of `K(f, x) = ∫_{H(F)/A_{G,H}(F)} f(x⁻¹ h x) ξ(h) dh`** for
`f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)`: `K(f, x) = ∫_{𝒳_temp(G, χ)} 𝓛_π(π(x) π(f) π(x)⁻¹) μ(π) dπ`.  At `x = 1`
this is Thesis Lemma 9.2.3(iv) with the left side as printed.

Three cases: `F` `p`-adic; over `ℝ` and `ℂ` for `f` with compactly supported Fourier transform. -/
theorem kernelK_eq_spectralIntegral [m.IsMulLeftInvariant] [m.IsMulRightInvariant]
    (hf : f ∈ d.HCSchwartzChi χ IW) (x : ↥d.G) :
    kernelK d ψ f x =
      A.spectralIntegral fun π => d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi m π f ∘L π.ρ x⁻¹) := by
  rw [← (A.xiIntegral_translate_eq_spectralIntegral ψ hf x x).2,
    xiIntegral_eq_kernelK ψ (translate_mem_HCSchwartzChi hf x x)]
  simp only [kernelK, kernelIntegrand, inv_one, one_mul, mul_one]

end ChiPlancherel

end GSpinGGP.GGPData
