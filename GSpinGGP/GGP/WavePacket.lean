/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndMultiplier
import GSpinGGP.Literature.WavePacket

/-!
# Wave packets for an arbitrary compact subgroup `K` with `G = P K`

The compact picture of `ν ↦ i_P^G(σ_{iν})`, hence the smoothness of a family `ν ↦ T_ν`, depends on
the compact subgroup `K` of the datum.  The literature treats a special maximal compact `K₀`
(`waldspurger2003_prop_VII_2_1`).  Here the statement is extended to every compact `K` with
`G = P K` (`ParIndData.exists_wavePacket`), by comparing the compact pictures of `K` and `K₀`.

## The comparison

Let `D` be a datum and `D₀ = D.changeK K₀` the same datum with `K₀` in place of `K`.

* `ParIndData.changeKEquiv`: the spaces of continuous induced functions of `D` and `D₀` are equal
  and their norms are proportional (`IwasawaDecomp.exists_integral_K_eq_mul`), so that a multiple
  of the identity is a unitary `G(F)`-equivalence `U`.  The factor does not depend on `ν`.
* The two identifications of `i_P^G(σ_{iν})` with `i_P^G(σ)` differ by multiplication by
  `e^{i⟨ν, h⟩}`, `h = H_P^K − H_P^{K₀}`.  The function `h` is continuous, left `P(F)`-invariant and
  has values in the lattice `𝒜_{M,F}`, so it is locally constant, and the multiplication is smooth
  in `ν` for the operator norm (`contDiff_twistMul`).
* `T_ν` for `D` thus corresponds to a smooth family for `D₀` (`changeSection`), and all the terms
  of the statement are carried over by the unitary equivalences `U_ν`.

**Three cases.**  The file is non-archimedean, as the axiom is.  Over `ℝ` and `ℂ` the comparison of
two `K` is the same with `h` a smooth function on `P\G` instead of a finitely valued one.
-/

noncomputable section

open Topology MeasureTheory
open scoped InnerProductSpace ContDiff

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace ParIndData


/-! ## 1. Transport of a section along equivalences

Two data `D`, `D₀` for the same Levi subgroup, unitary equivalences `U ν : π_ν ≃ π_ν⁰` between the
representations attached to them, and sections `T`, `T₀` with `T₀_ν = U_ν T_ν U_ν⁻¹`. -/

section Transport

variable {L : d.ReducedLeviDatum} {D D₀ : d.ParIndData} {hL : d.IsLevi D.FW D.FV L.M}
  {hL₀ : d.IsLevi D₀.FW D₀.FV L.M}
  {U : ∀ ν : L.aMDual, (d.parInd (D.unramTwist L hL ν)).H ≃ₗᵢ[ℂ]
    (d.parInd (D₀.unramTwist L hL₀ ν)).H}
  {T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
  {T₀ : L.aMDual → (d.parInd D₀).H →L[ℂ] (d.parInd D₀).H}

/-- **The wave packets of `T` and `T₀` are equal.** -/
private theorem wavePacket_eq_of_equiv
    (hU : ∀ ν g v, U ν ((d.parInd (D.unramTwist L hL ν)).ρ g v) =
      (d.parInd (D₀.unramTwist L hL₀ ν)).ρ g (U ν v))
    (hT : ∀ ν v, D₀.twistConj L hL₀ ν (T₀ ν) (U ν v) = U ν (D.twistConj L hL ν (T ν) v))
    (μ : L.aMDual → ℝ) : D₀.wavePacket L hL₀ μ T₀ = D.wavePacket L hL μ T := by
  funext g
  let _ : MeasurableSpace L.iaMF := borel L.iaMF
  have _ : BorelSpace L.iaMF := ⟨rfl⟩
  refine integral_congr_ae (.of_forall fun q => congrArg (((μ q.out : ℝ) : ℂ) * ·) ?_)
  refine Eq.trans (congrArg hilbertTrace ?_)
    (hilbertTrace_conj (U q.out).toContinuousLinearEquiv
      ((d.parInd (D.unramTwist L hL q.out)).ρ g⁻¹ ∘L D.twistConj L hL q.out (T q.out)))
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (U q.out).surjective v
  change (d.parInd (D₀.unramTwist L hL₀ q.out)).ρ g⁻¹ (D₀.twistConj L hL₀ q.out (T₀ q.out)
    (U q.out v)) = U q.out ((d.parInd (D.unramTwist L hL q.out)).ρ g⁻¹
      (D.twistConj L hL q.out (T q.out) ((U q.out).symm (U q.out v))))
  rw [hT, hU, LinearIsometryEquiv.symm_apply_apply]

private theorem IsBiInvariantSection.of_equiv
    (hU : ∀ ν g v, U ν ((d.parInd (D.unramTwist L hL ν)).ρ g v) =
      (d.parInd (D₀.unramTwist L hL₀ ν)).ρ g (U ν v))
    (hT : ∀ ν v, D₀.twistConj L hL₀ ν (T₀ ν) (U ν v) = U ν (D.twistConj L hL ν (T ν) v))
    {K' : Subgroup ↥d.G} (h : D.IsBiInvariantSection L hL K' T) :
    D₀.IsBiInvariantSection L hL₀ K' T₀ := by
  intro ν k hk
  obtain ⟨h1, h2⟩ := h ν k hk
  constructor <;> refine ContinuousLinearMap.ext fun v => ?_ <;>
    obtain ⟨v, rfl⟩ := (U ν).surjective v
  · change (d.parInd (D₀.unramTwist L hL₀ ν)).ρ k (D₀.twistConj L hL₀ ν (T₀ ν) (U ν v)) = _
    rw [hT, ← hU]
    exact congrArg (fun S => U ν (S v)) h1
  · change D₀.twistConj L hL₀ ν (T₀ ν) ((d.parInd (D₀.unramTwist L hL₀ ν)).ρ k (U ν v)) = _
    rw [← hU, hT, hT]
    exact congrArg (fun S => U ν (S v)) h2

private theorem IsIntertwiningInvariant.of_equiv
    (hU : ∀ ν g v, U ν ((d.parInd (D.unramTwist L hL ν)).ρ g v) =
      (d.parInd (D₀.unramTwist L hL₀ ν)).ρ g (U ν v))
    (hT : ∀ ν v, D₀.twistConj L hL₀ ν (T₀ ν) (U ν v) = U ν (D.twistConj L hL ν (T ν) v))
    (h : D.IsIntertwiningInvariant L hL T) : D₀.IsIntertwiningInvariant L hL₀ T₀ := by
  intro ν ν' A hA
  -- `B = U_{ν'}⁻¹ A U_ν`
  let B : (d.parInd (D.unramTwist L hL ν)).H →L[ℂ] (d.parInd (D.unramTwist L hL ν')).H :=
    (U ν').symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L A ∘L
      (U ν).toContinuousLinearEquiv.toContinuousLinearMap
  have hUB (v : (d.parInd (D.unramTwist L hL ν)).H) : U ν' (B v) = A (U ν v) :=
    (U ν').apply_symm_apply _
  have hB := h ν ν' B fun g v => (U ν').injective (by rw [hU, hUB, hUB, hU, hA])
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (U ν).surjective v
  change A (D₀.twistConj L hL₀ ν (T₀ ν) (U ν v)) = D₀.twistConj L hL₀ ν' (T₀ ν') (A (U ν v))
  rw [hT, ← hUB, ← hUB, hT]
  exact congrArg (fun S => U ν' (S v)) hB

/-- The coefficients of `π_ν` are those of `π_ν⁰`. -/
private theorem coeff_of_equiv
    (hU : ∀ ν g v, U ν ((d.parInd (D.unramTwist L hL ν)).ρ g v) =
      (d.parInd (D₀.unramTwist L hL₀ ν)).ρ g (U ν v))
    (hT : ∀ ν v, D₀.twistConj L hL₀ ν (T₀ ν) (U ν v) = U ν (D.twistConj L hL ν (T ν) v))
    {f : ↥d.G → ℂ} (h : ∀ ν, ∀ v ∈ smoothVectors (d.parInd (D₀.unramTwist L hL₀ ν)),
      ∀ w ∈ smoothVectors (d.parInd (D₀.unramTwist L hL₀ ν)),
      Integrable (fun g => f g * ⟪w, (d.parInd (D₀.unramTwist L hL₀ ν)).ρ g v⟫_ℂ)
        (Measure.haar : Measure ↥d.G) ∧
      ∫ g, f g * ⟪w, (d.parInd (D₀.unramTwist L hL₀ ν)).ρ g v⟫_ℂ
        ∂(Measure.haar : Measure ↥d.G) = ⟪w, D₀.twistConj L hL₀ ν (T₀ ν) v⟫_ℂ)
    (ν : L.aMDual) (v : (d.parInd (D.unramTwist L hL ν)).H)
    (hv : v ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)))
    (w : (d.parInd (D.unramTwist L hL ν)).H)
    (hw : w ∈ smoothVectors (d.parInd (D.unramTwist L hL ν))) :
    Integrable (fun g => f g * ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ g v⟫_ℂ)
        (Measure.haar : Measure ↥d.G) ∧
      ∫ g, f g * ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ g v⟫_ℂ
        ∂(Measure.haar : Measure ↥d.G) = ⟪w, D.twistConj L hL ν (T ν) v⟫_ℂ := by
  have hs {x : (d.parInd (D.unramTwist L hL ν)).H}
      (hx : x ∈ smoothVectors (d.parInd (D.unramTwist L hL ν))) :
      U ν x ∈ smoothVectors (d.parInd (D₀.unramTwist L hL₀ ν)) :=
    map_mem_smoothVectors (A := (U ν).toContinuousLinearEquiv.toContinuousLinearMap) (hU ν) hx
  have h1 := h ν (U ν v) (hs hv) (U ν w) (hs hw)
  simp only [← hU, hT, LinearIsometryEquiv.inner_map_map] at h1
  exact h1

end Transport

variable (D : d.ParIndData)

/-! ## 2. Change of the compact subgroup -/

variable (K₀ : Subgroup ↥d.G) (hK₀ : IsCompact (K₀ : Set ↥d.G))
  (hPK : ∀ g : ↥d.G, ∃ p ∈ d.whittB D.FW D.FV, ∃ k ∈ K₀, g = p * k)

/-- The datum `D` with the compact subgroup `K₀` in place of `D.K`. -/
abbrev changeK : d.ParIndData := { D with K := K₀, isCompact_K := hK₀, mul_eq := hPK }

/-- The norms attached to `D.K` and `K₀` are proportional, with a constant depending only on `P`,
`D.K` and `K₀`. -/
private theorem exists_ratio (hK₀ : IsCompact (K₀ : Set ↥d.G))
    (hPK : ∀ g : ↥d.G, ∃ p ∈ d.whittB D.FW D.FV, ∃ k ∈ K₀, g = p * k) :
    haveI : CompactSpace ↥K₀ := isCompact_iff_compactSpace.1 hK₀
    ∃ c : ℝ, 0 < c ∧ ∀ φ : ↥d.G → ℂ, Continuous φ →
    (∀ (p : ↥D.P) (x : ↥d.G), φ ((p : ↥d.G) * x) = (D.toIwasawaDecomp.delta p : ℂ) * φ x) →
      ∫ k : ↥D.K, φ k ∂(Measure.haar : Measure ↥D.K) =
        c * ∫ k : ↥K₀, φ k ∂(Measure.haar : Measure ↥K₀) :=
  D.toIwasawaDecomp.exists_integral_K_eq_mul (D.changeK K₀ hK₀ hPK).toIwasawaDecomp rfl

/-- The square root of the ratio of the two integrals. -/
private def ratio : ℝ := Real.sqrt (D.exists_ratio K₀ hK₀ hPK).choose

private theorem ratio_pos : 0 < D.ratio K₀ hK₀ hPK :=
  Real.sqrt_pos.2 (D.exists_ratio K₀ hK₀ hPK).choose_spec.1

/-- `f ↦ √c f`, from the functions for `D` to the functions for `D.changeK`. -/
private def changeKPre : D.Pre ≃ₗ[ℂ] (D.changeK K₀ hK₀ hPK).Pre :=
  (LinearEquiv.smulOfNeZero ℂ ↥D.contSpace ((D.ratio K₀ hK₀ hPK : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.2 (D.ratio_pos K₀ hK₀ hPK).ne') :
      ↥D.contSpace ≃ₗ[ℂ] ↥D.contSpace)

private theorem norm_changeKPre (f : D.Pre) : ‖D.changeKPre K₀ hK₀ hPK f‖ = ‖f‖ := by
  obtain ⟨hc, h⟩ := (D.exists_ratio K₀ hK₀ hPK).choose_spec
  set c := (D.exists_ratio K₀ hK₀ hPK).choose
  rw [norm_def, norm_def]
  congr 2
  have h1 := h (fun x => ⟪D.toFun f x, D.toFun f x⟫_ℂ)
    ((D.continuous_toFun f).inner (D.continuous_toFun f)) fun p x => D.inner_toFun_mul f f p x
  refine Eq.trans ?_ h1.symm
  have : CompactSpace ↥K₀ := isCompact_iff_compactSpace.1 hK₀
  change ∫ k : ↥K₀, ⟪((D.ratio K₀ hK₀ hPK : ℝ) : ℂ) • D.toFun f k,
    ((D.ratio K₀ hK₀ hPK : ℝ) : ℂ) • D.toFun f k⟫_ℂ ∂(Measure.haar : Measure ↥K₀) = _
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun k => ?_)
  change ⟪((D.ratio K₀ hK₀ hPK : ℝ) : ℂ) • D.toFun f k,
    ((D.ratio K₀ hK₀ hPK : ℝ) : ℂ) • D.toFun f k⟫_ℂ = (c : ℂ) * _
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    show D.ratio K₀ hK₀ hPK * D.ratio K₀ hK₀ hPK = c from Real.mul_self_sqrt hc.le]

/-- **The representation `i_P^G(σ)` does not depend on `K`**: a positive multiple of the identity on
continuous induced functions extends to a unitary map between the completions for `D.K` and `K₀`
(`changeKEquiv_ρ` for the equivariance). -/
def changeKEquiv : (d.parInd D).H ≃ₗᵢ[ℂ] (d.parInd (D.changeK K₀ hK₀ hPK)).H :=
  (D.changeKPre K₀ hK₀ hPK).extendOfIsometry
    (UniformSpace.Completion.toComplL : D.Pre →L[ℂ] D.Hil).toLinearMap
    (UniformSpace.Completion.toComplL :
      (D.changeK K₀ hK₀ hPK).Pre →L[ℂ] (D.changeK K₀ hK₀ hPK).Hil).toLinearMap
    UniformSpace.Completion.denseRange_coe UniformSpace.Completion.denseRange_coe
    (fun f => (UniformSpace.Completion.norm_coe _).trans
      ((D.norm_changeKPre K₀ hK₀ hPK f).trans (UniformSpace.Completion.norm_coe _).symm))

private theorem changeKEquiv_coe (f : D.Pre) :
    D.changeKEquiv K₀ hK₀ hPK (f : D.Hil) =
      ((D.changeKPre K₀ hK₀ hPK f : (D.changeK K₀ hK₀ hPK).Pre) : (D.changeK K₀ hK₀ hPK).Hil) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

theorem changeKEquiv_ρ (g : ↥d.G) (v : (d.parInd D).H) :
    D.changeKEquiv K₀ hK₀ hPK ((d.parInd D).ρ g v) =
      (d.parInd (D.changeK K₀ hK₀ hPK)).ρ g (D.changeKEquiv K₀ hK₀ hPK v) := by
  refine comm_rho_of_coe (D₂ := D.changeK K₀ hK₀ hPK)
    (D.changeKEquiv K₀ hK₀ hPK).toContinuousLinearEquiv.toContinuousLinearMap g (fun f => ?_) v
  change D.changeKEquiv K₀ hK₀ hPK (D.rho g (f : D.Hil)) =
    (D.changeK K₀ hK₀ hPK).rho g (D.changeKEquiv K₀ hK₀ hPK (f : D.Hil))
  rw [rho_coe, changeKEquiv_coe, changeKEquiv_coe, rho_coe]
  rfl

/-! ## 3. The two compact pictures -/

variable (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-- `h = H_P^K − H_P^{K₀}`, the difference of the functions `H_P` for the two compact subgroups. -/
private def hDiff (g : ↥d.G) : L.aM :=
  L.hP hL D.K D.isCompact_K D.mul_eq g - L.hP hL K₀ hK₀ hPK g

private theorem hDiff_mul (p : ↥D.P) (g : ↥d.G) :
    D.hDiff K₀ hK₀ hPK L hL ((p : ↥d.G) * g) = D.hDiff K₀ hK₀ hPK L hL g := by
  rw [hDiff, hDiff, L.hP_mul_left hL D.isCompact_K D.mul_eq p g, L.hP_mul_left hL hK₀ hPK p g,
    add_sub_add_left_eq_sub]

private theorem continuous_hDiff : Continuous (D.hDiff K₀ hK₀ hPK L hL) :=
  (D.continuous_hP L hL).sub ((D.changeK K₀ hK₀ hPK).continuous_hP L hL)

private theorem hDiff_mem (g : ↥d.G) : D.hDiff K₀ hK₀ hPK L hL g ∈ L.rangeHM := by
  have h (K : Subgroup ↥d.G) (hK : IsCompact (K : Set ↥d.G))
      (hm : ∀ g : ↥d.G, ∃ p ∈ d.whittB D.FW D.FV, ∃ k ∈ K, g = p * k) :
      L.hP hL K hK hm g ∈ L.rangeHM := by
    obtain ⟨p, hp, k, hk, rfl⟩ := hm g
    exact ⟨_, (L.hP_eq hL hK hm ⟨p, hp⟩ hk).symm⟩
  exact L.rangeHM.sub_mem (h _ _ _) (h _ _ _)

/-- `h` is locally constant: it is continuous with values in a lattice. -/
private theorem isLocallyConstant_hDiff : IsLocallyConstant (D.hDiff K₀ hK₀ hPK L hL) := by
  have : DiscreteTopology ↥L.rangeHM := L.rangeHM_isLattice.1
  have h : IsLocallyConstant fun g => (⟨_, D.hDiff_mem K₀ hK₀ hPK L hL g⟩ : ↥L.rangeHM) :=
    (IsLocallyConstant.iff_continuous _).2 ((D.continuous_hDiff K₀ hK₀ hPK L hL).subtype_mk _)
  exact h.comp Subtype.val

/-- Multiplication by `e^{i⟨ν, h⟩}` on the Hilbert space (`twistMul`). -/
private def twistDiff : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H :=
  D.twistMul (D.hDiff_mul K₀ hK₀ hPK L hL) (D.isLocallyConstant_hDiff K₀ hK₀ hPK L hL)

/-- `changeKEquiv` for the datum of `π_ν = i_P^G(σ_{iν})`; `U_ν` below. -/
private def equivTwist (ν : L.aMDual) : (d.parInd (D.unramTwist L hL ν)).H ≃ₗᵢ[ℂ]
    (d.parInd ((D.changeK K₀ hK₀ hPK).unramTwist L hL ν)).H :=
  (D.unramTwist L hL ν).changeKEquiv K₀ hK₀ hPK

private theorem equivTwist_ρ (ν : L.aMDual) (g : ↥d.G) (v : (d.parInd (D.unramTwist L hL ν)).H) :
    D.equivTwist K₀ hK₀ hPK L hL ν ((d.parInd (D.unramTwist L hL ν)).ρ g v) =
      (d.parInd ((D.changeK K₀ hK₀ hPK).unramTwist L hL ν)).ρ g
        (D.equivTwist K₀ hK₀ hPK L hL ν v) :=
  (D.unramTwist L hL ν).changeKEquiv_ρ K₀ hK₀ hPK g v

/-- `changeKPre` for the datum of `π_ν`. -/
private def preTwist (ν : L.aMDual) :
    (D.unramTwist L hL ν).Pre → ((D.changeK K₀ hK₀ hPK).unramTwist L hL ν).Pre :=
  (D.unramTwist L hL ν).changeKPre K₀ hK₀ hPK

private theorem equivTwist_coe (ν : L.aMDual) (f : (D.unramTwist L hL ν).Pre) :
    D.equivTwist K₀ hK₀ hPK L hL ν (f : (D.unramTwist L hL ν).Hil) =
      (D.preTwist K₀ hK₀ hPK L hL ν f : ((D.changeK K₀ hK₀ hPK).unramTwist L hL ν).Hil) :=
  (D.unramTwist L hL ν).changeKEquiv_coe K₀ hK₀ hPK f

/-- Moving unitary scalars past a scalar. -/
private theorem smul_circle_aux {E : Type*} [AddCommGroup E] [Module ℂ E] (r : ℂ) {a b c : Circle}
    (h : a * b = c) (v : E) : r • c • v = a • r • (b : ℂ) • v := by
  rw [← h, mul_smul, smul_comm]
  rfl

/-- On functions: `√c e^{i⟨ν, H_P^K⟩} f = e^{i⟨ν, H_P^{K₀}⟩} √c e^{i⟨ν, h⟩} f`. -/
private theorem preTwist_twistPre (ν : L.aMDual) (f : D.Pre) :
    D.preTwist K₀ hK₀ hPK L hL ν (D.twistPre L hL ν f) =
      (D.changeK K₀ hK₀ hPK).twistPre L hL ν (D.changeKPre K₀ hK₀ hPK
        (D.mulPre (D.hDiff_mul K₀ hK₀ hPK L hL)
          (D.isLocallyConstant_hDiff K₀ hK₀ hPK L hL) (fun x => (Circle.exp (L.dualPair ν x) : ℂ))
          (fun _ => (Circle.norm_coe _).le) f)) := by
  refine Subtype.ext (funext fun g => ?_)
  have h : (D.changeK K₀ hK₀ hPK).twistFun L hL ν g *
      Circle.exp (L.dualPair ν (D.hDiff K₀ hK₀ hPK L hL g)) = D.twistFun L hL ν g := by
    rw [twistFun, twistFun, ← Circle.exp_add, ← L.dualPair_add_right, hDiff, add_sub_cancel]
  exact smul_circle_aux ((D.ratio K₀ hK₀ hPK : ℝ) : ℂ) h (D.toFun f g)

/-- The two compact pictures: `twist₀(ν) ∘ U ∘ e^{i⟨ν, h⟩} = U_ν ∘ twist(ν)`. -/
private theorem twistEquiv_changeK (ν : L.aMDual) (v : (d.parInd D).H) :
    (D.changeK K₀ hK₀ hPK).twistEquiv L hL ν
        (D.changeKEquiv K₀ hK₀ hPK (D.twistDiff K₀ hK₀ hPK L hL ν v)) =
      D.equivTwist K₀ hK₀ hPK L hL ν (D.twistEquiv L hL ν v) := by
  induction v using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (((D.changeK K₀ hK₀ hPK).twistEquiv L hL ν).continuous.comp
            ((D.changeKEquiv K₀ hK₀ hPK).continuous.comp
              (D.twistDiff K₀ hK₀ hPK L hL ν).continuous))
            ((D.equivTwist K₀ hK₀ hPK L hL ν).continuous.comp (D.twistEquiv L hL ν).continuous)
  | ih f =>
    rw [twistDiff, twistMul_coe, changeKEquiv_coe, twistEquiv_coe, twistEquiv_coe, equivTwist_coe,
      preTwist_twistPre]

/-- The section `T`, seen in the compact picture of `K₀`: `U e^{i⟨ν, h⟩} T(ν) e^{-i⟨ν, h⟩} U⁻¹`. -/
private def changeSection (T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H) (ν : L.aMDual) :
    (d.parInd (D.changeK K₀ hK₀ hPK)).H →L[ℂ] (d.parInd (D.changeK K₀ hK₀ hPK)).H :=
  (D.changeKEquiv K₀ hK₀ hPK).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (D.twistDiff K₀ hK₀ hPK L hL ν ∘L T ν ∘L D.twistDiff K₀ hK₀ hPK L hL (-ν)) ∘L
      (D.changeKEquiv K₀ hK₀ hPK).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem changeSection_apply (T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H)
    (ν : L.aMDual) (v : (d.parInd (D.changeK K₀ hK₀ hPK)).H) :
    D.changeSection K₀ hK₀ hPK L hL T ν v =
      D.changeKEquiv K₀ hK₀ hPK (D.twistDiff K₀ hK₀ hPK L hL ν (T ν
        (D.twistDiff K₀ hK₀ hPK L hL (-ν) ((D.changeKEquiv K₀ hK₀ hPK).symm v)))) := rfl

/-- **Smoothness of a section does not depend on `K`.** -/
private theorem contDiff_changeSection {T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT : ContDiff ℝ ∞ T) : ContDiff ℝ ∞ (D.changeSection K₀ hK₀ hPK L hL T) := by
  have h : ContDiff ℝ ∞ (D.twistDiff K₀ hK₀ hPK L hL) := D.contDiff_twistMul _ _
  have h' : ContDiff ℝ ∞ fun ν => D.twistDiff K₀ hK₀ hPK L hL (-ν) := h.comp contDiff_neg
  exact contDiff_const.comp_restrictScalars ((h.comp_restrictScalars
    (hT.comp_restrictScalars h')).comp_restrictScalars contDiff_const)

private theorem twistConj_changeSection (T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H)
    (ν : L.aMDual) (v : (d.parInd (D.unramTwist L hL ν)).H) :
    (D.changeK K₀ hK₀ hPK).twistConj L hL ν (D.changeSection K₀ hK₀ hPK L hL T ν)
        (D.equivTwist K₀ hK₀ hPK L hL ν v) =
      D.equivTwist K₀ hK₀ hPK L hL ν (D.twistConj L hL ν (T ν) v) := by
  rw [twistConj_apply, twistConj_apply, changeSection_apply]
  have h1 (v : (d.parInd D).H) : D.twistDiff K₀ hK₀ hPK L hL (-ν)
      (D.twistDiff K₀ hK₀ hPK L hL ν v) = v := D.twistMul_neg_apply _ _ ν v
  have h2 := D.twistEquiv_changeK K₀ hK₀ hPK L hL ν
  obtain ⟨v, rfl⟩ := (D.twistEquiv L hL ν).surjective v
  rw [← h2, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, h1, h2,
    LinearIsometryEquiv.symm_apply_apply]

/-! ## 4. The theorem -/

/-- **Wave packets on one orbit, for every compact `K` with `G = P K`**: the statement of
`waldspurger2003_prop_VII_2_1` without the hypothesis that `D.K` is special.  The function `μ` is
the one of a special `K₀` in good position relative to `M` (`exists_specialK`). -/
theorem exists_wavePacket (hsq : L.IsSquareIntegrable (D.leviRep hL)) :
    ∃ μ : L.aMDual → ℝ, ContDiff ℝ ∞ μ ∧ (∀ ν, 0 ≤ μ ν) ∧
      (∀ ν, ∀ γ ∈ L.dualLattice, μ (ν + γ) = μ ν) ∧
      ∀ T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H, ContDiff ℝ ∞ T →
        (∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧ D.IsBiInvariantSection L hL K' T) →
        D.IsIntertwiningInvariant L hL T →
        (∀ IW : d.IwasawaDatum, LocalIsSchwartz F IW.xiHC d.logNormG (D.wavePacket L hL μ T)) ∧
        ∀ ν, ∀ v ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
          ∀ w ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
          Integrable (fun g => D.wavePacket L hL μ T g *
            ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ g v⟫_ℂ) (Measure.haar : Measure ↥d.G) ∧
          ∫ g, D.wavePacket L hL μ T g * ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ g v⟫_ℂ
            ∂(Measure.haar : Measure ↥d.G) = ⟪w, D.twistConj L hL ν (T ν) v⟫_ℂ := by
  obtain ⟨K, hK⟩ := d.exists_specialK L
  have hPK := K.mul_eq D.P ⟨D.FW, D.FV, rfl, hL⟩
  obtain ⟨μ, h1, h2, h3, h4⟩ := waldspurger2003_prop_VII_2_1 L
    (D.changeK K.K K.isCompact hPK) hL K hK rfl hsq
  refine ⟨μ, h1, h2, h3, fun T hT ⟨K', hK', hbi⟩ hinv => ?_⟩
  have hU := D.equivTwist_ρ K.K K.isCompact hPK L hL
  have hS := D.twistConj_changeSection K.K K.isCompact hPK L hL T
  obtain ⟨h5, h6⟩ := h4 _ (D.contDiff_changeSection K.K K.isCompact hPK L hL hT)
    ⟨K', hK', hbi.of_equiv hU hS⟩ (hinv.of_equiv hU hS)
  rw [wavePacket_eq_of_equiv hU hS] at h5 h6
  exact ⟨h5, coeff_of_equiv hU hS h6⟩

end ParIndData

end GGPData

end GSpinGGP
