/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.FullFlagUnipotent
import GSpinGGP.HarmonicAnalysis.EquivariantKernel
import GSpinGGP.HarmonicAnalysis.UnitaryIndStages
import GSpinGGP.TraceFormula.GoodParabolicOpen
import GSpinGGP.TraceFormula.XiIntegrableH
import GSpinGGP.TraceFormula.XiLevi

/-!
# Good parabolic subgroups: `H ∩ Q̄`, its modular character, and `∫ Ξ^L` over it

Thesis Prop. 8.5.1(i)–(iii) (Beuzart-Plessis, Astérisque 418, Prop. 6.8.1(i)–(iii), pp. 154–157).
Let `Q̄ = L U` be a parabolic subgroup of `G` with `H Q̄` open, and `H_Q̄ = H ∩ Q̄`
(`GGPData.HQ`).

* `GGPData.HQ_inf_whittU` ((i)): `H_Q̄ ∩ U = 1` if `Q̄` contains a minimal parabolic subgroup
  `P̄_min` with `H ∩ Ū_min = 1`; so `H_Q̄` is isomorphic to its image `H_L` in `L`.
* `GGPData.modularCharacter_HQ` ((ii), first assertion): `δ_Q̄ = δ_{H_Q̄}` on `H_Q̄(F)`.
* `GGPData.exists_integrable_xiHQ` ((iii)):
  `∫_{H_Q̄/A_{G,H}} Ξ^L(l(h)) σ(h)^{-D} δ_{H_Q̄}(h)^{1/2} d_L h` converges for some `D`.
* `GGPData.integrable_xiHQ_of_r_eq_zero` ((iii), codimension one): for `r = 0`,
  `∫_{H_Q̄/A_{G,H}} Ξ^L(l(h)) σ(h)^D δ_{H_Q̄}(h)^{1/2} d_L h` converges for every `D`.
* `GGPData.prop_8_5_1_of_good`: these statements for the parabolic subgroups that contain the
  explicit good minimal parabolic subgroup of Thesis Prop. 8.1.1(i).

The integrals are over `H_Q̄/A_{G,H}`, which `H_Q̄ → H_L` identifies with `H_L/A_{G,H}`; `Ξ^L` on it
is `h ↦ Ξ^L(l(h))` (`GGPData.xiHQ`), with `l : Q̄ → L` the projection. `σ = σ_{A_{G,H}\G}` is
evaluated on `H_Q̄ ⊆ G`.

**Proof of (iii).** Let `K` be the compact group of an Iwasawa decomposition for a minimal
parabolic subgroup contained in `Q̄`, and `g ∈ l(g) U K`. The kernel
`T(x, y) = δ_Q̄(l(x))^{1/2} δ_Q̄(l(y))^{1/2} Ξ^L(l(x)⁻¹ l(y))` satisfies
`T(q x, q y) = δ_Q̄(q) T(x, y)` for `q ∈ Q̄`, and `∫_K T(k, k h) dk ≍ Ξ^G(h)`
(`FlagLeviDatum.xi_eq_integral_K`). So the convergence of `∫_{H/A_{G,H}} Ξ^G σ^{-D}`
(Thesis Lemma 8.2.1) gives that of `∫_{H_Q̄/A_{G,H}} σ(x⁻¹ s y)^{-D} T(x, s y) d_L s` for some `x`,
`y` (`IwasawaDecomp.exists_lintegral_inf_lt_top`), and `T(x, s y) ≍ δ_Q̄(s)^{1/2} Ξ^L(l(s))`.

The statements of (iii) have the same form over `ℝ` and `ℂ`; the proof here is non-archimedean in
two places: `xi_eq_integral_K` is proved for an Iwasawa pair, whose `K` is open, and
Lemma 8.2.1(i), (ii) rests on non-archimedean estimates.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal NNReal Pointwise

namespace GSpinGGP

namespace GGPData

/-! ## 1. `H_Q̄` -/

section Definitions

variable {K : Type*} [Field K] [Invertible (2 : K)] (d : GGPData K)

/-- `H_Q̄ = H ∩ Q̄`, for `Q̄ = P_{F_W} × P_{F_V}` (Thesis §8.5). -/
abbrev HQ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) : Subgroup ↥d.G :=
  d.H ⊓ d.whittB FW FV

/-- `A_{G,H} ∩ Q̄` as a subgroup of `H_Q̄`; it is `A_{G,H}`, which is contained in `Q̄`. -/
abbrev AGHinHQ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) : Subgroup ↥(d.HQ FW FV) :=
  d.AGH.subgroupOf (d.HQ FW FV)

instance AGHinHQ_normal (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    (d.AGHinHQ FW FV).Normal :=
  inferInstance

variable {d} in
/-- `A_{G,H}` is central in `H_Q̄`. -/
theorem AGHinHQ_le_center (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    d.AGHinHQ FW FV ≤ Subgroup.center ↥(d.HQ FW FV) := fun _ ha =>
  Subgroup.mem_center_iff.2 fun s => Subtype.ext
    (Subgroup.mem_center_iff.1 (d.AG_le_center (d.AGH_le_AG ha)) s)

end Definitions

section LocalField

variable {F : Type} [NontriviallyNormedField F] [LocalField F] {d : GGPData F}

variable (d) in
/-- `H_Q̄(F)` is closed in `G(F)`. -/
theorem isClosed_HQ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    IsClosed (d.HQ FW FV : Set ↥d.G) :=
  d.isClosed_H_in_G.inter (d.isClosed_whittB FW FV)

/-- `A_{G,H}(F) = A_G(F) ∩ H(F)` is closed in `H_Q̄(F)`. -/
instance isClosed_AGHinHQ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    IsClosed (d.AGHinHQ FW FV : Set ↥(d.HQ FW FV)) := by
  have h : (d.AGHinHQ FW FV : Set ↥(d.HQ FW FV)) = Subtype.val ⁻¹' (d.AG : Set ↥d.G) :=
    Set.ext fun s => ⟨fun h => d.AGH_le_AG h, fun h => d.AG_inf_H.le ⟨h, s.2.1⟩⟩
  rw [h]
  exact d.isClosed_AG.preimage continuous_subtypeVal

instance locallyCompactSpace_HQ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    LocallyCompactSpace ↥(d.HQ FW FV) :=
  (d.isClosed_HQ FW FV).locallyCompactSpace

/-- The Borel σ-algebra on `H_Q̄(F)/A_{G,H}(F)` (high priority, as for `HmodAGH`). -/
instance (priority := 1100) measurableSpace_HQmodAGH (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) : MeasurableSpace (↥(d.HQ FW FV) ⧸ d.AGHinHQ FW FV) := borel _

instance borelSpace_HQmodAGH (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    BorelSpace (↥(d.HQ FW FV) ⧸ d.AGHinHQ FW FV) := ⟨rfl⟩

/-- **Thesis Prop. 8.5.1(i)** (Beuzart-Plessis, Prop. 6.8.1(i), p. 154): `H_Q̄ ∩ U_Q̄ = 1` if `Q̄`
contains a minimal parabolic subgroup `P̄_min` with `H ∩ Ū_min = 1`, since then
`U_Q̄ ⊆ Ū_min` (`flagUnip_le_flagUnip_of_isFull`). For `Q̄` with `H Q̄` open these hypotheses are
Thesis Prop. 8.1.1(i), (ii). -/
theorem HQ_inf_whittU {FW₀ FW : IsotropicFlag d.QW} {FV₀ FV : IsotropicFlag d.QV}
    (hW₀ : FW₀.IsFull) (hV₀ : FV₀.IsFull) (hle : d.whittB FW₀ FV₀ ≤ d.whittB FW FV)
    (h0 : d.H ⊓ d.whittU FW₀ FV₀ = ⊥) : d.HQ FW FV ⊓ d.whittU FW FV = ⊥ := by
  have hW : flagStab FW₀ ≤ flagStab FW := fun g hg => by
    simpa [d.fst_pair] using (@hle (d.pair (g, 1)) ⟨by simpa [d.fst_pair] using hg,
      by simp [d.snd_pair]⟩).1
  have hV : flagStab FV₀ ≤ flagStab FV := fun g hg => by
    simpa [d.snd_pair] using (@hle (d.pair (1, g)) ⟨by simp [d.fst_pair],
      by simpa [d.snd_pair] using hg⟩).2
  rw [eq_bot_iff, ← h0]
  exact fun g hg => ⟨hg.1.1,
    flagUnip_le_flagUnip_of_isFull d.nondeg hW₀ hW two_ne_zero two_zpow_injective hg.2.1,
    flagUnip_le_flagUnip_of_isFull d.nondeg_QV hV₀ hV two_ne_zero two_zpow_injective hg.2.2⟩

/-- **Thesis Prop. 8.5.1(ii), first assertion** (Beuzart-Plessis, Prop. 6.8.1(ii), p. 154):
`δ_Q̄ = δ_{H_Q̄}` on `H_Q̄(F)`, if `H Q̄` is open in `G` and `H` is unimodular
(`isMulRightInvariant_haar_H`). The proof compares Haar measures on the open set `H Q̄`
(`modularCharacter_inf_eq`) instead of computing `det Ad` on `𝔮̄/𝔥_Q̄ ≅ 𝔤/𝔥`. The assertions for
`H_L` and for `H^Q = H_L ⋉ U_Q` are not stated here. -/
theorem modularCharacter_HQ {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    [LocallyCompactSpace ↥d.H] [(haar : Measure ↥d.H).IsMulRightInvariant]
    (hopen : IsOpen ((d.H : Set ↥d.G) * (d.whittB FW FV : Set ↥d.G))) (s : ↥(d.HQ FW FV)) :
    modularCharacter (⟨s, s.2.2⟩ : ↥(d.whittB FW FV)) = modularCharacter s :=
  modularCharacter_inf_eq _ _ (d.isClosed_whittB FW FV) d.isClosed_H_in_G hopen s

end LocalField

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- `Ξ^L(l(s))` for `s ∈ H_Q̄`, with `l : Q̄ → L` the projection. For a non-archimedean `F`, because
`FlagLeviDatum` is defined there; the definition is the same over `ℝ` and `ℂ`. -/
def xiHQ (L : d.FlagLeviDatum) (IM : IwasawaDecomp ↥L.M) (s : ↥(d.HQ L.FW L.FV)) : ℝ :=
  IM.xi (L.isLevi.proj ⟨s, s.2.2⟩)

/-! ## 2. The kernel `T(x, y) = δ_Q̄(l(x))^{1/2} δ_Q̄(l(y))^{1/2} Ξ^L(l(x)⁻¹ l(y))` -/

private theorem of_le_exists_lintegral_inf_lt_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (I : IwasawaDecomp G) (Q : Subgroup G)
    (hQ : IsClosed (Q : Set G)) [LocallyCompactSpace ↥Q] (hIQ : I.P ≤ Q) (H : Subgroup G)
    [LocallyCompactSpace ↥H] (hH : IsClosed (H : Set G)) [(haar : Measure G).IsMulRightInvariant]
    [(haar : Measure ↥H).IsMulRightInvariant] (hopen : IsOpen ((H : Set G) * (Q : Set G)))
    (A : Subgroup G) (hAP : A ≤ Q) [IsClosed (A.subgroupOf H : Set ↥H)]
    [(A.subgroupOf H).Normal] [(A.subgroupOf (H ⊓ Q)).Normal]
    [MeasurableSpace (↥H ⧸ A.subgroupOf H)] [BorelSpace (↥H ⧸ A.subgroupOf H)]
    [MeasurableSpace (↥(H ⊓ Q) ⧸ A.subgroupOf (H ⊓ Q))]
    [BorelSpace (↥(H ⊓ Q) ⧸ A.subgroupOf (H ⊓ Q))]
    [LocallyCompactSpace (↥(H ⊓ Q) ⧸ A.subgroupOf (H ⊓ Q))]
    {T : G → G → ℝ≥0∞} (hT : Measurable (Function.uncurry T))
    (hTP : ∀ (p : ↥Q) x y, T (p * x) (p * y) = modularCharacter p * T x y)
    (hTA : ∀ x y, ∀ a ∈ A, T x (y * a) = T x y)
    {ω : ↥H → ℝ≥0∞} (hω : Measurable ω) (hωA : ∀ h, ∀ a ∈ A.subgroupOf H, ω (h * a) = ω h)
    (hfin : ∫⁻ q : ↥H ⧸ A.subgroupOf H, ω (Quotient.out q) *
      ∫⁻ k : ↥I.K, T k (k * (Quotient.out q : ↥H)) ∂haar ∂haar < ⊤) :
    ∃ x y : ↥H, ∫⁻ q : ↥(H ⊓ Q) ⧸ A.subgroupOf (H ⊓ Q),
      ω (x⁻¹ * Subgroup.inclusion inf_le_left (Quotient.out q) * y) *
        T x ((Quotient.out q : ↥(H ⊓ Q)) * y) ∂haar < ⊤ :=
  (I.of_le hQ hIQ).exists_lintegral_inf_lt_top H hH hopen A hAP hT hTP hTA hω hωA hfin

private theorem lintegral_ofReal_le_of_bound {K : Type*} [MeasurableSpace K] {μ : Measure K}
    {g f : K → ℝ} {C₁ C₂ v x y : ℝ} (hC₁ : 0 < C₁) (hv : 0 < v)
    (hf_int : Integrable f μ) (hf0 : ∀ k, 0 ≤ f k) (hgle : ∀ k, g k ≤ C₁ * f k)
    (hxi : x = v⁻¹ * ∫ k, f k ∂μ) (hx : x ≤ C₂ * y) :
    ∫⁻ k, ENNReal.ofReal (g k) ∂μ ≤ ENNReal.ofReal (C₁ * v * C₂ * y) := by
  calc _ ≤ ∫⁻ k, ENNReal.ofReal (C₁ * f k) ∂μ :=
        lintegral_mono fun k => ENNReal.ofReal_le_ofReal (hgle k)
    _ = ENNReal.ofReal (C₁ * ∫ k, f k ∂μ) := by
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hf_int.const_mul _)
          (.of_forall fun k => mul_nonneg hC₁.le (hf0 k))]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : ∫ k, f k ∂μ = v * x := by
          rw [hxi, ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
        rw [e]
        calc C₁ * (v * x) ≤ C₁ * (v * (C₂ * y)) := by gcongr
          _ = _ := by ring

section PrivateLocalField

variable {F : Type} [NontriviallyNormedField F] [LocalField F] {d : GGPData F}

namespace FlagLeviDatum

variable (L : d.FlagLeviDatum)

/-- `l(a)` is central in `L` if `a ∈ Q̄` is central in `G`. -/
private theorem mul_proj_comm {a : ↥d.G} (ha : a ∈ L.P) (hac : ∀ g, g * a = a * g) (m : ↥L.M) :
    m * L.isLevi.proj ⟨a, ha⟩ = L.isLevi.proj ⟨a, ha⟩ * m := by
  conv_lhs => rw [← L.isLevi.proj_coe m]
  conv_rhs => rw [← L.isLevi.proj_coe m]
  rw [← map_mul, ← map_mul]
  exact congrArg _ (Subtype.ext (hac _))

/-- The decomposition `G = Q̄ K`. -/
private def iwasawaP (I : IwasawaDecomp ↥d.G) (hIP : I.P ≤ L.P) :
    IwasawaDecomp ↥d.G :=
  I.of_le (d.isClosed_whittB _ _) hIP

private theorem iwasawaP_rho_eq_delta (I : IwasawaDecomp ↥d.G) (hIP : I.P ≤ L.P) {p : ↥L.P}
    {k : ↥d.G} (hk : k ∈ I.K) {g : ↥d.G} (h : g = p * k) :
    (L.iwasawaP I hIP).rho g = modularCharacter p :=
  (L.iwasawaP I hIP).rho_eq_delta (p := p) hk h

/-- `K_L`, the image of `K ∩ Q̄` in `L`. -/
private def imageK (K : Subgroup ↥d.G) : Subgroup ↥L.M := (K.subgroupOf L.P).map L.isLevi.proj

/-- The decomposition `L = (P₀ ∩ L) K_L`. -/
private def iwasawaM (I : IwasawaDecomp ↥d.G) (IM : IwasawaDecomp ↥L.M)
    (hK : IM.K = I.K.subgroupOf L.M) : IwasawaDecomp ↥L.M where
  P := IM.P
  K := L.imageK I.K
  isClosed_P := IM.isClosed_P
  isCompact_K := ((d.isClosed_whittB _ _).isClosedEmbedding_subtypeVal.isCompact_preimage
    I.isCompact_K).image L.isLevi.continuous_proj
  mul_eq m := by
    obtain ⟨p, hp, k, hk, h⟩ := IM.mul_eq m
    rw [hK] at hk
    exact ⟨p, hp, k, ⟨⟨k, L.isLevi.le k.2⟩, hk, L.isLevi.proj_coe k⟩, h⟩

private theorem iwasawaM_K (I : IwasawaDecomp ↥d.G) (IM : IwasawaDecomp ↥L.M)
    (hK : IM.K = I.K.subgroupOf L.M) : (L.iwasawaM I IM hK).K = L.imageK I.K := rfl

private theorem iwasawaM_P (I : IwasawaDecomp ↥d.G) (IM : IwasawaDecomp ↥L.M)
    (hK : IM.K = I.K.subgroupOf L.M) : (L.iwasawaM I IM hK).P = IM.P := rfl

variable {L} {K : Subgroup ↥d.G}

/-- If `p k = p' k'` with `p, p' ∈ Q̄` and `k, k' ∈ K`, then `l(p)⁻¹ l(p') ∈ K_L`. -/
private theorem proj_inv_mul_proj_mem {p p' : ↥L.P} {k k' : ↥d.G} (hk : k ∈ K) (hk' : k' ∈ K)
    (h : (p : ↥d.G) * k = p' * k') : (L.isLevi.proj p)⁻¹ * L.isLevi.proj p' ∈ L.imageK K := by
  refine ⟨p⁻¹ * p', ?_, by rw [map_mul, map_inv]⟩
  have e : ((p⁻¹ * p' : ↥L.P) : ↥d.G) = k * k'⁻¹ := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, h,
      mul_inv_cancel_right]
  change ((p⁻¹ * p' : ↥L.P) : ↥d.G) ∈ K
  rw [e]
  exact K.mul_mem hk (K.inv_mem hk')

variable {l : ↥d.G → ↥L.M} (hl : ∀ g, ∃ u ∈ L.U, ∃ k ∈ K, g = (l g : ↥d.G) * u * k)
include hl

/-- `g = p k` with `p ∈ Q̄`, `l(p) = l(g)`, `k ∈ K`. -/
private theorem exists_eq_mul (g : ↥d.G) : ∃ p : ↥L.P, L.isLevi.proj p = l g ∧ ∃ k ∈ K,
    g = p * k ∧ (l g : ↥d.G)⁻¹ * p ∈ L.U := by
  obtain ⟨u, hu, k, hk, h⟩ := hl g
  exact ⟨⟨l g * u, L.P.mul_mem (L.isLevi.le (l g).2) (d.whittU_le_whittB _ _ hu)⟩,
    L.isLevi.proj_mul (l g) hu, k, hk, h, by simpa using hu⟩

/-- `l(p g) ∈ l(p) l(g) K_L`. -/
private theorem proj_left_mul (p : ↥L.P) (g : ↥d.G) :
    (l (p * g))⁻¹ * (L.isLevi.proj p * l g) ∈ L.imageK K := by
  obtain ⟨p₁, h₁, k₁, hk₁, e₁, -⟩ := exists_eq_mul hl (p * g)
  obtain ⟨p₂, h₂, k₂, hk₂, e₂, -⟩ := exists_eq_mul hl g
  rw [← h₁, ← h₂, ← map_mul]
  refine proj_inv_mul_proj_mem hk₁ hk₂ ?_
  rw [← e₁, Subgroup.coe_mul, mul_assoc, ← e₂]

private theorem proj_mem_of_mem {k : ↥d.G} (hk : k ∈ K) : l k ∈ L.imageK K := by
  obtain ⟨p, h, k', hk', e, -⟩ := exists_eq_mul hl k
  have := proj_inv_mul_proj_mem (p := 1) (p' := p) hk hk' (by simpa using e)
  rwa [map_one, inv_one, one_mul, h] at this

variable {I : IwasawaDecomp ↥d.G} (hIP : I.P ≤ L.P) (J : IwasawaDecomp ↥L.M)

variable (l) in
/-- The kernel `T`. -/
private def kernel (x y : ↥d.G) : ℝ :=
  √((L.iwasawaP I hIP).rho x) * √((L.iwasawaP I hIP).rho y) * J.xi ((l x)⁻¹ * l y)

omit hl in
private theorem continuous_kernel (hlc : Continuous l) :
    Continuous (Function.uncurry (kernel l hIP J)) :=
  ((Real.continuous_sqrt.comp ((L.iwasawaP I hIP).continuous_rho.comp _root_.continuous_fst)).mul
    (Real.continuous_sqrt.comp ((L.iwasawaP I hIP).continuous_rho.comp _root_.continuous_snd))).mul
    (J.continuous_xi.comp
      ((hlc.comp _root_.continuous_fst).inv.mul (hlc.comp _root_.continuous_snd)))

end FlagLeviDatum

section KernelEquivariance

open FlagLeviDatum

variable {L : d.FlagLeviDatum} {I : IwasawaDecomp ↥d.G} (hIP : I.P ≤ L.P) (J : IwasawaDecomp ↥L.M)
  (hJK : J.K = L.imageK I.K) {l : ↥d.G → ↥L.M}
  (hl : ∀ g, ∃ u ∈ L.U, ∃ k ∈ I.K, g = (l g : ↥d.G) * u * k)
include hJK hl

/-- `T(p x, p y) = δ_Q̄(p) T(x, y)`. -/
private theorem kernel_mul_mul (p : ↥L.P) (x y : ↥d.G) :
    kernel l hIP J (p * x) (p * y) = modularCharacter p * kernel l hIP J x y := by
  have hx := (L.iwasawaP I hIP).rho_mul_left p x
  have hy := (L.iwasawaP I hIP).rho_mul_left p y
  have hδ := (L.iwasawaP I hIP).delta_pos p
  have hxi : J.xi ((l (p * x))⁻¹ * l (p * y)) = J.xi ((l x)⁻¹ * l y) := by
    have e : (l (p * x))⁻¹ * l (p * y) = ((l (p * x))⁻¹ * (L.isLevi.proj p * l x)) *
        ((l x)⁻¹ * l y) * ((l (p * y))⁻¹ * (L.isLevi.proj p * l y))⁻¹ := by group
    rw [e, J.xi_mul_right_mem_K _ (hJK ▸ inv_mem (proj_left_mul hl p y)),
      J.xi_mul_left_mem_K (hJK ▸ proj_left_mul hl p x)]
  unfold kernel
  rw [hxi, hx, hy, Real.sqrt_mul hδ.le, Real.sqrt_mul hδ.le]
  have := Real.mul_self_sqrt hδ.le
  change _ = (L.iwasawaP I hIP).delta p * _
  linear_combination √((L.iwasawaP I hIP).rho x) * √((L.iwasawaP I hIP).rho y) *
    J.xi ((l x)⁻¹ * l y) * this

/-- `T(x, y a) = T(x, y)` for `a ∈ Q̄` central in `G` with `l(a) ∈ P₀ ∩ L`. -/
private theorem kernel_mul_central {a : ↥d.G} (ha : a ∈ L.P) (hac : ∀ g, g * a = a * g)
    (haJ : L.isLevi.proj ⟨a, ha⟩ ∈ J.P) (x y : ↥d.G) :
    kernel l hIP J x (y * a) = kernel l hIP J x y := by
  have hc := L.mul_proj_comm ha hac
  have hρ : (L.iwasawaP I hIP).rho (y * a) = (L.iwasawaP I hIP).rho y := by
    rw [hac]
    refine ((L.iwasawaP I hIP).rho_mul_left ⟨a, ha⟩ y).trans ?_
    rw [(L.iwasawaP I hIP).delta_eq_one_of_central _ fun g => Subtype.ext (hac g), one_mul]
  have hxi : J.xi ((l x)⁻¹ * l (y * a)) = J.xi ((l x)⁻¹ * l y) := by
    have h := proj_left_mul hl ⟨a, ha⟩ y
    rw [hac]
    have e : (l x)⁻¹ * l (a * y) = L.isLevi.proj ⟨a, ha⟩ * ((l x)⁻¹ * l y) *
        ((l (a * y))⁻¹ * (L.isLevi.proj ⟨a, ha⟩ * l y))⁻¹ := by
      rw [← mul_assoc (L.isLevi.proj ⟨a, ha⟩), ← hc (l x)⁻¹]; group
    rw [e, J.xi_mul_right_mem_K _ (hJK ▸ inv_mem h), J.xi_mul_left_of_central haJ hc]
  unfold kernel
  rw [hρ, hxi]

/-- `T(k, k h) = δ_Q̄(l(k h))^{1/2} Ξ^L(l(k h))` for `k ∈ K`. -/
private theorem kernel_of_mem {k : ↥d.G} (hk : k ∈ I.K) (h : ↥d.G) :
    kernel l hIP J k (k * h) = √((L.iwasawaP I hIP).rho (k * h)) * J.xi (l (k * h)) := by
  unfold kernel
  rw [(L.iwasawaP I hIP).rho_eq_one_of_mem hk, Real.sqrt_one, one_mul,
    J.xi_mul_left_mem_K (hJK ▸ inv_mem (proj_mem_of_mem hl hk))]

/-- `δ_Q̄(s)^{1/2} Ξ^L(l(s)) ≤ C T(x, s y)` for `s ∈ Q̄`, with `C` depending on `x` and `y`. -/
private theorem exists_le_kernel (x y : ↥d.G) : ∃ C : ℝ, 0 < C ∧ ∀ s : ↥L.P,
    √(modularCharacter s : ℝ) * J.xi (L.isLevi.proj s) ≤ C * kernel l hIP J x (s * y) := by
  have : SecondCountableTopology ↥L.M := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨C, hC, hle⟩ := J.exists_xi_mul_mul_le (isCompact_singleton (x := l x))
    (isCompact_singleton (x := (l y)⁻¹))
  have hρx := Real.sqrt_pos.2 ((L.iwasawaP I hIP).rho_pos x)
  have hρy := Real.sqrt_pos.2 ((L.iwasawaP I hIP).rho_pos y)
  refine ⟨C * (√((L.iwasawaP I hIP).rho x))⁻¹ * (√((L.iwasawaP I hIP).rho y))⁻¹, by positivity,
    fun s => ?_⟩
  have h1 : J.xi (L.isLevi.proj s) ≤ C * J.xi ((l x)⁻¹ * l (s * y)) := by
    have e : (l x)⁻¹ * l (s * y) = ((l x)⁻¹ * (L.isLevi.proj s * l y)) *
        ((l (s * y))⁻¹ * (L.isLevi.proj s * l y))⁻¹ := by group
    rw [e, J.xi_mul_right_mem_K _ (hJK ▸ inv_mem (proj_left_mul hl s y))]
    have := hle ((l x)⁻¹ * (L.isLevi.proj s * l y)) _ rfl _ rfl
    rwa [show l x * ((l x)⁻¹ * (L.isLevi.proj s * l y)) * (l y)⁻¹ = L.isLevi.proj s by group]
      at this
  have h2 : √((L.iwasawaP I hIP).rho (s * y)) =
      √(modularCharacter s : ℝ) * √((L.iwasawaP I hIP).rho y) := by
    rw [(L.iwasawaP I hIP).rho_mul_left s y, Real.sqrt_mul ((L.iwasawaP I hIP).delta_pos s).le]
    rfl
  unfold kernel
  rw [h2]
  calc _ ≤ √(modularCharacter s : ℝ) * (C * J.xi ((l x)⁻¹ * l (s * y))) := by gcongr
    _ = _ := by field_simp

end KernelEquivariance

/-- The integrand `k ↦ δ_Q̄(l(k h))^{1/2} Ξ^L(l(k h))` on `K`. -/
private def xiIntegrand (L : d.FlagLeviDatum) (I : IwasawaPair ↥d.G) (IM : IwasawaPair ↥L.M)
    (l : ↥d.G → ↥L.M) (h : ↥d.G) (k : ↥I.K) : ℝ :=
  √(modularCharacter
    (⟨(l ((k : ↥d.G) * h) : ↥d.G), L.isLevi.le (l _).property⟩ : ↥L.P) : ℝ) *
    IM.xi (l ((k : ↥d.G) * h))

/-- Pointwise bound `T(k, k h) ≤ C₁ δ_Q̄(l(k h))^{1/2} Ξ^L(l(k h))`. -/
private theorem kernel_le_mul_xi (L : d.FlagLeviDatum) {I : IwasawaPair ↥d.G} (hIP : I.P ≤ L.P)
    {IM : IwasawaPair ↥L.M} (hIMK : IM.K = I.K.subgroupOf L.M) {l : ↥d.G → ↥L.M}
    (hl : ∀ g, ∃ u ∈ L.U, ∃ k ∈ I.K, g = (l g : ↥d.G) * u * k)
    (hU : ∀ {u : ↥d.G} (hu : u ∈ L.U),
      modularCharacter (⟨u, d.whittU_le_whittB _ _ hu⟩ : ↥L.P) = 1) {C₁ : ℝ}
    (h₁ : ∀ m : ↥L.M, (L.iwasawaM (I : IwasawaDecomp ↥d.G) (IM : IwasawaDecomp ↥L.M) hIMK).xi m ≤
      C₁ * IM.xi m) (h : ↥d.G) (k : ↥I.K) :
    FlagLeviDatum.kernel l hIP
      (L.iwasawaM (I : IwasawaDecomp ↥d.G) (IM : IwasawaDecomp ↥L.M) hIMK) k (k * h) ≤
      C₁ * xiIntegrand L I IM l h k := by
  unfold xiIntegrand
  rw [kernel_of_mem hIP _ (L.iwasawaM_K _ _ _) hl k.2]
  obtain ⟨p, hp, k', hk', e, hu⟩ := FlagLeviDatum.exists_eq_mul hl ((k : ↥d.G) * h)
  have hρ : (L.iwasawaP (I : IwasawaDecomp ↥d.G) hIP).rho (k * h) = modularCharacter
      (⟨(l ((k : ↥d.G) * h) : ↥d.G), L.isLevi.le (l _).property⟩ : ↥L.P) := by
    rw [L.iwasawaP_rho_eq_delta _ hIP hk' e]
    have e' : p = ⟨(l ((k : ↥d.G) * h) : ↥d.G), L.isLevi.le (l _).property⟩ *
        ⟨_, d.whittU_le_whittB _ _ hu⟩ := Subtype.ext (by simp)
    conv_lhs => rw [e', map_mul, hU hu, mul_one]
  rw [hρ]
  calc _ ≤ √(modularCharacter (⟨(l ((k : ↥d.G) * h) : ↥d.G),
          L.isLevi.le (l _).property⟩ : ↥L.P) : ℝ) * (C₁ * IM.xi (l ((k : ↥d.G) * h))) := by
        gcongr; exact h₁ _
    _ = _ := by ring

/-- Continuity and integrability of `k ↦ δ_Q̄(l(k h))^{1/2} Ξ^L(l(k h))` on `K`. -/
private theorem integrable_xi_integrand (L : d.FlagLeviDatum) (I : IwasawaPair ↥d.G)
    (IM : IwasawaPair ↥L.M) {l : ↥d.G → ↥L.M} (hlc : Continuous l) (h : ↥d.G) :
    Integrable (xiIntegrand L I IM l h) haar := by
  have hlk : Continuous fun k : ↥I.K => l ((k : ↥d.G) * h) :=
    hlc.comp (continuous_subtypeVal.mul continuous_const)
  have hfc : Continuous (xiIntegrand L I IM l h) :=
    (Real.continuous_sqrt.comp (NNReal.continuous_coe.comp
      (TauCeti.continuous_modularCharacter.comp
        ((continuous_subtypeVal.comp hlk).subtype_mk _)))).mul
      ((IM : IwasawaDecomp ↥L.M).continuous_xi.comp hlk)
  exact hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem xiIntegrand_nonneg (L : d.FlagLeviDatum) (I : IwasawaPair ↥d.G)
    (IM : IwasawaPair ↥L.M) (l : ↥d.G → ↥L.M) (h : ↥d.G) (k : ↥I.K) :
    0 ≤ xiIntegrand L I IM l h k :=
  mul_nonneg (Real.sqrt_nonneg _) ((IM : IwasawaDecomp ↥L.M).xi_nonneg _)

end PrivateLocalField

/-- `l(P₀) ⊆ P₀` for a minimal parabolic subgroup `P₀ ⊆ Q̄`. -/
private theorem FlagLeviDatum.coe_proj_mem (L : d.FlagLeviDatum) {FW₀ : IsotropicFlag d.QW}
    {FV₀ : IsotropicFlag d.QV} (hW₀ : FW₀.IsFull) (hV₀ : FV₀.IsFull)
    (hP : d.whittB FW₀ FV₀ ≤ L.P) {a : ↥d.G} (ha : a ∈ d.whittB FW₀ FV₀) :
    (L.isLevi.proj ⟨a, hP ha⟩ : ↥d.G) ∈ d.whittB FW₀ FV₀ := by
  have h := L.U_le_whittB_of_le hW₀ hV₀ hP (L.isLevi.inv_proj_mul_mem ⟨a, hP ha⟩)
  simpa using mul_mem ha (inv_mem h)

/-! ## 3. The convergence of `∫ Ξ^L` over `H_Q̄/A_{G,H}` -/

/-- Fixed-`h` integral bound `∫_K T(k, k h) dk ≤ C₁ vol(K) C₂ Ξ^G(h)`. -/
private theorem lintegral_kernel_le (L : d.FlagLeviDatum) (IW : d.IwasawaDatum)
    (hP : IW.P0 ≤ L.P) {I : IwasawaPair ↥d.G} (hI : I.P = d.whittB IW.FW IW.FV)
    (hIP : I.P ≤ L.P) {IM : IwasawaPair ↥L.M} (hIMP : IM.P = I.P.subgroupOf L.M)
    (hIMK : IM.K = I.K.subgroupOf L.M) {l : ↥d.G → ↥L.M} (hlc : Continuous l)
    (hl : ∀ g, ∃ u ∈ L.U, ∃ k ∈ I.K, g = (l g : ↥d.G) * u * k)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (h₁ : ∀ m : ↥L.M, (L.iwasawaM (I : IwasawaDecomp ↥d.G) (IM : IwasawaDecomp ↥L.M) hIMK).xi m ≤
      C₁ * IM.xi m) (h₂ : ∀ g : ↥d.G, I.xi g ≤ C₂ * IW.xiHC g) (h : ↥d.G) :
    ∫⁻ k : ↥I.K, ENNReal.ofReal
      (FlagLeviDatum.kernel l hIP (L.iwasawaM (I : IwasawaDecomp ↥d.G) (IM : IwasawaDecomp ↥L.M)
        hIMK) k (k * h)) ∂haar ≤
      ENNReal.ofReal (C₁ * ((haar : Measure ↥I.K) Set.univ).toReal * C₂ * IW.xiHC h) := by
  have hxi : I.xi h = ((haar : Measure ↥I.K) Set.univ).toReal⁻¹ *
      ∫ k, xiIntegrand L I IM l h k ∂haar :=
    L.xi_eq_integral_K IW.fullW IW.fullV hP I hI IM hIMP hIMK l hl h
  exact lintegral_ofReal_le_of_bound (f := xiIntegrand L I IM l h)
    hC₁ (I : IwasawaDecomp ↥d.G).haar_K_toReal_pos
    (integrable_xi_integrand L I IM hlc h) (xiIntegrand_nonneg L I IM l h)
    (kernel_le_mul_xi L hIP hIMK hl
      (fun hu => L.modularCharacter_P_eq_one_of_mem_U (d.isClosed_whittB _ _)
        (d.whittU_le_whittB _ _) hu) h₁ h)
    hxi (h₂ h)

/-- `∫_K T(k, k h) dk ≤ B Ξ^G(h)`. -/
private theorem exists_lintegral_kernel_le (L : d.FlagLeviDatum) (IW : d.IwasawaDatum)
    (hP : IW.P0 ≤ L.P) {I : IwasawaPair ↥d.G} (hI : I.P = d.whittB IW.FW IW.FV)
    (hIP : I.P ≤ L.P) {IM : IwasawaPair ↥L.M} (hIMP : IM.P = I.P.subgroupOf L.M)
    (hIMK : IM.K = I.K.subgroupOf L.M) {l : ↥d.G → ↥L.M} (hlc : Continuous l)
    (hl : ∀ g, ∃ u ∈ L.U, ∃ k ∈ I.K, g = (l g : ↥d.G) * u * k) :
    ∃ B : ℝ, 0 < B ∧ ∀ h : ↥d.G, ∫⁻ k : ↥I.K, ENNReal.ofReal
      (FlagLeviDatum.kernel l hIP (L.iwasawaM (I : IwasawaDecomp ↥d.G) (IM : IwasawaDecomp ↥L.M)
        hIMK) k (k * h)) ∂haar ≤ ENNReal.ofReal (B * IW.xiHC h) := by
  have : SecondCountableTopology ↥L.M := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  set J := L.iwasawaM (I : IwasawaDecomp ↥d.G) (IM : IwasawaDecomp ↥L.M) hIMK
  obtain ⟨C₁, hC₁, h₁⟩ := J.exists_xi_le_mul_xi (IM : IwasawaDecomp ↥L.M) (L.iwasawaM_P _ _ _)
  obtain ⟨C₂, hC₂, h₂⟩ := (I : IwasawaDecomp ↥d.G).exists_xi_le_mul_xi IW.toIwasawaDecomp hI
  have hv := (I : IwasawaDecomp ↥d.G).haar_K_toReal_pos
  exact ⟨C₁ * ((haar : Measure ↥I.K) Set.univ).toReal * C₂, by positivity,
    lintegral_kernel_le L IW hP hI hIP hIMP hIMK hlc hl hC₁ h₁ h₂⟩

/-- `Ξ^L ∘ l` is right `A_{G,H}`-invariant on `H_Q̄`. -/
private theorem xiHQ_mul_AGH (L : d.FlagLeviDatum) (IW : d.IwasawaDatum) (hP : IW.P0 ≤ L.P)
    (IM : IwasawaDecomp ↥L.M) (hIM : IM.P = IW.P0.subgroupOf L.M) (s : ↥(d.HQ L.FW L.FV))
    {a : ↥(d.HQ L.FW L.FV)} (ha : a ∈ d.AGHinHQ L.FW L.FV) :
    xiHQ L IM (s * a) = xiHQ L IM s := by
  have hm := L.mul_proj_comm a.2.2 (Subgroup.mem_center_iff.1 (d.AGH_le_center ha))
  have e : L.isLevi.proj (⟨(s * a : ↥(d.HQ L.FW L.FV)), (s * a).2.2⟩ : ↥(d.whittB L.FW L.FV)) =
      L.isLevi.proj ⟨a, a.2.2⟩ * L.isLevi.proj ⟨s, s.2.2⟩ := by
    rw [← hm, ← map_mul]; rfl
  unfold xiHQ
  rw [e]
  refine IM.xi_mul_left_of_central ?_ hm _
  rw [hIM]
  exact L.coe_proj_mem IW.fullW IW.fullV hP (IW.AG_le_P0 (d.AGH_le_AG ha))

private theorem measurable_xiHQ_mul_out (L : d.FlagLeviDatum) (IW : d.IwasawaDatum)
    (hP : IW.P0 ≤ L.P) (IM : IwasawaDecomp ↥L.M) (hIM : IM.P = IW.P0.subgroupOf L.M)
    {w : ↥d.H → ℝ} (hwm : Measurable w) (hwA : ∀ h, ∀ a ∈ d.AGHinH, w (h * a) = w h) :
    Measurable (fun q : ↥(d.HQ L.FW L.FV) ⧸ d.AGHinHQ L.FW L.FV =>
      xiHQ L IM (Quotient.out q) * w (Subgroup.inclusion inf_le_left (Quotient.out q)) *
        √(modularCharacter (Quotient.out q) : ℝ)) := by
  have : SecondCountableTopology ↥(d.HQ L.FW L.FV) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : IsClosed (d.AGHinHQ L.FW L.FV : Set ↥(d.HQ L.FW L.FV)) := isClosed_AGHinHQ _ _
  have hproj : Continuous fun s : ↥(d.HQ L.FW L.FV) =>
      L.isLevi.proj (⟨s, s.2.2⟩ : ↥(d.whittB L.FW L.FV)) :=
    L.isLevi.continuous_proj.comp (continuous_subtypeVal.subtype_mk _)
  have hinc : Continuous (Subgroup.inclusion (inf_le_left : d.HQ L.FW L.FV ≤ d.H)) :=
    continuous_subtypeVal.subtype_mk _
  refine measurable_comp_out_of_invariant (d.AGHinHQ L.FW L.FV)
    (f := fun s => xiHQ L IM s * w (Subgroup.inclusion inf_le_left s) * √(modularCharacter s : ℝ))
    (((IM.continuous_xi.comp hproj).measurable.mul (hwm.comp hinc.measurable)).mul
      (Real.continuous_sqrt.comp (NNReal.continuous_coe.comp
        TauCeti.continuous_modularCharacter)).measurable) fun s a ha => ?_
  have h1 : modularCharacter a = 1 := TauCeti.modularCharacter_eq_one_of_mem_center
    (Subgroup.mem_center_iff.2 fun g =>
      Subtype.ext (Subgroup.mem_center_iff.1 (d.AGH_le_center ha) g))
  have h2 : modularCharacter (s * a) = modularCharacter s := by rw [map_mul, h1, mul_one]
  rw [xiHQ_mul_AGH L IW hP IM hIM s ha, h2, map_mul, hwA _ _ ha]

/-- **The convergence statement for a general weight** `w` on `H/A_{G,H}` with
`w(s) ≤ C_{x,y} w(x s y)`: if `∫_{H/A_{G,H}} Ξ^G w < ∞`, then
`∫_{H_Q̄/A_{G,H}} Ξ^L(l(s)) w(s) δ_{H_Q̄}(s)^{1/2} d_L s < ∞`. -/
private theorem integrable_xiHQ_mul (L : d.FlagLeviDatum)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (L.P : Set ↥d.G))) (IW : d.IwasawaDatum)
    (hP : IW.P0 ≤ L.P) (IM : IwasawaDecomp ↥L.M) (hIM : IM.P = IW.P0.subgroupOf L.M)
    {w : ↥d.H → ℝ} (hwm : Measurable w) (hw0 : ∀ h, 0 ≤ w h)
    (hwA : ∀ h, ∀ a ∈ d.AGHinH, w (h * a) = w h)
    (hwc : ∀ x y : ↥d.H, ∃ C : ℝ, 0 < C ∧ ∀ s, w s ≤ C * w (x * s * y))
    (hint : Integrable (fun q : d.HmodAGH => IW.xiHC (Quotient.out q : ↥d.H) * w (Quotient.out q))
      haar) :
    Integrable (fun q : ↥(d.HQ L.FW L.FV) ⧸ d.AGHinHQ L.FW L.FV =>
      xiHQ L IM (Quotient.out q) * w (Subgroup.inclusion inf_le_left (Quotient.out q)) *
        √(modularCharacter (Quotient.out q) : ℝ)) haar := by
  have hHu := d.isMulRightInvariant_haar_H
  have : SecondCountableTopology ↥L.M := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ↥(d.HQ L.FW L.FV) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  -- Step 1: the Iwasawa decompositions and the kernel
  obtain ⟨I, IM₀, hI, hIMP, hIMK⟩ :=
    L.exists_compatible_iwasawaPairs IW.FW IW.FV IW.fullW IW.fullV hP
  have hIP : I.P ≤ L.P := hI ▸ hP
  obtain ⟨l, hlc, hl⟩ := L.exists_continuous_mP I hIP
  set J := L.iwasawaM (I : IwasawaDecomp ↥d.G) (IM₀ : IwasawaDecomp ↥L.M) hIMK
  have hAP₀ : d.AGH ≤ IW.P0 := d.AGH_le_AG.trans IW.AG_le_P0
  have hAc : ∀ a ∈ d.AGH, ∀ g, g * a = a * g := fun a ha =>
    Subgroup.mem_center_iff.1 (d.AGH_le_center ha)
  have hAJ : ∀ a (ha : a ∈ d.AGH), L.isLevi.proj ⟨a, hP (hAP₀ ha)⟩ ∈ J.P := fun a ha => by
    rw [L.iwasawaM_P, hIMP, hI]
    exact L.coe_proj_mem IW.fullW IW.fullV hP (hAP₀ ha)
  -- Step 2: `∫_{H/A} w(h) ∫_K T(k, k h) dk dh < ∞`
  obtain ⟨B, hB, hBle⟩ := exists_lintegral_kernel_le L IW hP hI hIP hIMP hIMK hlc hl
  have hfin : ∫⁻ q : d.HmodAGH, ENNReal.ofReal (w (Quotient.out q)) * ∫⁻ k : ↥I.K,
      ENNReal.ofReal (FlagLeviDatum.kernel l hIP J k (k * (Quotient.out q : ↥d.H))) ∂haar ∂haar
        < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun q => ?_) (hint.const_mul B).lintegral_lt_top
    calc _ ≤ ENNReal.ofReal (w (Quotient.out q)) *
          ENNReal.ofReal (B * IW.xiHC (Quotient.out q : ↥d.H)) := by gcongr; exact hBle _
      _ = _ := by rw [← ENNReal.ofReal_mul (hw0 _)]; congr 1; ring
  -- Step 3: `∫_{H_Q̄/A} w(x⁻¹ s y) T(x, s y) d_L s < ∞` for some `x`, `y`
  obtain ⟨x, y, hxy⟩ := of_le_exists_lintegral_inf_lt_top (I : IwasawaDecomp ↥d.G) L.P
    (d.isClosed_whittB _ _) hIP d.H d.isClosed_H_in_G hopen d.AGH (hAP₀.trans hP)
    (T := fun x y => ENNReal.ofReal (FlagLeviDatum.kernel l hIP J x y))
    (FlagLeviDatum.continuous_kernel hIP J hlc).measurable.ennreal_ofReal
    (fun p x y => by
      rw [kernel_mul_mul hIP J (L.iwasawaM_K _ _ _) hl p x y,
        ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal])
    (fun x y a ha => congrArg _ (kernel_mul_central hIP J (L.iwasawaM_K _ _ _) hl
      (hP (hAP₀ ha)) (hAc a ha) (hAJ a ha) x y))
    (ω := fun h => ENNReal.ofReal (w h)) hwm.ennreal_ofReal
    (fun h a ha => congrArg _ (hwA h a ha)) hfin
  -- Step 4: the integrand is bounded by a multiple of `w(x⁻¹ s y) T(x, s y)`
  obtain ⟨C₁, hC₁, h₁⟩ := IM.exists_xi_le_mul_xi J (by
    rw [hIM, L.iwasawaM_P, hIMP, hI])
  obtain ⟨C₂, hC₂, h₂⟩ := exists_le_kernel hIP J (L.iwasawaM_K _ _ _) hl (x : ↥d.G) (y : ↥d.G)
  obtain ⟨C₃, hC₃, h₃⟩ := hwc x⁻¹ y
  have hbound : ∀ s : ↥(d.HQ L.FW L.FV), xiHQ L IM s * w (Subgroup.inclusion inf_le_left s) *
      √(modularCharacter s : ℝ) ≤ C₁ * C₂ * C₃ *
        (w (x⁻¹ * Subgroup.inclusion inf_le_left s * y) *
          FlagLeviDatum.kernel l hIP J x (s * y)) := fun s => by
    have hw := hw0 (Subgroup.inclusion inf_le_left s)
    have hw' := hw0 (x⁻¹ * Subgroup.inclusion inf_le_left s * y)
    have hk := h₂ ⟨s, s.2.2⟩
    rw [modularCharacter_HQ hopen s] at hk
    have hJ := J.xi_nonneg (L.isLevi.proj ⟨s, s.2.2⟩)
    calc _ ≤ C₁ * J.xi (L.isLevi.proj ⟨s, s.2.2⟩) * w (Subgroup.inclusion inf_le_left s) *
          √(modularCharacter s : ℝ) := by gcongr; exact h₁ _
      _ = C₁ * w (Subgroup.inclusion inf_le_left s) *
          (√(modularCharacter s : ℝ) * J.xi (L.isLevi.proj ⟨s, s.2.2⟩)) := by ring
      _ ≤ C₁ * (C₃ * w (x⁻¹ * Subgroup.inclusion inf_le_left s * y)) *
          (C₂ * FlagLeviDatum.kernel l hIP J x (s * y)) :=
        mul_le_mul (by gcongr; exact h₃ _) hk (by positivity) (by positivity)
      _ = _ := by ring
  -- Step 5: conclusion
  refine ⟨(measurable_xiHQ_mul_out L IW hP IM hIM hwm hwA).aestronglyMeasurable, ?_⟩
  have hξ0 : ∀ s, 0 ≤ xiHQ L IM s := fun s => IM.xi_nonneg _
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun q => mul_nonneg (mul_nonneg (hξ0 _) (hw0 _))
    (Real.sqrt_nonneg _))]
  refine lt_of_le_of_lt (lintegral_mono fun q => (ENNReal.ofReal_le_ofReal (hbound _)).trans
    (le_of_eq ?_)) ((lintegral_const_mul' (ENNReal.ofReal (C₁ * C₂ * C₃)) _
      ENNReal.ofReal_ne_top).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hxy))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (hw0 _)]

/-- `σ_{A_{G,H}\G}` is right `A_{G,H}`-invariant on `H`. -/
private theorem logNormMod_mul_AGH (h : ↥d.H) (a : ↥d.H) (ha : a ∈ d.AGHinH) :
    d.logNormMod ((h * a : ↥d.H) : ↥d.G) = d.logNormMod h := by
  have e : ((h * a : ↥d.H) : ↥d.G) = a * h := Subgroup.mem_center_iff.1 (d.AGH_le_center ha) h
  rw [e]
  exact d.logNormModSub_mul_left d.AGH ha h

/-- `σ_{A_{G,H}\G}` is measurable on `H`. -/
private theorem measurable_logNormMod_H : Measurable fun h : ↥d.H => d.logNormMod h :=
  measurable_of_comp_out d.AGHinH logNormMod_mul_AGH d.measurable_logNormMod_out

/-- **Thesis Prop. 8.5.1(iii)** (Beuzart-Plessis, Prop. 6.8.1(iii), pp. 154–157): let `Q̄ = L U` be
a parabolic subgroup with `H Q̄` open that contains the minimal parabolic subgroup `P₀` of `IW`.
Then `∫_{H_Q̄/A_{G,H}} Ξ^L(l(h)) σ(h)^{-D} δ_{H_Q̄}(h)^{1/2} d_L h` converges for some `D`, where
`l : Q̄ → L` is the projection and `σ = σ_{A_{G,H}\G}` is evaluated at `h ∈ H_Q̄ ⊆ G`. This is the
integral at the end of the proof in the sources. It is the integral over `H_L/A_{H_L}` of the
statement after the identifications `H_Q̄ ≅ H_L` (`HQ_inf_whittU`), `A_{H_L} = A_G ∩ H_L = A_{G,H}`
and `σ(h) ∼ σ(l(h))` on `H_Q̄` (Beuzart-Plessis (6.8.6), p. 157), which are not used here. `Ξ^L` is
taken with respect to any Iwasawa decomposition of `L` for `P₀ ∩ L`. -/
theorem exists_integrable_xiHQ (L : d.FlagLeviDatum)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (L.P : Set ↥d.G))) (IW : d.IwasawaDatum)
    (hP : IW.P0 ≤ L.P) (IM : IwasawaDecomp ↥L.M) (hIM : IM.P = IW.P0.subgroupOf L.M) :
    ∃ D : ℕ, Integrable (fun q : ↥(d.HQ L.FW L.FV) ⧸ d.AGHinHQ L.FW L.FV =>
      xiHQ L IM (Quotient.out q) *
        (d.logNormMod (Quotient.out q : ↥(d.HQ L.FW L.FV)) ^ D)⁻¹ *
        √(modularCharacter (Quotient.out q) : ℝ)) haar := by
  obtain ⟨d₀, -, hd₀⟩ := d.lemma_6_5_1_ii IW
  have hσ := d.isLogNorm_logNormMod
  refine ⟨⌈d₀⌉₊, integrable_xiHQ_mul L hopen IW hP IM hIM
    (w := fun h => (d.logNormMod h ^ ⌈d₀⌉₊)⁻¹) (measurable_logNormMod_H.pow_const _).inv
    (fun h => inv_nonneg.2 (pow_nonneg (hσ.nonneg _) _))
    (fun h a ha => by rw [logNormMod_mul_AGH h a ha]) (fun x y => ?_) ?_⟩
  · obtain ⟨C, hC, h⟩ := hσ.exists_mul_mul_le (x : ↥d.G) y
    exact ⟨C ^ ⌈d₀⌉₊, by positivity, fun s =>
      inv_pow_le_of_le_mul (hσ.pos _) (hσ.pos _) (h s) _⟩
  · refine hd₀.mono' ((d.measurable_xiHC_out IW).mul
      (d.measurable_logNormMod_out.pow_const _).inv).aestronglyMeasurable (.of_forall fun q => ?_)
    have hξ : 0 ≤ IW.xiHC (Quotient.out q : ↥d.H) := IW.toIwasawaDecomp.xi_nonneg _
    have h1 := hσ.one_le (Quotient.out q : ↥d.H)
    rw [Real.norm_of_nonneg (mul_nonneg hξ (inv_nonneg.2 (pow_nonneg (hσ.nonneg _) _))),
      ← Real.rpow_natCast, ← Real.rpow_neg (hσ.nonneg _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1
      (neg_le_neg (Nat.le_ceil d₀))) hξ

/-- **Thesis Prop. 8.5.1(iii), the codimension-one case** (Beuzart-Plessis, Prop. 6.8.1(iii),
pp. 154–157): if `r = 0`, then
`∫_{H_Q̄/A_{G,H}} Ξ^L(l(h)) σ(h)^D δ_{H_Q̄}(h)^{1/2} d_L h` converges for every `D`, with the
notation of `exists_integrable_xiHQ`. -/
theorem integrable_xiHQ_of_r_eq_zero (hr : d.r = 0) (L : d.FlagLeviDatum)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (L.P : Set ↥d.G))) (IW : d.IwasawaDatum)
    (hP : IW.P0 ≤ L.P) (IM : IwasawaDecomp ↥L.M) (hIM : IM.P = IW.P0.subgroupOf L.M) (D : ℕ) :
    Integrable (fun q : ↥(d.HQ L.FW L.FV) ⧸ d.AGHinHQ L.FW L.FV =>
      xiHQ L IM (Quotient.out q) * d.logNormMod (Quotient.out q : ↥(d.HQ L.FW L.FV)) ^ D *
        √(modularCharacter (Quotient.out q) : ℝ)) haar := by
  obtain ⟨ε, hε, hint⟩ := d.lemma_6_5_1_i hr IW
  obtain ⟨C, hC, hexp⟩ := exists_exp_neg_le_inv_pow hε D
  have hσ := d.isLogNorm_logNormMod
  refine integrable_xiHQ_mul L hopen IW hP IM hIM
    (w := fun h => d.logNormMod h ^ D) (measurable_logNormMod_H.pow_const _)
    (fun h => pow_nonneg (hσ.nonneg _) _)
    (fun h a ha => by rw [logNormMod_mul_AGH h a ha]) (fun x y => ?_) ?_
  · obtain ⟨C', hC', h⟩ := hσ.exists_le_mul_mul (x : ↥d.G) y
    refine ⟨C' ^ D, by positivity, fun s => ?_⟩
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hσ.nonneg _) (h s) _
  · refine (hint.const_mul C).mono' ((d.measurable_xiHC_out IW).mul
      (d.measurable_logNormMod_out.pow_const _)).aestronglyMeasurable (.of_forall fun q => ?_)
    have hξ : 0 ≤ IW.xiHC (Quotient.out q : ↥d.H) := IW.toIwasawaDecomp.xi_nonneg _
    have hpos := hσ.pos (Quotient.out q : ↥d.H)
    rw [Real.norm_of_nonneg (mul_nonneg hξ (pow_nonneg hpos.le _)), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hξ
    have h := hexp _ hpos
    rwa [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos _),
      inv_mul_le_iff₀ (Real.exp_pos _), mul_comm (Real.exp _)] at h

/-! ## 4. Parabolic subgroups containing the explicit good minimal parabolic subgroup -/

section Good

open WeakCartan

variable {n l : ℕ} {b : Module.Basis (Fin n) F d.V0}
  (hb : IsOrthoBasis d.Q0 b) (hf : WeakCartan.IsFrame d.Q0 b (d.Q0 d.z00) l)
  (h0 : ∀ h, b ⟨0, h⟩ = d.z00)

include hb hf h0 in
/-- **Thesis Prop. 8.5.1(i), (ii) (first assertion) and (iii)** for a parabolic subgroup `Q̄ = L U`
that contains the explicit good minimal parabolic subgroup `P̄_min` of Thesis Prop. 8.1.1(i) (the
stabilizer of `flagW`, `flagV`): then `H Q̄` is open (`isOpen_H_mul_whittB`), so
`HQ_inf_whittU`, `modularCharacter_HQ`, `exists_integrable_xiHQ` and `integrable_xiHQ_of_r_eq_zero`
apply. -/
theorem prop_8_5_1_of_good (L : d.FlagLeviDatum)
    (hle : d.whittB (flagW hb hf h0) (flagV hb hf h0) ≤ L.P) :
    d.HQ L.FW L.FV ⊓ d.whittU L.FW L.FV = ⊥ ∧
    (∀ s : ↥(d.HQ L.FW L.FV),
      modularCharacter (⟨s, s.2.2⟩ : ↥(d.whittB L.FW L.FV)) = modularCharacter s) ∧
    ∀ IM : IwasawaDecomp ↥L.M,
      IM.P = (d.whittB (flagW hb hf h0) (flagV hb hf h0)).subgroupOf L.M →
      (∃ D : ℕ, Integrable (fun q : ↥(d.HQ L.FW L.FV) ⧸ d.AGHinHQ L.FW L.FV =>
        xiHQ L IM (Quotient.out q) * (d.logNormMod (Quotient.out q : ↥(d.HQ L.FW L.FV)) ^ D)⁻¹ *
          √(modularCharacter (Quotient.out q) : ℝ)) haar) ∧
      (d.r = 0 → ∀ D : ℕ, Integrable (fun q : ↥(d.HQ L.FW L.FV) ⧸ d.AGHinHQ L.FW L.FV =>
        xiHQ L IM (Quotient.out q) * d.logNormMod (Quotient.out q : ↥(d.HQ L.FW L.FV)) ^ D *
          √(modularCharacter (Quotient.out q) : ℝ)) haar) := by
  have := d.isMulRightInvariant_haar_H
  have hopen : IsOpen ((d.H : Set ↥d.G) * (L.P : Set ↥d.G)) :=
    (isOpen_and_haar_compl_eq_zero_of_whittB_le hle (isOpen_H_mul_whittB hb hf h0)
      (haar_H_mul_whittB_compl_eq_zero hb hf h0)).1
  refine ⟨HQ_inf_whittU (isFull_flagW hb hf h0) (isFull_flagV hb hf h0) hle
    (H_inf_whittU_eq_bot hb hf h0), fun s => modularCharacter_HQ hopen s, fun IM hIM => ?_⟩
  obtain ⟨IW, hW, hV⟩ := exists_iwasawaDatum_of_isFull (d := d) (isFull_flagW hb hf h0)
    (isFull_flagV hb hf h0)
  have hP₀ : IW.P0 = d.whittB (flagW hb hf h0) (flagV hb hf h0) := by
    change d.whittB IW.FW IW.FV = _
    rw [hW, hV]
  rw [← hP₀] at hle hIM
  exact ⟨exists_integrable_xiHQ L hopen IW hle IM hIM,
    fun hr D => integrable_xiHQ_of_r_eq_zero hr L hopen IW hle IM hIM D⟩

end Good

end GGPData

end GSpinGGP
