/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CompactAnnihilator
import GSpinGGP.Foundations.FiniteLengthFixed
import GSpinGGP.Foundations.UnitarySchur
import GSpinGGP.GGP.LatticeK
import GSpinGGP.GGP.ParIndAdmissible
import GSpinGGP.GGP.SpecialK
import GSpinGGP.GGP.TestSection
import GSpinGGP.Literature.SmoothRepresentationsLevi
import GSpinGGP.TraceFormula.ChiProjSchwartz

/-!
# Wave packets with a fixed central character

Let `σ ∈ Π₂(M)`, `π_ν = i_P^G(σ_{iν})`, and suppose that `π_0` has central character `χ` on
`A_G(F)`.  The `π_ν` with central character `χ` are those with `ν ∈ L.chiSlice`; their classes form
the compact subgroup `L.chiTorus` of the torus `i a*_{M,F}`.  For a section `T` of
`ν ↦ End(π_ν)` over the slice the wave packet is (`ParIndData.wavePacketChi`)

  `f_T(g) = ∫_{chiTorus} μ(ν) Trace(π_ν(g⁻¹) T_ν) dν`.

* `ParIndData.exists_wavePacketChi`: there is one function `μ` such that, for every `T` smooth along
  `(a_M^G)^*`, bi-invariant under an open subgroup and invariant under intertwining operators,
  `f_T ∈ 𝒞(A_G(F)\G(F), χ⁻¹)` and `π_ν(f_T) = T_ν` for all `ν` in the slice.  This is the matrix
  Paley-Wiener theorem (Beuzart-Plessis, Astérisque 418, Theorem 2.6.1, p. 53; Thesis §2.6) for
  functions with a central character, on one orbit of square-integrable data; Thesis §9.4 uses it
  with the section `T` of its proof.
* `ParIndData.exists_chiProj_wavePacket_eq`: `P_χ f_T̃ = C f_T` for every extension `T̃` of `T` to
  all `ν ∈ a*_M` with the same properties, with one constant `C > 0`.  In particular `P_χ f_T̃`
  depends only on `T`, not on the function `c` in `ParIndData.extendSection`.

The first statement is deduced from the theorem on `G(F)` (`ParIndData.exists_wavePacket`) and the
second.  The second is Fourier analysis on `i a*_{M,F}` (`integral_integral_addChar_smul_eq`): for
`a ∈ A_G(F)`, `χ(a) f_T̃(a g)` is the integral over `i a*_{M,F}` of
`e^{-i⟨ν, H_M(a)⟩} μ(ν) Trace(π_ν(g⁻¹) T̃_ν)`, and `chiTorus` is the common kernel of the characters
`ν ↦ e^{i⟨ν, H_M(a)⟩}`.

**Three cases.**  Over `ℝ` and `ℂ` the slice is `(a_M^G)^*`, which is not compact.  Then `f_T` is
the integral over `(a_M^G)^*`, `T` is a Schwartz section: all `D (1 + |ν|)^N T_ν`, `D` a
differential operator with constant coefficients, are bounded, with values in a finite sum of
`K`-types for `T` of finite type or uniformly in the `K`-types in general (Beuzart-Plessis,
§2.6, p. 52), and smooth vectors are those of the Lie group (`localSmoothVectors`); the measure `μ`
is of moderate growth.  The bi-invariance is that of `IsBiInvariantSectionOn`.
-/

noncomputable section

open Topology MeasureTheory
open scoped InnerProductSpace ContDiff

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-! ## 1. The characters `ν ↦ e^{-i⟨ν, H_M(a)⟩}` of the torus -/

namespace ReducedLeviDatum

variable (L : d.ReducedLeviDatum)

/-- For `a ∈ A_G(F)`, the character `ν ↦ e^{-i⟨ν, H_M(a)⟩}` of `i a*_{M,F}`. -/
private def agChar : ↥d.AG →* AddChar L.iaMF Circle where
  toFun a :=
    { toFun := fun q => (L.torusChar q).toMul (L.ofAG a⁻¹)
      map_zero_eq_one' := by rw [map_zero]; rfl
      map_add_eq_mul' := fun q q' => by rw [map_add]; rfl }
  map_one' := by
    refine DFunLike.ext _ _ fun q => ?_
    change (L.torusChar q).toMul (L.ofAG 1⁻¹) = 1
    rw [inv_one]
    exact map_one (L.torusChar q).toMul
  map_mul' a b := by
    refine DFunLike.ext _ _ fun q => ?_
    change (L.torusChar q).toMul (L.ofAG (a * b)⁻¹) =
      (L.torusChar q).toMul (L.ofAG a⁻¹) * (L.torusChar q).toMul (L.ofAG b⁻¹)
    rw [mul_inv_rev, mul_comm ((L.torusChar q).toMul (L.ofAG a⁻¹))]
    exact map_mul (L.torusChar q).toMul (L.ofAG b⁻¹) (L.ofAG a⁻¹)

private theorem agChar_mk (a : ↥d.AG) (ν : L.aMDual) :
    L.agChar a (QuotientAddGroup.mk ν) = (L.unitaryUnramChar ν (L.ofAG a))⁻¹ :=
  map_inv (L.unitaryUnramChar ν) (L.ofAG a)

private theorem continuous_agChar : Continuous fun p : ↥d.AG × L.iaMF => L.agChar p.1 p.2 := by
  have hq : IsOpenQuotientMap (Prod.map id QuotientAddGroup.mk : ↥d.AG × L.aMDual → _ × L.iaMF) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  rw [hq.isQuotientMap.continuous_iff]
  have h : ((fun p : ↥d.AG × L.iaMF => L.agChar p.1 p.2) ∘ Prod.map id QuotientAddGroup.mk) =
      fun p : ↥d.AG × L.aMDual => (Circle.exp (L.dualPair p.2 (L.HM (L.ofAG p.1))))⁻¹ :=
    funext fun p => L.agChar_mk p.1 p.2
  rw [h]
  have h1 : Continuous fun p : ↥d.AG × L.aMDual => L.HM (L.ofAG p.1) :=
    L.continuous_HM.comp ((continuous_subtypeVal.comp _root_.continuous_fst).subtype_mk _)
  exact (Circle.exp.continuous.comp (continuous_finsetSum _ fun c _ =>
    ((continuous_apply c).comp _root_.continuous_snd).mul ((continuous_apply c).comp h1))).inv

private theorem mem_chiTorus_iff_agChar (q : L.iaMF) :
    q ∈ L.chiTorus ↔ ∀ a, L.agChar a q = 1 := by
  induction q using QuotientAddGroup.induction_on with | H ν => ?_
  rw [L.mk_mem_chiTorus_iff, L.mem_chiSlice_iff]
  exact forall_congr' fun a => by rw [agChar_mk, inv_eq_one]

/-- `H_M(m) = 0` if `e^{i⟨ν, H_M(m)⟩} = 1` for all `ν ∈ a*_M`. -/
private theorem HM_eq_zero_of_forall {m : ↥L.M} (h : ∀ ν, L.unitaryUnramChar ν m = 1) :
    L.HM m = 0 := by
  classical
  funext c
  by_contra hc
  have h1 := h (Pi.single c (Real.pi / L.HM m c))
  have h2 : L.dualPair (Pi.single c (Real.pi / L.HM m c)) (L.HM m) = Real.pi := by
    simp only [dualPair, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    exact div_mul_cancel₀ _ hc
  have h3 : ((Circle.exp Real.pi : Circle) : ℂ) = 1 := by
    rw [← h2, ← unitaryUnramChar_apply, h1, Circle.coe_one]
  rw [Circle.coe_exp, Complex.exp_pi_mul_I] at h3
  norm_num at h3

/-- The common kernel of the characters `a ↦ e^{-i⟨ν, H_M(a)⟩}` is `{a ∈ A_G(F) : H_M(a) = 0}`, a
compact open subgroup of `A_G(F)`; so its measure is positive and finite. -/
private theorem haar_real_ker_agChar_pos :
    0 < (Measure.haar : Measure ↥d.AG).real (L.agChar.ker : Set ↥d.AG) := by
  have h : (L.agChar.ker : Set ↥d.AG) =
      Subtype.val ⁻¹' (d.latticeK L.bWFin L.bVFin : Set ↥d.G) := by
    ext a
    refine Iff.trans ?_ (L.HM_eq_zero_iff_mem_latticeK (m := L.ofAG a) (L.AG_le_AMF a.2))
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    refine ⟨fun ha => L.HM_eq_zero_of_forall fun ν => ?_, fun ha => ?_⟩
    · have h1 := DFunLike.congr_fun ha (QuotientAddGroup.mk ν)
      rwa [agChar_mk, AddChar.one_apply, inv_eq_one] at h1
    · refine DFunLike.ext _ _ fun q => ?_
      induction q using QuotientAddGroup.induction_on with | H ν => ?_
      rw [agChar_mk, unitaryUnramChar_apply, ha, L.dualPair_zero_right, Circle.exp_zero, inv_one]
      rfl
  have ho : IsOpen (L.agChar.ker : Set ↥d.AG) := by
    rw [h]
    exact (d.isOpen_latticeK _ _).preimage continuous_subtypeVal
  have hc : IsCompact (L.agChar.ker : Set ↥d.AG) := by
    rw [h]
    exact d.isClosed_AG.isClosedEmbedding_subtypeVal.isCompact_preimage (d.isCompact_latticeK _ _)
  exact ENNReal.toReal_pos (ho.measure_pos _ ⟨1, L.agChar.ker.one_mem⟩).ne' hc.measure_lt_top.ne

/-! ## 2. Integrals over the slice, and the wave packet -/

variable {E : Type*} [NormedAddCommGroup E]

/-- `∫_{chiTorus} φ(ν) dν` over the slice, for a Haar measure `dν`; as in `wavePacketChi`, the
integrand is read off at the representative `q.out`. -/
def sliceIntegral [NormedSpace ℝ E] (φ : L.aMDual → E) : E :=
  letI : MeasurableSpace L.iaMF := borel L.iaMF
  haveI : BorelSpace L.iaMF := ⟨rfl⟩
  ∫ q : ↥L.chiTorus, φ (q : L.iaMF).out ∂(Measure.addHaar : Measure ↥L.chiTorus)

/-- The integral `sliceIntegral` converges absolutely. -/
def SliceIntegrable (φ : L.aMDual → E) : Prop :=
  letI : MeasurableSpace L.iaMF := borel L.iaMF
  haveI : BorelSpace L.iaMF := ⟨rfl⟩
  Integrable (fun q : ↥L.chiTorus => φ (q : L.iaMF).out) (Measure.addHaar : Measure ↥L.chiTorus)

variable {L}

/-- Only the values on the slice matter. -/
private theorem comp_out_congr {α : Type*} {φ φ' : L.aMDual → α}
    (h : ∀ ν ∈ L.chiSlice, φ ν = φ' ν) :
    (fun q : ↥L.chiTorus => φ (q : L.iaMF).out) = fun q : ↥L.chiTorus => φ' (q : L.iaMF).out :=
  funext fun q => h _ (L.mem_chiTorus_iff.1 q.property)

theorem sliceIntegral_congr [NormedSpace ℝ E] {φ φ' : L.aMDual → E}
    (h : ∀ ν ∈ L.chiSlice, φ ν = φ' ν) : L.sliceIntegral φ = L.sliceIntegral φ' := by
  unfold sliceIntegral
  rw [comp_out_congr h]

theorem sliceIntegrable_congr {φ φ' : L.aMDual → E} (h : ∀ ν ∈ L.chiSlice, φ ν = φ' ν) :
    L.SliceIntegrable φ ↔ L.SliceIntegrable φ' := by
  unfold SliceIntegrable
  rw [comp_out_congr h]

end ReducedLeviDatum

namespace ParIndData

variable (D : d.ParIndData) (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-- **The wave packet over the slice**: `f_T(g) = ∫_{chiTorus} μ(ν) Trace(π_ν(g⁻¹) T_ν) dν`, where
`π_ν = i_P^G(σ_{iν})`, `T_ν ∈ End(π_ν)` is given in the compact picture, and `dν` is a Haar measure
of the compact group `chiTorus` of the classes of the `ν` with `e^{i⟨ν, H_M(a)⟩} = 1` for all
`a ∈ A_G(F)`.  As in `wavePacket`, the integrand is read off at the representative `q.out`. -/
def wavePacketChi (μ : L.aMDual → ℝ) (T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H)
    (g : ↥d.G) : ℂ :=
  letI : MeasurableSpace L.iaMF := borel L.iaMF
  haveI : BorelSpace L.iaMF := ⟨rfl⟩
  ∫ q : ↥L.chiTorus, (μ (q : L.iaMF).out : ℂ) *
    hilbertTrace ((d.parInd (D.unramTwist L hL (q : L.iaMF).out)).ρ g⁻¹ ∘L
      D.twistConj L hL (q : L.iaMF).out (T (q : L.iaMF).out))
    ∂(Measure.addHaar : Measure ↥L.chiTorus)

variable {D L hL} {μ : L.aMDual → ℝ} {T T' : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}

/-- The wave packet over the slice only depends on the restriction of `T` to the slice. -/
theorem wavePacketChi_congr (h : ∀ ν ∈ L.chiSlice, T ν = T' ν) :
    D.wavePacketChi L hL μ T = D.wavePacketChi L hL μ T' := by
  funext g
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [h _ (L.mem_chiTorus_iff.1 q.2)]

theorem wavePacketChi_const_mul (c : ℝ) (g : ↥d.G) :
    D.wavePacketChi L hL (fun ν => c * μ ν) T g = c * D.wavePacketChi L hL μ T g := by
  simp only [wavePacketChi, Complex.ofReal_mul, mul_assoc]
  exact integral_const_mul _ _

/-! ## 3. The trace as a function of `ν` -/

/-- `Trace(π_ν(g⁻¹) T_ν)`, computed in the compact picture. -/
theorem hilbertTrace_twistConj (ν : L.aMDual) (S : (d.parInd D).H →L[ℂ] (d.parInd D).H)
    (g : ↥d.G) : hilbertTrace ((d.parInd (D.unramTwist L hL ν)).ρ g ∘L D.twistConj L hL ν S) =
      hilbertTrace (D.compactRho L hL ν g ∘L S) := by
  rw [← hilbertTrace_conj (D.twistEquiv L hL ν).toContinuousLinearEquiv]
  refine congrArg hilbertTrace (ContinuousLinearMap.ext fun v => ?_)
  exact (D.twistEquiv_compactRho L hL ν g _).symm

/-- `π_{ν+γ}(g) = π_ν(g)` in the compact picture for `γ ∈ 𝒜^∨_{M,F}`. -/
theorem compactRho_add_of_mem {γ : L.aMDual} (hγ : γ ∈ L.dualLattice) (ν : L.aMDual)
    (g : ↥d.G) : D.compactRho L hL (ν + γ) g = D.compactRho L hL ν g := by
  have h1 (x : ↥d.G) : D.twistFun L hL γ x = 1 := by
    have h := twistFun_add_of_mem (D := D) (hL := hL) hγ 0 x
    rwa [zero_add, twistFun_zero] at h
  have h := D.compactRho_add L hL (β := γ) (g := g) (z := 1) (fun x => by rw [h1, h1, one_mul]) ν
  rwa [Circle.coe_one, one_smul] at h

/-- A section over `S` that commutes with all intertwining operators takes the same value at `ν` and
`ν + γ`, `γ ∈ 𝒜^∨_{M,F}`, if both are in `S`. -/
theorem IsIntertwiningInvariantOn.map_add {S : Set L.aMDual}
    (hT : D.IsIntertwiningInvariantOn L hL S T) {ν γ : L.aMDual} (hν : ν ∈ S) (hνγ : ν + γ ∈ S)
    (hγ : γ ∈ L.dualLattice) : T (ν + γ) = T ν := by
  have h := isIntertwiningInvariantOn_iff.1 hT ν hν (ν + γ) hνγ
    (ContinuousLinearMap.id ℂ _) fun g => by
      rw [compactRho_add_of_mem hγ, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at h
  exact h.symm

/-- The right translate of a wave packet is the wave packet of `ν ↦ T_ν π_ν(x⁻¹)`. -/
theorem wavePacketChi_comp_compactRho (μ : L.aMDual → ℝ) (x g : ↥d.G) :
    D.wavePacketChi L hL μ (fun ν => T ν ∘L D.compactRho L hL ν x⁻¹) g =
      D.wavePacketChi L hL μ T (g * x) := by
  refine integral_congr_ae (.of_forall fun q => congrArg _ ?_)
  beta_reduce
  rw [twistConj_comp_compactRho, ← ContinuousLinearMap.comp_assoc, hilbertTrace_comp_monoidHom,
    mul_inv_rev, map_mul]
  rfl

/-- **The trace of a bi-invariant section as a finite sum of coefficients**: if `T_ν`, `ν ∈ S`, is
bi-invariant under an open subgroup `K'` and `π_0` is admissible, there are a compact open subgroup
`K ≤ K'` on which all `π_ν` agree in the compact picture and finitely many unit vectors `b_i` of
`π_0^K` with `Trace(π_ν(g) T_ν) = ∑_i ⟪b_i, π_ν(g) T_ν b_i⟫` for all `ν ∈ S` and `g`. -/
theorem exists_hilbertTrace_compactRho_eq_sum (hadm : IsAdmissible (d.parInd D))
    {S : Set L.aMDual} {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    (hbi : D.IsBiInvariantSectionOn L hL S K' T) :
    ∃ K ≤ K', IsOpen (K : Set ↥d.G) ∧ IsCompact (K : Set ↥d.G) ∧
      (∀ ν, ∀ k ∈ K, D.compactRho L hL ν k = (d.parInd D).ρ k) ∧
      ∃ (n : ℕ) (b : Fin n → (d.parInd D).H),
        (∀ i, b i ∈ fixedSpace (d.parInd D) K) ∧ (∀ i, ‖b i‖ = 1) ∧
        ∀ ν ∈ S, ∀ g, hilbertTrace (D.compactRho L hL ν g ∘L T ν) =
          ∑ i, ⟪b i, D.compactRho L hL ν g (T ν (b i))⟫_ℂ := by
  rw [isBiInvariantSectionOn_iff] at hbi
  obtain ⟨K₁, hK₁o, hK₁c, hK₁⟩ := D.exists_compactRho_eq L hL
  let K := K' ⊓ K₁
  have hKo : IsOpen (K : Set ↥d.G) := hK'o.inter hK₁o
  have hKc : IsCompact (K : Set ↥d.G) :=
    hK₁c.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hKo) inf_le_right
  have hfin : FiniteDimensional ℂ ↥(fixedSpace (d.parInd D) K) := hadm K hKo hKc
  let b := stdOrthonormalBasis ℂ ↥(fixedSpace (d.parInd D) K)
  refine ⟨K, inf_le_left, hKo, hKc, fun ν k hk => hK₁ ν k hk.2, _, fun i => b i, fun i => (b i).2,
    fun i => b.orthonormal.1 i, fun ν hν g => ?_⟩
  -- `T_ν` vanishes on the orthogonal complement of `π_0^K`
  have h0 : ∀ v ∈ (fixedSpace (d.parInd D) K)ᗮ, T ν v = 0 := by
    have hbiK : ∀ k ∈ K, (d.parInd D).ρ k ∘L T ν = T ν ∧ T ν ∘L (d.parInd D).ρ k = T ν :=
      fun k hk => by simpa only [hK₁ ν k hk.2] using hbi ν hν k hk.1
    intro v hv
    refine ext_inner_left ℂ fun w => ?_
    rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
    exact Submodule.inner_right_of_mem_orthogonal ((biInvariant_mem_fixedSpace hbiK).2 w) hv
  exact hilbertTrace_eq_sum_of_orthogonal (S := D.compactRho L hL ν g ∘L T ν)
    (fun v hv => (congrArg (D.compactRho L hL ν g) (h0 v hv)).trans (map_zero _)) b

/-- `ν ↦ Trace(π_ν(g) T_ν)` is continuous on a set `S` on which `T` is continuous and bi-invariant
under an open subgroup, if `π_0` is admissible. -/
theorem continuousOn_hilbertTrace_compactRho (hadm : IsAdmissible (d.parInd D))
    {S : Set L.aMDual} (hT : ContinuousOn T S) {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) (hbi : D.IsBiInvariantSectionOn L hL S K' T) (g : ↥d.G) :
    ContinuousOn (fun ν => hilbertTrace (D.compactRho L hL ν g ∘L T ν)) S := by
  obtain ⟨K, -, -, -, -, n, b, -, -, h⟩ := exists_hilbertTrace_compactRho_eq_sum hadm hK'o hbi
  refine ContinuousOn.congr ?_ fun ν hν => h ν hν g
  have h2 : Continuous fun ν => D.compactRho L hL ν g := (D.contDiff_compactRho L hL g).continuous
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.inner
    (h2.continuousOn.clm_apply (hT.clm_apply continuousOn_const))

/-! ## 4. `P_χ` of a wave packet -/

private theorem compactRho_mul (ν : L.aMDual) (g h : ↥d.G) :
    D.compactRho L hL ν (g * h) = D.compactRho L hL ν g ∘L D.compactRho L hL ν h := by
  refine ContinuousLinearMap.ext fun v => (D.twistEquiv L hL ν).injective ?_
  change _ = D.twistEquiv L hL ν (D.compactRho L hL ν g (D.compactRho L hL ν h v))
  rw [twistEquiv_compactRho, twistEquiv_compactRho, twistEquiv_compactRho, map_mul]
  rfl

/-- `χ(a) Trace(π_ν((a g)⁻¹) T_ν) = e^{-i⟨ν, H_M(a)⟩} Trace(π_ν(g⁻¹) T_ν)` for `a ∈ A_G(F)`. -/
private theorem mul_hilbertTrace_compactRho_AG {χ : CentralCharOn d}
    (hχ : HasCentralChar (d.parInd D) d.AG fun a => ((χ.toHom a : Circle) : ℂ)) (ν : L.aMDual)
    (S : (d.parInd D).H →L[ℂ] (d.parInd D).H) (a : ↥d.AG) (g : ↥d.G) :
    ((χ.toHom a : Circle) : ℂ) * hilbertTrace (D.compactRho L hL ν ((a : ↥d.G) * g)⁻¹ ∘L S) =
      (L.agChar a (QuotientAddGroup.mk ν) : ℂ) * hilbertTrace (D.compactRho L hL ν g⁻¹ ∘L S) := by
  have h1 : D.compactRho L hL ν ((a : ↥d.G) * g)⁻¹ =
      ((L.unitaryUnramChar ν (L.ofAG a⁻¹) : ℂ) * ((χ.toHom a⁻¹ : Circle) : ℂ)) •
        D.compactRho L hL ν g⁻¹ := by
    have h2 := compactRho_AG (hL := hL) hχ ν a⁻¹
    rw [mul_inv_rev, compactRho_mul]
    change _ ∘L D.compactRho L hL ν ((a⁻¹ : ↥d.AG) : ↥d.G) = _
    rw [h2, ContinuousLinearMap.comp_smul]
    rfl
  have h3 : ((χ.toHom a : Circle) : ℂ) * ((χ.toHom a⁻¹ : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← map_mul, mul_inv_cancel, map_one, Circle.coe_one]
  rw [h1, ContinuousLinearMap.smul_comp, hilbertTrace_smul]
  change _ = (L.unitaryUnramChar ν (L.ofAG a⁻¹) : ℂ) * _
  linear_combination (L.unitaryUnramChar ν (L.ofAG a⁻¹) : ℂ) *
    hilbertTrace (D.compactRho L hL ν g⁻¹ ∘L S) * h3

/-- `μ(ν) Trace(π_ν(g⁻¹) T_ν)`, as a function on `i a*_{M,F}`, is continuous. -/
private theorem continuous_integrand (hadm : IsAdmissible (d.parInd D)) (hμ : Continuous μ)
    (hμL : ∀ ν, ∀ γ ∈ L.dualLattice, μ (ν + γ) = μ ν) (hT : Continuous T)
    (hK : ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧ D.IsBiInvariantSection L hL K' T)
    (hinv : D.IsIntertwiningInvariant L hL T) (g : ↥d.G) :
    Continuous fun q : L.iaMF =>
      (μ q.out : ℂ) * hilbertTrace (D.compactRho L hL q.out g ∘L T q.out) := by
  obtain ⟨K', hK'o, hK'⟩ := hK
  rw [(QuotientAddGroup.isQuotientMap_mk L.dualLattice).continuous_iff]
  refine ((Complex.continuous_ofReal.comp hμ).mul
    (continuousOn_univ.1 (continuousOn_hilbertTrace_compactRho hadm hT.continuousOn hK'o
      (isBiInvariantSectionOn_univ.2 hK') g))).congr fun ν => ?_
  obtain ⟨γ, hγ⟩ := QuotientAddGroup.mk_out_eq_add L.dualLattice ν
  simp only [Function.comp_apply, Pi.mul_apply]
  rw [hγ, hμL ν γ γ.2, compactRho_add_of_mem γ.2, hinv.map_add γ.2]

/-- **`P_χ f_T̃ = C f_T`**: `P_χ` of the wave packet of a section `T̃` over all `ν ∈ a*_M` is, up to
one constant `C > 0`, the wave packet over the slice of the restriction `T` of `T̃`, if the
integrals that define `P_χ f_T̃` converge absolutely (as they do for `f_T̃ ∈ 𝒞(G(F))`,
`integrable_chiProj`). -/
theorem exists_chiProj_wavePacket_eq (hadm : IsAdmissible (d.parInd D)) (χ : CentralCharOn d)
    (hχ : HasCentralChar (d.parInd D) d.AG fun a => ((χ.toHom a : Circle) : ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : L.aMDual → ℝ, Continuous μ →
      (∀ ν, ∀ γ ∈ L.dualLattice, μ (ν + γ) = μ ν) →
      ∀ T T' : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H, Continuous T' →
        (∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧ D.IsBiInvariantSection L hL K' T') →
        D.IsIntertwiningInvariant L hL T' → (∀ ν ∈ L.chiSlice, T' ν = T ν) →
        (∀ g : ↥d.G, Integrable (fun a : ↥d.AG =>
          ((χ.toHom a : Circle) : ℂ) * D.wavePacket L hL μ T' (a * g)) Measure.haar) →
          ∀ g, chiProj d χ (D.wavePacket L hL μ T') g = C * D.wavePacketChi L hL μ T g := by
  let _ : MeasurableSpace L.iaMF := borel L.iaMF
  have _ : BorelSpace L.iaMF := ⟨rfl⟩
  have : SecondCountableTopology L.iaMF :=
    TopologicalSpace.Quotient.secondCountableTopology QuotientAddGroup.isOpenMap_coe
  set vX : ℝ := (Measure.addHaar : Measure L.iaMF).real Set.univ
  set vY : ℝ := (Measure.addHaar : Measure ↥L.chiTorus).real Set.univ
  set vA : ℝ := (Measure.haar : Measure ↥d.AG).real (L.agChar.ker : Set ↥d.AG)
  have hvX : 0 < vX := measureReal_univ_pos
  have hvY : 0 < vY := measureReal_univ_pos
  have hvA : 0 < vA := L.haar_real_ker_agChar_pos
  refine ⟨vY⁻¹ * (vX * vA), by positivity, fun μ hμ hμL T T' hT hK hinv hTT' hf g => ?_⟩
  let Φ : L.iaMF → ℂ := fun q =>
    (μ q.out : ℂ) * hilbertTrace (D.compactRho L hL q.out g⁻¹ ∘L T' q.out)
  have hΦ : Continuous Φ := continuous_integrand hadm hμ hμL hT hK hinv g⁻¹
  -- `χ(a) f_T̃(a g)` is a Fourier coefficient of `Φ`
  have hF (a : ↥d.AG) : ((χ.toHom a : Circle) : ℂ) * D.wavePacket L hL μ T' (a * g) =
      ∫ q, (L.agChar a q : ℂ) • Φ q ∂(Measure.addHaar : Measure L.iaMF) := by
    refine (integral_const_mul _ _).symm.trans (integral_congr_ae (.of_forall fun q => ?_))
    have h1 := mul_hilbertTrace_compactRho_AG (D := D) (hL := hL) hχ q.out (T' q.out) a g
    rw [QuotientAddGroup.out_eq'] at h1
    simp only [hilbertTrace_twistConj, Φ, smul_eq_mul]
    linear_combination (μ q.out : ℂ) * h1
  have hint := hf g
  simp only [hF] at hint
  have key := integral_integral_addChar_smul_eq L.agChar (Measure.addHaar : Measure L.iaMF)
    (Measure.haar : Measure ↥d.AG) L.continuous_agChar L.chiTorus L.mem_chiTorus_iff_agChar
    (Measure.addHaar : Measure ↥L.chiTorus) hΦ hint
  have hY : ∫ y : ↥L.chiTorus, Φ y ∂Measure.addHaar = D.wavePacketChi L hL μ T g := by
    rw [← wavePacketChi_congr hTT']
    exact integral_congr_ae (.of_forall fun q => by simp only [Φ, hilbertTrace_twistConj])
  rw [hY] at key
  rw [chiProj]
  simp only [hF]
  rw [← inv_smul_smul₀ hvY.ne' (∫ a, _ ∂_), key, smul_smul, Complex.real_smul]

/-! ## 5. The theorem -/

/-- `σ` is admissible if it is square-integrable modulo the centre, hence irreducible
(`cartier_admissible_leviQuot`). -/
theorem isAdmissible_σ_of_isSquareIntegrable (hsq : L.IsSquareIntegrable (D.leviRep hL)) :
    IsAdmissible D.σ :=
  (isAdmissible_iff_isAdmissible_smoothRep D.σ).2 <|
    cartier_admissible_leviQuot d D.FW D.FV D.σ ((UnitaryRep.isIrreducible_comapCME _ D.σ).1 hsq.1)

/-- `i_P^G(σ)` is admissible for `σ` square-integrable modulo the centre. -/
theorem isAdmissible_parInd_of_isSquareIntegrable (hsq : L.IsSquareIntegrable (D.leviRep hL)) :
    IsAdmissible (d.parInd D) :=
  d.isAdmissible_parInd D (isAdmissible_σ_of_isSquareIntegrable hsq)

/-- An Iwasawa datum with `K` the stabilizer of special lattices (`exists_goodK_eq_specialStab`). -/
private theorem nonempty_iwasawaDatum (d : GGPData F) : Nonempty d.IwasawaDatum := by
  obtain ⟨FW, hW⟩ := IsotropicFlag.exists_isFull d.QW
  obtain ⟨FV, hV⟩ := IsotropicFlag.exists_isFull d.QV
  obtain ⟨L, rfl, rfl⟩ := d.exists_flagLeviDatum FW FV
  obtain ⟨SW, hSW⟩ := SpecialLattice.exists_isAdapted d.nondeg L.bW L.wtW L.hsW.orth
  obtain ⟨SV, hSV⟩ := SpecialLattice.exists_isAdapted d.nondeg_QV L.bV L.wtV L.hsV.orth
  obtain ⟨K, -⟩ := d.exists_goodK_eq_specialStab L SW SV hSW hSV
  exact ⟨⟨L.FW, L.FV, hW, hV, K.K, K.isCompact, K.mul_eq L.P L.mem_parabolics,
    d.AG_le_whittB L.FW L.FV⟩⟩

/-- **Wave packets with central character `χ`**: there is one smooth function `μ ≥ 0` on
`a*_M / 𝒜^∨_{M,F}`, depending on the Haar measure `m` of `A_G(F)\G(F)` but not on `T`, such that for
every section `T` over the slice of the `π_ν` with central character `χ`, smooth along `(a_M^G)^*`,
bi-invariant under an open subgroup and invariant under intertwining operators, the function
`f_T(g) = ∫_{chiTorus} μ(ν) Trace(π_ν(g⁻¹) T_ν) dν` is in `𝒞(A_G(F)\G(F), χ⁻¹)` and has
`π_ν(f_T) = T_ν` for all `ν` in the slice, where
`π_ν(f) = ∫_{A_G(F)\G(F)} f(g) π_ν(g) dm(g)`. -/
theorem exists_wavePacketChi (hsq : L.IsSquareIntegrable (D.leviRep hL)) (χ : CentralCharOn d)
    (hχ : HasCentralChar (d.parInd D) d.AG fun a => ((χ.toHom a : Circle) : ℂ))
    (m : Measure d.GmodAG) [m.IsHaarMeasure] :
    ∃ μ : L.aMDual → ℝ, ContDiff ℝ ∞ μ ∧ (∀ ν, 0 ≤ μ ν) ∧
      (∀ ν, ∀ γ ∈ L.dualLattice, μ (ν + γ) = μ ν) ∧
      ∀ T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H,
        (∀ ν ∈ L.chiSlice, ContDiff ℝ ∞ fun x : ↥L.aMGDual => T (ν + x)) →
        (∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
          D.IsBiInvariantSectionOn L hL L.chiSlice K' T) →
        D.IsIntertwiningInvariantOn L hL L.chiSlice T →
        (∀ IW : d.IwasawaDatum, D.wavePacketChi L hL μ T ∈ d.HCSchwartzChi χ IW) ∧
        ∀ ν ∈ L.chiSlice, ∀ v ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)),
          ∀ w ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)),
          Integrable (fun q : d.GmodAG => D.wavePacketChi L hL μ T (Quotient.out q) *
            ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ (Quotient.out q) v⟫_ℂ) m ∧
          ∫ q : d.GmodAG, D.wavePacketChi L hL μ T (Quotient.out q) *
            ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ (Quotient.out q) v⟫_ℂ ∂m =
              ⟪w, D.twistConj L hL ν (T ν) v⟫_ℂ := by
  obtain ⟨μ, hμ, hμ0, hμL, h⟩ := D.exists_wavePacket L hL hsq
  obtain ⟨C, hC, hCP⟩ := exists_chiProj_wavePacket_eq (L := L) (hL := hL)
    (isAdmissible_parInd_of_isSquareIntegrable hsq) χ hχ
  obtain ⟨c, hc, hP⟩ := exists_integral_chiProj_mul_eq d χ m
  refine ⟨fun ν => c * C * μ ν, contDiff_const.mul hμ,
    fun ν => mul_nonneg (mul_nonneg hc.le hC.le) (hμ0 ν), fun ν γ hγ => by simp only [hμL ν γ hγ],
    fun T hT hK hinv => ?_⟩
  obtain ⟨T', hT', hK', hinv', heq⟩ := exists_extendSection hχ hT hK hinv
  obtain ⟨h1, h2⟩ := h T' hT' hK' hinv'
  obtain ⟨IW₀⟩ := nonempty_iwasawaDatum d
  have hf : D.wavePacketChi L hL (fun ν => c * C * μ ν) T =
      fun g => (c : ℂ) * chiProj d χ (D.wavePacket L hL μ T') g := funext fun g => by
    rw [wavePacketChi_const_mul, hCP μ hμ.continuous hμL T T' hT'.continuous hK' hinv' heq
      (integrable_chiProj d χ IW₀ (h1 IW₀)), Complex.ofReal_mul, mul_assoc]
  rw [hf]
  refine ⟨fun IW => const_mul_mem_HCSchwartzChi d χ (chiProj_mem_HCSchwartzChi d χ IW (h1 IW)) c,
    ?_⟩
  intro ν hν v hv w hw
  rw [localSmoothVectors_of_isUltrametricDist] at hv hw
  obtain ⟨h4, h5⟩ := h2 ν v hv w hw
  obtain ⟨h6, h7⟩ := hP _ (hasCentralChar_of_mem_chiSlice hχ hν) _ v w h4
  simp only [mul_assoc]
  refine ⟨h6.const_mul _, ?_⟩
  rw [integral_const_mul, ← h7, h5, heq ν hν]

end ParIndData

end GGPData

end GSpinGGP
