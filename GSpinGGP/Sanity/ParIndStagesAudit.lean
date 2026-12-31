/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndStages
import GSpinGGP.Foundations.GLIwasawa
import GSpinGGP.Foundations.ModularCharacter
import GSpinGGP.Foundations.UnitriangularHaar
import GSpinGGP.Sanity.GL2GoodK
import GSpinGGP.Sanity.GL2TorusLevi
import GSpinGGP.Sanity.Witnesses

/-!
# Sanity checks for induction in stages and conjugation invariance

Non-vacuity and concrete probes of `GSpinGGP.HarmonicAnalysis.UnitaryIndStages` and
`GSpinGGP.GGP.ParIndStages`:

1. **Strict flag refinement and conjugation on `gl2Data`** (`G = GL₁ × GSpin₃`):
   - `gl2Flag.FV` (length `1`, `⟨z₁⟩`) strictly refines `emptyFlag` (`gl2_borel_ne_top`).
   - Conjugating `gl2Flag.FV` by the Weyl element `gl2Weyl` produces a genuinely distinct flag
     (`gl2Flag_FV_conj_weyl_ne`), and `parInd_conj_of_K` connects `B` to `w B w⁻¹` with the same
     compact subgroup `gl2K`.
   - `parInd_stages`, `parInd_stages_of_isLevi`, and `parInd_stages_of_isLevi_canonical` (which
     takes the Iwasawa decomposition of the Levi from `leviSubgroupIwasawaDecomp`) instantiate on
     `gl2Data`, with `Q = G`.
2. **Proper intermediate parabolic `P < Q < G`**:
   - Parameter-free concrete `GL_3(F)` probe (`gl3_borel_lt_parabolic21`,
     `gl3_parabolic21_lt_top`, and `unitaryInd_stages` with `P = B_3 < Q = P_{2,1} < GL_3(F)`
     and `M = GL_2(F) × Fˣ`, using `GLIwasawa.lean`).
   - Concrete `GGPData` proper intermediate parabolic `P = P_{FW} × P_{FV} < Q = P_{FW} × GSpin(V)
     < G` on `gl2WData` (`dim W = 3`, `dim V = 4`), proving both strict inclusions
     (`gl2W_P_lt_Q_lt_top`). `parInd_stages` is then elaborated for an arbitrary `ParIndData`
     with these flags, taken as a hypothesis; no such datum is constructed here.
3. **Non-identity, strictly proper isometric intertwiner** in
   `parInd_directSummand_of_isometry_stages`: embedding the 1-dimensional trivial representation
   into the 2-dimensional trivial representation `EuclideanSpace ℂ (Fin 2)` on `gl2Data` gives a
   non-surjective isometric intertwiner `T` (`gl2_directSummand_proper_nonId`). Here `Q = G`, so
   the outer induction is trivial, and the conclusion does not say that the summand is proper.
4. **Arbitrary local fields (`[LocalField F]`)**: verifying that unimodularity of `LeviQuot`,
   `parInd_stages`, `parInd_stages_of_isLevi_canonical`, and `parInd_conj` elaborate uniformly over
   `[LocalField F]` without `[IsUltrametricDist F]` or `[PAdicField F]`.
-/

noncomputable section

open Module GSpinGGP MeasureTheory Matrix TauCeti
open scoped InnerProductSpace

namespace GSpinGGP.Sanity

section ConcreteGL2

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- Non-`abbrev` alias for `GGPData.gl2Data` so typeclass search on `G(F)` and `LeviQuot`
matches the general `GGPData` instances without unfolding the structure literal. -/
def gl2D : GGPData F := GGPData.gl2Data

local notation "𝔾" => (GGPData.gl2Data (F := F))

/-- `gl2Flag.FV` (the isotropic line `⟨z₁⟩`) refines the empty flag of `V`. -/
theorem gl2_refines_empty :
    (gl2Flag (F := F)).FV.Refines (emptyFlag (𝔾).QV) :=
  IsotropicFlag.Refines.of_len_zero _ rfl

/-- Helper: `specP gl2WeylV (𝐟 2) = -(𝐟 0)` does not lie in `gl2Flag.FV.top = span {z₁}`. -/
private theorem gl2WeylV_apply_f2_not_mem :
    specP (𝔾).QV (gl2WeylV (F := F)) ((GGPData.gl2Basis (F := F)) 2) ∉
      (𝔾).flag.top := by
  intro him
  have hspec : specP (𝔾).QV (gl2WeylV (F := F)) ((GGPData.gl2Basis (F := F)) 2) =
      -((GGPData.gl2Basis (F := F)) 0) := by
    change (specP (𝔾).QV (gl2WeylV (F := F)) : (𝔾).V →ₗ[F] (𝔾).V)
        ((GGPData.gl2Basis (F := F)) 2) = _
    rw [gl2WeylV, specP_gspinPair, mul_apply_eq_comp, quadReflection_apply,
      quadReflection_apply, GGPData.gl2_QV_eq, GGPData.gl2_QV_eq, GGPData.gl2_polar,
      GGPData.gl2_polar]
    simp
  rw [hspec] at him
  have hf0 : (GGPData.gl2Basis (F := F)) 0 ∈ (𝔾).flag.top := neg_mem_iff.1 him
  have hwt1 : flagWt (𝔾).flag 1 = (𝔾).flag.top := by
    simp only [flagWt, le_refl, ↓reduceIte]; rfl
  have hstd0 : (𝔾).stdBasis (Sum.inr 0) ∈ flagWt (𝔾).flag 1 := by
    rw [hwt1]
    simpa [GGPData.gl2Basis_eq] using hf0
  have hzero := (𝔾).isFlagSplitting_stdBasis.repr_eq_zero 1
    ((𝔾).stdBasis (Sum.inr 0)) hstd0 (Sum.inr 0) (by simp [GGPData.stdWt])
  rw [(𝔾).stdBasis.repr_self, Finsupp.single_eq_same] at hzero
  exact one_ne_zero hzero

private theorem gl2Basis_two_mem_flag :
    (GGPData.gl2Basis (F := F)) 2 ∈ (𝔾).flag.top := by
  rw [GGPData.gl2Basis_eq 2]
  refine Submodule.smul_mem _ _ ?_
  have hmem := (𝔾).isFlagSplitting_stdBasis.mem (Sum.inr (2 : Fin 3))
  have hwt : (𝔾).stdWt (Sum.inr (2 : Fin 3)) = 1 := by simp [GGPData.stdWt]
  rw [hwt] at hmem
  exact hmem

/-- The Borel parabolic `B` of `gl2Data` is strictly smaller than `Q = G`: `gl2Weyl ∉ B`. -/
theorem gl2_borel_ne_top :
    (𝔾).whittB (emptyFlag (𝔾).QW) (𝔾).flag ≠ ⊤ := by
  intro h
  have hw : gl2Weyl (F := F) ∈ (𝔾).whittB (emptyFlag (𝔾).QW) (𝔾).flag := by
    rw [h]; trivial
  have hstab : gl2WeylV (F := F) ∈ flagStab (𝔾).flag := by
    simpa [gl2Weyl, GGPData.snd_inr] using hw.2
  exact gl2WeylV_apply_f2_not_mem (flagStab_mapsTo hstab (Fin.last _) gl2Basis_two_mem_flag)

/-- Conjugating `gl2Flag.FV` by the Weyl element `gl2WeylV` produces a strictly different flag. -/
theorem gl2Flag_FV_conj_weyl_ne :
    (𝔾).flag.conj (gl2WeylV (F := F)) ≠ (𝔾).flag := by
  intro heq
  have htop : ((𝔾).flag.conj (gl2WeylV (F := F))).top = (𝔾).flag.top := by
    rw [heq]
  apply gl2WeylV_apply_f2_not_mem (F := F)
  rw [← htop, IsotropicFlag.conj_top]
  exact Submodule.mem_map_of_mem gl2Basis_two_mem_flag

/-- Concrete `ParIndData` on `gl2Data` for the standard Borel `B`, compact `gl2K`, and trivial
representation `1`. -/
def gl2TrivialParIndData : (gl2D (F := F)).ParIndData where
  FW := emptyFlag (gl2D (F := F)).QW
  FV := (gl2D (F := F)).flag
  K := GGPData.gl2K
  isCompact_K := (gl2D (F := F)).isCompact_latticeK _ _
  mul_eq := GGPData.gl2_iwasawa _ _
  σ := trivialRep _

/-- Concrete `ParIndData` on `gl2Data` for the opposite Borel `w B w⁻¹` with the same compact
subgroup `gl2K` and trivial representation `1`. -/
def gl2OppTrivialParIndData : (gl2D (F := F)).ParIndData where
  FW := (emptyFlag (gl2D (F := F)).QW).conj ((gl2D (F := F)).fst gl2Weyl)
  FV := (gl2D (F := F)).flag.conj ((gl2D (F := F)).snd gl2Weyl)
  K := GGPData.gl2K
  isCompact_K := (gl2D (F := F)).isCompact_latticeK _ _
  mul_eq := GGPData.gl2_iwasawa _ _
  σ := trivialRep _

/-- Concrete probes of `parInd_stages` and `parInd_conj_of_K` on `gl2Data`. -/
example :
    let D := gl2TrivialParIndData (F := F)
    let D' := gl2OppTrivialParIndData (F := F)
    let hW : D.FW.Refines (emptyFlag (gl2D (F := F)).QW) :=
      IsotropicFlag.Refines.of_len_zero _ rfl
    let hV : D.FV.Refines (emptyFlag (gl2D (F := F)).QV) :=
      IsotropicFlag.Refines.of_len_zero _ rfl
    let IM := (gl2D (F := F)).leviIwasawaDecomp D hW hV
    let σM : UnitaryRep ↥IM.P :=
      D.σ.comap ((gl2D (F := F)).parabolicInLeviProj hW hV)
        ((gl2D (F := F)).continuous_parabolicInLeviProj hW hV)
    ((gl2D (F := F)).parInd D).IsEquivalent
      ((gl2D (F := F)).parInd (D.coarsen hW hV (unitaryInd IM σM))) ∧
    ((gl2D (F := F)).parInd D).IsEquivalent ((gl2D (F := F)).parInd D') :=
  ⟨(gl2D (F := F)).parInd_stages (gl2TrivialParIndData (F := F))
      (IsotropicFlag.Refines.of_len_zero _ rfl) (IsotropicFlag.Refines.of_len_zero _ rfl),
    (gl2D (F := F)).parInd_conj_of_K (gl2TrivialParIndData (F := F))
      (gl2OppTrivialParIndData (F := F)) gl2Weyl rfl rfl
      ⟨LinearIsometryEquiv.refl ℂ ℂ, fun _ _ => rfl⟩⟩

/-- On a nondegenerate finite-dimensional quadratic space, the unipotent radical of the empty flag
is trivial. -/
private theorem flagUnip_emptyFlag_eq_bot {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} (hQ : IsNondeg Q) :
    flagUnip (emptyFlag Q) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  have hspec : specP Q u = 1 := by
    ext v
    have hdiff : specP Q u v - v ∈ (emptyFlag Q).top := hu.2.2.1 v fun z hz => by
      change z ∈ (⊥ : Submodule F V) at hz
      rw [(Submodule.mem_bot F).1 hz, map_zero, LinearMap.zero_apply]
    change specP Q u v - v ∈ (⊥ : Submodule F V) at hdiff
    exact sub_eq_zero.1 ((Submodule.mem_bot F).1 hdiff)
  have hker : u ∈ (specP Q).ker := hspec
  rw [ker_specP hQ] at hker
  obtain ⟨c, rfl⟩ := hker
  obtain ⟨n, hn⟩ := hu.2.2.2
  have hmap : (((scalarGSpin Q c : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1 =
      algebraMap F (CliffordAlgebra Q) ((c : F) - 1) := by
    rw [map_sub, map_one]; rfl
  rw [hmap, ← map_pow] at hn
  have hpow : ((c : F) - 1) ^ n = 0 :=
    (RingHom.injective (algebraMap F (CliffordAlgebra Q))) (by rw [hn, map_zero])
  have hc : c = 1 := Units.ext (sub_eq_zero.1 (eq_zero_of_pow_eq_zero hpow))
  rw [hc, map_one, Subgroup.mem_bot]

/-- `G` itself is a Levi subgroup of the full parabolic
`Q = G = whittB (emptyFlag _) (emptyFlag _)`. -/
theorem gl2_isLevi_top :
    (gl2D (F := F)).IsLevi (emptyFlag (gl2D (F := F)).QW) (emptyFlag (gl2D (F := F)).QV) ⊤ where
  isClosed := isClosed_univ
  le := fun _ _ => ⟨by rw [flagStab_eq_top_of_len_eq_zero _ rfl]; trivial,
    by rw [flagStab_eq_top_of_len_eq_zero _ rfl]; trivial⟩
  isComplement' := by
    have hU : (gl2D (F := F)).whittU (emptyFlag (gl2D (F := F)).QW)
        (emptyFlag (gl2D (F := F)).QV) = ⊥ := by
      rw [eq_bot_iff]
      rintro g ⟨hgW, hgV⟩
      change (gl2D (F := F)).fst g ∈ flagUnip (emptyFlag (gl2D (F := F)).QW) at hgW
      change (gl2D (F := F)).snd g ∈ flagUnip (emptyFlag (gl2D (F := F)).QV) at hgV
      rw [flagUnip_emptyFlag_eq_bot (gl2D (F := F)).nondeg, Subgroup.mem_bot] at hgW
      rw [flagUnip_emptyFlag_eq_bot (gl2D (F := F)).nondeg_QV, Subgroup.mem_bot] at hgV
      rw [Subgroup.mem_bot, ← (gl2D (F := F)).pair_fst_snd g, hgW, hgV]
      exact map_one (gl2D (F := F)).pair
    have h1 : (⊤ : Subgroup ↥(gl2D (F := F)).G).subgroupOf
        ((gl2D (F := F)).whittB (emptyFlag (gl2D (F := F)).QW)
          (emptyFlag (gl2D (F := F)).QV)) = ⊤ := by ext x; simp
    have h2 : ((gl2D (F := F)).whittU (emptyFlag (gl2D (F := F)).QW)
        (emptyFlag (gl2D (F := F)).QV)).subgroupOf
        ((gl2D (F := F)).whittB (emptyFlag (gl2D (F := F)).QW)
          (emptyFlag (gl2D (F := F)).QV)) = ⊥ := by rw [hU]; exact Subgroup.bot_subgroupOf _
    rw [h1, h2]
    exact Subgroup.isComplement'_top_bot

/-- Probe of `parInd_stages_of_isLevi_canonical` (the Levi-subgroup stages theorem with the
Iwasawa decomposition from `leviSubgroupIwasawaDecomp`) on `gl2Data`, with `L_Q = ⊤`, `Q = G`. -/
example :
    let D := gl2TrivialParIndData (F := F)
    let hW : D.FW.Refines (emptyFlag (gl2D (F := F)).QW) :=
      IsotropicFlag.Refines.of_len_zero _ rfl
    let hV : D.FV.Refines (emptyFlag (gl2D (F := F)).QV) :=
      IsotropicFlag.Refines.of_len_zero _ rfl
    let hL := gl2_isLevi_top (F := F)
    let : LocallyCompactSpace ↥(⊤ : Subgroup ↥(gl2D (F := F)).G) :=
      hL.isClosed.locallyCompactSpace
    let : SecondCountableTopology ↥(⊤ : Subgroup ↥(gl2D (F := F)).G) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let : (Measure.haar : Measure ↥(⊤ : Subgroup ↥(gl2D (F := F)).G)).IsMulRightInvariant :=
      (gl2D (F := F)).isMulRightInvariant_haar_of_leviQuotEquiv hL.isClosed
        hL.leviQuotContinuousMulEquiv
    let IL := (gl2D (F := F)).leviSubgroupIwasawaDecomp D hW hV hL.leviQuotContinuousMulEquiv
    let hIL := (gl2D (F := F)).leviSubgroupIwasawaDecomp_P D hW hV hL.le
      hL.leviQuotContinuousMulEquiv (fun _ => rfl)
    ((gl2D (F := F)).parInd D).IsEquivalent
      ((gl2D (F := F)).parInd (D.coarsen hW hV
        ((unitaryInd IL (D.σ.comap ((gl2D (F := F)).parabolicInLeviSubgroupProj D IL hIL)
          ((gl2D (F := F)).continuous_parabolicInLeviSubgroupProj D IL hIL))).comapCME
            hL.leviQuotContinuousMulEquiv.symm))) :=
  (gl2D (F := F)).parInd_stages_of_isLevi_canonical (gl2TrivialParIndData (F := F))
    (IsotropicFlag.Refines.of_len_zero _ rfl) (IsotropicFlag.Refines.of_len_zero _ rfl)
    gl2_isLevi_top

/-! ## Non-identity, strictly proper isometric intertwiner for direct-summand stages -/

/-- The 2-dimensional trivial unitary representation on `EuclideanSpace ℂ (Fin 2)`. -/
def trivialRep2 (G : Type) [Group G] [TopologicalSpace G] : UnitaryRep G :=
  .ofMonoidHom (EuclideanSpace ℂ (Fin 2)) 1 (fun _ => one_mem _) fun _ => continuous_const

/-- Isometric embedding `z ↦ (z, 0)` of `ℂ` into `EuclideanSpace ℂ (Fin 2)` (strictly proper). -/
def inlVec2 : ℂ →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toLinearMap :=
    { toFun := fun z => WithLp.toLp 2 ![z, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  norm_map' z := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]

/-- `ParIndData` on `gl2Data` with the 2-dimensional trivial representation `trivialRep2`. -/
def gl2Trivial2ParIndData : (gl2D (F := F)).ParIndData :=
  { gl2TrivialParIndData (F := F) with σ := trivialRep2 _ }

/-- Helper: inducing `inlVec2 : ℂ → ℂ²` from `1` to `1 ⊕ 1` (pulled back along any continuous
homomorphism `φ`) produces a non-surjective isometry between the two `unitaryInd` spaces. -/
private theorem gl2_inlVec2_not_surj {G H : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [(Measure.haar : Measure G).IsMulRightInvariant]
    [Group H] [TopologicalSpace H]
    (IM : IwasawaDecomp G) (φ : ↥IM.P →* H) (hφ : Continuous φ) :
    ¬ Function.Surjective
        (UnitaryInd.mapIsometry
          (σ := trivialRep ↥IM.P) (τ := (trivialRep2 H).comap φ hφ)
          IM inlVec2 fun _ _ => rfl) := by
  intro hsurj
  set σ₁ : UnitaryRep ↥IM.P := trivialRep ↥IM.P
  set σ₂ : UnitaryRep ↥IM.P := (trivialRep2 H).comap φ hφ
  set T := UnitaryInd.mapIsometry (σ := σ₁) (τ := σ₂) IM inlVec2 fun _ _ => rfl
  let e2 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hfmem : (fun m : G => ((Real.sqrt (IM.rho m) : ℝ) : ℂ) • e2) ∈
      UnitaryInd.contSpace IM σ₂ :=
    ⟨fun p m => by
      change ((Real.sqrt (IM.rho ((p : G) * m)) : ℝ) : ℂ) • e2 =
        ((Real.sqrt (IM.delta p) : ℝ) : ℂ) • ((Real.sqrt (IM.rho m) : ℝ) : ℂ) • e2
      rw [IM.rho_mul_left, Real.sqrt_mul (IM.delta_pos p).le, Complex.ofReal_mul, smul_smul],
     (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp IM.continuous_rho)).smul
       continuous_const⟩
  let f₂ : UnitaryInd.Pre IM σ₂ := UnitaryInd.mkPre IM σ₂ _ hfmem
  let v₂ : (unitaryInd IM σ₂).H := (f₂ : UnitaryInd.Hil IM σ₂)
  have hf₂_norm : 0 < ‖v₂‖ ^ 2 := by
    change 0 < ‖(f₂ : UnitaryInd.Hil IM σ₂)‖ ^ 2
    rw [UniformSpace.Completion.norm_coe, UnitaryInd.norm_sq_eq]
    have hconst : ∀ k : ↥IM.K, ‖UnitaryInd.toFun IM σ₂ f₂ k‖ ^ 2 = 1 := fun k => by
      change ‖((Real.sqrt (IM.rho k) : ℝ) : ℂ) • e2‖ ^ 2 = 1
      rw [IM.rho_eq_one_of_mem k.property, Real.sqrt_one, Complex.ofReal_one, one_smul,
        EuclideanSpace.norm_eq]
      simp [e2, Fin.sum_univ_two]
    simp_rw [hconst, integral_const, smul_eq_mul, mul_one, Measure.real]
    exact IM.haar_K_toReal_pos
  have horth_f₂ : ∀ v : (unitaryInd IM σ₁).H, ⟪T v, v₂⟫_ℂ = 0 := by
    intro v
    induction v using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (T.continuous.inner continuous_const) continuous_const
    | ih u =>
      change ⟪UnitaryInd.extendPreIsom _ (u : UnitaryInd.Hil IM σ₁),
        (f₂ : UnitaryInd.Hil IM σ₂)⟫_ℂ = 0
      rw [UnitaryInd.extendPreIsom_coe, UniformSpace.Completion.inner_coe,
        UnitaryInd.inner_def, UnitaryInd.preInner]
      have hzero : ∀ k : ↥IM.K,
          ⟪inlVec2 (UnitaryInd.toFun IM σ₁ u k), UnitaryInd.toFun IM σ₂ f₂ k⟫_ℂ = 0 :=
        fun k => by
        let z : ℂ := UnitaryInd.toFun IM σ₁ u k
        change ⟪(WithLp.toLp 2 ![z, 0] : EuclideanSpace ℂ (Fin 2)),
          ((Real.sqrt (IM.rho k) : ℝ) : ℂ) • e2⟫_ℂ = 0
        rw [inner_smul_right, PiLp.inner_apply]
        simp [e2, Fin.sum_univ_two]
      exact (integral_congr_ae (.of_forall hzero)).trans (integral_zero ↥IM.K ℂ)
  obtain ⟨v, hv⟩ := hsurj v₂
  have h0 : ⟪v₂, v₂⟫_ℂ = 0 := hv ▸ horth_f₂ v
  rw [inner_self_eq_norm_sq_to_K] at h0
  have h0R : ‖v₂‖ = 0 := by simpa using h0
  rw [h0R] at hf₂_norm
  norm_num at hf₂_norm

/-- Probe of `parInd_directSummand_of_isometry_stages` with a **non-identity** isometric
intertwiner `T` (embedding `i_B^G(1)` into `i_B^G(1 ⊕ 1)` via `inlVec2`), also proving
`¬ Function.Surjective T` (so `range T ≠ ⊤`). Here `Q = G`, so the outer induction is
trivial. -/
theorem gl2_directSummand_proper_nonId :
    let D₂ := gl2Trivial2ParIndData (F := F)
    let hW : D₂.FW.Refines (emptyFlag (gl2D (F := F)).QW) :=
      IsotropicFlag.Refines.of_len_zero _ rfl
    let hV : D₂.FV.Refines (emptyFlag (gl2D (F := F)).QV) :=
      IsotropicFlag.Refines.of_len_zero _ rfl
    let IM := (gl2D (F := F)).leviIwasawaDecomp D₂ hW hV
    let σM₁ : UnitaryRep ↥IM.P := trivialRep ↥IM.P
    let σM₂ : UnitaryRep ↥IM.P :=
      D₂.σ.comap ((gl2D (F := F)).parabolicInLeviProj hW hV)
        ((gl2D (F := F)).continuous_parabolicInLeviProj hW hV)
    let DQ := D₂.coarsen hW hV (unitaryInd IM σM₁)
    ∃ (T : (unitaryInd IM σM₁).H →ₗᵢ[ℂ] (unitaryInd IM σM₂).H),
      ¬ Function.Surjective T ∧
      ∃ (S : ((gl2D (F := F)).parInd DQ).H →ₗᵢ[ℂ] ((gl2D (F := F)).parInd D₂).H),
        (∀ g v, S (((gl2D (F := F)).parInd DQ).ρ g v) = ((gl2D (F := F)).parInd D₂).ρ g (S v)) ∧
        ∃ (W : Submodule ℂ ((gl2D (F := F)).parInd D₂).H)
          (hWc : IsClosed (W : Set ((gl2D (F := F)).parInd D₂).H))
          (hWi : ∀ g, ∀ v ∈ W, ((gl2D (F := F)).parInd D₂).ρ g v ∈ W),
          ((gl2D (F := F)).parInd DQ).IsEquivalent (((gl2D (F := F)).parInd D₂).subrep W hWc hWi) ∧
          IsCompl W Wᗮ ∧
          (∀ g, ∀ v ∈ Wᗮ, ((gl2D (F := F)).parInd D₂).ρ g v ∈ Wᗮ) ∧
          ∃ L : ((gl2D (F := F)).parInd D₂).H →L[ℂ] ((gl2D (F := F)).parInd DQ).H,
            (∀ v, L (S v) = v) ∧
            (∀ g v,
              L (((gl2D (F := F)).parInd D₂).ρ g v) = ((gl2D (F := F)).parInd DQ).ρ g (L v)) := by
  intro D₂ hW hV IM σM₁ σM₂ DQ
  let T : (unitaryInd IM σM₁).H →ₗᵢ[ℂ] (unitaryInd IM σM₂).H :=
    UnitaryInd.mapIsometry (σ := σM₁) (τ := σM₂) IM inlVec2 fun _ _ => rfl
  have hT : ∀ m v, T ((unitaryInd IM σM₁).ρ m v) = (unitaryInd IM σM₂).ρ m (T v) :=
    UnitaryInd.mapIsometry_intertwines (σ := σM₁) (τ := σM₂) IM inlVec2 fun _ _ => rfl
  exact ⟨T,
    gl2_inlVec2_not_surj IM ((gl2D (F := F)).parabolicInLeviProj hW hV)
      ((gl2D (F := F)).continuous_parabolicInLeviProj hW hV),
    (gl2D (F := F)).parInd_directSummand_of_isometry_stages D₂ hW hV IM rfl DQ rfl rfl T hT⟩

end ConcreteGL2

/-! ## Proper intermediate parabolic `P < Q < G` on `GL_3(F)` (concrete, parameter-free) -/

section ProperIntermediateGL3

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

/-- Ranking `![0, 0, 1]` on `Fin 3` defining the `(2, 1)`-parabolic of `GL_3(F)`. -/
def gl3Rank21 : Fin 3 → Fin 2 := ![0, 0, 1]

/-- The `(2, 1)`-parabolic subgroup `Q = {g ∈ GL_3(F) | g 2 0 = 0, g 2 1 = 0}`. -/
abbrev gl3Parabolic21 (F : Type) [NontriviallyNormedField F] : Subgroup (GL (Fin 3) F) :=
  blockTriangularGroup F gl3Rank21

omit [LocalField F] [IsUltrametricDist F] in
private theorem continuous_gl_entry {n : ℕ} (i j : Fin n) :
    Continuous (fun g : GL (Fin n) F => (g : Matrix (Fin n) (Fin n) F) i j) := by
  have hval : Continuous (fun g : GL (Fin n) F => (g : Matrix (Fin n) (Fin n) F)) :=
    Units.continuous_val
  exact (continuous_apply j).comp ((continuous_apply i).comp hval)

omit [LocalField F] [IsUltrametricDist F] in
theorem gl3_borel_le_parabolic21 :
    upperTriangularGroup (Fin 3) F ≤ gl3Parabolic21 F :=
  upperTriangularGroup_le_blockTriangularGroup fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [gl3Rank21]

omit [LocalField F] [IsUltrametricDist F] in
theorem isClosed_upperTriangularGroup_gl3 :
    IsClosed (upperTriangularGroup (Fin 3) F : Set (GL (Fin 3) F)) := by
  have heq : (upperTriangularGroup (Fin 3) F : Set (GL (Fin 3) F)) =
      ⋂ (p : {p : Fin 3 × Fin 3 // p.2 < p.1}),
        {g : GL (Fin 3) F | (g : Matrix (Fin 3) (Fin 3) F) p.val.1 p.val.2 = 0} := by
    ext g
    simp [upperTriangularGroup, blockTriangularGroup, Matrix.BlockTriangular]
  rw [heq]
  exact isClosed_iInter fun p =>
    isClosed_eq (continuous_gl_entry p.val.1 p.val.2) continuous_const

omit [LocalField F] [IsUltrametricDist F] in
theorem isClosed_gl3Parabolic21 :
    IsClosed (gl3Parabolic21 F : Set (GL (Fin 3) F)) := by
  have heq : (gl3Parabolic21 F : Set (GL (Fin 3) F)) =
      ⋂ (p : {p : Fin 3 × Fin 3 // gl3Rank21 p.2 < gl3Rank21 p.1}),
        {g : GL (Fin 3) F | (g : Matrix (Fin 3) (Fin 3) F) p.val.1 p.val.2 = 0} := by
    ext g
    simp [gl3Parabolic21, blockTriangularGroup, Matrix.BlockTriangular]
  rw [heq]
  exact isClosed_iInter fun p =>
    isClosed_eq (continuous_gl_entry p.val.1 p.val.2) continuous_const

omit [LocalField F] [IsUltrametricDist F] in
/-- The Borel `B_3` is strictly smaller than the `(2, 1)`-parabolic `Q`: swapping coordinates `0`
and `1` lies in `Q \ B_3`. -/
theorem gl3_borel_lt_parabolic21 :
    upperTriangularGroup (Fin 3) F < gl3Parabolic21 F := by
  refine lt_of_le_of_ne gl3_borel_le_parabolic21 fun h => ?_
  let s01 : GL (Fin 3) F := permutationGL (Equiv.swap (0 : Fin 3) 1)
  have hsQ : s01 ∈ gl3Parabolic21 F := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [gl3Rank21, s01, permutationGL, Equiv.swap_apply_def]
  have hsB : s01 ∈ upperTriangularGroup (Fin 3) F := h ▸ hsQ
  have h0 : (s01 : Matrix (Fin 3) (Fin 3) F) 1 0 = 0 := hsB (show (0 : Fin 3) < 1 by decide)
  simp [s01, permutationGL] at h0

omit [LocalField F] [IsUltrametricDist F] in
/-- The `(2, 1)`-parabolic `Q` is strictly smaller than `GL_3(F)`: swapping coordinates `1` and `2`
does not lie in `Q`. -/
theorem gl3_parabolic21_lt_top :
    gl3Parabolic21 F < ⊤ := by
  refine lt_of_le_of_ne le_top fun h => ?_
  let s12 : GL (Fin 3) F := permutationGL (Equiv.swap (1 : Fin 3) 2)
  have hsQ : s12 ∈ gl3Parabolic21 F := by rw [h]; trivial
  have h0 : (s12 : Matrix (Fin 3) (Fin 3) F) 2 1 = 0 :=
    hsQ (show gl3Rank21 1 < gl3Rank21 2 by decide)
  simp [s12, permutationGL] at h0

/-- The concrete Iwasawa decomposition `GL_3(F) = B_3(F) · GL_3(𝒪)` from `GLIwasawa.lean`. -/
def gl3IwasawaDecomp : IwasawaDecomp (GL (Fin 3) F) where
  P := upperTriangularGroup (Fin 3) F
  K := integralGL F 3
  isClosed_P := isClosed_upperTriangularGroup_gl3
  isCompact_K := isCompact_integralGL F 3
  mul_eq := exists_eq_mul_mem_integralGL

/-- Top-left `2 × 2` block of a `3 × 3` matrix. -/
private def topLeft2 (A : Matrix (Fin 3) (Fin 3) F) : Matrix (Fin 2) (Fin 2) F :=
  fun i j => A i.castSucc j.castSucc

/-- Block-diagonal `3 × 3` matrix for `GL_2(F) × Fˣ`. -/
private def gl3BlockMat (p : GL (Fin 2) F × Fˣ) : Matrix (Fin 3) (Fin 3) F := fun i j =>
  if hi : i.val < 2 then
    if hj : j.val < 2 then (p.1 : Matrix (Fin 2) (Fin 2) F) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
  else if j.val = 2 then (p.2 : F) else 0

omit [LocalField F] [IsUltrametricDist F] in
/-- Block-diagonal embedding `GL_2(F) × Fˣ →* GL_3(F)` landing in `gl3Parabolic21`. -/
private def gl3LeviSection : (GL (Fin 2) F × Fˣ) →* ↥(gl3Parabolic21 F) := by
  have hmul : ∀ a b : GL (Fin 2) F × Fˣ, gl3BlockMat (a * b) = gl3BlockMat a * gl3BlockMat b := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gl3BlockMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have hone : gl3BlockMat (1 : GL (Fin 2) F × Fˣ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gl3BlockMat]
  exact
    { toFun := fun p =>
        ⟨⟨gl3BlockMat p, gl3BlockMat p⁻¹, by rw [← hmul, mul_inv_cancel, hone],
          by rw [← hmul, inv_mul_cancel, hone]⟩, by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp_all [gl3Rank21, gl3BlockMat]⟩
      map_one' := Subtype.ext (Units.ext hone)
      map_mul' := fun a b => Subtype.ext (Units.ext (hmul a b)) }

omit [LocalField F] [IsUltrametricDist F] in
/-- Levi quotient projection `gl3Parabolic21 →* GL_2(F) × Fˣ`. -/
private def gl3LeviProj : ↥(gl3Parabolic21 F) →* (GL (Fin 2) F × Fˣ) := by
  have hmul2 : ∀ a b : ↥(gl3Parabolic21 F),
      topLeft2 ((a * b : ↥(gl3Parabolic21 F)).val : Matrix (Fin 3) (Fin 3) F) =
        topLeft2 (a.val : Matrix (Fin 3) (Fin 3) F) *
          topLeft2 (b.val : Matrix (Fin 3) (Fin 3) F) := by
    intro a b
    ext i j
    have ha0 : (b.val : Matrix (Fin 3) (Fin 3) F) 2 j.castSucc = 0 := by
      fin_cases j
      · exact b.property (show gl3Rank21 0 < gl3Rank21 2 by decide)
      · exact b.property (show gl3Rank21 1 < gl3Rank21 2 by decide)
    simp [topLeft2, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, ha0]
  have hmul3 : ∀ a b : ↥(gl3Parabolic21 F),
      ((a * b : ↥(gl3Parabolic21 F)).val : Matrix (Fin 3) (Fin 3) F) 2 2 =
        (a.val : Matrix (Fin 3) (Fin 3) F) 2 2 * (b.val : Matrix (Fin 3) (Fin 3) F) 2 2 := by
    intro a b
    have h0 : (a.val : Matrix (Fin 3) (Fin 3) F) 2 0 = 0 :=
      a.property (show gl3Rank21 0 < gl3Rank21 2 by decide)
    have h1 : (a.val : Matrix (Fin 3) (Fin 3) F) 2 1 = 0 :=
      a.property (show gl3Rank21 1 < gl3Rank21 2 by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_three, h0, h1]
  have hone2 : topLeft2 ((1 : ↥(gl3Parabolic21 F)).val : Matrix (Fin 3) (Fin 3) F) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [topLeft2]
  exact
    { toFun := fun g =>
        (⟨topLeft2 g.val, topLeft2 g⁻¹.val, by rw [← hmul2, mul_inv_cancel, hone2],
            by rw [← hmul2, inv_mul_cancel, hone2]⟩,
         ⟨(g.val : Matrix (Fin 3) (Fin 3) F) 2 2, (g⁻¹.val : Matrix (Fin 3) (Fin 3) F) 2 2,
            by rw [← hmul3, mul_inv_cancel]; simp,
            by rw [← hmul3, inv_mul_cancel]; simp⟩)
      map_one' := Prod.ext (Units.ext hone2) (Units.ext (by simp))
      map_mul' := fun a b => Prod.ext (Units.ext (hmul2 a b)) (Units.ext (hmul3 a b)) }

omit [LocalField F] [IsUltrametricDist F] in
private theorem continuous_gl3BlockMat :
    Continuous (gl3BlockMat (F := F)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [gl3BlockMat]
  · exact (continuous_gl_entry 0 0).comp continuous_fst
  · exact (continuous_gl_entry 0 1).comp continuous_fst
  · exact continuous_const
  · exact (continuous_gl_entry 1 0).comp continuous_fst
  · exact (continuous_gl_entry 1 1).comp continuous_fst
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact Units.continuous_val.comp continuous_snd

omit [LocalField F] [IsUltrametricDist F] in
private theorem continuous_gl3LeviSection :
    Continuous (gl3LeviSection (F := F)) := by
  refine Continuous.subtype_mk ?_ _
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_gl3BlockMat
  · exact continuous_gl3BlockMat.comp continuous_inv

omit [LocalField F] [IsUltrametricDist F] in
private theorem continuous_gl3LeviProj :
    Continuous (gl3LeviProj (F := F)) := by
  refine Continuous.prodMk ?_ ?_
  · refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact continuous_pi fun i => continuous_pi fun j =>
        (continuous_gl_entry i.castSucc j.castSucc).comp continuous_subtypeVal
    · exact continuous_pi fun i => continuous_pi fun j =>
        (continuous_gl_entry i.castSucc j.castSucc).comp
          (continuous_subtypeVal.comp continuous_inv)
  · exact Units.continuous_iff.2
      ⟨(continuous_gl_entry 2 2).comp continuous_subtypeVal,
       (continuous_gl_entry 2 2).comp (continuous_subtypeVal.comp continuous_inv)⟩

/-- **Parameter-free concrete `unitaryInd_stages` with a strictly intermediate parabolic
`B_3 < P_{2,1} < GL_3(F)`** (both `δ_{P/U_Q}` and `δ_Q` nontrivial). -/
example [MeasurableSpace (GL (Fin 3) F)] [BorelSpace (GL (Fin 3) F)]
    [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] :
    let I := gl3IwasawaDecomp (F := F)
    let Q := gl3Parabolic21 F
    let π := gl3LeviProj (F := F)
    let U : Subgroup (GL (Fin 3) F) := π.ker.map Q.subtype
    have hQc : IsClosed (Q : Set (GL (Fin 3) F)) := isClosed_gl3Parabolic21
    have hPQ : I.P ≤ Q := gl3_borel_le_parabolic21
    have hπ : IsOpenQuotientMap π := by
      have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
      have : LocallyCompactSpace ↥Q := hQc.locallyCompactSpace
      have : SigmaCompactSpace (GL (Fin 2) F × Fˣ) :=
        sigmaCompactSpace_of_locallyCompact_secondCountable
      exact isOpenQuotientMap_of_section π (gl3LeviSection (F := F)) continuous_gl3LeviSection
        (fun p => by
          refine Prod.ext (Units.ext ?_) (Units.ext ?_)
          · ext i j; fin_cases i <;> fin_cases j <;>
              simp [π, gl3LeviProj, gl3LeviSection, gl3BlockMat, topLeft2]
          · simp [π, gl3LeviProj, gl3LeviSection, gl3BlockMat])
        (isClosed_singleton.preimage continuous_gl3LeviProj)
    have hUP : U ≤ I.P := by
      rintro g ⟨q, hq, rfl⟩ i j hij
      have h1 : topLeft2 (q.val : Matrix (Fin 3) (Fin 3) F) = 1 :=
        congrArg (fun p : GL (Fin 2) F × Fˣ => (p.1 : Matrix (Fin 2) (Fin 2) F)) hq
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact congrFun (congrFun h1 1) 0
      · exact q.property (show gl3Rank21 0 < gl3Rank21 2 by decide)
      · exact q.property (show gl3Rank21 1 < gl3Rank21 2 by decide)
    have hker : ∀ q : ↥Q, π q = 1 ↔ (q : GL (Fin 3) F) ∈ U := fun q =>
      ⟨fun h => ⟨q, h, rfl⟩, fun ⟨q', hq', heq⟩ => by rw [← Subtype.ext heq]; exact hq'⟩
    have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    have : (Measure.haar : Measure (GL (Fin 3) F)).IsMulRightInvariant :=
      Measure.isMulRightInvariant_haar_GL
    have : (Measure.haar : Measure (GL (Fin 2) F × Fˣ)).IsMulRightInvariant :=
      Measure.isMulRightInvariant_of_modularCharacter_eq_one Measure.haar fun p => by
        simp [Measure.modularCharacter_prod, Measure.modularCharacter_GL_eq_one,
          Measure.modularCharacter_eq_one_of_isMulRightInvariant (Measure.haar : Measure Fˣ)]
    let IM := I.quotientDecomp hQc hPQ hUP hπ hker
    let σ : UnitaryRep ↥IM.P := trivialRep _
    let πP : ↥I.P →* ↥IM.P :=
      (π.comp (Subgroup.inclusion hPQ)).codRestrict _ fun x =>
        ⟨⟨x, hPQ x.property⟩, x.property, rfl⟩
    have hπPc : Continuous πP :=
      (hπ.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
    (unitaryInd I (σ.comap πP hπPc)).IsEquivalent
      (unitaryInd (I.of_le hQc hPQ) ((unitaryInd IM σ).comap π hπ.continuous)) := by
  intro I Q π U hQc hPQ hπ hUP hker _ _ _ IM σ πP hπPc
  have hUc : IsClosed (U : Set (GL (Fin 3) F)) :=
    hQc.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_singleton.preimage continuous_gl3LeviProj)
  exact unitaryInd_stages I hQc hUc hPQ hUP hπ hker σ

end ProperIntermediateGL3

/-! ## Concrete `GGPData` with a proper intermediate parabolic `P < Q < G` -/

section ProperIntermediateGGP

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-- Concrete `GGPData` with `W = F³` (`splitOddForm 1 1`, `GSpin(W) ≅ GL₂`) and `V = W ⊕ F`
(`dim V = 4`), so both `W` and `V` admit proper isotropic flags. -/
def gl2WData : GGPData F where
  m := 2 * 1 + 1
  QW := splitOddForm 1 (1 : F)
  nondeg := isNondeg_splitOddForm 1 one_ne_zero
  r := 0
  ν := 1

private def gl2WIdx (i : Fin 3) : Fin (gl2WData (F := F)).m := i

private theorem gl2WIdx_eq_iff (i j : Fin 3) :
    gl2WIdx (F := F) i = gl2WIdx j ↔ i = j :=
  ⟨fun h => Fin.ext (congrArg Fin.val h), congrArg _⟩

private def gl2WVec (i : Fin 3) : Fin (gl2WData (F := F)).m → F :=
  Pi.single (gl2WIdx i) (1 : F)

private theorem gl2WVec_apply (i j : Fin 3) :
    gl2WVec (F := F) i (gl2WIdx j) = if j = i then 1 else 0 := by
  simp [gl2WVec, Pi.single_apply, gl2WIdx_eq_iff]

private theorem gl2W_QW_apply (x : Fin (gl2WData (F := F)).m → F) :
    (gl2WData (F := F)).QW x =
      2 * (x (gl2WIdx 0) * x (gl2WIdx 2)) + x (gl2WIdx 1) ^ 2 := by
  have h := LeviAux.splitOddForm_apply 1 (1 : F) x
  rw [one_mul] at h
  change splitOddForm 1 (1 : F) x = _
  rw [h]
  change ∑ i : Fin 3, x (gl2WIdx i) * x (gl2WIdx i.rev) = _
  rw [Fin.sum_univ_three]
  change x (gl2WIdx 0) * x (gl2WIdx 2) + x (gl2WIdx 1) * x (gl2WIdx 1) +
      x (gl2WIdx 2) * x (gl2WIdx 0) = _
  ring

private theorem gl2W_QW_e2 : (gl2WData (F := F)).QW (gl2WVec 2) = 0 := by
  rw [gl2W_QW_apply]; simp [gl2WVec_apply]

private theorem gl2W_QW_e0_sub_e2 :
    (gl2WData (F := F)).QW (gl2WVec 0 - gl2WVec 2) = -2 := by
  rw [gl2W_QW_apply]; simp [Pi.sub_apply, gl2WVec_apply]

private theorem gl2W_QW_e1 : (gl2WData (F := F)).QW (gl2WVec 1) = 1 := by
  rw [gl2W_QW_apply]; simp [gl2WVec_apply]

/-- Length-1 isotropic flag `0 ⊂ span {e₂}` in `gl2WData.W`. -/
def gl2WFlagW : IsotropicFlag (gl2WData (F := F)).QW where
  len := 1
  sub := ![⊥, Submodule.span F {gl2WVec (F := F) 2}]
  sub_zero := rfl
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    change (⊥ : Submodule F (Fin (gl2WData (F := F)).m → F)) <
      Submodule.span F {gl2WVec (F := F) 2}
    rw [bot_lt_iff_ne_bot]
    intro h
    rw [Submodule.span_singleton_eq_bot] at h
    have := congrFun h (gl2WIdx 2)
    simp [gl2WVec_apply] at this
  isotropic := by
    intro i
    fin_cases i
    · intro x hx; rw [(Submodule.mem_bot F).1 hx, map_zero]
    · intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [QuadraticMap.map_smul, gl2W_QW_e2, smul_zero]

/-- Length-1 isotropic flag `0 ⊂ span {(e₂, 0)}` in `gl2WData.V`. -/
def gl2WFlagV : IsotropicFlag (gl2WData (F := F)).QV where
  len := 1
  sub := ![⊥, Submodule.span F {((gl2WVec (F := F) 2, 0) : (gl2WData (F := F)).V)}]
  sub_zero := rfl
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    change (⊥ : Submodule F (gl2WData (F := F)).V) <
      Submodule.span F {((gl2WVec (F := F) 2, 0) : (gl2WData (F := F)).V)}
    rw [bot_lt_iff_ne_bot]
    intro h
    rw [Submodule.span_singleton_eq_bot] at h
    have := congrFun (congrArg Prod.fst h) (gl2WIdx 2)
    simp [gl2WVec_apply] at this
  isotropic := by
    intro i
    fin_cases i
    · intro x hx; rw [(Submodule.mem_bot F).1 hx, map_zero]
    · intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [QuadraticMap.map_smul]
      have h0 : (gl2WData (F := F)).QV (gl2WVec 2, 0) = 0 := by
        rw [GGPData.QV, QuadraticMap.prod_apply, gl2W_QW_e2, map_zero, add_zero]
      rw [h0, smul_zero]

private theorem gl2W_polar (x y : Fin (gl2WData (F := F)).m → F) :
    QuadraticMap.polar (gl2WData (F := F)).QW x y =
      2 * (x (gl2WIdx 0) * y (gl2WIdx 2) + x (gl2WIdx 2) * y (gl2WIdx 0) +
        x (gl2WIdx 1) * y (gl2WIdx 1)) := by
  simp only [QuadraticMap.polar, gl2W_QW_apply, Pi.add_apply]
  ring

/-- Weyl element in `GSpin(gl2WData.W)` moving `e₂` out of `span {e₂}`. -/
private def gl2WeylW : GSpin (gl2WData (F := F)).QW :=
  gspinPair (gl2WData (F := F)).QW (u := gl2WVec 0 - gl2WVec 2) (w := gl2WVec 1)
    (by rw [gl2W_QW_e0_sub_e2]; exact neg_ne_zero.2 two_ne_zero)
    (by rw [gl2W_QW_e1]; exact one_ne_zero)

private theorem gl2WeylW_not_mem_flagStab :
    gl2WeylW (F := F) ∉ flagStab (gl2WFlagW (F := F)) := by
  intro hstab
  have him := flagStab_mapsTo hstab (1 : Fin 2)
    (Submodule.subset_span (Set.mem_singleton (gl2WVec (F := F) 2)))
  have hspec : specP (gl2WData (F := F)).QW (gl2WeylW (F := F)) (gl2WVec 2) =
      gl2WVec (F := F) 0 := by
    change (specP (gl2WData (F := F)).QW (gl2WeylW (F := F))).toLinearMap _ = _
    rw [gl2WeylW, specP_gspinPair, mul_apply_eq_comp, quadReflection_apply, quadReflection_apply,
      gl2W_QW_e1, gl2W_QW_e0_sub_e2, gl2W_polar]
    have hzero : 2 * (gl2WVec (F := F) 1 (gl2WIdx 0) * gl2WVec (F := F) 2 (gl2WIdx 2) +
        gl2WVec (F := F) 1 (gl2WIdx 2) * gl2WVec (F := F) 2 (gl2WIdx 0) +
        gl2WVec (F := F) 1 (gl2WIdx 1) * gl2WVec (F := F) 2 (gl2WIdx 1)) = 0 := by
      simp [gl2WVec_apply]
    rw [hzero, zero_smul, smul_zero, sub_zero, gl2W_polar]
    funext i
    have hpt : ∀ k : Fin 3,
        (gl2WVec (F := F) 2 -
          (-2 : F)⁻¹ • (2 * ((gl2WVec (F := F) 0 - gl2WVec (F := F) 2) (gl2WIdx 0) *
              gl2WVec (F := F) 2 (gl2WIdx 2) +
            (gl2WVec (F := F) 0 - gl2WVec (F := F) 2) (gl2WIdx 2) *
              gl2WVec (F := F) 2 (gl2WIdx 0) +
            (gl2WVec (F := F) 0 - gl2WVec (F := F) 2) (gl2WIdx 1) *
              gl2WVec (F := F) 2 (gl2WIdx 1))) •
            (gl2WVec (F := F) 0 - gl2WVec (F := F) 2)) (gl2WIdx k) =
          (gl2WVec (F := F) 0) (gl2WIdx k) := fun k => by
      fin_cases k <;> simp [Pi.sub_apply, gl2WVec_apply]
    exact hpt i
  rw [hspec] at him
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 him
  have h0 := congrFun hc (gl2WIdx 0)
  simp [Pi.smul_apply, gl2WVec_apply] at h0

/-- Weyl element in `GSpin(gl2WData.V)` moving `(e₂, 0)` out of `span {(e₂, 0)}`. -/
private def gl2WeylV' : GSpin (gl2WData (F := F)).QV :=
  gspinPair (gl2WData (F := F)).QV (u := (gl2WVec 0 - gl2WVec 2, 0)) (w := (gl2WVec 1, 0))
    (by
      rw [GGPData.QV, QuadraticMap.prod_apply, gl2W_QW_e0_sub_e2, map_zero, add_zero]
      exact neg_ne_zero.2 two_ne_zero)
    (by
      rw [GGPData.QV, QuadraticMap.prod_apply, gl2W_QW_e1, map_zero, add_zero]
      exact one_ne_zero)

private theorem gl2WeylV'_not_mem_flagStab :
    gl2WeylV' (F := F) ∉ flagStab (gl2WFlagV (F := F)) := by
  intro hstab
  have him := flagStab_mapsTo hstab (1 : Fin 2)
    (Submodule.subset_span (Set.mem_singleton ((gl2WVec (F := F) 2, 0) : (gl2WData (F := F)).V)))
  have hpol : ∀ x y : Fin (gl2WData (F := F)).m → F,
      QuadraticMap.polar (gl2WData (F := F)).QV (x, 0) (y, 0) =
        QuadraticMap.polar (gl2WData (F := F)).QW x y := fun x y => by
    simp [QuadraticMap.polar, GGPData.QV, QuadraticMap.prod_apply]
  have hspec : specP (gl2WData (F := F)).QV (gl2WeylV' (F := F)) (gl2WVec 2, 0) =
      (gl2WVec (F := F) 0, 0) := by
    change ((specP (gl2WData (F := F)).QV (gl2WeylV' (F := F))).toLinearMap) _ = _
    rw [gl2WeylV', specP_gspinPair, mul_apply_eq_comp, quadReflection_apply, quadReflection_apply]
    have hq1 : (gl2WData (F := F)).QV (gl2WVec 1, 0) = 1 := by
      rw [GGPData.QV, QuadraticMap.prod_apply, gl2W_QW_e1, map_zero, add_zero]
    have hq2 : (gl2WData (F := F)).QV (gl2WVec 0 - gl2WVec 2, 0) = -2 := by
      rw [GGPData.QV, QuadraticMap.prod_apply, gl2W_QW_e0_sub_e2, map_zero, add_zero]
    rw [hq1, hq2, hpol, gl2W_polar]
    have hzero : 2 * (gl2WVec (F := F) 1 (gl2WIdx 0) * gl2WVec (F := F) 2 (gl2WIdx 2) +
        gl2WVec (F := F) 1 (gl2WIdx 2) * gl2WVec (F := F) 2 (gl2WIdx 0) +
        gl2WVec (F := F) 1 (gl2WIdx 1) * gl2WVec (F := F) 2 (gl2WIdx 1)) = 0 := by
      simp [gl2WVec_apply]
    rw [hzero, zero_smul, smul_zero, sub_zero, hpol, gl2W_polar]
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · have hpt : ∀ k : Fin 3,
          (gl2WVec (F := F) 2 -
            (-2 : F)⁻¹ • (2 * ((gl2WVec (F := F) 0 - gl2WVec (F := F) 2) (gl2WIdx 0) *
                gl2WVec (F := F) 2 (gl2WIdx 2) +
              (gl2WVec (F := F) 0 - gl2WVec (F := F) 2) (gl2WIdx 2) *
                gl2WVec (F := F) 2 (gl2WIdx 0) +
              (gl2WVec (F := F) 0 - gl2WVec (F := F) 2) (gl2WIdx 1) *
                gl2WVec (F := F) 2 (gl2WIdx 1))) •
              (gl2WVec (F := F) 0 - gl2WVec (F := F) 2)) (gl2WIdx k) =
            (gl2WVec (F := F) 0) (gl2WIdx k) := fun k => by
        fin_cases k <;> simp [Pi.sub_apply, gl2WVec_apply]
      exact hpt i
    · simp
  rw [hspec] at him
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 him
  have h0 := congrFun (congrArg Prod.fst hc) (gl2WIdx 0)
  simp [Pi.smul_apply, gl2WVec_apply] at h0

/-- On `gl2WData` (`dim W = 3`, `dim V = 4`), the intermediate parabolic
`Q = P_{FW} × GSpin(V)` sits strictly between `P = P_{FW} × P_{FV}` and `G = ⊤`. -/
theorem gl2W_P_lt_Q_lt_top :
    (gl2WData (F := F)).whittB gl2WFlagW gl2WFlagV <
      (gl2WData (F := F)).whittB gl2WFlagW (emptyFlag (gl2WData (F := F)).QV) ∧
    (gl2WData (F := F)).whittB gl2WFlagW (emptyFlag (gl2WData (F := F)).QV) < ⊤ := by
  refine ⟨lt_of_le_of_ne ((gl2WData (F := F)).whittB_le_of_refines
      (IsotropicFlag.Refines.refl _) (IsotropicFlag.Refines.of_len_zero _ rfl)) fun heq => ?_,
    lt_of_le_of_ne le_top fun heq => ?_⟩
  · have hmemQ : (gl2WData (F := F)).pair (1, gl2WeylV') ∈
        (gl2WData (F := F)).whittB gl2WFlagW (emptyFlag (gl2WData (F := F)).QV) :=
      ⟨by simp [GGPData.fst_pair], by rw [flagStab_eq_top_of_len_eq_zero _ rfl]; trivial⟩
    have hmemP := heq ▸ hmemQ
    exact gl2WeylV'_not_mem_flagStab (by simpa [GGPData.snd_pair] using hmemP.2)
  · have hmemQ : (gl2WData (F := F)).pair (gl2WeylW, 1) ∈
        (gl2WData (F := F)).whittB gl2WFlagW (emptyFlag (gl2WData (F := F)).QV) := by
      rw [heq]; trivial
    exact gl2WeylW_not_mem_flagStab (by simpa [GGPData.fst_pair] using hmemQ.1)

/-- Probe of `parInd_stages` on `gl2WData` for the proper intermediate parabolic `P < Q < G`
(`gl2W_P_lt_Q_lt_top`, over any `[LocalField F]`). -/
example (D : (gl2WData (F := F)).ParIndData)
    (hFW : D.FW = gl2WFlagW) (_hFV : D.FV = gl2WFlagV) :
    let hW : D.FW.Refines gl2WFlagW := hFW ▸ IsotropicFlag.Refines.refl _
    let hV : D.FV.Refines (emptyFlag (gl2WData (F := F)).QV) :=
      IsotropicFlag.Refines.of_len_zero _ rfl
    let IM := (gl2WData (F := F)).leviIwasawaDecomp D hW hV
    let σM : UnitaryRep ↥IM.P :=
      D.σ.comap ((gl2WData (F := F)).parabolicInLeviProj hW hV)
        ((gl2WData (F := F)).continuous_parabolicInLeviProj hW hV)
    ((gl2WData (F := F)).parInd D).IsEquivalent
      ((gl2WData (F := F)).parInd (D.coarsen hW hV (unitaryInd IM σM))) :=
  (gl2WData (F := F)).parInd_stages D (hFW ▸ IsotropicFlag.Refines.refl _)
    (IsotropicFlag.Refines.of_len_zero _ rfl)

end ProperIntermediateGGP

section AllLocalFields

/-! ## All three local fields (`[LocalField F]`) -/

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-- Elaboration check over an arbitrary `[LocalField F]` (note `_hArch : ¬ IsUltrametricDist F`
is unused; this confirms that unimodularity of `LeviQuot`, `parInd_stages`,
`parInd_stages_of_isLevi_canonical`, and `parInd_conj` do not require `[IsUltrametricDist F]` or
`[PAdicField F]`). -/
example (_hArch : ¬ IsUltrametricDist F) (d : GGPData F) (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    {LQ : Subgroup ↥d.G} (hL : d.IsLevi QW QV LQ) (g : ↥d.G) :
    (∀ m : d.LeviQuot QW QV, Measure.modularCharacter m = 1) ∧
    (d.parInd D).IsEquivalent (d.parInd (D.conj g)) ∧
    (let IM := d.leviIwasawaDecomp D hW hV
     let σM : UnitaryRep ↥IM.P :=
       D.σ.comap (d.parabolicInLeviProj hW hV) (d.continuous_parabolicInLeviProj hW hV)
     (d.parInd D).IsEquivalent (d.parInd (D.coarsen hW hV (unitaryInd IM σM)))) ∧
    (let : LocallyCompactSpace ↥LQ := hL.isClosed.locallyCompactSpace
     let : SecondCountableTopology ↥LQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
     let : (Measure.haar : Measure ↥LQ).IsMulRightInvariant :=
       d.isMulRightInvariant_haar_of_leviQuotEquiv hL.isClosed hL.leviQuotContinuousMulEquiv
     let IL := d.leviSubgroupIwasawaDecomp D hW hV hL.leviQuotContinuousMulEquiv
     let hIL := d.leviSubgroupIwasawaDecomp_P D hW hV hL.le hL.leviQuotContinuousMulEquiv
       (fun _ => rfl)
     (d.parInd D).IsEquivalent
       (d.parInd (D.coarsen hW hV
         ((unitaryInd IL (D.σ.comap (d.parabolicInLeviSubgroupProj D IL hIL)
           (d.continuous_parabolicInLeviSubgroupProj D IL hIL))).comapCME
             hL.leviQuotContinuousMulEquiv.symm)))) :=
  ⟨d.modularCharacter_leviQuot_eq_one QW QV, d.parInd_conj D g, d.parInd_stages D hW hV,
    d.parInd_stages_of_isLevi_canonical D hW hV hL⟩

end AllLocalFields

end GSpinGGP.Sanity
