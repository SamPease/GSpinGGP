/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.InducedMult
import GSpinGGP.Sanity.LpiNonvanishing
import GSpinGGP.TraceFormula.SpectralUnitSection

/-!
# Checks of single-slice unit sections and subrepresentation descent for `𝓛_π`

Checks of `ParIndData.exists_unitLpiSection`, `ParIndData.exists_multLpiSection_of_h921`,
`GGPData.LpiOp_eq_add_subrep`, and `GGPData.LpiOp_subrep_eq_mult`.

## Non-degenerate probes on `gl2Data` / `gl2Levi` (`G = GL₁ × GSpin₃`, `r = 1`, `P = B ≠ G`)

* `gl2_exists_unitLpiSection` (non-degenerate): instantiates `ParIndData.exists_unitLpiSection`
  on the proper Borel induction datum `gl2ParIndData 1` (`σ = 1` not `G`-regular, `(a_M^G)^* ≠ 0`),
  discharging `hsq` and `hχ` and keeping only `htwist`.
* `gl2_exists_multLpiSection_of_h921` (non-degenerate): instantiates
  `ParIndData.exists_multLpiSection_of_h921` on `gl2Data` / `gl2Levi`, keeping `h921` and `htwist`.
* `gl2_LpiOp_subrep_eq_mult` (non-degenerate): instantiates `GGPData.LpiOp_subrep_eq_mult` on the
  infinite-dimensional admissible tempered representation `gl2Data.parInd (gl2ParIndData 1)` for
  any isometric subrepresentation `S : π → π'`.

## Unconditional probes and counterexample on `toyD` (`P = G`, `σ = 1`, `χ = 1`)

* `toyD_exists_multLpiSection` (degenerate datum, zero open hypotheses): discharges `hsq`, `hχ`,
  `h921`, and `htwist` explicitly on `toyD` / `toyTrivData` and obtains a smooth section `T` with
  `𝓛_{π_0}(T_0) = 1` and `T 0 ≠ 0`.
* `toyD_LpiOp_subrep_eq_mult_both_branches` (degenerate datum, standard axioms only): instantiates
  `GGPData.LpiOp_subrep_eq_mult` on `π' = trivialRep` for both the `m(π) = 1` branch (`π = 1`) and
  the `m(π) = 0` branch (`π = 0`).
* `toyD_LpiOp_subrep_counterexample_without_mult_le_one` (standard axioms only): on `toyD`, the
  2-dimensional trivial representation `π' = 1 ⊕ 1` (`m(π') = 2`) with `T' = 2 • P₁` satisfies
  every hypothesis of `LpiOp_subrep_eq_mult` except `mult ψ d π' ≤ 1`, and fails its conclusion on
  the first summand (`𝓛_1(2 • id) = 2 ≠ 1 = m(1)`), confirming that `m(π') ≤ 1` cannot be dropped.

Not covered: an explicit single-slice example where `𝓛_{π_ν} ≠ 0` on some connected components of
`L.chiTorus` and `𝓛_{π_ν} = 0` on others.  Although `L.centralLattice ≠ ⊥` on every datum
(`WavePacketChiAudit.centralLattice_ne_bot`), separating components by the vanishing of `𝓛_{π_ν}`
requires a datum with nontrivial `H / A_{G,H}` carrying an explicit square-integrable
representation whose unramified twist in `L.chiSlice` has `m = 0` (for instance, an anisotropic
datum of dimension `(2, 3)` with a ramified quadratic unramified character nontrivial on `H`),
which the library does not construct yet.
-/

noncomputable section

open MeasureTheory Topology Module GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData GSpinGGP.AxiomRedTeam
open scoped InnerProductSpace ContDiff

namespace GSpinGGP.SpectralUnitSectionAudit

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝔾" => (gl2Data (F := F))
local notation "𝕃" => (gl2Levi (F := F))
local notation "𝕋" => (toyD (F := F))

/-! ## 1. Non-degenerate probes on `gl2Data` / `gl2Levi` -/

section GL2

open scoped GL2Instances

open Classical in
/-- **Extended unit section on the proper Borel orbit of `gl2Data`** (`σ = 1`, `χ = 1`),
discharging square-integrability and central character from `gl2_hypotheses`. -/
theorem gl2_exists_unitLpiSection (ψ : NontrivialAddChar F) (IW : (𝔾).IwasawaDatum)
    (htwist : let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
      ∀ ν ∈ (𝕃).chiSlice, ∀ x : ↥(𝕃).aMGDual,
        (𝔾).LpiNeZero (CentralCharOn.one (𝔾)) ψ IW
            ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi (ν + x))) ↔
          (𝔾).LpiNeZero (CentralCharOn.one (𝔾)) ψ IW
            ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν))) :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    ∃ T : (𝕃).aMDual → ((𝔾).parInd D).H →L[ℂ] ((𝔾).parInd D).H,
      ContDiff ℝ ∞ T ∧
      (∃ K' : Subgroup ↥(𝔾).G, IsOpen (K' : Set ↥(𝔾).G) ∧
        D.IsBiInvariantSection (𝕃) (𝕃).isLevi K' T) ∧
      D.IsIntertwiningInvariant (𝕃) (𝕃).isLevi T ∧
      ∀ ν ∈ (𝕃).chiSlice,
        (𝔾).LpiOp (CentralCharOn.one (𝔾)) ψ IW
            ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν))
            (D.twistConj (𝕃) (𝕃).isLevi ν (T ν)) =
          if (𝔾).LpiNeZero (CentralCharOn.one (𝔾)) ψ IW
              ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν)) then 1 else 0 := by
  intro D
  exact D.exists_unitLpiSection (𝕃) (𝕃).isLevi (gl2_hypotheses (F := F)).left ψ IW
    (WavePacketChiAudit.hasCentralChar_parInd_of_trivial D fun _ v => one_smul ℂ v) htwist

/-- **Multiplicity section on the proper Borel orbit of `gl2Data`** (`σ = 1`, `χ = 1`),
parameterized by `h921` and `htwist`. -/
theorem gl2_exists_multLpiSection_of_h921 (ψ : NontrivialAddChar F) (IW : (𝔾).IwasawaDatum)
    (h921 : ∀ τ : UnitaryRep ↥(𝔾).G, IsTempCC (𝔾) (CentralCharOn.one (𝔾)) τ → mult ψ (𝔾) τ ≠ 0 →
      (𝔾).LpiNeZero (CentralCharOn.one (𝔾)) ψ IW τ)
    (htwist : let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
      ∀ ν ∈ (𝕃).chiSlice, ∀ x : ↥(𝕃).aMGDual,
        (𝔾).LpiNeZero (CentralCharOn.one (𝔾)) ψ IW
            ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi (ν + x))) ↔
          (𝔾).LpiNeZero (CentralCharOn.one (𝔾)) ψ IW
            ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν))) :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    ∃ T : (𝕃).aMDual → ((𝔾).parInd D).H →L[ℂ] ((𝔾).parInd D).H,
      ContDiff ℝ ∞ T ∧
      (∃ K' : Subgroup ↥(𝔾).G, IsOpen (K' : Set ↥(𝔾).G) ∧
        D.IsBiInvariantSection (𝕃) (𝕃).isLevi K' T) ∧
      D.IsIntertwiningInvariant (𝕃) (𝕃).isLevi T ∧
      ∀ ν ∈ (𝕃).chiSlice,
        mult ψ (𝔾) ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν)) ≤ 1 ∧
        (𝔾).LpiOp (CentralCharOn.one (𝔾)) ψ IW
            ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν))
            (D.twistConj (𝕃) (𝕃).isLevi ν (T ν)) =
          ((mult ψ (𝔾) ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν))).toNat : ℂ) := by
  intro D
  exact D.exists_multLpiSection_of_h921 (𝕃) (𝕃).isLevi (gl2_hypotheses (F := F)).left ψ IW
    (WavePacketChiAudit.hasCentralChar_parInd_of_trivial D fun _ v => one_smul ℂ v) h921 htwist

/-- **Subrepresentation descent on the infinite-dimensional principal series of `gl2Data`**:
discharges `IsTemperedChi` and `IsAdmissible` for `π' = i_B^G(1)`. -/
theorem gl2_LpiOp_subrep_eq_mult (ψ : NontrivialAddChar F) (IW : (𝔾).IwasawaDatum)
    (hm' : mult ψ (𝔾)
      ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)) ≤ 1)
    {π : UnitaryRep ↥(𝔾).G}
    (S : π.H →ₗᵢ[ℂ]
      ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)).H)
    (hS : ∀ g v, S (π.ρ g v) =
      ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)).ρ g (S v))
    {K' : Subgroup ↥(𝔾).G} (hK'o : IsOpen (K' : Set ↥(𝔾).G))
    {T' : ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)).H →L[ℂ]
          ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)).H}
    (hT'_bi : ∀ k ∈ K',
      ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)).ρ k ∘L T' = T' ∧
      T' ∘L ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)).ρ k = T')
    {T : π.H →L[ℂ] π.H}
    (hT : ∀ v ∈ localSmoothVectors F π, ∀ w ∈ localSmoothVectors F π,
      ⟪w, T v⟫_ℂ = ⟪S w, T' (S v)⟫_ℂ)
    (hval : (𝔾).LpiOp (CentralCharOn.one (𝔾)) ψ IW
        ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)) T' =
      ((mult ψ (𝔾)
        ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one))).toNat : ℂ)) :
    (𝔾).LpiOp (CentralCharOn.one (𝔾)) ψ IW π T = ((mult ψ (𝔾) π).toNat : ℂ) := by
  let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
  have hπ' : (𝔾).IsTemperedChi (CentralCharOn.one (𝔾)) ((𝔾).parInd D) :=
    ⟨gl2_weaklyContainedIn_parInd (F := F),
      WavePacketChiAudit.hasCentralChar_parInd_of_trivial D fun _ v => one_smul ℂ v⟩
  have hadm' : IsAdmissible ((𝔾).parInd D) :=
    ParIndData.isAdmissible_parInd_of_isSquareIntegrable (gl2_hypotheses (F := F)).left
  exact (𝔾).LpiOp_subrep_eq_mult ψ IW hπ' hadm' hm' S hS hK'o hT'_bi hT hval

end GL2

/-! ## 2. Unconditional single-slice section on `toyD` -/

/-- **Unconditional single-slice multiplicity section on `toyD`** (`P = G`, `σ = 1`, `χ = 1`):
all hypotheses (`hsq`, `hχ`, `h921`, `htwist`) are discharged, and the resulting smooth section `T`
satisfies `𝓛_{π_0}(T_0) = 1` and `T 0 ≠ 0`. -/
theorem toyD_exists_multLpiSection (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) :
    ∃ (L : (𝕋).ReducedLeviDatum)
      (hL : (𝕋).IsLevi (toyTrivData (F := F)).FW (toyTrivData (F := F)).FV L.M)
      (T : L.aMDual → ((𝕋).parInd (toyTrivData (F := F))).H →L[ℂ]
        ((𝕋).parInd (toyTrivData (F := F))).H),
      ContDiff ℝ ∞ T ∧
      (∃ K' : Subgroup ↥(𝕋).G, IsOpen (K' : Set ↥(𝕋).G) ∧
        (toyTrivData (F := F)).IsBiInvariantSection L hL K' T) ∧
      (toyTrivData (F := F)).IsIntertwiningInvariant L hL T ∧
      (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW
        ((𝕋).parInd ((toyTrivData (F := F)).unramTwist L hL 0))
        ((toyTrivData (F := F)).twistConj L hL 0 (T 0)) = 1 ∧
      T 0 ≠ 0 := by
  let D := toyTrivData (F := F)
  have hσ (q) (v : D.σ.H) : D.σ.ρ q v = v := trivialRep_ρ_apply _ q v
  have hχ := WavePacketChiAudit.hasCentralChar_parInd_of_trivial D hσ
  obtain ⟨L, hW, hV, hM⟩ := exists_toyD_topLevi (F := F)
  have hL : (𝕋).IsLevi D.FW D.FV L.M := by have := L.isLevi; rwa [hW, hV] at this
  have hsq : L.IsSquareIntegrable (D.leviRep hL) := toyD_isSquareIntegrable L
  have h921 : ∀ τ : UnitaryRep ↥(𝕋).G, IsTempCC (𝕋) (CentralCharOn.one (𝕋)) τ → mult ψ (𝕋) τ ≠ 0 →
      (𝕋).LpiNeZero (CentralCharOn.one (𝕋)) ψ IW τ := fun τ hτ _ => by
    have := hτ.left.left.left
    exact InducedMultAudit.toyD_LpiNeZero_of_nontrivial ψ IW hτ.right
  have htwist : ∀ ν ∈ L.chiSlice, ∀ x : ↥L.aMGDual,
      (𝕋).LpiNeZero (CentralCharOn.one (𝕋)) ψ IW ((𝕋).parInd (D.unramTwist L hL (ν + x))) ↔
        (𝕋).LpiNeZero (CentralCharOn.one (𝕋)) ψ IW ((𝕋).parInd (D.unramTwist L hL ν)) := by
    intro ν _ x
    have hx : (x : L.aMDual) = 0 :=
      (Submodule.eq_bot_iff _).mp (LpiNonvanishingAudit.toyD_aMGDual_eq_bot L) _ x.property
    rw [hx, add_zero]
  obtain ⟨T, hcd, hbi, hinv, hval⟩ :=
    D.exists_multLpiSection_of_h921 L hL hsq ψ IW hχ h921 htwist
  obtain ⟨-, h0⟩ := hval 0 L.chiSlice.zero_mem
  have hm0 : mult ψ (𝕋) ((𝕋).parInd (D.unramTwist L hL 0)) = 1 := by
    have heq : ((𝕋).parInd (D.unramTwist L hL 0)).IsEquivalent ((𝕋).parInd D) :=
      ⟨(D.twistEquiv L hL 0).symm, fun g v => by
        obtain ⟨w, rfl⟩ := (D.twistEquiv L hL 0).surjective v
        rw [← D.twistEquiv_compactRho L hL 0 g w, D.compactRho_zero L hL g,
          LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]⟩
    rw [mult_eq_multiplicity, multiplicity_congr heq (𝕋).H ((𝕋).xi ψ.toAddChar),
      ← mult_eq_multiplicity]
    exact InducedMultAudit.toyD_mult_parInd_eq_one ψ IW
  rw [hm0, ENat.toNat_one, Nat.cast_one] at h0
  refine ⟨L, hL, T, hcd, hbi, hinv, h0, fun hT0 => ?_⟩
  rw [hT0, ParIndData.twistConj_zero, (𝕋).LpiOp_zero] at h0
  exact zero_ne_one h0

/-! ## 3. Both branches of `LpiOp_subrep_eq_mult` and counterexample without `m(π') ≤ 1` -/

/-- On `toyD`, `m(trivialRep) = 1` (standard axioms only). -/
private theorem toyD_mult_trivialRep (ψ : NontrivialAddChar F) :
    mult ψ (𝕋) (trivialRep ↥(𝕋).G) = 1 := by
  have h1 : mult ψ (𝕋) (trivialRep ↥(𝕋).G) =
      multiplicity (trivialRep ↥(𝕋).G) (𝕋).H ((𝕋).xi ψ.toAddChar) := mult_eq_multiplicity _ _ _
  rw [h1]
  have htop : equivariantForms (trivialRep ↥(𝕋).G) (𝕋).H ((𝕋).xi ψ.toAddChar) = ⊤ := by
    rw [eq_top_iff]
    intro ℓ _ h v
    have hξ : (𝕋).xi ψ.toAddChar h = 1 :=
      (𝕋).xi_eq_one_of_mem_AGH' ψ.toAddChar h (toyD_mem_AGH_of_mem_H h.property)
    rw [hξ, one_mul]
    exact congrArg ℓ (Subtype.ext (trivialRep_ρ_apply _ h v.val))
  let one : (trivialRep ↥(𝕋).G).H := (1 : ℂ)
  have hsm : one ∈ smoothVectors (trivialRep ↥(𝕋).G) :=
    (mem_smoothVectors_iff _).mpr ⟨⊤, isOpen_univ, fun g _ => trivialRep_ρ_apply _ g one⟩
  unfold multiplicity
  rw [htop]
  let toC : (trivialRep ↥(𝕋).G).H → ℂ := id
  let e : ↥(⊤ : Submodule ℂ (Module.Dual ℂ ↥(smoothVectors (trivialRep ↥(𝕋).G)))) ≃ₗ[ℂ] ℂ :=
    { toFun := fun ℓ => ℓ.val ⟨one, hsm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun c => ⟨{ toFun := fun v => c * toC v.val
                            map_add' := fun x y => by
                              change c * (toC x.val + toC y.val) = c * toC x.val + c * toC y.val
                              ring
                            map_smul' := fun a v => by
                              change c * (a * toC v.val) = a * (c * toC v.val)
                              ring }, Submodule.mem_top⟩
      left_inv := fun ℓ => Subtype.ext (LinearMap.ext fun v => by
        have hv : v = toC v.val • (⟨one, hsm⟩ : ↥(smoothVectors (trivialRep ↥(𝕋).G))) :=
          Subtype.ext (show toC v.val = toC v.val * (1 : ℂ) from (mul_one _).symm)
        conv_rhs => rw [hv, map_smul]
        change ℓ.val ⟨one, hsm⟩ * toC v.val = toC v.val * ℓ.val ⟨one, hsm⟩
        ring)
      right_inv := fun c => mul_one c }
  rw [e.rank_eq, rank_self]
  simp

/-- **Both branches of `LpiOp_subrep_eq_mult` on `toyD`** (standard axioms only):
on `π' = trivialRep` (`m(π') = 1`, `T' = id`, `𝓛_{π'}(id) = 1`), `LpiOp_subrep_eq_mult` yields
`𝓛_π(id) = 1 = m(π)` for `π = trivialRep` and `𝓛_π(0) = 0 = m(π)` for the zero subrepresentation. -/
theorem toyD_LpiOp_subrep_eq_mult_both_branches (ψ : NontrivialAddChar F)
    (IW : (𝕋).IwasawaDatum) :
    let π' := trivialRep ↥(𝕋).G
    let π₀ := π'.subrep ⊥ isClosed_singleton
      (fun g v hv => by rw [(Submodule.mem_bot ℂ).mp hv, map_zero]; exact Submodule.zero_mem _)
    (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π' (ContinuousLinearMap.id ℂ π'.H) = 1 ∧
    (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π₀ (0 : π₀.H →L[ℂ] π₀.H) = 0 := by
  intro π' π₀
  have hm' : mult ψ (𝕋) π' = 1 := toyD_mult_trivialRep ψ
  have : FiniteDimensional ℂ π'.H := inferInstanceAs (FiniteDimensional ℂ ℂ)
  have hadm' : IsAdmissible π' := fun K _ _ =>
    Module.Finite.of_injective (fixedSpace π' K).subtype Subtype.val_injective
  have hval : (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π' (ContinuousLinearMap.id ℂ π'.H) =
      ((mult ψ (𝕋) π').toNat : ℂ) := by
    rw [hm', ENat.toNat_one, Nat.cast_one]
    exact toyD_LpiOp_id ψ IW
  have hbi : ∀ k ∈ (⊤ : Subgroup ↥(𝕋).G),
      π'.ρ k ∘L ContinuousLinearMap.id ℂ π'.H = ContinuousLinearMap.id ℂ π'.H ∧
      ContinuousLinearMap.id ℂ π'.H ∘L π'.ρ k = ContinuousLinearMap.id ℂ π'.H := fun k _ => by
    constructor <;> refine ContinuousLinearMap.ext fun v => trivialRep_ρ_apply _ k v
  have h1 := (𝕋).LpiOp_subrep_eq_mult ψ IW toyD_trivialRep_isTempCC.isTemperedChi hadm'
    hm'.le (LinearIsometry.id : π'.H →ₗᵢ[ℂ] π'.H) (fun _ _ => rfl) isOpen_univ hbi
    (T := ContinuousLinearMap.id ℂ π'.H) (fun _ _ _ _ => rfl) hval
  have h0 := (𝕋).LpiOp_subrep_eq_mult ψ IW toyD_trivialRep_isTempCC.isTemperedChi hadm'
    hm'.le (⊥ : Submodule ℂ π'.H).subtypeₗᵢ (fun _ _ => rfl) isOpen_univ hbi
    (T := (0 : π₀.H →L[ℂ] π₀.H)) (fun v _ w _ => by
      have hv : (v : (⊥ : Submodule ℂ π'.H)).val = 0 :=
        (Submodule.mem_bot ℂ).mp (v : (⊥ : Submodule ℂ π'.H)).property
      change ⟪w, 0⟫_ℂ = ⟪(w : (⊥ : Submodule ℂ π'.H)).val, (v : (⊥ : Submodule ℂ π'.H)).val⟫_ℂ
      rw [hv, inner_zero_right, inner_zero_right]) hval
  have hm0 : mult ψ (𝕋) π₀ = 0 := by
    rw [mult_eq_multiplicity]
    have : Subsingleton π₀.H := ⟨fun a b => Subtype.ext (by
      rw [(Submodule.mem_bot ℂ).mp a.property, (Submodule.mem_bot ℂ).mp b.property])⟩
    exact π₀.multiplicity_eq_zero_of_subsingleton (𝕋).H ((𝕋).xi ψ.toAddChar)
  rw [hm', ENat.toNat_one, Nat.cast_one] at h1
  rw [hm0, ENat.toNat_zero, Nat.cast_zero] at h0
  exact ⟨h1, h0⟩

/-- **Necessity of `mult ψ d π' ≤ 1` in `LpiOp_subrep_eq_mult`** (standard axioms only):
on `toyD`, the 2-dimensional trivial representation `π' = 1 ⊕ 1` has `m(π') = 2`, is admissible and
`IsTemperedChi`, and the `⊤`-bi-invariant operator `T' = 2 • P₀` (twice the projection onto the
first coordinate) satisfies `𝓛_{π'}(T') = 2 = m(π')`, yet on the first summand `π = 1` the
restricted operator `T = 2 • id` has `𝓛_π(T) = 2 ≠ 1 = m(π)`. -/
theorem toyD_LpiOp_subrep_counterexample_without_mult_le_one (ψ : NontrivialAddChar F)
    (IW : (𝕋).IwasawaDatum) :
    ∃ (π π' : UnitaryRep ↥(𝕋).G) (S : π.H →ₗᵢ[ℂ] π'.H) (T' : π'.H →L[ℂ] π'.H)
      (T : π.H →L[ℂ] π.H),
      (𝕋).IsTemperedChi (CentralCharOn.one (𝕋)) π' ∧
      IsAdmissible π' ∧
      (∀ g v, S (π.ρ g v) = π'.ρ g (S v)) ∧
      (∀ k ∈ (⊤ : Subgroup ↥(𝕋).G), π'.ρ k ∘L T' = T' ∧ T' ∘L π'.ρ k = T') ∧
      (∀ v ∈ localSmoothVectors F π, ∀ w ∈ localSmoothVectors F π,
        ⟪w, T v⟫_ℂ = ⟪S w, T' (S v)⟫_ℂ) ∧
      (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π' T' = ((mult ψ (𝕋) π').toNat : ℂ) ∧
      (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π T ≠ ((mult ψ (𝕋) π).toNat : ℂ) := by
  let H₂ := EuclideanSpace ℂ (Fin 2)
  let π' : UnitaryRep ↥(𝕋).G :=
    { H := H₂
      toContRepresentation :=
        { toMonoidHom :=
            { toFun := fun _ => ContinuousLinearMap.id ℂ H₂
              map_one' := rfl
              map_mul' := fun _ _ => rfl } }
      isUnitary := fun _ _ _ => rfl
      strongCont := fun _ => continuous_const }
  let π := trivialRep ↥(𝕋).G
  let b₂ := EuclideanSpace.basisFun (Fin 2) ℂ
  have hb0_norm : ‖b₂ 0‖ = 1 := b₂.orthonormal.left 0
  have hb1_norm : ‖b₂ 1‖ = 1 := b₂.orthonormal.left 1
  let S : π.H →ₗᵢ[ℂ] π'.H := LinearIsometry.toSpanSingleton ℂ H₂ hb0_norm
  let S₁ : π.H →ₗᵢ[ℂ] π'.H := LinearIsometry.toSpanSingleton ℂ H₂ hb1_norm
  -- `π'` is `IsTemperedChi`: every diagonal matrix coefficient is a constant `‖v‖²`.
  have hπ'_temp : (𝕋).IsTemperedChi (CentralCharOn.one (𝕋)) π' := by
    refine ⟨weaklyContainedIn_iff_isCoeffLimit.mpr fun v => ?_, fun a =>
      ContinuousLinearMap.ext fun x => by simp [π', CentralCharOn.one_toHom]; rfl⟩
    have h1 : IsCoeffLimit (leftRegular ↥(𝕋).G) fun _ => (1 : ℂ) :=
      (weaklyContainedIn_trivialRep_iff (G := ↥(𝕋).G)).mp toyD_trivialRep_isTempCC.left.right
    have hcoef : (fun g : ↥(𝕋).G => ⟪π'.ρ g v, v⟫_ℂ) = (‖v‖ ^ 2) • fun _ => (1 : ℂ) := by
      funext g
      change ⟪v, v⟫_ℂ = _
      rw [inner_self_eq_norm_sq_to_K]
      simp
    exact hcoef ▸ h1.smul (sq_nonneg ‖v‖)
  have : FiniteDimensional ℂ π'.H := inferInstanceAs (FiniteDimensional ℂ H₂)
  have hadm' : IsAdmissible π' := fun K _ _ =>
    Module.Finite.of_injective (fixedSpace π' K).subtype Subtype.val_injective
  -- `W₀ = span {b₂ 0}` has orthogonal complement `W₀ᗮ` isometric to `trivialRep`, so `m(π') = 2`.
  let W₀ : Submodule ℂ π'.H := S.toLinearMap.range
  have hW₀c : IsClosed (W₀ : Set π'.H) := S.isometry.isClosedEmbedding.isClosed_range
  have hW₀i : ∀ g, ∀ v ∈ W₀, π'.ρ g v ∈ W₀ := fun _ _ hv => hv
  let e₀ : π.H ≃ₗᵢ[ℂ] (π'.subrep W₀ hW₀c hW₀i).H :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := S.toLinearMap.rangeRestrict
        norm_map' := fun v => S.norm_map v }
      (fun ⟨_, ⟨v, hv⟩⟩ => ⟨v, Subtype.ext hv⟩)
  have hS₁_orth : ∀ z : π.H, S₁ z ∈ W₀ᗮ := by
    intro z y hy
    rcases hy with ⟨w, rfl⟩
    let w' : ℂ := w
    let z' : ℂ := z
    change ⟪w' • b₂ 0, z' • b₂ 1⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right, b₂.orthonormal.right (by decide : (0 : Fin 2) ≠ 1),
      mul_zero, mul_zero]
  let one : π.H := (1 : ℂ)
  let e₁ : π.H ≃ₗᵢ[ℂ] (π'.subrepOrth W₀ hW₀i).H :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := S₁.toLinearMap.codRestrict W₀ᗮ hS₁_orth
        norm_map' := fun v => S₁.norm_map v }
      (fun ⟨x, hx⟩ => by
        refine ⟨show π.H from x 1, Subtype.ext ?_⟩
        have hx0 : x 0 = 0 := by
          have h := hx (b₂ 0) ⟨one, one_smul ℂ (b₂ 0)⟩
          have h' : ⟪b₂ 0, x⟫_ℂ = 0 := h
          simpa [b₂, EuclideanSpace.basisFun_apply] using h'
        ext i
        change (x 1 • b₂ 1) i = x i
        fin_cases i <;> simp [b₂, hx0])
  have hm' : mult ψ (𝕋) π' = 2 := by
    rw [mult_eq_multiplicity, π'.multiplicity_eq_add_subrep W₀ hW₀c hW₀i (𝕋).H ((𝕋).xi ψ.toAddChar),
      ← multiplicity_congr ⟨e₀, fun _ _ => Subtype.ext rfl⟩ (𝕋).H ((𝕋).xi ψ.toAddChar),
      ← multiplicity_congr ⟨e₁, fun _ _ => Subtype.ext rfl⟩ (𝕋).H ((𝕋).xi ψ.toAddChar),
      ← mult_eq_multiplicity, toyD_mult_trivialRep ψ]
    norm_num
  -- Take `T' = 2 • (innerSL ℂ (b₂ 0)).smulRight (b₂ 0)` and `T = 2 • id`.
  let T' : π'.H →L[ℂ] π'.H := (2 : ℂ) • (innerSL ℂ (b₂ 0)).smulRight (b₂ 0)
  let T : π.H →L[ℂ] π.H := (2 : ℂ) • ContinuousLinearMap.id ℂ π.H
  refine ⟨π, π', S, T', T, hπ'_temp, hadm', fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro v _ w _
    let v' : ℂ := v
    let w' : ℂ := w
    have hSv : S v = v' • b₂ 0 := rfl
    have hSw : S w = w' • b₂ 0 := rfl
    have hT'v : T' (S v) = (2 : ℂ) • (⟪b₂ 0, v' • b₂ 0⟫_ℂ • b₂ 0) := by
      rw [hSv]; rfl
    rw [hSw, hT'v]
    change ⟪w', (2 : ℂ) • v'⟫_ℂ = _
    simp only [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hb0_norm]
    norm_num
  · rw [hm', (𝕋).LpiOp_smul, (𝕋).LpiOp_smulRight]
    have hL : (𝕋).Lpi (CentralCharOn.one (𝕋)) ψ IW π' (b₂ 0) (b₂ 0) = 1 := by
      have h1 : (𝕋).Lpi (CentralCharOn.one (𝕋)) ψ IW π' (S one) (S one) =
          (𝕋).Lpi (CentralCharOn.one (𝕋)) ψ IW π one one :=
        (𝕋).Lpi_map ψ IW S one one fun _ _ => rfl
      have hS1 : S one = b₂ 0 := one_smul ℂ (b₂ 0)
      rw [hS1] at h1
      rw [h1]
      exact (toyD_Lpi_trivialRep ψ IW 1 1).trans (by rw [map_one, mul_one])
    rw [hL, mul_one]
    norm_num
  · rw [toyD_mult_trivialRep ψ, (𝕋).LpiOp_smul, toyD_LpiOp_id ψ IW, mul_one,
      ENat.toNat_one, Nat.cast_one]
    norm_num

end GSpinGGP.SpectralUnitSectionAudit
