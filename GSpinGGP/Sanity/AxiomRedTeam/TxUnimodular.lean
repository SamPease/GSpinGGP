/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.Common
import GSpinGGP.Sanity.AxiomRedTeam.TxHarmonic
import GSpinGGP.Sanity.TxHarmonicAudit
import GSpinGGP.TraceFormula.HDescentUnimod
import GSpinGGP.Foundations.HypPlane

/-!
# Checks of `renard_isMulRightInvariant_haar_torusOf`

The derived literature axiom `renard_isMulRightInvariant_haar_torusOf`
(`Literature/TxUnimodular.lean`), asserting unimodularity of the centralizer
`T_x(F) = ↥(d.torusOf x)` for every semisimple `x ∈ GSpin(W)(F)`.

All `(V)` checks below are proved **without** `renard_isMulRightInvariant_haar_torusOf` and
without `sorry`:

* **(V) Compact quotient case, on every datum** (`renard_torusOf_check_of_compact`,
  `renard_torusOf_check_of_isGammaElt`): when `T_x(F)/F^×` is compact (in particular for every
  `x ∈ Γ(G,H)`), `1 → F^× → T_x(F) → T_x(F)/F^× → 1` has central kernel and compact quotient, so
  `TopologicalGroup.IsSES.modularCharacter_eq_of_commute` gives `Δ_{T_x} ≡ 1`.
* **(V) Commutative `T_x`, on every datum** (`renard_torusOf_check_of_comm`): right
  multiplication agrees with left multiplication on Haar measure.  Covers both compact and
  non-compact tori.
* **(V) Degenerate cases** (`renard_torusOf_check_one` at `x = 1` on every datum where
  `T_1 = F^×`; `renard_torusOf_check_toyD` at `toyD`, `dim W = 0`, for every `x`): hypotheses
  hold (`isSS_one_W`, `toyD_isSS_W`) and the exact conclusion holds without the axiom.
* **(V) Full `GSpin(W)` case, on every datum** (`modularCharacter_GSpin_eq_one`,
  `renard_torusOf_check_of_torusOf_eq_top`): `GSpin(W)` is unimodular axiom-free (from
  `d.modularCharacter_G` via the split sequence `1 → GSpin(V) → G → GSpin(W) → 1`), so whenever
  `d.torusOf x = ⊤`, `T_x(F)` is unimodular without the axiom.
* **(V) Non-abelian, non-compact-mod-centre case `split4Data`, `x = negX`**
  (`renard_torusOf_check_split4`, `hxbSub_unimod_check_split4`): `W = (F⁴, v₀v₁ + v₂v₃)` with
  `P(negX) = −1`, where `negX` is semisimple (`isSS_negX`), `T_{negX} = GSpin(W)` is
  non-abelian (`not_comm_torusOf_negX`), `T_{negX}(F)/F^×` is non-compact
  (`not_compactSpace_torusQuot_negX`, and `T_{negX}` has a proper parabolic,
  `isTxProperFlag_lineFlag`), and both `(Measure.haar : Measure ↥(split4Data.torusOf negX))` and
  `(Measure.haar : Measure ↥(split4Data.HxbSub negX))` are proved right-invariant without the
  axiom.
* **(C) Consistency and live automation probes** (`automation_probe_toyD`,
  `automation_probe_split4`, `automation_probe_with_siblings`): instantiating the axiom and its
  consequences on `toyD` (`x = 1`, together with the `TxHarmonic` siblings) and on `split4Data`
  (`x = negX`); `simp_all` does not prove `False`, and does with one planted false fact (verified
  outside the library).

Not covered without the axiom: a proper non-abelian centralizer `T_x ⊊ GSpin(W''_x)` with
`T_x(F)/F^×` non-compact (such as a `U(1,1)` or `GL_n` factor when `P(x)` has eigenvalues
outside `{±1}`), where unimodularity cannot be reduced to `GSpin(W)`, compactness, or
commutativity.
-/

noncomputable section

open MeasureTheory Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP.AxiomRedTeam.TxUnimodularCheck

open GGPData Sanity

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. (V) Compact quotient and `Γ(G,H)` on every datum (axiom-free) -/

/-- The scalars `F^×` lie in the centre of `T_x(F)`. -/
theorem scalarsIn_torusOf_le_center (d : GGPData F) (x : ↥(GSpin d.QW)) :
    d.scalarsIn (d.torusOf x) ≤ Subgroup.center ↥(d.torusOf x) := by
  intro s hs
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp hs
  rw [Subgroup.mem_center_iff]
  intro t
  refine Subtype.ext ?_
  change (t : ↥(GSpin d.QW)) * (s : ↥(GSpin d.QW)) = (s : ↥(GSpin d.QW)) * (t : ↥(GSpin d.QW))
  rw [← hc]
  exact (scalarGSpin_commute d.QW c (t : ↥(GSpin d.QW))).symm.eq

/-- **(V) Compact quotient case, on every datum (axiom-free)**: if `T_x(F)/F^×` is compact, then
`T_x(F)` is unimodular.  Proved from the short exact sequence `1 → F^× → T_x → T_x/F^× → 1`
with central kernel (`modularCharacter_eq_of_commute`) and compactness of `T_x/F^×`. -/
theorem renard_torusOf_check_of_compact (d : GGPData F) (x : ↥(GSpin d.QW))
    [CompactSpace (d.TorusQuot (d.torusOf x))] :
    (Measure.haar : Measure ↥(d.torusOf x)).IsMulRightInvariant := by
  have hSES := TopologicalGroup.IsSES.ofClosedSubgroup (d.scalarsIn (d.torusOf x))
    (d.isClosed_scalarsIn_torusOf x)
  refine Measure.isMulRightInvariant_haar_of_modularCharacter_eq_one fun t => ?_
  have heq := hSES.modularCharacter_eq_of_commute (b := t) fun s =>
    (Subgroup.mem_center_iff.mp (scalarsIn_torusOf_le_center d x s.property) t).symm
  rw [heq]
  exact TauCeti.modularCharacter_eq_one_of_mem_of_isCompact (K := ⊤) isCompact_univ trivial

/-- **(V) For every `x ∈ Γ(G,H)` on every datum (axiom-free)**: the exact instance of
`renard_isMulRightInvariant_haar_torusOf d x hx.1`, proved without the axiom. -/
theorem renard_torusOf_check_of_isGammaElt (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : d.IsGammaElt x) :
    type_of% (renard_isMulRightInvariant_haar_torusOf d x hx.1) := by
  have := hx.2.2
  exact renard_torusOf_check_of_compact d x

/-! ## 2. (V) Commutative `T_x` and degenerate cases (`x = 1`, `toyD`, axiom-free) -/

/-- **(V) Commutative `T_x`, on every datum (axiom-free)**: covers every abelian `T_x`, including
non-compact split tori. -/
theorem renard_torusOf_check_of_comm (d : GGPData F) (x : ↥(GSpin d.QW))
    (hcomm : ∀ a b : ↥(d.torusOf x), a * b = b * a) :
    (Measure.haar : Measure ↥(d.torusOf x)).IsMulRightInvariant :=
  ⟨fun g => by
    have hfun : (fun a : ↥(d.torusOf x) => a * g) = (fun a => g * a) := funext fun a => hcomm a g
    rw [hfun]
    exact map_mul_left_eq_self Measure.haar g⟩

/-- **(V) Degenerate case `x = 1` on every datum (axiom-free)**: `1` is semisimple (`isSS_one_W`),
`T_1 = F^×` is commutative (`TxHarmonicCheck.torusOf_one_comm`), and the exact instance of
`renard_isMulRightInvariant_haar_torusOf` holds without it. -/
theorem renard_torusOf_check_one (d : GGPData F) :
    type_of% (renard_isMulRightInvariant_haar_torusOf d 1 (isSS_one_W d)) :=
  renard_torusOf_check_of_comm d 1 fun a b =>
    Subtype.ext (TxHarmonicCheck.torusOf_one_comm d a b a.property b.property)

/-- On `toyD` (`dim W = 0`), every `x ∈ GSpin(W)` is a scalar, hence semisimple. -/
theorem toyD_isSS_W (x : ↥(GSpin (toyD (F := F)).QW)) :
    IsSS F ((x : (CliffordAlgebra (toyD (F := F)).QW)ˣ) :
      CliffordAlgebra (toyD (F := F)).QW) := by
  have hk : x ∈ (specP (toyD (F := F)).QW).ker := by
    change specP (toyD (F := F)).QW x = 1
    ext v i
    exact Fin.elim0 i
  rw [ker_specP (toyD (F := F)).nondeg] at hk
  obtain ⟨c, hc⟩ := hk
  set L : Module.End F (CliffordAlgebra (toyD (F := F)).QW) :=
    LinearMap.mulLeft F (((x : (CliffordAlgebra (toyD (F := F)).QW)ˣ) :
      CliffordAlgebra (toyD (F := F)).QW))
  have haeval : Polynomial.aeval L (Polynomial.X - Polynomial.C (c : F)) = 0 := by
    ext y
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.zero_apply, L]
    have hx : (((x : (CliffordAlgebra (toyD (F := F)).QW)ˣ) :
        CliffordAlgebra (toyD (F := F)).QW)) = algebraMap F _ (c : F) := by
      rw [← hc]; rfl
    rw [hx, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    change (c : F) • y - (c : F) • y = 0
    exact sub_self _
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_sub_C (x := (c : F))).squarefree haeval

/-- **(V) Degenerate case `toyD` (`dim W = 0`), every `x` (axiom-free)**: the exact instance of
the axiom holds without it. -/
theorem renard_torusOf_check_toyD (x : ↥(GSpin (toyD (F := F)).QW)) :
    type_of% (renard_isMulRightInvariant_haar_torusOf (toyD (F := F)) x (toyD_isSS_W x)) := by
  refine renard_torusOf_check_of_comm (toyD (F := F)) x fun a b => ?_
  have ha : (a : ↥(GSpin (toyD (F := F)).QW)) ∈ (specP (toyD (F := F)).QW).ker := by
    change specP (toyD (F := F)).QW a = 1
    ext v i
    exact Fin.elim0 i
  rw [ker_specP (toyD (F := F)).nondeg] at ha
  obtain ⟨c, hc⟩ := ha
  refine Subtype.ext ?_
  change (a : ↥(GSpin (toyD (F := F)).QW)) * b = b * a
  rw [← hc]
  exact (scalarGSpin_commute (toyD (F := F)).QW c b).eq

/-! ## 3. (V) Full `GSpin(W)` and the non-abelian, non-compact case `split4Data` at `negX` -/

/-- `GSpin(W)(F)` is unimodular on every datum (axiom-free): `d.G` is unimodular
(`d.modularCharacter_G`), and `1 → GSpin(V) →^{inr} G →^{fst} GSpin(W) → 1` is a split short
exact sequence. -/
theorem modularCharacter_GSpin_eq_one (d : GGPData F)
    [LocallyCompactSpace ↥(GSpin d.QW)] (g : ↥(GSpin d.QW)) :
    Measure.modularCharacter g = 1 := by
  have : LocallyCompactSpace ↥(GSpin d.QV) :=
    subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin d.QV)
  have : T2Space ↥(GSpin d.QW) := subgroup_t2Space F _ _
  have : T2Space ↥(GSpin d.QV) := subgroup_t2Space F _ _
  have hopen_fst : IsOpenMap (d.fst : ↥d.G → ↥(GSpin d.QW)) :=
    d.fst.isOpenMap_of_sigmaCompact (fun w => ⟨d.pair (w, 1), d.fst_pair (w, 1)⟩) d.continuous_fst
  have hfst_inr : ∀ v : ↥(GSpin d.QV), d.fst (d.inr v) = 1 := fun v => d.fst_pair (1, v)
  have hsnd_inr : ∀ v : ↥(GSpin d.QV), d.snd (d.inr v) = v := fun v => d.snd_pair (1, v)
  have hSES : TopologicalGroup.IsSES d.inr d.fst :=
    { isClosedEmbedding := by
        refine ⟨⟨Topology.IsInducing.of_comp d.continuous_inr d.continuous_snd ?_,
          fun a b h => by
            have := congrArg d.snd h
            rwa [hsnd_inr, hsnd_inr] at this⟩, ?_⟩
        · have heq : (d.snd : ↥d.G → ↥(GSpin d.QV)) ∘ d.inr = id := funext hsnd_inr
          rw [heq]
          exact Topology.IsInducing.id
        · have hr : Set.range d.inr = (d.fst : ↥d.G → ↥(GSpin d.QW)) ⁻¹' {1} := by
            ext k
            simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
            exact ⟨by rintro ⟨v, rfl⟩; exact hfst_inr v, fun hk =>
              ⟨d.snd k, d.G_ext (by rw [hfst_inr, hk]) (hsnd_inr _)⟩⟩
          rw [hr]
          exact isClosed_singleton.preimage d.continuous_fst
      isOpenQuotientMap :=
        ⟨fun w => ⟨d.pair (w, 1), d.fst_pair (w, 1)⟩, d.continuous_fst, hopen_fst⟩
      mulExact := fun k => by
        constructor
        · intro hk; exact ⟨d.snd k, d.G_ext (by rw [hfst_inr, hk]) (hsnd_inr _)⟩
        · rintro ⟨v, rfl⟩; exact hfst_inr v }
  have heq := hSES.modularCharacter_eq_of_commute (b := d.pair (g, 1)) fun v => by
    refine d.G_ext ?_ ?_
    · rw [map_mul, map_mul, hfst_inr, d.fst_pair (g, 1), one_mul, mul_one]
    · rw [map_mul, map_mul, hsnd_inr, d.snd_pair (g, 1), one_mul, mul_one]
  rw [d.fst_pair (g, 1), d.modularCharacter_G] at heq
  exact heq.symm

/-- **(V) Full `GSpin(W)` case, on every datum (axiom-free)**: whenever `d.torusOf x = ⊤`,
`T_x(F)` is topologically isomorphic to `GSpin(W)(F)`, hence unimodular without the axiom. -/
theorem renard_torusOf_check_of_torusOf_eq_top (d : GGPData F) {x : ↥(GSpin d.QW)}
    (htop : d.torusOf x = ⊤) :
    (Measure.haar : Measure ↥(d.torusOf x)).IsMulRightInvariant := by
  have : LocallyCompactSpace ↥(GSpin d.QW) :=
    subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin d.QW)
  have hbij : Function.Bijective (d.torusOf x).subtype :=
    ⟨Subtype.val_injective, fun g => ⟨⟨g, htop ▸ Subgroup.mem_top g⟩, rfl⟩⟩
  have hopen : IsOpenMap (d.torusOf x).subtype :=
    (d.torusOf x).subtype.isOpenMap_of_sigmaCompact hbij.2 continuous_subtypeVal
  have hSES : TopologicalGroup.IsSES (⊥ : Subgroup ↥(d.torusOf x)).subtype
      (d.torusOf x).subtype :=
    TopologicalGroup.IsSES.ofIsOpenQuotientMap ⟨hbij.2, continuous_subtypeVal, hopen⟩ _
      (by convert isClosed_singleton (x := (1 : ↥(d.torusOf x))))
      fun t => by
        rw [Subgroup.coe_subtype, Subgroup.mem_bot]
        exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  refine Measure.isMulRightInvariant_haar_of_modularCharacter_eq_one fun t => ?_
  have heq := hSES.modularCharacter_eq_of_commute (b := t) fun a => by
    have ha : (a : ↥(d.torusOf x)) = 1 := a.property
    simp [ha]
  rw [heq]
  exact modularCharacter_GSpin_eq_one d t

/-- `negX` in `split4Data` is semisimple (`IsSS`): `P(negX^2) = 1`, so `negX^2 = c · 1` for a
unit `c ∈ Fˣ`, and `X^2 − c` is separable over the characteristic-`0` field `F`. -/
theorem isSS_negX :
    IsSS F (((negX (F := F) : ↥(GSpin (split4Data (F := F)).QW)) :
      (CliffordAlgebra (split4Data (F := F)).QW)ˣ) :
        CliffordAlgebra (split4Data (F := F)).QW) := by
  have hsq : negX (F := F) * negX ∈ (specP (split4Data (F := F)).QW).ker := by
    change specP (split4Data (F := F)).QW (negX * negX) = 1
    ext v i
    rw [map_mul, mul_apply_eq_comp]
    change (specP (split4Data (F := F)).QW negX (specP (split4Data (F := F)).QW negX v)) i = v i
    rw [specP_negX, specP_negX, neg_neg]
  rw [ker_specP (split4Data (F := F)).nondeg] at hsq
  obtain ⟨c, hc⟩ := hsq
  set a : CliffordAlgebra (split4Data (F := F)).QW :=
    (((negX (F := F) : ↥(GSpin (split4Data (F := F)).QW)) :
      (CliffordAlgebra (split4Data (F := F)).QW)ˣ) :
        CliffordAlgebra (split4Data (F := F)).QW)
  set L : Module.End F (CliffordAlgebra (split4Data (F := F)).QW) := LinearMap.mulLeft F a
  have hmul : a * a = algebraMap F (CliffordAlgebra (split4Data (F := F)).QW) (c : F) := by
    have h1 := congrArg (fun g : ↥(GSpin (split4Data (F := F)).QW) =>
      ((g : (CliffordAlgebra (split4Data (F := F)).QW)ˣ) :
        CliffordAlgebra (split4Data (F := F)).QW)) hc
    exact h1.symm
  have haeval : Polynomial.aeval L (Polynomial.X ^ 2 - Polynomial.C (c : F)) = 0 := by
    ext y
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
      LinearMap.zero_apply]
    change (L ^ 2) y - (c : F) • y = 0
    rw [sq, mul_apply_eq_comp]
    change a * (a * y) - (c : F) • y = 0
    rw [← mul_assoc, hmul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sub_self]
  have hsep : (Polynomial.X ^ 2 - Polynomial.C (c : F)).Separable := by
    refine ⟨-(Polynomial.C ((c : F)⁻¹)), Polynomial.C ((2 * (c : F))⁻¹) * Polynomial.X, ?_⟩
    have hderiv : Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C (c : F)) =
        Polynomial.C (2 : F) * Polynomial.X := by
      simp [map_ofNat]; norm_num
    rw [hderiv]
    calc -(Polynomial.C (c : F)⁻¹) * (Polynomial.X ^ 2 - Polynomial.C (c : F)) +
          Polynomial.C (2 * (c : F))⁻¹ * Polynomial.X * (Polynomial.C (2 : F) * Polynomial.X)
        = Polynomial.C ((c : F)⁻¹ * (c : F)) +
          Polynomial.C ((2 * (c : F))⁻¹ * 2 - (c : F)⁻¹) * Polynomial.X ^ 2 := by
            simp only [map_mul, map_sub]
            ring
      _ = 1 := by
            have h1 : (c : F)⁻¹ * (c : F) = 1 := inv_mul_cancel₀ c.ne_zero
            have h2 : (2 * (c : F))⁻¹ * 2 - (c : F)⁻¹ = 0 := by
              field_simp [two_ne_zero, c.ne_zero]
              ring
            rw [h1, h2, map_one, map_zero, zero_mul, add_zero]
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree haeval

/-- The hyperbolic pair `(e₀, e₁)` in `split4Data`. -/
private def e₁ : Fin 4 → F := Pi.single 1 1

private theorem split4Form_e₀ : (split4Data (F := F)).QW e₀ = 0 := by
  simp [split4Data, split4Form_apply, e₀]

private theorem split4Form_e₁ : (split4Data (F := F)).QW e₁ = 0 := by
  simp [split4Data, split4Form_apply, e₁]

private theorem polar_split4Form_e₀_e₁ :
    QuadraticMap.polar (split4Data (F := F)).QW e₀ e₁ = 1 := by
  simp [split4Data, polar_split4Form, e₀, e₁]

/-- The split torus `t ↦ h(t)` in `T_{negX} = GSpin(W)` on `split4Data`. -/
private def split4Hyp (t : Fˣ) : ↥((split4Data (F := F)).torusOf negX) :=
  ⟨hypGSpin split4Form_e₀ split4Form_e₁ polar_split4Form_e₀_e₁ t,
    by rw [torusOf_eq_top_split4]; exact Subgroup.mem_top _⟩

private theorem specP_split4Hyp_e₀ (t : Fˣ) :
    specP (split4Data (F := F)).QW (split4Hyp t : ↥(GSpin (split4Data (F := F)).QW)) e₀ =
      ((t⁻¹ : Fˣ) : F) • e₀ := by
  change specP _ (hypGSpin split4Form_e₀ split4Form_e₁ polar_split4Form_e₀_e₁ t) e₀ = _
  rw [specP_hypGSpin]
  have hp1 : QuadraticMap.polar (split4Data (F := F)).QW e₁ e₀ = 1 := by
    rw [QuadraticMap.polar_comm]; exact polar_split4Form_e₀_e₁
  have hp0 : QuadraticMap.polar (split4Data (F := F)).QW e₀ e₀ = 0 := by
    rw [QuadraticMap.polar_self, split4Form_e₀, smul_zero]
  rw [hp1, hp0, one_smul, zero_smul, smul_zero, add_zero]
  module

private theorem specP_split4Hyp_e₁ (t : Fˣ) :
    specP (split4Data (F := F)).QW (split4Hyp t : ↥(GSpin (split4Data (F := F)).QW)) e₁ =
      (t : F) • e₁ := by
  change specP _ (hypGSpin split4Form_e₀ split4Form_e₁ polar_split4Form_e₀_e₁ t) e₁ = _
  rw [specP_hypGSpin]
  have hp1 : QuadraticMap.polar (split4Data (F := F)).QW e₁ e₁ = 0 := by
    rw [QuadraticMap.polar_self, split4Form_e₁, smul_zero]
  rw [hp1, polar_split4Form_e₀_e₁, zero_smul, smul_zero, add_zero, one_smul]
  module

/-- **`T_{negX}` is non-abelian**: `moveE₀` and `split4Hyp t` (with `‖t‖ > 1`) do not commute. -/
theorem not_comm_torusOf_negX :
    ¬ ∀ a b : ↥((split4Data (F := F)).torusOf negX), a * b = b * a := by
  intro hcomm
  obtain ⟨u, hu⟩ := NormedField.exists_one_lt_norm F
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; linarith
  set t : Fˣ := Units.mk0 u hu0
  set m : ↥((split4Data (F := F)).torusOf negX) :=
    ⟨moveE₀, by rw [torusOf_eq_top_split4]; exact Subgroup.mem_top _⟩
  have hmul : (m : ↥(GSpin (split4Data (F := F)).QW)) *
      (split4Hyp t : ↥(GSpin (split4Data (F := F)).QW)) =
      (split4Hyp t : ↥(GSpin (split4Data (F := F)).QW)) *
        (m : ↥(GSpin (split4Data (F := F)).QW)) :=
    congrArg Subtype.val (hcomm m (split4Hyp t))
  have hm0 : specP (split4Data (F := F)).QW (m : ↥(GSpin (split4Data (F := F)).QW)) e₀ = -e₁ :=
    specP_moveE₀_e₀
  have hh0 : specP (split4Data (F := F)).QW
      (split4Hyp t : ↥(GSpin (split4Data (F := F)).QW)) e₀ = ((t⁻¹ : Fˣ) : F) • e₀ :=
    specP_split4Hyp_e₀ t
  have hh1 : specP (split4Data (F := F)).QW
      (split4Hyp t : ↥(GSpin (split4Data (F := F)).QW)) e₁ = (t : F) • e₁ :=
    specP_split4Hyp_e₁ t
  have heq : -((t⁻¹ : Fˣ) : F) = -(t : F) := by
    revert hmul hm0 hh0 hh1
    generalize (m : ↥(GSpin (split4Data (F := F)).QW)) = m₀
    generalize (split4Hyp t : ↥(GSpin (split4Data (F := F)).QW)) = h₀
    intro hmul hm0 hh0 hh1
    have h := congrArg (fun g => specP (split4Data (F := F)).QW g e₀ 1) hmul
    rw [specP_mul_apply, specP_mul_apply, hh0, map_smul, hm0, map_neg, hh1] at h
    simpa [e₁] using h
  have ht2 : ((t : F) * (t : F)) = 1 := by
    have hinv : ((t⁻¹ : Fˣ) : F) = (t : F) := neg_inj.mp heq
    have := congrArg (fun z : F => z * (t : F)) hinv
    simpa [Units.val_inv_eq_inv_val, inv_mul_cancel₀ t.ne_zero] using this.symm
  have hnorm : ‖(t : F)‖ * ‖(t : F)‖ = 1 := by
    rw [← norm_mul, ht2, norm_one]
  have hgt : 1 < ‖(t : F)‖ := hu
  nlinarith

/-- **`T_{negX}(F)/F^×` is non-compact**: `q ↦ ‖(specP q e₁) 1‖` is a continuous function on
`T_{negX}(F)/F^×` taking arbitrarily large values `‖t‖` on the split torus `split4Hyp t`. -/
theorem not_compactSpace_torusQuot_negX :
    ¬ CompactSpace ((split4Data (F := F)).TorusQuot ((split4Data (F := F)).torusOf negX)) := by
  intro hcpt
  let f : ↥((split4Data (F := F)).torusOf negX) → ℝ := fun g =>
    ‖specP (split4Data (F := F)).QW (g : ↥(GSpin (split4Data (F := F)).QW)) e₁ 1‖
  have hf_cont : Continuous f := by
    have h1 : Continuous fun g : ↥((split4Data (F := F)).torusOf negX) =>
        specP (split4Data (F := F)).QW (g : ↥(GSpin (split4Data (F := F)).QW)) e₁ :=
      continuous_specP_apply continuous_subtypeVal e₁
    exact continuous_norm.comp ((continuous_apply 1).comp h1)
  have hf_inv : ∀ a b : ↥((split4Data (F := F)).torusOf negX),
      QuotientGroup.leftRel ((split4Data (F := F)).scalarsIn
        ((split4Data (F := F)).torusOf negX)) a b → f a = f b := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp hab
    have hb : (b : ↥(GSpin (split4Data (F := F)).QW)) =
        (a : ↥(GSpin (split4Data (F := F)).QW)) * scalarGSpin (split4Data (F := F)).QW c := by
      have e : (a : ↥(GSpin (split4Data (F := F)).QW))⁻¹ * b =
          scalarGSpin (split4Data (F := F)).QW c := hc.symm
      rw [← e, mul_inv_cancel_left]
    simp only [f, hb, map_mul]
    rw [show specP (split4Data (F := F)).QW (scalarGSpin (split4Data (F := F)).QW c) = 1 from
      specP_scalarGSpin _ c, mul_one]
  let g : (split4Data (F := F)).TorusQuot ((split4Data (F := F)).torusOf negX) → ℝ :=
    Quotient.lift f hf_inv
  have hg_cont : Continuous g :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hf_cont
  obtain ⟨M, hM⟩ := (isCompact_range hg_cont).isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨u, hu⟩ := NormedField.exists_one_lt_norm F
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|M| + 1) hu
  set t : Fˣ := (Units.mk0 u hu0) ^ n
  have hmem : g (QuotientGroup.mk (split4Hyp t)) ∈ Metric.closedBall (0 : ℝ) M :=
    hM ⟨QuotientGroup.mk (split4Hyp t), rfl⟩
  have hval : g (QuotientGroup.mk (split4Hyp t)) = ‖u‖ ^ n := by
    change ‖specP (split4Data (F := F)).QW
      (split4Hyp t : ↥(GSpin (split4Data (F := F)).QW)) e₁ 1‖ = _
    rw [specP_split4Hyp_e₁]
    simp [t, e₁, norm_pow]
  rw [hval, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem
  linarith [le_abs_self M]

/-- **(V) Non-abelian, non-compact-mod-centre check at `split4Data`, `x = negX` (axiom-free)**:
the exact instance of `renard_isMulRightInvariant_haar_torusOf split4Data negX isSS_negX`, proved
without the axiom. -/
theorem renard_torusOf_check_split4 :
    type_of% (renard_isMulRightInvariant_haar_torusOf (split4Data (F := F)) negX isSS_negX) :=
  renard_torusOf_check_of_torusOf_eq_top (split4Data (F := F)) torusOf_eq_top_split4

/-- **(V) Unimodularity of `H̄_x̄(F)` at `split4Data`, `x = negX` (axiom-free)**: combining
`isMulRightInvariant_haar_HxbSub_of_torusOf` with `renard_torusOf_check_split4`. -/
theorem hxbSub_unimod_check_split4 :
    type_of% (isMulRightInvariant_haar_HxbSub (d := split4Data (F := F)) isSS_negX) := by
  have := renard_torusOf_check_split4 (F := F)
  exact isMulRightInvariant_haar_HxbSub_of_torusOf (d := split4Data (F := F)) isSS_negX

/-! ## 4. (C) Consistency and live automation probes

Each probe instantiates `renard_isMulRightInvariant_haar_torusOf` (and its consequences on
`H̄_x̄(F)`, `T_x(F)/F^×`, `G_x(F)`) on a concrete datum with all hypotheses discharged, and checks
that `simp_all` does not prove `False`.  All probes are live: planting one contradicting fact in
the same context lets `simp_all` prove `False` (verified outside the library). -/

/-- **Automation probe on `toyD` at `x = 1`**, with `renard_isMulRightInvariant_haar_torusOf` and
its consequences on `H̄_x̄(F)`, `T_x(F)/F^×`, and `G_x(F)`. -/
theorem automation_probe_toyD {F : Type} [NontriviallyNormedField F] [PAdicField F] : True := by
  let d : GGPData F := toyD (F := F)
  have hss := isSS_one_W d
  have hT := renard_isMulRightInvariant_haar_torusOf d 1 hss
  have hQ := isMulRightInvariant_haar_torusQuot_torusOf (d := d) hss
  have hM := isMulRightInvariant_txQuotMeasure (d := d) hss
  have hH := isMulRightInvariant_haar_HxbSub (d := d) hss
  have hG := isMulRightInvariant_haar_centralizer_diag (d := d) hss
  fail_if_success (exfalso; simp_all; done)
  trivial

/-- **Automation probe on `split4Data` at `x = negX`** (non-abelian, non-compact `T_x/F^×`). -/
theorem automation_probe_split4 {F : Type} [NontriviallyNormedField F] [PAdicField F] : True := by
  let d : GGPData F := split4Data (F := F)
  have hss := isSS_negX (F := F)
  have hT := renard_isMulRightInvariant_haar_torusOf d negX hss
  have hQ := isMulRightInvariant_haar_torusQuot_torusOf (d := d) hss
  have hH := isMulRightInvariant_haar_HxbSub (d := d) hss
  have hG := isMulRightInvariant_haar_centralizer_diag (d := d) hss
  fail_if_success (exfalso; simp_all; done)
  trivial

set_option maxHeartbeats 1000000 in
-- `simp_all` works through the integral hypotheses of the instantiated `TxHarmonic` axioms.
set_option synthInstance.maxHeartbeats 200000 in
/-- **Joint automation probe with the `TxHarmonic` sibling axioms** on `toyD` at `x = 1`:
`renard_isMulRightInvariant_haar_torusOf`, `bp_thm_5_5_1_ii_tx`, and `bp_thm_5_5_1_iv_tx_ell`
instantiated together. -/
theorem automation_probe_with_siblings {F : Type} [NontriviallyNormedField F] [PAdicField F] :
    True := by
  let d : GGPData F := toyD (F := F)
  have hss := isSS_one_W d
  have hell := TxHarmonicCheck.hell_one d
  have hT := renard_isMulRightInvariant_haar_torusOf d 1 hss
  have hM := isMulRightInvariant_txQuotMeasure (d := d) hss
  have h2 := bp_thm_5_5_1_ii_tx d 1 hss hell 0 0 (zero_mem _) (zero_mem _)
    isTxStronglyCuspidal_zero
  obtain ⟨h3a, h3b, h3c, h3d⟩ := bp_thm_5_5_1_iv_tx_ell d 1 hss hell 0 0
    (zero_mem _) (zero_mem _) isTxStronglyCuspidal_zero isTxStronglyCuspidal_zero
  fail_if_success (exfalso; simp_all; done)
  trivial

end GSpinGGP.AxiomRedTeam.TxUnimodularCheck
